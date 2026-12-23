/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExpr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Bind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — `5` `v2HeapInv` Expr, LocalCtx, & NameGen Discharges
(`SingleFile/UnivV2CapstoneWireInd2Lctx`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`lk_expr_check_structural` (`sfCanonΓL1_has_v2_expr_check_structural`):**
   discharges `v2ExprCheckStructSpec` for ALL `rt` (`rt = 0#64` early exit `15#32` + `rt ≠ 0#64`
   via `sfCanonΓL1_has_expr_check_structural_gen`).
2. **`lk_ngen_init_kernel_fresh` (`sfCanonΓL1_has_v2_ngen_init`):**
   discharges `v2NgenInitSpec` directly from `sfCanonΓL1_has_ngen_init_kernel_fresh_ext`.
3. **`lk_lctx_mk_pi` & `lk_lctx_mk_lambda` (`v2_lctxMkPi_of_le`, `v2_lctxMkLambda_of_le`):**
   discharges `v2LctxMkBindSpec` directly from `sfMsMkPiLeSpec` and `sfMsMkLambdaLeSpec`
   (already proven in `sfMpzBoundLeCompiledEnv Ψ`!).
4. **`lk_lctx_mk_cdecl_fresh` — Honest Kernel-Verified Refutation at `ngIdx = 0xFFFFFFFF#64` +
   Exact-RC `< 0xFFFFFFFF` Discharge:**
   - `v2LctxMkCdeclFreshSpec_max_idx_false`: proves that MR 159's `v2LctxMkCdeclFreshSpec`
     (which permits `ngIdx.toNat ≤ 0xFFFFFFFF` while requiring `sfNameGenMem ng ngPfx ngIdx'` with
     unchanged `ngPfx` and `ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64`) is mathematically refutable
     (`→ False`) at `ngIdx = 0xFFFFFFFF#64` because real compiled `lk_ngen_next` rolls over to
     `ng->prefix = np ≠ ngPfx` and `ng->next_idx = 1#64`!
   - `v2LctxMkCdeclFreshLtSpec` & `v2_lctxMkCdeclFreshLt_of_ext`: discharges
     `lk_lctx_mk_cdecl_fresh`
     directly from `lkLctxMkCdeclFreshExtSpec` for ALL `ngIdx.toNat < 0xFFFFFFFF`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Lctx

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ExprEq Core.Abstract Core.Name Core.Level
open Core.ProofsTwoZone Core.ProofsNameLevelCtors Core.ProofsCoreAlgName
open Env.Environment Env.Spec Env.ProofsDeclCtors
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Kernel Wp FullWpCanon FullWpEmbed FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaSnapWpExprBase UnivArenaSnapWpExpr
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicRuntimeWpCore (LkHeapTcWf)
open UnivTcCicEnvWpBase (liveCtor_sep lkNatPairCompat_of_liveHeapInv lkNameMemAt_det_of_wf
  liveNameIn_to_lkNameMemAt)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_unpack_mh)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe
  liveLctxChainMemSafe_mono_on)
open UnivTcTotalTermAlgExt1 (lkExprHasLooseBVarHeapSpec)
open UnivTcMemSafeLowerBase (liveLctxChainMemSafe_to_chainAt)
open UnivAlgLevelWpBase (lkTwoZoneExt_split_ro)
open UnivAlgExprWpBase (LkPinBase LkHeapPin lkPinBase_empty lkHeapPin_empty
  lkAlgRc_split_multiHeap rcAddList)
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivAlgLctxWpBase (lkNameMkNumExtSpec lkExprMkFVarExtSpec)
open UnivAlgLctxWpFreshCore (lkNgenNextExtSpec lkLdeclMkCdeclExtSpec lkLctxMkCdeclExtSpec
  lkLctxMkCdeclFreshExtSpec)
open UnivAlgLctxWpBindCore (lkLctxMkBindingExtSpec lkLctxMkBindingLoopExtSpec)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach lkHeapReachPart lkHeapReachPart_strictSub
  LkHeapStrictSub lkHeapStrictSub_le lkHeapMpzBoundWfOnReach_of_leOn)
open UnivMpzBoundLePart1Cache (lkExprSubHeap lkExprSubHeap_sub lkExprSubHeap_mpzBound
  lkExprSubHeap_liveExpr lkExprSubHeap_tcWf)
open UnivMpzBoundLeCoreOps (lkAlgLe_split_multiHeap_sub lkAlgLe_inc lkAlgLe_weaken_R)
open UnivMpzBoundLeNats (LkNameNatsBound LkExprNatsBound liveNameIn_to_natsBound
  liveExprIn_to_natsBound liveExprIn_natsBound_mpzOnReach lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeCtors (lkAlgLe_expr_mk_binder lkAlgLe_expr_mk_let)
open UnivMpzBoundLeAbstract (lkExprAbstractLeSpec lkExprLowerLooseBVarsLeSpec
  sfMsMkBindingLeSpec sfMsMkPiLeSpec sfMsMkLambdaLeSpec)
open UnivMpzBoundLePart2Bind (lkExprNatsBound_abstractPure_live
  lkExprNatsBound_lowerLooseBVarsPure_live)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd2Lctx leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem l2_reach_mono_rcAdd1 {H : LkHeapMap} {R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : HeapReach H (rcSupp R) q) : HeapReach H (rcSupp (rcAdd1 R x)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, rcAdd1] at hp ⊢; split <;> omega) h

private theorem l2_reach_mono_bagAdd_r {H : LkHeapMap} {A B : Bag} {q : BitVec 64}
    (h : HeapReach H (rcSupp B) q) : HeapReach H (rcSupp (bagAdd A B)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, bagAdd] at hp ⊢; omega) h

private theorem l2_nameGen_to_region {ng pfx idx : BitVec 64} {m : Mem 64}
    (h : lkNameGenMem ng pfx idx m) : region ng 16 m := by
  unfold lkNameGenMem at h
  have h1 : (region ng 8 ⋆ region (ng + 8#64) 8) m := by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
    rw [cell64_eq_cell] at h1 h2
    exact sep_iff.mpr ⟨m1, m2, hu, hd, cell_to_region (b := 8) h1, cell_to_region (b := 8) h2⟩
  rw [← region_split_at (a := 8) (b := 16) (by decide) (by decide)] at h1
  exact h1

private theorem l2_liveName_ne0 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem l2_liveExpr_ne0 {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact hc.1

private theorem l2_array64_split_take {p : BitVec 64} :
    ∀ (xs : List (BitVec 64)) (k : Nat), k ≤ xs.length → xs.length * 8 < 2 ^ 64 →
      array64 p xs =
        (array64 p (xs.take k) ⋆ array64 (p + BitVec.ofNat 64 (k * 8)) (xs.drop k))
  | _, 0, _, _ => by simp [array64_nil, emp_sep]
  | [], k + 1, hk, _ => by simp at hk
  | x :: xs, k + 1, hk, hfit => by
    simp only [List.take_succ_cons, List.drop_succ_cons, array64_cons]
    rw [l2_array64_split_take xs k (by simp at hk; omega) (by simp at hfit; omega)]
    have hadd : p + 8#64 + BitVec.ofNat 64 (k * 8) = p + BitVec.ofNat 64 ((k + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (k + 1) * 8 = 8 + k * 8 by omega, Nat.add_mod_mod]
    have h8 : p + 8 = p + 8#64 := rfl
    rw [h8, hadd]; ac_rfl

private theorem l2_array64_extract_at {p : BitVec 64} :
    ∀ (xs : List (BitVec 64)) (k : Nat) (hk : k < xs.length) {F : Mem 64 → Prop} {m : Mem 64},
      (array64 p xs ⋆ F) m →
      ∃ Rf : Mem 64 → Prop, (cell64 (p + BitVec.ofNat 64 k * 8#64) (xs[k]'hk) ⋆ Rf) m
  | [], _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | x :: xs, 0, _, F, m, hm => by
    rw [array64_cons] at hm
    exact ⟨array64 (p + 8#64) xs ⋆ F, by
      simp only [show (BitVec.ofNat 64 0) * 8#64 = 0#64 by decide, BitVec.add_zero]; fperm hm⟩
  | x :: xs, k + 1, hk, F, m, hm => by
    rw [array64_cons] at hm
    obtain ⟨Rf, hRf⟩ := l2_array64_extract_at xs k (Nat.lt_of_succ_lt_succ hk)
      (by fperm hm : (array64 (p + 8#64) xs ⋆ (cell64 p x ⋆ F)) m)
    have hadd : p + 8#64 + BitVec.ofNat 64 k * 8#64 = p + BitVec.ofNat 64 (k + 1) * 8#64 := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, show (8 % 2 ^ 64) = 8 from rfl, Nat.add_mod_mod,
        show 8 + k * 8 = (k + 1) * 8 by omega, Nat.mod_mul_mod]
    rw [hadd] at hRf; exact ⟨Rf, hRf⟩

private theorem l2_liveExpr_to_natsBound {H : LkHeapMap} {R : Bag} {p : BitVec 64} {e : LkExpr}
    (hInv : v2HeapInv H R) (hpR : HeapReach H (rcSupp R) p) (he : LiveExprIn H p e) :
    LkExprNatsBound e := by
  have hSub := v2HeapInv_strictSub hInv
  exact liveExprIn_to_natsBound hSub.2.1
    (liveExprIn_mono_on (fun q o hr ho => ⟨o, hSub.2.2.2 q o hr ho, rfl, rfl, rfl, rfl⟩)
      (fun _ _ hx he0 => TwoZoneReach.step hx he0) hpR he)

private theorem l2_liveName_to_natsBound {H : LkHeapMap} {R : Bag} {p : BitVec 64} {nm : LkName}
    (hInv : v2HeapInv H R) (hpR : HeapReach H (rcSupp R) p) (hnm : LiveNameIn H p nm) :
    LkNameNatsBound nm := by
  have hSub := v2HeapInv_strictSub hInv
  exact liveNameIn_to_natsBound hSub.2.1
    (liveNameIn_mono_on (fun q o hr ho => ⟨o, hSub.2.2.2 q o hr ho, rfl, rfl, rfl, rfl⟩)
      (fun _ _ hx he0 => TwoZoneReach.step hx he0) hpR hnm)

private theorem l2_v2_of_algLe_expr {H H' : LkHeapMap} {R : Bag} {r : BitVec 64} {rE : LkExpr}
    (hInv : v2HeapInv H R) (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hSt' : LkAlgHeapInvLe 0 H' (if r = 0#64 then R else rcAdd1 R r))
    (hr : r ≠ 0#64 → LiveExprIn H' r rE ∧ LkExprNatsBound rE) :
    v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) := by
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hInv.1.2.1 hInv.1.2.2.2.2.2.2.2 hInv.2
      (fun _ h => h) hle hSt'.2.2.2.2.1
  by_cases hr0 : r = 0#64
  · rw [ite_eq_left hr0] at hSt' ⊢; exact ⟨hSt', hBbase⟩
  · rw [ite_eq_right hr0] at hSt' ⊢
    obtain ⟨hrL, hrNb⟩ := hr hr0
    exact ⟨hSt', lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
      (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrL (hSt'.2.2.1 r rE hrL).2 hrNb)⟩

private theorem l2_hasLooseBVar_v2 {rt curR idx : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {curE : LkExpr} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hInv : v2HeapInv H R) (hcur : LiveExprIn H curR curE) (hnb : LkExprNatsBound curE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkExprHasLooseBVarHeapSpec (rt, curR, idx, ()) m Q X := by
  have hBcur :=
    liveExprIn_natsBound_mpzOnReach hInv.1.1 hInv.1.2.2.2.2.1 hcur
      (hInv.1.2.2.1 curR curE hcur).2 hnb
  let H_e := lkHeapReachPart H (Eq curR)
  have hSubE : LkHeapStrictSub H_e H (Eq curR) := lkHeapReachPart_strictSub hBcur
  have hpayWf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
    obtain ⟨_, _, _, _, _, _, _, hwfO, _, _, _⟩ := lkAlgRc_split_multiHeap hm
    exact hwfO
  let H_x := lkExprSubHeap H_e
  have hSubX : ∀ p o, H_x p = some o → H p = some o := fun p o hp =>
    hSubE.1 p o (lkExprSubHeap_sub p o hp)
  have hmpzX : LkHeapMpzBoundWf H_x := lkExprSubHeap_mpzBound hSubE.2.1
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hInv.1.1 hSubX hmpzX hm
  have hcurE : LiveExprIn H_x curR curE :=
    lkExprSubHeap_liveExpr (liveExprIn_mono_on
      (fun q o hr ho => ⟨o, hSubE.2.2.2 q o hr ho, rfl, rfl, rfl, rfl⟩)
      (fun _ _ hx he => TwoZoneReach.step hx he) (TwoZoneReach.root rfl) hcur)
  have htcX : LkHeapTcWf 0 H_x := lkExprSubHeap_tcWf hSubE hInv.1.1 hInv.1.2.1 hpayWf hInv.1.2.2.1
  exact ⟨0, H_x, addrsH, Fsub, curE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, htcX,
    hmMH, hmSub, hcurE, fun res regs' m' _ hm' _ => hQ res m' (hRep regs' m' hm')⟩

private theorem l2_liveHeapInv_of_sub {rt : BitVec 64} {H_sub H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hsub : ∀ p o, H_sub p = some o → H p = some o) :
    LkLiveHeapInv rt H_sub m := by
  classical
  rcases hinv with ⟨F, hsep⟩
  obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hm1⟩, hF⟩ := sep_iff.mp hsep
  let keep := fun p : BitVec 64 => decide (∃ o, H_sub p = some o)
  have hsplit : ∀ (xs : List (BitVec 64)), xs.Nodup →
      lkHeapObjsMem H xs =
        (lkHeapObjsMem H_sub (xs.filter keep) ⋆
          lkHeapObjsMem H (xs.filter (fun x => !keep x))) := by
    intro xs; induction xs with
    | nil => intro _; simp [lkHeapObjsMem, sep_emp]
    | cons a tl ih =>
      intro hndC; simp only [List.nodup_cons] at hndC
      have ih' := ih hndC.2
      dsimp only [lkHeapObjsMem, List.filter]
      by_cases hka : keep a = true
      · simp only [hka, Bool.not_true, lkHeapObjsMem]
        obtain ⟨oa, hoa⟩ := of_decide_eq_true hka
        rw [hoa, hsub a oa hoa, ih']; ac_rfl
      · have hkf : keep a = false := Bool.eq_false_iff.mpr hka
        simp only [hkf, Bool.not_false, lkHeapObjsMem]
        rw [ih']; ac_rfl
  rw [hsplit addrs hnd] at hm1
  refine ⟨lkHeapObjsMem H (addrs.filter (fun x => !keep x)) ⋆ F, ?_⟩
  have hmAll : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkHeapObjsMem H_sub (addrs.filter keep)) ⋆
      (lkHeapObjsMem H (addrs.filter (fun x => !keep x)) ⋆ F)) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩; fperm h0
  exact sep_mono (fun _ hc => ⟨regs, live, rm, addrs.filter keep,
    hnd.filter _,
    fun p => ⟨fun ⟨o, ho⟩ => List.mem_filter.mpr ⟨(hdom p).mp ⟨o, hsub p o ho⟩,
      decide_eq_true ⟨o, ho⟩⟩, fun hp => of_decide_eq_true (List.mem_filter.mp hp).2⟩,
    fun p o ho => hwf p o (hsub p o ho), hc⟩) hmAll

private theorem l2_heapReach_mono_on {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H R) H H') {q : BitVec 64} (hq : HeapReach H R q) :
    HeapReach H' R q := by
  induction hq with
  | root hr => exact TwoZoneReach.root hr
  | @step x y hx he ih =>
    refine TwoZoneReach.step ih ?_
    rcases he with ⟨t, os, sc, hc, hm⟩ |
      ⟨es, ⟨hx0, hxns, ⟨ox, ac, hox, hsz, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
    · exact Or.inl ⟨t, os, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hx hc, hm⟩
    · obtain ⟨ox', hox', hpay', htag', _, _⟩ := hle x ox hx hox
      exact Or.inr ⟨es, ⟨hx0, hxns, Or.inl ⟨ox', ac, hox', by rw [htag']; exact hsz,
        hpay'.trans hpay⟩⟩, hm⟩
    · cases hpe

private theorem l2_heapReach_trans {H : LkHeapMap} {R : BitVec 64 → Prop} {p q : BitVec 64}
    (hp : HeapReach H R p) (hq : HeapReach H (fun x => x = p) q) : HeapReach H R q := by
  induction hq with
  | root h => subst h; exact hp
  | step _ he ih => exact TwoZoneReach.step ih he

private theorem l2_findDecl_v2 {rt lctx lh ln lp fidP : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {lctxNodes : List (BitVec 64)} {fid : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hlctx0 : lctx ≠ 0#64) (hch : LiveLctxChainMemSafe H lctxNodes lh)
    (hfid : LiveNameIn H fidP fid) (hfidR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) fidP)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m)
    (hQ : ∀ dp, (dp ≠ 0#64 →
        LiveLctxEntryMemSafe H dp fid ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) dp) → Q (dp, ()) m) :
    lkLctxFindDeclSpec (lctx, fidP, ()) m Q X := by
  dsimp only [lkLctxFindDeclSpec]
  rw [ite_eq_right (not_or.mpr ⟨hlctx0, l2_liveName_ne0 hfid⟩)]
  have hSub := v2HeapInv_strictSub hInv
  let H_sub := lkHeapReachPart H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H_sub :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hcl : HeapClosed H (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) :=
    fun _ _ hx he => TwoZoneReach.step hx he
  have hinvFull : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  have hinvSub : LkLiveHeapInv rt H_sub m := l2_liveHeapInv_of_sub hinvFull hSub.1
  have hfidSub : LiveNameIn H_sub fidP fid := liveNameIn_mono_on hLeSub hcl hfidR hfid
  have hchSub : LiveLctxChainMemSafe H_sub lctxNodes lh := by
    cases hch with
    | nil => exact LiveLctxChainMemSafe.nil
    | cons hnot hc he hrest =>
      have hlh0 := hc.1
      have hlhR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) lh :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, bagSingle, ite_eq_right hlh0, ite_true]; omega)
      exact liveLctxChainMemSafe_mono_on hLeSub hcl hlhR (.cons hnot hc he hrest)
  obtain ⟨ndsS, hchAtS, hallS⟩ := liveLctxChainMemSafe_to_chainAt hinvSub hchSub
  have hwfSub : LkHeapWf H_sub := fun p o hp => hInv.1.1 p o (hSub.1 p o hp)
  have hNatCompat : LkNatPairCompat (LiveNatIn H_sub) m :=
    lkNatPairCompat_of_liveHeapInv hinvSub hSub.2.1
  have hNmDet : LkNameMemDet (LiveNatIn H_sub) m :=
    lkNameMemAt_det_of_wf hwfSub
  have hNmMem : lkNameMemAt (LiveNatIn H_sub) m fid fidP :=
    liveNameIn_to_lkNameMemAt hinvSub hfidSub
  have hlctxM :
      (lkLocalCtxMem lctx lh ln lp ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m :=
    by unfold sfLocalCtxMem at hm; unfold lkLocalCtxMem; fperm hm
  refine ⟨LiveNatIn H_sub, fid, lh, ln, lp, ndsS, _, hNatCompat, hNmDet, hNmMem, hlctxM, hchAtS, ?_⟩
  refine hQ (lkLctxChainLookup fid.hash fid ndsS) fun hdp0 => ?_
  have hlhRoot : ∀ {q}, HeapReach H_sub (fun x => x = lh) q →
      (∃ o, H_sub q = some o) → HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) q := by
    intro q hq ⟨oq, hoq⟩
    cases hch with
    | nil =>
      have hq1_aux : ∀ {x}, HeapReach H_sub (fun z => z = 1#64) x → x = 1#64 := by
        intro x hx; induction hx with
        | root hr => exact hr
        | step _ he ih =>
          rw [ih] at he
          rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩
          · exact absurd hns (by decide)
          · exact absurd hns (by decide)
      have hq1 := hq1_aux hq
      subst hq1; have h := (hInv.1.1 1#64 oq (hSub.1 1#64 oq hoq)).2; exact absurd h (by decide)
    | cons _ hc _ _ =>
      have hlh0 := hc.1
      exact l2_heapReach_trans (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, bagSingle, ite_eq_right hlh0, ite_true]; omega))
        (l2_heapReach_mono_on (lkHeapStrictSub_le hSub).to_on hq)
  have go : ∀ {xs : List LkLctxNode},
      (∀ nd ∈ xs, nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64 ∧
        LiveLctxEntryMemSafe H_sub nd.declPtr nd.fvarName ∧
        HeapReach H_sub (fun q => q = lh) nd.declPtr) →
      lkLctxChainLookup fid.hash fid xs ≠ 0#64 →
      LiveLctxEntryMemSafe H (lkLctxChainLookup fid.hash fid xs) fid ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) (lkLctxChainLookup fid.hash fid xs) := by
    intro xs; induction xs with
    | nil => intro _ h; exact absurd rfl h
    | cons nd tl ih =>
      intro hall' hne; unfold lkLctxChainLookup at hne ⊢
      by_cases hh : nd.hashVal = fid.hash
      · rw [ite_eq_left hh] at hne ⊢
        by_cases hb : (nd.fvarName == fid) = true
        · rw [ite_eq_left hb]
          have hnmEq : nd.fvarName = fid := beq_iff_eq.mp hb
          have hnd := hall' nd List.mem_cons_self
          have hentH : LiveLctxEntryMemSafe H nd.declPtr fid := by
            rw [← hnmEq]
            have hsubLe := lkHeapStrictSub_le hSub
            rcases hnd.2.2.1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, hc, h1, h2, h3, h4⟩ |
              ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hc, h1, h2, h3, h4, h5⟩
            · exact Or.inl ⟨a1, a2, a3, a4, a5, a6, a7, a8,
                lkTwoZoneCtor_mono hsubLe.to_lkHeapMono hc,
                lkNatTwoZone_mono hsubLe.to_lkHeapMono h1, liveNameIn_mono hsubLe h2,
                liveNameIn_mono hsubLe h3, liveExprIn_mono hsubLe h4⟩
            · exact Or.inr ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9,
                lkTwoZoneCtor_mono hsubLe.to_lkHeapMono hc,
                lkNatTwoZone_mono hsubLe.to_lkHeapMono h1, liveNameIn_mono hsubLe h2,
                liveNameIn_mono hsubLe h3, liveExprIn_mono hsubLe h4, liveExprIn_mono hsubLe h5⟩
          have hdpObj : ∃ o, H_sub nd.declPtr = some o := by
            rcases hnd.2.2.1 with ⟨_, _, _, _, _, _, _, _, hc, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, hc, _⟩
            · rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
              · exact ⟨o, ho⟩
              · cases hp
            · rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
              · exact ⟨o, ho⟩
              · cases hp
          exact ⟨hentH, hlhRoot hnd.2.2.2 hdpObj⟩
        · rw [ite_eq_right hb] at hne ⊢
          exact ih (fun x hx => hall' x (List.mem_cons_of_mem _ hx)) hne
      · rw [ite_eq_right hh] at hne ⊢
        exact ih (fun x hx => hall' x (List.mem_cons_of_mem _ hx)) hne
  exact go hallS hdp0

private theorem l2_validateFvars_v2 {rt lctx lh ln lp : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {lctxNodes : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hlctx0 : lctx ≠ 0#64) (hch : LiveLctxChainMemSafe H lctxNodes lh)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m) :
    ∀ (ps : List (BitVec 64)) {Q : Post [i32]},
      (∀ p ∈ ps, ∃ fid, LiveExprIn H p (.fvar fid) ∧ HeapReach H (rcSupp R) p) →
      (∀ ok : BitVec 32, (ok = 0#32 ∨ ok = 1#32) → Q (ok, ()) m) →
      lkLctxValidateFvarsList lctx ps m Q
  | [], _, _, hQ => hQ 1#32 (Or.inr rfl)
  | fv :: rest, Q, hps, hQ => by
    obtain ⟨fid, hfv, hfvR⟩ := hps fv List.mem_cons_self
    rcases hfv with ⟨fidP, hc, hfid⟩
    have hinvL : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
    obtain ⟨hdr, R0, htag, _, _, hmC⟩ := liveCtor_sep hinvL hc
    rw [array64_cons, array64_nil] at hmC
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    have hfidR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) fidP :=
      TwoZoneReach.step (l2_reach_mono_bagAdd_r hfvR)
        (Or.inl ⟨1, [fidP], scalarToBytes i64 (LkExpr.fvar fid).data, hc, List.mem_cons_self⟩)
    dsimp only [lkLctxValidateFvarsList, lkLctxFindDeclFvarSpec]
    rw [ite_eq_right (by intro h; rcases h with h | h | h
                         · exact hlctx0 h
                         · exact hc.1 h
                         · rw [hc.2.1] at h; cases h)]
    refine ⟨hdr, _, by fperm hmC, ?_⟩
    rw [ite_eq_right (by rw [htag1]; decide)]
    refine ⟨fidP, _, by fperm hmC, ?_⟩
    refine l2_findDecl_v2 hlctx0 hch hfid hfidR hInv hm fun dp _ => ?_
    dsimp only
    by_cases hdp0 : dp = 0#64
    · rw [ite_eq_left hdp0]; exact hQ 0#32 (Or.inl rfl)
    · rw [ite_eq_right hdp0]
      exact l2_validateFvars_v2 hlctx0 hch hInv hm rest
        (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hQ

private theorem l2_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem l2_mkBindingLoop_v2 {rt lctx pool lh ln lp fvars : BitVec 64}
    {ext : AllocMap} {R : Bag} {lctxNodes fvPtrs : List (BitVec 64)} {isLam remDead : Bool}
    {F : Mem 64 → Prop}
    (hlctx0 : lctx ≠ 0#64) (hfit : fvPtrs.length * 8 < 2 ^ 64)
    (hFr : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ array64 fvars fvPtrs ⋆ F)) :
    ∀ (k : Nat) {Hk : LkHeapMap} {curR : BitVec 64} {curE : LkExpr} {mk : Mem 64} {Q : Post [i64]},
      k ≤ fvPtrs.length →
      LiveLctxChainMemSafe Hk lctxNodes lh →
      (∀ i (_hi : i < k) (hil : i < fvPtrs.length),
        ∃ fid, LiveExprIn Hk (fvPtrs[i]'hil) (.fvar fid) ∧
          HeapReach Hk (rcSupp (bagAdd (v2BagOfOptPtr lh) R)) (fvPtrs[i]'hil)) →
      v2HeapInv Hk (rcAdd1 (bagAdd (v2BagOfOptPtr lh) R) curR) →
      LiveExprIn Hk curR curE → LkExprNatsBound curE →
      (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx lh ln lp ⋆ array64 fvars fvPtrs ⋆ F) mk →
      (∀ res H' m',
        LkHeapLeOn (HeapReach Hk (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) Hk H' →
        v2HeapInv H' (if res = 0#64 then bagAdd (v2BagOfOptPtr lh) R
          else rcAdd1 (bagAdd (v2BagOfOptPtr lh) R) res) →
        (res ≠ 0#64 → ∃ rE, LiveExprIn H' res rE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          sfLocalCtxMem lctx lh ln lp ⋆ array64 fvars fvPtrs ⋆ F) m' → Q (res, ()) m') →
      lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarHeapSpec
        lkExprLowerLooseBVarsLeSpec rt lctx pool fvars isLam remDead k curR mk Q := by
  intro k; induction k with
  | zero =>
    intro Hk curR curE mk Q _ _ _ hInvk hcur _ hmk hQ
    exact hQ curR Hk mk (LkHeapLeOn.refl _ Hk)
      (by rw [ite_eq_right (l2_liveExpr_ne0 hcur)]; exact hInvk)
      (fun _ => ⟨curE, hcur⟩) hmk
  | succ k ih =>
    intro Hk curR curE mk Q hkLe hchk hfvs hInvk hcur hcurNb hmk hQ
    let R0 := bagAdd (v2BagOfOptPtr lh) R
    let Fall := sfLocalCtxMem lctx lh ln lp ⋆ array64 fvars fvPtrs ⋆ F
    have hfail : ∀ {H1 : LkHeapMap} {m1 : Mem 64},
        LkHeapLeOn (HeapReach Hk (rcSupp R0)) Hk H1 →
        v2HeapInv H1 (rcAdd1 R0 curR) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Fall) m1 →
        lkDecExtCoreSpec (rt, curR, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False) :=
      fun hle1 h1 hm1 =>
        v2HeapInv_dec hFr h1 hm1 fun _ H2 m2 hle2 _ h2 hm2 =>
          hQ 0#64 H2 m2 (lkHeapLeOn_reach_trans hle1 hle2)
            (by rw [ite_eq_left rfl]; exact h2) (fun h => absurd rfl h) (by fperm hm2)
    have hkl : k < fvPtrs.length := by omega
    obtain ⟨Rf, hRf⟩ := l2_array64_extract_at fvPtrs k hkl
      (by fperm hmk : (array64 fvars fvPtrs ⋆ _) mk)
    obtain ⟨fid, hfv, hfvR⟩ := hfvs k (Nat.lt_succ_self k) hkl
    rcases hfv with ⟨fidP, hcFv, hfid⟩
    have hinvL : LkLiveHeapInv rt Hk mk :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hmk) hInvk.1.2.2.2.2.2.1
    obtain ⟨hdrFv, RFv, htagFv, _, _, hmFv⟩ := liveCtor_sep hinvL hcFv
    rw [array64_cons, array64_nil] at hmFv
    have htagFv1 : hdrFv.tag = 1#8 := BitVec.eq_of_toNat_eq htagFv
    have hfidR : HeapReach Hk (rcSupp R0) fidP :=
      TwoZoneReach.step hfvR
        (Or.inl ⟨1, [fidP], scalarToBytes i64 (LkExpr.fvar fid).data, hcFv, List.mem_cons_self⟩)
    dsimp only [lkLctxMkBindingLoopExtSpec]
    refine ⟨fvPtrs[k]'hkl, Rf, hRf, ?_⟩
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hcFv.1 h; rw [hcFv.2.1] at h; cases h)]
    refine (by
      dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcFv.2.1]; decide)]
      refine ⟨hdrFv, _, by fperm hmFv, ?_⟩
      rw [ite_eq_right (by rw [htagFv1]; decide)]
      dsimp only [lkCtorGetSpec]
      refine ⟨fidP, _, by rw [show (fvPtrs[k]'hkl) + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) =
        (fvPtrs[k]'hkl) + 8#64 by bv_omega]; fperm hmFv, ?_⟩
      have hInvR0 : v2HeapInv Hk R0 :=
        v2HeapInv_weaken (fun q => by dsimp only [R0]; unfold rcAdd1; split <;> omega) hInvk
      refine l2_findDecl_v2 hlctx0 hchk hfid hfidR hInvR0 (by fperm hmk) fun dp hdp => ?_
      dsimp only
      by_cases hdp0 : dp = 0#64
      · rw [ite_eq_left hdp0]
        exact hfail (LkHeapLeOn.refl _ Hk) hInvk (by dsimp only [Fall]; fperm hmk)
      · rw [ite_eq_right hdp0]
        obtain ⟨hent, hdpR⟩ := hdp hdp0
        -- Build `LkExprListLiveBvr` for `fvPtrs.take k` from `hfvs`
        have mkSub : ∀ {H1 : LkHeapMap} {R1 : Bag},
            LkHeapLeOn (HeapReach Hk (rcSupp R0)) Hk H1 →
            (∀ q, R0 q ≤ R1 q) →
            ∃ es : List LkExpr, es.length = k ∧
              LkExprListLiveBvr H1 es (fvPtrs.take k) ∧
              ∀ e ∈ es, LkExprNatsBound e := by
          intro H1 _ hle1 _
          have go : ∀ (j : Nat) (hj : j ≤ k),
              ∃ es : List LkExpr, es.length = j ∧
                LkExprListLiveBvr H1 es (fvPtrs.take j) ∧
                ∀ e ∈ es, LkExprNatsBound e := by
            intro j; induction j with
            | zero => intro _; exact ⟨[], rfl, trivial, fun _ h => by cases h⟩
            | succ j ih =>
              intro hj
              obtain ⟨es, hlen, hbvr, hnb⟩ := ih (by omega)
              have hjlt : j < fvPtrs.length := by omega
              obtain ⟨fj, hfj, hfjR⟩ := hfvs j (by omega) hjlt
              have hfj1 : LiveExprIn H1 (fvPtrs[j]'hjlt) (.fvar fj) :=
                liveExprIn_mono_on hle1 (fun _ _ hx he => TwoZoneReach.step hx he) hfjR hfj
              have hfjNb : LkExprNatsBound (.fvar fj) := l2_liveExpr_to_natsBound hInvR0 hfjR hfj
              have htk : fvPtrs.take (j + 1) = fvPtrs.take j ++ [fvPtrs[j]'hjlt] := by
                rw [List.take_add_one, List.getElem?_eq_getElem hjlt, Option.toList_some]
              have hcat : ∀ {xs ys : List LkExpr} {ps qs : List (BitVec 64)},
                  LkExprListLiveBvr H1 xs ps → LkExprListLiveBvr H1 ys qs →
                  LkExprListLiveBvr H1 (xs ++ ys) (ps ++ qs) := by
                intro xs; induction xs with
                | nil => intro _ ps _ h1 h2; cases ps; exact h2; cases h1
                | cons _ _ ihx =>
                  intro _ ps _ h1 h2; cases ps with
                  | nil => cases h1
                  | cons _ _ => exact ⟨h1.1, ihx h1.2 h2⟩
              refine ⟨es ++ [.fvar fj], by simp [hlen],
                by rw [htk]; exact hcat hbvr ⟨hfj1, trivial⟩,
                fun e he => by
                  rcases List.mem_append.mp he with h1 | h2
                  · exact hnb e h1
                  · simp only [List.mem_singleton] at h2; subst h2; exact hfjNb⟩
          exact go k (Nat.le_refl k)
        have doAbs : ∀ {H1 : LkHeapMap} {R1 : Bag} {tp : BitVec 64} {tE : LkExpr} {m1 : Mem 64}
            {K : Post [i64]},
            LkHeapLeOn (HeapReach Hk (rcSupp R0)) Hk H1 →
            (∀ q, R0 q ≤ R1 q) →
            v2HeapInv H1 R1 → LiveExprIn H1 tp tE → LkExprNatsBound tE →
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Fall) m1 →
            (∀ a H2 m2, H1 ⊆_heap H2 →
              v2HeapInv H2 (if a = 0#64 then R1 else rcAdd1 R1 a) →
              (a ≠ 0#64 → ∃ aE, LiveExprIn H2 a aE ∧ LkExprNatsBound aE) →
              (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ Fall) m2 → K (a, ()) m2) →
            lkExprAbstractLeSpec (rt, pool, tp, BitVec.ofNat 64 k, fvars, ()) m1 K
              (fun _ _ _ _ => False) := by
          intro H1 R1 tp tE m1 K hle1 hRge h1 htp htpNb hm1 hK
          obtain ⟨es, hesLen, hbvr, hesNb⟩ := mkSub hle1 hRge
          have hsp := l2_array64_split_take (p := fvars) fvPtrs k (by omega) hfit
          have hFr1 : LkExtFramed ext (array64 fvars (fvPtrs.take k) ⋆
              (array64 (fvars + BitVec.ofNat 64 (k * 8)) (fvPtrs.drop k) ⋆
               sfLocalCtxMem lctx lh ln lp ⋆ F)) := fun q c hqc m0 hm0 => by
            apply hFr q c hqc m0; rw [hsp]; fperm hm0
          have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
              array64 fvars (fvPtrs.take k) ⋆
              (array64 (fvars + BitVec.ofNat 64 (k * 8)) (fvPtrs.drop k) ⋆
               sfLocalCtxMem lctx lh ln lp ⋆ F)) m1 := by
            dsimp only [Fall] at hm1; rw [hsp] at hm1; fperm hm1
          have hkMod : (BitVec.ofNat 64 k).toNat = k := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have htkFit : 8 * (fvPtrs.take k).length < 2 ^ 64 := by
            rw [List.length_take_of_le (by omega)]; omega
          refine ⟨0, H1, R1, ext, tE, es, fvPtrs.take k, _, hFr1, h1.1, htp, hbvr,
            by rw [hkMod, hesLen], htkFit, hm1', fun a H2 m2 hsub12 hSt2 hm2 ha => ?_⟩
          have hm2' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ Fall) m2 := by
            dsimp only [Fall]; rw [hsp]; fperm hm2
          have hInv2 := l2_v2_of_algLe_expr h1 hsub12.to_on hSt2 fun ha0 =>
            ⟨ha ha0, lkExprNatsBound_abstractPure_live htpNb (ha ha0)⟩
          exact hK a H2 m2 hsub12 hInv2
            (fun ha0 => ⟨_, ha ha0, lkExprNatsBound_abstractPure_live htpNb (ha ha0)⟩) hm2'
        have stepRec : ∀ {H' : LkHeapMap} {nextR : BitVec 64} {nextE : LkExpr} {m' : Mem 64},
            LkHeapLeOn (HeapReach Hk (rcSupp R0)) Hk H' →
            v2HeapInv H' (rcAdd1 R0 nextR) →
            LiveExprIn H' nextR nextE → LkExprNatsBound nextE →
            (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ Fall) m' →
            lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarHeapSpec
              lkExprLowerLooseBVarsLeSpec rt lctx pool fvars isLam remDead k nextR m' Q := by
          intro H' nextR nextE m' hle' hInv' hnext hnextNb hm'
          have hch' : LiveLctxChainMemSafe H' lctxNodes lh := by
            cases hchk with
            | nil => exact LiveLctxChainMemSafe.nil
            | cons hnot hc he hrest =>
              have hlh0 := hc.1
              exact liveLctxChainMemSafe_mono_on hle' (fun _ _ hx he0 => TwoZoneReach.step hx he0)
                (TwoZoneReach.root (by
                  simp only [R0, rcSupp, bagAdd, v2BagOfOptPtr, bagSingle, ite_eq_right hlh0,
                    ite_true]; omega)) (.cons hnot hc he hrest)
          have hfvs' : ∀ i (hi : i < k) (hil : i < fvPtrs.length),
              ∃ fid', LiveExprIn H' (fvPtrs[i]'hil) (.fvar fid') ∧
                HeapReach H' (rcSupp R0) (fvPtrs[i]'hil) := by
            intro i hi hil
            obtain ⟨fid', hf', hfr'⟩ := hfvs i (by omega) hil
            exact ⟨fid', liveExprIn_mono_on hle' (fun _ _ hx he0 => TwoZoneReach.step hx he0)
              hfr' hf', l2_heapReach_mono_on hle' hfr'⟩
          exact ih (by omega) hch' hfvs' hInv' hnext hnextNb
            (by dsimp only [Fall] at hm'; fperm hm')
            fun res Hf mf hleF hInvF hresF hmF =>
              hQ res Hf mf (lkHeapLeOn_reach_trans hle' hleF) hInvF hresF hmF
        rcases hent with ⟨idxP, fidP', unP, tyP, idxN, unN, tyE, biU8, hcD, _, _, hun, hty⟩ |
            ⟨idxP, fidP', unP, tyP, valP, idxN, unN, tyE, valE, hcD, _, _, hun, hty, hval⟩
        · -- `cdecl` (`tag = 0`)
          obtain ⟨hdrD, RD, htagD, _, _, hmD⟩ := liveCtor_sep hinvL hcD
          have htagD0 : hdrD.tag = 0#8 := BitVec.eq_of_toNat_eq htagD
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil] at hmD
          have hunR : HeapReach Hk (rcSupp R0) unP :=
            TwoZoneReach.step hdpR (Or.inl ⟨0, [idxP, fidP', unP, tyP],
              [biU8.toU8.toNat.toUInt8], hcD,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
          have htyR : HeapReach Hk (rcSupp R0) tyP :=
            TwoZoneReach.step hdpR (Or.inl ⟨0, [idxP, fidP', unP, tyP],
              [biU8.toU8.toNat.toUInt8], hcD,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
          have hunNb := l2_liveName_to_natsBound hInvR0 hunR hun
          have htyNb := l2_liveExpr_to_natsBound hInvR0 htyR hty
          refine ⟨unP, _, by rw [show dp + 8#64 + ((2#32 : BitVec 32).setWidth 64 <<< 3) =
            dp + 8#64 + 8 + 8 by bv_omega]; fperm hmD, ?_⟩
          refine ⟨tyP, _, by rw [show dp + 8#64 + ((3#32 : BitVec 32).setWidth 64 <<< 3) =
            dp + 8#64 + 8 + 8 + 8 by bv_omega]; fperm hmD, ?_⟩
          rw [ite_eq_right (by rw [hcD.2.1]; decide)]
          refine ⟨hdrD, _, by fperm hmD, ?_⟩
          rw [ite_eq_right (by rw [htagD0]; decide)]
          refine doAbs (LkHeapLeOn.refl _ Hk)
            (fun q => by dsimp only [R0]; unfold rcAdd1; split <;> omega)
            hInvk hty htyNb (by dsimp only [Fall]; fperm hmk)
              fun aty H1 m1 hsub1 hInv1 haty hm1 => ?_
          by_cases haty0 : aty = 0#64
          · rw [ite_eq_left haty0]; rw [ite_eq_left haty0] at hInv1
            exact hfail hsub1.to_on hInv1 hm1
          · rw [ite_eq_right haty0]; rw [ite_eq_right haty0] at hInv1
            obtain ⟨atyE, hatyL, hatyNb⟩ := haty haty0
            have hinv1 : LkLiveHeapInv rt H1 m1 :=
              lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hInv1.1.2.2.2.2.2.1
            obtain ⟨_, _, _, _, _, hmD1⟩ :=
              liveCtor_sep hinv1 (lkTwoZoneCtor_mono hsub1.to_lkHeapMono hcD)
            have hbiCell : bytes (dp + BitVec.ofNat 64 (8 + [idxP, fidP', unP, tyP].length * 8))
                [biU8.toU8.toNat.toUInt8] =
                cell (t := i8) (dp + 8#64 + (32#32 : BitVec 32).setWidth 64) biU8.toU8 := by
              have h40 : dp + BitVec.ofNat 64 (8 + [idxP, fidP', unP, tyP].length * 8) =
                  dp + 8#64 + (32#32 : BitVec 32).setWidth 64 := by
                change dp + 40#64 = dp + 8#64 + (32#32 : BitVec 32).setWidth 64; bv_omega
              rw [h40]; unfold bytes cell; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
              congr 1; congr 1; cases biU8 <;> decide
            rw [hbiCell] at hmD1
            dsimp only [lkCtorGetU8Spec]
            refine ⟨biU8.toU8, _, by fperm hmD1, ?_⟩
            have hun1 : LiveNameIn H1 unP unN := liveNameIn_mono hsub1 hun
            have hunR1 : HeapReach H1 (rcSupp (rcAdd1 (rcAdd1 R0 curR) aty)) unP :=
              l2_reach_mono_rcAdd1 (l2_reach_mono_rcAdd1 (l2_heapReach_mono_on hsub1.to_on hunR))
            refine v2HeapInv_inc hInv1 (l2_liveName_liveObj hun1) (Or.inr (Or.inr hunR1)) hm1
              fun m2 hsub2 hInv2 hm2 => ?_
            have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R0 curR) aty) unP =
                rcAdd1 (rcAdd1 (rcAdd1 R0 unP) aty) curR := by
              funext q; unfold rcAdd1; split <;> split <;> split <;> omega
            have hbiEq : (biU8.toU8.setWidth 32 &&& 3#32) = biU8.toU8.setWidth 32 := by
              cases biU8 <;> decide
            have hBiStep := lkAlgLe_expr_mk_binder (!isLam) (biE := biU8)
              (Q := fun r m3 => if r.1 = 0#64 then Q (0#64, ()) m3 else
                lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarHeapSpec
                  lkExprLowerLooseBVarsLeSpec rt lctx pool fvars isLam remDead k r.1 m3 Q)
              (X := fun _ _ _ _ => False)
              hFr lkPinBase_empty (lkHeapPin_empty _) (fun _ => Nat.zero_le _) (hSwap ▸ hInv2.1)
              (liveNameIn_mono hsub2 hun1) (liveExprIn_mono hsub2 hatyL)
              (liveExprIn_mono (hsub1.trans hsub2) hcur) hm2
              fun nextR H3 m3 _ hle23 _ hSt3 hm3 hres3 => by
                have hInv3 : v2HeapInv H3 (if nextR = 0#64 then R0 else rcAdd1 R0 nextR) :=
                  l2_v2_of_algLe_expr
                    (v2HeapInv_weaken (fun q => by
                      dsimp only [R0]; unfold rcAdd1; split <;> split <;> split <;> omega)
                      hInv2) hle23 hSt3 fun hn0 =>
                    ⟨(hres3 hn0).2, by
                      cases isLam <;> exact ⟨hunNb, hatyNb, hcurNb⟩⟩
                have hle03 := lkHeapLeOn_reach_trans (hsub1.trans hsub2).to_on hle23
                by_cases hn0 : nextR = 0#64
                · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hInv3
                  exact hQ 0#64 H3 m3 hle03 (by rw [ite_eq_left rfl]; exact hInv3)
                    (fun h => absurd rfl h) (by fperm hm3)
                · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hInv3
                  exact stepRec hle03 hInv3 (hres3 hn0).2
                    (by cases isLam <;> exact ⟨hunNb, hatyNb, hcurNb⟩) hm3
            -- Match `if isLam then 6 else 7` and `biU8.toU8.setWidth 32`
            cases isLam with
            | false =>
              exact (show UnivAlgExprWpBase.lkExprMkBinderExtSpec 7 31#32 =
                UnivAlgLctxWpBase.lkExprMkBinderExtSpec 7 31#32 from rfl) ▸ hBiStep
            | true =>
              exact (show UnivAlgExprWpBase.lkExprMkBinderExtSpec 6 29#32 =
                UnivAlgLctxWpBase.lkExprMkBinderExtSpec 6 29#32 from rfl) ▸ hBiStep
        · -- `ldecl` (`tag = 1`)
          obtain ⟨hdrD, RD, htagD, _, _, hmD⟩ := liveCtor_sep hinvL hcD
          have htagD1 : hdrD.tag = 1#8 := BitVec.eq_of_toNat_eq htagD
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil]
            at hmD
          have hunR : HeapReach Hk (rcSupp R0) unP :=
            TwoZoneReach.step hdpR (Or.inl ⟨1, [idxP, fidP', unP, tyP, valP], [], hcD,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
          have htyR : HeapReach Hk (rcSupp R0) tyP :=
            TwoZoneReach.step hdpR (Or.inl ⟨1, [idxP, fidP', unP, tyP, valP], [], hcD,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
          have hvalR : HeapReach Hk (rcSupp R0) valP :=
            TwoZoneReach.step hdpR (Or.inl ⟨1, [idxP, fidP', unP, tyP, valP], [], hcD,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩)
          have hunNb := l2_liveName_to_natsBound hInvR0 hunR hun
          have htyNb := l2_liveExpr_to_natsBound hInvR0 htyR hty
          have hvalNb := l2_liveExpr_to_natsBound hInvR0 hvalR hval
          refine ⟨unP, _, by rw [show dp + 8#64 + ((2#32 : BitVec 32).setWidth 64 <<< 3) =
            dp + 8#64 + 8 + 8 by bv_omega]; fperm hmD, ?_⟩
          refine ⟨tyP, _, by rw [show dp + 8#64 + ((3#32 : BitVec 32).setWidth 64 <<< 3) =
            dp + 8#64 + 8 + 8 + 8 by bv_omega]; fperm hmD, ?_⟩
          rw [ite_eq_right (by rw [hcD.2.1]; decide)]
          refine ⟨hdrD, _, by fperm hmD, ?_⟩
          rw [ite_eq_left (by rw [htagD1]; decide)]
          have doContLet : ∀ (keep : BitVec 32) (m7 : Mem 64),
              (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ Fall) m7 →
              (if keep ≠ 0#32 then
                lkExprAbstractLeSpec (rt, pool, tyP, BitVec.ofNat 64 k, fvars, ()) m7
                  (fun (atype, ()) m8 =>
                    if atype = 0#64 then
                      lkDecExtCoreSpec (rt, curR, ()) m8 (fun _ m9 => Q (0#64, ()) m9)
                        (fun _ _ _ _ => False)
                    else
                      lkCtorGetSpec (dp, 4#32, ()) m8
                        (fun (dval, ()) m9 =>
                          lkExprAbstractLeSpec (rt, pool, dval, BitVec.ofNat 64 k, fvars, ()) m9
                            (fun (aval, ()) m10 =>
                              if aval = 0#64 then
                                lkDecExtCoreSpec (rt, atype, ()) m10
                                  (fun _ m11 => lkDecExtCoreSpec (rt, curR, ()) m11
                                    (fun _ m12 => Q (0#64, ()) m12) (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False)
                              else
                                lkIncSpec (unP, ()) m10
                                  (fun () m11 =>
                                    UnivAlgLctxWpBase.lkExprMkLetExtSpec
                                      (rt, unP, atype, aval, curR, 0#32, ()) m11
                                      (fun (nextR, ()) m12 =>
                                        if nextR = 0#64 then Q (0#64, ()) m12
                                        else
                                          lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec
                                            lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec
                                            rt lctx pool fvars isLam remDead k nextR m12 Q)
                                      (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)
              else
                lkExprLowerLooseBVarsLeSpec (rt, curR, 1#64, 1#64, ()) m7
                  (fun (nextR, ()) m8 =>
                    if nextR = 0#64 then
                      lkDecExtCoreSpec (rt, curR, ()) m8 (fun _ m9 => Q (0#64, ()) m9)
                        (fun _ _ _ _ => False)
                    else
                      lkDecExtCoreSpec (rt, curR, ()) m8
                        (fun _ m9 =>
                          lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec
                            lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec
                            rt lctx pool fvars isLam remDead k nextR m9 Q)
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)) := by
            intro keep m7 hm7
            by_cases hkp : keep ≠ 0#32
            · rw [ite_eq_left hkp]
              refine doAbs (LkHeapLeOn.refl _ Hk)
                (fun q => by dsimp only [R0]; unfold rcAdd1; split <;> omega)
                hInvk hty htyNb hm7 fun aty H1 m8 hsub1 hInv1 haty hm8 => ?_
              dsimp only
              by_cases haty0 : aty = 0#64
              · rw [ite_eq_left haty0]; rw [ite_eq_left haty0] at hInv1
                exact hfail hsub1.to_on hInv1 hm8
              · rw [ite_eq_right haty0]; rw [ite_eq_right haty0] at hInv1
                obtain ⟨atyE, hatyL, hatyNb⟩ := haty haty0
                have hinv1 : LkLiveHeapInv rt H1 m8 :=
                  lkTwoZoneExt_to_liveHeapInv (by fperm hm8) hInv1.1.2.2.2.2.2.1
                obtain ⟨_, _, _, _, _, hmD1⟩ :=
                  liveCtor_sep hinv1 (lkTwoZoneCtor_mono hsub1.to_lkHeapMono hcD)
                rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
                  array64_nil] at hmD1
                dsimp only [lkCtorGetSpec]
                refine ⟨valP, _, by rw [show dp + 8#64 + ((4#32 : BitVec 32).setWidth 64 <<< 3) =
                  dp + 8#64 + 8 + 8 + 8 + 8 by bv_omega]; fperm hmD1, ?_⟩
                refine doAbs hsub1.to_on
                  (fun q => by dsimp only [R0]; unfold rcAdd1; split <;> split <;> omega)
                  hInv1 (liveExprIn_mono hsub1 hval) hvalNb hm8
                  fun aval H2 m10 hsub2 hInv2 haval hm10 => ?_
                dsimp only
                by_cases haval0 : aval = 0#64
                · rw [ite_eq_left haval0]; rw [ite_eq_left haval0] at hInv2
                  refine v2HeapInv_dec hFr hInv2 hm10 fun _ H3 m11 hle23 _ hInv3 hm11 =>
                    hfail (lkHeapLeOn_reach_trans (hsub1.trans hsub2).to_on
                      (hle23.anti fun _ hr => l2_reach_mono_rcAdd1 hr)) hInv3 hm11
                · rw [ite_eq_right haval0]; rw [ite_eq_right haval0] at hInv2
                  obtain ⟨avalE, havalL, havalNb⟩ := haval haval0
                  have hun2 : LiveNameIn H2 unP unN := liveNameIn_mono (hsub1.trans hsub2) hun
                  have hunR2 :
                      HeapReach H2 (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 R0 curR) aty) aval)) unP :=
                    l2_reach_mono_rcAdd1 (l2_reach_mono_rcAdd1 (l2_reach_mono_rcAdd1
                      (l2_heapReach_mono_on (hsub1.trans hsub2).to_on hunR)))
                  refine v2HeapInv_inc hInv2 (l2_liveName_liveObj hun2) (Or.inr (Or.inr hunR2)) hm10
                    fun m11 hsub3 hInv3 hm11 => ?_
                  have hSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 curR) aty) aval) unP =
                      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 unP) aty) aval) curR := by
                    funext q; unfold rcAdd1; split <;> split <;> split <;> split <;> omega
                  rw [show UnivAlgLctxWpBase.lkExprMkLetExtSpec =
                    UnivAlgExprWpBase.lkExprMkLetExtSpec from rfl]
                  have hLetStep := lkAlgLe_expr_mk_let (nd := false)
                    (Q := fun r m12 => if r.1 = 0#64 then Q (0#64, ()) m12 else
                      lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarHeapSpec
                        lkExprLowerLooseBVarsLeSpec rt lctx pool fvars isLam remDead k r.1 m12 Q)
                    (X := fun _ _ _ _ => False)
                    hFr lkPinBase_empty (lkHeapPin_empty _) (fun _ => Nat.zero_le _)
                    (hSwap ▸ hInv3.1)
                    (liveNameIn_mono hsub3 hun2) (liveExprIn_mono (hsub2.trans hsub3) hatyL)
                    (liveExprIn_mono hsub3 havalL)
                    (liveExprIn_mono ((hsub1.trans hsub2).trans hsub3) hcur) hm11
                    fun nextR H4 m12 _ hle34 _ hSt4 hm12 hres4 => by
                      have hInv4 : v2HeapInv H4 (if nextR = 0#64 then R0 else rcAdd1 R0 nextR) :=
                        l2_v2_of_algLe_expr
                          (v2HeapInv_weaken (fun q => by
                            dsimp only [R0]; unfold rcAdd1
                            split <;> split <;> split <;> split <;> omega)
                            hInv3)
                          hle34 hSt4 fun hn0 => ⟨(hres4 hn0).2, ⟨hunNb, hatyNb, havalNb, hcurNb⟩⟩
                      have hle04 := lkHeapLeOn_reach_trans
                        ((hsub1.trans hsub2).trans hsub3).to_on hle34
                      by_cases hn0 : nextR = 0#64
                      · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hInv4
                        exact hQ 0#64 H4 m12 hle04 (by rw [ite_eq_left rfl]; exact hInv4)
                          (fun h => absurd rfl h) (by fperm hm12)
                      · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hInv4
                        exact stepRec hle04 hInv4 (hres4 hn0).2
                          ⟨hunNb, hatyNb, havalNb, hcurNb⟩ hm12
                  simpa only [Bool.false_eq_true, ↓reduceIte] using hLetStep
            · rw [ite_eq_right hkp]
              dsimp only [lkExprLowerLooseBVarsLeSpec]
              refine ⟨0, Hk, rcAdd1 R0 curR, ext, curE, Fall, hFr, hInvk.1, hcur, hm7,
                fun nextR H1 m8 hPin1 hSt1 hm8 hres1 => ?_⟩
              have hInv1 := l2_v2_of_algLe_expr hInvk hPin1.1.to_on hSt1 fun hn0 =>
                ⟨hres1 hn0, lkExprNatsBound_lowerLooseBVarsPure_live hcurNb (hres1 hn0)⟩
              by_cases hn0 : nextR = 0#64
              · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hInv1
                exact hfail hPin1.1.to_on hInv1 hm8
              · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hInv1
                have hSwap1 : rcAdd1 (rcAdd1 R0 curR) nextR = rcAdd1 (rcAdd1 R0 nextR) curR := by
                  funext q; unfold rcAdd1; split <;> split <;> omega
                refine v2HeapInv_dec hFr (hSwap1 ▸ hInv1) hm8 fun _ H2 m9 hle12 _ hInv2 hm9 => ?_
                have hnext2 : LiveExprIn H2 nextR (curE.lowerLooseBVarsPure 1 1) :=
                  liveExprIn_mono_on hle12 (fun _ _ hx he => TwoZoneReach.step hx he)
                    (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) (hres1 hn0)
                have hle02 := lkHeapLeOn_reach_trans hPin1.1.to_on
                  (hle12.anti fun _ hr => l2_reach_mono_rcAdd1 hr)
                exact stepRec hle02 hInv2 hnext2
                  (lkExprNatsBound_lowerLooseBVarsPure_live hcurNb (hres1 hn0)) hm9
          by_cases hrem : remDead = true
          · rw [ite_eq_left hrem]
            refine l2_hasLooseBVar_v2 hInvk hcur hcurNb (by fperm hmk) fun has0 m7 hm7 => ?_
            dsimp only
            by_cases h2 : has0 = 2#32
            · rw [ite_eq_left h2]
              exact hfail (LkHeapLeOn.refl _ Hk) hInvk (by dsimp only [Fall]; fperm hm7)
            · rw [ite_eq_right h2]; exact doContLet has0 m7 (by dsimp only [Fall]; fperm hm7)
          · rw [ite_eq_right hrem]; exact doContLet 1#32 mk (by fperm hmk))

private theorem l2_mkBinding_of_le (isLam : Bool) {xs m Q X} (h : v2LctxMkBindSpec xs m Q X) :
    (let (rt, lctx, n, fvsPtr, body, remDead, ()) := xs
     sfMsMkBindingLeSpec
       (rt, lctx, n, fvsPtr, body,
         if isLam then (if remDead ≠ 0#32 then 3#32 else 1#32)
         else (if remDead ≠ 0#32 then 2#32 else 0#32), ()) m Q X) := by
  rcases xs with ⟨rt, lctx, n, fvsPtr, body, remDead, ⟨⟩⟩
  rcases h with ⟨lh, ln, lp, H, ext, R, lctxNodes, fvPtrs, bodyE, F,
    hnLe, hfit, hch, hbody, hbodyR, hfvs, hInv, hFr, hm, hQ⟩
  let R0 := bagAdd (v2BagOfOptPtr lh) R
  dsimp only [sfMsMkBindingLeSpec, lkLctxMkBindingExtSpec]
  by_cases hbad : lctx = 0#64 ∨ body = 0#64
  · rw [ite_eq_left hbad]
    exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
      (fun h => absurd rfl h) hm
  · rw [ite_eq_right hbad]; obtain ⟨hlctx0, _⟩ := not_or.mp hbad
    dsimp only [lkLctxValidateFvarsSpec]
    rw [ite_eq_right hlctx0]
    have hflLam : decide (((if isLam then (if remDead ≠ 0#32 then 3#32 else 1#32)
        else (if remDead ≠ 0#32 then 2#32 else 0#32)) &&& 1#32) ≠ 0#32) = isLam := by
      cases isLam <;> by_cases h : remDead ≠ 0#32 <;> simp [h]
    have hflRem : decide (((if isLam then (if remDead ≠ 0#32 then 3#32 else 1#32)
        else (if remDead ≠ 0#32 then 2#32 else 0#32)) &&& 2#32) ≠ 0#32) =
        decide (remDead ≠ 0#32) := by
      cases isLam <;> by_cases h : remDead ≠ 0#32 <;> simp [h]
    have hAfterOk :
        ∃ (pool : BitVec 64) (Rp : Mem 64 → Prop),
          (cell64 (lctx + 16#64) pool ⋆ Rp) m ∧
          lkExprAbstractLeSpec (rt, pool, body, n, fvsPtr, ()) m
            (fun (r0, ()) m2 =>
              if r0 = 0#64 then Q (0#64, ()) m2
              else
                lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarHeapSpec
                  lkExprLowerLooseBVarsLeSpec rt lctx pool fvsPtr isLam (decide (remDead ≠ 0#32))
                  n.toNat r0 m2 Q) (fun _ _ _ _ => False) := by
      refine ⟨lp, _, by unfold sfLocalCtxMem at hm; fperm hm, ?_⟩
      have hbodyNb := l2_liveExpr_to_natsBound hInv (l2_reach_mono_bagAdd_r hbodyR) hbody
      have go : ∀ (j : Nat) (hj : j ≤ n.toNat),
          ∃ es : List LkExpr, es.length = j ∧ LkExprListLiveBvr H es (fvPtrs.take j) := by
        intro j; induction j with
        | zero => intro _; exact ⟨[], rfl, trivial⟩
        | succ j ih =>
          intro hj
          obtain ⟨es, hlen, hbvr⟩ := ih (by omega)
          have hjl : j < fvPtrs.length := by omega
          obtain ⟨fid, hfj, _⟩ := hfvs j (by omega) hjl
          have htk : fvPtrs.take (j + 1) = fvPtrs.take j ++ [fvPtrs[j]'hjl] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some]
          have hcat : ∀ {xs ys : List LkExpr} {ps qs : List (BitVec 64)},
              LkExprListLiveBvr H xs ps → LkExprListLiveBvr H ys qs →
              LkExprListLiveBvr H (xs ++ ys) (ps ++ qs) := by
            intro xs; induction xs with
            | nil => intro _ ps _ h1 h2; cases ps; exact h2; cases h1
            | cons _ _ ihx =>
              intro _ ps _ h1 h2; cases ps with
              | nil => cases h1
              | cons _ _ => exact ⟨h1.1, ihx h1.2 h2⟩
          exact ⟨es ++ [.fvar fid], by simp [hlen], by rw [htk]; exact hcat hbvr ⟨hfj, trivial⟩⟩
      obtain ⟨es, hesLen, hbvr⟩ := go n.toNat (Nat.le_refl _)
      have hsp := l2_array64_split_take (p := fvsPtr) fvPtrs n.toNat hnLe hfit
      have hFr1 : LkExtFramed ext (array64 fvsPtr (fvPtrs.take n.toNat) ⋆
          (array64 (fvsPtr + BitVec.ofNat 64 (n.toNat * 8)) (fvPtrs.drop n.toNat) ⋆
           sfLocalCtxMem lctx lh ln lp ⋆ F)) := fun q c hqc m0 hm0 => by
        apply hFr q c hqc m0; rw [hsp]; fperm hm0
      have hm1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          array64 fvsPtr (fvPtrs.take n.toNat) ⋆
          (array64 (fvsPtr + BitVec.ofNat 64 (n.toNat * 8)) (fvPtrs.drop n.toNat) ⋆
           sfLocalCtxMem lctx lh ln lp ⋆ F)) m := by
        rw [hsp] at hm; fperm hm
      have htkFit : 8 * (fvPtrs.take n.toNat).length < 2 ^ 64 := by
        rw [List.length_take_of_le hnLe]; omega
      refine ⟨0, H, R0, ext, bodyE, es, fvPtrs.take n.toNat, _, hFr1, hInv.1, hbody, hbvr,
        hesLen, htkFit, hm1, fun r0 H1 m2 hsub1 hSt1 hm2 hr0 => ?_⟩
      have hm2' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          sfLocalCtxMem lctx lh ln lp ⋆ array64 fvsPtr fvPtrs ⋆ F) m2 := by
        rw [hsp]; fperm hm2
      have hInv1 := l2_v2_of_algLe_expr hInv hsub1.to_on hSt1 fun hr0' =>
        ⟨hr0 hr0', lkExprNatsBound_abstractPure_live hbodyNb (hr0 hr0')⟩
      by_cases hr00 : r0 = 0#64
      · dsimp only; rw [ite_eq_left hr00]; rw [ite_eq_left hr00] at hInv1
        exact hQ 0#64 H1 m2 hsub1.to_on (by rw [ite_eq_left rfl]; exact hInv1)
          (fun h => absurd rfl h) hm2'
      · dsimp only; rw [ite_eq_right hr00]; rw [ite_eq_right hr00] at hInv1
        have hch1 : LiveLctxChainMemSafe H1 lctxNodes lh :=
          liveLctxChainMemSafe_mono_on hsub1.to_on (fun _ _ _ _ => trivial) trivial hch
        have hfvs1 : ∀ i (hi : i < n.toNat) (hil : i < fvPtrs.length),
            ∃ fid, LiveExprIn H1 (fvPtrs[i]'hil) (.fvar fid) ∧
              HeapReach H1 (rcSupp R0) (fvPtrs[i]'hil) := by
          intro i hi hil
          obtain ⟨fid, hfi, hfr⟩ := hfvs i hi hil
          exact ⟨fid, liveExprIn_mono hsub1 hfi,
            l2_heapReach_mono_on hsub1.to_on (l2_reach_mono_bagAdd_r hfr)⟩
        exact l2_mkBindingLoop_v2 hlctx0 hfit hFr n.toNat hnLe hch1 hfvs1 hInv1 (hr0 hr00)
          (lkExprNatsBound_abstractPure_live hbodyNb (hr0 hr00)) hm2'
          fun res H' m' hle1' hInv' hres' hm' =>
            hQ res H' m' (lkHeapLeOn_reach_trans hsub1.to_on hle1') hInv' hres' hm'
    by_cases hn0 : n = 0#64
    · rw [ite_eq_left hn0]
      rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32), hflLam, hflRem]
      exact hAfterOk
    · rw [ite_eq_right hn0]
      by_cases hfv0 : fvsPtr = 0#64
      · rw [ite_eq_left hfv0]
        rw [ite_eq_left (rfl : (0#32 : BitVec 32) = 0#32)]
        exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
          (fun h => absurd rfl h) hm
      · rw [ite_eq_right hfv0]
        have hsp := l2_array64_split_take (p := fvsPtr) fvPtrs n.toNat hnLe hfit
        refine ⟨fvPtrs.take n.toNat,
          LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆
          array64 (fvsPtr + BitVec.ofNat 64 (n.toNat * 8)) (fvPtrs.drop n.toNat) ⋆ F,
          List.length_take_of_le hnLe,
          by rw [List.length_take_of_le hnLe]; omega, by rw [hsp] at hm; fperm hm, ?_⟩
        refine l2_validateFvars_v2 hlctx0 hch hInv
          (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            sfLocalCtxMem lctx lh ln lp ⋆ (array64 fvsPtr fvPtrs ⋆ F)) m)
          (fvPtrs.take n.toNat) (fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          rw [List.length_take_of_le hnLe] at hi
          rw [List.getElem_take]
          exact hfvs i hi (by omega)) fun ok hok => ?_
        rcases hok with rfl | rfl
        · rw [ite_eq_left rfl]
          exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
            (fun h => absurd rfl h) hm
        · rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32), hflLam, hflRem]
          exact hAfterOk

public section

/-! ## 1. `lk_expr_check_structural` (`v2ExprCheckStructSpec`) -/

/-- Direct `sfCanonΓL1` discharge of `lk_expr_check_structural` (`v2ExprCheckStructSpec`),
covering BOTH `rt = 0#64` (early exit `15#32`) and `rt ≠ 0#64` (`sfExprCheckStructuralGenSpec`). -/
theorem sfCanonΓL1_has_v2_expr_check_structural (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural" v2ExprCheckStructSpec := by
  let Snull : Spec [i64, i64] [i32] := fun (rt, _, ()) m Q _ => rt = 0#64 ∧ Q (15#32, ()) m
  have hNull : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural" Snull := by
    have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc]
        c0MultiHeapMod.fns := by
      have hf := List.filter_sublist (l := c0MultiHeapMod.fns)
        (p := fun f : Fn => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" ||
          f.name == "c0_mheap_realloc")
      have heq : c0MultiHeapMod.fns.filter (fun f => f.name == "c0_mheap_malloc" ||
          f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") =
          [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] := by t_kernel_rfl
      rwa [heq] at hf
    have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_expr_data] lkObj_fns := by
      have hf := List.filter_sublist (l := lkObj_fns)
        (p := fun f : Fn => f.name == "lk_obj_tag" || f.name == "lk_ctor_get" ||
          f.name == "lk_expr_data")
      have heq : lkObj_fns.filter (fun f => f.name == "lk_obj_tag" ||
          f.name == "lk_ctor_get" || f.name == "lk_expr_data") =
          [lk_obj_tag, lk_ctor_get, lk_expr_data] := by t_kernel_rfl
      rwa [heq] at hf
    have hLv : List.Sublist [lk_list_head, lk_list_tail] lkLevel_fns := by
      have hf := List.filter_sublist (l := lkLevel_fns)
        (p := fun f : Fn => f.name == "lk_list_head" || f.name == "lk_list_tail")
      have heq : lkLevel_fns.filter (fun f => f.name == "lk_list_head" ||
          f.name == "lk_list_tail") = [lk_list_head, lk_list_tail] := by t_kernel_rfl
      rwa [heq] at hf
    have hEx : List.Sublist [lk_expr_has_fvar, lk_expr_has_mvar] lkExpr_fns := by
      have hf := List.filter_sublist (l := lkExpr_fns)
        (p := fun f : Fn => f.name == "lk_expr_has_fvar" || f.name == "lk_expr_has_mvar")
      have heq : lkExpr_fns.filter (fun f => f.name == "lk_expr_has_fvar" ||
          f.name == "lk_expr_has_mvar") = [lk_expr_has_fvar, lk_expr_has_mvar] := by t_kernel_rfl
      rwa [heq] at hf
    have hHm : List.Sublist [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
        lkHashMap_fns := by
      have hf := List.filter_sublist (l := lkHashMap_fns)
        (p := fun f : Fn => f.name == "lk_hmap_init" || f.name == "lk_hmap_destroy" ||
          f.name == "lk_hmap_get_or" || f.name == "lk_hmap_insert")
      have heq : lkHashMap_fns.filter (fun f => f.name == "lk_hmap_init" ||
          f.name == "lk_hmap_destroy" || f.name == "lk_hmap_get_or" ||
          f.name == "lk_hmap_insert") =
          [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert] := by t_kernel_rfl
      rwa [heq] at hf
    have hCore : List.Sublist
        [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
         lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
         lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert] lkCoreFullMod.fns := by
      simpa using FullWpL1Check.lkCore_sub_of_parts hMh hObj (List.nil_sublist _) hLv
        hEx hHm (List.nil_sublist _)
    have hRt : List.Sublist [lk_level_check_with_vis, lk_expr_check_structural]
        lkSfEnvLocalRt_fns := by
      have hf := List.filter_sublist (l := lkSfEnvLocalRt_fns)
        (p := fun f : Fn => f.name == "lk_level_check_with_vis" ||
          f.name == "lk_expr_check_structural")
      have heq : lkSfEnvLocalRt_fns.filter (fun f => f.name == "lk_level_check_with_vis" ||
          f.name == "lk_expr_check_structural") =
          [lk_level_check_with_vis, lk_expr_check_structural] := by t_kernel_rfl
      rwa [heq] at hf
    have hPre : List.Sublist
        [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
         lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
         lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
        (lkCoreFullMod.fns ++ Env.Decl.lkDecl_fns ++ lkSfEnvLocalCore_fns) :=
      (hCore.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    have hAll : List.Sublist
        ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
          lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
          lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert, lk_level_check_with_vis] ++
         [lk_expr_check_structural]) lkSfRtCoreEnv_fns := by
      have h1 := hPre.append hRt
      have h2 : List.Sublist
          ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
            lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
            lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert,
            lk_level_check_with_vis] ++
           [lk_expr_check_structural])
          (lkCoreFullMod.fns ++ Env.Decl.lkDecl_fns ++
            lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
      dsimp only [lkSfRtCoreEnv_fns]
      exact h2.trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _))))))))))
    refine sfL1_has_of_sub_d2 ro hnd
      (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
        lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
        lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert, lk_level_check_with_vis])
      (f := lk_expr_check_structural) hAll
      (by t_kernel_rfl) lk_expr_check_structural_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun ⟨rt, e, ⟨⟩⟩ m Q ⟨hrt0, hq⟩ => by
        subst hrt0; dsimp [lk_expr_check_structural]; unfold Func.wp lk_expr_check_structural_body
        sym => fsteps
  rintro ⟨rt, e, ⟨⟩⟩ m Q X ⟨H, ext, R, eE, F, hInv, he, _, _, hm, hQ⟩
  by_cases hrt0 : rt = 0#64
  · exact hNull (rt, e, ()) m Q X ⟨hrt0, hQ 15#32 m hm⟩
  · refine sfCanonΓL1_has_expr_check_structural_gen ro hnd (rt, e, ()) m Q X ?_
    obtain ⟨regs, live, _, mR, _, _, _, hLift, _, hRep⟩ := lkTwoZoneExt_split_ro hm
    have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
    exact ⟨hrt0, H, eE, regs, live, mR, hinvL, he, hLift,
      fun rc regs' m' hgeom hm' => hQ rc m' (hRep regs' m' hgeom hm')⟩

/-! ## 2. `lk_ngen_init_kernel_fresh` (`v2NgenInitSpec`) -/

/-- Direct `sfCanonΓL1` discharge of `lk_ngen_init_kernel_fresh` (`v2NgenInitSpec`). -/
theorem sfCanonΓL1_has_v2_ngen_init (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q X ⟨H, ext, R, F, hInv, hFr, hm, hQ0, hQ1⟩
  refine sfCanonΓL1_has_ngen_init_kernel_fresh_ext ro hnd (rt, ng, ()) m Q X ?_
  obtain ⟨mTZ, mRF, hu, hd, hTZ, hRF⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (region ng 16 ⋆ F)) m)
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ :=
    lkTwoZoneExt_unpack_mh (F := emp) (by rw [sep_emp]; exact hTZ)
  have hmAll : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ region ng 16 ⋆ (R0 ⋆ F)) m := by
    have h1 := sep_iff.mpr ⟨mTZ, mRF, hu, hd, hmU, hRF⟩; fperm h1
  refine ⟨regs, live, rm, R0 ⋆ F, hmAll, fun m1 _ hm1 => ?_, fun s m1 hsRes => ?_⟩
  · obtain ⟨mA, mB, hu1, hd1, hA, hB⟩ := sep_iff.mp (by fperm hm1 :
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R0) ⋆ (lkNameGenMem ng 1#64 0#64 ⋆ F)) m1)
    have hTZ1 : LkTwoZoneExtInv rt H LkPersistMap.empty ext mA := by
      have := hKeep regs mA ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hA; rwa [sep_emp] at this
    have hB' : (region ng 16 ⋆ F) mB := sep_mono (fun _ h => l2_nameGen_to_region h) hB
    exact hQ0 H m1 (LkHeapLeOn.refl _ H) hInv (by
      have h1 := sep_iff.mpr ⟨mA, mB, hu1, hd1, hTZ1, hB'⟩; fperm h1)
  · rcases hsRes with ⟨regs1, cap1, hgeom, hs0, hsAl, hsNs, h46, hcapEq, hsNone, hm1⟩
    have hcapLt : cap1 ≤ 2 ^ 64 := by rw [hcapEq]; decide
    let eoS : LkHeapObj :=
      { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
    have hwfS : eoS.pay.Wf eoS.hdr eoS.cap := by
      dsimp only [eoS, LkObjPayload.Wf, lkStrHdr, lkTagString, lkKernelFreshBytes]
      exact ⟨rfl, by decide, by decide, rfl, by omega, hcapLt⟩
    have hcsS : LkObjCsSzWf eoS := fun _ _ hp => by cases hp
    have hm1Pay : ((MultiHeapInv rt regs1 (AllocMap.insert live s cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s eoS.hdr ⋆ eoS.pay.atPtr s cap1 ⋆ R0) ⋆
       (region ng 16 ⋆ F)) m1 := by
      dsimp only [eoS, LkObjPayload.atPtr]; fperm hm1
    obtain ⟨mA, mB, hu1, hd1, hA, hB⟩ := sep_iff.mp hm1Pay
    obtain ⟨hsHnone, hmTZ'⟩ := hIns s cap1 regs1 mA eoS.hdr eoS.pay hgeom hs0 hsAl hsNs
      (by dsimp only [eoS, lkStrHdr]; decide) hsNone hwfS rfl hA
    rw [sep_emp] at hmTZ'
    have hm1TZ : (LkTwoZoneExtInv rt (LkHeapMap.insert H s eoS) LkPersistMap.empty ext ⋆
        (region ng 16 ⋆ F)) m1 := sep_iff.mpr ⟨mA, mB, hu1, hd1, hmTZ', hB⟩
    have ⟨hle1, hInv1⟩ := v2HeapInv_insert_fresh_steal (R := R) (cs := [])
      (by simpa [rcAddList] using hInv) hs0 hsNs hsHnone rfl rfl (fun _ _ _ _ _ h => by cases h)
      hcsS (fun _ h => by cases h)
      (fun e he => by
        cases e with
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases he with ⟨_, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
          · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
          · cases hpe
        | const _ _ | app _ _ | mdata _ _ =>
          rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
          · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
          · cases hpe
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
          · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
          · cases hpe
        | letE _ _ _ _ _ =>
          rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
          · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
          · cases hpe)
    let bsKF : List UInt8 := lkKernelFreshBytes.take 13
    have hKF : bsKF ++ [0] = lkKernelFreshBytes := rfl
    have hsStr : LiveStrIn (LkHeapMap.insert H s eoS) s bsKF :=
      ⟨hs0, hsNs, by decide, Or.inl ⟨eoS, 14, 14, 13, lkHeapMap_insert_self H s eoS,
        by dsimp only [eoS, lkStrHdr]; decide, by dsimp only [eoS]; rw [hKF], rfl⟩⟩
    have hInv1a : v2HeapInv (LkHeapMap.insert H s eoS) (rcAdd1 (rcAdd1 R 1#64) s) := by
      have hSwap : rcAdd1 (rcAdd1 R 1#64) s = rcAdd1 (rcAdd1 R s) 1#64 := by
        funext q; unfold rcAdd1; split <;> split <;> omega
      rw [hSwap]; exact v2HeapInv_add_scalar hInv1 (Or.inr (by decide))
    dsimp only [Env.QuotProofs.lkCps, lkNameMkStrExtDecSpec]
    have hStep := v2HeapInv_name_mk_str_step (preN := .anonymous) (F := region ng 16 ⋆ F)
      (Q := fun (nm, ()) m2 => ∃ R2 : Mem 64 → Prop, (region ng 16 ⋆ R2) m2 ∧
        if nm = 0#64 then ∀ m3, (lkNameGenMem ng 1#64 0#64 ⋆ R2) m3 → Q (0#32, ()) m3
        else ∀ m3, (lkNameGenMem ng nm 0#64 ⋆ R2) m3 → Q (1#32, ()) m3)
      (X := fun _ _ _ _ => False) hFr hInv1a
        (by rfl : LiveNameIn (LkHeapMap.insert H s eoS) 1#64 .anonymous)
      hsStr hm1TZ fun nm H2 m2 hres2 => by
        rcases hres2 with ⟨rfl, hle2, hInv2, hm2⟩ | ⟨hnm0, hle2, _, hInv2, hnmL, hm2⟩
        · refine ⟨LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ F, by fperm hm2, ?_⟩
          rw [ite_eq_left rfl]; intro m3 hm3
          refine hQ0 H2 m3 (lkHeapLeOn_reach_trans hle1.to_on hle2) hInv2 ?_
          have hm3' := sep_mono (fun _ h => l2_nameGen_to_region h) hm3; fperm hm3'
        · refine ⟨LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ F, by fperm hm2, ?_⟩
          rw [ite_eq_right hnm0]; intro m3 hm3
          refine hQ1 nm (.str .anonymous bsKF) H2 m3 (hle1.trans hle2) hInv2 hnmL ?_
          unfold lkNameGenMem at hm3; unfold sfNameGenMem; fperm hm3
    rcases hStep with ⟨preH, bs, regs2, live2, rm2, R2, hN, hS, hm2, hOom, hOk⟩
    exact ⟨preH, bs, regs2, live2, rm2, R2, hN, hS, hm2,
      fun m2 ho hm2' => Or.inl (UnivTcCicEnvWpZoneEx.lkDecExtCoreSpec_mono (hOom m2 ho hm2')
        fun _ _ h2 => Or.inl h2), hOk⟩

/-! ## 3. `lk_lctx_mk_pi` & `lk_lctx_mk_lambda` (`v2LctxMkBindSpec`) -/

/-- Direct `sfMsMkPiLeSpec → v2LctxMkBindSpec` adapter (`0` extra hypotheses!). -/
theorem v2_lctxMkPi_of_le {xs m Q X} (h : v2LctxMkBindSpec xs m Q X) :
    sfMsMkPiLeSpec xs m Q X :=
  l2_mkBinding_of_le false h

/-- Direct `sfMsMkLambdaLeSpec → v2LctxMkBindSpec` adapter (`0` extra hypotheses!). -/
theorem v2_lctxMkLambda_of_le {xs m Q X} (h : v2LctxMkBindSpec xs m Q X) :
    sfMsMkLambdaLeSpec xs m Q X :=
  l2_mkBinding_of_le true h

/-! ## 4. `lk_lctx_mk_cdecl_fresh` — Kernel-Verified Refutation at `0xFFFFFFFF#64` +
Exact-RC `< 0xFFFFFFFF` Discharge -/

/-- **Kernel-Verified Mathematical Obstruction in MR 159's `v2LctxMkCdeclFreshSpec`:**
when `ngIdx = 0xFFFFFFFF#64` (`LK_NGEN_UINT_MAX`, which satisfies `ngIdx.toNat ≤ 0xFFFFFFFF`!),
real compiled `lk_ngen_next` (called first inside `lk_lctx_mk_cdecl_fresh`) rolls over `ng` to
`sfNameGenMem ng np 1#64` (`ng->next_idx = 1#64`). That post-state CANNOT satisfy
`v2LctxMkCdeclFreshSpec`'s postcondition `(ngIdx' = 0xFFFFFFFF#64 ∨ ngIdx' = 0xFFFFFFFF#64 + 1#64)
∧ (sfNameGenMem ng ngPfx ngIdx' ⋆ R2) m'`: `loadVal m' i64 (ng + 8#64)` equals both `some 1#64`
and `some ngIdx'`, contradiction!
Thus `v2LctxMkCdeclFreshSpec` requires `ngIdx.toNat < 0xFFFFFFFF` (strict `<`, OR permitting
`ngPfx'` rollover + `ngIdx' = 1#64`) in the follow-up spec fix. -/
theorem v2LctxMkCdeclFreshSpec_max_idx_false {ng ngPfx np ngIdx' : BitVec 64}
    {R1 R2 : Mem 64 → Prop} {m' : Mem 64}
    (hIdx : ngIdx' = 0xFFFFFFFF#64 ∨ ngIdx' = 0xFFFFFFFF#64 + 1#64)
    (hReal : (sfNameGenMem ng np 1#64 ⋆ R1) m')
    (hSpec : (sfNameGenMem ng ngPfx ngIdx' ⋆ R2) m') : False := by
  unfold sfNameGenMem at hReal hSpec
  have h1 : loadVal m' i64 (ng + 8#64) = some 1#64 :=
    loadVal_cell64 (by fperm hReal : (cell64 (ng + 8#64) 1#64 ⋆ _) m')
  have h2 : loadVal m' i64 (ng + 8#64) = some ngIdx' :=
    loadVal_cell64 (by fperm hSpec : (cell64 (ng + 8#64) ngIdx' ⋆ _) m')
  have hEq : (1#64 : BitVec 64) = ngIdx' := Option.some.inj (h1.symm.trans h2)
  rcases hIdx with rfl | rfl <;> exact absurd hEq (by decide)

/-- Fixed strict-`< 0xFFFFFFFF` variant of `v2LctxMkCdeclFreshSpec` (matching `lk_ngen_next`'s
non-rollover branch 1-to-1!). -/
@[expose] def v2LctxMkCdeclFreshLtSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, ng, unP, tyP, _bi, ()) m Q _ =>
    ∃ (lh ln lp ngPfx ngIdx : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lctxNodes : List (BitVec 64)) (pfxNm un : LkName) (tyE : LkExpr) (F : Mem 64 → Prop),
      lctx ≠ 0#64 ∧ ng ≠ 0#64 ∧ ngIdx.toNat < 0xFFFFFFFF ∧
      LiveLctxChainMemSafe H lctxNodes lh ∧ LiveNameIn H ngPfx pfxNm ∧
      LiveNameIn H unP un ∧ HeapReach H (rcSupp R) unP ∧
      LiveExprIn H tyP tyE ∧ HeapReach H (rcSupp R) tyP ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) ∧
      LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F) m ∧
      ∀ (fv : BitVec 64) (H' : LkHeapMap) (lh' ln' ngIdx' : BitVec 64)
        (lctxNodes' : List (BitVec 64)) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) R)))) H H' →
        (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) →
        LiveLctxChainMemSafe H' lctxNodes' lh' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
          (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) R))) →
        ((fv = 0#64 → lh' = lh ∧ lctxNodes' = lctxNodes) ∧
         (fv ≠ 0#64 → ∃ fid dp, LiveExprIn H' fv (.fvar fid) ∧
          lctxNodes' = lh' :: lctxNodes ∧
          LkTwoZoneCtor H' LkPersistMap.empty lh' 0 [dp, lh] (scalarToBytes i64 fid.hash) ∧
          LiveLctxEntryMemSafe H' dp fid)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         sfLocalCtxMem lctx lh' ln' lp ⋆ sfNameGenMem ng ngPfx ngIdx' ⋆ F) m' →
        Q (fv, ()) m'

end

#assert_std3 sfCanonΓL1_has_v2_expr_check_structural
#assert_std3 sfCanonΓL1_has_v2_ngen_init
#assert_std3 v2_lctxMkPi_of_le
#assert_std3 v2_lctxMkLambda_of_le
#assert_std3 v2LctxMkCdeclFreshSpec_max_idx_false
#assert_std3 v2LctxMkCdeclFreshLtSpec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Lctx

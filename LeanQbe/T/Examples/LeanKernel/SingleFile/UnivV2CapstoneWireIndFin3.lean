/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitnessBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — Compiled C0 Discharges for All 3 In-Place Inductive Finishers
(`SingleFile/UnivV2CapstoneWireIndFin3`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Generalized `lkDecExtCoreSpec` C0 WPs for `lk_induct_val_finish` & `lk_rec_val_finish`:**
   - `lkInductValFinishExtSpec` & `lk_induct_val_finish_ext_wp` directly on
     `lk_induct_val_finish.body`;
   - `lkRecValFinishExtSpec` & `lk_rec_val_finish_ext_wp` directly on `lk_rec_val_finish.body`.
2. **Spec-Reduction & Compiled `sfCanonΓL1` Discharges for All 3 Fixed Finisher Specs:**
   - `v2_ctorValSetUnsafe_of_core` & `v2_ctorValSetUnsafe_of_compiled` (`lk_ctor_val_set_unsafe`);
   - `v2_inductValFinish_of_ext` & `v2_inductValFinish_of_compiled` (`lk_induct_val_finish`);
   - `v2_recValFinish_of_ext` & `v2_recValFinish_of_compiled` (`lk_rec_val_finish`).
   With the exact uniqueness precondition (`∃ eo, H o = some eo ∧ eo.hdr.rc = 1#32`), all 3
   in-place finishers are discharged directly from real compiled C0 bodies in
   `sfCanonΓL1 lkSfRtLiveMod ro` with `XPost := False` and `0` leaks!
3. **`60 / 86` `v2SimpleIndL12ExternsOk` Discharge (`v2SimpleIndL12ExternsOk_wired_fin3` &
   `lk_sf_v2_ad_add_inductive_wired_fin3_total_safe`):**
   composes all 3 compiled finisher discharges directly into `v2SimpleIndL12ExternsOk_wired`
   (`0` refutable specs remaining!).
4. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`) Witness
   (`v2_ind_fin3_compiled_zero_hyp`):**
   constructs concrete finite `Mem 64` heaps containing non-null `rc = 1` `LkConstructorVal`,
   `LkInductiveVal`, and `LkRecursorVal` objects and fires ALL 3 fixed specs directly on the
   compiled C0 bodies inside `sfCanonΓL1 lkSfRtLiveMod witQuotRo`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndFin3

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsDeclCtors
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Kernel Wp FullWpCanon FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivDeclStepTotalSafeWitnessBase
open UnivLeafQuotSafeWitness (witQuotRo lkSfRtLiveMod_fns_nodup)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono)
open UnivTcWhnfDeepWpBase (LkHeapNoDanglingH LkLiveObjAtH lkInDeg rcAdd1 rcSupp
  heapReach_mono_root)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeTop
open UnivV2CapstoneWireInd
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireIndFin3 leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

/-! ## 0. Private In-Place `rc = 1` Ctor-Mutation & `sfCanonΓL1` Spine Helpers -/

private theorem fin3_ctor_slot_addr (p : BitVec 64) (i : BitVec 32) (off : BitVec 64)
    (h : 8#64 + (i.setWidth 64 <<< 3) = off) :
    p + 8#64 + (i.setWidth 64 <<< 3) = p + off := by
  rw [BitVec.add_assoc, h]

private theorem fin3_ctor_u8_addr (p : BitVec 64) (off : BitVec 32) (tot : BitVec 64)
    (h : 8#64 + off.setWidth 64 = tot) :
    p + 8#64 + off.setWidth 64 = p + tot := by
  rw [BitVec.add_assoc, h]

private theorem fin3_lkInDeg_pos_of_mem {H : LkHeapMap} {addrs : List (BitVec 64)}
    {x q : BitVec 64} {ox : LkHeapObj}
    (hx : x ∈ addrs) (hHx : H x = some ox) (hmem : q ∈ ox.pay.children) :
    0 < lkInDeg H addrs q := by
  induction addrs with
  | nil => cases hx
  | cons a as ih =>
    simp only [lkInDeg]
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [hHx]; dsimp only
      have hc : 0 < ox.pay.children.count q := List.count_pos_iff.mpr hmem
      omega
    · have := ih htl; omega

private theorem fin3_lkInDeg_insert_replace {H : LkHeapMap} {o q : BitVec 64}
    {eo eo' : LkHeapObj} {addrs : List (BitVec 64)}
    (hnd : addrs.Nodup) (ho : o ∈ addrs) (hHo : H o = some eo) :
    lkInDeg (H.insert o eo') addrs q + eo.pay.children.count q =
      lkInDeg H addrs q + eo'.pay.children.count q := by
  induction addrs with
  | nil => cases ho
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [lkInDeg]
    rcases List.mem_cons.mp ho with rfl | htl
    · rw [lkHeapMap_insert_self, hHo]; dsimp only
      have hcongr : ∀ {ls : List (BitVec 64)}, o ∉ ls →
          lkInDeg (H.insert o eo') ls q = lkInDeg H ls q := by
        intro ls; induction ls with
        | nil => intro _; rfl
        | cons b bs ihb =>
          intro hnot
          simp only [List.mem_cons, not_or] at hnot
          simp only [lkInDeg, lkHeapMap_insert_ne _ (Ne.symm hnot.1), ihb hnot.2]
      rw [hcongr hnd.1]; omega
    · have haNe : a ≠ o := fun heq => hnd.1 (heq ▸ htl)
      rw [lkHeapMap_insert_ne _ haNe]
      have := ih hnd.2 htl
      cases H a <;> dsimp only at * <;> omega

private theorem fin3_no_liveExpr_of_big_ctor {H : LkHeapMap} {o : BitVec 64} {eo : LkHeapObj}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hHo : H o = some eo) (hpay : eo.pay = .ctor objs sc) (hbig : 5 ≤ objs.length)
    (e : LkExpr) (he : LiveExprIn H o e) : False := by
  have hbad : ∀ {tg : Nat} {os : List (BitVec 64)} {sb : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty o tg os sb → os.length < 5 → False := by
    intro tg os sb hc hlt
    rcases hc.2.2 with ⟨o0, ho0, _, _, hp0⟩ | ⟨_, hpe, _⟩
    · rw [hHo, Option.some.injEq] at ho0; subst ho0
      rw [hpay] at hp0; injection hp0 with h1 _; subst h1; omega
    · cases hpe
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact hbad hc (by simp)
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact hbad hc (by simp)
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hbad hc (by simp)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact hbad hc (by simp)

private theorem fin3_cval_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapMonoOn S H H') (hcl : HeapClosed H S)
    {cv : LkConstantVal} {p : BitVec 64} (hp : S p)
    (h : LkConstantVal.Realizes H LkPersistMap.empty cv p) :
    LkConstantVal.Realizes H' LkPersistMap.empty cv p := by
  rcases h with ⟨np, lpp, tp, hc, hnm, hlps, hty⟩
  have hnp : S np := hcl p np hp (Or.inl ⟨0, [np, lpp, tp], [], hc, by simp⟩)
  have hlpp : S lpp := hcl p lpp hp (Or.inl ⟨0, [np, lpp, tp], [], hc, by simp⟩)
  have htp : S tp := hcl p tp hp (Or.inl ⟨0, [np, lpp, tp], [], hc, by simp⟩)
  exact ⟨np, lpp, tp, lkTwoZoneCtor_monoOn hm hp hc,
    lkName_realizes_monoOn hm hcl hnp hnm,
    lkListRealizes_monoOn hm hcl (fun _ _ hS hn => lkName_realizes_monoOn hm hcl hS hn) hlpp hlps,
    lkExpr_realizes_monoOn hm hcl htp hty⟩

private theorem fin3_recRule_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapMonoOn S H H') (hcl : HeapClosed H S)
    {rr : LkRecursorRule} {p : BitVec 64} (hp : S p)
    (h : LkRecursorRule.Realizes H LkPersistMap.empty rr p) :
    LkRecursorRule.Realizes H' LkPersistMap.empty rr p := by
  rcases h with ⟨cp, nfp, rp, hc, hnm, hnf, hrhs⟩
  have hcp : S cp := hcl p cp hp (Or.inl ⟨0, [cp, nfp, rp], [], hc, by simp⟩)
  have hnfp : S nfp := hcl p nfp hp (Or.inl ⟨0, [cp, nfp, rp], [], hc, by simp⟩)
  have hrp : S rp := hcl p rp hp (Or.inl ⟨0, [cp, nfp, rp], [], hc, by simp⟩)
  exact ⟨cp, nfp, rp, lkTwoZoneCtor_monoOn hm hp hc,
    lkName_realizes_monoOn hm hcl hcp hnm,
    lkNatTwoZone_monoOn hm hnfp hnf,
    lkExpr_realizes_monoOn hm hcl hrp hrhs⟩

/-- Core reusable in-place mutation theorem for a uniquely-owned (`eo.hdr.rc = 1#32`) constructor
object `o` of arity `≥ 5` (`LkConstructorVal`, `LkInductiveVal`, `LkRecursorVal`):
updates `o`'s payload in place to `.ctor newObjs newSc` (same lengths), preserving `v2HeapInv`,
`LkHeapLeOn (HeapReach H (rcSupp R)) H H'`, `HeapClosed H (· ≠ o)`, and `LkZoneCoreData`! -/
private theorem fin3_inplace_ctor_step
    {rt o : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {eo : LkHeapObj}
    {oldObjs newObjs : List (BitVec 64)} {oldSc newSc : List UInt8}
    {R Rrest Rpost : Bag}
    (hoNe : o ≠ 0#64) (hHo : H o = some eo) (hRc1 : eo.hdr.rc = 1#32)
    (hPay : eo.pay = .ctor oldObjs oldSc)
    (hLenO : newObjs.length = oldObjs.length) (hLenS : newSc.length = oldSc.length)
    (hBig : 5 ≤ newObjs.length)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr o) Rrest))
    (hNewIn : ∀ c ∈ newObjs, c ∈ oldObjs ∨ 0 < Rrest c)
    (hBagLe : ∀ q, q ≠ o → newObjs.count q + Rpost q ≤ oldObjs.count q + Rrest q)
    (hRpostO : Rpost o = 1)
    (hRpostLe : ∀ q, q ≠ o → Rpost q ≤ Rrest q)
    (hRle : ∀ q, R q ≤ Rrest q) :
    let eo' : LkHeapObj := { eo with pay := .ctor newObjs newSc }
    let H' : LkHeapMap := H.insert o eo'
    LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
    LkHeapLeOn (fun x => x ≠ o) H H' ∧
    HeapClosed H (fun x => x ≠ o) ∧
    (∀ c ∈ newObjs, c ≠ o) ∧
    v2HeapInv H' Rpost ∧
    (∀ (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0),
      o ∈ w.addrs ∧
      ∃ w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 ext 0,
        w'.regs = w.regs ∧ w'.live = w.live ∧ w'.rm = w.rm ∧
        w'.addrs = w.addrs ∧ w'.dsRest = w.dsRest ∧ w'.dsCapBytes = w.dsCapBytes) := by
  intro eo' H'
  obtain ⟨addrs, hnd, hdom, hrc⟩ := hInv.1.2.2.2.2.2.2.1
  have ho_addrs : o ∈ addrs := (hdom o).mp ⟨eo, hHo⟩
  have hrc_o := hrc o eo hHo
  have ⟨hInDeg0, hRrest0⟩ : lkInDeg H addrs o = 0 ∧ Rrest o = 0 := by
    rcases hrc_o with hst | ⟨hle, _, _⟩
    · rw [hRc1] at hst; exact absurd hst (by decide)
    · rw [hRc1] at hle
      simp only [bagAdd, v2BagOfOptPtr, hoNe, ↓reduceIte, bagSingle] at hle
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [h1] at hle; exact ⟨by omega, by omega⟩
  have hNotChildH : ∀ x ox, H x = some ox → o ∉ ox.pay.children := by
    intro x ox hHx hmem
    have hpos := fin3_lkInDeg_pos_of_mem ((hdom x).mp ⟨ox, hHx⟩) hHx hmem
    omega
  have hNewNeO : ∀ c ∈ newObjs, c ≠ o := by
    intro c hc heq; subst heq
    rcases hNewIn c hc with hOld | hPos
    · exact hNotChildH c eo hHo (by rw [hPay]; exact hOld)
    · omega
  have hClosedH : HeapClosed H (fun x => x ≠ o) := by
    intro x y _ hedge hyEq; subst hyEq
    rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpx⟩ | ⟨_, hpe, _⟩⟩, hm⟩ |
      ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
    · exact hNotChildH x ox hox (by rw [hpx]; exact hm)
    · cases hpe
    · exact hNotChildH x ox hox (by rw [hpx]; exact hm)
    · cases hpe
  have hNotReachRest : ¬ HeapReach H (rcSupp Rrest) o := by
    intro hr
    cases hr with
    | root hroot => unfold rcSupp at hroot; omega
    | step _ hedge =>
      rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpx⟩ | ⟨_, hpe, _⟩⟩, hm⟩ |
        ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
      · exact hNotChildH _ ox hox (by rw [hpx]; exact hm)
      · cases hpe
      · exact hNotChildH _ ox hox (by rw [hpx]; exact hm)
      · cases hpe
  have hNotReachR : ¬ HeapReach H (rcSupp R) o :=
    fun hr => hNotReachRest (heapReach_mono_root (fun q hq => Nat.lt_of_lt_of_le hq (hRle q)) o hr)
  have hLeNe : LkHeapLeOn (fun x => x ≠ o) H H' := fun p obj hne hp =>
    ⟨obj, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hne]; exact hp, rfl, rfl, rfl, rfl⟩
  have hLeR : LkHeapLeOn (HeapReach H (rcSupp R)) H H' :=
    hLeNe.anti fun p hp (heq : p = o) => hNotReachR (heq ▸ hp)
  have hLiveIff : ∀ c, LkLiveObjAtH H c ↔ LkLiveObjAtH H' c := by
    intro c; unfold LkLiveObjAtH; constructor
    · rintro (h0 | hsc | ⟨oc, hoc⟩)
      · exact Or.inl h0
      · exact Or.inr (Or.inl hsc)
      · by_cases hco : c = o
        · subst hco; exact Or.inr (Or.inr ⟨eo', lkHeapMap_insert_self _ _ _⟩)
        · exact Or.inr (Or.inr ⟨oc, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hco]; exact hoc⟩)
    · rintro (h0 | hsc | ⟨oc, hoc⟩)
      · exact Or.inl h0
      · exact Or.inr (Or.inl hsc)
      · by_cases hco : c = o
        · subst hco; exact Or.inr (Or.inr ⟨eo, hHo⟩)
        · dsimp only [H'] at hoc; rw [lkHeapMap_insert_ne _ hco] at hoc
          exact Or.inr (Or.inr ⟨oc, hoc⟩)
  have hNotChildH' : ∀ x ox, H' x = some ox → o ∉ ox.pay.children := by
    intro x ox hHx hmem
    dsimp only [H'] at hHx
    by_cases hxo : x = o
    · subst hxo; rw [lkHeapMap_insert_self, Option.some.injEq] at hHx; subst hHx
      exact hNewNeO x hmem rfl
    · rw [lkHeapMap_insert_ne _ hxo] at hHx
      exact hNotChildH x ox hHx hmem
  have hClosedH' : HeapClosed H' (fun x => x ≠ o) := by
    intro x y _ hedge hyEq; subst hyEq
    rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpx⟩ | ⟨_, hpe, _⟩⟩, hm⟩ |
      ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
    · exact hNotChildH' x ox hox (by rw [hpx]; exact hm)
    · cases hpe
    · exact hNotChildH' x ox hox (by rw [hpx]; exact hm)
    · cases hpe
  have hBackNe : LkHeapLeOn (fun x => x ≠ o) H' H := fun p obj hne hp => by
    dsimp only [H'] at hp; rw [lkHeapMap_insert_ne _ hne] at hp
    exact ⟨obj, hp, rfl, rfl, rfl, rfl⟩
  have hInv' : v2HeapInv H' Rpost := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro p obj hp; dsimp only [H'] at hp
      by_cases hpo : p = o
      · subst hpo; exact hInv.1.1 p eo hHo
      · rw [lkHeapMap_insert_ne _ hpo] at hp; exact hInv.1.1 p obj hp
    · intro p obj hp c hc; dsimp only [H'] at hp
      by_cases hpo : p = o
      · subst hpo; rw [lkHeapMap_insert_self, Option.some.injEq] at hp; subst hp
        rw [← hLiveIff c]
        rcases hNewIn c hc with hOld | hPos
        · exact hInv.1.2.1 p eo hHo c (by rw [hPay]; exact hOld)
        · exact hInv.1.2.2.2.2.2.2.2 c (by
            unfold rcSupp bagAdd; omega)
      · rw [lkHeapMap_insert_ne _ hpo] at hp
        exact (hLiveIff c).mp (hInv.1.2.1 p obj hp c hc)
    · intro p e he
      by_cases hpo : p = o
      · subst hpo
        exact False.elim
          (fin3_no_liveExpr_of_big_ctor (lkHeapMap_insert_self H p eo') rfl hBig e he)
      · exact hInv.1.2.2.1 p e (liveExprIn_mono_on hBackNe hClosedH' hpo he)
    · intro p obj a s d ls c hp hpay; dsimp only [H'] at hp
      by_cases hpo : p = o
      · subst hpo; rw [lkHeapMap_insert_self, Option.some.injEq] at hp; subst hp; cases hpay
      · rw [lkHeapMap_insert_ne _ hpo] at hp; exact hInv.1.2.2.2.1 p obj a s d ls c hp hpay
    · intro p obj a s d ls c hp hpay; dsimp only [H'] at hp
      by_cases hpo : p = o
      · subst hpo; rw [lkHeapMap_insert_self, Option.some.injEq] at hp; subst hp; cases hpay
      · rw [lkHeapMap_insert_ne _ hpo] at hp; exact hInv.1.2.2.2.2.1 p obj a s d ls c hp hpay
    · intro p obj hp objs0 sc0 hpay; dsimp only [H'] at hp
      by_cases hpo : p = o
      · subst hpo; rw [lkHeapMap_insert_self, Option.some.injEq] at hp; subst hp
        injection hpay with h1 h2; subst h1; subst h2
        have hcs := hInv.1.2.2.2.2.2.1 p eo hHo oldObjs oldSc hPay
        simpa [eo', hLenO, hLenS] using hcs
      · rw [lkHeapMap_insert_ne _ hpo] at hp
        exact hInv.1.2.2.2.2.2.1 p obj hp objs0 sc0 hpay
    · refine ⟨addrs, hnd, fun p => ?_, fun p obj hp => ?_⟩
      · by_cases hpo : p = o
        · subst hpo; simp [H', lkHeapMap_insert_self, ho_addrs]
        · simp [H', lkHeapMap_insert_ne _ hpo, hdom p]
      · have hDegEq : lkInDeg H' addrs p + oldObjs.count p =
            lkInDeg H addrs p + newObjs.count p := by
          have h0 := fin3_lkInDeg_insert_replace (eo' := eo') hnd ho_addrs hHo (q := p)
          have hch1 : eo.pay.children = oldObjs := by rw [hPay]; rfl
          have hch2 : eo'.pay.children = newObjs := rfl
          rw [hch1, hch2] at h0; exact h0
        by_cases hpo : p = o
        · subst hpo; dsimp only [H'] at hp; rw [lkHeapMap_insert_self, Option.some.injEq] at hp
          subst hp; right
          have hcnt0 : newObjs.count p = 0 :=
            List.count_eq_zero.mpr (fun hm => hNewNeO p hm rfl)
          have hDeg0' : lkInDeg H' addrs p = 0 := by omega
          rw [hDeg0', hRpostO]; dsimp only [eo']; rw [hRc1]; decide
        · dsimp only [H'] at hp; rw [lkHeapMap_insert_ne _ hpo] at hp
          rcases hrc p obj hp with hst | ⟨hle, hpos, hlt⟩
          · exact Or.inl hst
          · right
            have hBagPre : bagAdd (v2BagOfOptPtr o) Rrest p = Rrest p := by
              simp only [bagAdd, v2BagOfOptPtr, hoNe, ↓reduceIte, bagSingle, hpo]; omega
            rw [hBagPre] at hle
            have hbl := hBagLe p hpo
            exact ⟨by omega, hpos, hlt⟩
    · intro p hp
      rw [← hLiveIff p]
      by_cases hpo : p = o
      · subst hpo; exact Or.inr (Or.inr ⟨eo, hHo⟩)
      · exact hInv.1.2.2.2.2.2.2.2 p (by
          have := hRpostLe p hpo; unfold rcSupp at hp; unfold rcSupp bagAdd; omega)
    · intro p obj a s d ls c hp hpay; dsimp only [H'] at hp
      by_cases hpo : p = o
      · subst hpo; rw [lkHeapMap_insert_self, Option.some.injEq] at hp; subst hp; cases hpay
      · rw [lkHeapMap_insert_ne _ hpo] at hp; exact hInv.2.1 p obj a s d ls c hp hpay
    · intro p obj a s d ls c hr' hp' hpay'
      have hpo : p ≠ o := fun heq => by
        subst heq; dsimp only [H'] at hp'
        rw [lkHeapMap_insert_self, Option.some.injEq] at hp'; subst hp'; cases hpay'
      dsimp only [H'] at hp'; rw [lkHeapMap_insert_ne _ hpo] at hp'
      have hReachBack : ∀ q, HeapReach H' (rcSupp Rpost) q →
          q = o ∨ HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr o) Rrest)) q := by
        intro q hq
        induction hq with
        | @root r hroot =>
          by_cases hro : r = o
          · exact Or.inl hro
          · right; refine TwoZoneReach.root ?_
            have := hRpostLe r hro; unfold rcSupp at hroot; unfold rcSupp bagAdd; omega
        | @step x y _ hedge ih =>
          rcases ih with rfl | hrx
          · right
            have hyMem : y ∈ newObjs := by
              rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpx⟩ | ⟨_, hpe, _⟩⟩, hm⟩ |
                ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
              · dsimp only [H'] at hox; rw [lkHeapMap_insert_self, Option.some.injEq] at hox
                subst hox; injection hpx with h1 _; subst h1; exact hm
              · cases hpe
              · dsimp only [H'] at hox; rw [lkHeapMap_insert_self, Option.some.injEq] at hox
                subst hox; cases hpx
              · cases hpe
            rcases hNewIn y hyMem with hOld | hPos
            · have hedgeO : TwoZoneEdge H LkPersistMap.empty x y := by
                have hwfO : eo.hdr.other.toNat = oldObjs.length := by
                  rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, hoth, hpx⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
                    ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
                  · dsimp only [H'] at hox; rw [lkHeapMap_insert_self, Option.some.injEq] at hox
                    subst hox; injection hpx with h1 _; subst h1
                    dsimp only [eo'] at hoth; omega
                  · cases hpe
                  · dsimp only [H'] at hox; rw [lkHeapMap_insert_self, Option.some.injEq] at hox
                    subst hox; cases hpx
                  · cases hpe
                exact Or.inl ⟨eo.hdr.tag.toNat, oldObjs, oldSc,
                  ⟨(hInv.1.1 x eo hHo).1, (hInv.1.1 x eo hHo).2,
                   Or.inl ⟨eo, hHo, rfl, hwfO, hPay⟩⟩, hOld⟩
              exact TwoZoneReach.step
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hoNe, ↓reduceIte, bagSingle]; omega))
                hedgeO
            · exact TwoZoneReach.root (by unfold rcSupp bagAdd; omega)
          · by_cases hxo : x = o
            · subst hxo
              right
              have hyMem : y ∈ newObjs := by
                rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpx⟩ | ⟨_, hpe, _⟩⟩, hm⟩ |
                  ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
                · dsimp only [H'] at hox; rw [lkHeapMap_insert_self, Option.some.injEq] at hox
                  subst hox; injection hpx with h1 _; subst h1; exact hm
                · cases hpe
                · dsimp only [H'] at hox; rw [lkHeapMap_insert_self, Option.some.injEq] at hox
                  subst hox; cases hpx
                · cases hpe
              rcases hNewIn y hyMem with hOld | hPos
              · have hwfO : eo.hdr.other.toNat = oldObjs.length := by
                  rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, hoth, hpx⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
                    ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
                  · dsimp only [H'] at hox; rw [lkHeapMap_insert_self, Option.some.injEq] at hox
                    subst hox; injection hpx with h1 _; subst h1
                    dsimp only [eo'] at hoth; omega
                  · cases hpe
                  · dsimp only [H'] at hox; rw [lkHeapMap_insert_self, Option.some.injEq] at hox
                    subst hox; cases hpx
                  · cases hpe
                exact TwoZoneReach.step hrx
                  (Or.inl ⟨eo.hdr.tag.toNat, oldObjs, oldSc,
                    ⟨(hInv.1.1 x eo hHo).1, (hInv.1.1 x eo hHo).2,
                     Or.inl ⟨eo, hHo, rfl, hwfO, hPay⟩⟩, hOld⟩)
              · exact TwoZoneReach.root (by unfold rcSupp bagAdd; omega)
            · right
              have hedgeH : TwoZoneEdge H LkPersistMap.empty x y := by
                rcases hedge with
                  ⟨tg, objs, sc, ⟨hx0, hxns, ⟨ox, hox, htg, hoth, hpx⟩ | ⟨_, hpe, _⟩⟩, hm⟩ |
                  ⟨es, ⟨hx0, hxns, ⟨ox, ac, hox, hac, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
                · dsimp only [H'] at hox; rw [lkHeapMap_insert_ne _ hxo] at hox
                  exact Or.inl ⟨tg, objs, sc, ⟨hx0, hxns, Or.inl ⟨ox, hox, htg, hoth, hpx⟩⟩, hm⟩
                · cases hpe
                · dsimp only [H'] at hox; rw [lkHeapMap_insert_ne _ hxo] at hox
                  exact Or.inr ⟨es, ⟨hx0, hxns, Or.inl ⟨ox, ac, hox, hac, hpx⟩⟩, hm⟩
                · cases hpe
              exact TwoZoneReach.step hrx hedgeH
      have hrH : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr o) Rrest)) p :=
        (hReachBack p hr').resolve_left hpo
      exact hInv.2.2 p obj a s d ls c hrH hp' hpay'
  refine ⟨hLeR, hLeNe, hClosedH, hNewNeO, hInv', fun w => ?_⟩
  have ho_w : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
  have hwf_o := w.objWf o eo (Or.inl hHo)
  have heo'_wf : eo'.pay.Wf eo'.hdr eo'.cap := by
    have h0 := hwf_o.2.2.2.2.2.1; rw [hPay] at h0
    simpa [eo', LkObjPayload.Wf, hLenO, hLenS] using h0
  refine ⟨ho_w, {
    regs := w.regs, live := w.live, rm := w.rm, addrs := w.addrs,
    dsRest := w.dsRest, dsCapBytes := w.dsCapBytes,
    nd := w.nd, qnd := w.qnd,
    disjHQ := fun _ => Or.inr rfl,
    domH := fun p => by
      by_cases hpo : p = o
      · subst hpo; simp [H', lkHeapMap_insert_self, ho_w]
      · simp [H', lkHeapMap_insert_ne _ hpo, w.domH p],
    domQ := w.domQ, delLen := w.delLen, delLe := w.delLe, hMinCap := w.hMinCap,
    liveObjs := w.liveObjs, cap0 := w.cap0, capPos := w.capPos, extra := w.extra,
    objWf := fun p obj hpo => by
      rcases hpo with h1 | h2
      · dsimp only [H'] at h1
        by_cases hpeq : p = o
        · subst hpeq; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
          exact ⟨hwf_o.1, hwf_o.2.1, hwf_o.2.2.1, hwf_o.2.2.2.1, hwf_o.2.2.2.2.1, heo'_wf,
            fun _ _ hm => by simp [eo', LkObjPayload.mpzBuf?] at hm⟩
        · rw [lkHeapMap_insert_ne _ hpeq] at h1; exact w.objWf p obj (Or.inl h1)
      · exact w.objWf p obj (Or.inr h2),
    liveDom := fun p => by
      rw [w.liveDom p]; constructor
      · rintro (h1 | h2 | h3 | h4 | ⟨q, obj, lc, hq | hq, hm⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · right; right; right; right
          by_cases hqo : q = o
          · subst hqo; rw [hHo, Option.some.injEq] at hq; subst hq
            rw [hPay] at hm; simp [LkObjPayload.mpzBuf?] at hm
          · exact ⟨q, obj, lc,
              Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact hq), hm⟩
        · cases hq
      · rintro (h1 | h2 | h3 | h4 | ⟨q, obj, lc, hq | hq, hm⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · right; right; right; right
          by_cases hqo : q = o
          · subst hqo; dsimp only [H'] at hq; rw [lkHeapMap_insert_self, Option.some.injEq] at hq
            subst hq; simp [eo', LkObjPayload.mpzBuf?] at hm
          · dsimp only [H'] at hq; rw [lkHeapMap_insert_ne _ hqo] at hq
            exact ⟨q, obj, lc, Or.inl hq, hm⟩
        · cases hq }, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fin3_flag_bit_eq (fl : BitVec 32) (k : Nat) (hk : k ≤ 6) :
    UInt8.ofBitVec (((fl >>> BitVec.ofNat 32 k) &&& 1#32).setWidth 8) =
      if (fl.toNat &&& (2 ^ k)) != 0 then 1 else 0 := by
  have hpow : (fl.toNat &&& 2 ^ k) = if fl.toNat / 2 ^ k % 2 = 1 then 2 ^ k else 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hm : fl.toNat / 2 ^ i % 2 = 1 <;> simp [hm]
    · have hne : k ≠ i := Ne.symm hik
      by_cases hm : fl.toNat / 2 ^ k % 2 = 1 <;> simp [hm, hne]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [UInt8.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, hpow]
  have hmod2 : fl.toNat / 2 ^ k % 2 = 0 ∨ fl.toNat / 2 ^ k % 2 = 1 := by omega
  rcases hmod2 with h0 | h1
  · simp [h0]
  · simp [h1, bne_iff_ne]

private theorem fin3_bytes_singleton_eq_cell (p : BitVec 64) (b : UInt8) :
    bytes p [b] = cell (t := i8) p b.toBitVec :=
  univ_bytes_singleton_eq_cell p b

private theorem fin3_array_i8_eq_bytes (p : BitVec 64) (vs : List (BitVec 8))
    (hlen : vs.length < 2 ^ 64) :
    array (t := i8) p vs = bytes p (vs.map UInt8.ofBitVec) := by
  induction vs generalizing p with
  | nil =>
    rw [array_nil, List.map_nil, bytes_nil]
  | cons v tl ih =>
    have htl : tl.length < 2 ^ 64 := by simp at hlen; omega
    have h1 : cell (t := i8) p v = bytes p [UInt8.ofBitVec v] := by
      have h := univ_bytes_singleton_eq_cell p (UInt8.ofBitVec v)
      simpa [UInt8.toBitVec_ofBitVec] using h.symm
    have hsplit := bytes_append_split p [UInt8.ofBitVec v] (tl.map UInt8.ofBitVec) 1 rfl
      (by simp at hlen ⊢; omega)
    simp only [array, List.map_cons, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl]
    rw [ih (p + 1#64) htl, h1]
    exact hsplit.symm

private theorem fin3_obj_sub_core {os : List Fn} (h : List.Sublist os lkObj_fns) :
    List.Sublist os Core.Abstract.lkCoreFullMod.fns := by
  have h1 : List.Sublist os Runtime.MpzBridge.lkMpzBridgeMod.fns := by
    dsimp only [Runtime.MpzBridge.lkMpzBridgeMod]
    exact (h.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
  dsimp only [Core.Abstract.lkCoreFullMod, Core.ExprEq.lkExprEqMod, Core.Expr.lkExprMod,
    Core.Level.lkLevelMod, Core.Name.lkNameMod]
  exact h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))

private theorem fin3_core_decl_sub_rt {cs ds : List Fn}
    (hc : List.Sublist cs Core.Abstract.lkCoreFullMod.fns) (hd : List.Sublist ds lkDecl_fns) :
    List.Sublist (cs ++ ds) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hc.append hd).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))))))

private theorem fin3_sublist_of_filter {α : Type 1} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

public section

/-! ## 1. Generalized `lkDecExtCoreSpec` C0 WPs for `lk_induct_val_finish` & `lk_rec_val_finish` -/

/-- Generalized `lk_induct_val_finish` C0 spec using `lkDecExtCoreSpec` on the `o = 0#64` branch
so both `LkTwoZoneInv` and `ext`-framed `LkTwoZoneExtInv` callers share one compiled C0 WP! -/
@[expose] def lkInductValFinishExtSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, o, nnested, flags, ()) m Q _ =>
    if o = 0#64 then
      lkDecExtCoreSpec (rt, nnested, ()) m (fun _ m' => Q (0#64, ()) m') (fun _ _ _ _ => False)
    else
      ∃ (oldN : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) (R : Mem 64 → Prop),
        (cell64 (o + 48#64) oldN ⋆ cell (t := i8) (o + 56#64) b0 ⋆
          cell (t := i8) (o + 57#64) b1 ⋆ cell (t := i8) (o + 58#64) b2 ⋆
          cell (t := i8) (o + 59#64) b3 ⋆ cell (t := i8) (o + 60#64) b4 ⋆
          cell (t := i8) (o + 61#64) b5 ⋆ cell (t := i8) (o + 62#64) b6 ⋆ R) m ∧
        ∀ m',
          (cell64 (o + 48#64) nnested ⋆
            cell (t := i8) (o + 56#64) ((flags &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 57#64) (((flags >>> 1#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 58#64) (((flags >>> 2#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 59#64) (((flags >>> 3#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 60#64) (((flags >>> 4#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 61#64) (((flags >>> 5#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 62#64) (((flags >>> 6#32) &&& 1#32).setWidth 8) ⋆ R) m' →
          Q (o, ()) m'

/-- Direct compiled C0 WP proof of `lk_induct_val_finish.body` over `lkDecExtCoreSpec`. -/
theorem lk_induct_val_finish_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkInductValFinishExtSpec xs m Q X →
      Func.wp Γ lk_induct_val_finish.body xs m Q X := by
  dsimp [lk_induct_val_finish]; rintro ⟨rt, o, nn, flags, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_induct_val_finish_body; dsimp only [lkInductValFinishExtSpec] at hspec
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at hspec; subst ho
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono hspec fun _ m' hq => ?_; sym => fsteps
  · rw [ite_eq_right ho] at hspec; rcases hspec with ⟨oldN, b0, b1, b2, b3, b4, b5, b6, R, hm, hQ⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨oldN, _, by rw [fin3_ctor_slot_addr o 5 48#64 (by decide)]; framecalc using hm,
        fun m1 hm1 => ?_⟩
      rw [fin3_ctor_slot_addr o 5 48#64 (by decide)] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
        refine ⟨b0, _, by rw [fin3_ctor_u8_addr o 48 56#64 (by decide)]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [fin3_ctor_u8_addr o 48 56#64 (by decide)] at hm2
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨b1, _, by rw [fin3_ctor_u8_addr o 49 57#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [fin3_ctor_u8_addr o 49 57#64 (by decide)] at hm3
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
            refine ⟨b2, _, by rw [fin3_ctor_u8_addr o 50 58#64 (by decide)]; framecalc using hm3,
              fun m4 hm4 => ?_⟩
            rw [fin3_ctor_u8_addr o 50 58#64 (by decide)] at hm4
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨b3, _, by rw [fin3_ctor_u8_addr o 51 59#64 (by decide)]; framecalc using hm4,
                fun m5 hm5 => ?_⟩
              rw [fin3_ctor_u8_addr o 51 59#64 (by decide)] at hm5
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨b4, _,
                  by rw [fin3_ctor_u8_addr o 52 60#64 (by decide)]; framecalc using hm5,
                  fun m6 hm6 => ?_⟩
                rw [fin3_ctor_u8_addr o 52 60#64 (by decide)] at hm6
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                  refine ⟨b5, _,
                    by rw [fin3_ctor_u8_addr o 53 61#64 (by decide)]; framecalc using hm6,
                    fun m7 hm7 => ?_⟩
                  rw [fin3_ctor_u8_addr o 53 61#64 (by decide)] at hm7
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨b6, _,
                      by rw [fin3_ctor_u8_addr o 54 62#64 (by decide)]; framecalc using hm7,
                      fun m8 hm8 => ?_⟩
                    rw [fin3_ctor_u8_addr o 54 62#64 (by decide)] at hm8
                    sym => fsteps; tactic => framecalc using hm8

/-- Generalized `lk_rec_val_finish` C0 spec using `lkDecExtCoreSpec` on the `o = 0#64` branch
so both `LkTwoZoneInv` and `ext`-framed `LkTwoZoneExtInv` callers share one compiled C0 WP! -/
@[expose] def lkRecValFinishExtSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, o, nminors, rules, flags, ()) m Q _ =>
    if o = 0#64 then
      lkDecExtCoreSpec (rt, nminors, ()) m
        (fun _ m1 =>
          lkDecExtCoreSpec (rt, rules, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)
    else
      ∃ (oldM oldR : BitVec 64) (b0 b1 : BitVec 8) (R : Mem 64 → Prop),
        (cell64 (o + 48#64) oldM ⋆ cell64 (o + 56#64) oldR ⋆
          cell (t := i8) (o + 64#64) b0 ⋆ cell (t := i8) (o + 65#64) b1 ⋆ R) m ∧
        ∀ m',
          (cell64 (o + 48#64) nminors ⋆ cell64 (o + 56#64) rules ⋆
            cell (t := i8) (o + 64#64) ((flags &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 65#64) (((flags >>> 1#32) &&& 1#32).setWidth 8) ⋆ R) m' →
          Q (o, ()) m'

/-- Direct compiled C0 WP proof of `lk_rec_val_finish.body` over `lkDecExtCoreSpec`. -/
theorem lk_rec_val_finish_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkRecValFinishExtSpec xs m Q X → Func.wp Γ lk_rec_val_finish.body xs m Q X := by
  dsimp [lk_rec_val_finish]; rintro ⟨rt, o, nmin, rules, flags, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_rec_val_finish_body; dsimp only [lkRecValFinishExtSpec] at hspec
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at hspec; subst ho
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono hspec fun _ m1 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono hd2 fun _ m2 hq => ?_
        sym => fsteps
  · rw [ite_eq_right ho] at hspec; rcases hspec with ⟨oldM, oldR, b0, b1, R, hm, hQ⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨oldM, _, by rw [fin3_ctor_slot_addr o 5 48#64 (by decide)]; framecalc using hm,
        fun m1 hm1 => ?_⟩
      rw [fin3_ctor_slot_addr o 5 48#64 (by decide)] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨oldR, _, by rw [fin3_ctor_slot_addr o 6 56#64 (by decide)]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [fin3_ctor_slot_addr o 6 56#64 (by decide)] at hm2
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨b0, _, by rw [fin3_ctor_u8_addr o 56 64#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [fin3_ctor_u8_addr o 56 64#64 (by decide)] at hm3
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
            refine ⟨b1, _, by rw [fin3_ctor_u8_addr o 57 65#64 (by decide)]; framecalc using hm3,
              fun m4 hm4 => ?_⟩
            rw [fin3_ctor_u8_addr o 57 65#64 (by decide)] at hm4
            sym => fsteps; tactic => framecalc using hm4

/-! ## 2. Exact Spec Reductions for All 3 Fixed In-Place Finisher Specs -/

/-- Discharges fixed `v2CtorValSetUnsafeSpec` from compiled `lkCtorValSetUnsafeSpec` (`0` leaks,
`XPost := False`). -/
theorem v2_ctorValSetUnsafe_of_core {xs : Tup Val [i64, i32]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hs : v2CtorValSetUnsafeSpec xs m Q X) : lkCtorValSetUnsafeSpec xs m Q X := by
  rcases xs with ⟨o, isu, ⟨⟩⟩
  rcases hs with ⟨rt, H, ext, R, F, hoOk, hInv, _, hm, hQ⟩
  dsimp only [lkCtorValSetUnsafeSpec]
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0]; subst ho0
    exact hQ H m (LkHeapLeOn.refl _ H) hInv (fun h => absurd rfl h) hm
  · rw [ite_eq_right ho0]
    rcases hoOk with rfl | ⟨cv, hCv, eo, hHo, hRc1⟩
    · exact absurd rfl ho0
    rcases cv with ⟨cval, ind, cidx, np, nf, oldIu⟩
    rcases hCv with ⟨cvp, ip, cip, npp, nfp, hc, hcvR, hindR, hcidxR, hnpR, hnfR⟩
    have hpay : eo.pay = .ctor [cvp, ip, cip, npp, nfp] [if oldIu then 1 else 0] ∧
        eo.hdr.tag.toNat = 0 ∧ eo.hdr.other.toNat = 5 := by
      rcases hc.2.2 with ⟨o0, ho0', htg, hoth, hp⟩ | ⟨_, hpe, _⟩
      · rw [hHo, Option.some.injEq] at ho0'; subst ho0'; exact ⟨hp, htg, hoth⟩
      · cases hpe
    let biu : UInt8 := if decide (isu ≠ 0#32) then 1 else 0
    have hstep := fin3_inplace_ctor_step (rt := rt) (ext := ext)
      (oldObjs := [cvp, ip, cip, npp, nfp]) (newObjs := [cvp, ip, cip, npp, nfp])
      (oldSc := [if oldIu then 1 else 0]) (newSc := [biu])
      (R := R) (Rrest := R) (Rpost := bagAdd (v2BagOfOptPtr o) R)
      ho0 hHo hRc1 hpay.1 rfl rfl (by simp) hInv
      (fun _ hc' => Or.inl hc')
      (fun q hqo => by
        simp only [bagAdd, v2BagOfOptPtr, ho0, ↓reduceIte, bagSingle, hqo]; omega)
      (by
        have hR0 : R o = 0 := by
          obtain ⟨addrs, _, _, hrc⟩ := hInv.1.2.2.2.2.2.2.1
          rcases hrc o eo hHo with hst | ⟨hle, _, _⟩
          · rw [hRc1] at hst; exact absurd hst (by decide)
          · rw [hRc1] at hle
            simp only [bagAdd, v2BagOfOptPtr, ho0, ↓reduceIte, bagSingle] at hle
            have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at hle; omega
        simp only [bagAdd, v2BagOfOptPtr, ho0, ↓reduceIte, bagSingle, hR0])
      (fun q hqo => by
        simp only [bagAdd, v2BagOfOptPtr, ho0, ↓reduceIte, bagSingle, hqo]; omega)
      (fun _ => Nat.le_refl _)
    rcases hstep with ⟨hleR, hleNe, hclH, hNewNe, hInv', hZone⟩
    let eo' : LkHeapObj := { eo with pay := .ctor [cvp, ip, cip, npp, nfp] [biu] }
    let H' : LkHeapMap := H.insert o eo'
    rcases sep_pure_l.mp hm with ⟨_, hm1⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
      (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
    obtain ⟨ho_w, w', hw1, hw2, hw3, hw4, hw5, hw6⟩ := hZone w
    have hsplit := lkHeapObjsMem_split_mem H w.nd ho_w hHo
    have hcomb := hmW
    dsimp only [LkZoneCoreData.mem] at hcomb
    rw [hsplit] at hcomb; unfold LkHeapObj.atPtr at hcomb
    rw [hpay.1] at hcomb; unfold LkObjPayload.atPtr at hcomb; dsimp only at hcomb
    simp only [List.length_cons, List.length_nil] at hcomb
    rw [show BitVec.ofNat 64 (8 + 5 * 8) = 48#64 by decide,
      fin3_bytes_singleton_eq_cell (o + 48#64) (if oldIu then 1 else 0)] at hcomb
    let Frest : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆ array64 (o + 8#64) [cvp, ip, cip, npp, nfp] ⋆
      region (o + BitVec.ofNat 64 (8 + 5 * 8 + 1)) (eo.cap - (8 + 5 * 8 + 1)) ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H (w.addrs.erase o) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F
    refine ⟨(if oldIu then (1 : UInt8) else 0).toBitVec, Frest,
      by dsimp only [Frest]; framecalc using hcomb, fun m' hm' => ?_⟩
    have hcongr := lkHeapObjsMem_congr (w.addrs.erase o) fun q hq =>
      (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
    have hsplit' := lkHeapObjsMem_split_mem H' w.nd ho_w (lkHeapMap_insert_self _ _ _)
    have hbiu : (if isu ≠ 0#32 then (1#8 : BitVec 8) else 0#8) = biu.toBitVec := by
      dsimp only [biu]; by_cases h : isu ≠ 0#32 <;> simp [h]
    have hmW' : (w'.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
      dsimp only [LkZoneCoreData.mem]; rw [hw1, hw2, hw3, hw4, hw5, hw6, hsplit', ← hcongr]
      unfold LkHeapObj.atPtr; dsimp only [eo']; unfold LkObjPayload.atPtr; dsimp only
      simp only [List.length_cons, List.length_nil]
      rw [show BitVec.ofNat 64 (8 + 5 * 8) = 48#64 by decide,
        fin3_bytes_singleton_eq_cell (o + 48#64) biu, ← hbiu]
      dsimp only [Frest] at hm'; framecalc using hm'
    have hmTZ' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' := by
      have hCore' := lkZoneCore_pack w' hmW'
      exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore'⟩
    have hCv' : LkConstructorVal.Realizes H' LkPersistMap.empty
        ⟨cval, ind, cidx, np, nf, decide (isu ≠ 0#32)⟩ o := by
      have hmOn := hleNe.to_lkHeapMonoOn
      have hc' : LkTwoZoneCtor H' LkPersistMap.empty o 0 [cvp, ip, cip, npp, nfp] [biu] :=
        ⟨ho0, (hInv.1.1 o eo hHo).2,
         Or.inl ⟨eo', lkHeapMap_insert_self _ _ _, hpay.2.1, hpay.2.2, rfl⟩⟩
      refine ⟨cvp, ip, cip, npp, nfp, hc',
        fin3_cval_monoOn hmOn hclH (hNewNe cvp (by simp)) hcvR,
        lkName_realizes_monoOn hmOn hclH (hNewNe ip (by simp)) hindR,
        lkNatTwoZone_monoOn hmOn (hNewNe cip (by simp)) hcidxR,
        lkNatTwoZone_monoOn hmOn (hNewNe npp (by simp)) hnpR,
        lkNatTwoZone_monoOn hmOn (hNewNe nfp (by simp)) hnfR⟩
    exact hQ H' m' hleR hInv' (fun _ => ⟨_, hCv'⟩) hmTZ'

/-- Discharges fixed `v2InductValFinishSpec` from compiled `lkInductValFinishExtSpec` (`0` leaks,
`XPost := False`). -/
theorem v2_inductValFinish_of_ext {xs : Tup Val [i64, i64, i64, i32]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hs : v2InductValFinishSpec xs m Q X) : lkInductValFinishExtSpec xs m Q X := by
  rcases xs with ⟨rt, o, nnP, flags, ⟨⟩⟩
  rcases hs with ⟨H, ext, R, nn, F, hoOk, hInv, hFr, hNnR, hm, hQ⟩
  dsimp only [lkInductValFinishExtSpec]
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0]; subst ho0
    have hInv0 : v2HeapInv H (rcAdd1 R nnP) := by
      have hEq : bagAdd (v2BagOfOptPtr 0#64) (rcAdd1 R nnP) = rcAdd1 R nnP := by
        funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv
    exact v2HeapInv_dec hFr hInv0 hm fun _ H' m' hle _ hInv' hm' =>
      hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hInv') (fun h => absurd rfl h) hm'
  · rw [ite_eq_right ho0]
    rcases hoOk with rfl | ⟨iv, hIv, eo, hHo, hRc1⟩
    · exact absurd rfl ho0
    rcases iv with ⟨cv, np, ni, allN, ctorsN, oldNn, ir, iu, imp, ik, hp, he, hleF, irefl⟩
    rcases hIv with ⟨_, cvp, npp, nip, ap, cp, oldNnp, hc, hcvR, hnpR, hniR, hallR, hctR, _⟩
    let oldSc : List UInt8 :=
      [if ir then 1 else 0, if iu then 1 else 0, if imp then 1 else 0, if ik then 1 else 0,
       if hp then 1 else 0, if he then 1 else 0, if hleF then 1 else 0]
    have hpay : eo.pay = .ctor [cvp, npp, nip, ap, cp, oldNnp] oldSc ∧
        eo.hdr.tag.toNat = 0 ∧ eo.hdr.other.toNat = 6 := by
      rcases hc.2.2 with ⟨o0, ho0', htg, hoth, hp0⟩ | ⟨_, hpe, _⟩
      · rw [hHo, Option.some.injEq] at ho0'; subst ho0'; exact ⟨hp0, htg, hoth⟩
      · cases hpe
    let bfl (k : Nat) : UInt8 := if (flags.toNat &&& (2 ^ k)) != 0 then 1 else 0
    let newSc : List UInt8 := [bfl 0, bfl 1, bfl 2, bfl 3, bfl 4, bfl 5, bfl 6]
    have hRrest0 : rcAdd1 R nnP o = 0 := by
      obtain ⟨addrs, _, _, hrc⟩ := hInv.1.2.2.2.2.2.2.1
      rcases hrc o eo hHo with hst | ⟨hle, _, _⟩
      · rw [hRc1] at hst; exact absurd hst (by decide)
      · rw [hRc1] at hle
        simp only [bagAdd, v2BagOfOptPtr, ho0, ↓reduceIte, bagSingle] at hle
        have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at hle; omega
    have hRo : R o = 0 := by unfold rcAdd1 at hRrest0; split at hRrest0 <;> omega
    have hstep := fin3_inplace_ctor_step (rt := rt) (ext := ext)
      (oldObjs := [cvp, npp, nip, ap, cp, oldNnp]) (newObjs := [cvp, npp, nip, ap, cp, nnP])
      (oldSc := oldSc) (newSc := newSc)
      (R := R) (Rrest := rcAdd1 R nnP) (Rpost := rcAdd1 R o)
      ho0 hHo hRc1 hpay.1 rfl rfl (by simp) hInv
      (fun c hc' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (by unfold rcAdd1; simp))
      (fun q hqo => by
        simp only [List.count_cons, List.count_nil, rcAdd1, hqo, ↓reduceIte, beq_iff_eq]
        by_cases h1 : q = nnP
        · subst h1; simp only [↓reduceIte]; split <;> omega
        · have h1' : nnP ≠ q := Ne.symm h1
          simp only [h1, h1', ↓reduceIte]; split <;> omega)
      (by simp [rcAdd1, hRo])
      (fun q hqo => by simp only [rcAdd1, hqo, ↓reduceIte]; split <;> omega)
      (fun q => by unfold rcAdd1; split <;> omega)
    rcases hstep with ⟨hleR, hleNe, hclH, hNewNe, hInv', hZone⟩
    let eo' : LkHeapObj := { eo with pay := .ctor [cvp, npp, nip, ap, cp, nnP] newSc }
    let H' : LkHeapMap := H.insert o eo'
    rcases sep_pure_l.mp hm with ⟨_, hm1⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
      (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
    obtain ⟨ho_w, w', hw1, hw2, hw3, hw4, hw5, hw6⟩ := hZone w
    have hsplit := lkHeapObjsMem_split_mem H w.nd ho_w hHo
    have hcomb := hmW
    dsimp only [LkZoneCoreData.mem] at hcomb
    rw [hsplit] at hcomb; unfold LkHeapObj.atPtr at hcomb
    rw [hpay.1] at hcomb; unfold LkObjPayload.atPtr at hcomb; dsimp only at hcomb
    have ha6 : ∀ a b c d e f : BitVec 64,
        array64 (o + 8#64) [a, b, c, d, e, f] =
        (cell64 (o + 8#64) a ⋆ cell64 (o + 16#64) b ⋆ cell64 (o + 24#64) c ⋆
         cell64 (o + 32#64) d ⋆ cell64 (o + 40#64) e ⋆ cell64 (o + 48#64) f) :=
      fun a b c d e f => by
      simp only [array64, sep_emp,
        show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
        show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
        show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
        show o + 32#64 + 8 = o + 40#64 by rw [BitVec.add_assoc]; rfl,
        show o + 40#64 + 8 = o + 48#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    have hb7 : ∀ x0 x1 x2 x3 x4 x5 x6 : UInt8,
        bytes (o + 56#64) [x0, x1, x2, x3, x4, x5, x6] =
        (cell (t := i8) (o + 56#64) x0.toBitVec ⋆ cell (t := i8) (o + 57#64) x1.toBitVec ⋆
         cell (t := i8) (o + 58#64) x2.toBitVec ⋆ cell (t := i8) (o + 59#64) x3.toBitVec ⋆
         cell (t := i8) (o + 60#64) x4.toBitVec ⋆ cell (t := i8) (o + 61#64) x5.toBitVec ⋆
         cell (t := i8) (o + 62#64) x6.toBitVec) := fun x0 x1 x2 x3 x4 x5 x6 => by
      have h := fin3_array_i8_eq_bytes (o + 56#64)
        [x0.toBitVec, x1.toBitVec, x2.toBitVec, x3.toBitVec,
         x4.toBitVec, x5.toBitVec, x6.toBitVec] (by simp)
      simp only [List.map, UInt8.ofBitVec_toBitVec] at h
      rw [← h]; simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl,
        show o + 56#64 + 1#64 = o + 57#64 by rw [BitVec.add_assoc]; rfl,
        show o + 57#64 + 1#64 = o + 58#64 by rw [BitVec.add_assoc]; rfl,
        show o + 58#64 + 1#64 = o + 59#64 by rw [BitVec.add_assoc]; rfl,
        show o + 59#64 + 1#64 = o + 60#64 by rw [BitVec.add_assoc]; rfl,
        show o + 60#64 + 1#64 = o + 61#64 by rw [BitVec.add_assoc]; rfl,
        show o + 61#64 + 1#64 = o + 62#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    simp only [List.length_cons, List.length_nil] at hcomb
    rw [show BitVec.ofNat 64 (8 + 6 * 8) = 56#64 by decide, ha6, hb7] at hcomb
    let Frest : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆
      cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) npp ⋆ cell64 (o + 24#64) nip ⋆
      cell64 (o + 32#64) ap ⋆ cell64 (o + 40#64) cp ⋆
      region (o + BitVec.ofNat 64 (8 + 6 * 8 + 7)) (eo.cap - (8 + 6 * 8 + 7)) ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H (w.addrs.erase o) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F
    refine ⟨oldNnp, (if ir then (1 : UInt8) else 0).toBitVec,
      (if iu then (1 : UInt8) else 0).toBitVec, (if imp then (1 : UInt8) else 0).toBitVec,
      (if ik then (1 : UInt8) else 0).toBitVec, (if hp then (1 : UInt8) else 0).toBitVec,
      (if he then (1 : UInt8) else 0).toBitVec, (if hleF then (1 : UInt8) else 0).toBitVec,
      Frest, by dsimp only [Frest]; framecalc using hcomb, fun m' hm' => ?_⟩
    have hcongr := lkHeapObjsMem_congr (w.addrs.erase o) fun q hq =>
      (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
    have hsplit' := lkHeapObjsMem_split_mem H' w.nd ho_w (lkHeapMap_insert_self _ _ _)
    have hbit : ∀ k : Nat, k ≤ 6 →
        ((flags >>> BitVec.ofNat 32 k) &&& 1#32).setWidth 8 = (bfl k).toBitVec := fun k hk => by
      have h := fin3_flag_bit_eq flags k hk
      dsimp only [bfl]; rw [← h, UInt8.toBitVec_ofBitVec]
    have hmW' : (w'.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
      dsimp only [LkZoneCoreData.mem]; rw [hw1, hw2, hw3, hw4, hw5, hw6, hsplit', ← hcongr]
      unfold LkHeapObj.atPtr; dsimp only [eo']; unfold LkObjPayload.atPtr; dsimp only
      simp only [List.length_cons, List.length_nil]
      rw [show BitVec.ofNat 64 (8 + 6 * 8) = 56#64 by decide, ha6, hb7]
      rw [← hbit 0 (by decide), ← hbit 1 (by decide), ← hbit 2 (by decide),
        ← hbit 3 (by decide), ← hbit 4 (by decide), ← hbit 5 (by decide),
        ← hbit 6 (by decide)]
      have hsh0 : flags >>> BitVec.ofNat 32 0 = flags := by
        change flags >>> 0#32 = flags; simp
      rw [hsh0]
      dsimp only [Frest] at hm'; framecalc using hm'
    have hmTZ' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' := by
      have hCore' := lkZoneCore_pack w' hmW'
      exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore'⟩
    have hIv' : LkInductiveVal.Realizes H' LkPersistMap.empty
        { toConstantVal := cv, numParams := np, numIndices := ni, all := allN, ctors := ctorsN,
          numNested := nn,
          isRec := (flags.toNat &&& 1) != 0, isUnsafe := (flags.toNat &&& 2) != 0,
          isImpredicative := (flags.toNat &&& 4) != 0, isK := (flags.toNat &&& 8) != 0,
          hasProjections := (flags.toNat &&& 16) != 0, hasEta := (flags.toNat &&& 32) != 0,
          hasLargeElim := (flags.toNat &&& 64) != 0, isReflexive := false } o := by
      have hmOn := hleNe.to_lkHeapMonoOn
      have hc' : LkTwoZoneCtor H' LkPersistMap.empty o 0 [cvp, npp, nip, ap, cp, nnP] newSc :=
        ⟨ho0, (hInv.1.1 o eo hHo).2,
         Or.inl ⟨eo', lkHeapMap_insert_self _ _ _, hpay.2.1, hpay.2.2, rfl⟩⟩
      refine ⟨rfl, cvp, npp, nip, ap, cp, nnP, hc',
        fin3_cval_monoOn hmOn hclH (hNewNe cvp (by simp)) hcvR,
        lkNatTwoZone_monoOn hmOn (hNewNe npp (by simp)) hnpR,
        lkNatTwoZone_monoOn hmOn (hNewNe nip (by simp)) hniR,
        lkListRealizes_monoOn hmOn hclH
          (fun _ _ hS hn => lkName_realizes_monoOn hmOn hclH hS hn)
          (hNewNe ap (by simp)) hallR,
        lkListRealizes_monoOn hmOn hclH
          (fun _ _ hS hn => lkName_realizes_monoOn hmOn hclH hS hn)
          (hNewNe cp (by simp)) hctR,
        lkNatTwoZone_monoOn hmOn (hNewNe nnP (by simp)) hNnR⟩
    exact hQ o H' m' hleR (by rw [ite_eq_right ho0]; exact hInv') (fun _ => ⟨_, hIv'⟩) hmTZ'

/-- Discharges fixed `v2RecValFinishSpec` from compiled `lkRecValFinishExtSpec` (`0` leaks,
`XPost := False`). -/
theorem v2_recValFinish_of_ext {xs : Tup Val [i64, i64, i64, i64, i32]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hs : v2RecValFinishSpec xs m Q X) : lkRecValFinishExtSpec xs m Q X := by
  rcases xs with ⟨rt, o, nminP, rulesP, flags, ⟨⟩⟩
  rcases hs with ⟨H, ext, R, nmin, rulesV, F, hoOk, hInv, hFr, hNminR, hRulesR, hm, hQ⟩
  dsimp only [lkRecValFinishExtSpec]
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0]; subst ho0
    have hInv0 : v2HeapInv H (rcAdd1 (rcAdd1 R rulesP) nminP) := by
      have hEq : bagAdd (v2BagOfOptPtr 0#64) (rcAdd1 (rcAdd1 R nminP) rulesP) =
          rcAdd1 (rcAdd1 R rulesP) nminP := by
        funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty, rcAdd1]
        split <;> split <;> omega
      exact hEq ▸ hInv
    exact v2HeapInv_dec hFr hInv0 hm fun _ H1 m1 hle01 _ hInv1 hm1 =>
      v2HeapInv_dec hFr hInv1 hm1 fun _ H2 m2 hle12 _ hInv2 hm2 => by
        have hle01R : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
          hle01.anti (fun p hp => heapReach_mono_root
            (fun q hq => by unfold rcSupp at hq; unfold rcSupp rcAdd1; split <;> omega) p hp)
        have hle02 := UnivTcWhnfDeepWpBase.lkHeapLeOn_reach_trans hInv.1.2.1
          (fun p hp => hInv.1.2.2.2.2.2.2.2 p (by
            unfold rcSupp at hp; unfold rcSupp bagAdd rcAdd1; split <;> split <;> omega))
          hle01R hle12
        exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hInv2)
          (fun h => absurd rfl h) hm2
  · rw [ite_eq_right ho0]
    rcases hoOk with rfl | ⟨rv, hRv, hAr, eo, hHo, hRc1⟩
    · exact absurd rfl ho0
    rcases rv with ⟨cv, allN, np, ni, nm, oldNm, oldRl, oldK, oldIu⟩
    rcases hRv with ⟨cvp, ap, npp, nip, nmp, oldMinp, oldRp, hc,
      hcvR, hallR, hnpR, hniR, hnmR, _, _⟩
    let oldSc : List UInt8 := [if oldK then 1 else 0, if oldIu then 1 else 0]
    have hpay : eo.pay = .ctor [cvp, ap, npp, nip, nmp, oldMinp, oldRp] oldSc ∧
        eo.hdr.tag.toNat = 0 ∧ eo.hdr.other.toNat = 7 := by
      rcases hc.2.2 with ⟨o0, ho0', htg, hoth, hp0⟩ | ⟨_, hpe, _⟩
      · rw [hHo, Option.some.injEq] at ho0'; subst ho0'; exact ⟨hp0, htg, hoth⟩
      · cases hpe
    let bfl (k : Nat) : UInt8 := if (flags.toNat &&& (2 ^ k)) != 0 then 1 else 0
    let newSc : List UInt8 := [bfl 0, bfl 1]
    have hRrest0 : rcAdd1 (rcAdd1 R nminP) rulesP o = 0 := by
      obtain ⟨addrs, _, _, hrc⟩ := hInv.1.2.2.2.2.2.2.1
      rcases hrc o eo hHo with hst | ⟨hle, _, _⟩
      · rw [hRc1] at hst; exact absurd hst (by decide)
      · rw [hRc1] at hle
        simp only [bagAdd, v2BagOfOptPtr, ho0, ↓reduceIte, bagSingle] at hle
        have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at hle; omega
    have hRo : R o = 0 := by
      unfold rcAdd1 at hRrest0; split at hRrest0 <;> split at hRrest0 <;> omega
    have hstep := fin3_inplace_ctor_step (rt := rt) (ext := ext)
      (oldObjs := [cvp, ap, npp, nip, nmp, oldMinp, oldRp])
      (newObjs := [cvp, ap, npp, nip, nmp, nminP, rulesP])
      (oldSc := oldSc) (newSc := newSc)
      (R := R) (Rrest := rcAdd1 (rcAdd1 R nminP) rulesP) (Rpost := rcAdd1 R o)
      ho0 hHo hRc1 hpay.1 rfl rfl (by simp) hInv
      (fun c hc' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (by unfold rcAdd1; by_cases h : c = rulesP <;> simp [h])
        · exact Or.inr (by unfold rcAdd1; simp))
      (fun q hqo => by
        simp only [List.count_cons, List.count_nil, rcAdd1, hqo, ↓reduceIte, beq_iff_eq]
        by_cases h1 : q = nminP
        · subst h1
          by_cases h2 : q = rulesP
          · subst h2; simp only [↓reduceIte]; split <;> split <;> omega
          · have h2' : rulesP ≠ q := Ne.symm h2
            simp only [h2, h2', ↓reduceIte]; split <;> split <;> omega
        · have h1' : nminP ≠ q := Ne.symm h1
          by_cases h2 : q = rulesP
          · subst h2; simp only [h1, h1', ↓reduceIte]; split <;> split <;> omega
          · have h2' : rulesP ≠ q := Ne.symm h2
            simp only [h1, h1', h2, h2', ↓reduceIte]; split <;> split <;> omega)
      (by simp [rcAdd1, hRo])
      (fun q hqo => by simp only [rcAdd1, hqo, ↓reduceIte]; split <;> split <;> omega)
      (fun q => by unfold rcAdd1; split <;> split <;> omega)
    rcases hstep with ⟨hleR, hleNe, hclH, hNewNe, hInv', hZone⟩
    let eo' : LkHeapObj := { eo with pay := .ctor [cvp, ap, npp, nip, nmp, nminP, rulesP] newSc }
    let H' : LkHeapMap := H.insert o eo'
    rcases sep_pure_l.mp hm with ⟨_, hm1⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
      (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
    obtain ⟨ho_w, w', hw1, hw2, hw3, hw4, hw5, hw6⟩ := hZone w
    have hsplit := lkHeapObjsMem_split_mem H w.nd ho_w hHo
    have hcomb := hmW
    dsimp only [LkZoneCoreData.mem] at hcomb
    rw [hsplit] at hcomb; unfold LkHeapObj.atPtr at hcomb
    rw [hpay.1] at hcomb; unfold LkObjPayload.atPtr at hcomb; dsimp only at hcomb
    have ha7 : ∀ a b c d e f g : BitVec 64,
        array64 (o + 8#64) [a, b, c, d, e, f, g] =
        (cell64 (o + 8#64) a ⋆ cell64 (o + 16#64) b ⋆ cell64 (o + 24#64) c ⋆
         cell64 (o + 32#64) d ⋆ cell64 (o + 40#64) e ⋆ cell64 (o + 48#64) f ⋆
         cell64 (o + 56#64) g) := fun a b c d e f g => by
      simp only [array64, sep_emp,
        show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
        show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
        show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
        show o + 32#64 + 8 = o + 40#64 by rw [BitVec.add_assoc]; rfl,
        show o + 40#64 + 8 = o + 48#64 by rw [BitVec.add_assoc]; rfl,
        show o + 48#64 + 8 = o + 56#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    have hb2 : ∀ x0 x1 : UInt8,
        bytes (o + 64#64) [x0, x1] =
        (cell (t := i8) (o + 64#64) x0.toBitVec ⋆ cell (t := i8) (o + 65#64) x1.toBitVec) :=
      fun x0 x1 => by
        have h := fin3_array_i8_eq_bytes (o + 64#64) [x0.toBitVec, x1.toBitVec] (by simp)
        simp only [List.map, UInt8.ofBitVec_toBitVec] at h
        rw [← h]; simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl,
          show o + 64#64 + 1#64 = o + 65#64 by rw [BitVec.add_assoc]; rfl]
    simp only [List.length_cons, List.length_nil] at hcomb
    rw [show BitVec.ofNat 64 (8 + 7 * 8) = 64#64 by decide, ha7, hb2] at hcomb
    let Frest : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆
      cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) ap ⋆ cell64 (o + 24#64) npp ⋆
      cell64 (o + 32#64) nip ⋆ cell64 (o + 40#64) nmp ⋆
      region (o + BitVec.ofNat 64 (8 + 7 * 8 + 2)) (eo.cap - (8 + 7 * 8 + 2)) ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H (w.addrs.erase o) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F
    refine ⟨oldMinp, oldRp, (if oldK then (1 : UInt8) else 0).toBitVec,
      (if oldIu then (1 : UInt8) else 0).toBitVec, Frest,
      by dsimp only [Frest]; framecalc using hcomb, fun m' hm' => ?_⟩
    have hcongr := lkHeapObjsMem_congr (w.addrs.erase o) fun q hq =>
      (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
    have hsplit' := lkHeapObjsMem_split_mem H' w.nd ho_w (lkHeapMap_insert_self _ _ _)
    have hbit : ∀ k : Nat, k ≤ 1 →
        ((flags >>> BitVec.ofNat 32 k) &&& 1#32).setWidth 8 = (bfl k).toBitVec := fun k hk => by
      have h := fin3_flag_bit_eq flags k (by omega)
      dsimp only [bfl]; rw [← h, UInt8.toBitVec_ofBitVec]
    have hmW' : (w'.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
      dsimp only [LkZoneCoreData.mem]; rw [hw1, hw2, hw3, hw4, hw5, hw6, hsplit', ← hcongr]
      unfold LkHeapObj.atPtr; dsimp only [eo']; unfold LkObjPayload.atPtr; dsimp only
      simp only [List.length_cons, List.length_nil]
      rw [show BitVec.ofNat 64 (8 + 7 * 8) = 64#64 by decide, ha7, hb2]
      rw [← hbit 0 (by decide), ← hbit 1 (by decide)]
      have hsh0 : flags >>> BitVec.ofNat 32 0 = flags := by
        change flags >>> 0#32 = flags; simp
      rw [hsh0]
      dsimp only [Frest] at hm'; framecalc using hm'
    have hmTZ' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' := by
      have hCore' := lkZoneCore_pack w' hmW'
      exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore'⟩
    have hRv' : LkRecursorVal.Realizes H' LkPersistMap.empty
        ⟨cv, allN, np, ni, nm, nmin, rulesV,
          (flags.toNat &&& 1) != 0, (flags.toNat &&& 2) != 0⟩ o := by
      have hmOn := hleNe.to_lkHeapMonoOn
      have hc' : LkTwoZoneCtor H' LkPersistMap.empty o 0
          [cvp, ap, npp, nip, nmp, nminP, rulesP] newSc :=
        ⟨ho0, (hInv.1.1 o eo hHo).2,
         Or.inl ⟨eo', lkHeapMap_insert_self _ _ _, hpay.2.1, hpay.2.2, rfl⟩⟩
      refine ⟨cvp, ap, npp, nip, nmp, nminP, rulesP, hc',
        fin3_cval_monoOn hmOn hclH (hNewNe cvp (by simp)) hcvR,
        lkListRealizes_monoOn hmOn hclH
          (fun _ _ hS hn => lkName_realizes_monoOn hmOn hclH hS hn)
          (hNewNe ap (by simp)) hallR,
        lkNatTwoZone_monoOn hmOn (hNewNe npp (by simp)) hnpR,
        lkNatTwoZone_monoOn hmOn (hNewNe nip (by simp)) hniR,
        lkNatTwoZone_monoOn hmOn (hNewNe nmp (by simp)) hnmR,
        lkNatTwoZone_monoOn hmOn (hNewNe nminP (by simp)) hNminR,
        lkListRealizes_monoOn hmOn hclH
          (fun _ _ hS hr => fin3_recRule_monoOn hmOn hclH hS hr)
          (hNewNe rulesP (by simp)) hRulesR⟩
    exact hQ o H' m' hleR (by rw [ite_eq_right ho0]; exact hInv')
      (fun _ => ⟨_, hRv', hAr⟩) hmTZ'

/-! ## 3. Direct Compiled `sfCanonΓL1` Discharges for All 3 Finishers -/

/-- Discharges fixed `v2CtorValSetUnsafeSpec` directly on compiled `lk_ctor_val_set_unsafe.body`
inside `sfCanonΓL1 lkSfRtLiveMod ro` (`XPost := False`, `0` leaks!). -/
theorem v2_ctorValSetUnsafe_of_compiled (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec := by
  have hSub : List.Sublist ([lk_ctor_set_uint8] ++ [lk_ctor_val_set_unsafe]) lkSfRtCoreEnv_fns :=
    fin3_core_decl_sub_rt
      (fin3_obj_sub_core
        (fin3_sublist_of_filter (fun (f : Fn) => f.name == "lk_ctor_set_uint8") rfl))
      (fin3_sublist_of_filter (fun (f : Fn) => f.name == "lk_ctor_val_set_unsafe") rfl)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_set_uint8]) (f := lk_ctor_val_set_unsafe)
    hSub (by t_kernel_rfl) lk_ctor_val_set_unsafe_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_ctor_val_set_unsafe_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd)
        xs m Q _ (v2_ctorValSetUnsafe_of_core hs)

/-- Discharges fixed `v2InductValFinishSpec` directly on compiled `lk_induct_val_finish.body`
inside `sfCanonΓL1 lkSfRtLiveMod ro` (`XPost := False`, `0` leaks!). -/
theorem v2_inductValFinish_of_compiled (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_finish" v2InductValFinishSpec := by
  have hSub : List.Sublist ([lk_dec, lk_ctor_set, lk_ctor_set_uint8] ++ [lk_induct_val_finish])
      lkSfRtCoreEnv_fns :=
    fin3_core_decl_sub_rt
      (fin3_obj_sub_core (fin3_sublist_of_filter
        (fun (f : Fn) => f.name == "lk_dec" || f.name == "lk_ctor_set" ||
          f.name == "lk_ctor_set_uint8") rfl))
      (fin3_sublist_of_filter (fun (f : Fn) => f.name == "lk_induct_val_finish") rfl)
  have hDec : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
    fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_ctor_set, lk_ctor_set_uint8])
    (f := lk_induct_val_finish) hSub (by t_kernel_rfl) lk_induct_val_finish_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_induct_val_finish_ext_wp _ hDec
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd)
        xs m Q _ (v2_inductValFinish_of_ext hs)

/-- Discharges fixed `v2RecValFinishSpec` directly on compiled `lk_rec_val_finish.body`
inside `sfCanonΓL1 lkSfRtLiveMod ro` (`XPost := False`, `0` leaks!). -/
theorem v2_recValFinish_of_compiled (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_val_finish" v2RecValFinishSpec := by
  have hSub : List.Sublist ([lk_dec, lk_ctor_set, lk_ctor_set_uint8] ++ [lk_rec_val_finish])
      lkSfRtCoreEnv_fns :=
    fin3_core_decl_sub_rt
      (fin3_obj_sub_core (fin3_sublist_of_filter
        (fun (f : Fn) => f.name == "lk_dec" || f.name == "lk_ctor_set" ||
          f.name == "lk_ctor_set_uint8") rfl))
      (fin3_sublist_of_filter (fun (f : Fn) => f.name == "lk_rec_val_finish") rfl)
  have hDec : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
    fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_ctor_set, lk_ctor_set_uint8])
    (f := lk_rec_val_finish) hSub (by t_kernel_rfl) lk_rec_val_finish_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_rec_val_finish_ext_wp _ hDec
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd)
        xs m Q _ (v2_recValFinish_of_ext hs)

/-! ## 4. `60 / 86` `v2SimpleIndL12ExternsOk` Composition (`0` Refutable Specs Remaining!) -/

/-- **Wired `60 / 86` `v2SimpleIndL12ExternsOk` Discharge (`v2SimpleIndL12ExternsOk_wired_fin3`):**
discharges all `3` previously-refutable in-place finishers (`lk_ctor_val_set_unsafe`,
`lk_induct_val_finish`, `lk_rec_val_finish`) directly from `sfCanonΓL1 lkSfRtLiveMod ro` on top of
`v2SimpleIndL12ExternsOk_wired`, leaving ZERO refutable specs in `v2SimpleIndL12ExternsOk`! -/
theorem v2SimpleIndL12ExternsOk_wired_fin3
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hAppAft : Γ₀.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hAppIdx : Γ₀.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hRepPfx : Γ₀.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkRecNm : Γ₀.Has "lk_mk_rec_name" v2MkRecNameSpec)
    (hLvlMkP : Γ₀.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLp2Lvl : Γ₀.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hChkStr : Γ₀.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hInfImp : Γ₀.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hMkPi : Γ₀.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hMkLam : Γ₀.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hNgInit : Γ₀.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hCvalMk : Γ₀.Has "lk_cval_mk" v2CvalMkSpec)
    (hAxMk : Γ₀.Has "lk_ax_val_mk" v2AxValMkSpec)
    (hIndMk : Γ₀.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hCtorMk : Γ₀.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hRuleMk : Γ₀.Has "lk_rec_rule_mk" v2RecRuleMkSpec)
    (hRecMk : Γ₀.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hCiAx : Γ₀.Has "lk_cinfo_mk_ax"
      (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
        LkConstInfo.axInfo))
    (hCiInd : Γ₀.Has "lk_cinfo_mk_induct"
      (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
        LkConstInfo.inductInfo))
    (hCiCtor : Γ₀.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo))
    (hCiRec : Γ₀.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec)
    (hEnvEr : Γ₀.Has "lk_env_erase" v2EnvEraseSpec)
    (hEnvCln : Γ₀.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) :=
  v2SimpleIndL12ExternsOk_wired api ro Ψ hΓ₀ hL1 hnd hB hAppAft hAppIdx hRepPfx hMkRecNm hLvlMkP
    hLp2Lvl hChkStr hInfImp hMkCd hMkPi hMkLam hNgInit hCvalMk hAxMk hIndMk
    (fun xs m Q X hs => hL1 _ _ _ xs m Q X (v2_inductValFinish_of_compiled ro hnd xs m Q X hs))
    hCtorMk
    (fun xs m Q X hs => hL1 _ _ _ xs m Q X (v2_ctorValSetUnsafe_of_compiled ro hnd xs m Q X hs))
    hRuleMk hRecMk
    (fun xs m Q X hs => hL1 _ _ _ xs m Q X (v2_recValFinish_of_compiled ro hnd xs m Q X hs))
    hCiAx hCiInd hCiCtor hCiRec hEnvAdd hEnvEr hEnvCln hTcClrC

/-- Composes `v2SimpleIndL12ExternsOk_wired_fin3` (`60 / 86` discharged, `0` refutable specs!)
into `lk_sf_v2_ad_add_inductive_total_safe`. -/
theorem lk_sf_v2_ad_add_inductive_wired_fin3_total_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hExit : v2Mr128CacheExitBridge rt pool)
    (hAppAft : Γ₀.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hAppIdx : Γ₀.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hRepPfx : Γ₀.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkRecNm : Γ₀.Has "lk_mk_rec_name" v2MkRecNameSpec)
    (hLvlMkP : Γ₀.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLp2Lvl : Γ₀.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hChkStr : Γ₀.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hInfImp : Γ₀.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hMkPi : Γ₀.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hMkLam : Γ₀.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hNgInit : Γ₀.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hCvalMk : Γ₀.Has "lk_cval_mk" v2CvalMkSpec)
    (hAxMk : Γ₀.Has "lk_ax_val_mk" v2AxValMkSpec)
    (hIndMk : Γ₀.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hCtorMk : Γ₀.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hRuleMk : Γ₀.Has "lk_rec_rule_mk" v2RecRuleMkSpec)
    (hRecMk : Γ₀.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hCiAx : Γ₀.Has "lk_cinfo_mk_ax"
      (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
        LkConstInfo.axInfo))
    (hCiInd : Γ₀.Has "lk_cinfo_mk_induct"
      (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
        LkConstInfo.inductInfo))
    (hCiCtor : Γ₀.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo))
    (hCiRec : Γ₀.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec)
    (hEnvEr : Γ₀.Has "lk_env_erase" v2EnvEraseSpec)
    (hEnvCln : Γ₀.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_total_safe api ro Ψ rt pool hΓ₀ hB hExit
    (v2SimpleIndL12ExternsOk_wired_fin3 api ro Ψ hΓ₀ hL1 hnd hB hAppAft hAppIdx hRepPfx hMkRecNm
      hLvlMkP hLp2Lvl hChkStr hInfImp hMkCd hMkPi hMkLam hNgInit hCvalMk hAxMk hIndMk hCtorMk
      hRuleMk hRecMk hCiAx hCiInd hCiCtor hCiRec hEnvAdd hEnvEr hEnvCln hTcClrC)

end

/-! ## 5. Concrete Finite-`Mem 64` Non-Vacuity Witness Builder & `0`-Hyp Theorem -/

private theorem fin3_wit_heap (nTail : Nat) (sc : List UInt8)
    (hSz : 8 + (nTail + 1) * 8 + sc.length ≤ 512) (hBig : 4 ≤ nTail) :
    ∃ (pTgt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (F : Mem 64 → Prop) (m : Mem 64)
      (pCval : BitVec 64) (eoTgt : LkHeapObj),
      pTgt ≠ 0#64 ∧ isTaggedScalar pTgt = false ∧
      H pTgt = some eoTgt ∧ eoTgt.hdr.rc = 1#32 ∧
      eoTgt.hdr.tag = 0#8 ∧ eoTgt.hdr.other = BitVec.ofNat 8 (nTail + 1) ∧
      eoTgt.pay = .ctor (pCval :: List.replicate nTail 1#64) sc ∧
      LkConstantVal.Realizes H LkPersistMap.empty ⟨.anonymous, [], .sort .zero⟩ pCval ∧
      v2HeapInv H (bagSingle pTgt) ∧
      LkExtFramed ext F ∧
      (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆ F) m := by
  obtain ⟨pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots, regs, m0,
    hDs0, hDsAl, hDsNw, _, _, _, _, _, hSort0, hSortAl, hSortNs, _,
    hCv0, hCvAl, hCvNs, _, _, _, _, _, _, _, _, _, hSl0, hSlAl, hSlNw, _,
    hnd7, _, _, hm0⟩ := wit_base_9reg_heap
  have hSlNs : isTaggedScalar pSlots = false := by
    have h0 : (pSlots &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
      change pSlots.toNat % 2 = 0; omega
    unfold isTaggedScalar; rw [h0]; rfl
  let sortObj : LkHeapObj :=
    ⟨⟨1#32, 24#16, 1#8, 3#8⟩, 32, .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)⟩
  let cvalObj : LkHeapObj :=
    ⟨⟨1#32, 32#16, 3#8, 0#8⟩, 32, .ctor [1#64, 1#64, pSort] []⟩
  let tgtHdr : LeanObjHdr :=
    ⟨1#32, BitVec.ofNat 16 (8 + (nTail + 1) * 8 + sc.length), BitVec.ofNat 8 (nTail + 1), 0#8⟩
  let tgtObj : LkHeapObj := ⟨tgtHdr, 512, .ctor (pCval :: List.replicate nTail 1#64) sc⟩
  let rm : LkRtMeta := ⟨pDs, 0, 16, 3, 0, 0⟩
  let dsRest : List (BitVec 64) := List.replicate 16 0#64
  have hSortB : ∃ mS, sortObj.atPtr pSort mS ∧ region pSort 32 mS :=
    ctorObj_mem_bytes_w (p := pSort) (hdr := sortObj.hdr) (cap := 32)
      (objs := [1#64]) (sc := scalarToBytes i64 (LkExpr.sort .zero).data)
      (by simp [scalarToBytes_length]; decide) (by decide)
  have hCvalB : ∃ mC, cvalObj.atPtr pCval mC ∧ region pCval 32 mC :=
    ctorObj_mem_bytes_w (p := pCval) (hdr := cvalObj.hdr) (cap := 32)
      (objs := [1#64, 1#64, pSort]) (sc := []) (by simp) (by decide)
  have hTgtB : ∃ mT, tgtObj.atPtr pSlots mT ∧ region pSlots 512 mT :=
    ctorObj_mem_bytes_w (p := pSlots) (hdr := tgtHdr) (cap := 512)
      (objs := pCval :: List.replicate nTail 1#64) (sc := sc) (by simp; omega) (by decide)
  have hRmB : ∃ mR, lkRtMetaMem witRt rm mR ∧ region (witRt + 1552#64) 48 mR :=
    rtMeta_mem_bytes_w witRt rm
  have hDsB : ∃ mD, lkDelStackMem rm [] dsRest 128 mD ∧ region pDs 128 mD := by
    refine ⟨(bytes64 dsRest).At pDs, ?_, ⟨bytes64 dsRest, by simp [bytes64_length, dsRest], rfl⟩⟩
    unfold lkDelStackMem
    simp only [rm, dsRest, sep_emp, Nat.sub_self, region_zero, List.nil_append]
    exact array64_bytes pDs dsRest (by simp [dsRest])
  obtain ⟨mS, hmS, hregS⟩ := hSortB
  obtain ⟨mC, hmC, hregC⟩ := hCvalB
  obtain ⟨mT, hmT, hregT⟩ := hTgtB
  obtain ⟨mR, hmR, hregR⟩ := hRmB
  obtain ⟨mD, hmD, hregD⟩ := hDsB
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hm0 : (region (witRt + 1552#64) 48 ⋆ _) m0)
    mR hmR hregR
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1 : (region pDs 128 ⋆ _) m1) mD hmD hregD
  obtain ⟨m3, hm3⟩ := region_replace_w (by fperm hm2 : (region pSort 32 ⋆ _) m2) mS hmS hregS
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3 : (region pCval 32 ⋆ _) m3) mC hmC hregC
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4 : (region pSlots 512 ⋆ _) m4) mT hmT hregT
  let H : LkHeapMap :=
    ((LkHeapMap.empty.insert pSort sortObj).insert pCval cvalObj).insert pSlots tgtObj
  let ext : AllocMap :=
    ((AllocMap.empty.insert pMut 16).insert pAxVal 32).insert pAxDecl 16
  let F : Mem 64 → Prop :=
    region witEnvRaw 64 ⋆ region witStRaw 216 ⋆
    region pMut 16 ⋆ region pAxVal 32 ⋆ region pAxDecl 16
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd7
  obtain ⟨⟨hDsMut, hDsSo, hDsCv, hDsAv, hDsAd, hDsSl⟩,
    ⟨hMutSo, hMutCv, hMutAv, hMutAd, hMutSl⟩,
    ⟨hSoCv, hSoAv, hSoAd, hSoSl⟩,
    ⟨hCvAv, hCvAd, hCvSl⟩,
    ⟨hAvAd, hAvSl⟩, hAdSl⟩ := hnd7
  have hSlNeCv : pSlots ≠ pCval := Ne.symm hCvSl
  have hSlNeSo : pSlots ≠ pSort := Ne.symm hSoSl
  have hCvNeSo : pCval ≠ pSort := Ne.symm hSoCv
  have hnd3 : [pSlots, pCval, pSort].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hSlNeCv, hSlNeSo⟩, hCvNeSo⟩
  have hH_sl : H pSlots = some tgtObj := lkHeapMap_insert_self _ _ _
  have hH_cv : H pCval = some cvalObj := by
    dsimp only [H]; rw [lkHeapMap_insert_ne _ hSlNeCv.symm, lkHeapMap_insert_self]
  have hH_so : H pSort = some sortObj := by
    dsimp only [H]
    rw [lkHeapMap_insert_ne _ hSlNeSo.symm, lkHeapMap_insert_ne _ hCvNeSo.symm,
      lkHeapMap_insert_self]
  have hH_other : ∀ q, q ≠ pSlots → q ≠ pCval → q ≠ pSort → H q = none := fun q h1 h2 h3 => by
    dsimp only [H]
    rw [lkHeapMap_insert_ne _ h1, lkHeapMap_insert_ne _ h2, lkHeapMap_insert_ne _ h3]; rfl
  let live0 : AllocMap :=
    ((((((AllocMap.empty.insert pDs 128).insert pMut 16).insert pSort 32).insert
      pCval 32).insert pAxVal 32).insert pAxDecl 16).insert pSlots 512
  have hLiveEq : ∀ q, live0 q =
      if q = pSlots then some 512
      else if q = pAxDecl then some 16
      else if q = pAxVal then some 32
      else if q = pCval then some 32
      else if q = pSort then some 32
      else if q = pMut then some 16
      else if q = pDs then some 128
      else none := fun q => by simp [live0, AllocMap.insert, AllocMap.empty]
  have hExtSub : ∀ p c, ext p = some c → live0 p = some c := by
    intro p c hp; simp only [ext, AllocMap.insert, AllocMap.empty] at hp; rw [hLiveEq]
    split at hp
    · subst_vars; simp [hp, hAdSl]
    split at hp
    · subst_vars; simp [hp, hAvSl, hAvAd]
    split at hp
    · subst_vars; simp [hp, hMutSl, hMutAd, hMutAv, hMutCv, hMutSo]
    · cases hp
  have hLiveIff : ∀ p, (∃ c, live0 p = some c) ↔
      (p ∈ [pSlots, pCval, pSort] ∨ p ∈ ([] : List (BitVec 64)) ∨
       (0 < rm.delCap ∧ p = rm.delStack) ∨ (∃ c, ext p = some c) ∨
       ∃ q o lcap, (H q = some o ∨ LkHeapMap.empty q = some o) ∧
         o.pay.mpzBuf? = some (p, lcap)) := by
    intro p; constructor
    · rintro ⟨c, hc⟩; rw [hLiveEq] at hc
      by_cases h1 : p = pSlots; · subst h1; left; simp
      by_cases h2 : p = pAxDecl; · subst h2; right; right; right; left; exact ⟨16, by simp [ext]⟩
      by_cases h3 : p = pAxVal
      · subst h3; right; right; right; left
        exact ⟨32, by simp [ext, AllocMap.insert, hAvAd]⟩
      by_cases h4 : p = pCval; · subst h4; left; simp
      by_cases h5 : p = pSort; · subst h5; left; simp
      by_cases h6 : p = pMut
      · subst h6; right; right; right; left
        exact ⟨16, by simp [ext, AllocMap.insert, hMutAd, hMutAv]⟩
      by_cases h7 : p = pDs; · subst h7; right; right; left; exact ⟨by simp [rm], rfl⟩
      simp [h1, h2, h3, h4, h5, h6, h7] at hc
    · rintro (hpH | hpQ | ⟨_, rfl⟩ | ⟨c, hc⟩ | ⟨q, o, lcap, hq | hq, hmpz⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpH
        rcases hpH with rfl | rfl | rfl
        · exact ⟨512, by rw [hLiveEq]; simp⟩
        · exact ⟨32, by rw [hLiveEq]; simp [hCvSl, hCvAd, hCvAv]⟩
        · exact ⟨32, by rw [hLiveEq]; simp [hSoSl, hSoAd, hSoAv, hSoCv]⟩
      · cases hpQ
      · exact ⟨128, by rw [hLiveEq]; simp [hDsSl, hDsAd, hDsAv, hDsCv, hDsSo, hDsMut]⟩
      · exact ⟨c, hExtSub p c hc⟩
      · by_cases h1 : q = pSlots
        · subst h1; rw [hH_sl, Option.some.injEq] at hq; subst hq; simp [tgtObj,
            LkObjPayload.mpzBuf?] at hmpz
        by_cases h2 : q = pCval
        · subst h2; rw [hH_cv, Option.some.injEq] at hq; subst hq; simp [cvalObj,
            LkObjPayload.mpzBuf?] at hmpz
        by_cases h3 : q = pSort
        · subst h3; rw [hH_so, Option.some.injEq] at hq; subst hq; simp [sortObj,
            LkObjPayload.mpzBuf?] at hmpz
        rw [hH_other q h1 h2 h3] at hq; cases hq
      · cases hq
  have hTZ : (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆ F) m5 := by
    have hObjs : lkHeapObjsMem H [pSlots, pCval, pSort] =
        (tgtObj.atPtr pSlots ⋆ cvalObj.atPtr pCval ⋆ sortObj.atPtr pSort) := by
      simp only [lkHeapObjsMem, hH_sl, hH_cv, hH_so, sep_emp]; ac_rfl
    have hCore : (LkZoneCoreInv witRt H [] LkHeapMap.empty 0 ext 0 ⋆ F) m5 := by
      have hmS5 : ((MultiHeapInv witRt regs live0 ⋆ lkRtMetaMem witRt rm ⋆
          lkDelStackMem rm [] dsRest 128 ⋆ lkHeapObjsMem H [pSlots, pCval, pSort] ⋆
          lkHeapObjsMem LkHeapMap.empty []) ⋆ F) m5 := by
        rw [hObjs]; simp only [lkHeapObjsMem, sep_emp]; dsimp only [F, live0]; fperm hm5
      refine sep_mono (fun mx hmx => ?_) hmS5
      refine ⟨regs, live0, rm, [pSlots, pCval, pSort], dsRest, 128, hnd3, by simp,
        fun _ => Or.inr rfl, fun p => ?_, fun _ => by simp [LkHeapMap.empty],
        by simp [rm], by simp [rm], by simp [rm], by simp [rm], fun h => by simp [rm] at h,
        fun _ => ⟨hDs0, by
          rw [hLiveEq]; simp [rm, hDsSl, hDsAd, hDsAv, hDsCv, hDsSo, hDsMut],
          by simp [rm], by decide, by simp [dsRest, rm]⟩,
        hExtSub, fun p o hpo => ?_, hLiveIff, hmx⟩
      · constructor
        · rintro ⟨o, ho⟩
          by_cases h1 : p = pSlots; · subst h1; simp
          by_cases h2 : p = pCval; · subst h2; simp
          by_cases h3 : p = pSort; · subst h3; simp
          rw [hH_other p h1 h2 h3] at ho; cases ho
        · intro hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨tgtObj, hH_sl⟩
          · exact ⟨cvalObj, hH_cv⟩
          · exact ⟨sortObj, hH_so⟩
      · rcases hpo with hp | hp
        · by_cases h1 : p = pSlots
          · subst h1; rw [hH_sl, Option.some.injEq] at hp; subst hp
            refine ⟨hSl0, hSlNs, hSlAl, by simp [tgtObj, tgtHdr], by rw [hLiveEq]; simp [tgtObj],
              ⟨by simp [tgtObj, tgtHdr, lkMaxCtorTag],
               by simp [tgtObj, tgtHdr, Nat.mod_eq_of_lt (by omega : nTail + 1 < 256)],
               by simp [lkMaxCtorNumObjs]; omega,
               ⟨by simp [tgtObj]; omega, by simp [tgtObj]⟩⟩,
              fun _ _ hm => by simp [tgtObj, LkObjPayload.mpzBuf?] at hm⟩
          by_cases h2 : p = pCval
          · subst h2; rw [hH_cv, Option.some.injEq] at hp; subst hp
            refine ⟨hCv0, hCvNs, hCvAl, by simp [cvalObj],
              by rw [hLiveEq]; simp [cvalObj, hCvSl, hCvAd, hCvAv],
              ⟨by simp [cvalObj, lkMaxCtorTag], by simp [cvalObj],
               by simp [lkMaxCtorNumObjs], ⟨by simp [cvalObj], by simp [cvalObj]⟩⟩,
              fun _ _ hm => by simp [cvalObj, LkObjPayload.mpzBuf?] at hm⟩
          by_cases h3 : p = pSort
          · subst h3; rw [hH_so, Option.some.injEq] at hp; subst hp
            refine ⟨hSort0, hSortNs, hSortAl, by simp [sortObj],
              by rw [hLiveEq]; simp [sortObj, hSoSl, hSoAd, hSoAv, hSoCv],
              ⟨by simp [sortObj, lkMaxCtorTag], by simp [sortObj],
               by simp [lkMaxCtorNumObjs],
               ⟨by simp [sortObj, scalarToBytes_length, Ty.bytes]; decide, by simp [sortObj]⟩⟩,
              fun _ _ hm => by simp [sortObj, LkObjPayload.mpzBuf?] at hm⟩
          rw [hH_other p h1 h2 h3] at hp; cases hp
        · cases hp
    have hPers : LkTwoZoneExtInv witRt H LkPersistMap.empty ext =
        LkZoneCoreInv witRt H [] LkHeapMap.empty 0 ext 0 := by
      funext mx; apply propext; unfold LkTwoZoneExtInv
      have hP0 : LkPersistMem LkPersistMap.empty = emp := by
        funext my; apply propext; constructor
        · rintro ⟨pA, _, hd, _, hmem⟩
          cases pA with
          | nil => exact hmem
          | cons x _ => obtain ⟨_, ho⟩ := (hd x).mpr List.mem_cons_self; cases ho
        · intro hmy
          exact ⟨[], List.nodup_nil, (fun _ => by simp [LkPersistMap.empty]),
            (fun _ _ h => by cases h), hmy⟩
      rw [hP0, sep_emp]; exact ⟨fun h => h.2, fun h => ⟨fun _ => Or.inr rfl, h⟩⟩
    rw [hPers]; exact hCore
  have hFr : LkExtFramed ext F := by
    intro q c hq mF hmF; simp only [ext, AllocMap.insert, AllocMap.empty] at hq
    split at hq
    · subst_vars; exact sep_mem_of_left (by dsimp only [F] at hmF; fperm hmF : (region q 16 ⋆ _) mF)
        (fun _ => mem_dom_of_region_pos (by decide))
    split at hq
    · subst_vars; exact sep_mem_of_left (by dsimp only [F] at hmF; fperm hmF : (region q 32 ⋆ _) mF)
        (fun _ => mem_dom_of_region_pos (by decide))
    split at hq
    · subst_vars; exact sep_mem_of_left (by dsimp only [F] at hmF; fperm hmF : (region q 16 ⋆ _) mF)
        (fun _ => mem_dom_of_region_pos (by decide))
    · cases hq
  have h1NeSl : (1#64 : BitVec 64) ≠ pSlots :=
    fun heq => by rw [← heq] at hSlNs; exact absurd hSlNs (by decide)
  have h1NeCv : (1#64 : BitVec 64) ≠ pCval :=
    fun heq => by rw [← heq] at hCvNs; exact absurd hCvNs (by decide)
  have h1NeSo : (1#64 : BitVec 64) ≠ pSort :=
    fun heq => by rw [← heq] at hSortNs; exact absurd hSortNs (by decide)
  have hInv : v2HeapInv H (bagSingle pSlots) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro p o hp
      by_cases h1 : p = pSlots; · subst h1; exact ⟨hSl0, hSlNs⟩
      by_cases h2 : p = pCval; · subst h2; exact ⟨hCv0, hCvNs⟩
      by_cases h3 : p = pSort; · subst h3; exact ⟨hSort0, hSortNs⟩
      rw [hH_other p h1 h2 h3] at hp; cases hp
    · intro p o hp c hc
      by_cases h1 : p = pSlots
      · subst h1; rw [hH_sl, Option.some.injEq] at hp; subst hp
        simp only [tgtObj, LkObjPayload.children, List.mem_cons, List.mem_replicate] at hc
        rcases hc with rfl | ⟨_, rfl⟩
        · exact Or.inr (Or.inr ⟨cvalObj, hH_cv⟩)
        · exact Or.inr (Or.inl (by decide))
      by_cases h2 : p = pCval
      · subst h2; rw [hH_cv, Option.some.injEq] at hp; subst hp
        simp only [cvalObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inr ⟨sortObj, hH_so⟩)
      by_cases h3 : p = pSort
      · subst h3; rw [hH_so, Option.some.injEq] at hp; subst hp
        simp only [sortObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact Or.inr (Or.inl (by decide))
      rw [hH_other p h1 h2 h3] at hp; cases hp
    · intro p e he
      by_cases h1 : p = pSlots
      · subst h1
        exact False.elim (fin3_no_liveExpr_of_big_ctor hH_sl rfl (by simp; omega) e he)
      by_cases h2 : p = pCval
      · subst h2
        have hbad : ∀ {tg : Nat} {os : List (BitVec 64)} {sb : List UInt8},
            LkTwoZoneCtor H LkPersistMap.empty p tg os sb → sb.length ≥ 8 → False := by
          intro tg os sb hc h8
          rcases hc.2.2 with ⟨o0, ho0, _, _, hp0⟩ | ⟨_, hpe, _⟩
          · rw [hH_cv, Option.some.injEq] at ho0; subst ho0
            simp only [cvalObj, LkObjPayload.ctor.injEq] at hp0
            rcases hp0 with ⟨_, rfl⟩; simp at h8
          · cases hpe
        cases e with
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases he with ⟨_, hc, _⟩
          exact False.elim (hbad hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
        | const _ _ | app _ _ | mdata _ _ =>
          rcases he with ⟨_, _, hc, _⟩
          exact False.elim (hbad hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
        | lam _ _ _ _ | forallE _ _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩
          exact False.elim (hbad hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
        | proj _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩
          exact False.elim (hbad hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
        | letE _ _ _ _ _ =>
          rcases he with ⟨_, _, _, _, hc, _⟩
          exact False.elim (hbad hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      by_cases h3 : p = pSort
      · subst h3
        have htg3 : ∀ {tg : Nat} {os : List (BitVec 64)} {sb : List UInt8},
            LkTwoZoneCtor H LkPersistMap.empty p tg os sb → tg = 3 := by
          intro tg os sb hc
          rcases hc.2.2 with ⟨o0, ho0, htg, _, _⟩ | ⟨_, hpe, _⟩
          · rw [hH_so, Option.some.injEq] at ho0; subst ho0; simpa [sortObj] using htg.symm
          · cases hpe
        cases e with
        | sort _ => exact ⟨by simp [lkMDataDepth], trivial⟩
        | bvar _ | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; have := htg3 hc; omega
        | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; have := htg3 hc; omega
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩; have := htg3 hc; omega
        | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; have := htg3 hc; omega
      · exfalso
        have hneH : ∀ {tg : Nat} {os : List (BitVec 64)} {sb : List UInt8},
            LkTwoZoneCtor H LkPersistMap.empty p tg os sb → False := by
          intro tg os sb hc
          rcases hc.2.2 with ⟨o0, ho0, _⟩ | ⟨_, hpe, _⟩
          · rw [hH_other p h1 h2 h3] at ho0; cases ho0
          · cases hpe
        cases e with
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hneH hc
        | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hneH hc
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩; exact hneH hc
        | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hneH hc
    · intro p o _ _ _ _ _ hp hpay
      by_cases h1 : p = pSlots
      · subst h1; rw [hH_sl, Option.some.injEq] at hp; subst hp; cases hpay
      by_cases h2 : p = pCval; · subst h2; rw [hH_cv, Option.some.injEq] at hp; subst hp; cases hpay
      by_cases h3 : p = pSort; · subst h3; rw [hH_so, Option.some.injEq] at hp; subst hp; cases hpay
      rw [hH_other p h1 h2 h3] at hp; cases hp
    · intro p o _ _ _ _ _ hp hpay
      by_cases h1 : p = pSlots
      · subst h1; rw [hH_sl, Option.some.injEq] at hp; subst hp; cases hpay
      by_cases h2 : p = pCval; · subst h2; rw [hH_cv, Option.some.injEq] at hp; subst hp; cases hpay
      by_cases h3 : p = pSort; · subst h3; rw [hH_so, Option.some.injEq] at hp; subst hp; cases hpay
      rw [hH_other p h1 h2 h3] at hp; cases hp
    · intro p o hp objs0 sc0 hpay
      by_cases h1 : p = pSlots
      · subst h1; rw [hH_sl, Option.some.injEq] at hp; subst hp
        injection hpay with h1' h2'; subst h1'; subst h2'
        simp [tgtObj, tgtHdr, Nat.mod_eq_of_lt (by omega : 8 + (nTail + 1) * 8 + sc.length < 65536)]
        omega
      by_cases h2 : p = pCval
      · subst h2; rw [hH_cv, Option.some.injEq] at hp; subst hp
        injection hpay with h1' h2'; subst h1'; subst h2'; simp [cvalObj]
      by_cases h3 : p = pSort
      · subst h3; rw [hH_so, Option.some.injEq] at hp; subst hp
        injection hpay with h1' h2'; subst h1'; subst h2'
        simp [sortObj, scalarToBytes_length, Ty.bytes]; decide
      rw [hH_other p h1 h2 h3] at hp; cases hp
    · refine ⟨[pSlots, pCval, pSort], hnd3, fun p => ?_, fun p o hp => ?_⟩
      · constructor
        · rintro ⟨o, ho⟩
          by_cases h1 : p = pSlots; · subst h1; simp
          by_cases h2 : p = pCval; · subst h2; simp
          by_cases h3 : p = pSort; · subst h3; simp
          rw [hH_other p h1 h2 h3] at ho; cases ho
        · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact ⟨tgtObj, hH_sl⟩
          · exact ⟨cvalObj, hH_cv⟩
          · exact ⟨sortObj, hH_so⟩
      · have hrep0 : ∀ q, q ≠ 1#64 → (List.replicate nTail (1#64 : BitVec 64)).count q = 0 :=
          fun q hq => List.count_eq_zero.mpr (fun hm => hq (List.eq_of_mem_replicate hm))
        by_cases h1 : p = pSlots
        · subst h1; rw [hH_sl, Option.some.injEq] at hp; subst hp; right
          simp only [lkInDeg, hH_sl, hH_cv, hH_so, tgtObj, cvalObj, sortObj, LkObjPayload.children,
            List.count_cons, List.count_nil, hrep0 p h1NeSl.symm, bagSingle,
            hSlNeCv.symm, hSlNeSo.symm, h1NeSl, beq_iff_eq, ↓reduceIte]
          simp [tgtHdr]
        by_cases h2 : p = pCval
        · subst h2; rw [hH_cv, Option.some.injEq] at hp; subst hp; right
          simp only [lkInDeg, hH_sl, hH_cv, hH_so, tgtObj, cvalObj, sortObj, LkObjPayload.children,
            List.count_cons, List.count_nil, hrep0 p h1NeCv.symm, bagSingle,
            hSlNeCv.symm, hCvNeSo.symm, h1NeCv, beq_iff_eq, ↓reduceIte]
          simp
        by_cases h3 : p = pSort
        · subst h3; rw [hH_so, Option.some.injEq] at hp; subst hp; right
          simp only [lkInDeg, hH_sl, hH_cv, hH_so, tgtObj, cvalObj, sortObj, LkObjPayload.children,
            List.count_cons, List.count_nil, hrep0 p h1NeSo.symm, bagSingle,
            hSlNeSo.symm, h1NeSo, beq_iff_eq, ↓reduceIte]
          simp [hCvNeSo]
        rw [hH_other p h1 h2 h3] at hp; cases hp
    · intro p hp; unfold rcSupp bagSingle at hp
      split at hp
      · subst_vars; exact Or.inr (Or.inr ⟨tgtObj, hH_sl⟩)
      · omega
    · intro p o _ _ _ _ _ hp hpay
      by_cases h1 : p = pSlots
      · subst h1; rw [hH_sl, Option.some.injEq] at hp; subst hp; cases hpay
      by_cases h2 : p = pCval; · subst h2; rw [hH_cv, Option.some.injEq] at hp; subst hp; cases hpay
      by_cases h3 : p = pSort; · subst h3; rw [hH_so, Option.some.injEq] at hp; subst hp; cases hpay
      rw [hH_other p h1 h2 h3] at hp; cases hp
    · intro p o _ _ _ _ _ _ hp hpay
      by_cases h1 : p = pSlots
      · subst h1; rw [hH_sl, Option.some.injEq] at hp; subst hp; cases hpay
      by_cases h2 : p = pCval; · subst h2; rw [hH_cv, Option.some.injEq] at hp; subst hp; cases hpay
      by_cases h3 : p = pSort; · subst h3; rw [hH_so, Option.some.injEq] at hp; subst hp; cases hpay
      rw [hH_other p h1 h2 h3] at hp; cases hp
  have hCvReal : LkConstantVal.Realizes H LkPersistMap.empty ⟨.anonymous, [], .sort .zero⟩ pCval :=
    ⟨1#64, 1#64, pSort, ⟨hCv0, hCvNs, Or.inl ⟨cvalObj, hH_cv, rfl, rfl, rfl⟩⟩,
     rfl, rfl, ⟨1#64, ⟨hSort0, hSortNs, Or.inl ⟨sortObj, hH_so, rfl, rfl, rfl⟩⟩, rfl,
       by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩⟩
  exact ⟨pSlots, H, ext, F, m5, pCval, tgtObj, hSl0, hSlNs, hH_sl, rfl, rfl, rfl, rfl,
    hCvReal, hInv, hFr, hTZ⟩

public section

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`)
Non-Vacuity Witness for All 3 Fixed In-Place Finishers (`v2_ind_fin3_compiled_zero_hyp`):**
proves with `0` hypotheses (`<= std3`, `0` ISA imports, `XPost := False`, `0` leaks):
1. All `3` fixed specs (`v2CtorValSetUnsafeSpec`, `v2InductValFinishSpec`, `v2RecValFinishSpec`)
   hold directly in real compiled `sfCanonΓL1 lkSfRtLiveMod witQuotRo`;
2. Concrete finite `Mem 64` heaps with non-null `rc = 1` `LkConstructorVal`, `LkInductiveVal`,
   and `LkRecursorVal` objects inhabit ALL `3` fixed specs and execute the real compiled C0 bodies
   in `sfCanonΓL1 lkSfRtLiveMod witQuotRo`! -/
theorem v2_ind_fin3_compiled_zero_hyp :
    ((sfCanonΓL1 lkSfRtLiveMod witQuotRo).Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod witQuotRo).Has "lk_induct_val_finish" v2InductValFinishSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod witQuotRo).Has "lk_rec_val_finish" v2RecValFinishSpec) ∧
    (∃ (pC : BitVec 64) (m : Mem 64),
      pC ≠ 0#64 ∧
      (sfCanonΓL1 lkSfRtLiveMod witQuotRo) "lk_ctor_val_set_unsafe" [i64, i32] [i64]
        (pC, 1#32, ()) m
        (fun (r, ()) m' => r = pC ∧
          ∃ H' ext F cv', v2HeapInv H' (bagSingle pC) ∧
            LkConstructorVal.Realizes H' LkPersistMap.empty cv' pC ∧
            (LkTwoZoneExtInv witRt H' LkPersistMap.empty ext ⋆ F) m')
        (fun _ _ _ _ => False)) ∧
    (∃ (pI : BitVec 64) (m : Mem 64),
      pI ≠ 0#64 ∧
      (sfCanonΓL1 lkSfRtLiveMod witQuotRo) "lk_induct_val_finish" [i64, i64, i64, i32] [i64]
        (witRt, pI, 1#64, 3#32, ()) m
        (fun (r, ()) m' =>
          ∃ H' ext F,
            v2HeapInv H' (if r = 0#64 then bagEmpty else rcAdd1 bagEmpty r) ∧
            (r ≠ 0#64 → ∃ iv', LkInductiveVal.Realizes H' LkPersistMap.empty iv' r) ∧
            (LkTwoZoneExtInv witRt H' LkPersistMap.empty ext ⋆ F) m')
        (fun _ _ _ _ => False)) ∧
    (∃ (pR : BitVec 64) (m : Mem 64),
      pR ≠ 0#64 ∧
      (sfCanonΓL1 lkSfRtLiveMod witQuotRo) "lk_rec_val_finish" [i64, i64, i64, i64, i32] [i64]
        (witRt, pR, 1#64, 1#64, 3#32, ()) m
        (fun (r, ()) m' =>
          ∃ H' ext F,
            v2HeapInv H' (if r = 0#64 then bagEmpty else rcAdd1 bagEmpty r) ∧
            (r ≠ 0#64 → ∃ rv', LkRecursorVal.Realizes H' LkPersistMap.empty rv' r ∧
              rv'.numParams + rv'.numMotives + rv'.numMinors + rv'.numIndices < 2 ^ 64) ∧
            (LkTwoZoneExtInv witRt H' LkPersistMap.empty ext ⋆ F) m')
        (fun _ _ _ _ => False)) := by
  have hnd := lkSfRtLiveMod_fns_nodup
  have hCtor := v2_ctorValSetUnsafe_of_compiled witQuotRo hnd
  have hInd := v2_inductValFinish_of_compiled witQuotRo hnd
  have hRec := v2_recValFinish_of_compiled witQuotRo hnd
  refine ⟨⟨hCtor, hInd, hRec⟩, ?_, ?_, ?_⟩
  · obtain ⟨pC, H, ext, F, m, pCv, eo, hp0, hpNs, hHp, hRc1, hTg, hOth, hPay, hCvR, hInv, hFr,
      hTZ⟩ := fin3_wit_heap 4 [0] (by decide) (by decide)
    have hCv : LkConstructorVal.Realizes H LkPersistMap.empty
        ⟨⟨.anonymous, [], .sort .zero⟩, .anonymous, 0, 0, 0, false⟩ pC :=
      ⟨pCv, 1#64, 1#64, 1#64, 1#64,
        ⟨hp0, hpNs, Or.inl ⟨eo, hHp, by simp [hTg], by simp [hOth], by simpa using hPay⟩⟩,
        hCvR, rfl, Or.inl (Or.inl ⟨by decide, by decide⟩), Or.inl (Or.inl ⟨by decide, by decide⟩),
        Or.inl (Or.inl ⟨by decide, by decide⟩)⟩
    have hBagEq : bagSingle pC = bagAdd (v2BagOfOptPtr pC) bagEmpty := by
      funext q; simp [bagAdd, v2BagOfOptPtr, hp0, bagEmpty]
    refine ⟨pC, m, hp0, hCtor (pC, 1#32, ()) m _ _
      ⟨witRt, H, ext, bagEmpty, F, Or.inr ⟨_, hCv, eo, hHp, hRc1⟩, hBagEq ▸ hInv, hFr, hTZ,
        fun H' m' _ hInv' hCv' hm' =>
          let ⟨cv', hcv'⟩ := hCv' hp0
          ⟨rfl, H', ext, F, cv', hBagEq.symm ▸ hInv', hcv', hm'⟩⟩⟩
  · obtain ⟨pI, H, ext, F, m, pCv, eo, hp0, hpNs, hHp, hRc1, hTg, hOth, hPay, hCvR, hInv, hFr,
      hTZ⟩ := fin3_wit_heap 5 [0, 0, 0, 0, 0, 0, 0] (by decide) (by decide)
    have hIv : LkInductiveVal.Realizes H LkPersistMap.empty
        ⟨⟨.anonymous, [], .sort .zero⟩, 0, 0, [], [], 0,
         false, false, false, false, false, false, false, false⟩ pI :=
      ⟨rfl, pCv, 1#64, 1#64, 1#64, 1#64, 1#64,
        ⟨hp0, hpNs, Or.inl ⟨eo, hHp, by simp [hTg], by simp [hOth], by simpa using hPay⟩⟩,
        hCvR, Or.inl (Or.inl ⟨by decide, by decide⟩), Or.inl (Or.inl ⟨by decide, by decide⟩),
        rfl, rfl, Or.inl (Or.inl ⟨by decide, by decide⟩)⟩
    have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr pI) (rcAdd1 bagEmpty 1#64)) := by
      have h1 := v2HeapInv_add_scalar hInv (Or.inr (by decide : isTaggedScalar 1#64 = true))
      have hEq : rcAdd1 (bagSingle pI) 1#64 =
          bagAdd (v2BagOfOptPtr pI) (rcAdd1 bagEmpty 1#64) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hp0, ↓reduceIte, bagSingle, bagEmpty]
        split <;> split <;> omega
      exact hEq ▸ h1
    refine ⟨pI, m, hp0, hInd (witRt, pI, 1#64, 3#32, ()) m _ _
      ⟨H, ext, bagEmpty, 0, F, Or.inr ⟨_, hIv, eo, hHp, hRc1⟩, hInvS, hFr,
        Or.inl (Or.inl ⟨by decide, by decide⟩), hTZ,
        fun _ H' m' _ hInv' hIv' hm' => ⟨H', ext, F, hInv', hIv', hm'⟩⟩⟩
  · obtain ⟨pR, H, ext, F, m, pCv, eo, hp0, hpNs, hHp, hRc1, hTg, hOth, hPay, hCvR, hInv, hFr,
      hTZ⟩ := fin3_wit_heap 6 [0, 0] (by decide) (by decide)
    have hRv : LkRecursorVal.Realizes H LkPersistMap.empty
        ⟨⟨.anonymous, [], .sort .zero⟩, [], 0, 0, 0, 0, [], false, false⟩ pR :=
      ⟨pCv, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64,
        ⟨hp0, hpNs, Or.inl ⟨eo, hHp, by simp [hTg], by simp [hOth], by simpa using hPay⟩⟩,
        hCvR, rfl, Or.inl (Or.inl ⟨by decide, by decide⟩), Or.inl (Or.inl ⟨by decide, by decide⟩),
        Or.inl (Or.inl ⟨by decide, by decide⟩), Or.inl (Or.inl ⟨by decide, by decide⟩), rfl⟩
    have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr pR) (rcAdd1 (rcAdd1 bagEmpty 1#64) 1#64)) := by
      have h1 := v2HeapInv_add_scalar
        (v2HeapInv_add_scalar hInv (Or.inr (by decide : isTaggedScalar 1#64 = true)))
        (Or.inr (by decide : isTaggedScalar 1#64 = true))
      have hEq : rcAdd1 (rcAdd1 (bagSingle pR) 1#64) 1#64 =
          bagAdd (v2BagOfOptPtr pR) (rcAdd1 (rcAdd1 bagEmpty 1#64) 1#64) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hp0, ↓reduceIte, bagSingle, bagEmpty]
        split <;> split <;> omega
      exact hEq ▸ h1
    refine ⟨pR, m, hp0, hRec (witRt, pR, 1#64, 1#64, 3#32, ()) m _ _
      ⟨H, ext, bagEmpty, 0, [], F, Or.inr ⟨_, hRv, by decide, eo, hHp, hRc1⟩, hInvS, hFr,
        Or.inl (Or.inl ⟨by decide, by decide⟩), rfl, hTZ,
        fun _ H' m' _ hInv' hRv' hm' => ⟨H', ext, F, hInv', hRv', hm'⟩⟩⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``v2_ind_fin3_compiled_zero_hyp
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2CapstoneWireIndFin3 OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 lkInductValFinishExtSpec
#assert_std3 lk_induct_val_finish_ext_wp
#assert_std3 lkRecValFinishExtSpec
#assert_std3 lk_rec_val_finish_ext_wp
#assert_std3 v2_ctorValSetUnsafe_of_core
#assert_std3 v2_inductValFinish_of_ext
#assert_std3 v2_recValFinish_of_ext
#assert_std3 v2_ctorValSetUnsafe_of_compiled
#assert_std3 v2_inductValFinish_of_compiled
#assert_std3 v2_recValFinish_of_compiled
#assert_std3 v2SimpleIndL12ExternsOk_wired_fin3
#assert_std3 lk_sf_v2_ad_add_inductive_wired_fin3_total_safe
#assert_std3 v2_ind_fin3_compiled_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndFin3

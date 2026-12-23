/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Total Memory-Safety Part 2 Binding Ops (`SingleFile/UnivTcMemSafeLowerPart2Bind`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) exact-RC discharge of:
1. `msMem_lctxValidateFvars_ok` (`lk_lctx_validate_fvars`);
2. `msMem_lctxMkPi_ok` (`lk_lctx_mk_pi` backed by `AlgExt1`, ZERO `LkExprBindFastOk`!);
3. `msMem_lctxMkLambda_ok` (`lk_lctx_mk_lambda` backed by `AlgExt1`, ZERO `LkExprBindFastOk`!).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Bind

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
  hiding lkExprMkBinderExtSpec lkExprMkLetExtSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore (LkExprListLiveBvr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
  hiding rcAddList rcAddList_nil rcAddList_cons
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcMemSafeLowerPart2Bind leaked arch imports: {arch.toList}"

private theorem lkExprListLiveBvr_exists {H : LkHeapMap} :
    ∀ {ptrs : List (BitVec 64)}, (∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE) →
      ∃ es : List LkExpr, es.length = ptrs.length ∧ LkExprListLiveBvr H es ptrs
  | [], _ => ⟨[], rfl, trivial⟩
  | p :: rest, hall => by
    obtain ⟨eE, he⟩ := hall p List.mem_cons_self
    obtain ⟨es, hlen, hrest⟩ :=
      lkExprListLiveBvr_exists (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    exact ⟨eE :: es, by simp [hlen], he, hrest⟩

private theorem lkExprListLiveBvr_take {H : LkHeapMap} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)} (k : Nat),
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H (es.take k) (ps.take k)
  | _, _, 0, _ => trivial
  | [], [], _ + 1, _ => trivial
  | _ :: _, _ :: _, k + 1, ⟨h1, h2⟩ => ⟨h1, lkExprListLiveBvr_take k h2⟩
  | [], _ :: _, _ + 1, h => False.elim h
  | _ :: _, [], _ + 1, h => False.elim h

private theorem lkExprListLiveBvr_mono {H H' : LkHeapMap} (hle : H ⊆_heap H') :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H' es ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ =>
    ⟨liveExprIn_mono_on hle.to_on (fun _ _ _ _ => trivial) trivial h1,
     lkExprListLiveBvr_mono hle h2⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem scalarToBytes_i8_b (u : BitVec 8) :
    scalarToBytes i8 u = [u.toNat.toUInt8] := by
  have hall : ∀ b : BitVec 8, scalarToBytes i8 b = [b.toNat.toUInt8] := by decide
  exact hall u

private theorem ms_validateList_ok {cfg Ψ H R A F d k m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) :
    ∀ (ps : List (BitVec 64)), (∀ p ∈ ps, ∃ eE, LiveExprIn H p eE) →
      (∀ r, Q (r, ()) m) → lkLctxValidateFvarsList (cfg.tc + 8#64) ps m Q
  | [], _, hQ => hQ 1#32
  | p :: rest, hall, hQ => by
    dsimp only [lkLctxValidateFvarsList]
    obtain ⟨eE, he⟩ := hall p List.mem_cons_self
    refine msMem_lctxFindDeclFvar_spec hm he fun dp _ => ?_
    by_cases hdp : dp = 0#64
    · rw [ite_eq_left hdp]; exact hQ 0#32
    · rw [ite_eq_right hdp]
      exact ms_validateList_ok hm rest (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hQ

private theorem ms_validateFvars_spec {cfg Ψ H R A_base F_base A F data sz cap capB ptrs d k m}
    {Q : Post [i32]} {X : XPost}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hQ : ∀ r, Q (r, ()) m) :
    lkLctxValidateFvarsSpec (cfg.tc + 8#64, sz, data, ()) m Q X := by
  dsimp only [lkLctxValidateFvarsSpec]
  rw [ite_eq_right cfg.tc8Ne]
  by_cases hsz0 : sz = 0#64
  · rw [ite_eq_left hsz0]; exact hQ 1#32
  · rw [ite_eq_right hsz0]
    by_cases hd0 : data = 0#64
    · rw [ite_eq_left hd0]; exact hQ 0#32
    · rw [ite_eq_right hd0]
      obtain ⟨Rarr, hRarr⟩ := msMem_objVec_array64 htok hm hd0
      have hlen : ptrs.length = sz.toNat := htok.1.symm
      have hfit : ptrs.length * 8 < 2 ^ 64 := by
        have := htok.2.1; have := htok.2.2.1; omega
      exact ⟨ptrs, Rarr, hlen, hfit, hRarr, ms_validateList_ok hm ptrs hptrs hQ⟩

private theorem array64_split_take_b (p : BitVec 64) :
    ∀ (xs : List (BitVec 64)) (k : Nat), k ≤ xs.length → 8 * xs.length < 2 ^ 64 →
      array64 p xs =
        (array64 p (xs.take k) ⋆ array64 (p + BitVec.ofNat 64 (k * 8)) (xs.drop k)) := by
  intro xs; induction xs generalizing p with
  | nil =>
    intro k hk _; simp at hk; subst hk; simp [array64]; funext m; rw [emp_sep]
  | cons a rest ih =>
    intro k hk hfit
    cases k with
    | zero =>
      simp only [List.take_zero, List.drop_zero, show BitVec.ofNat 64 (0 * 8) = 0#64 from rfl,
        BitVec.add_zero, array64_nil]
      funext m; rw [emp_sep]
    | succ k' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, array64_cons]
      simp only [List.length_cons] at hk hfit
      have hsub := ih (p + 8) k' (by omega) (by omega)
      rw [hsub]
      have haddr : p + 8 + BitVec.ofNat 64 (k' * 8) = p + BitVec.ofNat 64 ((k' + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [haddr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ms_lctxFindDecl_on_alg {cfg Ψ H0 H A F dyn cs ngPfx ngIdx nodes}
    {R_tot : BitVec 64 → Nat} {fidp : BitVec 64} {fid : LkName} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt : LkAlgRcState cfg.M H R_tot)
    (hch : LiveLctxChainMemSafe H nodes dyn.head)
    (hfid : LiveNameIn H fidp fid)
    (hm : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F) m)
    (hQ : ∀ dp, (dp ≠ 0#64 → ∃ fid', LiveLctxEntryMemSafe H dp fid' ∧
        HeapReach H (fun q => q = dyn.head) dp) → Q (dp, ()) m) :
    lkLctxFindDeclSpec (cfg.tc + 8#64, fidp, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  dsimp only [lkLctxFindDeclSpec]
  have hfid0 : fidp ≠ 0#64 := by
    cases fid with
    | anonymous => rw [hfid]; decide
    | str _ _ => rcases hfid with ⟨_, _, hc, _⟩; exact hc.1
    | num _ _ => rcases hfid with ⟨_, _, hc, _⟩; exact hc.1
  rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hfid0)]
  obtain ⟨nds, hchAt, hall⟩ := liveLctxChainMemSafe_to_chainAt hinv hch
  have hLctxM : ∃ Rctx,
      (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rctx) m := by
    unfold msRestMem lkTypeCheckerMem at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨Rctx, hRctx⟩ := hLctxM
  refine ⟨LiveNatIn H, fid, dyn.head, dyn.numIdx, cfg.pool, nds, Rctx,
    lkNatPairCompat_of_liveHeapInv hinv hSt.2.2.2.2.1, lkNameMemAt_det_of_wf hSt.1,
    liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchAt, ?_⟩
  refine hQ (lkLctxChainLookup fid.hash fid nds) fun hne => ?_
  have hmemL : ∃ nd' ∈ nds, lkLctxChainLookup fid.hash fid nds = nd'.declPtr := by
    clear hall hchAt
    induction nds with
    | nil => simp [lkLctxChainLookup] at hne
    | cons a rest ih =>
      unfold lkLctxChainLookup at hne ⊢
      by_cases hh : a.hashVal = fid.hash
      · rw [ite_eq_left hh] at hne ⊢
        by_cases hb : (a.fvarName == fid) = true
        · rw [ite_eq_left hb]; exact ⟨a, List.mem_cons_self, rfl⟩
        · rw [ite_eq_right hb] at hne ⊢
          obtain ⟨x, hx, heq⟩ := ih hne; exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
      · rw [ite_eq_right hh] at hne ⊢
        obtain ⟨x, hx, heq⟩ := ih hne; exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
  obtain ⟨nd', hnd', heq⟩ := hmemL
  rw [heq]; exact ⟨nd'.fvarName, (hall nd' hnd').2.2.1, (hall nd' hnd').2.2.2⟩

private theorem array64_det_b (p : BitVec 64) :
    ∀ {xs : List (BitVec 64)} {m1 m2 : Mem 64}, array64 p xs m1 → array64 p xs m2 → m1 = m2
  | [], _, _, h1, h2 => by
    simp only [array64_nil] at h1 h2
    exact (emp_iff.mp h1).trans (emp_iff.mp h2).symm
  | x :: rest, m1, m2, h1, h2 => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have ha : a1 = a2 := ha1.symm.trans ha2
    have hb : b1 = b2 := array64_det_b (p + 8#64) hb1 hb2
    rw [ha, hb]

private theorem lkExprMkBinderExtSpec_eq_b (tag : Nat) (seed : BitVec 32) :
    UnivAlgLctxWpBase.lkExprMkBinderExtSpec tag seed =
      UnivAlgExprWpBase.lkExprMkBinderExtSpec tag seed := rfl

private theorem lkExprMkLetExtSpec_eq_b :
    UnivAlgLctxWpBase.lkExprMkLetExtSpec = UnivAlgExprWpBase.lkExprMkLetExtSpec := rfl

private theorem liveNameIn_liveObjAt_b {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)
  | num _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)

private theorem ms_binding_loop_ok {cfg Ψ H0 R A F dyn cs R_pin ngPfx ngIdx
    nodes data} {ptrs : List (BitVec 64)} {es0 : List LkExpr}
    {R_pin1 : BitVec 64 → Nat} {isLam remDead : Bool}
    (hfit : 8 * ptrs.length < 2 ^ 64)
    (hExtFr : LkExtFramed (allocMapUnion cs.bufLive A)
      (msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F))
    (hFarr : ∀ mF, F mF → data ≠ 0#64 → ∃ Rf, (array64 data ptrs ⋆ Rf) mF)
    (hFsplit : ∀ (j : Nat), j ≤ ptrs.length → data ≠ 0#64 →
      ∃ F_sub : Mem 64 → Prop,
        (∀ m0, F m0 → (array64 data (ptrs.take j) ⋆ F_sub) m0) ∧
        (∀ m0, (array64 data (ptrs.take j) ⋆ F_sub) m0 → F m0))
    (hPin : LkStrongPinBase H0 R_pin1)
    (hRge : ∀ q, msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q ≤ R_pin1 q)
    (hBvr0 : LkExprListLiveBvr H0 es0 ptrs) (hesLen : es0.length = ptrs.length) :
    ∀ (k : Nat) (Hk : LkHeapMap) (curR : BitVec 64) (curE : LkExpr) (mk : Mem 64)
      {Q : Post [i64]},
      k ≤ ptrs.length → (k ≠ 0 → data ≠ 0#64) →
      H0 ⊆_heap Hk →
      LkAlgRcState cfg.M Hk (rcAdd1 R_pin1 curR) →
      LiveExprIn Hk curR curE →
      LiveLctxChainMemSafe Hk nodes dyn.head →
      (LkTwoZoneExtInv cfg.rt Hk LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
        msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F) mk →
      (∀ res H' m', LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H' →
        LkAlgRcState cfg.M H' (if res = 0#64 then R_pin1 else rcAdd1 R_pin1 res) →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
          msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F) m' →
        (res ≠ 0#64 → ∃ rE, LiveExprIn H' res rE) → Q (res, ()) m') →
      lkLctxMkBindingLoopExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarHeapSpec
        lkExprLowerLooseBVarsRcSpec cfg.rt (cfg.tc + 8#64) cfg.pool data isLam
          remDead k curR mk Q := by
  intro k; induction k with
  | zero =>
    intro Hk curR curE mk Q _ _ _ hSt hcur _ hm hQ
    dsimp only [lkLctxMkBindingLoopExtSpec]
    have hcur0 : curR ≠ 0#64 := liveExprIn_ne_zero hcur
    exact hQ curR Hk mk (LkHeapLeOn.refl _ Hk) (by rw [ite_eq_right hcur0]; exact hSt) hm
      (fun _ => ⟨curE, hcur⟩)
  | succ k ih =>
    intro Hk curR curE mk Q hkLe hneData hLe0 hSt hcur hch hm hQ
    dsimp only [lkLctxMkBindingLoopExtSpec]
    have hdNe : data ≠ 0#64 := hneData (Nat.succ_ne_zero k)
    have hArrM : ∃ Rarr, (array64 data ptrs ⋆ Rarr) mk := by
      unfold msRestMem at hm
      obtain ⟨m1, m2, rfl, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm : (F ⋆ _) mk)
      obtain ⟨Rf, hRf⟩ := hFarr m1 hm1 hdNe
      exact ⟨Rf ⋆ _, by
        have h0 : ((array64 data ptrs ⋆ Rf) ⋆ _) (m1 ∪ m2) :=
          sep_iff.mpr ⟨m1, m2, rfl, hd, hRf, hm2⟩
        fperm h0⟩
    obtain ⟨Rarr, hRarr⟩ := hArrM
    have hkLt : k < ptrs.length := by omega
    obtain ⟨Rf0, hRf0⟩ := array64_frame_rd64 hRarr k hkLt
    have haddrK : data + BitVec.ofNat 64 k * 8#64 = data + BitVec.ofNat 64 (k * 8) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [← haddrK] at hRf0
    let fv := ptrs[k]'hkLt
    have hBvrK : LkExprListLiveBvr Hk es0 ptrs := lkExprListLiveBvr_mono hLe0 hBvr0
    have hfvLive : ∃ fvE, LiveExprIn Hk fv fvE := by
      have aux : ∀ {es : List LkExpr} {ps : List (BitVec 64)} (i : Nat) (hi : i < ps.length),
          LkExprListLiveBvr Hk es ps → ∃ eE, LiveExprIn Hk (ps[i]'hi) eE := by
        intro es; induction es with
        | nil => intro ps i hi h; cases ps with | nil => cases hi | cons _ _ => cases h
        | cons e er ihe =>
          intro ps i hi h; cases ps with
          | nil => cases hi
          | cons p pr =>
            cases i with
            | zero => exact ⟨e, h.1⟩
            | succ i' => exact ihe i' (by simp at hi; omega) h.2
      exact aux k hkLt hBvrK
    obtain ⟨fvE, hfvE⟩ := hfvLive
    have hfvNe0 : fv ≠ 0#64 := liveExprIn_ne_zero hfvE
    have hinvK := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
    have hfvTagM : ∃ hdr : LeanObjHdr, isTaggedScalar fv = false ∧ hdr.tag.toNat = lkExprTag fvE ∧
        ∃ Rh, (LeanObjHdr.bytesRep.atPtr fv hdr ⋆ Rh) mk := by
      have fromC : ∀ {tag objs sc}, LkTwoZoneCtor Hk LkPersistMap.empty fv tag objs sc →
          tag = lkExprTag fvE → ∃ hdr : LeanObjHdr, isTaggedScalar fv = false ∧
            hdr.tag.toNat = lkExprTag fvE ∧ ∃ Rh, (LeanObjHdr.bytesRep.atPtr fv hdr ⋆ Rh) mk :=
        fun hc ht => by
          obtain ⟨hdr, Rh, ht8, _, _, hmC⟩ := liveCtor_sep hinvK hc
          exact ⟨hdr, hc.2.1, ht8.trans ht, _, by fperm hmC⟩
      cases fvE with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases hfvE with ⟨_, hc, _⟩; exact fromC hc rfl
      | const _ _ | app _ _ | mdata _ _ => rcases hfvE with ⟨_, _, hc, _⟩; exact fromC hc rfl
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases hfvE with ⟨_, _, _, hc, _⟩; exact fromC hc rfl
      | letE _ _ _ _ _ => rcases hfvE with ⟨_, _, _, _, hc, _⟩; exact fromC hc rfl
    obtain ⟨fvHdr, hfvNs, hfvTag, RhFv, hRhFv⟩ := hfvTagM
    refine ⟨fv, Rf0, hRf0, ?_⟩
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hfvNe0 h; rw [hfvNs] at h; cases h)]
    -- `lkObjTagSpec (fv, ())`
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hfvNs]; decide)]
    refine ⟨fvHdr, RhFv, hRhFv, ?_⟩
    have hFail : ∀ (Hcur : LkHeapMap) (mcur : Mem 64),
        LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk Hcur →
        LkAlgRcState cfg.M Hcur (rcAdd1 R_pin1 curR) →
        (LkTwoZoneExtInv cfg.rt Hcur LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
          msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F) mcur →
        lkDecExtCoreSpec (cfg.rt, curR, ()) mcur (fun _ m' => Q (0#64, ()) m')
          (fun _ _ _ _ => False) := fun Hcur mcur hleCur hStCur hmCur =>
      lkAlgRc_dec hExtFr hStCur hmCur fun _ H' m' hle' hSt' hm' =>
        have hfpK := liveFootprint_reach hSt.2.1 (fun q hq =>
          hSt.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R_pin1 curR q hq))
        hQ 0#64 H' m' (hleCur.trans (hle'.anti (heapReach_of_heapLeOn ⟨hfpK.2, hfpK.1⟩ hleCur
          (fun _ h => TwoZoneReach.root h)))) (by rw [ite_eq_left rfl]; exact hSt') hm'
          (fun h => absurd rfl h)
    by_cases hftag : fvHdr.tag.setWidth 32 ≠ 1#32
    · rw [ite_eq_left hftag]; exact hFail Hk mk (LkHeapLeOn.refl _ Hk) hSt hm
    · rw [ite_eq_right hftag]
      have htag1 : fvHdr.tag.toNat = 1 := by
        have h1 : fvHdr.tag.setWidth 32 = 1#32 := Decidable.of_not_not hftag
        have htn := congrArg BitVec.toNat h1
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := fvHdr.tag.isLt; omega)] at htn
        exact htn
      have hfvIsFvar : ∃ fid, fvE = .fvar fid := by
        cases fvE <;> simp only [lkExprTag] at hfvTag <;> first | exact ⟨_, rfl⟩ | omega
      obtain ⟨fid, rfl⟩ := hfvIsFvar
      obtain ⟨fidp, hcFv, hfid⟩ := hfvE
      obtain ⟨_, _, _, _, _, hmFv⟩ := liveCtor_sep hinvK hcFv
      rw [array64_cons, array64_nil] at hmFv
      have hfv0 : fv + 8#64 + ((0#32).setWidth 64 <<< 3) = fv + 8#64 := by simp
      refine ⟨fidp, _, by rw [hfv0]; fperm hmFv, ?_⟩
      refine ms_lctxFindDecl_on_alg hSt hch hfid hm fun decl hdecl => ?_
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0]; exact hFail Hk mk (LkHeapLeOn.refl _ Hk) hSt hm
      · rw [ite_eq_right hd0]
        obtain ⟨fid', hent, _⟩ := hdecl hd0
        -- Helper: run `lkExprAbstractRcSpec` on `(ep, BitVec.ofNat 64 k, data)`!
        have hRunAbs : ∀ {Ha : LkHeapMap} {Ra : BitVec 64 → Nat} {ep : BitVec 64} {eE : LkExpr}
            {ma : Mem 64} {Qa : Post [i64]},
            H0 ⊆_heap Ha → LkAlgRcState cfg.M Ha Ra → LiveExprIn Ha ep eE →
            (LkTwoZoneExtInv cfg.rt Ha LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
              msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F) ma →
            (∀ r H' m', Ha ⊆_heap H' →
              LkAlgRcState cfg.M H' (if r = 0#64 then Ra else rcAdd1 Ra r) →
              (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
                msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F) m' →
              (r ≠ 0#64 → LiveExprIn H' r (eE.abstractPure 0 (es0.take k))) → Qa (r, ()) m') →
            lkExprAbstractRcSpec (cfg.rt, cfg.pool, ep, BitVec.ofNat 64 k, data, ()) ma Qa
              (fun _ _ _ _ => False) := by
          intro Ha Ra ep eE ma Qa hLeA hStA heA hmA hQa
          dsimp only [lkExprAbstractRcSpec]
          -- Split `array64 data (ptrs.take k)` out of `F` inside `msRestMem`!
          obtain ⟨F_sub, hFto, hFfrom⟩ := hFsplit k (by omega) hdNe
          let F_restA : Mem 64 → Prop := msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F_sub
          have hFrA : LkExtFramed (allocMapUnion cs.bufLive A)
              (array64 data (ptrs.take k) ⋆ F_restA) := fun q c hq m0 hm0 => by
            apply hExtFr q c hq m0
            dsimp only [F_restA] at hm0; unfold msRestMem at hm0 ⊢
            have h1 := sep_mono (P := array64 data (ptrs.take k) ⋆ F_sub) hFfrom (by fperm hm0)
            fperm h1
          have hmA' : (LkTwoZoneExtInv cfg.rt Ha LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
              array64 data (ptrs.take k) ⋆ F_restA) ma := by
            dsimp only [F_restA]; unfold msRestMem at hmA ⊢
            have h1 := sep_mono (P := F) hFto (by fperm hmA); fperm h1
          have hBvrA := lkExprListLiveBvr_take k (lkExprListLiveBvr_mono hLeA hBvr0)
          refine ⟨cfg.M, Ha, Ra, allocMapUnion cs.bufLive A, eE, es0.take k, ptrs.take k, F_restA,
            hFrA, hStA, heA, hBvrA, by simp [hesLen, Nat.min_eq_left (by omega : k ≤ ptrs.length),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)],
            by simp [Nat.min_eq_left (by omega : k ≤ ptrs.length)]; omega, hmA',
            fun r H' m' hle' hSt' hm' hr => hQa r H' m' hle' hSt' (by
              dsimp only [F_restA] at hm'; unfold msRestMem at hm' ⊢
              have h1 := sep_mono (P := array64 data (ptrs.take k) ⋆ F_sub) hFfrom (by fperm hm')
              fperm h1) hr⟩
        -- Extract `uname`, `dtype`, `dtag` from `hent : LiveLctxEntryMemSafe Hk decl fid'`!
        rcases hent with ⟨idxp, dfidp, unp, typ, _, un, tyE, bi, hcD, _, _, hun, hty⟩ |
            ⟨idxp, dfidp, unp, typ, valp, _, un, tyE, valE, hcD, _, _, hun, hty, hval⟩
        · -- cdecl (tag 0)!
          obtain ⟨dhdr, _, hdTag, _, _, hmD⟩ := liveCtor_sep hinvK hcD
          have h16 : decl + 8#64 + 8 = decl + 16#64 := by rw [BitVec.add_assoc]; rfl
          have h24 : decl + 16#64 + 8 = decl + 24#64 := by rw [BitVec.add_assoc]; rfl
          have h32 : decl + 24#64 + 8 = decl + 32#64 := by rw [BitVec.add_assoc]; rfl
          have h40 : decl + BitVec.ofNat 64 (8 + [idxp, dfidp, unp, typ].length * 8) =
              decl + 40#64 := rfl
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
            h16, h24, h32, h40, ← scalarToBytes_i8_b bi.toU8] at hmD
          have hd24 : decl + 8#64 + ((2#32).setWidth 64 <<< 3) = decl + 24#64 := by
            rw [BitVec.add_assoc]; rfl
          have hd32 : decl + 8#64 + ((3#32).setWidth 64 <<< 3) = decl + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          refine ⟨unp, _, by rw [hd24]; fperm hmD, typ, _, by rw [hd32]; fperm hmD, ?_⟩
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcD.2.1]; decide)]
          refine ⟨dhdr, _, by fperm hmD, ?_⟩
          have hdTag0 : dhdr.tag.setWidth 32 ≠ 1#32 := by
            intro h; have htn := congrArg BitVec.toNat h
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := dhdr.tag.isLt; omega),
              hdTag] at htn
            exact absurd htn (by decide)
          rw [ite_eq_right hdTag0]
          refine hRunAbs hLe0 hSt hty hm fun atype H1 m1 hle1 hSt1 hm1 hatype => ?_
          by_cases ha0 : atype = 0#64
          · rw [ite_eq_left ha0]; rw [ite_eq_left ha0] at hSt1
            exact hFail H1 m1 hle1.to_on hSt1 hm1
          · rw [ite_eq_right ha0]; rw [ite_eq_right ha0] at hSt1
            have hbiM : ∃ Rbi,
                (cell (t := i8) (decl + 8#64 + (32#32).setWidth 64) bi.toU8 ⋆ Rbi) m1 := by
              have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1
              have hcD1 := lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn trivial hcD
              obtain ⟨_, _, _, _, _, hmD1⟩ := liveCtor_sep hinv1 hcD1
              rw [h40, ← scalarToBytes_i8_b bi.toU8,
                show bytes (decl + 40#64) (scalarToBytes i8 bi.toU8) =
                  cell (t := i8) (decl + 40#64) bi.toU8 from rfl] at hmD1
              have hd40 : decl + 8#64 + (32#32).setWidth 64 = decl + 40#64 := by
                rw [BitVec.add_assoc]; rfl
              refine ⟨_, by rw [hd40]; fperm hmD1⟩
            obtain ⟨Rbi, hRbi⟩ := hbiM
            refine ⟨bi.toU8, Rbi, hRbi, ?_⟩
            have hun1 : LiveNameIn H1 unp un :=
              liveNameIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hun
            have hunLive1 : LkLiveObjAtH H1 unp := liveNameIn_liveObjAt_b hun1
            refine lkAlgRc_inc hSt1 hunLive1 hm1 fun m2 hle12 hSt2 hm2 => ?_
            have hEqSwap : rcAdd1 (rcAdd1 (rcAdd1 R_pin1 curR) atype) unp =
                rcAdd1 (rcAdd1 (rcAdd1 R_pin1 unp) atype) curR := by
              funext q; simp only [rcAdd1]; omega
            have hle02 : Hk ⊆_heap H1.incAtN unp 1 := hle1.trans hle12
            have hun2 := liveNameIn_mono_on hle02.to_on (fun _ _ _ _ => trivial) trivial hun
            have hat2 :=
              liveExprIn_mono_on hle12.to_on (fun _ _ _ _ => trivial) trivial (hatype ha0)
            have hcur2 := liveExprIn_mono_on hle02.to_on (fun _ _ _ _ => trivial) trivial hcur
            have hEqIf1 : (if isLam then 6 else 7) = (if !isLam then 7 else 6) := by
              cases isLam <;> rfl
            have hEqIf2 : (if isLam then 29#32 else 31#32) = (if !isLam then 31#32 else 29#32) := by
              cases isLam <;> rfl
            rw [hEqIf1, hEqIf2, lkExprMkBinderExtSpec_eq_b]
            exact lkAlgRc_expr_mk_binder (!isLam) hExtFr lkPinBase_empty (lkHeapPin_empty _)
              (fun _ => Nat.zero_le _) (hEqSwap ▸ hSt2) hun2 hat2 hcur2 hm2
              fun nextR H3 m3 _ hle23 hSt3 hm3 hnext => by
                dsimp only
                have hleK3 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H3 :=
                  hle02.to_on.trans (hle23.anti (fun _ h => heapReach_of_heapLe_l hle02 h))
                by_cases hn0 : nextR = 0#64
                · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hSt3
                  exact hQ 0#64 H3 m3 hleK3 (by rw [ite_eq_left rfl]; exact hSt3) hm3
                    (fun h => absurd rfl h)
                · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hSt3
                  obtain ⟨hle23', hNextE⟩ := hnext hn0
                  have hleK3' : Hk ⊆_heap H3 := hle02.trans hle23'
                  have hch3 := liveLctxChainMemSafe_mono_on hleK3'.to_on
                    (fun _ _ _ _ => trivial) trivial hch
                  exact ih H3 nextR _ m3 (by omega) (fun _ => hdNe) (hLe0.trans hleK3') hSt3 hNextE
                    hch3 hm3 fun res H' m' hle3' hSt' hm' hres =>
                      hQ res H' m' (hleK3'.to_on.trans (hle3'.anti (fun _ h =>
                        heapReach_of_heapLe_l hleK3' h))) hSt' hm' hres
        · -- ldecl (tag 1)!
          obtain ⟨dhdr, _, hdTag, _, _, hmD⟩ := liveCtor_sep hinvK hcD
          have h16 : decl + 8#64 + 8 = decl + 16#64 := by rw [BitVec.add_assoc]; rfl
          have h24 : decl + 16#64 + 8 = decl + 24#64 := by rw [BitVec.add_assoc]; rfl
          have h32 : decl + 24#64 + 8 = decl + 32#64 := by rw [BitVec.add_assoc]; rfl
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
            h16, h24, h32] at hmD
          have hd24 : decl + 8#64 + ((2#32).setWidth 64 <<< 3) = decl + 24#64 := by
            rw [BitVec.add_assoc]; rfl
          have hd32 : decl + 8#64 + ((3#32).setWidth 64 <<< 3) = decl + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          refine ⟨unp, _, by rw [hd24]; fperm hmD, typ, _, by rw [hd32]; fperm hmD, ?_⟩
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcD.2.1]; decide)]
          refine ⟨dhdr, _, by fperm hmD, ?_⟩
          have hdTag1 : dhdr.tag.setWidth 32 = 1#32 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := dhdr.tag.isLt; omega)]
            exact hdTag
          rw [ite_eq_left hdTag1]
          have hContLet : ∀ (keep : BitVec 32) (m7 : Mem 64),
              (LkTwoZoneExtInv cfg.rt Hk LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
                msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F) m7 →
              (if keep ≠ 0#32 then
                lkExprAbstractRcSpec (cfg.rt, cfg.pool, typ, BitVec.ofNat 64 k, data, ()) m7
                  (fun (atype, ()) m8 =>
                    if atype = 0#64 then
                      lkDecExtCoreSpec (cfg.rt, curR, ()) m8 (fun _ m9 => Q (0#64, ()) m9)
                        (fun _ _ _ _ => False)
                    else
                      lkCtorGetSpec (decl, 4#32, ()) m8
                        (fun (dval, ()) m9 =>
                          lkExprAbstractRcSpec
                            (cfg.rt, cfg.pool, dval, BitVec.ofNat 64 k, data, ()) m9
                            (fun (aval, ()) m10 =>
                              if aval = 0#64 then
                                lkDecExtCoreSpec (cfg.rt, atype, ()) m10
                                  (fun _ m11 => lkDecExtCoreSpec (cfg.rt, curR, ()) m11
                                    (fun _ m12 => Q (0#64, ()) m12) (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False)
                              else
                                lkIncSpec (unp, ()) m10
                                  (fun () m11 =>
                                    lkExprMkLetExtSpec
                                      (cfg.rt, unp, atype, aval, curR, 0#32, ()) m11
                                      (fun (nextR, ()) m12 =>
                                        if nextR = 0#64 then Q (0#64, ()) m12
                                        else lkLctxMkBindingLoopExtSpec lkExprAbstractRcSpec
                                          lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsRcSpec
                                          cfg.rt (cfg.tc + 8#64) cfg.pool data isLam
                                            remDead k nextR m12 Q)
                                      (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)
               else
                lkExprLowerLooseBVarsRcSpec (cfg.rt, curR, 1#64, 1#64, ()) m7
                  (fun (nextR, ()) m8 =>
                    if nextR = 0#64 then
                      lkDecExtCoreSpec (cfg.rt, curR, ()) m8 (fun _ m9 => Q (0#64, ()) m9)
                        (fun _ _ _ _ => False)
                    else
                      lkDecExtCoreSpec (cfg.rt, curR, ()) m8
                        (fun _ m9 => lkLctxMkBindingLoopExtSpec lkExprAbstractRcSpec
                          lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsRcSpec
                          cfg.rt (cfg.tc + 8#64) cfg.pool data isLam remDead k nextR m9 Q)
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)) := by
            intro keep m7 hm7
            by_cases hkeep : keep ≠ 0#32
            · rw [ite_eq_left hkeep]
              refine hRunAbs hLe0 hSt hty hm7 fun atype H1 m8 hle1 hSt1 hm8 hatype => ?_
              dsimp only
              by_cases ha0 : atype = 0#64
              · rw [ite_eq_left ha0]; rw [ite_eq_left ha0] at hSt1
                exact hFail H1 m8 hle1.to_on hSt1 hm8
              · rw [ite_eq_right ha0]; rw [ite_eq_right ha0] at hSt1
                have hvalM : ∃ Rv,
                    (cell64 (decl + 8#64 + ((4#32).setWidth 64 <<< 3)) valp ⋆ Rv) m8 := by
                  have hinv1 := lkTwoZoneExt_to_liveHeapInv hm8 hSt1.2.2.2.2.2.1
                  have hcD1 := lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn trivial hcD
                  obtain ⟨_, _, _, _, _, hmD1⟩ := liveCtor_sep hinv1 hcD1
                  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
                    array64_nil, h16, h24, h32,
                    show decl + 32#64 + 8 = decl + 40#64 by rw [BitVec.add_assoc]; rfl] at hmD1
                  have hd40 : decl + 8#64 + ((4#32).setWidth 64 <<< 3) = decl + 40#64 := by
                    rw [BitVec.add_assoc]; rfl
                  refine ⟨_, by rw [hd40]; fperm hmD1⟩
                obtain ⟨Rv, hRv⟩ := hvalM
                refine ⟨valp, Rv, hRv, ?_⟩
                have hval1 := liveExprIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hval
                refine hRunAbs (hLe0.trans hle1) hSt1 hval1 hm8
                  fun aval H2 m10 hle12 hSt2 hm10 haval => ?_
                dsimp only
                have hle02 := hle1.trans hle12
                by_cases hv0 : aval = 0#64
                · rw [ite_eq_left hv0]; rw [ite_eq_left hv0] at hSt2
                  refine lkAlgRc_dec hExtFr hSt2 hm10 fun _ H3 m11 hle23 hSt3 hm11 => ?_
                  refine lkAlgRc_dec hExtFr hSt3 hm11 fun _ H4 m12 hle34 hSt4 hm12 => ?_
                  have hfpK := liveFootprint_reach hSt.2.1 (fun q hq =>
                    hSt.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R_pin1 curR q hq))
                  have hleK3 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H3 :=
                    hle02.to_on.trans (hle23.anti (fun q hq => heapReach_mono_root
                      (fun x hx => by simp only [rcSupp, rcAdd1] at hx ⊢; omega) q
                      (heapReach_of_heapLe_l hle02 hq)))
                  have hleK4 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H4 :=
                    hleK3.trans (hle34.anti (heapReach_of_heapLeOn ⟨hfpK.2, hfpK.1⟩ hleK3
                      (fun _ h => TwoZoneReach.root h)))
                  exact hQ 0#64 H4 m12 hleK4 (by rw [ite_eq_left rfl]; exact hSt4) hm12
                    (fun h => absurd rfl h)
                · rw [ite_eq_right hv0]; rw [ite_eq_right hv0] at hSt2
                  have hun2 := liveNameIn_mono_on hle02.to_on (fun _ _ _ _ => trivial) trivial hun
                  have hunLive2 : LkLiveObjAtH H2 unp := liveNameIn_liveObjAt_b hun2
                  refine lkAlgRc_inc hSt2 hunLive2 hm10 fun m11 hle23 hSt3 hm11 => ?_
                  have hEqSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_pin1 curR) atype) aval) unp =
                      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_pin1 unp) atype) aval) curR := by
                    funext q; simp only [rcAdd1]; omega
                  have hle03 := hle02.trans hle23
                  have hun3 := liveNameIn_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hun
                  have hat3 := liveExprIn_mono_on (hle12.trans hle23).to_on
                    (fun _ _ _ _ => trivial) trivial (hatype ha0)
                  have hav3 :=
                    liveExprIn_mono_on hle23.to_on (fun _ _ _ _ => trivial) trivial (haval hv0)
                  have hcur3 := liveExprIn_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hcur
                  rw [lkExprMkLetExtSpec_eq_b]
                  exact lkAlgRc_expr_mk_let (nd := false) hExtFr lkPinBase_empty (lkHeapPin_empty _)
                    (fun _ => Nat.zero_le _) (hEqSwap ▸ hSt3) hun3 hat3 hav3 hcur3 hm11
                    fun nextR H4 m12 _ hle34 hSt4 hm12 hnext => by
                      dsimp only
                      have hleK4 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H4 :=
                        hle03.to_on.trans (hle34.anti (fun _ h => heapReach_of_heapLe_l hle03 h))
                      by_cases hn0 : nextR = 0#64
                      · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hSt4
                        exact hQ 0#64 H4 m12 hleK4 (by rw [ite_eq_left rfl]; exact hSt4) hm12
                          (fun h => absurd rfl h)
                      · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hSt4
                        obtain ⟨hle34', hNextE⟩ := hnext hn0
                        have hleK4' : Hk ⊆_heap H4 := hle03.trans hle34'
                        have hch4 := liveLctxChainMemSafe_mono_on hleK4'.to_on
                          (fun _ _ _ _ => trivial) trivial hch
                        exact ih H4 nextR _ m12 (by omega) (fun _ => hdNe) (hLe0.trans hleK4') hSt4
                          hNextE hch4 hm12 fun res H' m' hle4' hSt' hm' hres =>
                            hQ res H' m' (hleK4'.to_on.trans (hle4'.anti (fun _ h =>
                              heapReach_of_heapLe_l hleK4' h))) hSt' hm' hres
            · rw [ite_eq_right hkeep]
              dsimp only [lkExprLowerLooseBVarsRcSpec]
              refine ⟨cfg.M, Hk, rcAdd1 R_pin1 curR, allocMapUnion cs.bufLive A, curE,
                msRestMem cfg Ψ H0 dyn cs ngPfx ngIdx F, hExtFr, hSt, hcur, hm7,
                fun nextR H8 m8 hPin8 hSt8 hm8 hnext => ?_⟩
              by_cases hn0 : nextR = 0#64
              · rw [ite_eq_left hn0]; rw [ite_eq_left hn0] at hSt8
                exact hFail H8 m8 hPin8.1.to_on hSt8 hm8
              · rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hSt8
                have hEqSwap :
                    rcAdd1 (rcAdd1 R_pin1 curR) nextR = rcAdd1 (rcAdd1 R_pin1 nextR) curR := by
                  funext q; simp only [rcAdd1]; omega
                refine lkAlgRc_dec_strongPin hExtFr hPin (hLe0.trans hPin8.1)
                  (fun q => by unfold rcAdd1; omega) (hEqSwap ▸ hSt8) hm8
                  fun _ H9 m9 hLe09 hle89 hSt9 hm9 => ?_
                have hleK9 : LkHeapLeOn (HeapReach Hk (rcSupp R_pin1)) Hk H9 :=
                  hPin8.1.to_on.trans (hle89.anti (fun q hq => heapReach_mono_root
                    (fun x hx => by simp only [rcSupp, rcAdd1] at hx ⊢; omega) q
                    (heapReach_of_heapLe_l hPin8.1 hq)))
                have hNext9 : LiveExprIn H9 nextR (curE.lowerLooseBVarsPure 1 1) :=
                  liveExprIn_mono_on hle89 (heapClosed_reach H8 _)
                    (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega))
                    (hnext hn0)
                have hch9 : LiveLctxChainMemSafe H9 nodes dyn.head :=
                  liveLctxChainMemSafe_mono_on hleK9 (heapClosed_reach Hk _)
                    (TwoZoneReach.root (by
                      have h1 := hRge dyn.head
                      simp only [rcSupp, msLocRc, rcUnit, ↓reduceIte] at h1 ⊢; omega)) hch
                have hfpK := liveFootprint_reach hSt.2.1 (fun q hq =>
                  hSt.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R_pin1 curR q hq))
                exact ih H9 nextR _ m9 (by omega) (fun _ => hdNe) hLe09 hSt9 hNext9 hch9 hm9
                  fun res H' m' hle9' hSt' hm' hres =>
                    hQ res H' m' (hleK9.trans (hle9'.anti (heapReach_of_heapLeOn ⟨hfpK.2, hfpK.1⟩
                      hleK9 (fun _ h => TwoZoneReach.root h)))) hSt' hm' hres
          by_cases hrem : remDead = true
          · rw [ite_eq_left hrem]
            -- Run `lkExprHasLooseBVarHeapSpec` via `lkAlgRc_split_multiHeap`!
            obtain ⟨regs, live, addrs, mR, F0, hndA, hdomA, hpayWf, hmMH, hmR, hRepMH⟩ :=
              lkAlgRc_split_multiHeap hm
            dsimp only [lkExprHasLooseBVarHeapSpec]
            refine ⟨cfg.M, Hk, addrs, F0, curE, regs, live, mR, hndA, hdomA, hSt.1, hpayWf,
              hSt.2.2.1, hmMH, hmR, hcur, fun has0 regs' m7 _ hm7 _ => ?_⟩
            have hm7' := hRepMH regs' m7 hm7
            by_cases h2 : has0 = 2#32
            · rw [ite_eq_left h2]; exact hFail Hk m7 (LkHeapLeOn.refl _ Hk) hSt hm7'
            · rw [ite_eq_right h2]; exact hContLet has0 m7 hm7'
          · rw [ite_eq_right hrem]; exact hContLet 1#32 mk hm

private theorem msMem_lctxMkBinding_spec {cfg Ψ H R A_base F_base A F data sz cap capB ptrs
    body bodyE flags d k m} {Q : Post [i64]} {X : XPost}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hbody : LiveExprIn H body bodyE) (_hRbody : RcReachMs cfg.R_env R H body)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMsMkBindingSpec (cfg.rt, cfg.tc + 8#64, sz, data, body, flags, ()) m Q X := by
  dsimp only [sfMsMkBindingSpec, lkLctxMkBindingExtSpec]
  have hb0 : body ≠ 0#64 := liveExprIn_ne_zero hbody
  rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hb0)]
  refine ms_validateFvars_spec htok hm hptrs fun ok => ?_
  by_cases hok0 : ok = 0#32
  · rw [ite_eq_left hok0]
    exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm)
      (fun h => absurd rfl h)
  · rw [ite_eq_right hok0]
    rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
    have hPoolM : ∃ Rp, (cell64 (cfg.tc + 8#64 + 16#64) cfg.pool ⋆ Rp) m := by
      unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
    obtain ⟨Rp, hRp⟩ := hPoolM
    refine ⟨cfg.pool, Rp, hRp, ?_⟩
    have hSt0 := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
    obtain ⟨R_pin1, hRge, hPin, hStPin⟩ := lkAlgRc_strongPin_init hSt0
    -- Absorb `R_pin1 - (msLocRc + rcFull)` into `R_pin'`!
    let R_pin' : BitVec 64 → Nat := fun q =>
      R_pin q + (R_pin1 q - (msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q))
    have hRpinEq : (fun q => msLocRc dyn cs R_pin' ngPfx q + rcFull cfg.R_env R q) = R_pin1 := by
      funext q; have hq := hRge q; simp only [msLocRc, R_pin'] at hq ⊢; omega
    have hcsWf' : SfMemSafeCachesWf H R_pin' cs := by
      -- Monotone in R_pin (`R_pin ≤ R_pin'`)!
      rcases hcsWf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23, hSlab⟩
      have hmono : ∀ {x}, HeapReach H (rcSupp R_pin) x → HeapReach H (rcSupp R_pin') x :=
        fun {x} hx => heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_pin']; omega) x hx
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, fun e he hst => ⟨hmono (h19 e he hst).1, hmono (h19 e he hst).2⟩,
        h20, h21, h22, fun e he hst => ⟨hmono (h23 e he hst).1, hmono (h23 e he hst).2⟩,
        UnivTcCicUnifiedWpBase.sfCachesSlabRcWf_pin_mono (fun q => by dsimp only [R_pin']; omega)
          hSlab⟩
    have hLivePin : ∀ q, rcSupp (fun p => msLocRc dyn cs R_pin' ngPfx p + rcFull cfg.R_env R p) q →
        LkLiveObjAtH H q := hRpinEq.symm ▸ hStPin.2.2.2.2.2.2.2
    have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hFr hcsWf'
    have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
    obtain ⟨es0, hesLen, hBvr0⟩ := lkExprListLiveBvr_exists hptrs
    have hFarr : ∀ m0, Eq mF m0 → data ≠ 0#64 → ∃ Rf, (array64 data ptrs ⋆ Rf) m0 := by
      intro m0 hm0 hdNe; subst hm0
      obtain ⟨_, _, _, _, _, _, hFeq⟩ := htok.2.2.2.2 hdNe
      rw [hFeq] at hmF; unfold u64VecMem at hmF; exact ⟨_, by fperm hmF⟩
    -- Step 1: Initial `lkExprAbstractRcSpec` on `(body, sz, data)`!
    have hStep1 : lkExprAbstractRcSpec (cfg.rt, cfg.pool, body, sz, data, ()) m
        (fun (r0, ()) m2 =>
          if r0 = 0#64 then Q (0#64, ()) m2
          else lkLctxMkBindingLoopExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarHeapSpec
            lkExprLowerLooseBVarsRcSpec cfg.rt (cfg.tc + 8#64) cfg.pool data
            (decide ((flags &&& 1#32) ≠ 0#32)) (decide ((flags &&& 2#32) ≠ 0#32))
            sz.toNat r0 m2 Q)
        (fun _ _ _ _ => False) := by
      dsimp only [lkExprAbstractRcSpec]
      have hfit : 8 * ptrs.length < 2 ^ 64 := by
        have := htok.1; have := htok.2.1; have := htok.2.2.1; omega
      have hFsplit : ∃ F_sub : Mem 64 → Prop,
          (∀ m0, Eq mF m0 → (array64 data ptrs ⋆ F_sub) m0) ∧
          (∀ m0, (array64 data ptrs ⋆ F_sub) m0 → Eq mF m0) := by
        by_cases hd0 : data = 0#64
        · obtain ⟨_, _, _, hptrs0, _, _⟩ := htok.2.2.2.1 hd0
          subst hptrs0; refine ⟨Eq mF, fun m0 hm0 => by rw [array64_nil, emp_sep]; exact hm0,
            fun m0 hm0 => by rw [array64_nil, emp_sep] at hm0; exact hm0⟩
        · obtain ⟨Rf, hRf⟩ := hFarr mF rfl hd0
          obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hRf
          refine ⟨Eq m2, fun m0 hm0 => hm0 ▸ sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩,
            fun m0 hm0 => ?_⟩
          obtain ⟨ma, mb, hu', _, hma, hmb⟩ := sep_iff.mp hm0
          subst hmb; rw [← hu', ← hu, array64_det_b data hma hm1]
      obtain ⟨F_sub, hFto, hFfrom⟩ := hFsplit
      let F_restA : Mem 64 → Prop := msRestMem cfg Ψ H dyn cs ngPfx ngIdx F_sub
      have hFrA : LkExtFramed (allocMapUnion cs.bufLive A) (array64 data ptrs ⋆ F_restA) :=
        fun q c hq m0 hm0 => by
          apply hExtFr q c hq m0; dsimp only [F_restA] at hm0; unfold msRestMem at hm0 ⊢
          have h1 := sep_mono (P := array64 data ptrs ⋆ F_sub) hFfrom (by fperm hm0); fperm h1
      have hmA' : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
          array64 data ptrs ⋆ F_restA) m := by
        dsimp only [F_restA]; unfold msRestMem at hmU ⊢
        have h1 := sep_mono (P := Eq mF) hFto (by fperm hmU); fperm h1
      refine ⟨cfg.M, H, R_pin1, allocMapUnion cs.bufLive A, bodyE, es0, ptrs, F_restA,
        hFrA, hStPin, hbody, hBvr0, by rw [hesLen, htok.1], hfit, hmA',
        fun r0 H1 m2 hle01 hSt1 hm2 hr0 => ?_⟩
      have hm2U : (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
          msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m2 := by
        dsimp only [F_restA] at hm2; unfold msRestMem at hm2 ⊢
        have h1 := sep_mono (P := array64 data ptrs ⋆ F_sub) hFfrom (by fperm hm2); fperm h1
      by_cases hr00 : r0 = 0#64
      · rw [ite_eq_left hr00]; rw [ite_eq_left hr00] at hSt1
        exact hQ 0#64 H1 m2 hle01.to_on
          ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLivePin hcsWf' hfl herr0 hlen hch hlp hng
            hngIdx hle01.to_on (hRpinEq.symm ▸ hSt1) hm2U⟩ (fun h => absurd rfl h)
      · rw [ite_eq_right hr00]; rw [ite_eq_right hr00] at hSt1
        have hch1 := liveLctxChainMemSafe_mono_on hle01.to_on (fun _ _ _ _ => trivial) trivial hch
        have hFsplitEq : ∀ (j : Nat), j ≤ ptrs.length → data ≠ 0#64 →
            ∃ F_sub : Mem 64 → Prop,
              (∀ m0, Eq mF m0 → (array64 data (ptrs.take j) ⋆ F_sub) m0) ∧
              (∀ m0, (array64 data (ptrs.take j) ⋆ F_sub) m0 → Eq mF m0) := by
          intro j hj hdNe
          obtain ⟨Rf, hRf⟩ := hFarr mF rfl hdNe
          rw [array64_split_take_b data ptrs j hj hfit] at hRf
          obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hRf :
            (array64 data (ptrs.take j) ⋆
              (array64 (data + BitVec.ofNat 64 (j * 8)) (ptrs.drop j) ⋆ Rf)) mF)
          refine ⟨Eq m2, fun m0 hm0 => hm0 ▸ sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩,
            fun m0 hm0 => ?_⟩
          obtain ⟨ma, mb, hu', _, hma, hmb⟩ := sep_iff.mp hm0
          subst hmb; rw [← hu', ← hu, array64_det_b data hma hm1]
        have hneData : sz.toNat ≠ 0 → data ≠ 0#64 := fun hszNe hd0 => by
          obtain ⟨hsz0, _⟩ := htok.2.2.2.1 hd0; rw [hsz0] at hszNe; exact hszNe rfl
        exact ms_binding_loop_ok hfit hExtFr hFarr hFsplitEq hPin hRge hBvr0 hesLen
          sz.toNat H1 r0 _ m2 (by have := htok.1; omega) hneData hle01 hSt1 (hr0 hr00) hch1 hm2U
          fun res H' m' hle1' hSt' hm' hres => by
            have hleTot : LkHeapLeOn
                (HeapReach H
                  (rcSupp (fun q => msLocRc dyn cs R_pin' ngPfx q + rcFull cfg.R_env R q)))
                H H' :=
              hle01.to_on.trans (hle1'.anti (fun _ h =>
                heapReach_of_heapLe_l hle01 (hRpinEq.symm ▸ h)))
            have hStFin : LkAlgRcState cfg.M H'
                (fun p => msLocRc dyn cs R_pin' ngPfx p +
                  rcFull cfg.R_env (if res = 0#64 then R else rcAdd1 R res) p) := by
              rw [ms_rcAdd1_ite_eq, hRpinEq]; exact hSt'
            exact hQ res H' m' (ms_msStep_of_totLeOn hleTot)
              ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLivePin hcsWf' hfl herr0 hlen hch hlp
                hng hngIdx hleTot hStFin hm'⟩ hres
    exact hStep1

public section

/-- Part 2 (`lctxValidateFvars_ok`): real compiled `lk_lctx_validate_fvars` directly in
`sfTcTotalTermCompiledEnv Ψ`! -/
theorem msMem_lctxValidateFvars_ok {cfg Ψ H R A_base F_base A F data sz cap capB ptrs d k m}
    {Q : Post [i32]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lctx_validate_fvars" [i64, i64, i64] [i32]
      (cfg.tc + 8#64, sz, data, ()) m Q (fun _ _ _ _ => False) :=
  sfMs_lift_full (sfFullCompiledTcEnv_algLctx Ψ).2.2.1 _ _ _ _
    (ms_validateFvars_spec htok hm hptrs fun r => hQ r m hm)

/-- Part 2 (`lctxMkPi_ok`): real compiled `lk_lctx_mk_pi` (`AlgExt1`) directly in
`sfTcTotalTermCompiledEnv Ψ`! -/
theorem msMem_lctxMkPi_ok {cfg Ψ H R A_base F_base A F data sz cap capB ptrs body bodyE remDead
    d k m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hbody : LiveExprIn H body bodyE) (_hRbody : RcReachMs cfg.R_env R H body)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.rt, cfg.tc + 8#64, sz, data, body, remDead, ()) m Q (fun _ _ _ _ => False) :=
  (sfMs_has_algExt Ψ).2.2.1 _ _ _ _
    (msMem_lctxMkBinding_spec (X := fun _ _ _ _ => False) htok hm hptrs hbody _hRbody hQ)

/-- Part 2 (`lctxMkLambda_ok`): real compiled `lk_lctx_mk_lambda` (`AlgExt1`) directly in
`sfTcTotalTermCompiledEnv Ψ`! -/
theorem msMem_lctxMkLambda_ok {cfg Ψ H R A_base F_base A F data sz cap capB ptrs body bodyE remDead
    d k m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hbody : LiveExprIn H body bodyE) (_hRbody : RcReachMs cfg.R_env R H body)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.rt, cfg.tc + 8#64, sz, data, body, remDead, ()) m Q (fun _ _ _ _ => False) :=
  (sfMs_has_algExt Ψ).2.2.2.1 _ _ _ _
    (msMem_lctxMkBinding_spec (X := fun _ _ _ _ => False) htok hm hptrs hbody _hRbody hQ)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msMem_lctxValidateFvars_ok
#assert_std3 msMem_lctxMkPi_ok
#assert_std3 msMem_lctxMkLambda_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Bind

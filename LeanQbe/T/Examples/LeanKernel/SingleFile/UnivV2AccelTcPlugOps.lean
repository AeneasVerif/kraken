/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugGate
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 `LkAlgHeapInvLe` Builders & NativeBin Runners (`SingleFile/UnivV2AccelTcPlugOps`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) MR 128 heap-op & recognizer bridges:

1. `plug_natFromU64_mr128`, `plug_litMkNat_mr128`, `plug_exprMkLit_mr128`, `plug_mkNatLit_mr128`,
   `plug_mkApp_mr128`, `plug_mkConstNil_mr128`, `plug_mkAppBorrowedNat_mr128`,
   `plug_mkU64Expr_mr128`, `plug_mkProd_mr128`, `plug_mkResOk_mr128`
   (preserving `LkAlgHeapInvLe M` + `LkHeapMpzBoundWfOnReach`!).
2. Shared MR 128 heap/mask/framing helpers: `plug_dec1_noop`, `plug_liveNat_liveObjAt`,
   `plug_liveExpr_liveObjAt`, `plug_liveExpr_ne_and_notScalar`, `plug_heapReach_mono_on`,
   `plug_heapLeOn_trans`, `plug_incAtN_sub`, `plug_sub_mpzOnReach`, `plug_inc_mpzOnReach`,
   `plug_whnfCtx_det`, `plug_whnfCtx_sameDom`, `plug_mem_union_iff`, `plug_mem_disj_not_both`,
   `plug_mem_disj_of`, `plug_fr_replace_env`, `plug_lkMpzAllocClosedOn_mono_mask`,
   `plug_lkDecodeDenNz_mask_iff`, `plug_lkDecodeDenNz_mono_on_mask`,
   `plug_liveExprIn_mono_on_mask`, `plug_liveNatIn_mono_on_mask`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugOps

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Runtime.ProofsMpzBridge (isTaggedScalar_lkBox LkNatOut)
open Runtime.ProofsMpzBridge2 (LkNatOutOom lkNatViewMem)
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open Core.Spec Core.Expr Core.ProofsTwoZone
open Core.ProofsExprCtors (lkLevelListMemAt)
open Core.ProofsReplaceUpdaters (lkLitHashAt)
open TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineWpState (lkCps)
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_unpack_mh lkTwoZoneExt_heapWf)
open UnivTcCicEnvWpFreshRc (lkTwoZoneExt_liveName_to_hashAt)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcSupp_sub_add1 rcAdd1_self_pos LkRcInv heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivAlgExprWpBase (rcAddList)
open UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe LkFreshMpzStep lkTwoZoneExt_liveNatView_unpack_le
   lkAlgHeapInvLe_of_freshMpzStep)
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLeCtors UnivMpzBoundLePin
open UnivMpzBoundLeReach
open UnivMpzBoundLeStrLit2 (lkTwoZoneExt_liveLit_to_hashAt_le)
open UnivMpzBoundLeLInstLvl1 (lkAlgLe_expr_mk_const)
open UnivV2AccelTcSafeBase UnivV2AccelTcPlugNb5Rec UnivV2AccelTcPlugNb5Gates
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugGate
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugOps leaked arch imports: {arch.toList}"


/-! ## 1. Pure Helpers -/

private theorem po_ctor_wf_cs {tag nObj nSc cap : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (ht : tag ≤ lkMaxCtorTag) (ho : objs.length = nObj) (hon : nObj ≤ lkMaxCtorNumObjs)
    (hs : sc.length = nSc) (hsz : lkCtorAlignedSize nObj nSc < 65536)
    (hcap : cap ≤ 2 ^ 64) (hfit : lkCtorAlignedSize nObj nSc ≤ cap) :
    let eo : LkHeapObj := { hdr := lkMkCtorHdr tag nObj nSc, cap := cap, pay := .ctor objs sc }
    eo.pay.Wf eo.hdr cap ∧ LkObjCsSzWf eo ∧ eo.hdr.rc = 1#32 ∧ eo.hdr.rc ≠ 0#32 ∧
      eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = nObj := by
  dsimp only
  have hrc : (lkMkCtorHdr tag nObj nSc).rc = 1#32 := rfl
  have ht256 : tag < 256 := by unfold lkMaxCtorTag at ht; omega
  have ho256 : nObj < 256 := by unfold lkMaxCtorNumObjs at hon; omega
  have htg : (lkMkCtorHdr tag nObj nSc).tag.toNat = tag := by
    simp [lkMkCtorHdr, Nat.mod_eq_of_lt ht256]
  have hot : (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
    simp [lkMkCtorHdr, Nat.mod_eq_of_lt ho256]
  have hleA : 8 + nObj * 8 + nSc ≤ lkCtorAlignedSize nObj nSc := by
    unfold lkCtorAlignedSize lkCtorRawSize lkAlign8; omega
  refine ⟨⟨by rw [htg]; exact ht, by rw [hot, ho], by rw [ho]; exact hon,
      by rw [ho, hs]; omega, hcap⟩,
    ?_, hrc, by rw [hrc]; decide, htg, hot⟩
  have hcs := lkObjCsSzWf_mkCtor (tag := tag) (objs := objs) (sc := sc) (cap := cap)
    (by rw [ho, hs]; exact hsz) (by rw [ho, hs]; exact hfit)
  simpa [ho, hs] using hcs

private theorem po_pay_ctor1 (p val : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [val] []).atPtr p cap =
      (cell64 (p + 8#64) val ⋆ region (p + 16#64) (cap - 16)) := by
  funext m
  have hbn : bytes (p + 16#64) [] = emp := bytes_nil (p + 16#64)
  simp [LkObjPayload.atPtr, array64, hbn, sep_emp]

private theorem po_pay_ctor1_sc8 (p val : BitVec 64) (d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [val] (scalarToBytes i64 d)).atPtr p cap =
      (cell64 (p + 8#64) val ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  funext m
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have hc : bytes (p + 16#64) (scalarToBytes i64 d) = cell64 (p + 16#64) d := rfl
  simp [LkObjPayload.atPtr, array64, hlen, hc, sep_emp]

private theorem po_liveNat_liveObjAt {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hn : LiveNatIn H p n) : LkLiveObjAtH H p := by
  rcases hn with (⟨_, rfl⟩ | ⟨_, eo, _, _, _, _, _, hHp, _⟩) | ⟨_, _, _, _, hp, _⟩
  · exact Or.inr (Or.inl (isTaggedScalar_lkBox _))
  · exact Or.inr (Or.inr ⟨eo, hHp⟩)
  · cases hp

private theorem po_liveLit_liveObjAt {H : LkHeapMap} {p : BitVec 64} {l : LkLiteral}
    (hl : LiveLitIn H p l) : LkLiveObjAtH H p := by
  cases l with
  | natVal _ =>
    rcases hl with ⟨_, ⟨_, _, ⟨eo, hHp, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨eo, hHp⟩)
    · cases hp
  | strVal _ =>
    rcases hl with ⟨_, ⟨_, _, ⟨eo, hHp, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨eo, hHp⟩)
    · cases hp

private theorem po_liveExpr_no_emptySc {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hpay : ∃ val, eo.pay = .ctor [val] []) : ∀ e, ¬ LiveExprIn (H.insert p eo) p e := by
  intro e he; rcases hpay with ⟨val, hpay⟩
  have hNo : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      sc ≠ [] → ¬ LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t objs sc := by
    rintro t objs sc hne ⟨_, _, h1 | ⟨_, hp, _⟩⟩
    · rcases h1 with ⟨eo', heq, _, _, hpeq⟩
      rw [lkHeapMap_insert_self] at heq; cases heq; rw [hpay] at hpeq; cases hpeq; exact hne rfl
    · cases hp
  have hne8 : ∀ w : BitVec 64, scalarToBytes i64 w ≠ [] := fun w h => by
    have hl := congrArg List.length h; rw [scalarToBytes_length i64 w] at hl; cases hl
  have hne9 : ∀ (w : BitVec 64) (b : UInt8), scalarToBytes i64 w ++ [b] ≠ [] :=
    fun _ _ h => List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) h
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact hNo (hne8 _) hc
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact hNo (hne8 _) hc
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hNo (hne9 _ _) hc
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hNo (hne8 _) hc
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact hNo (hne9 _ _) hc

private theorem po_heapReach_mono_on {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H0 S) H0 H1) :
    ∀ {p : BitVec 64}, HeapReach H0 S p → HeapReach H1 S p := by
  intro p hp; induction hp with
  | root hr => exact TwoZoneReach.root hr
  | step h1 hedge ih =>
    rcases hedge with ⟨tag, objs, sc, ⟨hp0, hns, ⟨o0, hHo, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩, hq⟩ |
      ⟨elems, ⟨hp0, hns, ⟨o0, ac, hHo, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hq⟩
    · obtain ⟨o1, hH1, hpy1, htg1, hoth1, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
        ⟨hp0, hns, Or.inl ⟨o1, hH1, htg1 ▸ htg, hoth1 ▸ hoth, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP
    · obtain ⟨o1, hH1, hpy1, htg1, _, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inr ⟨elems,
        ⟨hp0, hns, Or.inl ⟨o1, ac, hH1, htg1 ▸ htg, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP

private theorem po_sub_mpzOnReach {H H' : LkHeapMap} {S S' : BitVec 64 → Prop}
    (hB : LkHeapMpzBoundWfOnReach H S)
    (hle : LkHeapLeOn (HeapReach H S') H H')
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay)
    (hS : ∀ p, S' p → HeapReach H S p) : LkHeapMpzBoundWfOnReach H' S' := by
  have hReachBack : ∀ {q : BitVec 64}, HeapReach H' S' q → HeapReach H S' q := by
    intro q hq; induction hq with
    | root hr => exact TwoZoneReach.root hr
    | step _ hedge ih =>
      rcases hedge with ⟨tag, objs, sc, ⟨hp0, hns, ⟨o1, hH1, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩, hq'⟩ |
        ⟨elems, ⟨hp0, hns, ⟨o1, ac, hH1, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hq'⟩
      · obtain ⟨o0, hH0, _⟩ := hsub _ _ hH1
        obtain ⟨o1', hH1', hpy', htg', hoth', _⟩ := hle _ o0 ih hH0
        rw [hH1] at hH1'; cases hH1'
        exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
          ⟨hp0, hns, Or.inl ⟨o0, hH0, htg' ▸ htg, hoth' ▸ hoth, hpy'.symm.trans hpy⟩⟩, hq'⟩)
      · cases hP
      · obtain ⟨o0, hH0, _⟩ := hsub _ _ hH1
        obtain ⟨o1', hH1', hpy', htg', _, _⟩ := hle _ o0 ih hH0
        rw [hH1] at hH1'; cases hH1'
        exact TwoZoneReach.step ih (Or.inr ⟨elems,
          ⟨hp0, hns, Or.inl ⟨o0, ac, hH0, htg' ▸ htg, hpy'.symm.trans hpy⟩⟩, hq'⟩)
      · cases hP
  have hLiftS : ∀ {q : BitVec 64}, HeapReach H S' q → HeapReach H S q := by
    intro q hq; induction hq with
    | root hr => exact hS _ hr
    | step _ hedge ih => exact TwoZoneReach.step ih hedge
  refine ⟨fun p o' a s d ls lc ho' hpay => ?_, fun p o' a s d ls lc hp' ho' hpay => ?_⟩
  · obtain ⟨o0, ho0, hpEq⟩ := hsub p o' ho'
    exact hB.1 p o0 a s d ls lc ho0 (hpEq ▸ hpay)
  · obtain ⟨o0, ho0, hpEq⟩ := hsub p o' ho'
    exact hB.2 p o0 a s d ls lc (hLiftS (hReachBack hp')) ho0 (hpEq ▸ hpay)

private theorem po_inc_mpzOnReach {H H1 : LkHeapMap} {R : BitVec 64 → Nat} {x : BitVec 64}
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hle : H ⊆_heap H1 ∧ ∀ p o', H1 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay)
    (hRx : HeapReach H (rcSupp R) x) :
    LkHeapMpzBoundWfOnReach H1 (rcSupp (rcAdd1 R x)) :=
  po_sub_mpzOnReach hB hle.1.to_on hle.2 fun p hp => by
    unfold rcSupp rcAdd1 at hp
    by_cases hpx : p = x
    · subst hpx; exact hRx
    · rw [ite_eq_right hpx] at hp; exact TwoZoneReach.root (by unfold rcSupp; omega)

private theorem po_heapLeOn_trans {S : BitVec 64 → Prop} {H0 H1 H2 : LkHeapMap}
    (h01 : LkHeapLeOn (HeapReach H0 S) H0 H1) (h12 : LkHeapLeOn (HeapReach H1 S) H1 H2) :
    LkHeapLeOn (HeapReach H0 S) H0 H2 :=
  h01.trans (h12.anti fun _ hp => po_heapReach_mono_on h01 hp)

private theorem po_incAtN_sub (H : LkHeapMap) (x : BitVec 64) :
    ∀ p o', (H.incAtN x 1) p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay := by
  intro p o' ho'
  unfold LkHeapMap.incAtN at ho'
  cases hx : H x with
  | none => rw [hx] at ho'; exact ⟨o', ho', rfl⟩
  | some ox =>
    rw [hx] at ho'
    by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'
      subst ho'; exact ⟨ox, hx, rfl⟩
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at ho'; exact ⟨o', ho', rfl⟩

private theorem po_reach_drop_scalar {H : LkHeapMap} {R : BitVec 64 → Nat} {s q : BitVec 64}
    {oq : LkHeapObj} (hs : isTaggedScalar s = true) (hwf : LkHeapWf H)
    (hq : HeapReach H (rcSupp (rcAdd1 R s)) q) (hoq : H q = some oq) :
    HeapReach H (rcSupp R) q := by
  have haux : ∀ p, HeapReach H (rcSupp (rcAdd1 R s)) p → p ≠ s → HeapReach H (rcSupp R) p := by
    intro p hp; induction hp with
    | root hr =>
      intro hne; unfold rcSupp rcAdd1 at hr; rw [ite_eq_right hne] at hr
      exact TwoZoneReach.root (by unfold rcSupp; omega)
    | @step a _ _ hedge ih =>
      intro _
      have haNe : a ≠ s := fun h => by
        subst h; rcases hedge with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          exact absurd hns (by simp [hs])
      exact TwoZoneReach.step (ih haNe) hedge
  exact haux q hq fun h => by subst h; exact absurd (hwf _ oq hoq).2 (by simp [hs])

private theorem po_dec1_noop {rt : BitVec 64} {m : Mem 64} {K : Post [i32]}
    (hK : K (0#32, ()) m) : lkCps lkDecExtCoreSpec (rt, 1#64, ()) K m :=
  Or.inl (Or.inr (by
    dsimp only [lkDecNonFreeSpec]
    rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]; exact hK))

private theorem po_insert_nonMpz_mpzOnReach {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    {p : BitVec 64} {eo : LkHeapObj}
    (hB : LkHeapMpzBoundWfOnReach H S1)
    (hnm : ∀ a s d ls lc, eo.pay ≠ .mpz a s d ls lc)
    (hch : ∀ c ∈ eo.pay.children, HeapReach H S1 c)
    (hSub : ∀ q, q ≠ p → S2 q → HeapReach H S1 q) :
    LkHeapMpzBoundWfOnReach (H.insert p eo) S2 := by
  refine ⟨fun q oq a s d ls lc hoq hpay => ?_, fun q oq a s d ls lc hq hoq hpay => ?_⟩
  · by_cases hqp : q = p
    · subst hqp; rw [lkHeapMap_insert_self] at hoq; cases hoq; exact absurd hpay (hnm a s d ls lc)
    · rw [lkHeapMap_insert_ne _ hqp] at hoq; exact hB.1 q oq a s d ls lc hoq hpay
  · by_cases hqp : q = p
    · subst hqp; rw [lkHeapMap_insert_self] at hoq; cases hoq; exact absurd hpay (hnm a s d ls lc)
    · rw [lkHeapMap_insert_ne _ hqp] at hoq
      have hBack : ∀ x, HeapReach (H.insert p eo) S2 x → x ≠ p → HeapReach H S1 x := by
        intro x hx; induction hx with
        | root hr => intro hne; exact hSub _ hne hr
        | @step a b _ hedge ih =>
          intro _
          by_cases hap : a = p
          · subst hap
            rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpy⟩ | ⟨_, hP, _⟩⟩, hb⟩ |
              ⟨es, ⟨_, _, ⟨ox, _, hox, _, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hb⟩
            · rw [lkHeapMap_insert_self] at hox; cases hox
              exact hch b (by rw [hpy]; exact hb)
            · cases hP
            · rw [lkHeapMap_insert_self] at hox; cases hox
              exact hch b (by rw [hpy]; exact hb)
            · cases hP
          · rcases hedge with ⟨t, os, sc, ⟨ha0, hans, ⟨ox, hox, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩,
                hb⟩ | ⟨es, ⟨ha0, hans, ⟨ox, ac, hox, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hb⟩
            · rw [lkHeapMap_insert_ne _ hap] at hox
              exact TwoZoneReach.step (ih hap)
                (Or.inl ⟨t, os, sc, ⟨ha0, hans, Or.inl ⟨ox, hox, htg, hoth, hpy⟩⟩, hb⟩)
            · cases hP
            · rw [lkHeapMap_insert_ne _ hap] at hox
              exact TwoZoneReach.step (ih hap)
                (Or.inr ⟨es, ⟨ha0, hans, Or.inl ⟨ox, ac, hox, htg, hpy⟩⟩, hb⟩)
            · cases hP
      exact hB.2 q oq a s d ls lc (hBack q hq hqp) hoq hpay


/-! ## 2. Shared MR 128 `LkAlgHeapInvLe` Builders -/

public section

/-- **MR 128 `lk_nat_from_u64` (`plug_natFromU64_mr128`):**
preserves `LkAlgHeapInvLe M` + `LkHeapMpzBoundWfOnReach` via `lkTwoZoneExt_liveNatView_unpack_le` +
`lkAlgHeapInvLe_of_freshMpzStep`! -/
theorem plug_natFromU64_mr128 {M : Nat} {rt n : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveNatIn H' r n.toNat) → Q (r, ()) m') :
    lkCps lkNatFromU64Spec (rt, n, ()) Q m := by
  dsimp only [lkCps, lkNatFromU64Spec]
  by_cases hsm : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm]
    have hbox0 : lkBox n ≠ 0#64 := lkBox_ne_zero n
    have hsc : isTaggedScalar (lkBox n) = true := isTaggedScalar_lkBox n
    have hstep : LkFreshMpzStep H H (lkBox n) n.toNat :=
      ⟨Or.inl rfl, fun _ => ⟨Or.inl (Or.inl ⟨hsm, by simp [lkBox]⟩), Or.inr hsc⟩⟩
    obtain ⟨hle, hSt', _⟩ := lkAlgHeapInvLe_of_freshMpzStep hSt hstep
    have hB' : LkHeapMpzBoundWfOnReach H
        (rcSupp (if lkBox n = 0#64 then R else rcAdd1 R (lkBox n))) := by
      rw [ite_eq_right hbox0]
      exact ⟨hB.1, fun q oq a s d ls lc hq hoq hpay =>
        hB.2 q oq a s d ls lc (po_reach_drop_scalar hsc hSt.1 hq hoq) hoq hpay⟩
    exact hQ (lkBox n) H m hle.to_on hSt' hB' hm fun _ => (hstep.2 hbox0).1
  · rw [ite_eq_right hsm]
    have h0Live : LiveNatIn H (lkBox 0#64) 0 :=
      Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
    obtain ⟨regs, live, rm, va, R0, _, hmU, hPack⟩ :=
      lkTwoZoneExt_liveNatView_unpack_le hSt.2.2.2.2.1 h0Live hm
    have hlim1 : limbLenNat n.toNat = 1 := by
      have hnz : n.toNat ≠ 0 := by unfold lkMaxSmallNat at hsm; omega
      unfold limbLenNat; simp only [hnz, ↓reduceIte]
      have hlog : n.toNat.log2 < 64 := (Nat.log2_lt hnz).mpr n.isLt
      omega
    have hmax1 : 1 < lkMaxMpzLimbs := by unfold lkMaxMpzLimbs; decide
    refine ⟨regs, live, rm, lkNatViewMem (lkBox 0#64) va ⋆ R0, by fperm hmU, fun p m' hres => ?_⟩
    have hout : LkNatOutOom rt regs live rm n.toNat p (lkNatViewMem (lkBox 0#64) va ⋆ R0) m' := by
      rcases hres with ⟨rfl, regs', hgeom, hm1⟩ |
        ⟨regs', lp, lcap, zcap, hgeom, hp0, hpNs, hpAl, hlp0, hlpNe, hlpAl,
         h8, h24, hlpN, hpN, hm1⟩
      · exact Or.inl ⟨rfl, regs', hgeom, hm1⟩
      · refine Or.inr ?_
        unfold LkNatOut; rw [ite_eq_right hsm]
        have hnNe : n ≠ 0#64 := fun h => by
          have : n.toNat = 0 := congrArg BitVec.toNat h
          unfold lkMaxSmallNat at hsm; omega
        exact Or.inr ⟨regs', lp, [n], lcap, zcap, hgeom, hp0, hpNs, hpAl, hlp0, hlpNe, hlpAl,
          hlim1.symm, by simp, by simpa using hnNe, by simp [limbsVal], by omega, h24, hlpN, hpN,
          by simpa using hm1⟩
    obtain ⟨H', hstep, hm'⟩ := hPack n.toNat p m' (fun _ => by omega) hout
    obtain ⟨hle, hSt', _⟩ := lkAlgHeapInvLe_of_freshMpzStep hSt hstep
    have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if p = 0#64 then R else rcAdd1 R p)) := by
      rcases hstep.1 with rfl | ⟨hp0, _, eo, hfresh, rfl, _, hch, _, hmlen⟩
      · by_cases hp0 : p = 0#64
        · rw [ite_eq_left hp0]; exact hB
        · rw [ite_eq_right hp0]
          obtain ⟨_, hFrSc⟩ := hstep.2 hp0
          have hsc : isTaggedScalar p = true := by
            rcases hFrSc with hnone | hsc
            · exfalso
              rcases (hstep.2 hp0).1 with
                (⟨hle0, _⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
              · exact hsm hle0
              · rw [hnone] at ho; cases ho
              · cases hp
            · exact hsc
          exact ⟨hB.1, fun q oq a s d ls lc hq hoq hpay =>
            hB.2 q oq a s d ls lc (po_reach_drop_scalar hsc hSt.1 hq hoq) hoq hpay⟩
      · rw [ite_eq_right hp0]
        refine ⟨hSt'.2.2.2.2.1, fun q oq a s d ls lc hq hoq hpay => ?_⟩
        by_cases hqp : q = p
        · subst hqp; rw [lkHeapMap_insert_self] at hoq; cases hoq
          have ⟨hll, _⟩ := hmlen a s d ls lc hpay; omega
        · rw [lkHeapMap_insert_ne _ hqp] at hoq
          have hq0 : HeapReach H (rcSupp R) q := by
            have haux : ∀ x, HeapReach (H.insert p eo) (rcSupp (rcAdd1 R p)) x →
                x ≠ p → HeapReach H (rcSupp R) x := by
              intro x hx; induction hx with
              | root hr =>
                intro hne; unfold rcSupp rcAdd1 at hr; rw [ite_eq_right hne] at hr
                exact TwoZoneReach.root (by unfold rcSupp; omega)
              | @step a b _ hedge ih =>
                intro _
                have haNe : a ≠ p := fun h => by
                  subst h
                  rcases hedge with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, _, hpy⟩ | ⟨_, hP, _⟩⟩, hc⟩ |
                    ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hc⟩
                  · rw [lkHeapMap_insert_self] at hox; cases hox
                    rw [hpy] at hch; simp [LkObjPayload.children] at hch; subst hch; cases hc
                  · cases hP
                  · rw [lkHeapMap_insert_self] at hox; cases hox
                    rw [hpy] at hch; simp [LkObjPayload.children] at hch; subst hch; cases hc
                  · cases hP
                have hedge0 : TwoZoneEdge H LkPersistMap.empty a b := by
                  rcases hedge with ⟨t, os, sc, ⟨ha0, hans, ⟨ox, hox, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩,
                      hc⟩ | ⟨es, ⟨ha0, hans, ⟨ox, ac, hox, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hc⟩
                  · rw [lkHeapMap_insert_ne _ haNe] at hox
                    exact Or.inl ⟨t, os, sc, ⟨ha0, hans, Or.inl ⟨ox, hox, htg, hoth, hpy⟩⟩, hc⟩
                  · cases hP
                  · rw [lkHeapMap_insert_ne _ haNe] at hox
                    exact Or.inr ⟨es, ⟨ha0, hans, Or.inl ⟨ox, ac, hox, htg, hpy⟩⟩, hc⟩
                  · cases hP
                exact TwoZoneReach.step (ih haNe) hedge0
            exact haux q hq hqp
          exact hB.2 q oq a s d ls lc hq0 hoq hpay
    exact hQ p H' m' hle.to_on hSt' hB' hm' fun hp0 => (hstep.2 hp0).1

/-- **MR 128 `lk_lit_mk_nat` (`plug_litMkNat_mr128`):**
preserves `LkAlgHeapInvLe M` + `LkHeapMpzBoundWfOnReach`! -/
theorem plug_litMkNat_mr128 {M : Nat} {rt val : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R val))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 R val)))
    (hn : LiveNatIn H val n)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLitIn H' r (.natVal n)) → Q (r, ()) m') :
    lkCps (lkLitMkExtSpec 0) (rt, val, ()) Q m := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec hFr hSt hm1Ext fun _ H' m' hle' hsub' hSt' hm' =>
      hQ 0#64 H' m' hle' (by rw [ite_eq_left rfl]; exact hSt')
        (by rw [ite_eq_left rfl]
            exact po_sub_mpzOnReach hB hle' hsub' fun p hp =>
              TwoZoneReach.root (rcSupp_sub_add1 R val p hp))
        hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h16, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap, pay := .ctor [val] [] }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      po_ctor_wf_cs (tag := 0) (nObj := 1) (nSc := 0) (cap := cap) (objs := [val]) (sc := [])
        (by decide) rfl (by decide) rfl (by decide) hcapLt
        (by unfold lkCtorAlignedSize lkCtorRawSize lkAlign8; omega)
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [po_pay_ctor1]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hlit : LiveLitIn (H.insert p eo) p (.natVal n) :=
      ⟨val, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNatIn_mono hle0 hn⟩
    have hStL : LkAlgHeapInvLe M H (rcAddList R [val]) := by simpa [rcAddList] using hSt
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hStL hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact po_liveNat_liveObjAt hn)
      (fun e he => absurd he (po_liveExpr_no_emptySc ⟨val, rfl⟩ e))
    have hB' : LkHeapMpzBoundWfOnReach (H.insert p eo) (rcSupp (rcAdd1 R p)) :=
      po_insert_nonMpz_mpzOnReach hB (fun _ _ _ _ _ h => by cases h)
        (fun c hc => by
          simp [eo, LkObjPayload.children] at hc; subst hc
          exact TwoZoneReach.root (rcAdd1_self_pos R c))
        (fun q hqp hq => by
          unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp] at hq
          exact TwoZoneReach.root (rcSupp_sub_add1 R val q (by unfold rcSupp; omega)))
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') (by rw [ite_eq_right hp0]; exact hB') hmExt
      fun _ => ⟨hle0, hlit⟩

/-- **MR 128 `lk_expr_mk_lit` (`plug_exprMkLit_mr128`):**
preserves `LkAlgHeapInvLe M` + `LkHeapMpzBoundWfOnReach`! -/
theorem plug_exprMkLit_mr128 {M : Nat} {rt lit : BitVec 64} {l : LkLiteral}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R lit))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 R lit)))
    (hl : LiveLitIn H lit l)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lit l)) → Q (r, ()) m') :
    lkCps lkExprMkLitExtSpec (rt, lit, ()) Q m := by
  have hAt : lkLitHashAt lit l.hash m := lkTwoZoneExt_liveLit_to_hashAt_le hm hSt.2.2.2.2.1 hl
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨l.hash, regs, live, rm, R0, hAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec hFr hSt hm1Ext fun _ H' m' hle' hsub' hSt' hm' =>
      hQ 0#64 H' m' hle' (by rw [ite_eq_left rfl]; exact hSt')
        (by rw [ite_eq_left rfl]
            exact po_sub_mpzOnReach hB hle' hsub' fun p hp =>
              TwoZoneReach.root (rcSupp_sub_add1 R lit p hp))
        hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 9 1 8, cap := cap,
        pay := .ctor [lit] (scalarToBytes i64 (LkExpr.lit l).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      po_ctor_wf_cs (tag := 9) (nObj := 1) (nSc := 8) (cap := cap) (objs := [lit])
        (sc := scalarToBytes i64 (LkExpr.lit l).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) hcapLt
        (by unfold lkCtorAlignedSize lkCtorRawSize lkAlign8; omega)
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [po_pay_ctor1_sc8]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hexp : LiveExprIn (H.insert p eo) p (.lit l) :=
      ⟨lit, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLitIn_mono hle0 hl⟩
    have hStL : LkAlgHeapInvLe M H (rcAddList R [lit]) := by simpa [rcAddList] using hSt
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hStL hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact po_liveLit_liveObjAt hl)
      fun e he => by
        have hEq := liveExprIn_func (lkTwoZoneExt_heapWf hmExt) hexp he; subst hEq
        exact ⟨Nat.zero_le _, trivial⟩
    have hB' : LkHeapMpzBoundWfOnReach (H.insert p eo) (rcSupp (rcAdd1 R p)) :=
      po_insert_nonMpz_mpzOnReach hB (fun _ _ _ _ _ h => by cases h)
        (fun c hc => by
          simp [eo, LkObjPayload.children] at hc; subst hc
          exact TwoZoneReach.root (rcAdd1_self_pos R c))
        (fun q hqp hq => by
          unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp] at hq
          exact TwoZoneReach.root (rcSupp_sub_add1 R lit q (by unfold rcSupp; omega)))
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') (by rw [ite_eq_right hp0]; exact hB') hmExt
      fun _ => ⟨hle0, hexp⟩

/-- **MR 128 `lk_cpp0_mk_nat_lit_expr` (`plug_mkNatLit_mr128`):**
composes `plug_litMkNat_mr128` + `plug_exprMkLit_mr128`! -/
theorem plug_mkNatLit_mr128 {M : Nat} {rt val : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R val))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 R val)))
    (hn : LiveNatIn H val n)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lit (.natVal n))) → Q (r, ()) m') :
    lkCps (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) (rt, val, ()) Q m := by
  dsimp only [lkCps, lkCpp0MkNatLitExprSpec]
  refine plug_litMkNat_mr128 hFr hSt hB hn hm fun lit H1 m1 hle1 hSt1 hB1 hm1 hlit => ?_
  dsimp only
  by_cases hl0 : lit = 0#64
  · rw [ite_eq_left hl0]; subst hl0
    rw [ite_eq_left rfl] at hSt1 hB1
    exact hQ 0#64 H1 m1 hle1 (by rw [ite_eq_left rfl]; exact hSt1)
      (by rw [ite_eq_left rfl]; exact hB1) hm1 fun h => absurd rfl h
  rw [ite_eq_right hl0]; rw [ite_eq_right hl0] at hSt1 hB1
  obtain ⟨hle01, hlitL⟩ := hlit hl0
  refine plug_exprMkLit_mr128 hFr hSt1 hB1 hlitL hm1 fun r H2 m2 hle2 hSt2 hB2 hm2 hr => ?_
  have hle12 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
    po_heapLeOn_trans hle01.to_on hle2
  exact hQ r H2 m2 hle12 hSt2 hB2 hm2 fun hr0 =>
    let ⟨h12, hE2⟩ := hr hr0; ⟨hle01.trans h12, hE2⟩

private theorem po_pay_ctor2_sc8 (p f a d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [f, a] (scalarToBytes i64 d)).atPtr p cap =
      (cell64 (p + 8#64) f ⋆ cell64 (p + 16#64) a ⋆ cell64 (p + 24#64) d ⋆
       region (p + 32#64) (cap - 32)) := by
  funext m
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have hc : bytes (p + 24#64) (scalarToBytes i64 d) = cell64 (p + 24#64) d := rfl
  simp [LkObjPayload.atPtr, array64, hlen, hc, sep_emp, BitVec.add_assoc]

private theorem po_liveExpr_liveObjAt {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : LkLiveObjAtH H p := by
  obtain ⟨_, _, o, ho⟩ := UnivTcCicRuntimeWpBase.liveExprIn_heap_some he
  exact Or.inr (Or.inr ⟨o, ho⟩)

private theorem po_liveName_liveObjAt {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (hn : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => cases hn; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases hn with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | num _ _ =>
    rcases hn with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

/-- **MR 128 `lk_expr_mk_app` (`plug_mkApp_mr128`):**
preserves `LkAlgHeapInvLe M` + `LkHeapMpzBoundWfOnReach`! -/
theorem plug_mkApp_mr128 {M : Nat} {rt fn arg : BitVec 64} {fnE argE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R fn) arg))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 (rcAdd1 R fn) arg)))
    (hfn : LiveExprIn H fn fnE) (harg : LiveExprIn H arg argE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.app fnE argE)) → Q (r, ()) m') :
    lkCps lkExprMkAppExtSpec (rt, fn, arg, ()) Q m := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨fH, _, hmF⟩ := lkLiveHeapInv_extract_expr_data hinv hfn
  obtain ⟨aH, _, hmA⟩ := lkLiveHeapInv_extract_expr_data hinv harg
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨fH, aH, fnE.data, argE.data, regs, live, rm, R0, ⟨_, hmF⟩, ⟨_, hmA⟩, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hSwap : rcAdd1 (rcAdd1 R fn) arg = rcAdd1 (rcAdd1 R arg) fn := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgLe_dec hFr (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hle1 hsub1 hSt1 hm2 => ?_
    refine lkAlgLe_dec hFr hSt1 hm2 fun _ H2 m3 hle2 hsub2 hSt2 hm3 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hle12 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
      po_heapLeOn_trans hle1' hle2
    have hsub12 : ∀ p o', H2 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay := fun p o' h2 =>
      let ⟨o1, h1, e1⟩ := hsub2 p o' h2; let ⟨o0, h0, e0⟩ := hsub1 p o1 h1
      ⟨o0, h0, e1.trans e0⟩
    have hB2 : LkHeapMpzBoundWfOnReach H2 (rcSupp R) :=
      po_sub_mpzOnReach hB hle12 hsub12 fun p hp =>
        TwoZoneReach.root (rcSupp_sub_add1 _ arg p (rcSupp_sub_add1 R fn p hp))
    exact hQ 0#64 H2 m3 hle12 (by rw [ite_eq_left rfl]; exact hSt2)
      (by rw [ite_eq_left rfl]; exact hB2) hm3 fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := cap,
        pay := .ctor [fn, arg] (scalarToBytes i64 (LkExpr.app fnE argE).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      po_ctor_wf_cs (tag := 5) (nObj := 2) (nSc := 8) (cap := cap) (objs := [fn, arg])
        (sc := scalarToBytes i64 (LkExpr.app fnE argE).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) hcapLt
        (by unfold lkCtorAlignedSize lkCtorRawSize lkAlign8; omega)
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [po_pay_ctor2_sc8]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have happ : LiveExprIn (H.insert p eo) p (.app fnE argE) :=
      ⟨fn, arg, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveExprIn_mono hle0 hfn, liveExprIn_mono hle0 harg⟩
    have hStL : LkAlgHeapInvLe M H (rcAddList R [fn, arg]) := by
      have hEq : rcAddList R [fn, arg] = rcAdd1 (rcAdd1 R fn) arg := by
        funext q; simp [rcAddList, rcAdd1]; omega
      rwa [hEq]
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hStL hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact po_liveExpr_liveObjAt hfn
        · exact po_liveExpr_liveObjAt harg)
      fun e he => by
        have hEq := liveExprIn_func (lkTwoZoneExt_heapWf hmExt) happ he; subst hEq
        have ⟨_, heF0⟩ := hSt.2.2.1 fn fnE hfn
        have ⟨_, heA0⟩ := hSt.2.2.1 arg argE harg
        exact ⟨by simp only [TypeChecker.EngineWpFullCic.lkMDataDepth]; exact Nat.zero_le M,
          ⟨heF0, heA0⟩⟩
    have hB' : LkHeapMpzBoundWfOnReach (H.insert p eo) (rcSupp (rcAdd1 R p)) :=
      po_insert_nonMpz_mpzOnReach hB (fun _ _ _ _ _ h => by cases h)
        (fun c hc => by
          simp [eo, LkObjPayload.children] at hc
          rcases hc with rfl | rfl
          · exact TwoZoneReach.root (rcSupp_sub_add1 _ arg _ (rcAdd1_self_pos R _))
          · exact TwoZoneReach.root (rcAdd1_self_pos _ _))
        (fun q hqp hq => by
          unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp] at hq
          exact TwoZoneReach.root (rcSupp_sub_add1 _ arg q
            (rcSupp_sub_add1 R fn q (by unfold rcSupp; omega))))
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') (by rw [ite_eq_right hp0]; exact hB') hmExt
      fun _ => ⟨hle0, happ⟩

/-- **MR 128 `lk_expr_mk_const(rt, nm, 1#64)` (`plug_mkConstNil_mr128`):**
preserves `LkAlgHeapInvLe M` + `LkHeapMpzBoundWfOnReach`! -/
theorem plug_mkConstNil_mr128 {M : Nat} {rt nm : BitVec 64} {nmN : LkName}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R nm))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 R nm)))
    (hnm : LiveNameIn H nm nmN)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.const nmN [])) → Q (r, ()) m') :
    lkCps lkExprMkConstExtSpec (rt, nm, 1#64, ()) Q m := by
  have hNAt := lkTwoZoneExt_liveName_to_hashAt hm hnm
  have hUAt : lkLevelListMemAt 1#64 [] m := by unfold lkLevelListMemAt; decide
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨nmN.hash, [], regs, live, rm, R0, hNAt, hUAt, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    refine lkAlgLe_dec hFr hSt hm1TZ fun _ H1 m2 hle1 hsub1 hSt1 hm2 => ?_
    refine po_dec1_noop ?_
    exact hQ 0#64 H1 m2 hle1 (by rw [ite_eq_left rfl]; exact hSt1)
      (by rw [ite_eq_left rfl]
          exact po_sub_mpzOnReach hB hle1 hsub1 fun p hp =>
            TwoZoneReach.root (rcSupp_sub_add1 R nm p hp))
      hm2 fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 4 2 8, cap := cap,
        pay := .ctor [nm, 1#64] (scalarToBytes i64 (LkExpr.const nmN []).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      po_ctor_wf_cs (tag := 4) (nObj := 2) (nSc := 8) (cap := cap) (objs := [nm, 1#64])
        (sc := scalarToBytes i64 (LkExpr.const nmN []).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) hcapLt
        (by unfold lkCtorAlignedSize lkCtorRawSize lkAlign8; omega)
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [po_pay_ctor2_sc8]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hconst : LiveExprIn (H.insert p eo) p (.const nmN []) :=
      ⟨nm, 1#64, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono hle0 hnm, rfl, fun _ h => nomatch h⟩
    have hSt1 : LkAlgHeapInvLe M H (rcAddList R [nm, 1#64]) := by
      have hEq : rcAddList R [nm, 1#64] = rcAdd1 (rcAdd1 R nm) 1#64 := by
        funext q; simp [rcAddList, rcAdd1]; omega
      rw [hEq]; exact lkAlgLe_add_scalar (by decide) hSt
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hSt1 hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact po_liveName_liveObjAt hnm
        · exact Or.inr (Or.inl (by decide)))
      fun e he => by
        have hEq := liveExprIn_func (lkTwoZoneExt_heapWf hmExt) hconst he; subst hEq
        exact ⟨Nat.zero_le _, trivial⟩
    have hB' : LkHeapMpzBoundWfOnReach (H.insert p eo) (rcSupp (rcAdd1 R p)) :=
      po_insert_nonMpz_mpzOnReach
        ⟨hB.1, fun q oq a s d ls lc hq hoq hpay =>
          hB.2 q oq a s d ls lc (po_reach_drop_scalar (s :=
            1#64) (by decide) hSt.1 hq hoq) hoq hpay⟩
        (fun _ _ _ _ _ h => by cases h)
        (fun c hc => by
          simp [eo, LkObjPayload.children] at hc
          rcases hc with rfl | rfl
          · exact TwoZoneReach.root (rcSupp_sub_add1 _ 1#64 _ (rcAdd1_self_pos R _))
          · exact TwoZoneReach.root (rcAdd1_self_pos _ _))
        (fun q hqp hq => by
          unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp] at hq
          exact TwoZoneReach.root (rcSupp_sub_add1 _ 1#64 q
            (rcSupp_sub_add1 R nm q (by unfold rcSupp; omega))))
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') (by rw [ite_eq_right hp0]; exact hB') hmExt
      fun _ => ⟨hle0, hconst⟩

/-- **MR 128 `lk_sf_nb_mk_app_borrowed_nat` (`plug_mkAppBorrowedNat_mr128`):**
takes BORROWED `fn` and BORROWED `natO`, preserving `LkAlgHeapInvLe M` +
`LkHeapMpzBoundWfOnReach`! -/
theorem plug_mkAppBorrowedNat_mr128 {M : Nat} {rt fn natO : BitVec 64} {fnE : LkExpr} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hfn : LiveExprIn H fn fnE) (hRfn : HeapReach H (rcSupp R) fn)
    (hn : LiveNatIn H natO n) (hRn : HeapReach H (rcSupp R) natO)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fnE (.lit (.natVal n)))) → Q (r, ()) m') :
    lkCps (lkSfNbMkAppBorrowedNatSpec lkIncSpec
        (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkExprMkAppExtSpec)
      (rt, fn, natO, ()) Q m := by
  dsimp only [lkCps, lkSfNbMkAppBorrowedNatSpec]
  refine lkAlgLe_inc hSt (po_liveNat_liveObjAt hn) hm fun m1 hle1 hSt1 hm1 => ?_
  let H1 := H.incAtN natO 1
  have hB1 : LkHeapMpzBoundWfOnReach H1 (rcSupp (rcAdd1 R natO)) :=
    po_inc_mpzOnReach hB ⟨hle1, po_incAtN_sub H natO⟩ hRn
  refine plug_mkNatLit_mr128 hFr hSt1 hB1 (liveNatIn_mono hle1 hn) hm1
    fun litE H2 m2 hle2 hSt2 hB2 hm2 hlit => ?_
  have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
    po_heapLeOn_trans hle1.to_on hle2
  dsimp only
  by_cases hl0 : litE = 0#64
  · rw [ite_eq_left hl0]; subst hl0; rw [ite_eq_left rfl] at hSt2 hB2
    exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hSt2)
      (by rw [ite_eq_left rfl]; exact hB2) hm2 fun h => absurd rfl h
  rw [ite_eq_right hl0]; rw [ite_eq_right hl0] at hSt2 hB2
  obtain ⟨hle12, hlitL⟩ := hlit hl0
  have hle02' : H ⊆_heap H2 := hle1.trans hle12
  have hfn2 : LiveExprIn H2 fn fnE := liveExprIn_mono hle02' hfn
  have hRfn2 : HeapReach H2 (rcSupp (rcAdd1 R litE)) fn :=
    heapReach_mono_root (rcSupp_sub_add1 R litE) _ (po_heapReach_mono_on hle02'.to_on hRfn)
  refine lkAlgLe_inc hSt2 (po_liveExpr_liveObjAt hfn2) hm2 fun m3 hle3 hSt3 hm3 => ?_
  have hSw : rcAdd1 (rcAdd1 R litE) fn = rcAdd1 (rcAdd1 R fn) litE := by
    funext q; simp only [rcAdd1]; omega
  have hB3 : LkHeapMpzBoundWfOnReach (H2.incAtN fn 1) (rcSupp (rcAdd1 (rcAdd1 R fn) litE)) := by
    rw [← hSw]; exact po_inc_mpzOnReach hB2 ⟨hle3, po_incAtN_sub H2 fn⟩ hRfn2
  refine plug_mkApp_mr128 hFr (hSw ▸ hSt3) hB3 (liveExprIn_mono hle3 hfn2)
    (liveExprIn_mono hle3 hlitL) hm3 fun r H4 m4 hle4 hSt4 hB4 hm4 hr => ?_
  have hle03 : H ⊆_heap H2.incAtN fn 1 := hle02'.trans hle3
  have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
    po_heapLeOn_trans hle03.to_on hle4
  exact hQ r H4 m4 hle04 hSt4 hB4 hm4 fun hr0 => (hr hr0).2

/-- **MR 128 `lk_sf_nb_mk_u64_expr` (`plug_mkU64Expr_mr128`):**
preserves `LkAlgHeapInvLe M` + `LkHeapMpzBoundWfOnReach`! -/
theorem plug_mkU64Expr_mr128 {M : Nat} {rt headP v : BitVec 64} {headE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hHd : LiveExprIn H headP headE) (hRHd : HeapReach H (rcSupp R) headP)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app headE (.lit (.natVal v.toNat)))) → Q (r, ()) m') :
    lkCps (lkSfNbMkU64ExprSpec lkNatFromU64Spec
        (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkIncSpec lkExprMkAppExtSpec)
      (rt, headP, v, ()) Q m := by
  dsimp only [lkCps, lkSfNbMkU64ExprSpec]
  refine plug_natFromU64_mr128 hSt hB hm fun nO H1 m1 hle1 hSt1 hB1 hm1 hnO => ?_
  dsimp only
  by_cases hn0 : nO = 0#64
  · rw [ite_eq_left hn0]; subst hn0; rw [ite_eq_left rfl] at hSt1 hB1
    exact hQ 0#64 H1 m1 hle1 (by rw [ite_eq_left rfl]; exact hSt1)
      (by rw [ite_eq_left rfl]; exact hB1) hm1 fun h => absurd rfl h
  rw [ite_eq_right hn0]; rw [ite_eq_right hn0] at hSt1 hB1
  refine plug_mkNatLit_mr128 hFr hSt1 hB1 (hnO hn0) hm1 fun litE H2 m2 hle2 hSt2 hB2 hm2 hlit => ?_
  have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
    po_heapLeOn_trans hle1 hle2
  dsimp only
  by_cases hl0 : litE = 0#64
  · rw [ite_eq_left hl0]; subst hl0; rw [ite_eq_left rfl] at hSt2 hB2
    exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hSt2)
      (by rw [ite_eq_left rfl]; exact hB2) hm2 fun h => absurd rfl h
  rw [ite_eq_right hl0]; rw [ite_eq_right hl0] at hSt2 hB2
  obtain ⟨_, hlitL⟩ := hlit hl0
  have hHd2 : LiveExprIn H2 headP headE :=
    liveExprIn_mono_on hle02 (heapClosed_reach H _) hRHd hHd
  have hRHd2 : HeapReach H2 (rcSupp (rcAdd1 R litE)) headP :=
    heapReach_mono_root (rcSupp_sub_add1 R litE) _ (po_heapReach_mono_on hle02 hRHd)
  refine lkAlgLe_inc hSt2 (po_liveExpr_liveObjAt hHd2) hm2 fun m3 hle3 hSt3 hm3 => ?_
  have hSwap : rcAdd1 (rcAdd1 R litE) headP = rcAdd1 (rcAdd1 R headP) litE := by
    funext q; simp only [rcAdd1]; omega
  have hB3 : LkHeapMpzBoundWfOnReach (H2.incAtN headP 1)
      (rcSupp (rcAdd1 (rcAdd1 R headP) litE)) := by
    rw [← hSwap]; exact po_inc_mpzOnReach hB2 ⟨hle3, po_incAtN_sub H2 headP⟩ hRHd2
  refine plug_mkApp_mr128 hFr (hSwap ▸ hSt3) hB3 (liveExprIn_mono hle3 hHd2)
    (liveExprIn_mono hle3 hlitL) hm3 fun r H4 m4 hle4 hSt4 hB4 hm4 hr => ?_
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H (H2.incAtN headP 1) :=
    po_heapLeOn_trans hle02 hle3.to_on
  have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
    po_heapLeOn_trans hle03 hle4
  exact hQ r H4 m4 hle04 hSt4 hB4 hm4 fun hr0 => (hr hr0).2

/-- **MR 128 `lk_cpp0_mk_prod_nat_nat_expr` (`plug_mkProd_mr128`):**
preserves `LkAlgHeapInvLe M` + `LkHeapMpzBoundWfOnReach`! -/
theorem plug_mkProd_mr128 {M : Nat} {rt pH rcN oN : BitVec 64} {pE : LkExpr} {nR nO : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R rcN) oN))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 (rcAdd1 R rcN) oN)))
    (hpH : LiveExprIn H pH pE) (hRpH : HeapReach H (rcSupp R) pH)
    (hrcN : LiveNatIn H rcN nR) (hoN : LiveNatIn H oN nO)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nO)))) →
      Q (r, ()) m') :
    lkCps (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
      (rt, pH, rcN, oN, ()) Q m := by
  dsimp only [lkCps, lkCpp0MkProdNatNatGenSpec]
  have hSw0 : rcAdd1 (rcAdd1 R rcN) oN = rcAdd1 (rcAdd1 R oN) rcN := by
    funext q; simp only [rcAdd1]; omega
  refine plug_mkNatLit_mr128 hFr (hSw0 ▸ hSt) (hSw0 ▸ hB) hrcN hm
    fun rcE H1 m1 hle1 hSt1 hB1 hm1 hrcE => ?_
  dsimp only
  by_cases h10 : rcE = 0#64
  · rw [ite_eq_left h10]; subst h10; rw [ite_eq_left rfl] at hSt1 hB1
    refine lkAlgLe_dec hFr hSt1 hm1 fun _ H2 m2 hle2 hsub2 hSt2 hm2 => ?_
    have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
      po_heapLeOn_trans (hle1.anti (heapReach_mono_root (rcSupp_sub_add1 R oN))) hle2
    have hB2 : LkHeapMpzBoundWfOnReach H2 (rcSupp R) :=
      po_sub_mpzOnReach hB1 hle2 hsub2 fun p hp => TwoZoneReach.root (rcSupp_sub_add1 R oN p hp)
    exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hSt2)
      (by rw [ite_eq_left rfl]; exact hB2) hm2 fun h => absurd rfl h
  rw [ite_eq_right h10]; rw [ite_eq_right h10] at hSt1 hB1
  obtain ⟨hle01, hrcEL⟩ := hrcE h10
  have hSw1 : rcAdd1 (rcAdd1 R oN) rcE = rcAdd1 (rcAdd1 R rcE) oN := by
    funext q; simp only [rcAdd1]; omega
  refine plug_mkNatLit_mr128 hFr (hSw1 ▸ hSt1) (hSw1 ▸ hB1) (liveNatIn_mono hle01 hoN) hm1
    fun oE H2 m2 hle2 hSt2 hB2 hm2 hoE => ?_
  dsimp only
  by_cases h20 : oE = 0#64
  · rw [ite_eq_left h20]; subst h20; rw [ite_eq_left rfl] at hSt2 hB2
    refine lkAlgLe_dec hFr hSt2 hm2 fun _ H3 m3 hle3 hsub3 hSt3 hm3 => ?_
    have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
      po_heapLeOn_trans hle01.to_on (hle2.anti (heapReach_mono_root (rcSupp_sub_add1 R rcE)))
    have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
      po_heapLeOn_trans hle02 hle3
    have hB3 : LkHeapMpzBoundWfOnReach H3 (rcSupp R) :=
      po_sub_mpzOnReach hB2 hle3 hsub3 fun p hp => TwoZoneReach.root (rcSupp_sub_add1 R rcE p hp)
    exact hQ 0#64 H3 m3 hle03 (by rw [ite_eq_left rfl]; exact hSt3)
      (by rw [ite_eq_left rfl]; exact hB3) hm3 fun h => absurd rfl h
  rw [ite_eq_right h20]; rw [ite_eq_right h20] at hSt2 hB2
  obtain ⟨hle12, hoEL⟩ := hoE h20
  have hle02 : H ⊆_heap H2 := hle01.trans hle12
  have hpH2 : LiveExprIn H2 pH pE := liveExprIn_mono hle02 hpH
  have hRpH2 : HeapReach H2 (rcSupp (rcAdd1 (rcAdd1 R rcE) oE)) pH :=
    heapReach_mono_root (fun q hq => rcSupp_sub_add1 _ oE q (rcSupp_sub_add1 R rcE q hq)) _
      (po_heapReach_mono_on hle02.to_on hRpH)
  refine lkAlgLe_inc hSt2 (po_liveExpr_liveObjAt hpH2) hm2 fun m3 hle3 hSt3 hm3 => ?_
  have hSw2 : rcAdd1 (rcAdd1 (rcAdd1 R rcE) oE) pH = rcAdd1 (rcAdd1 (rcAdd1 R oE) pH) rcE := by
    funext q; simp only [rcAdd1]; omega
  have hB3 : LkHeapMpzBoundWfOnReach (H2.incAtN pH 1)
      (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 R oE) pH) rcE)) := by
    rw [← hSw2]; exact po_inc_mpzOnReach hB2 ⟨hle3, po_incAtN_sub H2 pH⟩ hRpH2
  refine plug_mkApp_mr128 hFr (hSw2 ▸ hSt3) hB3 (liveExprIn_mono hle3 hpH2)
    (liveExprIn_mono (hle12.trans hle3) hrcEL) hm3
    fun p1 H4 m4 hle4 hSt4 hB4 hm4 hp1 => ?_
  have hle03 : H ⊆_heap H2.incAtN pH 1 := hle02.trans hle3
  dsimp only
  by_cases hp10 : p1 = 0#64
  · rw [ite_eq_left hp10]; subst hp10; rw [ite_eq_left rfl] at hSt4 hB4
    refine lkAlgLe_dec hFr hSt4 hm4 fun _ H5 m5 hle5 hsub5 hSt5 hm5 => ?_
    have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
      po_heapLeOn_trans hle03.to_on (hle4.anti (heapReach_mono_root (rcSupp_sub_add1 R oE)))
    have hle05 : LkHeapLeOn (HeapReach H (rcSupp R)) H H5 :=
      po_heapLeOn_trans hle04 hle5
    have hB5 : LkHeapMpzBoundWfOnReach H5 (rcSupp R) :=
      po_sub_mpzOnReach hB4 hle5 hsub5 fun p hp => TwoZoneReach.root (rcSupp_sub_add1 R oE p hp)
    exact hQ 0#64 H5 m5 hle05 (by rw [ite_eq_left rfl]; exact hSt5)
      (by rw [ite_eq_left rfl]; exact hB5) hm5 fun h => absurd rfl h
  rw [ite_eq_right hp10]; rw [ite_eq_right hp10] at hSt4 hB4
  obtain ⟨hle34, hp1L⟩ := hp1 hp10
  have hSw3 : rcAdd1 (rcAdd1 R oE) p1 = rcAdd1 (rcAdd1 R p1) oE := by
    funext q; simp only [rcAdd1]; omega
  refine plug_mkApp_mr128 hFr (hSw3 ▸ hSt4) (hSw3 ▸ hB4) hp1L
    (liveExprIn_mono (hle3.trans hle34) hoEL) hm4 fun r H5 m5 hle5 hSt5 hB5 hm5 hr => ?_
  have hle04 : H ⊆_heap H4 := hle03.trans hle34
  have hle05 : LkHeapLeOn (HeapReach H (rcSupp R)) H H5 :=
    po_heapLeOn_trans hle04.to_on hle5
  exact hQ r H5 m5 hle05 hSt5 hB5 hm5 fun hr0 => (hr hr0).2

/-- **MR 128 `lk_cpp0_mk_res_ok_pair_expr` (`plug_mkResOk_mr128`):**
preserves `LkAlgHeapInvLe M` + `LkHeapMpzBoundWfOnReach`! -/
theorem plug_mkResOk_mr128 {M : Nat} {rt rH pH rcN oN : BitVec 64} {rE pE : LkExpr} {nR nO : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R rcN) oN))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 (rcAdd1 R rcN) oN)))
    (hrH : LiveExprIn H rH rE) (hRrH : HeapReach H (rcSupp R) rH)
    (hpH : LiveExprIn H pH pE) (hRpH : HeapReach H (rcSupp R) pH)
    (hrcN : LiveNatIn H rcN nR) (hoN : LiveNatIn H oN nO)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 →
        LiveExprIn H' r (.app rE (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nO))))) →
      Q (r, ()) m') :
    lkCps (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec)
      (rt, rH, pH, rcN, oN, ()) Q m := by
  dsimp only [lkCps, lkCpp0MkResOkPairGenSpec]
  refine plug_mkProd_mr128 hFr hSt hB hpH hRpH hrcN hoN hm
    fun pairE H1 m1 hle1 hSt1 hB1 hm1 hpair => ?_
  dsimp only
  by_cases hp0 : pairE = 0#64
  · rw [ite_eq_left hp0]; subst hp0; rw [ite_eq_left rfl] at hSt1 hB1
    exact hQ 0#64 H1 m1 hle1 (by rw [ite_eq_left rfl]; exact hSt1)
      (by rw [ite_eq_left rfl]; exact hB1) hm1 fun h => absurd rfl h
  rw [ite_eq_right hp0]; rw [ite_eq_right hp0] at hSt1 hB1
  have hrH1 : LiveExprIn H1 rH rE := liveExprIn_mono_on hle1 (heapClosed_reach H _) hRrH hrH
  have hRrH1 : HeapReach H1 (rcSupp (rcAdd1 R pairE)) rH :=
    heapReach_mono_root (rcSupp_sub_add1 R pairE) _ (po_heapReach_mono_on hle1 hRrH)
  refine lkAlgLe_inc hSt1 (po_liveExpr_liveObjAt hrH1) hm1 fun m2 hle2 hSt2 hm2 => ?_
  have hSw : rcAdd1 (rcAdd1 R pairE) rH = rcAdd1 (rcAdd1 R rH) pairE := by
    funext q; simp only [rcAdd1]; omega
  have hB2 : LkHeapMpzBoundWfOnReach (H1.incAtN rH 1) (rcSupp (rcAdd1 (rcAdd1 R rH) pairE)) := by
    rw [← hSw]; exact po_inc_mpzOnReach hB1 ⟨hle2, po_incAtN_sub H1 rH⟩ hRrH1
  refine plug_mkApp_mr128 hFr (hSw ▸ hSt2) hB2 (liveExprIn_mono hle2 hrH1)
    (liveExprIn_mono hle2 (hpair hp0)) hm2 fun r H3 m3 hle3 hSt3 hB3 hm3 hr => ?_
  have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H (H1.incAtN rH 1) :=
    po_heapLeOn_trans hle1 hle2.to_on
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
    po_heapLeOn_trans hle02 hle3
  exact hQ r H3 m3 hle03 hSt3 hB3 hm3 fun hr0 => (hr hr0).2

/-! ## 3. Shared MR 128 Heap, Mask & Framing Helpers -/

/-- No-op `lk_dec` on tagged scalar `1#64`. -/
theorem plug_dec1_noop {rt : BitVec 64} {m : Mem 64} {K : Post [i32]}
    (hK : K (0#32, ()) m) : lkCps lkDecExtCoreSpec (rt, 1#64, ()) K m :=
  po_dec1_noop hK

/-- Any `LiveNatIn H p n` satisfies `LkLiveObjAtH H p`. -/
theorem plug_liveNat_liveObjAt {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hn : LiveNatIn H p n) : LkLiveObjAtH H p :=
  po_liveNat_liveObjAt hn

/-- Any `LiveExprIn H p e` satisfies `LkLiveObjAtH H p`. -/
theorem plug_liveExpr_liveObjAt {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : LkLiveObjAtH H p :=
  po_liveExpr_liveObjAt he

/-- Any `LiveExprIn H p e` is non-null and non-scalar. -/
theorem plug_liveExpr_ne_and_notScalar {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 ∧ isTaggedScalar p = false := by
  have go : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc → p ≠ 0#64 ∧ isTaggedScalar p = false :=
    fun hct => ⟨hct.1, hct.2.1⟩
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, hct, _⟩; exact go hct
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, hct, _⟩; exact go hct
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hct, _⟩; exact go hct
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hct, _⟩; exact go hct

/-- Monotonicity of `HeapReach` under `LkHeapLeOn (HeapReach H0 S) H0 H1`. -/
theorem plug_heapReach_mono_on {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H0 S) H0 H1) :
    ∀ {p : BitVec 64}, HeapReach H0 S p → HeapReach H1 S p :=
  po_heapReach_mono_on hle

/-- Transitivity of `LkHeapLeOn` on `HeapReach`. -/
theorem plug_heapLeOn_trans {S : BitVec 64 → Prop} {H0 H1 H2 : LkHeapMap}
    (h01 : LkHeapLeOn (HeapReach H0 S) H0 H1) (h12 : LkHeapLeOn (HeapReach H1 S) H1 H2) :
    LkHeapLeOn (HeapReach H0 S) H0 H2 :=
  po_heapLeOn_trans h01 h12

/-- `H.incAtN x 1` preserves object payloads from `H`. -/
theorem plug_incAtN_sub (H : LkHeapMap) (x : BitVec 64) :
    ∀ p o', (H.incAtN x 1) p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay :=
  po_incAtN_sub H x

/-- Payload-subset preservation of `LkHeapMpzBoundWfOnReach` across `lkAlgLe_dec`. -/
theorem plug_sub_mpzOnReach {H H' : LkHeapMap} {S S' : BitVec 64 → Prop}
    (hB : LkHeapMpzBoundWfOnReach H S) (hle : LkHeapLeOn (HeapReach H S') H H')
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay)
    (hS : ∀ p, S' p → HeapReach H S p) : LkHeapMpzBoundWfOnReach H' S' :=
  po_sub_mpzOnReach hB hle hsub hS

/-- `lk_inc` preservation of `LkHeapMpzBoundWfOnReach`. -/
theorem plug_inc_mpzOnReach {H H1 : LkHeapMap} {R : BitVec 64 → Nat} {x : BitVec 64}
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hle : H ⊆_heap H1 ∧ ∀ p o', H1 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay)
    (hRx : HeapReach H (rcSupp R) x) :
    LkHeapMpzBoundWfOnReach H1 (rcSupp (rcAdd1 R x)) :=
  po_inc_mpzOnReach hB hle hRx

/-- Membership equivalence for `m1.union m2`. -/
theorem plug_mem_union_iff {m1 m2 : Mem 64} {k : BitVec 64} :
    k ∈ m1.union m2 ↔ k ∈ m1 ∨ k ∈ m2 := by
  rw [union_eq, mem_union_iff]

/-- Contradiction from `m1.inter m2 = ∅`, `k ∈ m1`, and `k ∈ m2`. -/
theorem plug_mem_disj_not_both {m1 m2 : Mem 64} (hd : m1.inter m2 = ∅)
    {k : BitVec 64} (h1 : k ∈ m1) (h2 : k ∈ m2) : False :=
  eq_empty_iff_forall_not_mem.mp hd k (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩)

/-- Construct `m1.inter m2 = ∅` from pointwise disjointness. -/
theorem plug_mem_disj_of {m1 m2 : Mem 64}
    (h : ∀ k, k ∈ m1 → k ∈ m2 → False) : m1.inter m2 = ∅ :=
  eq_empty_iff_forall_not_mem.mpr fun k hk => by
    rw [inter_eq, mem_inter_iff] at hk; exact h k hk.1 hk.2

/-- `lkWhnfCtxMem` is a deterministic spatial predicate (`m1 = m2`). -/
theorem plug_whnfCtx_det {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr uc pi cpi : BitVec 32} {m1 m2 : Mem 64}
    (h1 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr
      uc pi cpi cenv cver m1)
    (h2 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr
      uc pi cpi cenv cver m2) : m1 = m2 := by
  have hDet : ∀ {P Q : Mem 64 → Prop}, (∀ a b, P a → P b → a = b) →
      (∀ a b, Q a → Q b → a = b) → ∀ a b, (P ⋆ Q) a → (P ⋆ Q) b → a = b := by
    intro P Q hP hQ a b ha hb
    obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
    obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
    rw [← hua, ← hub, hP a1 b1 ha1 hb1, hQ a2 b2 ha2 hb2]
  have hC64 : ∀ (p v : BitVec 64) (a b : Mem 64), cell64 p v a → cell64 p v b → a = b :=
    fun _ _ _ _ ha hb => ha.symm.trans hb
  have hC32 : ∀ (p : BitVec 64) (v : BitVec 32) (a b : Mem 64),
      cell (t := i32) p v a → cell (t := i32) p v b → a = b :=
    fun _ _ _ _ ha hb => ha.symm.trans hb
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1 h2
  exact hDet (hDet (hDet (hDet (hDet (hDet (hDet (hDet (hDet (hDet (hDet (hDet (hDet
    (hC64 _ _) (hC64 _ _)) (hC64 _ _)) (hC64 _ _)) (hC64 _ _)) (hC64 _ _)) (hC64 _ _))
    (hC64 _ _)) (hC32 _ _)) (hC32 _ _)) (hC32 _ _)) (hC32 _ _)) (hC64 _ _)) (hC64 _ _) _ _ h1 h2

/-- Any two `lkWhnfCtxMem` maps at the same address have identical byte domains (even across
different `werr` values). -/
theorem plug_whnfCtx_sameDom {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {w1 w2 uc pi cpi : BitVec 32} {m1 m2 : Mem 64}
    (h1 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 w1
      uc pi cpi cenv cver m1)
    (h2 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 w2
      uc pi cpi cenv cver m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  have hSep : ∀ {P1 P2 Q1 Q2 : Mem 64 → Prop},
      (∀ a b, P1 a → P2 b → ∀ k, k ∈ a ↔ k ∈ b) →
      (∀ a b, Q1 a → Q2 b → ∀ k, k ∈ a ↔ k ∈ b) →
      ∀ a b, (P1 ⋆ Q1) a → (P2 ⋆ Q2) b → ∀ k, k ∈ a ↔ k ∈ b := fun hP hQ a b ha hb k => by
    obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
    obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
    rw [← hua, ← hub, plug_mem_union_iff, plug_mem_union_iff]
    exact or_congr (hP a1 b1 ha1 hb1 k) (hQ a2 b2 ha2 hb2 k)
  have hC64 : ∀ (p v1 v2 : BitVec 64) (a b : Mem 64),
      cell64 p v1 a → cell64 p v2 b → ∀ k, k ∈ a ↔ k ∈ b := fun p v1 v2 a b ha hb k => by
    have ha' : (scalarToBytes i64 v1).At p = a := ha
    have hb' : (scalarToBytes i64 v2).At p = b := hb
    rw [← ha', ← hb', mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
  have hC32 : ∀ (p : BitVec 64) (v1 v2 : BitVec 32) (a b : Mem 64),
      cell (t := i32) p v1 a → cell (t := i32) p v2 b → ∀ k, k ∈ a ↔ k ∈ b :=
    fun p v1 v2 a b ha hb k => by
      have ha' : (scalarToBytes i32 v1).At p = a := ha
      have hb' : (scalarToBytes i32 v2).At p = b := hb
      rw [← ha', ← hb', mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1 h2
  exact hSep (hSep (hSep (hSep (hSep (hSep (hSep (hSep (hSep (hSep (hSep (hSep (hSep
    (hC64 _ _ _) (hC64 _ _ _)) (hC64 _ _ _)) (hC64 _ _ _)) (hC64 _ _ _)) (hC64 _ _ _))
    (hC64 _ _ _)) (hC64 _ _ _)) (hC32 _ _ _)) (hC32 _ _ _)) (hC32 _ _ _)) (hC32 _ _ _))
    (hC64 _ _ _)) (hC64 _ _ _) _ _ h1 h2

/-- Preserve `LkExtFramed A (Eq mEnv ⋆ P)` when `mEnv` grows to `mEnv2` on every `q ∈ mEnv`. -/
theorem plug_fr_replace_env {A : AllocMap} {mEnv mEnv2 : Mem 64} {P : Mem 64 → Prop}
    (hFr : LkExtFramed A (Eq mEnv ⋆ P)) (hDom : ∀ q, q ∈ mEnv → q ∈ mEnv2) :
    LkExtFramed A (Eq mEnv2 ⋆ P) := fun q c hqc mx hmx => by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hmx; subst h1
  have hd0 : mEnv.inter m2 = ∅ :=
    plug_mem_disj_of fun k hk1 hk2 => plug_mem_disj_not_both hd (hDom k hk1) hk2
  have hmOld : (Eq mEnv ⋆ P) (mEnv.union m2) := sep_iff.mpr ⟨mEnv, m2, rfl, hd0, rfl, h2⟩
  have hqOld := hFr q c hqc _ hmOld
  rw [← hu]
  rcases plug_mem_union_iff.mp hqOld with hqE | hqP
  · exact plug_mem_union_iff.mpr (Or.inl (hDom q hqE))
  · exact plug_mem_union_iff.mpr (Or.inr hqP)

/-- Unconditional monotonicity of `LkMpzAllocClosedOn` under masked `LkHeapLeOn`
(`lkHeapMaskTwoZone H0 → lkHeapMaskTwoZone H1`). -/
theorem plug_lkMpzAllocClosedOn_mono_mask {H0 H1 : LkHeapMap} {S_root : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) S_root)
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hcl : LkMpzAllocClosedOn H0 S_root) : LkMpzAllocClosedOn H1 S_root := by
  obtain ⟨S_ok, hSub, hClosed, hRoots⟩ := hcl
  refine ⟨S_ok,
    fun p hp => heapReach_mask_iff.mp (po_heapReach_mono_on hle (heapReach_mask_iff.mpr (hSub p
      hp))),
    fun p hp => ?_, hRoots⟩
  obtain ⟨o0, hH0, hMpz, hEdge⟩ := hClosed p hp
  have hM0 : lkHeapMaskTwoZone H0 p = some (lkMaskNonTwoZoneObj o0) := by
    unfold lkHeapMaskTwoZone; rw [hH0]; rfl
  obtain ⟨o1m, hM1, hpaym, htgm, hothm, _⟩ :=
    hle p (lkMaskNonTwoZoneObj o0) (heapReach_mask_iff.mpr (hSub p hp)) hM0
  unfold lkHeapMaskTwoZone at hM1
  cases hH1 : H1 p with
  | none => rw [hH1] at hM1; cases hM1
  | some o1 =>
    rw [hH1] at hM1; simp only [Option.map_some, Option.some.injEq] at hM1; subst hM1
    refine ⟨o1, rfl, fun a s d ls lc hp1 => ?_, fun q hq => ?_⟩
    · have hm1 := (lkMaskNonTwoZoneObj_mpz_iff o1 a s d ls lc).mpr hp1
      rw [hpaym] at hm1
      exact hMpz a s d ls lc ((lkMaskNonTwoZoneObj_mpz_iff o0 a s d ls lc).mp hm1)
    · apply hEdge q
      have hqm : TwoZoneEdge (lkHeapMaskTwoZone H1) LkPersistMap.empty p q :=
        twoZoneEdge_mask_iff.mpr hq
      apply twoZoneEdge_mask_iff.mp
      rcases hqm with ⟨t, os, sc, ⟨hp0, hns, ⟨om, hHm, htm, hom, hpm⟩ | ⟨_, hP, _⟩⟩, hmem⟩ |
        ⟨es, ⟨hp0, hns, ⟨om, ac, hHm, htm, hpm⟩ | ⟨_, _, _, hP, _⟩⟩, hmem⟩
      · have hHm1 : lkHeapMaskTwoZone H1 p = some (lkMaskNonTwoZoneObj o1) := by
          unfold lkHeapMaskTwoZone; rw [hH1]; rfl
        rw [hHm1] at hHm; cases hHm
        exact Or.inl ⟨t, os, sc, ⟨hp0, hns, Or.inl
          ⟨lkMaskNonTwoZoneObj o0, hM0, htgm ▸ htm, hothm ▸ hom, hpaym.symm.trans hpm⟩⟩, hmem⟩
      · cases hP
      · have hHm1 : lkHeapMaskTwoZone H1 p = some (lkMaskNonTwoZoneObj o1) := by
          unfold lkHeapMaskTwoZone; rw [hH1]; rfl
        rw [hHm1] at hHm; cases hHm
        exact Or.inr ⟨es, ⟨hp0, hns, Or.inl
          ⟨lkMaskNonTwoZoneObj o0, ac, hM0, htgm ▸ htm, hpaym.symm.trans hpm⟩⟩, hmem⟩
      · cases hP

private theorem po_listRealizes_mask_iff {α : Type} {H : LkHeapMap}
    {R1 R2 : α → BitVec 64 → Prop} (hR : ∀ a q, R1 a q ↔ R2 a q) {xs : List α} {p : BitVec 64} :
    LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty R1 xs p ↔
      LkListRealizes H LkPersistMap.empty R2 xs p := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => simp only [LkListRealizes, lkTwoZoneCtor_mask_iff, hR, ih]

private theorem po_cval_mask_iff {H : LkHeapMap} {cv : Env.Spec.LkConstantVal} {p : BitVec 64} :
    cv.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      cv.Realizes H LkPersistMap.empty p := by
  rcases cv with ⟨nm, lps, ty⟩
  have hNm : ∀ (a : LkName) q, a.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      a.Realizes H LkPersistMap.empty q := fun _ _ => liveNameIn_mask_iff
  have hEx : ∀ q, ty.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      ty.Realizes H LkPersistMap.empty q := fun _ => liveExprIn_mask_iff
  simp only [Env.Spec.LkConstantVal.Realizes, lkTwoZoneCtor_mask_iff, hNm, hEx,
    po_listRealizes_mask_iff hNm]

private theorem po_hints_mask_iff {H : LkHeapMap} {h : Env.Spec.LkReducibilityHints} {p : BitVec 64}
    :
    h.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      h.Realizes H LkPersistMap.empty p := by
  cases h <;> simp only [Env.Spec.LkReducibilityHints.Realizes, lkTwoZoneCtor_mask_iff]

private theorem po_defnVal_mask_iff {H : LkHeapMap} {v : Env.Spec.LkDefinitionVal} {p : BitVec 64} :
    v.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      v.Realizes H LkPersistMap.empty p := by
  rcases v with ⟨cv, val, hints, safety, all⟩
  have hNm : ∀ (a : LkName) q, a.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      a.Realizes H LkPersistMap.empty q := fun _ _ => liveNameIn_mask_iff
  have hEx : ∀ q, val.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      val.Realizes H LkPersistMap.empty q := fun _ => liveExprIn_mask_iff
  simp only [Env.Spec.LkDefinitionVal.Realizes, lkTwoZoneCtor_mask_iff, po_cval_mask_iff,
    po_hints_mask_iff, hEx, po_listRealizes_mask_iff hNm]

private theorem po_ctor_mask_iff {H : LkHeapMap} {c : Env.Spec.LkConstructor} {p : BitVec 64} :
    c.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      c.Realizes H LkPersistMap.empty p := by
  rcases c with ⟨nm, ty⟩
  have hNm : ∀ q, nm.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      nm.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
  have hEx : ∀ q, ty.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      ty.Realizes H LkPersistMap.empty q := fun _ => liveExprIn_mask_iff
  simp only [Env.Spec.LkConstructor.Realizes, lkTwoZoneCtor_mask_iff, hNm, hEx]

private theorem po_indType_mask_iff {H : LkHeapMap} {it : Env.Spec.LkInductiveType} {p : BitVec 64}
    :
    it.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔
      it.Realizes H LkPersistMap.empty p := by
  rcases it with ⟨nm, ty, cs, imp, ik, hp, he, hle⟩
  have hNm : ∀ q, nm.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      nm.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
  have hEx : ∀ q, ty.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      ty.Realizes H LkPersistMap.empty q := fun _ => liveExprIn_mask_iff
  simp only [Env.Spec.LkInductiveType.Realizes, lkTwoZoneCtor_mask_iff, hNm, hEx,
    po_listRealizes_mask_iff (fun c q => po_ctor_mask_iff (c := c) (p := q))]

/-- Exact invariance of `lkDecodeDenNz` under `lkHeapMaskTwoZone`. -/
theorem plug_lkDecodeDenNz_mask_iff {H : LkHeapMap} {ext : AllocMap} {p : BitVec 64}
    {v : LkDecVal} :
    lkDecodeDenNz (lkHeapMaskTwoZone H, ext) p v ↔ lkDecodeDenNz (H, ext) p v := by
  unfold lkDecodeDenNz; apply and_congr_right; intro _
  have hNm : ∀ (a : LkName) q, a.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      a.Realizes H LkPersistMap.empty q := fun _ _ => liveNameIn_mask_iff
  have hNat : ∀ (n : Nat) q, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
      LkNatTwoZone H LkPersistMap.empty q n := fun _ _ => liveNatIn_mask_iff
  have hEx : ∀ (e : LkExpr) q, e.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      e.Realizes H LkPersistMap.empty q := fun _ _ => liveExprIn_mask_iff
  cases v with
  | str bs => exact lkStringRealizes_mask_iff
  | nat n => exact liveNatIn_mask_iff
  | name nm => exact liveNameIn_mask_iff
  | level lv => simp only [lkDecodeDen, liveLevelIn_mask_iff]
  | lit l => exact liveLitIn_mask_iff
  | expr e => exact liveExprIn_mask_iff
  | hints h => exact po_hints_mask_iff
  | cval cv => exact po_cval_mask_iff
  | axVal v =>
    rcases v with ⟨cv, isu⟩
    simp only [lkDecodeDen, Env.Spec.LkAxiomVal.Realizes, lkTwoZoneCtor_mask_iff, po_cval_mask_iff]
  | defnVal v => exact po_defnVal_mask_iff
  | thmVal v =>
    rcases v with ⟨cv, val, all⟩
    simp only [lkDecodeDen, Env.Spec.LkTheoremVal.Realizes, lkTwoZoneCtor_mask_iff,
      po_cval_mask_iff, hEx, po_listRealizes_mask_iff hNm]
  | ctorDecl c => exact po_ctor_mask_iff
  | indType it => exact po_indType_mask_iff
  | decl d =>
    unfold lkDecodeDen LiveDeclIn
    cases d with
    | axDecl v =>
      rcases v with ⟨cv, isu⟩
      simp only [Env.Spec.LkDecl.Realizes, Env.Spec.LkAxiomVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff]
    | defnDecl v =>
      simp only [Env.Spec.LkDecl.Realizes, lkTwoZoneCtor_mask_iff, po_defnVal_mask_iff]
    | thmDecl v =>
      rcases v with ⟨cv, val, all⟩
      simp only [Env.Spec.LkDecl.Realizes, Env.Spec.LkTheoremVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff, hEx, po_listRealizes_mask_iff hNm]
    | opaqueDecl v =>
      rcases v with ⟨cv, val, isu, all⟩
      simp only [Env.Spec.LkDecl.Realizes, Env.Spec.LkOpaqueVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff, hEx, po_listRealizes_mask_iff hNm]
    | quotDecl => rfl
    | mutualDefnDecl vs =>
      simp only [Env.Spec.LkDecl.Realizes, lkTwoZoneCtor_mask_iff,
        po_listRealizes_mask_iff (fun v q => po_defnVal_mask_iff (v := v) (p := q))]
    | inductDecl lps np tys iu =>
      simp only [Env.Spec.LkDecl.Realizes, lkTwoZoneCtor_mask_iff, hNat,
        po_listRealizes_mask_iff hNm,
        po_listRealizes_mask_iff (fun it q => po_indType_mask_iff (it := it) (p := q))]
  | nameList ns => exact liveLpsIn_mask_iff
  | levelList ls =>
    exact po_listRealizes_mask_iff (fun u q => by simp only [liveLevelIn_mask_iff])
  | ctorList cs => exact po_listRealizes_mask_iff (fun c q => po_ctor_mask_iff (c := c) (p := q))
  | indTypeList its =>
    exact po_listRealizes_mask_iff (fun it q => po_indType_mask_iff (it := it) (p := q))
  | mdataNil => rfl
  | quotVal v =>
    rcases v with ⟨cv, k⟩
    simp only [lkDecodeDen, Env.Spec.LkQuotVal.Realizes, lkTwoZoneCtor_mask_iff, po_cval_mask_iff]
  | inductValPartial _ _ _ _ _ => rfl
  | inductVal v =>
    rcases v with ⟨cv, np, ni, all, cs, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
    simp only [lkDecodeDen, Env.Spec.LkInductiveVal.Realizes, lkTwoZoneCtor_mask_iff,
      po_cval_mask_iff, hNat, po_listRealizes_mask_iff hNm]
  | ctorValPartial _ _ _ _ _ => rfl
  | ctorVal v =>
    rcases v with ⟨cv, ind, cidx, np, nf, iu⟩
    simp only [lkDecodeDen, Env.Spec.LkConstructorVal.Realizes, lkTwoZoneCtor_mask_iff,
      po_cval_mask_iff, hNm, hNat]
  | cinfo ci =>
    unfold lkDecodeDen LiveCInfoIn
    cases ci with
    | axInfo v =>
      rcases v with ⟨cv, isu⟩
      simp only [Env.Spec.LkConstInfo.Realizes, Env.Spec.LkAxiomVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff]
    | defnInfo v =>
      simp only [Env.Spec.LkConstInfo.Realizes, lkTwoZoneCtor_mask_iff, po_defnVal_mask_iff]
    | thmInfo v =>
      rcases v with ⟨cv, val, all⟩
      simp only [Env.Spec.LkConstInfo.Realizes, Env.Spec.LkTheoremVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff, hEx, po_listRealizes_mask_iff hNm]
    | opaqueInfo v =>
      rcases v with ⟨cv, val, isu, all⟩
      simp only [Env.Spec.LkConstInfo.Realizes, Env.Spec.LkOpaqueVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff, hEx, po_listRealizes_mask_iff hNm]
    | quotInfo v =>
      rcases v with ⟨cv, k⟩
      simp only [Env.Spec.LkConstInfo.Realizes, Env.Spec.LkQuotVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff]
    | inductInfo v =>
      rcases v with ⟨cv, np, ni, all, cs, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
      simp only [Env.Spec.LkConstInfo.Realizes, Env.Spec.LkInductiveVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff, hNat, po_listRealizes_mask_iff hNm]
    | ctorInfo v =>
      rcases v with ⟨cv, ind, cidx, np, nf, iu⟩
      simp only [Env.Spec.LkConstInfo.Realizes, Env.Spec.LkConstructorVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff, hNm, hNat]
    | recInfo v =>
      rcases v with ⟨cv, all, np, ni, nm, nmin, rules, k, iu⟩
      have hRule : ∀ (r : Env.Spec.LkRecursorRule) q,
          r.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
            r.Realizes H LkPersistMap.empty q := fun r q => by
        rcases r with ⟨ct, nf, rhs⟩
        simp only [Env.Spec.LkRecursorRule.Realizes, lkTwoZoneCtor_mask_iff, hNm, hNat, hEx]
      simp only [Env.Spec.LkConstInfo.Realizes, Env.Spec.LkRecursorVal.Realizes,
        lkTwoZoneCtor_mask_iff, po_cval_mask_iff, hNat, po_listRealizes_mask_iff hNm,
        po_listRealizes_mask_iff hRule]

/-- Masked monotonicity of `lkDecodeModel.den` under `LkHeapLeOn` on `lkHeapMaskTwoZone`. -/
theorem plug_lkDecodeDenNz_mono_on_mask {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    {ext : AllocMap} {p : BitVec 64} {v : LkDecVal}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) S)
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hp : HeapReach H0 S p) (hd : lkDecodeModel.den (H0, ext) p v) :
    lkDecodeModel.den (H1, ext) p v :=
  plug_lkDecodeDenNz_mask_iff.mp
    (lkDecodeDenNz_mono_on hle (heapClosed_reach _ _) (heapReach_mask_iff.mpr hp)
      (plug_lkDecodeDenNz_mask_iff.mpr hd))

/-- Masked monotonicity of `LiveExprIn` under `LkHeapLeOn` on `lkHeapMaskTwoZone`. -/
theorem plug_liveExprIn_mono_on_mask {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    {p : BitVec 64} {e : LkExpr}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) S)
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hp : HeapReach H0 S p) (he : LiveExprIn H0 p e) : LiveExprIn H1 p e :=
  liveExprIn_mask_iff.mp
    (liveExprIn_mono_on hle (heapClosed_reach _ _) (heapReach_mask_iff.mpr hp)
      (liveExprIn_mask_iff.mpr he))

/-- Masked monotonicity of `LiveNatIn` under `LkHeapLeOn` on `lkHeapMaskTwoZone`. -/
theorem plug_liveNatIn_mono_on_mask {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    {p : BitVec 64} {n : Nat}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) S)
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hp : HeapReach H0 S p) (hn : LiveNatIn H0 p n) : LiveNatIn H1 p n :=
  liveNatIn_mask_iff.mp
    (liveNatIn_mono_on hle (heapReach_mask_iff.mpr hp) (liveNatIn_mask_iff.mpr hn))

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 plug_natFromU64_mr128
#assert_std3 plug_litMkNat_mr128
#assert_std3 plug_exprMkLit_mr128
#assert_std3 plug_mkNatLit_mr128
#assert_std3 plug_mkApp_mr128
#assert_std3 plug_mkConstNil_mr128
#assert_std3 plug_mkAppBorrowedNat_mr128
#assert_std3 plug_mkU64Expr_mr128
#assert_std3 plug_mkProd_mr128
#assert_std3 plug_mkResOk_mr128
#assert_std3 plug_dec1_noop
#assert_std3 plug_liveNat_liveObjAt
#assert_std3 plug_liveExpr_liveObjAt
#assert_std3 plug_liveExpr_ne_and_notScalar
#assert_std3 plug_heapReach_mono_on
#assert_std3 plug_heapLeOn_trans
#assert_std3 plug_incAtN_sub
#assert_std3 plug_sub_mpzOnReach
#assert_std3 plug_inc_mpzOnReach
#assert_std3 plug_whnfCtx_det
#assert_std3 plug_whnfCtx_sameDom
#assert_std3 plug_mem_union_iff
#assert_std3 plug_mem_disj_not_both
#assert_std3 plug_mem_disj_of
#assert_std3 plug_fr_replace_env
#assert_std3 plug_lkMpzAllocClosedOn_mono_mask
#assert_std3 plug_lkDecodeDenNz_mask_iff
#assert_std3 plug_lkDecodeDenNz_mono_on_mask
#assert_std3 plug_liveExprIn_mono_on_mask
#assert_std3 plug_liveNatIn_mono_on_mask

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugOps

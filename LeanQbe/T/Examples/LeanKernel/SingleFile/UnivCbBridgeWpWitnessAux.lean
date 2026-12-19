/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Live Mode-V Witness Helpers (`UnivCbBridgeWpWitnessAux`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on all public declarations, `0` `sorry`) modular helper module
supporting Witness 4 (`sfCbWit_real_ad_check_of_bundle_inhabited` in `UnivCbBridgeWpWitness`):
- Dynamic `lkTypeCheckerMem` region builder (`witCb_dynTc_mem_ok`, `witCb_region_replace_w`),
- Unified heap metadata & `SfAssemblyHeapWf` closure (`witCbObjPayOk`, `witCb_heap_meta_any`),
- Dynamic-`tc` `SfAssemblyInvLp0Diag` builder (`witCb_mk_lp0_diag`),
- Zero-mock real compiled `lk_tc_check` proof (`witCb_hcheck_sort0`) covering all 4 post-states
  (clean/OOM `H`, OOM-frozen `Hs`, `lk_inc`'d diagnostic `H.incAtN dn 1 → H`, and cached `Sort 1`
  success `H3` with `sfCb_freshOwned_sort1` and `TcInferPostCastB`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessAux

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase (sep_cell64_replace)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcSupp rcFull lkInDeg LkHeapMpzWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcInv_inc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc (lkHeapExt_of_incAtN)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf (liveCInfoIn_tag_d)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCbBridgeWpWitnessAux leaked arch imports: {arch.toList}"

private theorem witCb_at_append_a {p b : BitVec 64} {bs1 bs2 : List UInt8}
    {P1 P2 : Mem 64 → Prop} {n1 n2 : Nat}
    (hl1 : bs1.length = n1) (hl2 : bs2.length = n2) (hfit : n1 + n2 ≤ 2 ^ 64)
    (heq : p + BitVec.ofNat 64 n1 = b) (h1 : P1 (bs1.At p)) (h2 : P2 (bs2.At b)) :
    (P1 ⋆ P2) ((bs1 ++ bs2).At p) := by
  subst heq
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have hdisj : (bs1.At p).inter (bs2.At (p + BitVec.ofNat 64 bs1.length)) = ∅ :=
    List.disjoint_At_append bs1 bs2 p hlen
  rw [List.At_append _ _ _ hlen]
  exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), rfl, hdisj, h1,
    by rw [hl1]; exact h2⟩

private theorem witCb_swap_cell64_a {a v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : (cell64 a v0 ⋆ R) m0) :
    ∃ mR m1, (cell64 a v0 ⋆ Eq mR) m0 ∧ R mR ∧ (cell64 a v1 ⋆ Eq mR) m1 ∧
      (cell64 a v1 ⋆ R) m1 := by
  obtain ⟨mc0, mR, hu0, hd0, hc0, hR⟩ := sep_iff.mp hm0
  have hd1 : ((scalarToBytes i64 v1).At a).inter mR = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro q; rw [getElem?_empty]
    cases hq : (((scalarToBytes i64 v1).At a).inter mR)[q]? with
    | none => rfl
    | some _ =>
      have hmi : q ∈ ((scalarToBytes i64 v1).At a).inter mR :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hq]; rfl)
      rw [inter_eq, mem_inter_iff] at hmi
      have hq0 : q ∈ mc0 := by
        obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ a q).mp hmi.1
        rw [hc0.symm]
        exact (mem_At_iff _ a _).mpr
          ⟨i, by simpa [scalarToBytes_length, Ty.bytes, Ty.size] using hi, rfl⟩
      have hbad : q ∈ mc0.inter mR := by rw [inter_eq, mem_inter_iff]; exact ⟨hq0, hmi.2⟩
      rw [hd0] at hbad; exact absurd hbad (by simp)
  exact ⟨mR, ((scalarToBytes i64 v1).At a).union mR, sep_iff.mpr ⟨mc0, mR, hu0, hd0, hc0, rfl⟩,
    hR, sep_iff.mpr ⟨_, mR, rfl, hd1, rfl, rfl⟩, sep_iff.mpr ⟨_, mR, rfl, hd1, rfl, hR⟩⟩

private theorem witCb_inDeg_eq_a {H1 H2 : LkHeapMap} (xs : List (BitVec 64)) (q : BitVec 64)
    (hEq : ∀ x ∈ xs, H1 x = H2 x) : lkInDeg H1 xs q = lkInDeg H2 xs q := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [lkInDeg, hEq a List.mem_cons_self,
      ih (fun x hx => hEq x (List.mem_cons_of_mem a hx))]

private theorem witCb_sep_cell64_read_recover {A P : Mem 64 → Prop} {a v : BitVec 64} {m : Mem 64}
    (hm : (A ⋆ P) m) (hCell : ∀ mA, A mA → ∃ R, (cell64 a v ⋆ R) mA) :
    ∃ mR : Mem 64, (cell64 a v ⋆ Eq mR ⋆ P) m ∧
      ∀ {Q : Mem 64 → Prop} {m' : Mem 64}, (cell64 a v ⋆ Eq mR ⋆ Q) m' → (A ⋆ Q) m' := by
  obtain ⟨mA, mP, hu, hd, hA, hP⟩ := sep_iff.mp hm
  obtain ⟨R, hR⟩ := hCell mA hA
  obtain ⟨mC, mR, huR, hdR, hC, _⟩ := sep_iff.mp hR
  refine ⟨mR, ?_, fun {Q m'} hm' => ?_⟩
  · have h0 : ((cell64 a v ⋆ Eq mR) ⋆ P) m :=
      sep_iff.mpr ⟨mA, mP, hu, hd, sep_iff.mpr ⟨mC, mR, huR, hdR, hC, rfl⟩, hP⟩
    fperm h0
  · obtain ⟨mA', mQ, hu', hd', hA', hQ⟩ :=
      sep_iff.mp (by fperm hm' : ((cell64 a v ⋆ Eq mR) ⋆ Q) m')
    obtain ⟨mC', mR', huR', _, hC', hR'⟩ := sep_iff.mp hA'
    have hEq : mA' = mA := by
      rw [← huR', ← huR, ← hC', hC, ← hR']
    exact sep_iff.mpr ⟨mA', mQ, hu', hd', hEq ▸ hA, hQ⟩

public section

theorem witCb_region_replace_w {a : BitVec 64} {n : Nat} {F P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hP : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, ⟨bs1, hl1, rfl⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨bs2, hl2, rfl⟩ := hReg
  have hd' : (bs2.At a).inter m2 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : ((bs2.At a).inter m2)[k]? with
    | none => rfl
    | some _ =>
      have hmem : k ∈ (bs2.At a).inter m2 :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff] at hmem
      have h1 : k ∈ bs1.At a := by
        obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 a k).mp hmem.1
        exact (mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩
      have hbad : k ∈ (bs1.At a).inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨h1, hmem.2⟩
      rw [hd] at hbad; exact absurd hbad (by simp)
  exact ⟨(bs2.At a).union m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hd', hP, hF⟩⟩

theorem witCb_dynTc_mem_ok (tc : BitVec 64) :
    ∃ mTc : Mem 64,
      lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 mTc ∧
      region tc 120 mTc := by
  have hArr4 : ∀ (p a b c d : BitVec 64),
      (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
        ((bytes64 [a, b, c, d]).At p) := fun p a b c d => by
    have h := array64_bytes p [a, b, c, d] (by simp)
    rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
    change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆
      (cell64 (p + 8#64 + 8#64) c ⋆ cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
    rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h
  have hI32 : ∀ (p : BitVec 64) (a b : BitVec 32),
      (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) :=
    fun p a b => by
      have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
      rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h
  have h1 := hArr4 tc sfuWitSt 1#64 0#64 0#64
  have h2 := hI32 (tc + 32#64) 1#32 0#32
  have h3 := hArr4 (tc + 40#64) 0#64 0#64 100#64 100#64
  have h4 := hI32 (tc + 72#64) 0#32 0#32
  have h5 := hArr4 (tc + 80#64) 0#64 0#64 0#64 sfuWitHooks
  have h6 : cell64 (tc + 112#64) 134217728#64 ((bytes64 [134217728#64]).At (tc + 112#64)) := by
    have h := array64_bytes (tc + 112#64) [134217728#64] (by simp)
    rw [array64_cons, array64_nil, sep_emp] at h; exact h
  have s56 := witCb_at_append_a (n1 := 32) (n2 := 8) (by simp [bytes64_length])
    (by simp [bytes64_length]) (by decide) (by rw [BitVec.add_assoc]; rfl) h5 h6
  have s456 := witCb_at_append_a (n1 := 8) (n2 := 40)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length]) (by decide)
    (by rw [BitVec.add_assoc]; rfl) h4 s56
  have s36 := witCb_at_append_a (n1 := 32) (n2 := 48) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide)
    (by rw [BitVec.add_assoc]; rfl) h3 s456
  have s26 := witCb_at_append_a (n1 := 8) (n2 := 80)
    (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 s36
  have s16 := witCb_at_append_a (n1 := 32) (n2 := 88) (by simp [bytes64_length])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) rfl h1 s26
  let bs : List UInt8 := bytes64 [sfuWitSt, 1#64, 0#64, 0#64] ++
    (bytesOf (t := i32) [1#32, 0#32] ++ (bytes64 [0#64, 0#64, 100#64, 100#64] ++
      (bytesOf (t := i32) [0#32, 0#32] ++
        (bytes64 [0#64, 0#64, 0#64, sfuWitHooks] ++ bytes64 [134217728#64]))))
  exact ⟨bs.At tc, by
      unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem
      simp only [BitVec.add_assoc] at s16 ⊢; dsimp only [bs]; fperm s16,
    ⟨bs, by simp [bs, bytes64_length, bytesOf_length, Ty.bytes, Ty.size], rfl⟩⟩

@[expose] def witCbObjPayOk (pStr pNm pSort : BitVec 64) (o : LkHeapObj) : Prop :=
  (o.hdr.tag = 7#8 ∧ o.pay = (witCbPropPiObj pSort).pay) ∨
  (o.hdr.tag = 3#8 ∧ o.pay = witCbSort0Obj.pay) ∨
  (o.hdr.tag = 1#8 ∧ o.pay = (witCbLpObj pNm).pay) ∨
  (o.hdr.tag = 1#8 ∧ o.pay = (witCbNmObj pStr).pay) ∨
  (o.hdr.tag = lkTagString ∧ o.pay = witCbStrObj.pay) ∨
  (o.hdr.tag = 1#8 ∧ o.pay = .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)) ∨
  (∃ su, o.hdr.tag = 3#8 ∧ o.pay = .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data))

theorem witCb_heap_meta_any {pStr pNm pSort : BitVec 64} {H' : LkHeapMap}
    (hOk : ∀ q o, H' q = some o → witCbObjPayOk pStr pNm pSort o)
    (hnd : LkHeapNoDanglingH H') :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    LkHeapTcWf 16 H' ∧ UnivTcWhnfDeepWpBase.LkHeapMpzWf H' ∧ LkHeapMpzBoundWf H' ∧
    SfAssemblyHeapWf H' ∧
    (∀ (Δ0 : VLCtx) (p : BitVec 64),
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty []
        (fun _ => 0) H' p Δ0.entries → Δ0.entries = [] ∧ p = 1#64) := by
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscSort1 : (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscLvl1 : (scalarToBytes i64 (LkLevel.succ .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hBadTag : ∀ {q tag objs sc}, LkTwoZoneCtor H' LkPersistMap.empty q tag objs sc →
      tag ≠ 1 → tag ≠ 3 → tag ≠ 7 → False := fun {q tag _ _} hc ht1 ht3 ht7 => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · rcases hOk q o ho with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ |
          ⟨_, h1, _⟩
      · exact ht7 (by rw [h1] at ht; simp at ht; omega)
      · exact ht3 (by rw [h1] at ht; simp at ht; omega)
      · exact ht1 (by rw [h1] at ht; simp at ht; omega)
      · exact ht1 (by rw [h1] at ht; simp at ht; omega)
      · rw [h2] at hpay; cases hpay
      · exact ht1 (by rw [h1] at ht; simp at ht; omega)
      · exact ht3 (by rw [h1] at ht; simp at ht; omega)
    · cases hp
  have hNoMpz : ∀ q o a s d ls c, H' q = some o → o.pay = .mpz a s d ls c → False :=
    fun q o _ _ _ _ _ ho hp => by
      rcases hOk q o ho with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, _, h2⟩ <;> rw [h2] at hp <;> cases hp
  have hTc : LkHeapTcWf 16 H' := by
    refine ⟨fun q o a s d ls c ho hp => False.elim (hNoMpz q o a s d ls c ho hp), hnd, ?_⟩
    have hgo : ∀ (e : LkExpr) (q : BitVec 64), LiveExprIn H' q e →
        TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ 16 ∧ LkExprEmptyMData e := by
      intro e; induction e with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
        intro _ _; exact ⟨Nat.zero_le _, trivial⟩
      | forallE _ _ _ _ ihd ihb =>
        intro _ ⟨_, dp, bp, _, _, hd, hb⟩; exact ⟨Nat.zero_le _, ⟨(ihd dp hd).2, (ihb bp hb).2⟩⟩
      | app _ _ =>
        intro _ ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | lam _ _ _ _ | proj _ _ _ =>
        intro _ ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | letE _ _ _ _ _ =>
        intro _ ⟨_, _, _, _, hc, _⟩
        exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | mdata _ _ =>
        intro _ ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
    intro q e he; exact hgo e q he
  have hLvl : ∀ q u, LiveLevelIn H' q u → u = .zero ∨ u = .succ .zero := by
    have hNoSc1 : ∀ u, LiveLevelIn H' 1#64 u → u = .zero := fun u hu => by
      cases u with
      | zero => rfl
      | succ _ | param _ | mvar _ =>
        rcases hu with ⟨_, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
      | max _ _ | imax _ _ =>
        rcases hu with ⟨_, _, ⟨_, hns, _⟩, _⟩; exact absurd hns (by decide)
    intro q u hu; cases u with
    | zero => exact Or.inl rfl
    | succ u0 =>
      rcases hu with ⟨p0, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, hu0⟩
      · rcases hOk q o ho with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
            ⟨_, h1, _⟩
        · rw [h1] at ht; simp at ht
        · rw [h1] at ht; simp at ht
        · rw [h2] at hpay; simp [witCbLpObj] at hpay
        · rw [h2] at hpay; simp [witCbNmObj] at hpay
        · rw [h2] at hpay; cases hpay
        · rw [h2] at hpay; injection hpay with hO _
          simp only [List.cons.injEq, and_true] at hO; rw [← hO] at hu0
          rw [hNoSc1 u0 hu0]; exact Or.inr rfl
        · rw [h1] at ht; simp at ht
      · cases hp
    | max _ _ =>
      rcases hu with ⟨_, _, hc, _⟩
      exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
    | imax _ _ =>
      rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
      · rcases hOk q o ho with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ |
            ⟨_, _, h2⟩ <;> first | (rw [h1] at ht; simp at ht) |
              (rw [h2] at hpay; simp [witCbSort0Obj, witCbStrObj] at hpay)
      · cases hp
    | param _ | mvar _ =>
      rcases hu with ⟨_, hc, _⟩
      exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
  have hHw : SfAssemblyHeapWf H' := by
    refine ⟨fun q u hu => by rcases hLvl q u hu with rfl | rfl <;> decide,
      fun q e he => ?_, fun q ci hci => ?_, fun q ls hls u hu => ?_⟩
    · cases e with
      | app _ _ =>
        rcases he with ⟨_, _, hc, _⟩
        exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprAppNumArgs]
    · obtain ⟨_, _, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩ := liveCInfoIn_tag_d hci
      · rcases hOk q o ho with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
            ⟨_, _, h2⟩
        · rw [h2] at hpay; cases hpay
        · rw [h2] at hpay; injection hpay with _ hsc
          have h0 := congrArg List.length hsc; rw [hscSort] at h0; cases h0
        · rw [h2] at hpay; cases hpay
        · rw [h2] at hpay; cases hpay
        · rw [h2] at hpay; cases hpay
        · rw [h2] at hpay; injection hpay with _ hsc
          have h0 := congrArg List.length hsc; rw [hscLvl1] at h0; cases h0
        · rw [h2] at hpay; injection hpay with _ hsc
          have h0 := congrArg List.length hsc; rw [hscSort1] at h0; cases h0
      · cases hp
    · induction ls generalizing q with
      | nil => cases hu
      | cons a rest ih =>
        rcases hls with ⟨hd, tl, _, ha, htl⟩
        rcases List.mem_cons.mp hu with huEq | hrest
        · rw [huEq]; rcases hLvl hd a ha with rfl | rfl <;> decide
        · exact ih tl htl hrest
  have hNoNil : ∀ (Δ0 : VLCtx) (p : BitVec 64),
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
        lkEnvEmpty [] (fun _ => 0) H' p Δ0.entries → Δ0.entries = [] ∧ p = 1#64 := by
    intro Δ0 p hch
    cases he : Δ0.entries with
    | nil => rw [he] at hch; exact ⟨rfl, hch⟩
    | cons entry _ =>
      rw [he] at hch; rcases entry with ⟨_, decl⟩
      cases decl with
      | vlam _ =>
        rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
        exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
      | vlet _ _ =>
        rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
        exact False.elim (hBadTag hc (by decide) (by decide) (by decide))
  exact ⟨hTc, fun q o a s d ls c ho hp => False.elim (hNoMpz q o a s d ls c ho hp),
    fun q o a s d ls c ho hp => False.elim (hNoMpz q o a s d ls c ho hp), hHw, hNoNil⟩

theorem witCb_tcInferPost_sort0 {H' : LkHeapMap} {tOk : BitVec 64} {Δ : VLCtx}
    (hLiveT : LiveExprIn H' tOk (.sort (.succ .zero))) :
    TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False)
      lkEnvEmpty [] (fun _ => 0) H' Δ (.sort .zero) tOk :=
  ⟨.sort (.succ .zero), .sort .zero, .sort (.succ .zero), .succ (.succ .zero),
    hLiveT, rfl,
    ⟨fun _ _ h1 h2 => by cases h1; cases h2; exact .sort, trivial⟩,
    .sort rfl (by decide), .sort rfl, .sort rfl,
    .sortDF (by simp [VLevel.WF]) (by simp [VLevel.WF]) (fun _ => rfl) (by decide),
    by decide,
    .sortDF (by simp [VLevel.WF]) (by simp [VLevel.WF]) (fun _ => rfl) (by decide)⟩

theorem witCb_mk_lp0_diag
    {pStr pNm pLp pSort pMapBuf pIoBuf pPsetBuf tc : BitVec 64} {cap k : Nat}
    {H' H_cl : LkHeapMap} {cs : SfTcCaches} {R_ext : BitVec 64 → Nat}
    {fl : BitVec 64} {err : BitVec 32} {dn : BitVec 64} {F_base : Mem 64 → Prop} {mE : Mem 64}
    (htc8 : tc + 8#64 ≠ 0#64)
    (hCs0Tc : (witCbInitCaches pMapBuf pIoBuf pPsetBuf).bufLive tc = none)
    (hcsBuf : cs.bufLive = (witCbInitCaches pMapBuf pIoBuf pPsetBuf).bufLive)
    (hfl : fl.toNat ≤ k)
    (hwf : LkHeapWf H') (hnd : LkHeapNoDanglingH H')
    (hOk : ∀ q o, H' q = some o → witCbObjPayOk pStr pNm pSort o)
    (hcs0 : ∀ q o, H' q = some o → LkObjCsSzWf o)
    (hrc : LkRcInv H' (fun p => (sfTcCachesMapRc cs p + 0 + rcUnit pNm p) +
      rcFull (rcUnit pLp) R_ext p))
    (hRlive : ∀ p, rcSupp (fun q => (sfTcCachesMapRc cs q + 0 + rcUnit pNm q) +
      rcFull (rcUnit pLp) R_ext q) p → LkLiveObjAtH H' p)
    (hCsWf : SfUnifiedCachesWf (fun k => k ≤ 8) VBudget.top VEnv.empty
      (fun _ _ _ _ _ _ => False) lkEnvEmpty [] (fun _ => 0) (fun _ => none) H' (fun _ => 0) cs)
    (hLiveNm : LiveNameIn H' pNm (.str .anonymous [117]))
    (hSafe : SfDiagDropSafe H' H_cl 0#64 0#64 dn)
    (hmE : (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty
         ((allocMapUnion (witCbInitCaches pMapBuf pIoBuf pPsetBuf).bufLive AllocMap.empty).insert
           tc cap) ⋆
       lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 fl
         err 0#32 0#64 0#64 dn sfuWitHooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆
       cell (t := i32) sfCbWitErr 0#32 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H' (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ F_base) mE) :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) :=
      { base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                  envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32, natMax := 134217728#64,
                  M := 16, tc8Ne := htc8, rtNe := by decide },
        R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
    let Fr : SfAssemblyFrame :=
      ⟨⟨AllocMap.empty.insert tc cap,
        region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
        (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩,
       none⟩
    SfAssemblyInvLp0Diag cfg sfMissCodeSpecEnv H' H_cl Fr .empty [] k mE := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
      (fun _ => 0) (fun _ => True) :=
    { base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32, natMax := 134217728#64,
                M := 16, tc8Ne := htc8, rtNe := by decide },
      R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
  let Fr : SfAssemblyFrame :=
    ⟨⟨AllocMap.empty.insert tc cap,
      region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
      (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩,
     none⟩
  obtain ⟨hTc, hMpz, hMpzB, hHw, hNoNil⟩ := witCb_heap_meta_any hOk hnd
  have hBufEq : allocMapUnion cs.bufLive Fr.tcFr.allocs =
      (allocMapUnion (witCbInitCaches pMapBuf pIoBuf pPsetBuf).bufLive AllocMap.empty).insert
        tc cap := by
    funext q; dsimp only [Fr]; simp only [hcsBuf, allocMapUnion, AllocMap.insert, AllocMap.empty]
    by_cases hq : q = tc
    · subst q; simp [hCs0Tc]
    · simp [hq]
  have hDisj : ∀ p, cs.bufLive p = none ∨ Fr.tcFr.allocs p = none := fun p => by
    dsimp only [Fr]; by_cases hp : p = tc
    · subst hp; exact Or.inl (hcsBuf ▸ hCs0Tc)
    · exact Or.inr (by simp [AllocMap.insert, AllocMap.empty, hp])
  have hNoNilCompat : ∀ (Δ0 : VLCtx) (p : BitVec 64),
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
        H' p Δ0.entries → SfCtxCompatCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        [] (fun _ => 0) (fun _ => none) Δ0 := by
    intro Δ0 p hch; rcases Δ0 with ⟨es⟩
    have ⟨h0, _⟩ := hNoNil ⟨es⟩ p hch; dsimp only at h0; subst h0; exact sfCtxCompatCastB_empty
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSound := sfUnifiedModeVAccelSound_miss_witness cfg hHooksNe
  let RnoLp : Mem 64 → Prop :=
    LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    cell64 tc sfuWitSt ⋆ lkLocalCtxMem (tc + 8#64) 1#64 0#64 0#64 ⋆
    cell (t := i32) (tc + 32#64) 1#32 ⋆ cell (t := i32) (tc + 36#64) 0#32 ⋆
    cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆ cell64 (tc + 64#64) fl ⋆
    lkKernelDiagMem (tc + 72#64) err 0#32 0#64 0#64 dn ⋆
    cell64 (tc + 104#64) sfuWitHooks ⋆ cell64 (tc + 112#64) 134217728#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
    cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkEnvLiveMemVerCov H' (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
    SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ Fr.tcFr.mem
  have hmE_hk : (cell64 (tc + 40#64) 0#64 ⋆ RnoLp) mE := by
    have h1 := sep_mono (P' := SfUnifiedHooksMem cfg sfMissCodeSpecEnv)
      (fun _ hx => Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hx, hSound⟩)
      (by fperm hmE : (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) mE)
    dsimp only [RnoLp, Fr]; rw [hBufEq]; unfold lkTypeCheckerMem at h1; fperm h1
  have hDiagE : ∃ Rd,
      (cell64 (tc + 80#64) 0#64 ⋆ cell64 (tc + 88#64) 0#64 ⋆ cell64 (tc + 96#64) dn ⋆ Rd) mE := by
    unfold lkTypeCheckerMem lkKernelDiagMem at hmE
    simp only [BitVec.add_assoc] at hmE ⊢; exact ⟨_, by fperm hmE⟩
  obtain ⟨Rd, hRd⟩ := hDiagE
  refine ⟨⟨1#64, RnoLp, hmE_hk, fun m' hm' => ?_⟩, 0#64, 0#64, dn, Rd, hRd, hSafe⟩
  refine sfAssemblyInvH_of_body
    ⟨⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, fl, err, 0#32, 0#64, 0#64, dn⟩,
     cs, fun _ => 0, pNm, 0#64, .str .anonymous [117], hDisj, hwf, hnd, hTc, hMpz, hMpzB, hcs0,
     hrc, hRlive, hCsWf, hfl, sfCtxCompatCastB_empty, trivial, rfl, hNoNilCompat,
     fun Δ0 p1 p2 h1 h2 => (hNoNil Δ0 p1 h1).2.trans (hNoNil Δ0 p2 h2).2.symm, rfl, hLiveNm,
     by dsimp only [cfg, RnoLp] at hm' ⊢; unfold lkTypeCheckerMem; fperm hm'⟩
    hHw (fun _ h => by cases h)

private theorem witCb_hcheck_sort0_err
    {pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf tc dn : BitVec 64} {cap k : Nat}
    {errC : BitVec 32} {H H' : LkHeapMap} {F_base : Mem 64 → Prop} {mE : Mem 64}
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hwfH : LkHeapWf H) (htcH : LkHeapTcWf 16 H)
    (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hOkH : ∀ q o, H q = some o → witCbObjPayOk pStr pNm pSort o)
    (hrcH : LkRcInv H (fun p => (sfTcCachesMapRc (witCbInitCaches pMapBuf pIoBuf pPsetBuf) p + 0 +
      rcUnit pNm p) + rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) p))
    (hRliveH : ∀ p, rcSupp (fun q => (sfTcCachesMapRc (witCbInitCaches pMapBuf pIoBuf pPsetBuf) q +
      0 + rcUnit pNm q) + rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) q) p → LkLiveObjAtH H p)
    (hLiveNmH : LiveNameIn H pNm (.str .anonymous [117]))
    (hCs0Tc : (witCbInitCaches pMapBuf pIoBuf pPsetBuf).bufLive tc = none)
    (htc8 : tc + 8#64 ≠ 0#64) (h99LeK : (100#64 - 1#64 : BitVec 64).toNat ≤ k)
    (hdn : (((dn = 0#64 ∨ isTaggedScalar dn = true) ∧
      (H' = H ∨ ∃ su capS, su ≠ 0#64 ∧ isTaggedScalar su = false ∧ H su = none ∧
        let oS : LkHeapObj :=
          ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
        LkObjCsSzWf oS ∧ H' = H.insert su { oS with hdr := { oS.hdr with rc := lkRcStuckSt } })) ∨
      (∃ oU, H dn = some oU ∧ H' = H.incAtN dn 1 ∧ 0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100)))
    (hmE : (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty
         ((allocMapUnion (witCbInitCaches pMapBuf pIoBuf pPsetBuf).bufLive AllocMap.empty).insert
           tc cap) ⋆
       lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 (100#64 - 1#64)
         errC 0#32 0#64 0#64 dn sfuWitHooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ F_base) mE) :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) :=
      { base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                  envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                  natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
        R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
    let Fr : SfAssemblyFrame :=
      ⟨⟨AllocMap.empty.insert tc cap,
        region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
        (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩, none⟩
    ∃ H_cl, BorrowStepH (fun p => p = pSort ∨ p = 1#64) H H_cl ∧
      SfAssemblyInvLp0Diag cfg sfMissCodeSpecEnv H' H_cl Fr .empty [] k mE := by
  let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
  have hRenvLive : ∀ p, rcSupp (rcUnit pLp) p → LkLiveObjAtH H p := fun p hp =>
    hRliveH p (by unfold rcSupp at hp ⊢; simp only [rcFull] at *; omega)
  rcases hdn with ⟨hScDn, hEqH | ⟨su, capS, hsu0, hsuNs, hHsuN, hCsS, hEqHs⟩⟩ |
      ⟨oU, hHdn, hEqD, hrcPos, hrcLt⟩
  · subst H'
    exact ⟨H, borrowStepH_of_heapExt (LkHeapExt.refl H),
      witCb_mk_lp0_diag htc8 hCs0Tc rfl h99LeK hwfH htcH.2.1 hOkH hcs0H hrcH hRliveH
        (witCb_initCaches_wf hM0 hI0 hQ0) hLiveNmH
        (sfDiagDropSafe_of_zero_or_scalar (Or.inl rfl) (Or.inl rfl) hScDn) hmE⟩
  · subst H'
    let oS : LkHeapObj :=
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
    let oSf : LkHeapObj := { oS with hdr := { oS.hdr with rc := lkRcStuckSt } }
    let Hs := H.insert su oSf
    have hExtS : LkHeapExt H Hs := lkHeapExt_of_alloc hHsuN
    have hEnvS := sep_mono (fun _ => lkEnvLiveMemVerCov_mono_on htcH.2.1 hRenvLive hExtS.1.to_on)
      (by fperm hmE)
    have hwfS : LkHeapWf Hs := fun q o hq => by
      by_cases hqs : q = su
      · subst q; exact ⟨hsu0, hsuNs⟩
      · simp only [Hs, LkHeapMap.insert, hqs, ↓reduceIte] at hq; exact hwfH q o hq
    have hndS : LkHeapNoDanglingH Hs := fun q o hq c hc => by
      by_cases hqs : q = su
      · subst q; simp only [Hs, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; simp only [oSf, oS, LkObjPayload.children, List.mem_singleton] at hc
        subst hc; exact Or.inr (Or.inl (by decide))
      · simp only [Hs, LkHeapMap.insert, hqs, ↓reduceIte] at hq
        exact lkLiveObjAtH_mono_on (S := fun _ => True) hExtS.1.to_on trivial (htcH.2.1 q o hq c hc)
    have hOkS : ∀ q o, Hs q = some o → witCbObjPayOk pStr pNm pSort o := fun q o hq => by
      by_cases hqs : q = su
      · subst q; simp only [Hs, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · simp only [Hs, LkHeapMap.insert, hqs, ↓reduceIte] at hq; exact hOkH q o hq
    have hcs0S : ∀ q o, Hs q = some o → LkObjCsSzWf o := fun q o hq => by
      by_cases hqs : q = su
      · subst q; simp only [Hs, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; intro objs sc hp; exact hCsS objs sc hp
      · simp only [Hs, LkHeapMap.insert, hqs, ↓reduceIte] at hq; exact hcs0H q o hq
    have hrcS : LkRcInv Hs (fun p => (sfTcCachesMapRc cs0 p + 0 + rcUnit pNm p) +
        rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) p) := by
      obtain ⟨addrs, hndA, hdomA, hacc⟩ := hrcH
      have hsuNm : su ∉ addrs := fun h => by
        obtain ⟨o, ho⟩ := (hdomA su).mpr h; rw [hHsuN] at ho; cases ho
      refine ⟨su :: addrs, List.nodup_cons.mpr ⟨hsuNm, hndA⟩, fun q => ?_, fun q o hq => ?_⟩
      · by_cases hqs : q = su
        · subst q; simp [Hs, LkHeapMap.insert]
        · simp only [Hs, LkHeapMap.insert, hqs, ↓reduceIte, List.mem_cons, false_or]; exact hdomA q
      · by_cases hqs : q = su
        · subst q; simp only [Hs, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; exact Or.inl rfl
        · simp only [Hs, LkHeapMap.insert, hqs, ↓reduceIte] at hq
          have hqNe1 : q ≠ 1#64 := fun h => by have hns := (hwfH q o hq).2; rw [h] at hns; cases hns
          have hind : lkInDeg Hs (su :: addrs) q = lkInDeg H addrs q := by
            simp only [lkInDeg, Hs, LkHeapMap.insert, ↓reduceIte, oSf, oS, LkObjPayload.children,
              List.count_cons, List.count_nil, beq_eq_false_iff_ne.mpr hqNe1.symm,
              Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact witCb_inDeg_eq_a addrs q fun x hx => by
              simp [LkHeapMap.insert, show x ≠ su from fun h => hsuNm (h ▸ hx)]
          rw [hind]; exact hacc q o hq
    have hRliveS := fun p hp =>
      lkLiveObjAtH_mono_on (S := fun _ => True) hExtS.1.to_on trivial (hRliveH p hp)
    exact ⟨Hs, borrowStepH_of_heapExt hExtS,
      witCb_mk_lp0_diag htc8 hCs0Tc rfl h99LeK hwfS hndS hOkS hcs0S hrcS hRliveS
        (witCb_initCaches_wf hM0 hI0 hQ0)
        (liveNameIn_mono_on (S := fun _ => True) hExtS.1.to_on (heapClosed_true H) trivial hLiveNmH)
        (sfDiagDropSafe_of_zero_or_scalar (Or.inl rfl) (Or.inl rfl) hScDn) (by fperm hEnvS)⟩
  · subst H'
    have hExtD : LkHeapExt H (H.incAtN dn 1) := lkHeapExt_of_incAtN H dn
    have hIncEq : H.incAtN dn 1 = H.insert dn { oU with hdr := lkIncRcN oU.hdr 1 } := by
      unfold LkHeapMap.incAtN; rw [hHdn]
    have hEnvD := sep_mono (fun _ => lkEnvLiveMemVerCov_mono_on htcH.2.1 hRenvLive hExtD.1.to_on)
      (by fperm hmE)
    have hwfD : LkHeapWf (H.incAtN dn 1) := fun q o hq => by
      rw [hIncEq] at hq; by_cases hqd : q = dn
      · subst q; exact hwfH dn oU hHdn
      · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq; exact hwfH q o hq
    have hndD : LkHeapNoDanglingH (H.incAtN dn 1) := fun q o hq c hc => by
      rw [hIncEq] at hq; by_cases hqd : q = dn
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact lkLiveObjAtH_mono_on (S := fun _ => True) hExtD.1.to_on trivial
          (htcH.2.1 dn oU hHdn c hc)
      · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq
        exact lkLiveObjAtH_mono_on (S := fun _ => True) hExtD.1.to_on trivial (htcH.2.1 q o hq c hc)
    have hOkD : ∀ q o, (H.incAtN dn 1) q = some o → witCbObjPayOk pStr pNm pSort o :=
      fun q o hq => by
      rw [hIncEq] at hq; by_cases hqd : q = dn
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        have htEq : (lkIncRcN oU.hdr 1).tag = oU.hdr.tag := by
          unfold lkIncRcN; split; · rfl
          split; · split <;> rfl
          split; · rfl
          split <;> rfl
        have hok := hOkH dn oU hHdn; dsimp only [witCbObjPayOk] at hok ⊢; rw [htEq]; exact hok
      · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq; exact hOkH q o hq
    have hcs0D : ∀ q o, (H.incAtN dn 1) q = some o → LkObjCsSzWf o := fun q o hq => by
      rw [hIncEq] at hq; by_cases hqd : q = dn
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        have hcsEq : (lkIncRcN oU.hdr 1).csSz = oU.hdr.csSz := by
          unfold lkIncRcN; split; · rfl
          split; · split <;> rfl
          split; · rfl
          split <;> rfl
        intro objs sc hp; have h0 := hcs0H dn oU hHdn objs sc hp; dsimp only; rw [hcsEq]; exact h0
      · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq; exact hcs0H q o hq
    have hrcD : LkRcInv (H.incAtN dn 1) (fun p => (sfTcCachesMapRc cs0 p + 0 + rcUnit pNm p) +
        rcFull (rcUnit pLp) (rcAdd1 (rcAdd1 (rcUnit pPi) pSort) dn) p) := by
      have hEq : (fun p => (sfTcCachesMapRc cs0 p + 0 + rcUnit pNm p) +
            rcFull (rcUnit pLp) (rcAdd1 (rcAdd1 (rcUnit pPi) pSort) dn) p) =
          rcAdd1 (fun p => (sfTcCachesMapRc cs0 p + 0 + rcUnit pNm p) +
            rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) p) dn := by
        funext p; simp only [rcAdd1, rcFull]; omega
      rw [hEq]; exact lkRcInv_inc hrcH dn
    have hRliveD : ∀ p, rcSupp (fun q => (sfTcCachesMapRc cs0 q + 0 + rcUnit pNm q) +
        rcFull (rcUnit pLp) (rcAdd1 (rcAdd1 (rcUnit pPi) pSort) dn) q) p →
        LkLiveObjAtH (H.incAtN dn 1) p := by
      intro p hp; by_cases hpd : p = dn
      · subst p
        exact Or.inr (Or.inr ⟨{ oU with hdr := lkIncRcN oU.hdr 1 },
          by rw [hIncEq]; simp [LkHeapMap.insert]⟩)
      · unfold rcSupp at hp; simp only [rcFull, rcAdd1, ite_eq_right hpd, Nat.add_zero] at hp
        exact lkLiveObjAtH_mono_on (S := fun _ => True) hExtD.1.to_on trivial (hRliveH p hp)
    have hSafeD : SfDiagDropSafe (H.incAtN dn 1) H 0#64 0#64 dn := by
      have hrcNe0 : oU.hdr.rc ≠ 0#32 := fun h => by
        have := congrArg BitVec.toNat h; simp at this; omega
      have hIncH : lkIncRcN oU.hdr 1 =
          { oU.hdr with rc := BitVec.ofNat 32 (oU.hdr.rc.toNat + 1) } := by
        unfold lkIncRcN
        rw [ite_eq_right (by simp [hrcNe0]), ite_eq_left (by omega), ite_eq_left (by omega)]
      have hIncNat : (lkIncRcN oU.hdr 1).rc.toNat = oU.hdr.rc.toNat + 1 := by
        rw [hIncH]; simp only [BitVec.toNat_ofNat]; omega
      have hNotLast : lkRcIsLastRef (lkIncRcN oU.hdr 1).rc = false := by
        unfold lkRcIsLastRef; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := congrArg BitVec.toNat h; rw [hIncNat] at this; simp at this; omega
        · have := congrArg BitVec.toNat h; rw [hIncNat] at this
          have hMt : lkRcLastMt.toNat = 0xFFFFFFFF := by decide
          omega
      have hDecId : lkDecRc1 (lkIncRcN oU.hdr 1) = oU.hdr := by
        have hrcEq : (lkDecRc1 (lkIncRcN oU.hdr 1)).rc = oU.hdr.rc := by
          unfold lkDecRc1
          have hc1 : 1 < (lkIncRcN oU.hdr 1).rc.toNat ∧ (lkIncRcN oU.hdr 1).rc.toNat < 2 ^ 31 := by
            rw [hIncNat]; omega
          rw [ite_eq_left hc1]; dsimp only
          apply BitVec.eq_of_toNat_eq
          have hsub : ((lkIncRcN oU.hdr 1).rc - 1#32).toNat = (lkIncRcN oU.hdr 1).rc.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hIncNat]; simp))]; rfl
          rw [hsub, hIncNat]; omega
        have hDecF : lkDecRc1 (lkIncRcN oU.hdr 1) =
            { oU.hdr with rc := (lkDecRc1 (lkIncRcN oU.hdr 1)).rc } := by
          rw [hIncH]; unfold lkDecRc1
          have hc1 : 1 < (BitVec.ofNat 32 (oU.hdr.rc.toNat + 1)).toNat ∧
              (BitVec.ofNat 32 (oU.hdr.rc.toNat + 1)).toNat < 2 ^ 31 := by
            simp only [BitVec.toNat_ofNat]; omega
          rw [ite_eq_left hc1]
        rw [hDecF, hrcEq]
      have hBack : (H.incAtN dn 1).insert dn
          { oU with hdr := lkDecRc1 (lkIncRcN oU.hdr 1) } = H := by
        funext q; rw [hDecId, hIncEq]; by_cases hqd : q = dn
        · subst q; simp [LkHeapMap.insert, hHdn]
        · simp [LkHeapMap.insert, hqd]
      refine .scalar (Or.inl rfl) (.scalar (Or.inl rfl)
        (.nonLast (obj := { oU with hdr := lkIncRcN oU.hdr 1 })
          (by rw [hIncEq]; simp [LkHeapMap.insert]) hNotLast ?_))
      rw [hBack]; exact .nil
    exact ⟨H, borrowStepH_of_heapExt (LkHeapExt.refl H),
      witCb_mk_lp0_diag htc8 hCs0Tc rfl h99LeK hwfD hndD hOkD hcs0D hrcD hRliveD
        (witCb_initCaches_wf hM0 hI0 hQ0)
        (liveNameIn_mono_on (S := fun _ => True) hExtD.1.to_on (heapClosed_true H) trivial hLiveNmH)
        hSafeD (by fperm hEnvD)⟩

private theorem witCb_hcheck_sort0_ok
    {pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf tc su tOk : BitVec 64}
    {cap k capS capT dst : Nat} {esM' : List LkExprMapEntryVal}
    {H : LkHeapMap} {F_base : Mem 64 → Prop} {mE : Mem 64}
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false)
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hH_pSort : H pSort = some witCbSort0Obj) (hwfH : LkHeapWf H) (htcH : LkHeapTcWf 16 H)
    (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hOkH : ∀ q o, H q = some o → witCbObjPayOk pStr pNm pSort o)
    (hrcH : LkRcInv H (fun p => (sfTcCachesMapRc (witCbInitCaches pMapBuf pIoBuf pPsetBuf) p + 0 +
      rcUnit pNm p) + rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) p))
    (hRliveH : ∀ p, rcSupp (fun q => (sfTcCachesMapRc (witCbInitCaches pMapBuf pIoBuf pPsetBuf) q +
      0 + rcUnit pNm q) + rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) q) p → LkLiveObjAtH H p)
    (hLiveNmH : LiveNameIn H pNm (.str .anonymous [117]))
    (hCs0Tc : (witCbInitCaches pMapBuf pIoBuf pPsetBuf).bufLive tc = none)
    (htc8 : tc + 8#64 ≠ 0#64) (h99LeK : (100#64 - 1#64 : BitVec 64).toNat ≤ k)
    (hsu0 : su ≠ 0#64) (hsuNs : isTaggedScalar su = false)
    (hsuNe1 : su ≠ 1#64) (hHsuN : H su = none)
    (ht0 : tOk ≠ 0#64) (htNs : isTaggedScalar tOk = false) (htNeSu : tOk ≠ su) (hHtN : H tOk = none)
    (hCsS : LkObjCsSzWf ⟨lkMkCtorHdr 1 1 8, capS,
      .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩)
    (hCsT : LkObjCsSzWf ⟨lkMkCtorHdr 3 1 8, capT,
      .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩)
    (hdst : dst < 4)
    (hesEq : esM' = (List.replicate 4 LkExprMapEntryVal.empty).set dst
      ⟨pSort, tOk, lkDataHash (LkExpr.sort .zero).data, 1#32⟩)
    (hmE :
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      let oT : LkHeapObj :=
        ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
      let H3 := (((H.insert su oS).insert tOk oT).incAtN pSort 1).incAtN tOk 1
      let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
      let cs1 : SfTcCaches := { cs0 with mInfer := { cs0.mInfer with len := 1#64, es := esM' } }
      (LkTwoZoneExtInv sfuWitRt H3 LkPersistMap.empty
         ((allocMapUnion cs0.bufLive AllocMap.empty).insert tc cap) ⋆
       lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 (100#64 - 1#64)
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       cs1.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ F_base) mE) :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) :=
      { base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                  envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                  natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
        R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
    let Fr : SfAssemblyFrame :=
      ⟨⟨AllocMap.empty.insert tc cap,
        region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
        (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩, none⟩
    ∃ H' H_cl, BorrowStepH (fun p => p = pSort ∨ p = 1#64) H H_cl ∧
      SfAssemblyInvLp0Diag cfg sfMissCodeSpecEnv H' H_cl Fr .empty [] k mE ∧
      (tOk ≠ 0#64 → FreshOwnedH H H_cl (fun p => p = pSort ∨ p = 1#64) tOk ∧
        TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty []
          (fun _ => 0) H_cl .empty (.sort .zero) tOk) := by
  let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
  let oS : LkHeapObj :=
    ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
  let oT : LkHeapObj :=
    ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
  let H2 := (H.insert su oS).insert tOk oT
  let H_pre := H2.incAtN pSort 1
  let H3 := H_pre.incAtN tOk 1
  let cs1 : SfTcCaches := { cs0 with mInfer := { cs0.mInfer with len := 1#64, es := esM' } }
  have hsuNeS : su ≠ pSort := fun h => by rw [h, hH_pSort] at hHsuN; cases hHsuN
  have htNeS : tOk ≠ pSort := fun h => by rw [h, hH_pSort] at hHtN; cases hHtN
  have hIncEq : ∀ (M : LkHeapMap) (p : BitVec 64) (o : LkHeapObj), M p = some o →
      M.incAtN p 1 = M.insert p { o with hdr := lkIncRcN o.hdr 1 } := fun M p o h => by
    unfold LkHeapMap.incAtN; rw [h]
  have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
  have hH2su : H2 su = some oS := by simp [H2, LkHeapMap.insert, Ne.symm htNeSu]
  have hH2s : H2 pSort = some witCbSort0Obj := by
    simp [H2, LkHeapMap.insert, Ne.symm hsuNeS, Ne.symm htNeS, hH_pSort]
  have hPreT : H_pre tOk = some oT := by
    dsimp only [H_pre]; rw [hIncEq H2 pSort witCbSort0Obj hH2s]
    simp [LkHeapMap.insert, htNeS, hH2t]
  have hH3t : H3 tOk = some { oT with hdr := lkIncRcN oT.hdr 1 } := by
    dsimp only [H3]; rw [hIncEq H_pre tOk oT hPreT]; simp [LkHeapMap.insert]
  have hH3su : H3 su = some oS := by
    dsimp only [H3]; rw [hIncEq H_pre tOk oT hPreT]
    simp only [LkHeapMap.insert, Ne.symm htNeSu, ↓reduceIte]
    dsimp only [H_pre]; rw [hIncEq H2 pSort witCbSort0Obj hH2s]
    simp only [LkHeapMap.insert, hsuNeS, ↓reduceIte, hH2su]
  have hExt3 : LkHeapExt H H3 :=
    (lkHeapExt_of_alloc hHsuN).trans
      ((lkHeapExt_of_alloc (by simp [LkHeapMap.insert, htNeSu, hHtN])).trans
        ((lkHeapExt_of_incAtN H2 pSort).trans (lkHeapExt_of_incAtN H_pre tOk)))
  have hFresh := sfCb_freshOwned_sort1 (capS := capS) (capT := capT)
    hH_pSort rfl hE0 hEns hHsuN hHtN htNeSu hsuNs htNs
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hE0, hEns, Or.inl ⟨witCbSort0Obj, hH_pSort, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLiveT : LiveExprIn H3 tOk (.sort (.succ .zero)) :=
    ⟨su, ⟨ht0, htNs, Or.inl ⟨_, hH3t, rfl, rfl, rfl⟩⟩,
      ⟨1#64, ⟨hsu0, hsuNs, Or.inl ⟨oS, hH3su, rfl, rfl, rfl⟩⟩, rfl⟩,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hRenvLive : ∀ p, rcSupp (rcUnit pLp) p → LkLiveObjAtH H p := fun p hp =>
    hRliveH p (by unfold rcSupp at hp ⊢; simp only [rcFull] at *; omega)
  have hmE3 := sep_mono (fun _ => lkEnvLiveMemVerCov_mono_on htcH.2.1 hRenvLive hExt3.1.to_on)
    (by dsimp only at hmE; fperm hmE)
  have hH3Cases : ∀ q o, H3 q = some o →
      (q = tOk ∧ o = { oT with hdr := lkIncRcN oT.hdr 1 }) ∨
      (q = pSort ∧ o = { witCbSort0Obj with hdr := lkIncRcN witCbSort0Obj.hdr 1 }) ∨
      (q = su ∧ o = oS) ∨ (q ≠ tOk ∧ q ≠ pSort ∧ q ≠ su ∧ H q = some o) := fun q o hq => by
    dsimp only [H3] at hq; rw [hIncEq H_pre tOk oT hPreT] at hq
    by_cases h1 : q = tOk
    · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      exact Or.inl ⟨rfl, hq.symm⟩
    simp only [LkHeapMap.insert, h1, ↓reduceIte] at hq
    dsimp only [H_pre] at hq; rw [hIncEq H2 pSort witCbSort0Obj hH2s] at hq
    by_cases h2 : q = pSort
    · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      exact Or.inr (Or.inl ⟨rfl, hq.symm⟩)
    simp only [LkHeapMap.insert, h2, ↓reduceIte] at hq
    by_cases h3 : q = su
    · subst q; rw [hH2su] at hq; injection hq with e; exact Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩))
    simp only [H2, LkHeapMap.insert, h1, h3, ↓reduceIte] at hq
    exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hq⟩))
  have hwf3 : LkHeapWf H3 := fun q o hq => by
    rcases hH3Cases q o hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, h0⟩
    · exact ⟨ht0, htNs⟩
    · exact ⟨hE0, hEns⟩
    · exact ⟨hsu0, hsuNs⟩
    · exact hwfH q o h0
  have hnd3 : LkHeapNoDanglingH H3 := fun q o hq c hc => by
    rcases hH3Cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, h0⟩
    · simp only [oT, LkObjPayload.children, List.mem_singleton] at hc; subst hc
      exact Or.inr (Or.inr ⟨_, hH3su⟩)
    · simp only [witCbSort0Obj, LkObjPayload.children, List.mem_singleton] at hc; subst hc
      exact Or.inr (Or.inl (by decide))
    · simp only [oS, LkObjPayload.children, List.mem_singleton] at hc; subst hc
      exact Or.inr (Or.inl (by decide))
    · exact lkLiveObjAtH_mono_on (S := fun _ => True) hExt3.1.to_on trivial (htcH.2.1 q o h0 c hc)
  have hOk3 : ∀ q o, H3 q = some o → witCbObjPayOk pStr pNm pSort o := fun q o hq => by
    rcases hH3Cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, h0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨su, show (lkIncRcN (lkMkCtorHdr 3 1 8) 1).tag = 3#8 by decide, rfl⟩)))))
    · exact Or.inr (Or.inl ⟨by decide, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact hOkH q o h0
  have hcs03 : ∀ q o, H3 q = some o → LkObjCsSzWf o := fun q o hq => by
    rcases hH3Cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, h0⟩
    · intro objs sc hp; exact hCsT objs sc hp
    · intro objs sc hp; exact hcs0H pSort witCbSort0Obj hH_pSort objs sc hp
    · exact hCsS
    · exact hcs0H q o h0
  have hrc3 : LkRcInv H3 (fun p => (sfTcCachesMapRc cs1 p + 0 + rcUnit pNm p) +
      rcFull (rcUnit pLp) (rcAdd1 (rcAdd1 (rcUnit pPi) pSort) tOk) p) := by
    let R0 : BitVec 64 → Nat := fun p => (sfTcCachesMapRc cs0 p + 0 + rcUnit pNm p) +
      rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) p
    have hrc2 : LkRcInv H2 (rcAdd1 R0 tOk) := by
      obtain ⟨addrs, hndA, hdomA, hacc⟩ := hrcH
      have hsuNm : su ∉ addrs := fun h => by
        obtain ⟨o, ho⟩ := (hdomA su).mpr h; rw [hHsuN] at ho; cases ho
      have htNm : tOk ∉ addrs := fun h => by
        obtain ⟨o, ho⟩ := (hdomA tOk).mpr h; rw [hHtN] at ho; cases ho
      have hR0z : ∀ p, H p = none → p ≠ 0#64 → isTaggedScalar p = false → R0 p = 0 :=
        fun p hp h0 hns => by
          by_cases hz : R0 p = 0; · exact hz
          exfalso; rcases hRliveH p (Nat.pos_of_ne_zero hz) with h | h | ⟨_, ho⟩
          · exact h0 h
          · rw [hns] at h; cases h
          · rw [hp] at ho; cases ho
      have hInd0 : ∀ q, H q = none → q ≠ 0#64 → isTaggedScalar q = false →
          lkInDeg H addrs q = 0 := fun q hq h0 hns => by
        have hgo : ∀ xs, (∀ x ∈ xs, ∃ o, H x = some o) → lkInDeg H xs q = 0 := fun xs hxs => by
          induction xs with
          | nil => rfl
          | cons a tl ih =>
            obtain ⟨oa, hoa⟩ := hxs a List.mem_cons_self
            have hcnt : oa.pay.children.count q = 0 := List.count_eq_zero.mpr fun hm => by
              rcases htcH.2.1 a oa hoa q hm with rfl | hsc | ⟨_, ho⟩
              · exact h0 rfl
              · rw [hns] at hsc; cases hsc
              · rw [hq] at ho; cases ho
            simp only [lkInDeg, hoa, hcnt, Nat.zero_add]
            exact ih fun x hx => hxs x (List.mem_cons_of_mem a hx)
        exact hgo addrs fun x hx => (hdomA x).mpr hx
      refine ⟨tOk :: su :: addrs,
        List.nodup_cons.mpr ⟨by simp [htNeSu, htNm], List.nodup_cons.mpr ⟨hsuNm, hndA⟩⟩,
        fun q => ?_, fun q o hq => ?_⟩
      · by_cases h1 : q = tOk
        · subst q; simp [H2, LkHeapMap.insert]
        by_cases h2 : q = su
        · subst q; simp [H2, LkHeapMap.insert, h1]
        simp only [H2, LkHeapMap.insert, h1, h2, ↓reduceIte, List.mem_cons, false_or]; exact hdomA q
      · have hRestEq : lkInDeg H2 addrs q = lkInDeg H addrs q :=
          witCb_inDeg_eq_a addrs q fun x hx => by
            simp [H2, LkHeapMap.insert, show x ≠ tOk from fun h => htNm (h ▸ hx),
              show x ≠ su from fun h => hsuNm (h ▸ hx)]
        by_cases h1 : q = tOk
        · subst q; rw [hH2t] at hq; injection hq with e; subst e
          have htNe1 : tOk ≠ 1#64 := fun h => by rw [h] at htNs; cases htNs
          simp only [lkInDeg, hH2t, hH2su, hRestEq, oT, oS, LkObjPayload.children,
            List.count_cons, List.count_nil, beq_eq_false_iff_ne.mpr htNeSu.symm,
            beq_eq_false_iff_ne.mpr htNe1.symm, Bool.false_eq_true, ↓reduceIte,
            hInd0 tOk hHtN ht0 htNs, rcAdd1, hR0z tOk hHtN ht0 htNs]
          exact Or.inr ⟨by decide, by decide, by decide⟩
        by_cases h2 : q = su
        · subst q; rw [hH2su] at hq; injection hq with e; subst e
          simp only [lkInDeg, hH2t, hH2su, hRestEq, oT, oS, LkObjPayload.children,
            List.count_cons, List.count_nil, beq_self_eq_true,
            beq_eq_false_iff_ne.mpr hsuNe1.symm, Bool.false_eq_true, ↓reduceIte,
            hInd0 su hHsuN hsu0 hsuNs, rcAdd1, ite_eq_right h1, hR0z su hHsuN hsu0 hsuNs]
          exact Or.inr ⟨by decide, by decide, by decide⟩
        simp only [H2, LkHeapMap.insert, h1, h2, ↓reduceIte] at hq
        have hqNe1 : q ≠ 1#64 := fun h => by have hns := (hwfH q o hq).2; rw [h] at hns; cases hns
        have hind : lkInDeg H2 (tOk :: su :: addrs) q = lkInDeg H addrs q := by
          simp only [lkInDeg, hH2t, hH2su, hRestEq, oT, oS, LkObjPayload.children,
            List.count_cons, List.count_nil, beq_eq_false_iff_ne.mpr (Ne.symm h2),
            beq_eq_false_iff_ne.mpr hqNe1.symm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hind]; unfold rcAdd1; rw [ite_eq_right h1, Nat.add_zero]; exact hacc q o hq
    have hrc3' := lkRcInv_inc (lkRcInv_inc hrc2 pSort) tOk
    have hEqR : (fun p => (sfTcCachesMapRc cs1 p + 0 + rcUnit pNm p) +
          rcFull (rcUnit pLp) (rcAdd1 (rcAdd1 (rcUnit pPi) pSort) tOk) p) =
        rcAdd1 (rcAdd1 (rcAdd1 R0 tOk) pSort) tOk := by
      funext p
      have hm := sfMapSlotRc_set_empty (es := List.replicate 4 LkExprMapEntryVal.empty)
        (by simpa using hdst)
        (by rcases (by omega : dst = 0 ∨ dst = 1 ∨ dst = 2 ∨ dst = 3) with
              rfl | rfl | rfl | rfl <;> rfl)
        pSort tOk (lkDataHash (LkExpr.sort .zero).data) p
      rw [← hesEq] at hm
      have hCs1 : sfTcCachesMapRc cs1 p =
          sfTcCachesMapRc cs0 p + rcUnit pSort p + rcUnit tOk p := by
        unfold sfTcCachesMapRc; dsimp only [cs1, cs0, witCbInitCaches, witCbInitMap] at hm ⊢
        rw [hm]; omega
      rw [hCs1]; dsimp only [R0]; simp only [rcAdd1, rcFull, rcUnit]; omega
    rw [hEqR]; exact hrc3'
  have hRlive3 : ∀ p, rcSupp (fun q => (sfTcCachesMapRc cs1 q + 0 + rcUnit pNm q) +
      rcFull (rcUnit pLp) (rcAdd1 (rcAdd1 (rcUnit pPi) pSort) tOk) q) p → LkLiveObjAtH H3 p := by
    intro p hp; by_cases hpt : p = tOk
    · subst p; exact Or.inr (Or.inr ⟨_, hH3t⟩)
    by_cases hps : p = pSort
    · subst p
      obtain ⟨o, ho, _⟩ := hExt3.1 pSort witCbSort0Obj trivial hH_pSort
      exact Or.inr (Or.inr ⟨o, ho⟩)
    have hm := sfMapSlotRc_set_empty (es := List.replicate 4 LkExprMapEntryVal.empty)
      (by simpa using hdst)
      (by rcases (by omega : dst = 0 ∨ dst = 1 ∨ dst = 2 ∨ dst = 3) with
            rfl | rfl | rfl | rfl <;> rfl)
      pSort tOk (lkDataHash (LkExpr.sort .zero).data) p
    rw [← hesEq] at hm
    have hCs1 : sfTcCachesMapRc cs1 p = sfTcCachesMapRc cs0 p := by
      unfold sfTcCachesMapRc; dsimp only [cs1, cs0, witCbInitCaches, witCbInitMap] at hm ⊢
      rw [hm]; simp [rcUnit, hps, hpt]
    dsimp only [rcSupp] at hp; rw [hCs1] at hp
    simp only [rcFull, rcAdd1, ite_eq_right hpt, Nat.add_zero] at hp
    exact lkLiveObjAtH_mono_on (S := fun _ => True) hExt3.1.to_on trivial (hRliveH p hp)
  have hCsWf1 : SfUnifiedCachesWf (fun k => k ≤ 8) VBudget.top VEnv.empty
      (fun _ _ _ _ _ _ => False) lkEnvEmpty [] (fun _ => 0) (fun _ => none)
      H3 (fun _ => 0) cs1 := by
    have h0 := witCb_initCaches_wf (H' := H3) (v := fun _ => 0) hM0 hI0 hQ0
    have hLiveS3 : LiveExprIn H3 pSort (.sort .zero) :=
      liveExprIn_mono_on (S := fun _ => True) hExt3.1.to_on (heapClosed_true H) trivial hLiveSort
    have hD : dst = 0 ∨ dst = 1 ∨ dst = 2 ∨ dst = 3 := by omega
    have hCnt : lkExprMapCountUsed esM' = 1 := by
      rw [hesEq]; rcases hD with rfl | rfl | rfl | rfl <;>
        simp [lkExprMapCountUsed, LkExprMapEntryVal.empty]
    have h01 : SfMapState01 esM' := fun e he => by
      rw [hesEq] at he; rcases hD with rfl | rfl | rfl | rfl <;>
        (simp only [List.replicate, List.set, List.mem_cons, List.not_mem_nil, or_false] at he
         rcases he with rfl | rfl | rfl | rfl <;> simp [LkExprMapEntryVal.empty])
    have hSem : SfMapSemOk (SfUnifiedInferEntryOk (fun k => k ≤ 8) VBudget.top VEnv.empty
        (fun _ _ _ _ _ _ => False) lkEnvEmpty [] (fun _ => 0) (fun _ => none) H3) esM' := by
      intro e he hne; rw [hesEq] at he
      have heEq : e = ⟨pSort, tOk, lkDataHash (LkExpr.sort .zero).data, 1#32⟩ := by
        rcases hD with rfl | rfl | rfl | rfl <;>
          (simp only [List.replicate, List.set, List.mem_cons, List.not_mem_nil, or_false] at he
           rcases he with rfl | rfl | rfl | rfl <;>
             first | rfl | exact absurd (show LkExprMapEntryVal.empty.state = 0#32 from rfl) hne)
      rw [heEq]
      exact ⟨.sort .zero, .sort (.succ .zero), hLiveS3, hLiveT,
        fun _ _ _ _ _ => TcInferPostCastB.toSf (witCb_tcInferPost_sort0 hLiveT)⟩
    have hM1W : cs1.mInfer.Wf :=
      ⟨by dsimp only [cs1, cs0, witCbInitCaches, witCbInitMap]; decide,
       ⟨fun h => absurd h hM0, fun h => by cases h⟩, fun h => absurd h hM0,
       fun _ => ⟨by dsimp only [cs1]; rw [hesEq]; simp [cs0, witCbInitCaches, witCbInitMap],
         by dsimp only [cs1, cs0, witCbInitCaches, witCbInitMap]; decide,
         by dsimp only [cs1]; rw [hCnt]; decide,
         by dsimp only [cs1, cs0, witCbInitCaches, witCbInitMap]; decide,
         by dsimp only [cs1, cs0, witCbInitCaches, witCbInitMap]; decide,
         by dsimp only [cs1, cs0, witCbInitCaches, witCbInitMap]; decide⟩⟩
    exact ⟨hM1W, h01, hSem, h0.2.2.2⟩
  exact ⟨H3, H3, hFresh.1,
    witCb_mk_lp0_diag (cs := cs1) htc8 hCs0Tc rfl h99LeK hwf3 hnd3 hOk3 hcs03 hrc3 hRlive3 hCsWf1
      (liveNameIn_mono_on (S := fun _ => True) hExt3.1.to_on (heapClosed_true H) trivial hLiveNmH)
      (sfDiagDropSafe_zero H3) (by fperm hmE3),
    fun _ => ⟨hFresh, witCb_tcInferPost_sort0 hLiveT⟩⟩

theorem witCb_hcheck_sort0
    {pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf tc : BitVec 64} {cap k : Nat}
    {H : LkHeapMap} {F_base : Mem 64 → Prop} {m2 : Mem 64}
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false)
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hH_pSort : H pSort = some witCbSort0Obj) (hwfH : LkHeapWf H) (htcH : LkHeapTcWf 16 H)
    (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBndH : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMDataH : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hOkH : ∀ q o, H q = some o → witCbObjPayOk pStr pNm pSort o)
    (hrcH : LkRcInv H (fun p => (sfTcCachesMapRc (witCbInitCaches pMapBuf pIoBuf pPsetBuf) p + 0 +
      rcUnit pNm p) + rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) p))
    (hRliveH : ∀ p, rcSupp (fun q => (sfTcCachesMapRc (witCbInitCaches pMapBuf pIoBuf pPsetBuf) q +
      0 + rcUnit pNm q) + rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) q) p → LkLiveObjAtH H p)
    (hLiveNmH : LiveNameIn H pNm (.str .anonymous [117]))
    (hCs0Tc : (witCbInitCaches pMapBuf pIoBuf pPsetBuf).bufLive tc = none)
    (htc8 : tc + 8#64 ≠ 0#64)
    (hm2 : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
         ((allocMapUnion (witCbInitCaches pMapBuf pIoBuf pPsetBuf).bufLive AllocMap.empty).insert
           tc cap) ⋆
       lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64
         (if (100#64 : BitVec 64) = 0#64 then 4096#64 else 100#64)
         (if (100#64 : BitVec 64) = 0#64 then 100000000#64 else 100#64)
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ F_base) m2)
    (hInvIn :
      let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True) :=
        { base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                    envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                    natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
          R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
      let Fr : SfAssemblyFrame :=
        ⟨⟨AllocMap.empty.insert tc cap,
          region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
          (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩, none⟩
      SfAssemblyInvLp0Diag cfg sfMissCodeSpecEnv H H Fr .empty [] k m2) :
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
        (fun _ => 0) (fun _ => True) :=
      { base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                  envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                  natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
        R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
    let Fr : SfAssemblyFrame :=
      ⟨⟨AllocMap.empty.insert tc cap,
        region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
        (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩, none⟩
    sfAssemblyFullEnv sfMissCodeSpecEnv witCbBotAlgEnv "lk_tc_check" [i64, i64, i64] [i64]
      (tc, pSort, 1#64, ()) m2
      (fun (r, ()) m' => ∃ H' H_cl, BorrowStepH (fun p => p = pSort ∨ p = 1#64) H H_cl ∧
        SfAssemblyInvLp0Diag cfg sfMissCodeSpecEnv H' H_cl Fr .empty [] k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H_cl (fun p => p = pSort ∨ p = 1#64) r ∧
          TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty []
            (fun _ => 0) H_cl .empty (.sort .zero) r))
      (fun _ _ _ _ => False) := by
  let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
  let HooksMem : Mem 64 → Prop :=
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
  rw [ite_eq_right (by decide : (100#64 : BitVec 64) ≠ 0#64),
    ite_eq_right (by decide : (100#64 : BitVec 64) ≠ 0#64)] at hm2
  have h100LeK : 100 ≤ k := by
    obtain ⟨⟨lp0, R0, hm0L, hR0⟩, _⟩ := hInvIn
    obtain ⟨_, m_lp, hm0Eq, _, hm_lpEq, hm_lp⟩ := witCb_swap_cell64_a (v1 := lp0) hm0L
    rcases hR0 m_lp hm_lp with ⟨_, _, ⟨dyn0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfl0,
      _, _, _, _, _, _, _, hmem0⟩, _, _⟩
    have ⟨R100, h100⟩ : ∃ R100,
        ((cell64 (tc + 64#64) 100#64 ⋆ R100) ⋆ cell64 (tc + 40#64) 0#64) m2 :=
      ⟨_, by unfold lkTypeCheckerMem at hm2; fperm hm2⟩
    have hm_lp100 := sep_cell64_replace h100 hm0Eq hm_lpEq
    have hEqFl : dyn0.fl = 100#64 := Option.some.inj
      ((loadVal_cell64 (by unfold lkTypeCheckerMem at hmem0; fperm hmem0)).symm.trans
        (loadVal_cell64 (by fperm hm_lp100)))
    rw [hEqFl] at hfl0; exact hfl0
  have h99LeK : (100#64 - 1#64 : BitVec 64).toNat ≤ k := by
    have h99 : (100#64 - 1#64 : BitVec 64).toNat = 99 := by decide
    omega
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hE0, hEns, Or.inl ⟨witCbSort0Obj, hH_pSort, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  obtain ⟨mRenv, hmVer, hRecEnv⟩ := witCb_sep_cell64_read_recover (a := sfuWitEnvP + 40#64)
    (v := 0#64)
    (by fperm hm2 : (lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆ _) m2)
    (fun _ h => h.2.1)
  let RestCs : Mem 64 → Prop :=
    (witCbInitMap pIoBuf).mem (sfuWitSt + 64#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 88#64) ⋆
    sfuWitEmptyMap.mem (sfuWitSt + 112#64) ⋆ sfuWitEmptyMap.mem (sfuWitSt + 136#64) ⋆
    (witCbInitPset pPsetBuf).mem (sfuWitSt + 160#64) ⋆ sfuWitEmptyPset.mem (sfuWitSt + 184#64)
  let Fcall : Mem 64 → Prop :=
    region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆ RestCs ⋆ Eq mRenv ⋆ HooksMem ⋆ F_base
  have hCsSplit : ∀ (lenM : BitVec 64) (esM : List LkExprMapEntryVal),
      ({ cs0 with mInfer := { cs0.mInfer with len := lenM, es := esM } } : SfTcCaches).mem
        sfuWitSt =
      (lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 lenM ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM 96 ⋆ RestCs) := fun lenM esM => by
    unfold SfTcCaches.mem; dsimp only [cs0, witCbInitCaches, RestCs]
    have hM : SfMapState.mem (sfuWitSt + 40#64)
        { entries := (witCbInitMap pMapBuf).entries, cap := (witCbInitMap pMapBuf).cap,
          len := lenM, es := esM, allocCap := (witCbInitMap pMapBuf).allocCap } =
      (lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 lenM ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM 96) := rfl
    rw [hM]; ac_rfl
  have hFrCs0 : LkExtFramed (allocMapUnion cs0.bufLive AllocMap.empty) (cs0.mem sfuWitSt) := by
    have hU : allocMapUnion cs0.bufLive AllocMap.empty = cs0.bufLive := by
      funext q; simp [allocMapUnion, AllocMap.empty]; cases cs0.bufLive q <;> rfl
    rw [hU]
    exact sfUnifiedCachesWf_extFramed (witCb_initCaches_wf (H' := H) (v := fun _ => 0) hM0 hI0 hQ0)
  have hExtFr : ∀ (errW : BitVec 32) (recW mrdW flW lpW dnW : BitVec 64),
      LkExtFramed ((allocMapUnion cs0.bufLive AllocMap.empty).insert tc cap)
        (lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 lpW recW mrdW flW
           errW 0#32 0#64 0#64 dnW sfuWitHooks 134217728#64 ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
         lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ Fcall) := by
    intro errW recW mrdW flW lpW dnW q c hq mF hmF
    by_cases hqt : q = tc
    · subst q
      obtain ⟨Rtc, hRtc⟩ : ∃ Rtc, (cell64 tc sfuWitSt ⋆ Rtc) mF :=
        ⟨_, by unfold lkTypeCheckerMem at hmF; fperm hmF⟩
      exact sep_mem_of_left hRtc (fun _ => cell64_mem_base)
    · simp only [AllocMap.insert, hqt, ↓reduceIte] at hq
      have h0 : cs0.mem sfuWitSt = (lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ RestCs) :=
        hCsSplit 0#64 (List.replicate 4 LkExprMapEntryVal.empty)
      have h1 : ((lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ RestCs) ⋆
          (lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 lpW recW mrdW flW
             errW 0#32 0#64 0#64 dnW sfuWitHooks 134217728#64 ⋆
           cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
           cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
           cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
           region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
           lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
           lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆ Eq mRenv ⋆ HooksMem ⋆ F_base)) mF := by
        dsimp only [Fcall] at hmF; fperm hmF
      rw [← h0] at h1
      exact sep_mem_of_left h1 (fun _ => hFrCs0 q c hq _)
  refine sfCb_exec_tc_check_sort0 (mrd := 100#64) (fuel := 100#64) (F := Fcall)
    (by decide) (by decide) hM0 (by decide) (by decide)
    htcH hcs0H hRcBndH hNoMDataH hH_pSort hEns ⟨rfl, rfl⟩ rfl hLiveSort hExtFr
    (by
      have h0 : cs0.mem sfuWitSt = (lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ RestCs) :=
        hCsSplit 0#64 (List.replicate 4 LkExprMapEntryVal.empty)
      dsimp only [Fcall]; rw [h0] at hmVer; fperm hmVer)
    (fun errC dn H' mE _ hdn hmE => by
      have h1 := hRecEnv (by dsimp only [Fcall] at hmE; fperm hmE)
      have h0 : cs0.mem sfuWitSt = (lkExprMapHdrMem (sfuWitSt + 40#64) pMapBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ RestCs) :=
        hCsSplit 0#64 (List.replicate 4 LkExprMapEntryVal.empty)
      obtain ⟨H_cl, hbr, hinv⟩ := witCb_hcheck_sort0_err hM0 hI0 hQ0 hwfH htcH hcs0H hOkH hrcH
        hRliveH hLiveNmH hCs0Tc htc8 h99LeK hdn (by rw [h0]; fperm h1)
      exact ⟨H', H_cl, hbr, hinv, fun h => absurd rfl h⟩)
    (fun su tOk capS capT dst esM' mE hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN
        hCsS hCsT hdst hesEq hmE => by
      have h1 := hRecEnv (by dsimp only [Fcall] at hmE; fperm hmE)
      have h0 := hCsSplit 1#64 esM'
      exact witCb_hcheck_sort0_ok hE0 hEns hM0 hI0 hQ0 hH_pSort hwfH htcH hcs0H hOkH hrcH hRliveH
        hLiveNmH hCs0Tc htc8 h99LeK hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN hCsS hCsT hdst
        hesEq (by dsimp only; rw [h0]; fperm h1))

end

/-! ## 1. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 witCb_region_replace_w
#assert_std3 witCb_dynTc_mem_ok
#assert_std3 witCbObjPayOk
#assert_std3 witCb_heap_meta_any
#assert_std3 witCb_tcInferPost_sort0
#assert_std3 witCb_mk_lp0_diag
#assert_std3 witCb_hcheck_sort0

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessAux

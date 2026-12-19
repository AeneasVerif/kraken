/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Heap-Indexed `Recursor` Helper Deep-WP Proofs (`SingleFile/UnivTcWhnfDeepWpRec2`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) heap-indexed deep-WP proofs for Fields
9–12 (complementing Fields 1–8 in `UnivTcWhnfDeepWpRec` and Field 13 + Bundle + Obstructions +
Positive Non-Empty-Heap Witness in `UnivTcWhnfDeepWp`):

1. `mk_nullary_cnstr_deep_wp` (Field 9: `leanTcMkNullaryCnstrSpec`, via `VEnv.IsDefEq.proofIrrel`),
2. `expand_eta_struct_deep_wp` (Field 10: `leanTcExpandEtaStructSpec` + `recExpandEtaLoop`),
3. `to_cnstr_when_K_deep_wp` (Field 11: `leanTcToCnstrWhenKSpec`),
4. `to_cnstr_when_structure_deep_wp` (Field 12: `leanTcToCnstrWhenStructureSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfDeepWpRec2 leaked arch imports: {arch.toList}"

local macro "wcall" hext:ident h:term : tactic =>
  `(tactic| (refine cCall_of_extSub $hext ($h) (by decide)))

private theorem reach_trans_sub {H : LkHeapMap} {R : BitVec 64 → Nat} {a b : BitVec 64}
    (ha : HeapReach H (rcSupp R) a) (hab : HeapReach H (fun p => p = a) b) :
    HeapReach H (rcSupp R) b :=
  heapReach_sub_of_closed (heapClosed_reach H (rcSupp R)) (fun p (h : p = a) => h ▸ ha) b hab

private theorem reach_of_add1 {cfg : WhnfRecCfg} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {x p : BitVec 64} (h : RcReach cfg H R p) : RcReach cfg H (rcAdd1 R x) p :=
  rcReach_add1 h

private theorem reach_add1_self {cfg : WhnfRecCfg} {H : LkHeapMap} {R : BitVec 64 → Nat}
    (x : BitVec 64) : RcReach cfg H (rcAdd1 R x) x :=
  rcReach_self_add1 x

private theorem reach_mono_leOn {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ q, rcSupp R q → LkLiveObjAtH H q)
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H') (hp : HeapReach H (rcSupp R) p) :
    HeapReach H' (rcSupp R) p :=
  heapReach_of_heapLeOn (liveFootprint_reach hnd hR) hle (fun _ h => TwoZoneReach.root h) p hp

private theorem liveExpr_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64} {e : LkExpr}
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H') (hp : HeapReach H (rcSupp R) p)
    (he : LiveExprIn H p e) : LiveExprIn H' p e :=
  liveExprIn_mono_on hle (heapClosed_reach H (rcSupp R)) hp he

private theorem liveName_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64} {nm : LkName}
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H') (hp : HeapReach H (rcSupp R) p)
    (hnm : LiveNameIn H p nm) : LiveNameIn H' p nm :=
  liveNameIn_mono_on hle (heapClosed_reach H (rcSupp R)) hp hnm

private theorem liveInductVal_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    {iv : LkInductiveVal} (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hp : HeapReach H (rcSupp R) p) (hiv : LiveInductValIn H p iv) : LiveInductValIn H' p iv :=
  liveInductValIn_mono_on hle (heapClosed_reach H (rcSupp R)) hp hiv

private theorem rcAdd1_comm (R : BitVec 64 → Nat) (a b : BitVec 64) :
    rcAdd1 (rcAdd1 R a) b = rcAdd1 (rcAdd1 R b) a := by
  funext p; unfold rcAdd1; split <;> split <;> omega

private theorem liveLvlsIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') :
    ∀ {us : List LkLevel} {p : BitVec 64}, LiveLvlsIn H p us → LiveLvlsIn H' p us
  | [], _, h => h
  | _ :: _, _, ⟨hd, tl, ⟨h0, hns, hzone⟩, hhd, htl⟩ => by
    rcases hzone with ⟨o, ho, ht, hot, hp⟩ | ⟨_, hp, _⟩
    · obtain ⟨o', ho', hp', ht', hot', _⟩ := hm _ o trivial ho
      exact ⟨hd, tl, ⟨h0, hns, Or.inl ⟨o', ho', ht' ▸ ht, hot' ▸ hot, hp' ▸ hp⟩⟩,
        liveLevelIn_mono hm hhd, liveLvlsIn_mono hm htl⟩
    · cases hp

public section

/-! ## 1. Field 9: `mk_nullary_cnstr_deep_wp` (`leanTcMkNullaryCnstrSpec`) -/

/-- Field 9: heap-indexed `lean__tc_mk_nullary_cnstr` (`leanTcMkNullaryCnstrSpec`), guarded by
`IsKTargetInEnv` & `HeadIsConstH` — discharges universal K-equality via `VEnv.IsDefEq.proofIrrel`!
-/
theorem mk_nullary_cnstr_deep_wp {cfg invH Γext Γc}
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H R A k Δ lps iv ty np indV ty' w F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hiv : LiveInductValIn H iv indV) (hriv : RcReach cfg H R iv)
    (hkTgt : IsKTargetInEnv cfg.env cfg.lkenv indV) (hnp : np.toNat = indV.numParams)
    (hhead : HeadIsConstH H ty indV.toConstantVal.name)
    (hd : denVOfH cfg.env cfg.lkenv lps H Δ ty ty') (hrty : RcReach cfg H R ty)
    (htyT : cfg.env.HasType lps.length Δ.toVCtx ty' (.sort w))
    (hQ : ∀ ok hv nc err H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      ((ok = false ∨ hv = false) → (invH H' R A Δ lps k ⋆ F) m') →
      (ok = true → hv = true → (invH H' (rcAdd1 R nc) A Δ lps k ⋆ F) m' ∧
        ∃ ncE nc' T, LiveExprIn H' nc ncE ∧ TrExprS cfg.env cfg.lkenv lps Δ ncE nc' ∧
          ((∃ cn us, ncE = .const cn us) ∨ ∃ f' a', ncE = .app f' a') ∧
          cfg.env.HasType lps.length Δ.toVCtx nc' T ∧
          (∀ e' w', cfg.env.HasType lps.length Δ.toVCtx e' ty' →
            cfg.env.IsDefEq lps.length Δ.toVCtx ty' T (.sort w') →
            cfg.env.IsDefEq lps.length Δ.toVCtx e' nc' ty')) →
      Q (ok, hv, nc, err, ()) m') :
    leanTcMkNullaryCnstrSpec Γc (cfg.rt, cfg.tc, iv, ty, np, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨hwf, hwfH, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  obtain ⟨tyE, hdTy, htrTy⟩ := hd
  obtain ⟨usH, argsH, hdTyH⟩ := hhead
  have htyEq : tyE = lkMkAppSpine (.const indV.toConstantVal.name usH) argsH :=
    liveExprIn_func hwfH hdTy hdTyH
  dsimp only [leanTcMkNullaryCnstrSpec]
  refine wCollectArgsH hext hl hm hdTy
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine wFailH hext hl hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hle1 hm2 => ?_
      wcall hext (hl.u64VecFree_ok H1 R A Δ lps k 0#64 0 [] F m2 _ (fun h => absurd rfl h)
        (by simpa [bufA, bufF] using hm2) fun m3 hm3 =>
          hQ false false 0#64 ec H1 m3 hle1.to_on (fun _ => hm3) fun hc => by cases hc))
    (fun data capB sz d dE argEs argPtrs m1 hd0 hdz hszLt htok hsp hna hlenE hlenP hdD hrD
      hdenArgs hbf => ?_)
  rw [ite_eq_right hd0]
  have hFr1 : LkExtFramed (bufA A data capB) (bufF data capB argPtrs F) :=
    lkExtFramed_bufF hFr htok
  have hFreeNone : ∀ (ok : Bool) (ec : BitVec 32) H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (invH H' R (bufA A data capB) Δ lps k ⋆ bufF data capB argPtrs F) m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
        (fun m'' => Q (ok, false, 0#64, ec, ()) m'') m' := fun ok ec H' m' hle' hm' =>
    wVecFreeH hext hl htok hm' fun m'' hm'' =>
      hQ ok false 0#64 ec H' m'' hle' (fun _ => hm'') fun _ hc => by cases hc
  have ⟨hdEeq, _⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hna (htyEq.symm.trans hsp)
  subst hdEeq
  refine wTagExprH hext hl hbf hdD fun dt _ _ _ => ?_
  by_cases hdt : dt ≠ 4#32
  · rw [ite_eq_left hdt]; exact hFreeNone true 0#32 H m1 (LkHeapLeOn.refl _ H) hbf
  · rw [ite_eq_right hdt]
    wcall hext (hl.inductValCtors_ok H R (bufA A data capB) Δ lps k iv indV _ m1 _ hbf hiv
      fun ctors hcs hrcs _ => ?_)
    dsimp only; by_cases hcEmpty : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hcEmpty]; exact hFreeNone true 0#32 H m1 (LkHeapLeOn.refl _ H) hbf
    · rw [ite_eq_right hcEmpty]
      obtain ⟨_, _, ctorNm, hctorsEq, hKprop⟩ := hkTgt
      rw [hctorsEq] at hcs
      wcall hext (hl.listHead_ok H R (bufA A data capB) Δ lps k ctors ctorNm [] _ m1 _ hbf hcs
        fun cn hcn hrcn => ?_)
      refine wGetConstLvlsH hext hl hbf hdD fun lvls hlvls hrlvls _ => ?_
      have hrCn : RcReach cfg H R cn :=
        reach_trans_sub (reach_trans_sub hriv hrcs) hrcn
      have hrLvls : RcReach cfg H R lvls :=
        reach_trans_sub (reach_trans_sub hrty hrD) hrlvls
      wcall hext (hl.inc_ok H R (bufA A data capB) Δ lps k cn _ m1 _ hbf
        (lkLiveObjAtH_of_rcReach hnd hR hrCn) fun m2 hm2 => ?_)
      let H2 := H.incAtN cn 1
      have hle2 : H ⊆_heap H2 := lkHeapLe_of_incAtN H cn 1
      have ⟨_, _, hnd2, _, _, hR2⟩ := hl.inv_wf H2 (rcAdd1 R cn) (bufA A data capB) Δ lps k _ m2 hm2
      have hrLvls2 : RcReach cfg H2 (rcAdd1 R cn) lvls :=
        reach_of_add1 (reach_mono_leOn hnd hR hle2.to_on hrLvls)
      wcall hext (hl.inc_ok H2 (rcAdd1 R cn) (bufA A data capB) Δ lps k lvls _ m2 _ hm2
        (lkLiveObjAtH_of_rcReach hnd2 hR2 hrLvls2) fun m3 hm3 => ?_)
      let H3 := H2.incAtN lvls 1
      have hle3 : H ⊆_heap H3 := LkHeapLe.trans hle2 (lkHeapLe_of_incAtN H2 lvls 1)
      have ⟨_, _, hnd3, _, _, hR3⟩ :=
        hl.inv_wf H3 (rcAdd1 (rcAdd1 R cn) lvls) (bufA A data capB) Δ lps k _ m3 hm3
      have hR3Base : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H3 p :=
        fun p hp => hR3 p (rcFSub _ lvls p (rcFSub R cn p hp))
      wcall hext (hl.exprMkConst_ok H3 R (bufA A data capB) Δ lps k cn ctorNm lvls usH _ m3 _
        hFr1 hm3 (liveNameIn_mono hle3 hcn) (liveLvlsIn_mono hle3 hlvls)
        fun cRaw H4 m4 hle4 hc0 hc1 => ?_)
      have hle04 : LkHeapLeOn (RcReach cfg H R) H H4 :=
        lkHeapLeOn_reach_trans hnd hR hle3.to_on hle4
      refine wAdoptExprH hext hl hc0
        (fun ec H5 m5 hle5 hm5 =>
          hFreeNone false ec H5 m5 (lkHeapLeOn_reach_trans hnd hR hle04 hle5.to_on) hm5)
        (fun hcNe0 => ?_)
      obtain ⟨hm4, hdC4⟩ := hc1 hcNe0
      have ⟨_, _, hnd4, _, _, hR4⟩ :=
        hl.inv_wf H4 (rcAdd1 R cRaw) (bufA A data capB) Δ lps k _ m4 hm4
      have hR4Base : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H4 p :=
        fun p hp => hR4 p (rcFSub R cRaw p hp)
      obtain ⟨hd', argVs, hlenV, htrHd, htrArgs, htyVeq⟩ := trExprS_mkAppSpine_inv (hsp ▸ htrTy)
      cases htrHd with
      | const hls =>
        rename_i us'
        obtain ⟨hnpLe, htyProp, T, hncT⟩ := hKprop hwf hls (htyVeq ▸ htyT)
        let cnt : BitVec 64 := if np.ult sz = true then np else sz
        have hcntEq : cnt.toNat = indV.numParams := by
          by_cases hlt : np.ult sz = true
          · simp [cnt, hlt, hnp]
          · have hge : sz.toNat ≤ np.toNat :=
              (bv64_ult_false_iff np sz).mp (by cases h : np.ult sz <;> simp_all)
            have : sz.toNat = indV.numParams := by omega
            simp [cnt, hlt, this]
        wcall hext (hl.mkAppSlice_ok H4 R (bufA A data capB) Δ lps k cRaw (.const ctorNm usH)
          data capB argPtrs argEs 0#64 cnt F m4 _ hFr1 hm4
          (fun hd0 => List.eq_nil_of_length_eq_zero (by rw [hlenE, hdz hd0]; rfl))
          hdC4 (hlenP.trans hlenE.symm)
          (fun i hi => liveExpr_step hle04 (reach_trans_sub hrty (hdenArgs i (hlenE ▸ hi)).2)
            (hdenArgs i (hlenE ▸ hi)).1)
          (by simp [hcntEq]; omega) fun r H5 m5 hle5 hr0 hr1 => ?_)
        have hle05 : LkHeapLeOn (RcReach cfg H R) H H5 :=
          lkHeapLeOn_reach_trans hnd hR hle04 hle5
        dsimp only; by_cases hrZ : r = 0#64
        · rw [ite_eq_left hrZ]
          refine wFailH hext hl (hr0 hrZ) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H6 m6 hle6 hm6 => ?_
          wcall hext (hl.dec_one_ok H6 R (bufA A data capB) Δ lps k _ m6 _ hm6 fun _ m7 hm7 =>
            hFreeNone false ec H6 m7 (lkHeapLeOn_reach_trans hnd hR hle05 hle6.to_on) hm7)
        · rw [ite_eq_right hrZ]
          obtain ⟨hm5, hdR5⟩ := hr1 hrZ
          wcall hext (hl.dec_one_ok H5 (rcAdd1 R r) (bufA A data capB) Δ lps k _ m5 _ hm5
            fun _ m6 hm6 => ?_)
          refine wVecFreeH hext hl htok hm6 fun m7 hm7 =>
            hQ true true r 0#32 H5 m7 hle05 (fun h => by rcases h with h | h <;> cases h)
              fun _ _ => ⟨hm7, ?_⟩
          have htrNc : TrExprS cfg.env cfg.lkenv lps Δ
              (lkMkAppSpine (.const ctorNm usH) ((argEs.drop 0).take cnt.toNat))
              (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take indV.numParams)) := by
            simpa only [hcntEq, List.drop_zero] using
              trExprS_mkAppSpine_slice hlenV 0 cnt.toNat (.const hls) htrArgs
          have hncShape : ∀ (args : List LkExpr),
              (∃ cn us, lkMkAppSpine (.const ctorNm usH) args = .const cn us) ∨
              (∃ f' a', lkMkAppSpine (.const ctorNm usH) args = .app f' a') := by
            intro args; cases args with
            | nil => exact Or.inl ⟨ctorNm, usH, rfl⟩
            | cons a rs =>
              have hgo : ∀ (hd : LkExpr) (l : List LkExpr), l ≠ [] →
                  ∃ f' a', lkMkAppSpine hd l = .app f' a' := by
                intro hd l; induction l generalizing hd with
                | nil => intro h; exact (h rfl).elim
                | cons x xs ih =>
                  intro _; cases xs with
                  | nil => exact ⟨hd, x, rfl⟩
                  | cons y ys => exact ih (.app hd x) (List.cons_ne_nil y ys)
              exact Or.inr (hgo (.const ctorNm usH) (a :: rs) (List.cons_ne_nil a rs))
          exact ⟨_, _, T, hdR5, htrNc, hncShape _, hncT,
            isDefEq_of_proofIrrel_nullary (htyVeq.symm ▸ htyProp) hncT⟩

/-! ## 2. Field 10: `expand_eta_struct_deep_wp` (`leanTcExpandEtaStructSpec`) -/

private theorem expand_eta_loop_deep {cfg invH Γext Γc}
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H0 R A k Δ lps iName e eE data capB argPtrs indNm baseE nfields F Q}
    (htok : BufTok A data capB argPtrs)
    (hFr : LkExtFramed (bufA A data capB) (bufF data capB argPtrs F))
    (hnd0 : LkHeapNoDanglingH H0) (hR0 : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H0 p)
    (hnm0 : LiveNameIn H0 iName indNm) (hrnm0 : RcReach cfg H0 R iName)
    (he0 : LiveExprIn H0 e eE) (hre0 : RcReach cfg H0 R e)
    (hnfLt : nfields < 2 ^ 63)
    (hFreeErr : ∀ ec H' m', LkHeapLeOn (RcReach cfg H0 R) H0 H' →
      (invH H' R (bufA A data capB) Δ lps k ⋆ bufF data capB argPtrs F) m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
        (fun m'' => Q (false, 0#64, ec, ()) m'') m')
    (hDone : ∀ res H' m', LkHeapLeOn (RcReach cfg H0 R) H0 H' →
      (invH H' (rcAdd1 R res) (bufA A data capB) Δ lps k ⋆ bufF data capB argPtrs F) m' →
      LiveExprIn H' res (lkMkAppSpine baseE
        ((List.range nfields).map (fun j => .proj indNm j eE))) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
        (fun m'' => Q (true, res, 0#32, ()) m'') m') :
    ∀ (rem : Nat) (i res : BitVec 64) (H : LkHeapMap) (m : Mem 64),
      i.toNat + rem = nfields →
      LkHeapLeOn (RcReach cfg H0 R) H0 H →
      (invH H (rcAdd1 R res) (bufA A data capB) Δ lps k ⋆ bufF data capB argPtrs F) m →
      LiveExprIn H res (lkMkAppSpine baseE ((List.range i.toNat).map (fun j => .proj indNm j eE))) →
      recExpandEtaLoop Γc cfg.rt cfg.tc iName e data Q rem i res m
  | 0, i, res, H, m, hsum, hle0, hm, hdRes => by
    dsimp only [recExpandEtaLoop]
    have hiEq : i.toNat = nfields := by omega
    wcall hext (hl.dec_one_ok H (rcAdd1 R res) (bufA A data capB) Δ lps k _ m _ hm fun _ m1 hm1 =>
      hDone res H m1 hle0 hm1 (hiEq ▸ hdRes))
  | rem + 1, i, res, H, m, hsum, hle0, hm, hdRes => by
    dsimp only [recExpandEtaLoop]
    have ⟨_, _, hnd, _, _, hR⟩ := hl.inv_wf H (rcAdd1 R res) (bufA A data capB) Δ lps k _ m hm
    have hRBase : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H p :=
      fun p hp => hR p (rcFSub R res p hp)
    have hnmH : LiveNameIn H iName indNm := liveName_step hle0 hrnm0 hnm0
    have hrnmH : RcReach cfg H R iName := reach_mono_leOn hnd0 hR0 hle0 hrnm0
    have heH : LiveExprIn H e eE := liveExpr_step hle0 hre0 he0
    have hreH : RcReach cfg H R e := reach_mono_leOn hnd0 hR0 hle0 hre0
    wcall hext (hl.inc_ok H (rcAdd1 R res) (bufA A data capB) Δ lps k iName _ m _ hm
      (lkLiveObjAtH_of_rcReach hnd hRBase hrnmH) fun m2 hm2 => ?_)
    let H2 := H.incAtN iName 1
    have hle2 : H ⊆_heap H2 := lkHeapLe_of_incAtN H iName 1
    have ⟨_, _, hnd2, _, _, hR2⟩ :=
      hl.inv_wf H2 (rcAdd1 (rcAdd1 R res) iName) (bufA A data capB) Δ lps k _ m2 hm2
    have hR2Base : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H2 p :=
      fun p hp => hR2 p (rcFSub _ iName p (rcFSub R res p hp))
    have hre2 : RcReach cfg H2 R e := reach_mono_leOn hnd hRBase hle2.to_on hreH
    wcall hext (hl.box_ok H2 (rcAdd1 (rcAdd1 R res) iName) (bufA A data capB) Δ lps k i _ m2 _ hm2
      (by omega) fun boxI hboxI hboxSc => ?_)
    wcall hext (hl.inc_ok H2 (rcAdd1 (rcAdd1 R res) iName) (bufA A data capB) Δ lps k e _ m2 _ hm2
      (lkLiveObjAtH_of_rcReach hnd2 hR2Base hre2) fun m3 hm3 => ?_)
    let H3 := H2.incAtN e 1
    have hle3 : H ⊆_heap H3 := LkHeapLe.trans hle2 (lkHeapLe_of_incAtN H2 e 1)
    have hle03 : LkHeapLeOn (RcReach cfg H0 R) H0 H3 :=
      lkHeapLeOn_reach_trans hnd0 hR0 hle0 hle3.to_on
    have ⟨_, _, hnd3, _, _, hR3⟩ :=
      hl.inv_wf H3 (rcAdd1 (rcAdd1 (rcAdd1 R res) iName) e) (bufA A data capB) Δ lps k _ m3 hm3
    have hR3Res : ∀ p, rcSupp (rcFull cfg.R_env (rcAdd1 R res)) p → LkLiveObjAtH H3 p :=
      fun p hp => hR3 p (rcFSub _ e p (rcFSub _ iName p hp))
    wcall hext (hl.exprMkProj_ok H3 (rcAdd1 R res) (bufA A data capB) Δ lps k iName indNm boxI
      i.toNat e eE _ m3 _ hFr hm3 (liveNameIn_mono hle3 hnmH)
      (liveNatIn_mono (lkHeapLe_of_incAtN H2 e 1) hboxI) hboxSc (liveExprIn_mono hle3 heH)
      fun prRaw H4 m4 hle4 hpr0 hpr1 => ?_)
    have hle04 : LkHeapLeOn (RcReach cfg H0 R) H0 H4 :=
      lkHeapLeOn_reach_trans hnd0 hR0 hle03 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R res) hle4)
    refine wAdoptExprH hext hl hpr0
      (fun ec H5 m5 hle5 hm5 => by
        have hle05 : LkHeapLeOn (RcReach cfg H0 R) H0 H5 :=
          lkHeapLeOn_reach_trans hnd0 hR0 hle04
            (lkHeapLeOn_rcReach_weaken (rc_le_add1 R res) hle5.to_on)
        have hle35 : LkHeapLeOn (RcReach cfg H3 (rcAdd1 R res)) H3 H5 :=
          lkHeapLeOn_reach_trans hnd3 hR3Res hle4 hle5.to_on
        have hdRes5 : LiveExprIn H5 res _ :=
          liveExpr_step hle35 (reach_add1_self res) (liveExprIn_mono hle3 hdRes)
        wcall hext (hl.dec_ok H5 R (bufA A data capB) Δ lps k res _ m5 _ hFr hm5
          (liveExprIn_liveObjAtH hdRes5) fun _ H6 m6 hle6 hm6 => ?_)
        wcall hext (hl.dec_one_ok H6 R (bufA A data capB) Δ lps k _ m6 _ hm6 fun _ m7 hm7 =>
          hFreeErr ec H6 m7 (lkHeapLeOn_reach_trans hnd0 hR0 hle05 hle6) hm7))
      (fun hprNe0 => ?_)
    obtain ⟨hm4, hdPr4⟩ := hpr1 hprNe0
    have hdRes4 : LiveExprIn H4 res _ :=
      liveExpr_step hle4 (reach_add1_self res) (liveExprIn_mono hle3 hdRes)
    wcall hext (hl.exprMkApp_ok H4 R (bufA A data capB) Δ lps k res prRaw _ (.proj indNm i.toNat eE)
      _ m4 _ hFr hm4 hdRes4 hdPr4 fun nxt H5 m5 hle5 hn0 hn1 => ?_)
    have hle05 : LkHeapLeOn (RcReach cfg H0 R) H0 H5 :=
      lkHeapLeOn_reach_trans hnd0 hR0 hle04 hle5
    dsimp only; by_cases hnZ : nxt = 0#64
    · rw [ite_eq_left hnZ]
      refine wFailH hext hl (hn0 hnZ) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H6 m6 hle6 hm6 => ?_
      wcall hext (hl.dec_one_ok H6 R (bufA A data capB) Δ lps k _ m6 _ hm6 fun _ m7 hm7 => ?_)
      wcall hext (hl.dec_one_ok H6 R (bufA A data capB) Δ lps k _ m7 _ hm7 fun _ m8 hm8 => ?_)
      wcall hext (hl.dec_one_ok H6 R (bufA A data capB) Δ lps k _ m8 _ hm8 fun _ m9 hm9 =>
        hFreeErr ec H6 m9 (lkHeapLeOn_reach_trans hnd0 hR0 hle05 hle6.to_on) hm9)
    · rw [ite_eq_right hnZ]
      obtain ⟨hm5, hdNxt5⟩ := hn1 hnZ
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add_toNat i 1#64 (by simp; omega)
      have hdNxt' : LiveExprIn H5 nxt (lkMkAppSpine baseE
          ((List.range (i + 1#64).toNat).map (fun j => .proj indNm j eE))) := by
        rw [hi1, List.range_succ, List.map_append, List.map_singleton, lkMkAppSpine_append]
        exact hdNxt5
      wcall hext (hl.dec_one_ok H5 (rcAdd1 R nxt) (bufA A data capB) Δ lps k _ m5 _ hm5
        fun _ m6 hm6 => ?_)
      wcall hext (hl.dec_one_ok H5 (rcAdd1 R nxt) (bufA A data capB) Δ lps k _ m6 _ hm6
        fun _ m7 hm7 =>
          expand_eta_loop_deep hl hext htok hFr hnd0 hR0 hnm0 hrnm0 he0 hre0 hnfLt hFreeErr hDone
            rem (i + 1#64) nxt H5 m7 (by omega) hle05 hm7 hdNxt')

/-- Field 10: heap-indexed `lean__tc_expand_eta_struct` (`leanTcExpandEtaStructSpec`, including
full `recExpandEtaLoop` `while (i < nfields)` induction!), guarded by `IsEtaStructInEnv` &
`HeadIsConstH`. -/
theorem expand_eta_struct_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H R A k Δ lps iv eType e indV eTy' e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hiv : LiveInductValIn H iv indV) (hriv : RcReach cfg H R iv)
    (heta : IsEtaStructInEnv cfg.env cfg.lkenv indV)
    (hhead : HeadIsConstH H eType indV.toConstantVal.name)
    (hdTy : denVOfH cfg.env cfg.lkenv lps H Δ eType eTy') (hrty : RcReach cfg H R eType)
    (hdE : denVOfH cfg.env cfg.lkenv lps H Δ e e') (hre : RcReach cfg H R e)
    (heTy : cfg.env.HasType lps.length Δ.toVCtx e' eTy')
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hQ : ExpDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcExpandEtaStructSpec Γc (cfg.rt, cfg.tc, iv, eType, e, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨hwf, hwfH, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  obtain ⟨eTyE, hdETy, htrETy⟩ := hdTy
  obtain ⟨eE, hdEE, htrEE⟩ := hdE
  obtain ⟨usH, argsH, hdTyH⟩ := hhead
  have htyEq : eTyE = lkMkAppSpine (.const indV.toConstantVal.name usH) argsH :=
    liveExprIn_func hwfH hdETy hdTyH
  dsimp only [leanTcExpandEtaStructSpec]
  refine wCollectArgsH hext hl hm hdETy
    (fun m1 hm1 => by
      dsimp only [recEtaAfterCollect]; rw [ite_eq_left rfl]
      refine wFailH hext hl hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hle1 hm2 => ?_
      wcall hext (hl.u64VecFree_ok H1 R A Δ lps k 0#64 0 [] F m2 _ (fun h => absurd rfl h)
        (by simpa [bufA, bufF] using hm2) fun m3 hm3 =>
          hQ false 0#64 ec H1 m3 hle1.to_on (fun _ => hm3) fun hc => by cases hc))
    (fun data capB sz ind indE argEs argPtrs m1 hind0 hdz hszLt htok hsp hna hlenE hlenP hdInd
      hrInd hdenArgs hbf => ?_)
  dsimp only [recEtaAfterCollect]; rw [ite_eq_right hind0]
  have hFr1 : LkExtFramed (bufA A data capB) (bufF data capB argPtrs F) :=
    lkExtFramed_bufF hFr htok
  have hFreeErr : ∀ ec H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (invH H' R (bufA A data capB) Δ lps k ⋆ bufF data capB argPtrs F) m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
        (fun m'' => Q (false, 0#64, ec, ()) m'') m' := fun ec H' m' hle' hm' =>
    wVecFreeH hext hl htok hm' fun m'' hm'' =>
      hQ false 0#64 ec H' m'' hle' (fun _ => hm'') fun hc => by cases hc
  have hRetOrig : ∀ H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (invH H' R (bufA A data capB) Δ lps k ⋆ bufF data capB argPtrs F) m' →
      cInc Γc e (cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
        (fun m'' => Q (true, e, 0#32, ()) m'')) m' := fun H' m' hle' hm' => by
    have ⟨_, _, hnd', _, _, hR'⟩ := hl.inv_wf H' R (bufA A data capB) Δ lps k _ m' hm'
    have hre' : RcReach cfg H' R e := reach_mono_leOn hnd hR hle' hre
    wcall hext (hl.inc_ok H' R (bufA A data capB) Δ lps k e _ m' _ hm'
      (lkLiveObjAtH_of_rcReach hnd' hR' hre') fun m'' hm'' => ?_)
    have hleInc : LkHeapLeOn (RcReach cfg H R) H (H'.incAtN e 1) :=
      lkHeapLeOn_reach_trans hnd hR hle' (lkHeapLe_of_incAtN H' e 1).to_on
    exact wVecFreeH hext hl htok hm'' fun m3 hm3 =>
      hQ true e 0#32 (H'.incAtN e 1) m3 hleInc (fun hc => by cases hc) fun _ =>
        ⟨hm3, e', ⟨eE, liveExpr_step hleInc hre hdEE, htrEE⟩, heT⟩
  have ⟨hdEeq, _⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hna (htyEq.symm.trans hsp)
  subst hdEeq
  refine wTagExprH hext hl hbf hdInd fun it _ _ _ => ?_
  by_cases hit : it ≠ 4#32
  · rw [ite_eq_left hit]; exact hRetOrig H m1 (LkHeapLeOn.refl _ H) hbf
  · rw [ite_eq_right hit]
    wcall hext (hl.inductValCtors_ok H R (bufA A data capB) Δ lps k iv indV _ m1 _ hbf hiv
      fun ctors hcs hrcs _ => ?_)
    dsimp only; by_cases hcEmpty : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hcEmpty]; exact hRetOrig H m1 (LkHeapLeOn.refl _ H) hbf
    · rw [ite_eq_right hcEmpty]
      obtain ⟨_, _, ctorNm, cv, hctorsEq, hcvFind, _, _, hnfLt, hEtaRule⟩ := heta
      rw [hctorsEq] at hcs
      wcall hext (hl.listHead_ok H R (bufA A data capB) Δ lps k ctors ctorNm [] _ m1 _ hbf hcs
        fun cNmP hcNm hrcNm => ?_)
      have hrCNm : RcReach cfg H R cNmP :=
        reach_trans_sub (reach_trans_sub hriv hrcs) hrcNm
      refine wRecTcFindCinfoH hext hl hbf hcNm fun ctorCi H2 m2 hle2 hm2 hci => ?_
      dsimp only [recEtaAfterCtorCi]
      by_cases hci0 : ctorCi = 0#64
      · rw [ite_eq_left hci0]
        have ⟨_, _, hnd2, _, _, hR2⟩ := hl.inv_wf H2 R (bufA A data capB) Δ lps k _ m2 hm2
        have hrCNm2 : RcReach cfg H2 R cNmP := reach_mono_leOn hnd hR hle2.to_on hrCNm
        refine wFailH hext hl hm2 (Or.inl rfl) (Or.inl rfl)
          (lkLiveObjAtH_of_rcReach hnd2 hR2 hrCNm2) fun ec H3 m3 hle3 hm3 =>
            hFreeErr ec H3 m3 (LkHeapLe.trans hle2 hle3).to_on hm3
      · rw [ite_eq_right hci0]
        obtain ⟨ciV, haci, _, hfind, _⟩ := hci hci0
        rw [hcvFind] at hfind; injection hfind with hciEq; subst hciEq
        wcall hext (hl.cinfoIsCtor_ok H2 R (bufA A data capB) Δ lps k ctorCi (.ctorInfo cv) _ m2 _
          hm2 haci fun isC _ => ?_); dsimp only
        by_cases hisC : isC = 0#32
        · rw [ite_eq_left hisC]; exact hRetOrig H2 m2 hle2.to_on hm2
        · rw [ite_eq_right hisC]
          wcall hext (hl.cinfoVal_ok H2 R (bufA A data capB) Δ lps k ctorCi (.ctorInfo cv) _ m2 _
            hm2 haci fun ctorVal _ hcv _ _ => ?_)
          have hcvR := hcv cv rfl
          wcall hext (hl.ctorValNparams_ok H2 R (bufA A data capB) Δ lps k ctorVal cv _ m2 _ hm2
            hcvR fun npRaw hnpRaw => ?_)
          wcall hext (hl.natToU64Sat_ok H2 R (bufA A data capB) Δ lps k npRaw cv.numParams _ m2 _
            hm2 hnpRaw fun nparams hnpSat => ?_)
          wcall hext (hl.ctorValNfields_ok H2 R (bufA A data capB) Δ lps k ctorVal cv _ m2 _ hm2
            hcvR fun nfRaw hnfRaw => ?_)
          wcall hext (hl.natToU64Sat_ok H2 R (bufA A data capB) Δ lps k nfRaw cv.numFields _ m2 _
            hm2 hnfRaw fun nfields hnfSat => ?_)
          have hnfEq : nfields.toNat = cv.numFields := hnfSat.2 (by omega)
          have hdInd2 : LiveExprIn H2 ind (.const indV.toConstantVal.name usH) :=
            liveExprIn_mono hle2 hdInd
          refine wGetConstNmH hext hl hm2 hdInd2 fun iName hiNm hriNm => ?_
          refine wGetConstLvlsH hext hl hm2 hdInd2 fun lvls hlvls hrlvls _ => ?_
          have ⟨_, _, hnd2, _, _, hR2⟩ := hl.inv_wf H2 R (bufA A data capB) Δ lps k _ m2 hm2
          have hrCNm2 : RcReach cfg H2 R cNmP :=
            reach_mono_leOn hnd hR hle2.to_on hrCNm
          have hrInd2 : RcReach cfg H2 R ind :=
            reach_mono_leOn hnd hR hle2.to_on (reach_trans_sub hrty hrInd)
          have hrINm2 : RcReach cfg H2 R iName := reach_trans_sub hrInd2 hriNm
          have hrLvls2 : RcReach cfg H2 R lvls := reach_trans_sub hrInd2 hrlvls
          wcall hext (hl.inc_ok H2 R (bufA A data capB) Δ lps k cNmP _ m2 _ hm2
            (lkLiveObjAtH_of_rcReach hnd2 hR2 hrCNm2) fun m3 hm3 => ?_)
          let H3 := H2.incAtN cNmP 1
          have hle23 : H2 ⊆_heap H3 := lkHeapLe_of_incAtN H2 cNmP 1
          have ⟨_, _, hnd3, _, _, hR3⟩ :=
            hl.inv_wf H3 (rcAdd1 R cNmP) (bufA A data capB) Δ lps k _ m3 hm3
          have hrLvls3 : RcReach cfg H3 (rcAdd1 R cNmP) lvls :=
            reach_of_add1 (reach_mono_leOn hnd2 hR2 hle23.to_on hrLvls2)
          wcall hext (hl.inc_ok H3 (rcAdd1 R cNmP) (bufA A data capB) Δ lps k lvls _ m3 _ hm3
            (lkLiveObjAtH_of_rcReach hnd3 hR3 hrLvls3) fun m4 hm4 => ?_)
          let H4 := H3.incAtN lvls 1
          have hle24 : H2 ⊆_heap H4 := LkHeapLe.trans hle23 (lkHeapLe_of_incAtN H3 lvls 1)
          have hle04 : H ⊆_heap H4 := LkHeapLe.trans hle2 hle24
          wcall hext (hl.exprMkConst_ok H4 R (bufA A data capB) Δ lps k cNmP ctorNm lvls usH _
            m4 _ hFr1 hm4 (liveNameIn_mono hle04 hcNm) (liveLvlsIn_mono hle24 hlvls)
            fun cRaw H5 m5 hle5 hc0 hc1 => ?_)
          have hle05 : LkHeapLeOn (RcReach cfg H R) H H5 :=
            lkHeapLeOn_reach_trans hnd hR hle04.to_on hle5
          refine wAdoptExprH hext hl hc0
            (fun ec H6 m6 hle6 hm6 =>
              hFreeErr ec H6 m6 (lkHeapLeOn_reach_trans hnd hR hle05 hle6.to_on) hm6)
            (fun hcNe0 => ?_)
          obtain ⟨hm5, hdC5⟩ := hc1 hcNe0
          obtain ⟨hd', argVs, hlenV, htrHd, htrArgs, htyVeq⟩ :=
            trExprS_mkAppSpine_inv (hsp ▸ htrETy)
          cases htrHd with
          | const hls =>
            rename_i us'
            obtain ⟨hnpLe, fieldVs, hlenF, htrFlds, hEtaEq⟩ :=
              hEtaRule hwf hls htrEE (htyVeq ▸ heTy)
            have hnpEq : nparams.toNat = cv.numParams := hnpSat.2 (by omega)
            let cnt : BitVec 64 := if nparams.ult sz = true then nparams else sz
            have hcntEq : cnt.toNat = cv.numParams := by
              by_cases hlt : nparams.ult sz = true
              · simp [cnt, hlt, hnpEq]
              · have hge : sz.toNat ≤ nparams.toNat :=
                  (bv64_ult_false_iff nparams sz).mp (by cases h : nparams.ult sz <;> simp_all)
                have : sz.toNat = cv.numParams := by omega
                simp [cnt, hlt, this]
            wcall hext (hl.mkAppSlice_ok H5 R (bufA A data capB) Δ lps k cRaw (.const ctorNm usH)
              data capB argPtrs argEs 0#64 cnt F m5 _ hFr1 hm5
              (fun hd0 => List.eq_nil_of_length_eq_zero (by rw [hlenE, hdz hd0]; rfl))
              hdC5 (hlenP.trans hlenE.symm)
              (fun i hi => liveExpr_step hle05 (reach_trans_sub hrty (hdenArgs i (hlenE ▸ hi)).2)
                (hdenArgs i (hlenE ▸ hi)).1)
              (by simp [hcntEq]; omega) fun rRaw H6 m6 hle6 hr0 hr1 => ?_)
            have hle06 : LkHeapLeOn (RcReach cfg H R) H H6 :=
              lkHeapLeOn_reach_trans hnd hR hle05 hle6
            refine wAdoptExprH hext hl hr0
              (fun ec H7 m7 hle7 hm7 => by
                wcall hext (hl.dec_one_ok H7 R (bufA A data capB) Δ lps k _ m7 _ hm7 fun _ m8 hm8 =>
                  hFreeErr ec H7 m8 (lkHeapLeOn_reach_trans hnd hR hle06 hle7.to_on) hm8))
              (fun hrNe0 => ?_)
            obtain ⟨hm6, hdR6⟩ := hr1 hrNe0
            have hle26 : LkHeapLeOn (RcReach cfg H2 R) H2 H6 :=
              lkHeapLeOn_reach_trans hnd2 hR2
                (lkHeapLeOn_reach_trans hnd2 hR2 hle24.to_on hle5) hle6
            have hiNm6 : LiveNameIn H6 iName indV.toConstantVal.name :=
              liveName_step hle26 hrINm2 hiNm
            have hriNm6 : RcReach cfg H6 R iName :=
              reach_mono_leOn hnd2 hR2 hle26 hrINm2
            have he6 : LiveExprIn H6 e eE := liveExpr_step hle06 hre hdEE
            have hre6 : RcReach cfg H6 R e := reach_mono_leOn hnd hR hle06 hre
            have ⟨_, _, hnd6, _, _, hR6⟩ :=
              hl.inv_wf H6 (rcAdd1 R rRaw) (bufA A data capB) Δ lps k _ m6 hm6
            have hR6Base : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H6 p :=
              fun p hp => hR6 p (rcFSub R rRaw p hp)
            rw [hnfEq]
            refine expand_eta_loop_deep hl hext htok hFr1 hnd6 hR6Base hiNm6 hriNm6 he6 hre6 hnfLt
              (fun ec H7 m7 hle7 hm7 =>
                hFreeErr ec H7 m7 (lkHeapLeOn_reach_trans hnd hR hle06 hle7) hm7)
              (fun res H7 m7 hle7 hm7 hdRes =>
                wVecFreeH hext hl htok hm7 fun m8 hm8 =>
                  hQ true res 0#32 H7 m8 (lkHeapLeOn_reach_trans hnd hR hle06 hle7)
                    (fun hc => by cases hc) fun _ => ⟨hm8, ?_⟩)
              cv.numFields 0#64 rRaw H6 m6 (by simp) (LkHeapLeOn.refl _ H6) hm6
              (by simpa only [BitVec.toNat_ofNat, Nat.zero_mod, List.range_zero, List.map_nil,
                lkMkAppSpine, List.foldl_nil] using hdR6)
            have htrBase : TrExprS cfg.env cfg.lkenv lps Δ
                (lkMkAppSpine (.const ctorNm usH) ((argEs.drop 0).take cnt.toNat))
                (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take cv.numParams)) := by
              simpa only [hcntEq, List.drop_zero] using
                trExprS_mkAppSpine_slice hlenV 0 cnt.toNat (.const hls) htrArgs
            have htrFull : TrExprS cfg.env cfg.lkenv lps Δ
                (lkMkAppSpine (lkMkAppSpine (.const ctorNm usH) ((argEs.drop 0).take cnt.toNat))
                  ((List.range cv.numFields).map (fun j => .proj indV.toConstantVal.name j eE)))
                (VExpr.apps (.const (lkNameToVName ctorNm) us')
                  (argVs.take cv.numParams ++ fieldVs)) := by
              rw [VExpr.apps_append]
              refine trExprS_mkAppSpine (by simp [hlenF]) htrBase fun i hi => ?_
              have hi' : i < cv.numFields := by simpa using hi
              simpa only [List.getElem_map, List.getElem_range] using htrFlds i hi'
            exact ⟨_, ⟨_, hdRes, htrFull⟩, hmE.cast_defeq hwf hEtaEq heT⟩

/-! ## 3. Field 11: `to_cnstr_when_K_deep_wp` (`leanTcToCnstrWhenKSpec`) -/

/-- Field 11: heap-indexed `lean__tc_to_cnstr_when_K` (`leanTcToCnstrWhenKSpec`), guarded by
`IsKTargetInEnv` & `np.toNat = indV.numParams` — discharges `mk_nullary_cnstr`'s `HeadIsConstH`
guard via `wRecIsInductConstH` and exact `rcAdd1` RC accounting across all drops! -/
theorem to_cnstr_when_K_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H R A k Δ lps iv np e flags indV e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hiv : LiveInductValIn H iv indV) (hriv : RcReach cfg H R iv)
    (hkTgt : IsKTargetInEnv cfg.env cfg.lkenv indV) (hnp : np.toNat = indV.numParams)
    (hd : denVOfH cfg.env cfg.lkenv lps H Δ e e') (hre : RcReach cfg H R e)
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hMkNull : MkNullaryOkH cfg invH Γc k Δ lps)
    (hInf : LkInferOkH cfg invH Γc k Δ lps)
    (hWhnf : LkWhnfOkH cfg invH Γc k Δ lps)
    (hWhnfC : LkWhnfCoreOkH cfg invH Γc k Δ lps)
    (hDefEq : LkIsDefEqOkH cfg invH Γc k Δ lps)
    (hQ : ExpDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcToCnstrWhenKSpec Γc (cfg.rt, cfg.tc, iv, np, e, flags, ()) m Q
      (fun _ _ _ _ => False) := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  obtain ⟨eE, hdE, htrE⟩ := hd
  dsimp only [leanTcToCnstrWhenKSpec]
  refine wRecInferExtH hext hl hFr hm
    (fun hm' => hInf hFr hm' hdE hre fun _ => ⟨e', Aty, htrE, heT⟩)
    (fun ec H1 m1 hle1 hm1 => hQ false 0#64 ec H1 m1 hle1 (fun _ => hm1) fun hc => by cases hc)
    (fun eTy H1 m1 hle1 hm1 heTyPost => ?_)
  obtain ⟨eTyE, e1', eTy', u, hdETy, _, htrE1, htrETy, he1T, heTySort⟩ := heTyPost
  have ⟨_, _, hnd1, _, _, hR1⟩ := hl.inv_wf H1 (rcAdd1 R eTy) A Δ lps k F m1 hm1
  have heEq1 : cfg.env.IsDefEq lps.length Δ.toVCtx e' e1' Aty := hmE.tr_defeq hwf htrE htrE1 heT
  have heETy : cfg.env.HasType lps.length Δ.toVCtx e' eTy' :=
    (hmE.cast_defeq hwf (.symm heEq1) he1T).refl_r
  refine wRecWhnfMajorH hext hl hFr hm1
    (fun hm' => hWhnf hFr hm' ⟨eTyE, hdETy, htrETy⟩ (reach_add1_self eTy) heTySort)
    (fun hm' => hWhnfC hFr hm' ⟨eTyE, hdETy, htrETy⟩ (reach_add1_self eTy) heTySort)
    (fun ec H2 m2 hle2 hm2 => by
      have hle02 : LkHeapLeOn (RcReach cfg H R) H H2 :=
        lkHeapLeOn_reach_trans hnd hR hle1 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R eTy) hle2)
      have hdETy2 : LiveExprIn H2 eTy eTyE := liveExpr_step hle2 (reach_add1_self eTy) hdETy
      wcall hext (hl.dec_ok H2 R A Δ lps k eTy F m2 _ hFr hm2 (liveExprIn_liveObjAtH hdETy2)
        fun _ H3 m3 hle3 hm3 =>
          hQ false 0#64 ec H3 m3 (lkHeapLeOn_reach_trans hnd hR hle02 hle3)
            (fun _ => hm3) fun hc => by cases hc))
    (fun appType appTy' H2 m2 hle2 hm2 hdApp hdeqApp => ?_)
  obtain ⟨appTyE, hdAppE, htrAppE⟩ := hdApp
  have hle02 : LkHeapLeOn (RcReach cfg H R) H H2 :=
    lkHeapLeOn_reach_trans hnd hR hle1 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R eTy) hle2)
  have ⟨_, _, hnd2, _, _, hR2⟩ :=
    hl.inv_wf H2 (rcAdd1 (rcAdd1 R eTy) appType) A Δ lps k F m2 hm2
  have hR2eTy : ∀ p, rcSupp (rcFull cfg.R_env (rcAdd1 R eTy)) p → LkLiveObjAtH H2 p :=
    fun p hp => hR2 p (rcFSub _ appType p hp)
  have hR2Base : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H2 p :=
    fun p hp => hR2eTy p (rcFSub R eTy p hp)
  have hdETy2 : LiveExprIn H2 eTy eTyE := liveExpr_step hle2 (reach_add1_self eTy) hdETy
  have hiv2 : LiveInductValIn H2 iv indV := liveInductVal_step hle02 hriv hiv
  have hriv2 : RcReach cfg H2 R iv := reach_mono_leOn hnd hR hle02 hriv
  have heAppTy : cfg.env.HasType lps.length Δ.toVCtx e' appTy' := .defeq hdeqApp heETy
  dsimp only [recKAfterAppType]
  have hRetOrig : ∀ H' m',
      LkHeapLeOn (RcReach cfg H2 (rcAdd1 (rcAdd1 R eTy) appType)) H2 H' →
      (invH H' (rcAdd1 (rcAdd1 R eTy) appType) A Δ lps k ⋆ F) m' →
      cInc Γc e (cDec Γc cfg.rt appType (cDec Γc cfg.rt eTy
        (fun m'' => Q (true, e, 0#32, ()) m''))) m' := fun H' m' hle' hm' => by
    have hle0' : LkHeapLeOn (RcReach cfg H R) H H' :=
      lkHeapLeOn_reach_trans hnd hR hle02
        (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy p)
          (rc_le_add1 _ appType p)) hle')
    have ⟨_, _, hnd', _, _, hR'⟩ :=
      hl.inv_wf H' (rcAdd1 (rcAdd1 R eTy) appType) A Δ lps k F m' hm'
    have hR'Base : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H' p :=
      fun p hp => hR' p (rcFSub _ appType p (rcFSub R eTy p hp))
    have hre' : RcReach cfg H' R e := reach_mono_leOn hnd hR hle0' hre
    wcall hext (hl.inc_ok H' (rcAdd1 (rcAdd1 R eTy) appType) A Δ lps k e F m' _ hm'
      (lkLiveObjAtH_of_rcReach hnd' hR'Base hre') fun m3 hm3 => ?_)
    let H3 := H'.incAtN e 1
    have hleI : H' ⊆_heap H3 := lkHeapLe_of_incAtN H' e 1
    have hle03 : LkHeapLeOn (RcReach cfg H R) H H3 :=
      lkHeapLeOn_reach_trans hnd hR hle0' hleI.to_on
    have hm3' : (invH H3 (rcAdd1 (rcAdd1 (rcAdd1 R e) eTy) appType) A Δ lps k ⋆ F) m3 := by
      rw [rcAdd1_comm (rcAdd1 R eTy) appType e, rcAdd1_comm R eTy e] at hm3; exact hm3
    have hdApp3 : LiveExprIn H3 appType appTyE :=
      liveExprIn_mono hleI (liveExpr_step hle' (reach_add1_self appType) hdAppE)
    have hdETy3 : LiveExprIn H3 eTy eTyE :=
      liveExprIn_mono hleI (liveExpr_step hle' (reach_of_add1 (reach_add1_self eTy)) hdETy2)
    have ⟨_, _, hnd3, _, _, hR3⟩ :=
      hl.inv_wf H3 (rcAdd1 (rcAdd1 (rcAdd1 R e) eTy) appType) A Δ lps k F m3 hm3'
    have hR3' : ∀ p, rcSupp (rcFull cfg.R_env (rcAdd1 (rcAdd1 R e) eTy)) p → LkLiveObjAtH H3 p :=
      fun p hp => hR3 p (rcFSub _ appType p hp)
    wcall hext (hl.dec_ok H3 (rcAdd1 (rcAdd1 R e) eTy) A Δ lps k appType F m3 _ hFr hm3'
      (liveExprIn_liveObjAtH hdApp3) fun _ H4 m4 hle4 hm4 => ?_)
    have hdETy4 : LiveExprIn H4 eTy eTyE := liveExpr_step hle4 (reach_add1_self eTy) hdETy3
    have hle04 : LkHeapLeOn (RcReach cfg H R) H H4 :=
      lkHeapLeOn_reach_trans hnd hR hle03
        (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R e p)
          (rc_le_add1 _ eTy p)) hle4)
    wcall hext (hl.dec_ok H4 (rcAdd1 R e) A Δ lps k eTy F m4 _ hFr hm4
      (liveExprIn_liveObjAtH hdETy4) fun _ H5 m5 hle5 hm5 => ?_)
    have hle05 : LkHeapLeOn (RcReach cfg H R) H H5 :=
      lkHeapLeOn_reach_trans hnd hR hle04 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R e) hle5)
    exact hQ true e 0#32 H5 m5 hle05 (fun hc => by cases hc) fun _ =>
      ⟨hm5, e', ⟨eE, liveExpr_step hle05 hre hdE, htrE⟩, heT⟩
  wcall hext (hl.getAppFn_ok H2 (rcAdd1 (rcAdd1 R eTy) appType) A Δ lps k appType appTyE F m2 _
    hm2 hdAppE fun appTypeI hfn => ?_)
  rcases hfn with ⟨hdA, argsA, hspA, hdAppI, _, _⟩
  refine wRecIsInductConstH hext hl hm2 hiv2 hdAppI (hRetOrig H2 m2 (LkHeapLeOn.refl _ H2) hm2)
    fun us hhdEq => ?_
  have hHeadInd : HeadIsConstH H2 appType indV.toConstantVal.name :=
    ⟨us, argsA, by rw [← hhdEq, ← hspA]; exact hdAppE⟩
  dsimp only [recKAfterIndConst]
  refine cCall_intro (hMkNull hFr hm2 hiv2 (reach_of_add1 (reach_of_add1 hriv2)) hkTgt hnp hHeadInd
    ⟨appTyE, hdAppE, htrAppE⟩ (reach_add1_self appType) hdeqApp.refl_r
    fun ok hasV nc err H3 m3 hle3 hnc0 hnc1 => ?_); dsimp only
  have hle03 : LkHeapLeOn (RcReach cfg H R) H H3 :=
    lkHeapLeOn_reach_trans hnd hR hle02
      (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy p)
        (rc_le_add1 _ appType p)) hle3)
  have hdApp3 : LiveExprIn H3 appType appTyE := liveExpr_step hle3 (reach_add1_self appType) hdAppE
  have hdETy3 : LiveExprIn H3 eTy eTyE :=
    liveExpr_step hle3 (reach_of_add1 (reach_add1_self eTy)) hdETy2
  cases ok
  · simp only [↓reduceIte]
    have hm3 := hnc0 (Or.inl rfl)
    wcall hext (hl.dec_ok H3 (rcAdd1 R eTy) A Δ lps k appType F m3 _ hFr hm3
      (liveExprIn_liveObjAtH hdApp3) fun _ H4 m4 hle4 hm4 => ?_)
    have hle04 : LkHeapLeOn (RcReach cfg H R) H H4 :=
      lkHeapLeOn_reach_trans hnd hR hle03 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R eTy) hle4)
    have hdETy4 : LiveExprIn H4 eTy eTyE := liveExpr_step hle4 (reach_add1_self eTy) hdETy3
    wcall hext (hl.dec_ok H4 R A Δ lps k eTy F m4 _ hFr hm4 (liveExprIn_liveObjAtH hdETy4)
      fun _ H5 m5 hle5 hm5 =>
        hQ false 0#64 err H5 m5 (lkHeapLeOn_reach_trans hnd hR hle04 hle5)
          (fun _ => hm5) fun hc => by cases hc)
  · simp only [Bool.true_eq_false, ↓reduceIte]; cases hasV
    · simp only [↓reduceIte]; exact hRetOrig H3 m3 hle3 (hnc0 (Or.inr rfl))
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hm3, ncE, nc', T, hdNc3, htrNc, hncT, hKeq⟩ := hnc1 rfl rfl
      have ⟨_, _, hnd3, _, _, hR3⟩ :=
        hl.inv_wf H3 (rcAdd1 (rcAdd1 (rcAdd1 R eTy) appType) nc) A Δ lps k F m3 hm3
      refine wRecInferExtH hext hl hFr hm3
        (fun hm' => hInf hFr hm' hdNc3 (reach_add1_self nc) fun _ => ⟨nc', T, htrNc, hncT⟩)
        (fun ec H4 m4 hle4 hm4 => by
          have hle24 : LkHeapLeOn (RcReach cfg H2 (rcAdd1 (rcAdd1 R eTy) appType)) H2 H4 :=
            lkHeapLeOn_reach_trans hnd2 hR2 hle3 (lkHeapLeOn_rcReach_weaken (rc_le_add1 _ nc) hle4)
          have hle04 : LkHeapLeOn (RcReach cfg H R) H H4 :=
            lkHeapLeOn_reach_trans hnd hR hle02
              (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy p)
                (rc_le_add1 _ appType p)) hle24)
          have hdNc4 : LiveExprIn H4 nc ncE := liveExpr_step hle4 (reach_add1_self nc) hdNc3
          have hdApp4 : LiveExprIn H4 appType appTyE :=
            liveExpr_step hle24 (reach_add1_self appType) hdAppE
          have hdETy4 : LiveExprIn H4 eTy eTyE :=
            liveExpr_step hle24 (reach_of_add1 (reach_add1_self eTy)) hdETy2
          wcall hext (hl.dec_ok H4 (rcAdd1 (rcAdd1 R eTy) appType) A Δ lps k nc F m4 _ hFr hm4
            (liveExprIn_liveObjAtH hdNc4) fun _ H5 m5 hle5 hm5 => ?_)
          have hdApp5 : LiveExprIn H5 appType appTyE :=
            liveExpr_step hle5 (reach_add1_self appType) hdApp4
          have hdETy5 : LiveExprIn H5 eTy eTyE :=
            liveExpr_step hle5 (reach_of_add1 (reach_add1_self eTy)) hdETy4
          have hle05 : LkHeapLeOn (RcReach cfg H R) H H5 :=
            lkHeapLeOn_reach_trans hnd hR hle04
              (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy p)
                (rc_le_add1 _ appType p)) hle5)
          wcall hext (hl.dec_ok H5 (rcAdd1 R eTy) A Δ lps k appType F m5 _ hFr hm5
            (liveExprIn_liveObjAtH hdApp5) fun _ H6 m6 hle6 hm6 => ?_)
          have hdETy6 : LiveExprIn H6 eTy eTyE := liveExpr_step hle6 (reach_add1_self eTy) hdETy5
          have hle06 : LkHeapLeOn (RcReach cfg H R) H H6 :=
            lkHeapLeOn_reach_trans hnd hR hle05 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R eTy) hle6)
          wcall hext (hl.dec_ok H6 R A Δ lps k eTy F m6 _ hFr hm6
            (liveExprIn_liveObjAtH hdETy6) fun _ H7 m7 hle7 hm7 =>
              hQ false 0#64 ec H7 m7 (lkHeapLeOn_reach_trans hnd hR hle06 hle7)
                (fun _ => hm7) fun hc => by cases hc))
        (fun newTy H4 m4 hle4 hm4 hnewPost => ?_)
      obtain ⟨newTyE, nc1', newTy', u2, hdNewTy4, _, htrNc1, htrNewTy, hnc1T, hnewSort⟩ := hnewPost
      have hle24 : LkHeapLeOn (RcReach cfg H2 (rcAdd1 (rcAdd1 R eTy) appType)) H2 H4 :=
        lkHeapLeOn_reach_trans hnd2 hR2 hle3 (lkHeapLeOn_rcReach_weaken (rc_le_add1 _ nc) hle4)
      have hdApp4 : LiveExprIn H4 appType appTyE :=
        liveExpr_step hle24 (reach_add1_self appType) hdAppE
      have hdETy4 : LiveExprIn H4 eTy eTyE :=
        liveExpr_step hle24 (reach_of_add1 (reach_add1_self eTy)) hdETy2
      have hdNc4 : LiveExprIn H4 nc ncE := liveExpr_step hle4 (reach_add1_self nc) hdNc3
      have ⟨_, _, hnd4, _, _, hR4⟩ :=
        hl.inv_wf H4 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R eTy) appType) nc) newTy) A Δ lps k F m4 hm4
      refine wRecIsDefEqExtH hext hl hm4
        (fun hm' => hDefEq hFr hm' ⟨appTyE, hdApp4, htrAppE⟩ ⟨newTyE, hdNewTy4, htrNewTy⟩
          (reach_of_add1 (reach_of_add1 (reach_add1_self appType))) (reach_add1_self newTy)
          hdeqApp.refl_r ⟨_, hnewSort⟩)
        (fun ec H5 m5 hle5 hm5 => by
          have hdNew5 : LiveExprIn H5 newTy newTyE :=
            liveExpr_step hle5 (reach_add1_self newTy) hdNewTy4
          have hdNc5 : LiveExprIn H5 nc ncE :=
            liveExpr_step hle5 (reach_of_add1 (reach_add1_self nc)) hdNc4
          have hdApp5 : LiveExprIn H5 appType appTyE :=
            liveExpr_step hle5 (reach_of_add1 (reach_of_add1 (reach_add1_self appType))) hdApp4
          have hdETy5 : LiveExprIn H5 eTy eTyE :=
            liveExpr_step hle5
              (reach_of_add1 (reach_of_add1 (reach_of_add1 (reach_add1_self eTy)))) hdETy4
          have hle05 : LkHeapLeOn (RcReach cfg H R) H H5 :=
            lkHeapLeOn_reach_trans hnd hR hle02
              (lkHeapLeOn_reach_trans hnd2 hR2 hle24
                (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 _ nc p)
                  (rc_le_add1 _ newTy p)) hle5) |>
                lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy p)
                  (rc_le_add1 _ appType p)))
          wcall hext (hl.dec_ok H5 (rcAdd1 (rcAdd1 (rcAdd1 R eTy) appType) nc) A Δ lps k newTy F
            m5 _ hFr hm5 (liveExprIn_liveObjAtH hdNew5) fun _ H6 m6 hle6 hm6 => ?_)
          have hdNc6 : LiveExprIn H6 nc ncE := liveExpr_step hle6 (reach_add1_self nc) hdNc5
          have hdApp6 : LiveExprIn H6 appType appTyE :=
            liveExpr_step hle6 (reach_of_add1 (reach_add1_self appType)) hdApp5
          have hdETy6 : LiveExprIn H6 eTy eTyE :=
            liveExpr_step hle6 (reach_of_add1 (reach_of_add1 (reach_add1_self eTy))) hdETy5
          have hle06 : LkHeapLeOn (RcReach cfg H R) H H6 :=
            lkHeapLeOn_reach_trans hnd hR hle05
              (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy p)
                (Nat.le_trans (rc_le_add1 _ appType p) (rc_le_add1 _ nc p))) hle6)
          wcall hext (hl.dec_ok H6 (rcAdd1 (rcAdd1 R eTy) appType) A Δ lps k nc F m6 _ hFr hm6
            (liveExprIn_liveObjAtH hdNc6) fun _ H7 m7 hle7 hm7 => ?_)
          have hdApp7 : LiveExprIn H7 appType appTyE :=
            liveExpr_step hle7 (reach_add1_self appType) hdApp6
          have hdETy7 : LiveExprIn H7 eTy eTyE :=
            liveExpr_step hle7 (reach_of_add1 (reach_add1_self eTy)) hdETy6
          have hle07 : LkHeapLeOn (RcReach cfg H R) H H7 :=
            lkHeapLeOn_reach_trans hnd hR hle06
              (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy p)
                (rc_le_add1 _ appType p)) hle7)
          wcall hext (hl.dec_ok H7 (rcAdd1 R eTy) A Δ lps k appType F m7 _ hFr hm7
            (liveExprIn_liveObjAtH hdApp7) fun _ H8 m8 hle8 hm8 => ?_)
          have hdETy8 : LiveExprIn H8 eTy eTyE := liveExpr_step hle8 (reach_add1_self eTy) hdETy7
          have hle08 : LkHeapLeOn (RcReach cfg H R) H H8 :=
            lkHeapLeOn_reach_trans hnd hR hle07 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R eTy) hle8)
          wcall hext (hl.dec_ok H8 R A Δ lps k eTy F m8 _ hFr hm8
            (liveExprIn_liveObjAtH hdETy8) fun _ H9 m9 hle9 hm9 =>
              hQ false 0#64 ec H9 m9 (lkHeapLeOn_reach_trans hnd hR hle08 hle9)
                (fun _ => hm9) fun hc => by cases hc))
        (fun deq H5 m5 hle5 hm5 hdeq => ?_)
      have hdNew5 : LiveExprIn H5 newTy newTyE :=
        liveExpr_step hle5 (reach_add1_self newTy) hdNewTy4
      have hdNc5 : LiveExprIn H5 nc ncE :=
        liveExpr_step hle5 (reach_of_add1 (reach_add1_self nc)) hdNc4
      have hdApp5 : LiveExprIn H5 appType appTyE :=
        liveExpr_step hle5 (reach_of_add1 (reach_of_add1 (reach_add1_self appType))) hdApp4
      have hdETy5 : LiveExprIn H5 eTy eTyE :=
        liveExpr_step hle5
          (reach_of_add1 (reach_of_add1 (reach_of_add1 (reach_add1_self eTy)))) hdETy4
      have hle25 : LkHeapLeOn (RcReach cfg H2 (rcAdd1 (rcAdd1 R eTy) appType)) H2 H5 :=
        lkHeapLeOn_reach_trans hnd2 hR2 hle24
          (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 _ nc p)
            (rc_le_add1 _ newTy p)) hle5)
      have hle05 : LkHeapLeOn (RcReach cfg H R) H H5 :=
        lkHeapLeOn_reach_trans hnd hR hle02
          (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy p)
            (rc_le_add1 _ appType p)) hle25)
      cases deq
      · simp only [↓reduceIte]
        have ⟨_, _, hnd5, _, _, hR5⟩ :=
          hl.inv_wf H5 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R eTy) appType) nc) newTy) A Δ lps k F m5 hm5
        have hR5Base : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H5 p := fun p hp =>
          hR5 p (rcFSub _ newTy p (rcFSub _ nc p
            (rcFSub _ appType p (rcFSub R eTy p hp))))
        have hre5 : RcReach cfg H5 R e := reach_mono_leOn hnd hR hle05 hre
        wcall hext (hl.inc_ok H5 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R eTy) appType) nc) newTy)
          A Δ lps k e F m5 _ hm5 (lkLiveObjAtH_of_rcReach hnd5 hR5Base hre5) fun m6 hm6 => ?_)
        let H6 := H5.incAtN e 1
        have hleI : H5 ⊆_heap H6 := lkHeapLe_of_incAtN H5 e 1
        have hle06 : LkHeapLeOn (RcReach cfg H R) H H6 :=
          lkHeapLeOn_reach_trans hnd hR hle05 hleI.to_on
        have hm6' : (invH H6 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R e) eTy) appType) nc) newTy)
            A Δ lps k ⋆ F) m6 := by
          rw [rcAdd1_comm _ newTy e, rcAdd1_comm _ nc e, rcAdd1_comm _ appType e,
            rcAdd1_comm R eTy e] at hm6; exact hm6
        wcall hext (hl.dec_ok H6 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R e) eTy) appType) nc) A Δ lps k
          newTy F m6 _ hFr hm6' (liveExprIn_liveObjAtH (liveExprIn_mono hleI hdNew5))
          fun _ H7 m7 hle7 hm7 => ?_)
        have hdNc7 : LiveExprIn H7 nc ncE :=
          liveExpr_step hle7 (reach_add1_self nc) (liveExprIn_mono hleI hdNc5)
        have hdApp7 : LiveExprIn H7 appType appTyE :=
          liveExpr_step hle7 (reach_of_add1 (reach_add1_self appType)) (liveExprIn_mono hleI hdApp5)
        have hdETy7 : LiveExprIn H7 eTy eTyE :=
          liveExpr_step hle7 (reach_of_add1 (reach_of_add1 (reach_add1_self eTy)))
            (liveExprIn_mono hleI hdETy5)
        have hle07 : LkHeapLeOn (RcReach cfg H R) H H7 :=
          lkHeapLeOn_reach_trans hnd hR hle06
            (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R e p)
              (Nat.le_trans (rc_le_add1 _ eTy p)
                (Nat.le_trans (rc_le_add1 _ appType p) (rc_le_add1 _ nc p)))) hle7)
        wcall hext (hl.dec_ok H7 (rcAdd1 (rcAdd1 (rcAdd1 R e) eTy) appType) A Δ lps k nc F m7 _
          hFr hm7 (liveExprIn_liveObjAtH hdNc7) fun _ H8 m8 hle8 hm8 => ?_)
        have hdApp8 : LiveExprIn H8 appType appTyE :=
          liveExpr_step hle8 (reach_add1_self appType) hdApp7
        have hdETy8 : LiveExprIn H8 eTy eTyE :=
          liveExpr_step hle8 (reach_of_add1 (reach_add1_self eTy)) hdETy7
        have hle08 : LkHeapLeOn (RcReach cfg H R) H H8 :=
          lkHeapLeOn_reach_trans hnd hR hle07
            (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R e p)
              (Nat.le_trans (rc_le_add1 _ eTy p) (rc_le_add1 _ appType p))) hle8)
        wcall hext (hl.dec_ok H8 (rcAdd1 (rcAdd1 R e) eTy) A Δ lps k appType F m8 _ hFr hm8
          (liveExprIn_liveObjAtH hdApp8) fun _ H9 m9 hle9 hm9 => ?_)
        have hdETy9 : LiveExprIn H9 eTy eTyE := liveExpr_step hle9 (reach_add1_self eTy) hdETy8
        have hle09 : LkHeapLeOn (RcReach cfg H R) H H9 :=
          lkHeapLeOn_reach_trans hnd hR hle08
            (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R e p)
              (rc_le_add1 _ eTy p)) hle9)
        wcall hext (hl.dec_ok H9 (rcAdd1 R e) A Δ lps k eTy F m9 _ hFr hm9
          (liveExprIn_liveObjAtH hdETy9) fun _ H10 m10 hle10 hm10 => ?_)
        have hle010 : LkHeapLeOn (RcReach cfg H R) H H10 :=
          lkHeapLeOn_reach_trans hnd hR hle09 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R e) hle10)
        exact hQ true e 0#32 H10 m10 hle010 (fun hc => by cases hc) fun _ =>
          ⟨hm10, e', ⟨eE, liveExpr_step hle010 hre hdE, htrE⟩, heT⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        wcall hext (hl.dec_ok H5 (rcAdd1 (rcAdd1 (rcAdd1 R eTy) appType) nc) A Δ lps k newTy F
          m5 _ hFr hm5 (liveExprIn_liveObjAtH hdNew5) fun _ H6 m6 hle6 hm6 => ?_)
        have hdNc6 : LiveExprIn H6 nc ncE := liveExpr_step hle6 (reach_add1_self nc) hdNc5
        have hdApp6 : LiveExprIn H6 appType appTyE :=
          liveExpr_step hle6 (reach_of_add1 (reach_add1_self appType)) hdApp5
        have hdETy6 : LiveExprIn H6 eTy eTyE :=
          liveExpr_step hle6 (reach_of_add1 (reach_of_add1 (reach_add1_self eTy))) hdETy5
        have hle06 : LkHeapLeOn (RcReach cfg H R) H H6 :=
          lkHeapLeOn_reach_trans hnd hR hle05
            (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy p)
              (Nat.le_trans (rc_le_add1 _ appType p) (rc_le_add1 _ nc p))) hle6)
        have hm6' : (invH H6 (rcAdd1 (rcAdd1 (rcAdd1 R nc) eTy) appType) A Δ lps k ⋆ F) m6 := by
          rw [rcAdd1_comm _ appType nc, rcAdd1_comm R eTy nc] at hm6; exact hm6
        wcall hext (hl.dec_ok H6 (rcAdd1 (rcAdd1 R nc) eTy) A Δ lps k appType F m6 _ hFr hm6'
          (liveExprIn_liveObjAtH hdApp6) fun _ H7 m7 hle7 hm7 => ?_)
        have hdNc7 : LiveExprIn H7 nc ncE :=
          liveExpr_step hle7 (reach_of_add1 (reach_add1_self nc)) hdNc6
        have hdETy7 : LiveExprIn H7 eTy eTyE := liveExpr_step hle7 (reach_add1_self eTy) hdETy6
        have hle07 : LkHeapLeOn (RcReach cfg H R) H H7 :=
          lkHeapLeOn_reach_trans hnd hR hle06
            (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R nc p)
              (rc_le_add1 _ eTy p)) hle7)
        wcall hext (hl.dec_ok H7 (rcAdd1 R nc) A Δ lps k eTy F m7 _ hFr hm7
          (liveExprIn_liveObjAtH hdETy7) fun _ H8 m8 hle8 hm8 => ?_)
        have hdNc8 : LiveExprIn H8 nc ncE := liveExpr_step hle8 (reach_add1_self nc) hdNc7
        have hle08 : LkHeapLeOn (RcReach cfg H R) H H8 :=
          lkHeapLeOn_reach_trans hnd hR hle07 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R nc) hle8)
        refine hQ true nc 0#32 H8 m8 hle08 (fun hc => by cases hc) fun _ => ⟨hm8, ?_⟩
        have hAppNew := hdeq rfl
        have hncEq : cfg.env.IsDefEq lps.length Δ.toVCtx nc' nc1' T :=
          hmE.tr_defeq hwf htrNc htrNc1 hncT
        obtain ⟨w2, hNewT⟩ := hmE.type_uniq hwf hnc1T hncEq.refl_r
        have hNewTU : cfg.env.IsDefEq lps.length Δ.toVCtx newTy' T (.sort u) :=
          hmE.cast_defeq hwf hNewT hAppNew.refl_r
        have hENc := hKeq e' u heAppTy (.trans hAppNew hNewTU)
        exact ⟨nc', ⟨ncE, hdNc8, htrNc⟩, hmE.cast_defeq hwf hENc heT⟩

/-! ## 4. Field 12: `to_cnstr_when_structure_deep_wp` (`leanTcToCnstrWhenStructureSpec`) -/

/-- Field 12: heap-indexed `lean__tc_to_cnstr_when_structure` (`leanTcToCnstrWhenStructureSpec`),
guarded by `LiveInductValIn H iv indV` in `cfg.lkenv` — discharges BOTH `IsEtaStructInEnv` &
`HeadIsConstH` for `lean__tc_expand_eta_struct` with exact `rcAdd1` RC accounting! -/
theorem to_cnstr_when_structure_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H R A k Δ lps iv e flags indV e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hiv : LiveInductValIn H iv indV) (hriv : RcReach cfg H R iv)
    (hfindIv : cfg.lkenv.find? indV.toConstantVal.name = some (.inductInfo indV))
    (hd : denVOfH cfg.env cfg.lkenv lps H Δ e e') (hre : RcReach cfg H R e)
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hEta : ExpandEtaOkH cfg invH Γc k Δ lps)
    (hInf : LkInferOkH cfg invH Γc k Δ lps)
    (hWhnf : LkWhnfOkH cfg invH Γc k Δ lps)
    (hWhnfC : LkWhnfCoreOkH cfg invH Γc k Δ lps)
    (hQ : ExpDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcToCnstrWhenStructureSpec Γc (cfg.rt, cfg.tc, iv, e, flags, ()) m Q
      (fun _ _ _ _ => False) := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  obtain ⟨eE, hdE, htrE⟩ := hd
  have hRetE : ∀ H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' →
      cInc Γc e (fun m'' => Q (true, e, 0#32, ()) m'') m' := fun H' m' hle' hm' => by
    have ⟨_, _, hnd', _, _, hR'⟩ := hl.inv_wf H' R A Δ lps k F m' hm'
    have hre' : RcReach cfg H' R e := reach_mono_leOn hnd hR hle'.to_on hre
    wcall hext (hl.inc_ok H' R A Δ lps k e F m' _ hm'
      (lkLiveObjAtH_of_rcReach hnd' hR' hre') fun m'' hm'' =>
        hQ true e 0#32 (H'.incAtN e 1) m'' (LkHeapLe.trans hle' (lkHeapLe_of_incAtN H' e 1)).to_on
          (fun hc => by cases hc) fun _ =>
            ⟨hm'', e', ⟨eE, liveExprIn_mono (LkHeapLe.trans hle' (lkHeapLe_of_incAtN H' e 1)) hdE,
              htrE⟩, heT⟩)
  dsimp only [leanTcToCnstrWhenStructureSpec]
  wcall hext (hl.inductValHasEta_ok H R A Δ lps k iv indV F m _ hm hiv fun heta hhasEta => ?_)
  dsimp only; by_cases hhe : heta = 0#32
  · rw [ite_eq_left hhe]; exact hRetE H m (LkHeapLe.refl H) hm
  · rw [ite_eq_right hhe]
    have hEtaStruct : IsEtaStructInEnv cfg.env cfg.lkenv indV :=
      hr.ind_has_eta hfindIv (hhasEta hhe)
    wcall hext (hl.isCtorApp_ok H R A Δ lps k e eE F m _ hm hdE fun ica H1 m1 hle1 hm1 => ?_)
    dsimp only; by_cases hica : ica ≠ 0#32
    · rw [ite_eq_left hica]; exact hRetE H1 m1 hle1 hm1
    · rw [ite_eq_right hica]
      have hdE1 : LiveExprIn H1 e eE := liveExprIn_mono hle1 hdE
      have hre1 : RcReach cfg H1 R e := reach_mono_leOn hnd hR hle1.to_on hre
      refine wRecInferExtH hext hl hFr hm1
        (fun hm' => hInf hFr hm' hdE1 hre1 fun _ => ⟨e', Aty, htrE, heT⟩)
        (fun ec H2 m2 hle2 hm2 =>
          hQ false 0#64 ec H2 m2 (lkHeapLeOn_reach_trans hnd hR hle1.to_on hle2)
            (fun _ => hm2) fun hc => by cases hc)
        (fun eTy0 H2 m2 hle2 hm2 hty0Post => ?_)
      obtain ⟨eTy0E, e1', eTy0', u, hdETy0, _, htrE1, htrETy0, he1T, heTy0Sort⟩ := hty0Post
      have hle02 : LkHeapLeOn (RcReach cfg H R) H H2 :=
        lkHeapLeOn_reach_trans hnd hR hle1.to_on hle2
      have heEq1 : cfg.env.IsDefEq lps.length Δ.toVCtx e' e1' Aty := hmE.tr_defeq hwf htrE htrE1 heT
      have heETy0 : cfg.env.HasType lps.length Δ.toVCtx e' eTy0' :=
        (hmE.cast_defeq hwf (.symm heEq1) he1T).refl_r
      refine wRecWhnfMajorH hext hl hFr hm2
        (fun hm' => hWhnf hFr hm' ⟨eTy0E, hdETy0, htrETy0⟩ (reach_add1_self eTy0) heTy0Sort)
        (fun hm' => hWhnfC hFr hm' ⟨eTy0E, hdETy0, htrETy0⟩ (reach_add1_self eTy0) heTy0Sort)
        (fun ec H3 m3 hle3 hm3 => by
          have hle03 : LkHeapLeOn (RcReach cfg H R) H H3 :=
            lkHeapLeOn_reach_trans hnd hR hle02 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R eTy0) hle3)
          have hdETy03 : LiveExprIn H3 eTy0 eTy0E :=
            liveExpr_step hle3 (reach_add1_self eTy0) hdETy0
          wcall hext (hl.dec_ok H3 R A Δ lps k eTy0 F m3 _ hFr hm3
            (liveExprIn_liveObjAtH hdETy03) fun _ H4 m4 hle4 hm4 =>
              hQ false 0#64 ec H4 m4 (lkHeapLeOn_reach_trans hnd hR hle03 hle4)
                (fun _ => hm4) fun hc => by cases hc))
        (fun eType eType' H3 m3 hle3 hm3 hdEType hdeqEType => ?_)
      obtain ⟨eTypeE, hdETypeE, htrETypeE⟩ := hdEType
      have hle03 : LkHeapLeOn (RcReach cfg H R) H H3 :=
        lkHeapLeOn_reach_trans hnd hR hle02 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R eTy0) hle3)
      have ⟨_, _, hnd3, _, _, hR3⟩ :=
        hl.inv_wf H3 (rcAdd1 (rcAdd1 R eTy0) eType) A Δ lps k F m3 hm3
      have hR3Base : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H3 p :=
        fun p hp => hR3 p (rcFSub _ eType p (rcFSub R eTy0 p hp))
      have hdETy03 : LiveExprIn H3 eTy0 eTy0E := liveExpr_step hle3 (reach_add1_self eTy0) hdETy0
      have hiv3 : LiveInductValIn H3 iv indV := liveInductVal_step hle03 hriv hiv
      have hriv3 : RcReach cfg H3 R iv := reach_mono_leOn hnd hR hle03 hriv
      have hdE3 : LiveExprIn H3 e eE := liveExpr_step hle03 hre hdE
      have hre3 : RcReach cfg H3 R e := reach_mono_leOn hnd hR hle03 hre
      have heEType : cfg.env.HasType lps.length Δ.toVCtx e' eType' := .defeq hdeqEType heETy0
      dsimp only [recStructAfterEType]
      have hRetOrig : cInc Γc e (cDec Γc cfg.rt eType (cDec Γc cfg.rt eTy0
          (fun m'' => Q (true, e, 0#32, ()) m''))) m3 := by
        wcall hext (hl.inc_ok H3 (rcAdd1 (rcAdd1 R eTy0) eType) A Δ lps k e F m3 _ hm3
          (lkLiveObjAtH_of_rcReach hnd3 hR3Base hre3) fun m4 hm4 => ?_)
        let H4 := H3.incAtN e 1
        have hleI : H3 ⊆_heap H4 := lkHeapLe_of_incAtN H3 e 1
        have hle04 : LkHeapLeOn (RcReach cfg H R) H H4 :=
          lkHeapLeOn_reach_trans hnd hR hle03 hleI.to_on
        have hm4' : (invH H4 (rcAdd1 (rcAdd1 (rcAdd1 R e) eTy0) eType) A Δ lps k ⋆ F) m4 := by
          rw [rcAdd1_comm _ eType e, rcAdd1_comm R eTy0 e] at hm4; exact hm4
        wcall hext (hl.dec_ok H4 (rcAdd1 (rcAdd1 R e) eTy0) A Δ lps k eType F m4 _ hFr hm4'
          (liveExprIn_liveObjAtH (liveExprIn_mono hleI hdETypeE)) fun _ H5 m5 hle5 hm5 => ?_)
        have hdETy05 : LiveExprIn H5 eTy0 eTy0E :=
          liveExpr_step hle5 (reach_add1_self eTy0) (liveExprIn_mono hleI hdETy03)
        have hle05 : LkHeapLeOn (RcReach cfg H R) H H5 :=
          lkHeapLeOn_reach_trans hnd hR hle04
            (lkHeapLeOn_rcReach_weaken
              (fun p => Nat.le_trans (rc_le_add1 R e p) (rc_le_add1 _ eTy0 p))
              hle5)
        wcall hext (hl.dec_ok H5 (rcAdd1 R e) A Δ lps k eTy0 F m5 _ hFr hm5
          (liveExprIn_liveObjAtH hdETy05) fun _ H6 m6 hle6 hm6 => ?_)
        have hle06 : LkHeapLeOn (RcReach cfg H R) H H6 :=
          lkHeapLeOn_reach_trans hnd hR hle05 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R e) hle6)
        exact hQ true e 0#32 H6 m6 hle06 (fun hc => by cases hc) fun _ =>
          ⟨hm6, e', ⟨eE, liveExpr_step hle06 hre hdE, htrE⟩, heT⟩
      wcall hext (hl.getAppFn_ok H3 (rcAdd1 (rcAdd1 R eTy0) eType) A Δ lps k eType eTypeE F m3 _
        hm3 hdETypeE fun fn hfn => ?_)
      rcases hfn with ⟨hdF, argsF, hspF, hdFn, _, _⟩
      refine wRecIsInductConstH hext hl hm3 hiv3 hdFn hRetOrig fun us hhdEq => ?_
      have hHeadInd : HeadIsConstH H3 eType indV.toConstantVal.name :=
        ⟨us, argsF, by rw [← hhdEq, ← hspF]; exact hdETypeE⟩
      refine cCall_intro (hEta hFr hm3 hiv3 (reach_of_add1 (reach_of_add1 hriv3)) hEtaStruct
        hHeadInd ⟨eTypeE, hdETypeE, htrETypeE⟩ (reach_add1_self eType) ⟨eE, hdE3, htrE⟩
        (reach_of_add1 (reach_of_add1 hre3)) heEType heT fun ok r err H4 m4 hle4 hr0 hr1 => ?_)
      have hle04 : LkHeapLeOn (RcReach cfg H R) H H4 :=
        lkHeapLeOn_reach_trans hnd hR hle03
          (lkHeapLeOn_rcReach_weaken (fun p => Nat.le_trans (rc_le_add1 R eTy0 p)
            (rc_le_add1 _ eType p)) hle4)
      have hdEType4 : LiveExprIn H4 eType eTypeE :=
        liveExpr_step hle4 (reach_add1_self eType) hdETypeE
      have hdETy04 : LiveExprIn H4 eTy0 eTy0E :=
        liveExpr_step hle4 (reach_of_add1 (reach_add1_self eTy0)) hdETy03
      cases ok
      · have hm4 := hr0 rfl
        wcall hext (hl.dec_ok H4 (rcAdd1 R eTy0) A Δ lps k eType F m4 _ hFr hm4
          (liveExprIn_liveObjAtH hdEType4) fun _ H5 m5 hle5 hm5 => ?_)
        have hdETy05 : LiveExprIn H5 eTy0 eTy0E := liveExpr_step hle5 (reach_add1_self eTy0) hdETy04
        have hle05 : LkHeapLeOn (RcReach cfg H R) H H5 :=
          lkHeapLeOn_reach_trans hnd hR hle04 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R eTy0) hle5)
        wcall hext (hl.dec_ok H5 R A Δ lps k eTy0 F m5 _ hFr hm5
          (liveExprIn_liveObjAtH hdETy05) fun _ H6 m6 hle6 hm6 =>
            hQ false r err H6 m6 (lkHeapLeOn_reach_trans hnd hR hle05 hle6)
              (fun _ => hm6) fun hc => by cases hc)
      · obtain ⟨hm4, r', ⟨rE, hdr4, htrR⟩, hdeqR⟩ := hr1 rfl
        have hm4' : (invH H4 (rcAdd1 (rcAdd1 (rcAdd1 R r) eTy0) eType) A Δ lps k ⋆ F) m4 := by
          rw [rcAdd1_comm _ eType r, rcAdd1_comm R eTy0 r] at hm4; exact hm4
        wcall hext (hl.dec_ok H4 (rcAdd1 (rcAdd1 R r) eTy0) A Δ lps k eType F m4 _ hFr hm4'
          (liveExprIn_liveObjAtH hdEType4) fun _ H5 m5 hle5 hm5 => ?_)
        have hdETy05 : LiveExprIn H5 eTy0 eTy0E := liveExpr_step hle5 (reach_add1_self eTy0) hdETy04
        have hdr5 : LiveExprIn H5 r rE :=
          liveExpr_step hle5 (reach_of_add1 (reach_add1_self r)) hdr4
        have hle05 : LkHeapLeOn (RcReach cfg H R) H H5 :=
          lkHeapLeOn_reach_trans hnd hR hle04
            (lkHeapLeOn_rcReach_weaken
              (fun p => Nat.le_trans (rc_le_add1 R r p) (rc_le_add1 _ eTy0 p))
              hle5)
        wcall hext (hl.dec_ok H5 (rcAdd1 R r) A Δ lps k eTy0 F m5 _ hFr hm5
          (liveExprIn_liveObjAtH hdETy05) fun _ H6 m6 hle6 hm6 => ?_)
        have hdr6 : LiveExprIn H6 r rE := liveExpr_step hle6 (reach_add1_self r) hdr5
        have hle06 : LkHeapLeOn (RcReach cfg H R) H H6 :=
          lkHeapLeOn_reach_trans hnd hR hle05 (lkHeapLeOn_rcReach_weaken (rc_le_add1 R r) hle6)
        exact hQ true r err H6 m6 hle06 (fun hc => by cases hc) fun _ =>
          ⟨hm6, r', ⟨rE, hdr6, htrR⟩, hdeqR⟩

end

/-! ## `std3` Axiom Hygiene Guards (100% of Public Declarations) -/

#assert_std3 mk_nullary_cnstr_deep_wp
#assert_std3 expand_eta_struct_deep_wp
#assert_std3 to_cnstr_when_K_deep_wp
#assert_std3 to_cnstr_when_structure_deep_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec2

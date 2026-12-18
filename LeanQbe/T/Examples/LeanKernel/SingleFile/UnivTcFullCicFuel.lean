/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Rank-0 Fuel-Cut Step Proofs #1 & #2 (`SingleFile/UnivTcFullCicFuel`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Rank-0 `fuelCut` step proofs:
- `fuelCut_inferTypeCoreH` (runtime `lkExprLC` discharge via `hasLooseBvars_ok` + `ConsumingStep1H`
  on `lk_level_mk_succ` / `lk_expr_mk_sort`!),
- `fuelCut_inferTypeCore_sortH` (`.sort` / `mdata`-wrapped `.sort` fast-path with zero `InBound`!),
- `fuelCut_whnfCoreCachedH` (`whnf_core_cached` with `FreshOwnedH` + LIFO handle drops!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicFuel

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicFuel leaked arch imports: {arch.toList}"

private theorem ext_mem_by_anyHF (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_extHF {Γext : Env} {k : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext k) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_anyHF _ hex) h

local macro "ecall2" h:term : tactic =>
  `(tactic| (refine cCall_extHF ($h) (by decide)))

local macro "mlist2" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem borrowStepH_refl_2 (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

private theorem tcInferPostCastB_liveExpr {InBound bud env oc lkenv lps v H Δ eE r}
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    ∃ rE, LiveExprIn H r rE :=
  let ⟨rE, _, _, _, hdr, _⟩ := h; ⟨rE, hdr⟩

private theorem tcInferPostCastB_liveObjAtH {InBound bud env oc lkenv lps v H Δ eE r}
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) : LkLiveObjAtH H r :=
  let ⟨_, hdr⟩ := tcInferPostCastB_liveExpr h; liveExprIn_liveObjAtH hdr

public section
/-! ## 4. Rank-0 `fuelCut` Step Proofs #1 (`infer_type_core`) & #2 (`whnf_core_cached`) -/

/-- **Rank-0 `fuelCut` Step Proof #1 (`lean__tc_infer_type_core`, Wave-C Heap+Frame + 19-Rule):**
- Discharges `lkExprLC eE` AT RUNTIME via `hasLooseBvars_ok` + `lkExprLC_of_live_data_zero`!
- Uses `ConsumingStep1H` (`consumingStep1H_comp_fresh`) on `lk_level_mk_succ` + `lk_expr_mk_sort`
  for OOM-safe owned-ref stealing on the `.sort uE` arm! -/
theorem fuelCut_inferTypeCoreH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hprev : ∀ fl' < fl, TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl')
    {H S Fr k Δ lps e io eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (_hlc : io = true → lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist2
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_type_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferTypeCoreSpec]
  ecall2 hs.hasLooseBvars_ok H Fr Δ lps k e eE m _ hm hd fun hlb m1 hm1 hlb0Fn => ?_; dsimp only
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0]
    exact fullFailH hs hm1 hfp (liveExprIn_liveObjAtH hd) (Or.inl rfl) (Or.inl rfl)
      fun ec H' m' hbr' hm' => hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc
  · rw [ite_eq_right hlb0]
    have hlcE : lkExprLC eE := lkExprLC_of_live_data_zero hd (hlb0Fn (Classical.not_not.mp hlb0))
    dsimp only [scopedRecDepthEnter]
    obtain ⟨err0, Re0, hme0⟩ := hs.inv_err H Fr Δ lps k m1 hm1
    refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
    by_cases herr0 : err0 ≠ 0#32
    · rw [ite_eq_left herr0]
      exact fullErrCodeH hs hm1 hfp fun ec H' m' hbr' hm' =>
        hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc
    · rw [ite_eq_right herr0]
      obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec H Fr Δ lps k m1 hm1
      refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
      by_cases hult : rd.ult maxRd = false
      · rw [ite_eq_left hult]
        ecall2 hs.setErr_ok H S Fr Δ lps k 14#32 0#64 0#64 0#64 m1 _ hm1 hfp
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H2 m2 hbr2 hm2 =>
          fullErrCodeH hs hm2 (liveFootprint_mono_on hfp hbr2.1) fun ec H' m' hbr' hm' =>
            hQ false 0#64 ec H' m' (borrowStepH_trans hbr2 hbr') hm' fun hc => by cases hc
      · rw [ite_eq_right hult]
        have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
        by_cases hfl0 : flV = 0#64
        · rw [ite_eq_left hfl0]
          ecall2 hs.setErr_ok H S Fr Δ lps k 17#32 0#64 0#64 0#64 m1 _ hm1 hfp
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H2 m2 hbr2 hm2 =>
            fullErrCodeH hs hm2 (liveFootprint_mono_on hfp hbr2.1) fun ec H' m' hbr' hm' =>
              hQ false 0#64 ec H' m' (borrowStepH_trans hbr2 hbr') hm' fun hc => by cases hc
        · rw [ite_eq_right hfl0]; intro m2 hm2
          have hflpos : 0 < flV.toNat := by
            have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
          cases k with
          | zero => omega
          | succ f =>
            have hff : f < fl := by omega
            have hpf := hprev f hff
            have hm2f : invH H Fr Δ lps f m2 := hs.inv_mono (by omega) (hokR hultT hfl0 m2 hm2)
            ecall2 hs.syncEnv_ok H Fr Δ lps f m2 _ hm2f fun m3 hm3 => ?_
            obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H Fr Δ lps f m3 hm3
            refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
            dsimp only [leanTcInferCoreCache]
            have honErr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps f m' →
                scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m' :=
              fun ec H' m' hbr' hm' => fullRecDepthExitH hs hm' fun m'' hm'' =>
                hQ false 0#64 ec H' m'' hbr' (hs.inv_mono (Nat.le_succ f) hm'')
                  fun hc => by cases hc
            have honErrR : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps f m' →
                cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                  (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
              fun ec H' m' hbr' hm' => by
                ecall2 hs.dec_scalar_ok H' Fr Δ lps f m' _ hm' fun _ m'' hm'' =>
                  honErr ec H' m'' hbr' hm''
            have hafterR : ∀ r H' m', FreshOwnedH H H' S r → invH H' Fr Δ lps f m' →
                TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r →
                cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                  "lk_expr_map_insert" t5 i32
                  (rt, pool, if io = true then st + 64#64 else st + 40#64, e, r, ())
                  (fun ins m5 =>
                    if ins = 2#32 then
                      mTcFailOom (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) tc
                        (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt r
                          (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                    else scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m' :=
              fun r H' m' hfrR hm' hpost => by
                obtain ⟨rE, hdrE⟩ := tcInferPostCastB_liveExpr hpost
                have hfp' := liveFootprint_mono_on hfp hfrR.1.1
                let Sr := HeapReach H' (fun p => S p ∨ p = r)
                have hfpSr : LiveFootprint H' Sr :=
                  liveFootprint_reach (hs.inv_noDangling hm') fun p hp =>
                    hp.elim (hfp'.2 p) (· ▸ liveExprIn_liveObjAtH hdrE)
                have hSsubR : ∀ p, S p → Sr p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                have hRIn : Sr r := TwoZoneReach.root (Or.inr rfl)
                ecall2 hs.mapInsert_ok H' Sr Fr Δ lps f _ e eE r rE m' _ hm' hfpSr
                  (liveExprIn_mono_on hfrR.1.1 hfp.1 hSe hd) hdrE
                  (by cases io
                      · exact Or.inl ⟨rfl, hv, hpost⟩
                      · exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨hv, hpost⟩⟩))
                  fun (ins, ()) H5 m5 hbr5 hm5 => ?_
                have hfrR5 := freshOwnedH_comp_borrow hfp hSsubR hRIn (hs.inv_wf hm5)
                  (hs.inv_noDangling hm5) hfrR hbr5
                dsimp only; by_cases hi2 : ins = 2#32
                · rw [ite_eq_left hi2]
                  refine fullFailH hs hm5 (liveFootprint_mono_on hfpSr hbr5.1)
                    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H6' m6 hbr6' hm6 => ?_
                  have hfrR6 := freshOwnedH_comp_borrow hfp hSsubR hRIn (hs.inv_wf hm6)
                    (hs.inv_noDangling hm6) hfrR (borrowStepH_trans hbr5 hbr6')
                  ecall2 hs.dec_drop_ok H6' S Fr Δ lps f r m6 _ hm6
                    (liveFootprint_mono_on hfp hfrR6.1.1) hfrR6.2.1 fun _ H7 m7 hst7 hm7 =>
                      honErr ec H7 m7
                        (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                          (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrR6 hst7) hm7
                · rw [ite_eq_right hi2]
                  exact fullRecDepthExitH hs hm5 fun m6 hm6 =>
                    hQ true r 0#32 H5 m6 hfrR5.1 (hs.inv_mono (Nat.le_succ f) hm6) fun _ =>
                      ⟨hfrR5, f, Nat.lt_succ_self f, hm6, hpost.mono_on hbr5.1 hfpSr.1 hRIn⟩
            have hafterT : ∀ (res : Tup Val tExpE) H' m', BorrowStepH S H H' →
                invH H' Fr Δ lps f m' →
                (res.1 = true → FreshOwnedH H H' S res.2.1 ∧
                  TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE res.2.1) →
                (if res.1 = false then
                  cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                    (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, res.2.2.1, ()) m'')) m'
                 else cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                  (fun m4 => cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                    "lk_expr_map_insert" t5 i32
                    (rt, pool, if io = true then st + 64#64 else st + 40#64, e, res.2.1, ())
                    (fun ins m5 =>
                      if ins = 2#32 then
                        mTcFailOom (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) tc
                          (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                            rt res.2.1 (scopedRecDepthExit tc
                              (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                      else scopedRecDepthExit tc (fun m'' => Q (true, res.2.1, 0#32, ()) m'') m5)
                    m4) m') := fun ⟨okT, rT, errT, ⟨⟩⟩ H' m' hbr' hm' hr => by
              cases okT
              · simp only [↓reduceIte]; exact honErrR errT H' m' hbr' hm'
              · simp only [Bool.true_eq_false, ↓reduceIte]
                obtain ⟨hfrR, hpost⟩ := hr rfl
                ecall2 hs.dec_scalar_ok H' Fr Δ lps f m' _ hm' fun _ m4 hm4 =>
                  hafterR rT H' m4 hfrR hm4 hpost
            ecall2 hs.mapFind_infer_sound H S Fr Δ lps f io e eE m3 _ hv hm3 hfp hd hlcE hpre
              fun hit H4 m4 hbr4 hm4 hhit => ?_; dsimp only
            have hfp4 := liveFootprint_mono_on hfp hbr4.1
            by_cases h2' : hit = 2#64
            · rw [ite_eq_left h2']
              exact fullFailH hs hm4 hfp4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                fun ec H5 m5 hbr5 hm5 => honErr ec H5 m5 (borrowStepH_trans hbr4 hbr5) hm5
            · rw [ite_eq_right h2']; by_cases hh0 : hit ≠ 0#64
              · rw [ite_eq_left hh0]; have hpost4 := hhit h2' hh0
                let Sh := HeapReach H4 (fun p => S p ∨ p = hit)
                have hfpSh : LiveFootprint H4 Sh :=
                  liveFootprint_reach (hs.inv_noDangling hm4) fun p hp =>
                    hp.elim (hfp4.2 p) (· ▸ tcInferPostCastB_liveObjAtH hpost4)
                have hSsubH : ∀ p, S p → Sh p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                ecall2 hs.inc_ok H4 Sh Fr Δ lps f hit m4 _ hm4 hfpSh
                  (tcInferPostCastB_liveObjAtH hpost4) fun H5 m5 hbr5 hfrH hm5 =>
                    fullRecDepthExitH hs hm5 fun m6 hm6 =>
                      hQ true hit 0#32 H5 m6
                        (borrowStepH_trans hbr4 (borrowStepH_anti hSsubH hbr5))
                        (hs.inv_mono (Nat.le_succ f) hm6) fun _ =>
                          ⟨freshOwnedH_borrow_pre hbr4 (freshOwnedH_anti hSsubH hfrH),
                           f, Nat.lt_succ_self f, hm6,
                           hpost4.mono_on hbr5.1 hfpSh.1 (TwoZoneReach.root (Or.inr rfl))⟩
              · rw [ite_eq_right hh0]
                have hd4 := liveExprIn_mono_on hbr4.1 hfp.1 hSe hd
                ecall2 hs.tag_ok H4 Fr Δ lps f e eE m4 _ hm4 hd4
                  fun tag m5 hm5 h3E h10 h6 h7 h8 h5 h11 h4 h1 h9 _ => ?_; dsimp only
                have hafterT4 : ∀ (res : Tup Val tExpE) H' m', BorrowStepH S H4 H' →
                    invH H' Fr Δ lps f m' →
                    (res.1 = true → FreshOwnedH H4 H' S res.2.1 ∧
                      TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE res.2.1) → _ :=
                  fun res H' m' hbr' hm' hr =>
                    hafterT res H' m' (borrowStepH_trans hbr4 hbr') hm' fun hok =>
                      let ⟨hfr', hp'⟩ := hr hok; ⟨freshOwnedH_borrow_pre hbr4 hfr', hp'⟩
                by_cases ht9 : tag = 9#32
                · rw [ite_eq_left ht9]; obtain ⟨l, rfl⟩ := h9 ht9
                  have hmemL : lean__tc_infer_lit ∈ lkTcFullRecMod.fns :=
                    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
                  exact cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                      (Nat.zero_le M)) hmemL
                    (hpf.inferLit_ok (Nat.le_refl f) hv hm5 hfp4 hd4
                      fun ok r err H' m' hbr' hm' hr =>
                      hafterT4 (ok, r, err, ()) H' m' hbr' hm' hr)
                · rw [ite_eq_right ht9]; by_cases ht10 : tag = 10#32
                  · rw [ite_eq_left ht10]; obtain ⟨md, ch, rfl⟩ := h10 ht10
                    ecall2 hs.ctorGet_ok H4 Fr Δ lps f e (.mdata md ch) 1#32 m5 _ hm5 hd4
                      (by simp [lkExprNumObjFields])
                      fun chP m6 hm6 hchS _ _ hch _ _ _ _ _ _ _ _ _ => ?_
                    have hmemIC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
                      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
                    have hpreCh : TcInferPreCastB InBound bud env oc lkenv lps v Δ io ch :=
                      ⟨fun hio => hpre.1 hio,
                       fun hio =>
                         let ⟨⟨e', T, htr, hT⟩, hS⟩ := hpre.2 hio
                         ⟨⟨e', T, tc_whnf_mdata_sound htr, hT⟩, hS⟩⟩
                    exact cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                        (Nat.zero_le M)) hmemIC
                      (hpf.cut.inferTypeCore_plain (Nat.le_refl f) hv hm6 hfp4 (hchS hfp4.1 hSe)
                        (hch rfl md ch rfl) (fun _ => hlcE) hpreCh
                        fun ok r err H' m' hbr' hm' hr =>
                          hafterT4 (ok, r, err, ()) H' m' hbr' hm' fun hok =>
                            let ⟨hfr', rE, e', r', u, hdrE, hlcR, hcohR, hchk, htrCh, htrR, hT,
                              hBu, hrS⟩ := hr hok
                            ⟨hfr', rE, e', r', u, hdrE, hlcR, hcohR, .mdata hchk, .mdata htrCh,
                             htrR, hT, hBu, hrS⟩)
                  · rw [ite_eq_right ht10]; by_cases ht11 : tag = 11#32
                    · rw [ite_eq_left ht11]; obtain ⟨sn, idx, pe, rfl⟩ := h11 ht11
                      have hmemP : lean__tc_infer_proj ∈ lkTcFullRecMod.fns :=
                        lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mlist2)
                      exact cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                          (Nat.zero_le M)) hmemP
                        (rank4_inferProjH hdI hpf (Nat.le_refl f) hv hm5 hfp4 hSe hd4 hlcE hpre
                          fun ok r err H' m' hbr' hm' hr =>
                            hafterT4 (ok, r, err, ()) H' m' hbr' hm' hr)
                    · rw [ite_eq_right ht11]; by_cases ht1 : tag = 1#32
                      · rw [ite_eq_left ht1]; obtain ⟨id, rfl⟩ := h1 ht1
                        have hmemF : lean__tc_infer_fvar ∈ lkTcFullRecMod.fns :=
                          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
                        exact cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                            (Nat.zero_le M)) hmemF
                          (rank1_inferFvarH hs (fl := f) (Nat.le_refl f) hv hm5 hfp4 hd4
                            fun ok r err H' m' hbr' hm' hr =>
                              hafterT4 (ok, r, err, ()) H' m' hbr' hm' hr)
                      · rw [ite_eq_right ht1]; by_cases ht20 : tag = 2#32 ∨ tag = 0#32
                        · rw [ite_eq_left ht20]
                          exact fullFailH hs hm5 hfp4 (liveExprIn_liveObjAtH hd4)
                            (Or.inl rfl) (Or.inl rfl) fun ec H6 m6 hbr6 hm6 =>
                              honErrR ec H6 m6 (borrowStepH_trans hbr4 hbr6) hm6
                        · rw [ite_eq_right ht20]; by_cases ht3 : tag = 3#32
                          · rw [ite_eq_left ht3]; obtain ⟨uE, rfl⟩ := h3E ht3
                            ecall2 hs.ctorGet_ok H4 Fr Δ lps f e (.sort uE) 0#32 m5 _ hm5 hd4
                              (by simp [lkExprNumObjFields])
                              fun uP m6 hm6 huS huP _ _ _ _ _ _ _ _ _ _ _ => ?_
                            have hduP : LiveLevelIn H4 uP uE := huP rfl uE rfl
                            have hSuP : S uP := huS hfp4.1 hSe
                            let pErr (ec : BitVec 32) (m' : Mem 64) : Prop :=
                              scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m'
                            let pErrR (ec : BitVec 32) (m' : Mem 64) : Prop :=
                              cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                                (pErr ec) m'
                            have hmkSort : ∀ (H7 : LkHeapMap), BorrowStepH S H4 H7 →
                                ∀ (u' : VLevel) (m7 : Mem 64),
                                lkLevelToVLevel lps uE = some u' → InBound (u'.eval v + 2) →
                                invH H7 Fr Δ lps f m7 →
                                cInc (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) uP
                                  (cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                    "lk_level_mk_succ" t2 i64 (rt, uP, ()) (fun su =>
                                      mAdoptExpr
                                        (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                        tc su pErrR (fun suOk =>
                                          cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                            "lk_expr_mk_sort" t2 i64 (rt, suOk, ()) (fun tRaw =>
                                              mAdoptExpr
                                                (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                                tc tRaw (fun ec =>
                                                  cDec (lkTcFullStepPrev Γext
                                                    (kBudget M (f + 1) 0 0 - 1))
                                                    rt 1#64 (pErrR ec))
                                                (fun tOk =>
                                                  cDec (lkTcFullStepPrev Γext
                                                    (kBudget M (f + 1) 0 0 - 1))
                                                    rt 1#64
                                                    (cDec (lkTcFullStepPrev Γext
                                                      (kBudget M (f + 1) 0 0 - 1))
                                                      rt 1#64 (fun m' =>
                                                        cCall1 (lkTcFullStepPrev Γext
                                                          (kBudget M (f + 1) 0 0 - 1))
                                                          "lk_expr_map_insert" t5 i32
                                                          (rt, pool,
                                                            if io = true then st + 64#64
                                                            else st + 40#64, e, tOk, ())
                                                          (fun ins m8 =>
                                                            if ins = 2#32 then
                                                              mTcFailOom (lkTcFullStepPrev Γext
                                                                (kBudget M (f + 1) 0 0 - 1)) tc
                                                                (fun ec => cDec
                                                                  (lkTcFullStepPrev Γext
                                                                    (kBudget M (f + 1) 0 0 - 1))
                                                                  rt tOk (pErr ec)) m8
                                                            else scopedRecDepthExit tc
                                                              (fun m'' =>
                                                                Q (true, tOk, 0#32, ()) m'')
                                                              m8) m'))))))) m7 :=
                              fun H7 hbr47 u' m7 huL hBu2 hm7 => by
                                have hbr07 := borrowStepH_trans hbr4 hbr47
                                have hfp7 := liveFootprint_mono_on hfp4 hbr47.1
                                have hduP7 := liveLevelIn_mono_on hbr47.1 hfp4.1 hSuP hduP
                                ecall2 hs.inc_ok H7 S Fr Δ lps f uP m7 _ hm7 hfp7 (hfp7.2 uP hSuP)
                                  fun H8 m8 hbr8 hfrU hm8 => ?_
                                ecall2 hs.levelMkSucc_ok H8 S Fr Δ lps f uP uE m8 _ hm8
                                  (liveFootprint_mono_on hfp7 hbr8.1)
                                  (liveLevelIn_mono_on hbr8.1 hfp7.1 hSuP hduP7) hfrU.2.1
                                  fun su H9 m9 hc9 hm9 hsu => ?_
                                have hcomp9 := consumingStep1H_comp_fresh hfp7 (hs.inv_wf hm9)
                                  (hs.inv_noDangling hm9) hfrU hc9
                                refine fullAdoptExprH hs hm9 (liveFootprint_mono_on hfp7 hcomp9.1.1)
                                  (fun ec H' m' hbr' hm' =>
                                    honErrR ec H' m'
                                      (borrowStepH_trans (borrowStepH_trans hbr07 hcomp9.1) hbr')
                                      hm')
                                  (fun hsu0 => ?_)
                                have hfrSu := hcomp9.2 hsu0
                                ecall2 hs.exprMkSort_ok H9 S Fr Δ lps f su (.succ uE) m9 _ hm9
                                  (liveFootprint_mono_on hfp7 hfrSu.1.1) (hsu hsu0) hfrSu.2.1
                                  fun tRaw H10 m10 hc10 hm10 htRaw => ?_
                                have hcomp10 := consumingStep1H_comp_fresh hfp7 (hs.inv_wf hm10)
                                  (hs.inv_noDangling hm10) hfrSu hc10
                                refine fullAdoptExprH hs hm10
                                  (liveFootprint_mono_on hfp7 hcomp10.1.1)
                                  (fun ec H' m' hbr' hm' => by
                                    ecall2 hs.dec_scalar_ok H' Fr Δ lps f m' _ hm'
                                      fun _ m11 hm11 =>
                                      honErrR ec H' m11
                                        (borrowStepH_trans (borrowStepH_trans hbr07 hcomp10.1) hbr')
                                        hm11)
                                  (fun ht0 => ?_)
                                have hfrRaw := freshOwnedH_borrow_pre hbr07 (hcomp10.2 ht0)
                                ecall2 hs.dec_scalar_ok H10 Fr Δ lps f m10 _ hm10
                                  fun _ m11 hm11 => ?_
                                ecall2 hs.dec_scalar_ok H10 Fr Δ lps f m11 _ hm11
                                  fun _ m12 hm12 => ?_
                                have hwfU : u'.WF lps.length := lkLevelToVLevel_wf huL
                                have htrS : TrExprS env lkenv lps Δ (.sort (.succ uE))
                                    (.sort (.succ u')) := .sort (by simp [lkLevelToVLevel, huL])
                                have hBu1 : InBound (u'.eval v + 1) :=
                                  hmE.inBound_wf.2.2 (Nat.le_succ _) hBu2
                                exact hafterR tRaw H10 m12 hfrRaw hm12
                                  ⟨.sort (.succ uE), .sort u', .sort (.succ u'), .succ (.succ u'),
                                    htRaw ht0, lkExprLC_sort _, trExprCohSub_of_noProj trivial,
                                    .sort huL hBu1, .sort huL, htrS, HasTypeCastB.sort hwfU hBu1,
                                    hBu2, HasTypeCastB.sort hwfU hBu2⟩
                            cases io
                            · simp only [↓reduceIte]
                              ecall2 hs.checkLevel_ok H4 S Fr Δ lps f uP uE m6 _ hm6 hfp4 hduP
                                fun okL H7 m7 hbr7 hm7 hokL => ?_; dsimp only
                              by_cases hok0 : okL = 0#32
                              · rw [ite_eq_left hok0]
                                exact fullErrCodeH hs hm7 (liveFootprint_mono_on hfp4 hbr7.1)
                                  fun ec H8 m8 hbr8 hm8 =>
                                    honErrR ec H8 m8
                                      (borrowStepH_trans hbr4 (borrowStepH_trans hbr7 hbr8)) hm8
                              · rw [ite_eq_right hok0]; obtain ⟨u', huL⟩ := hokL hok0
                                exact hmkSort H7 hbr7 u' m7 huL (hpre.1 rfl u' huL) hm7
                            · simp only [Bool.true_eq_false, ↓reduceIte]
                              obtain ⟨⟨e', _, htrE, _⟩, hBu2Fn⟩ := hpre.2 rfl
                              cases htrE with
                              | sort huL =>
                                exact hmkSort H4 (borrowStepH_refl_2 S H4) _ m6 huL
                                  (hBu2Fn uE _ rfl huL) hm6
                          · rw [ite_eq_right ht3]; by_cases ht4 : tag = 4#32
                            · rw [ite_eq_left ht4]; obtain ⟨nm, us, rfl⟩ := h4 ht4
                              have hmemCo : lean__tc_infer_constant ∈ lkTcFullRecMod.fns :=
                                lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
                              exact cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f)
                                  (by omega) (Nat.zero_le M)) hmemCo
                                (rank1_inferConstantH hdI (fl := f) (Nat.le_refl f) hv hm5 hfp4 hSe
                                  hd4 hpre fun ok r err H' m' hbr' hm' hr =>
                                    hafterT4 (ok, r, err, ()) H' m' hbr' hm' hr)
                            · rw [ite_eq_right ht4]; by_cases ht6 : tag = 6#32
                              · rw [ite_eq_left ht6]; obtain ⟨nm, dom, body, bi, rfl⟩ := h6 ht6
                                have hmemLa : lean__tc_infer_lambda ∈ lkTcFullRecMod.fns :=
                                  lkTcFullRecMod_mem_inferRem
                                    (by dsimp only [lkTcInferRemFns]; mlist2)
                                exact cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f)
                                    (by omega) (Nat.zero_le M)) hmemLa
                                  (rank5_inferLambdaH hdI hpf (Nat.le_refl f) hv hm5 hfp4 hSe hd4
                                    hlcE hpre fun ok r err H' m' hbr' hm' hr =>
                                      hafterT4 (ok, r, err, ()) H' m' hbr' hm' hr)
                              · rw [ite_eq_right ht6]; by_cases ht7 : tag = 7#32
                                · rw [ite_eq_left ht7]; obtain ⟨nm, dom, body, bi, rfl⟩ := h7 ht7
                                  have hmemPi : lean__tc_infer_pi ∈ lkTcFullRecMod.fns :=
                                    lkTcFullRecMod_mem_inferRem
                                      (by dsimp only [lkTcInferRemFns]; mlist2)
                                  exact cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f)
                                      (by omega) (Nat.zero_le M)) hmemPi
                                    (rank5_inferPiH hdI hpf (Nat.le_refl f) hv hm5 hfp4 hSe hd4
                                      hlcE hpre fun ok r err H' m' hbr' hm' hr =>
                                        hafterT4 (ok, r, err, ()) H' m' hbr' hm' hr)
                                · rw [ite_eq_right ht7]; by_cases ht5 : tag = 5#32
                                  · rw [ite_eq_left ht5]; obtain ⟨fE, aE, rfl⟩ := h5 ht5
                                    have hmemAp : lean__tc_infer_app ∈ lkTcFullRecMod.fns :=
                                      lkTcFullRecMod_mem_inferRem
                                        (by dsimp only [lkTcInferRemFns]; mlist2)
                                    exact cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f)
                                        (by omega) (Nat.zero_le M)) hmemAp
                                      (rank5_inferAppH hmE hs hdI hpf (Nat.le_refl f) hv hm5 hfp4
                                        hSe hd4 hlcE hpre fun ok r err H' m' hbr' hm' hr =>
                                          hafterT4 (ok, r, err, ()) H' m' hbr' hm' hr)
                                  · rw [ite_eq_right ht5]; by_cases ht8 : tag = 8#32
                                    · rw [ite_eq_left ht8]
                                      obtain ⟨nm, ty, val, body, nd, rfl⟩ := h8 ht8
                                      have hmemLe : lean__tc_infer_let ∈ lkTcFullRecMod.fns :=
                                        lkTcFullRecMod_mem_inferRem
                                          (by dsimp only [lkTcInferRemFns]; mlist2)
                                      exact cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f)
                                          (by omega) (Nat.zero_le M)) hmemLe
                                        (rank5_inferLetH hdI hpf (Nat.le_refl f) hv hm5 hfp4 hSe
                                          hd4 hlcE hpre fun ok r err H' m' hbr' hm' hr =>
                                            hafterT4 (ok, r, err, ()) H' m' hbr' hm' hr)
                                    · rw [ite_eq_right ht8]
                                      exact fullFailH hs hm5 hfp4 (liveExprIn_liveObjAtH hd4)
                                        (Or.inl rfl) (Or.inl rfl) fun ec H6 m6 hbr6 hm6 =>
                                          honErrR ec H6 m6 (borrowStepH_trans hbr4 hbr6) hm6

/-- Fast-path Rank-0 `lean__tc_infer_type_core` on any `eE` with `lkStripMData eE = .sort uE`
(`io = true`, ZERO `InBound` assumption!) returning `LiveExprIn H' r (.sort (.succ uE))`. -/
theorem fuelCut_inferTypeCore_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hprev : ∀ fl' < fl, TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl')
    {H S Fr k Δ lps e eE uE u' m Q} (hk : k ≤ fl)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hst : lkStripMData eE = .sort uE)
    (huL : lkLevelToVLevel lps uE = some u')
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ ∃ k' < k, invH H' Fr Δ lps k' m' ∧
        LiveExprIn H' r (.sort (.succ uE))) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist2
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_type_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferTypeCoreSpec]
  ecall2 hs.hasLooseBvars_ok H Fr Δ lps k e eE m _ hm hd fun hlb m1 hm1 _ => ?_; dsimp only
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0]
    exact fullFailH hs hm1 hfp (liveExprIn_liveObjAtH hd) (Or.inl rfl) (Or.inl rfl)
      fun ec H' m' hbr' hm' => hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc
  · rw [ite_eq_right hlb0]; dsimp only [scopedRecDepthEnter]
    obtain ⟨err0, Re0, hme0⟩ := hs.inv_err H Fr Δ lps k m1 hm1
    refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
    by_cases herr0 : err0 ≠ 0#32
    · rw [ite_eq_left herr0]
      exact fullErrCodeH hs hm1 hfp fun ec H' m' hbr' hm' =>
        hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc
    · rw [ite_eq_right herr0]
      obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec H Fr Δ lps k m1 hm1
      refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
      by_cases hult : rd.ult maxRd = false
      · rw [ite_eq_left hult]
        ecall2 hs.setErr_ok H S Fr Δ lps k 14#32 0#64 0#64 0#64 m1 _ hm1 hfp
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H2 m2 hbr2 hm2 =>
          fullErrCodeH hs hm2 (liveFootprint_mono_on hfp hbr2.1) fun ec H' m' hbr' hm' =>
            hQ false 0#64 ec H' m' (borrowStepH_trans hbr2 hbr') hm' fun hc => by cases hc
      · rw [ite_eq_right hult]
        have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
        by_cases hfl0 : flV = 0#64
        · rw [ite_eq_left hfl0]
          ecall2 hs.setErr_ok H S Fr Δ lps k 17#32 0#64 0#64 0#64 m1 _ hm1 hfp
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H2 m2 hbr2 hm2 =>
            fullErrCodeH hs hm2 (liveFootprint_mono_on hfp hbr2.1) fun ec H' m' hbr' hm' =>
              hQ false 0#64 ec H' m' (borrowStepH_trans hbr2 hbr') hm' fun hc => by cases hc
        · rw [ite_eq_right hfl0]; intro m2 hm2
          have hflpos : 0 < flV.toNat := by
            have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
          cases k with
          | zero => omega
          | succ f =>
            have hff : f < fl := by omega
            have hpf := hprev f hff
            have hm2f : invH H Fr Δ lps f m2 := hs.inv_mono (by omega) (hokR hultT hfl0 m2 hm2)
            ecall2 hs.syncEnv_ok H Fr Δ lps f m2 _ hm2f fun m3 hm3 => ?_
            obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H Fr Δ lps f m3 hm3
            refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
            dsimp only [leanTcInferCoreCache]; simp only [↓reduceIte]
            have honErr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps f m' →
                scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m' :=
              fun ec H' m' hbr' hm' => fullRecDepthExitH hs hm' fun m'' hm'' =>
                hQ false 0#64 ec H' m'' hbr' (hs.inv_mono (Nat.le_succ f) hm'')
                  fun hc => by cases hc
            have honErrR : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps f m' →
                cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                  (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
              fun ec H' m' hbr' hm' => by
                ecall2 hs.dec_scalar_ok H' Fr Δ lps f m' _ hm' fun _ m'' hm'' =>
                  honErr ec H' m'' hbr' hm''
            have hafterR : ∀ r H' m', FreshOwnedH H H' S r → invH H' Fr Δ lps f m' →
                LiveExprIn H' r (.sort (.succ uE)) →
                cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                  "lk_expr_map_insert" t5 i32 (rt, pool, st + 64#64, e, r, ())
                  (fun ins m5 =>
                    if ins = 2#32 then
                      mTcFailOom (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) tc
                        (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt r
                          (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                    else scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m' :=
              fun r H' m' hfrR hm' hdRaw => by
                have hfp' := liveFootprint_mono_on hfp hfrR.1.1
                let Sr := HeapReach H' (fun p => S p ∨ p = r)
                have hfpSr : LiveFootprint H' Sr :=
                  liveFootprint_reach (hs.inv_noDangling hm') fun p hp =>
                    hp.elim (hfp'.2 p) (· ▸ liveExprIn_liveObjAtH hdRaw)
                have hSsubR : ∀ p, S p → Sr p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                have hRIn : Sr r := TwoZoneReach.root (Or.inr rfl)
                ecall2 hs.mapInsert_ok H' Sr Fr Δ lps f (st + 64#64) e eE r (.sort (.succ uE))
                  m' _ hm' hfpSr (liveExprIn_mono_on hfrR.1.1 hfp.1 hSe hd) hdRaw
                  (Or.inr (Or.inl ⟨rfl, Or.inr ⟨uE, u', hst, huL, hdRaw⟩⟩))
                  fun (ins, ()) H5 m5 hbr5 hm5 => ?_
                have hfrR5 := freshOwnedH_comp_borrow hfp hSsubR hRIn (hs.inv_wf hm5)
                  (hs.inv_noDangling hm5) hfrR hbr5
                dsimp only; by_cases hi2 : ins = 2#32
                · rw [ite_eq_left hi2]
                  refine fullFailH hs hm5 (liveFootprint_mono_on hfpSr hbr5.1)
                    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H6' m6 hbr6' hm6 => ?_
                  have hfrR6 := freshOwnedH_comp_borrow hfp hSsubR hRIn (hs.inv_wf hm6)
                    (hs.inv_noDangling hm6) hfrR (borrowStepH_trans hbr5 hbr6')
                  ecall2 hs.dec_drop_ok H6' S Fr Δ lps f r m6 _ hm6
                    (liveFootprint_mono_on hfp hfrR6.1.1) hfrR6.2.1 fun _ H7 m7 hst7 hm7 =>
                      honErr ec H7 m7
                        (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                          (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrR6 hst7) hm7
                · rw [ite_eq_right hi2]
                  exact fullRecDepthExitH hs hm5 fun m6 hm6 =>
                    hQ true r 0#32 H5 m6 hfrR5.1 (hs.inv_mono (Nat.le_succ f) hm6) fun _ =>
                      ⟨hfrR5, f, Nat.lt_succ_self f, hm6,
                       liveExprIn_mono_on hbr5.1 hfpSr.1 hRIn hdRaw⟩
            ecall2 hs.mapFind_infer_sort_sound H S Fr Δ lps f e eE uE m3 _ hm3 hfp hd hst
              fun hit H4 m4 hbr4 hm4 hhit => ?_; dsimp only
            have hfp4 := liveFootprint_mono_on hfp hbr4.1
            by_cases h2' : hit = 2#64
            · rw [ite_eq_left h2']
              exact fullFailH hs hm4 hfp4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                fun ec H5 m5 hbr5 hm5 => honErr ec H5 m5 (borrowStepH_trans hbr4 hbr5) hm5
            · rw [ite_eq_right h2']; by_cases hh0 : hit ≠ 0#64
              · rw [ite_eq_left hh0]; have hdHit := hhit h2' hh0
                let Sh := HeapReach H4 (fun p => S p ∨ p = hit)
                have hfpSh : LiveFootprint H4 Sh :=
                  liveFootprint_reach (hs.inv_noDangling hm4) fun p hp =>
                    hp.elim (hfp4.2 p) (· ▸ liveExprIn_liveObjAtH hdHit)
                have hSsubH : ∀ p, S p → Sh p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                ecall2 hs.inc_ok H4 Sh Fr Δ lps f hit m4 _ hm4 hfpSh (liveExprIn_liveObjAtH hdHit)
                  fun H5 m5 hbr5 hfrH hm5 =>
                    fullRecDepthExitH hs hm5 fun m6 hm6 =>
                      hQ true hit 0#32 H5 m6
                        (borrowStepH_trans hbr4 (borrowStepH_anti hSsubH hbr5))
                        (hs.inv_mono (Nat.le_succ f) hm6) fun _ =>
                          ⟨freshOwnedH_borrow_pre hbr4 (freshOwnedH_anti hSsubH hfrH),
                           f, Nat.lt_succ_self f, hm6,
                           liveExprIn_mono_on hbr5.1 hfpSh.1 (TwoZoneReach.root (Or.inr rfl)) hdHit⟩
              · rw [ite_eq_right hh0]
                have hd4 := liveExprIn_mono_on hbr4.1 hfp.1 hSe hd
                ecall2 hs.tag_ok H4 Fr Δ lps f e eE m4 _ hm4 hd4
                  fun tag m5 hm5 h3E h10 h6 h7 h8 h5 h11 h4 h1 h9 hdisj => ?_; dsimp only
                by_cases ht9 : tag = 9#32
                · obtain ⟨_, rfl⟩ := h9 ht9; cases hst
                rw [ite_eq_right ht9]
                by_cases ht10 : tag = 10#32
                · rw [ite_eq_left ht10]; obtain ⟨md, ch, rfl⟩ := h10 ht10
                  ecall2 hs.ctorGet_ok H4 Fr Δ lps f e (.mdata md ch) 1#32 m5 _ hm5 hd4
                    (by simp [lkExprNumObjFields])
                    fun chP m6 hm6 hchS _ _ hch _ _ _ _ _ _ _ _ _ => ?_
                  have hmemIC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
                    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
                  refine cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                      (Nat.zero_le M)) hmemIC
                    (hpf.cut.inferTypeCore_sort_ok (Nat.le_refl f) hm6 hfp4 (hchS hfp4.1 hSe)
                      (hch rfl md ch rfl) hst huL fun ok r err H' m' hbr' hm' hr => ?_)
                  dsimp only; cases ok
                  · simp only [↓reduceIte]
                    exact honErrR err H' m' (borrowStepH_trans hbr4 hbr') hm'
                  · simp only [Bool.true_eq_false, ↓reduceIte]
                    obtain ⟨hfr', _, _, _, hdR⟩ := hr rfl
                    ecall2 hs.dec_scalar_ok H' Fr Δ lps f m' _ hm' fun _ m7 hm7 =>
                      hafterR r H' m7 (freshOwnedH_borrow_pre hbr4 hfr') hm7 hdR
                rw [ite_eq_right ht10]
                by_cases ht11 : tag = 11#32; · obtain ⟨_, _, _, rfl⟩ := h11 ht11; cases hst
                rw [ite_eq_right ht11]
                by_cases ht1 : tag = 1#32; · obtain ⟨_, rfl⟩ := h1 ht1; cases hst
                rw [ite_eq_right ht1]
                by_cases ht20 : tag = 2#32 ∨ tag = 0#32
                · rw [ite_eq_left ht20]
                  exact fullFailH hs hm5 hfp4 (liveExprIn_liveObjAtH hd4)
                    (Or.inl rfl) (Or.inl rfl) fun ec H6 m6 hbr6 hm6 =>
                      honErrR ec H6 m6 (borrowStepH_trans hbr4 hbr6) hm6
                rw [ite_eq_right ht20]
                have ht3 : tag = 3#32 := by
                  rcases hdisj with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl) | ⟨_, _, _, _, _, rfl⟩
                  · exact absurd (Or.inr rfl) ht20
                  · rfl
                  · exact absurd (Or.inl rfl) ht20
                  · obtain ⟨_, _, _, _, rfl⟩ := h7 rfl; cases hst
                  · obtain ⟨_, _, rfl⟩ := h4 rfl; cases hst
                  · obtain ⟨_, _, _, _, rfl⟩ := h6 rfl; cases hst
                  · exact absurd rfl ht9
                  · exact absurd rfl ht10
                  · exact absurd rfl ht1
                  · exact absurd rfl ht11
                  · obtain ⟨_, _, rfl⟩ := h5 rfl; cases hst
                  · cases hst
                rw [ite_eq_left ht3]; obtain ⟨u0E, rfl⟩ := h3E ht3
                simp only [lkStripMData, LkExpr.sort.injEq] at hst; subst hst
                ecall2 hs.ctorGet_ok H4 Fr Δ lps f e (.sort u0E) 0#32 m5 _ hm5 hd4
                  (by simp [lkExprNumObjFields]) fun uP m6 hm6 huS huP _ _ _ _ _ _ _ _ _ _ _ => ?_
                have hduP : LiveLevelIn H4 uP u0E := huP rfl u0E rfl
                have hSuP : S uP := huS hfp4.1 hSe
                simp only [Bool.true_eq_false, ↓reduceIte]
                ecall2 hs.inc_ok H4 S Fr Δ lps f uP m6 _ hm6 hfp4 (hfp4.2 uP hSuP)
                  fun H8 m8 hbr8 hfrU hm8 => ?_
                ecall2 hs.levelMkSucc_ok H8 S Fr Δ lps f uP u0E m8 _ hm8
                  (liveFootprint_mono_on hfp4 hbr8.1)
                  (liveLevelIn_mono_on hbr8.1 hfp4.1 hSuP hduP) hfrU.2.1
                  fun su H9 m9 hc9 hm9 hsu => ?_
                have hcomp9 := consumingStep1H_comp_fresh hfp4 (hs.inv_wf hm9)
                  (hs.inv_noDangling hm9) hfrU hc9
                refine fullAdoptExprH hs hm9 (liveFootprint_mono_on hfp4 hcomp9.1.1)
                  (fun ec H' m' hbr' hm' =>
                    honErrR ec H' m' (borrowStepH_trans (borrowStepH_trans hbr4 hcomp9.1) hbr') hm')
                  (fun hsu0 => ?_)
                have hfrSu := hcomp9.2 hsu0
                ecall2 hs.exprMkSort_ok H9 S Fr Δ lps f su (.succ u0E) m9 _ hm9
                  (liveFootprint_mono_on hfp4 hfrSu.1.1) (hsu hsu0) hfrSu.2.1
                  fun tRaw H10 m10 hc10 hm10 htRaw => ?_
                have hcomp10 := consumingStep1H_comp_fresh hfp4 (hs.inv_wf hm10)
                  (hs.inv_noDangling hm10) hfrSu hc10
                refine fullAdoptExprH hs hm10 (liveFootprint_mono_on hfp4 hcomp10.1.1)
                  (fun ec H' m' hbr' hm' => by
                    ecall2 hs.dec_scalar_ok H' Fr Δ lps f m' _ hm' fun _ m11 hm11 =>
                      honErrR ec H' m11
                        (borrowStepH_trans (borrowStepH_trans hbr4 hcomp10.1) hbr') hm11)
                  (fun ht0 => ?_)
                ecall2 hs.dec_scalar_ok H10 Fr Δ lps f m10 _ hm10 fun _ m11 hm11 => ?_
                ecall2 hs.dec_scalar_ok H10 Fr Δ lps f m11 _ hm11 fun _ m12 hm12 =>
                  hafterR tRaw H10 m12
                    (freshOwnedH_borrow_pre hbr4 (hcomp10.2 ht0)) hm12 (htRaw ht0)

/-- **Rank-0 `fuelCut` Step Proof #2 (`lean__tc_whnf_core_cached`, Wave-C Heap+Frame + 19-Rule):**
executes easy tags, `mdata`, `fvar`, disjoint cache lookup (`st + 88#64`), direct `proj`, `app`,
and linked `let` using `hprev f`, with exact `FreshOwnedH` + LIFO handle drops! -/
theorem fuelCut_whnfCoreCachedH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hprev : ∀ fl' < fl, TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl')
    {H S Fr k Δ lps e cr cp cache e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ ∃ k' < k, invH H' Fr Δ lps k' m' ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (rt, tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlcE, hcohE, htrE⟩ := hd
  have hdV : denVOfHC InBound bud env oc lkenv lps v H Δ e e' := ⟨eE, hdE, hlcE, hcohE, htrE⟩
  have hmem : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist2
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_whnf_core_cached) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcWhnfCoreCachedSpec, scopedRecDepthEnter]
  obtain ⟨err0, Re0, hme0⟩ := hs.inv_err H Fr Δ lps k m hm
  refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]
    exact fullErrCodeH hs hm hfp fun ec H' m' hbr' hm' =>
      hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc
  · rw [ite_eq_right herr0]
    obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec H Fr Δ lps k m hm
    refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
    by_cases hult : rd.ult maxRd = false
    · rw [ite_eq_left hult]
      ecall2 hs.setErr_ok H S Fr Δ lps k 14#32 0#64 0#64 0#64 m _ hm hfp
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hbr1 hm1 =>
        fullErrCodeH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H' m' hbr' hm' =>
          hQ false 0#64 ec H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc
    · rw [ite_eq_right hult]
      have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
      by_cases hfl0 : flV = 0#64
      · rw [ite_eq_left hfl0]
        ecall2 hs.setErr_ok H S Fr Δ lps k 17#32 0#64 0#64 0#64 m _ hm hfp
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hbr1 hm1 =>
          fullErrCodeH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H' m' hbr' hm' =>
            hQ false 0#64 ec H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc
      · rw [ite_eq_right hfl0]; intro m0 hm0
        have hflpos : 0 < flV.toNat := by
          have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
        cases k with
        | zero => omega
        | succ f =>
          have hff : f < fl := by omega
          have hpf := hprev f hff
          have hm0f : invH H Fr Δ lps f m0 := hs.inv_mono (by omega) (hokR hultT hfl0 m0 hm0)
          have honErr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps f m' →
              scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m' :=
            fun ec H' m' hbr' hm' => fullRecDepthExitH hs hm' fun m'' hm'' =>
              hQ false 0#64 ec H' m'' hbr' (hs.inv_mono (Nat.le_succ f) hm'')
                fun hc => by cases hc
          have honErrR : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps f m' →
              cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
            fun ec H' m' hbr' hm' => by
              ecall2 hs.dec_scalar_ok H' Fr Δ lps f m' _ hm' fun _ m'' hm'' =>
                honErr ec H' m'' hbr' hm''
          have hstore : ∀ H' r r' m', FreshOwnedH H H' S r → invH H' Fr Δ lps f m' →
              denVOfHC InBound bud env oc lkenv lps v H' Δ r r' →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A →
              leanTcWhnfCoreCacheStore (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                rt tc st pool e cr cp cache r Q m' := fun H' r r' m' hfrR hm' hdr hdeq => by
            dsimp only [leanTcWhnfCoreCacheStore]
            by_cases hcs : cache = true ∧ cr = false ∧ cp = false
            · rw [ite_eq_left hcs]
              have hfp' := liveFootprint_mono_on hfp hfrR.1.1
              let Sr := HeapReach H' (fun p => S p ∨ p = r)
              have hfpSr : LiveFootprint H' Sr :=
                liveFootprint_reach (hs.inv_noDangling hm') fun p hp =>
                  hp.elim (hfp'.2 p) (· ▸ denVOfHC_liveObjAtH hdr)
              have hSsubR : ∀ p, S p → Sr p := fun _ hp => TwoZoneReach.root (Or.inl hp)
              have hRIn : Sr r := TwoZoneReach.root (Or.inr rfl)
              ecall2 hs.mapInsert_ok H' Sr Fr Δ lps f (st + 88#64) e eE r hdr.choose m' _ hm' hfpSr
                (liveExprIn_mono_on hfrR.1.1 hfp.1 hSe hdE) hdr.choose_spec.1
                (Or.inr (Or.inr ⟨Or.inl rfl, hv, e', r', A,
                  denVOfHC_mono_on hfrR.1.1 hfp.1 hSe hdV, hdr, hdeq⟩))
                fun (ins, ()) H1 m1 hbr1 hm1 => ?_
              have hfrR1 := freshOwnedH_comp_borrow hfp hSsubR hRIn (hs.inv_wf hm1)
                (hs.inv_noDangling hm1) hfrR hbr1
              dsimp only; by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2]
                refine fullFailH hs hm1 (liveFootprint_mono_on hfpSr hbr1.1)
                  (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2' m2 hbr2' hm2 => ?_
                have hfrR2 := freshOwnedH_comp_borrow hfp hSsubR hRIn (hs.inv_wf hm2)
                  (hs.inv_noDangling hm2) hfrR (borrowStepH_trans hbr1 hbr2')
                ecall2 hs.dec_drop_ok H2' S Fr Δ lps f r m2 _ hm2
                  (liveFootprint_mono_on hfp hfrR2.1.1) hfrR2.2.1 fun _ H3 m3 hst3 hm3 =>
                    honErr ec H3 m3
                      (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
                        (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrR2 hst3) hm3
              · rw [ite_eq_right hi2]
                exact fullRecDepthExitH hs hm1 fun m2 hm2 =>
                  hQ true r 0#32 H1 m2 hfrR1.1 (hs.inv_mono (Nat.le_succ f) hm2) fun _ =>
                    ⟨hfrR1, f, Nat.lt_succ_self f, hm2, r',
                     denVOfHC_mono_on hbr1.1 hfpSr.1 hRIn hdr, hdeq⟩
            · rw [ite_eq_right hcs]
              exact fullRecDepthExitH hs hm' fun m2 hm2 =>
                hQ true r 0#32 H' m2 hfrR.1 (hs.inv_mono (Nat.le_succ f) hm2) fun _ =>
                  ⟨hfrR, f, Nat.lt_succ_self f, hm2, r', hdr, hdeq⟩
          have hmemWCC : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_whnfRem hmem
          have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
          have hmemFV : lean__tc_whnf_fvar ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
          have hmemRP : lean__tc_reduce_proj ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
          have hmemRR : lk_tc_reduce_recursor ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
          have hdisp : ∀ H2 tag m2, BorrowStepH S H H2 → invH H2 Fr Δ lps f m2 →
              ((tag = 1#32 ∨ tag = 11#32 ∨ tag = 5#32) ∨
                ∃ nm ty v b nd, eE = .letE nm ty v b nd) →
              (tag = 11#32 → ∃ snN idxN pe, eE = .proj snN idxN pe) →
              (tag = 5#32 → ∃ fE aE, eE = .app fE aE) →
              leanTcWhnfCoreDisp (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                rt tc st pool e tag cr cp cache Q m2 :=
            fun H2 tag m2 hbr2 hm2 htagLet h11' h5' => by
            have hfp2 := liveFootprint_mono_on hfp hbr2.1
            have hdE2 := liveExprIn_mono_on hbr2.1 hfp.1 hSe hdE
            have hdV2 := denVOfHC_mono_on hbr2.1 hfp.1 hSe hdV
            dsimp only [leanTcWhnfCoreDisp]
            by_cases ht1 : tag = 1#32
            · rw [ite_eq_left ht1]
              refine cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                  (Nat.zero_le M)) hmemFV
                (hpf.whnfFvar_ok (Nat.le_refl f) hv hm2 hfp2 hSe hdV2 heT
                  fun ok r err H3 m3 hbr3 hm3 hr => ?_)
              exact fullRecDepthExitH hs hm3 fun m4 hm4 =>
                hQ ok r err H3 m4 (borrowStepH_trans hbr2 hbr3) (hs.inv_mono (Nat.le_succ f) hm4)
                  fun hok => let ⟨hfr3, r', hdr', hdeq'⟩ := hr hok
                    ⟨freshOwnedH_borrow_pre hbr2 hfr3, f, Nat.lt_succ_self f, hm4, r', hdr', hdeq'⟩
            · rw [ite_eq_right ht1]; by_cases ht11 : tag = 11#32
              · rw [ite_eq_left ht11]; obtain ⟨snN, idxN, pe, hprojEq⟩ := h11' ht11
                refine cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                    (Nat.zero_le M)) hmemRP
                  (rank4_reduceProjH hmE hs hdI hpf (Nat.le_refl f) hv hm2 hfp2 hSe
                    (hprojEq ▸ hdE2) (hprojEq ▸ hlcE) (hprojEq ▸ hcohE) (hprojEq ▸ htrE) heT
                    fun okP hvP mp errP H3 m3 hbr3 hm3 hmp => ?_); dsimp only
                have hbr03 := borrowStepH_trans hbr2 hbr3
                cases okP
                · simp only [↓reduceIte]; exact honErrR errP H3 m3 hbr03 hm3
                · simp only [Bool.true_eq_false, ↓reduceIte]; cases hvP
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hfp3 := liveFootprint_mono_on hfp hbr03.1
                    have hdV3 := denVOfHC_mono_on hbr03.1 hfp.1 hSe hdV
                    ecall2 hs.inc_ok H3 S Fr Δ lps f e m3 _ hm3 hfp3 (denVOfHC_liveObjAtH hdV3)
                      fun H4 m4 hbr4 hfrE hm4 => ?_
                    ecall2 hs.dec_scalar_ok H4 Fr Δ lps f m4 _ hm4 fun _ m5 hm5 =>
                      hstore H4 e e' m5 (freshOwnedH_borrow_pre hbr03 hfrE) hm5
                        (denVOfHC_mono_on hbr4.1 hfp3.1 hSe hdV3) heT
                  · simp only [↓reduceIte]; obtain ⟨hfrMp0, mp', hdmp, hdeqMp⟩ := hmp rfl rfl
                    have hfrMp := freshOwnedH_borrow_pre hbr2 hfrMp0
                    have hfp3 := liveFootprint_mono_on hfp hbr03.1
                    let Sm := HeapReach H3 (fun p => S p ∨ p = mp)
                    have hfpSm : LiveFootprint H3 Sm :=
                      liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
                        hp.elim (hfp3.2 p) (· ▸ denVOfHC_liveObjAtH hdmp)
                    have hSsubM : ∀ p, S p → Sm p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                    have hMpIn : Sm mp := TwoZoneReach.root (Or.inr rfl)
                    refine cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                        (Nat.zero_le M)) hmemWCC
                      (hpf.cut.whnfCoreCached_ok (Nat.le_refl f) hv hm3 hfpSm hMpIn hdmp
                        (IsDefEqCastB.refl_r hdeqMp) fun okW rwP errW H4 m4 hbr4 hm4 hrw => ?_)
                    dsimp only; cases okW
                    · simp only [↓reduceIte]
                      have hfrMp4 := freshOwnedH_comp_borrow hfp hSsubM hMpIn (hs.inv_wf hm4)
                        (hs.inv_noDangling hm4) hfrMp hbr4
                      ecall2 hs.dec_drop_ok H4 S Fr Δ lps f mp m4 _ hm4
                        (liveFootprint_mono_on hfp hfrMp4.1.1) hfrMp4.2.1 fun _ H5 m5 hst5 hm5 =>
                          honErrR errW H5 m5
                            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                              (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrMp4 hst5) hm5
                    · simp only [Bool.true_eq_false, ↓reduceIte]
                      obtain ⟨hfrRw, _, _, _, rw', hdrw, hdeqRw⟩ := hrw rfl
                      ecall2 hs.dec_scalar_ok H4 Fr Δ lps f m4 _ hm4 fun _ m5 hm5 => ?_
                      ecall2 hs.dec_scalar_ok H4 Fr Δ lps f m5 _ hm5 fun _ m6 hm6 => ?_
                      have hbr04 := borrowStepH_trans hbr03 (borrowStepH_anti hSsubM hbr4)
                      have hfp4 := liveFootprint_mono_on hfp hbr04.1
                      let Srw := HeapReach H4 (fun p => S p ∨ p = rwP)
                      have hfpSrw : LiveFootprint H4 Srw :=
                        liveFootprint_reach (hs.inv_noDangling hm6) fun p hp =>
                          hp.elim (hfp4.2 p) (· ▸ denVOfHC_liveObjAtH hdrw)
                      have hSafeMR : LkHandlesSafe H4 S [mp, rwP] :=
                        hfrRw.2.2 S [mp] [] hfp3 hSsubM
                          (fun _ hx => by simp at hx; subst hx; exact hMpIn)
                          (lkHandlesSafe_singleton_of_fresh hfp hfrMp)
                      have hDropMp : LkDecDropSafe H4 Srw mp := by
                        have h0 := (hSafeMR H4 (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                          (LkHeapExt.refl H4)).1
                        have hEq : (fun p => S p ∨ ∃ x ∈ [rwP], p = x) =
                            (fun p => S p ∨ p = rwP) := by funext p; simp
                        rwa [hEq] at h0
                      ecall2 hs.dec_drop_ok H4 Srw Fr Δ lps f mp m6 _ hm6 hfpSrw hDropMp
                        fun _ H5 m7 hst5 hm7 => ?_
                      have hfrRw5 := freshOwnedH_drop_keep_other hfp (hs.inv_wf hm6)
                        (hs.inv_noDangling hm6) (hs.inv_wf hm7) (hs.inv_noDangling hm7)
                        hfrMp hfrRw hst5
                      exact hstore H5 rwP rw' m7 hfrRw5 hm7
                        (denVOfHC_mono_on hst5.1 hfpSrw.1 (TwoZoneReach.root (Or.inr rfl)) hdrw)
                        (.trans hdeqMp hdeqRw)
              · rw [ite_eq_right ht11]; by_cases ht5 : tag = 5#32
                · rw [ite_eq_left ht5]; obtain ⟨fE, aE, happEq⟩ := h5' ht5
                  refine hdI.whnf_core_app_realizes (extSub_stepPrev Γext _) hv hm2 hfp2 hSe
                    (happEq ▸ hdE2) (happEq ▸ hlcE) (happEq ▸ hcohE) (happEq ▸ htrE) heT
                    (fun hm' hfp' hS' hd' hT' hQ' =>
                      lkTcFullStepPrev_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                        (Nat.zero_le M)) hmemWC (hpf.whnfCore_ok (Nat.le_refl f) hv hm' hfp' hS'
                          hd' hT' fun ok r err H' m' hbr' hm'' hr => hQ' ok r err H' m' hbr' hm''
                            fun hok => let ⟨hfr', _, _, _, r', hdr', hdeq⟩ := hr hok
                              ⟨hfr', r', hdr', hdeq⟩))
                    (fun hm' hfp' hS' hd' hT' hQ' =>
                      lkTcFullStepPrev_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                        (Nat.zero_le M)) hmemWCC (hpf.cut.whnfCoreCached_ok (Nat.le_refl f) hv
                          hm' hfp' hS' hd' hT' fun ok r err H' m' hbr' hm'' hr =>
                            hQ' ok r err H' m' hbr' hm'' fun hok =>
                              let ⟨hfr', _, _, _, r', hdr', hdeq⟩ := hr hok
                              ⟨hfr', r', hdr', hdeq⟩))
                    (fun hm' hfp' hS' hd' hT' hQ' =>
                      lkTcFullStepPrev_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                        (Nat.zero_le M)) hmemRR
                          (rank9_lkReduceRecursorH hs hdI hpf (Nat.le_refl f) hv hm' hfp' hS'
                            hd' hT' hQ'))
                    fun ok r err H' m' hbr' hm' hr =>
                      hQ ok r err H' m' (borrowStepH_trans hbr2 hbr')
                        (hs.inv_mono (Nat.le_succ f) hm') fun hok =>
                          let ⟨hfr', r', hdr', hdeq⟩ := hr hok
                          ⟨freshOwnedH_borrow_pre hbr2 hfr', f, Nat.lt_succ_self f, hm', r',
                           hdr', hdeq⟩
                · rw [ite_eq_right ht5]
                  have hlet : ∃ nm ty v b nd, eE = .letE nm ty v b nd :=
                    htagLet.resolve_left (fun h => h.elim ht1 (fun h' => h'.elim ht11 ht5))
                  obtain ⟨nm, ty, val, body, nd, hletEq⟩ := hlet
                  have hdLet : LiveExprIn H2 e (.letE nm ty val body nd) := hletEq ▸ hdE2
                  have hlcLet : lkExprLC (.letE nm ty val body nd) := hletEq ▸ hlcE
                  have htrLet : TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' :=
                    hletEq ▸ htrE
                  ecall2 hs.ctorGet_ok H2 Fr Δ lps f e (.letE nm ty val body nd) 3#32 m2 _ hm2 hdLet
                    (by simp [lkExprNumObjFields]) fun lb m3 hm3 _ _ _ _ _ _ _ _ _ hlb _ _ _ => ?_
                  ecall2 hs.ctorGet_ok H2 Fr Δ lps f e (.letE nm ty val body nd) 2#32 m3 _ hm3 hdLet
                    (by simp [lkExprNumObjFields]) fun lv m4 hm4 _ _ _ _ _ _ _ _ hlv _ _ _ _ => ?_
                  ecall2 hdI.inst1_let_sound H2 S Fr Δ lps f lb lv nm ty val body nd e' A m4 _
                    hv hm4 hfp2 (hlb rfl nm ty val body nd rfl) (hlv rfl nm ty val body nd rfl)
                    hlcLet htrLet heT fun instRaw H5 m5 hbr5 hm5 hinst => ?_
                  have hbr05 := borrowStepH_trans hbr2 hbr5
                  refine fullAdoptExprH hs hm5 (liveFootprint_mono_on hfp hbr05.1)
                    (fun ec H' m' hbr' hm' => honErrR ec H' m' (borrowStepH_trans hbr05 hbr') hm')
                    fun hi0 => ?_
                  obtain ⟨hfrInst0, inst', hdInst, hdeqInst⟩ := hinst hi0
                  have hfrInst := freshOwnedH_borrow_pre hbr2 hfrInst0
                  have hfp5 := liveFootprint_mono_on hfp hbr05.1
                  let Si := HeapReach H5 (fun p => S p ∨ p = instRaw)
                  have hfpSi : LiveFootprint H5 Si :=
                    liveFootprint_reach (hs.inv_noDangling hm5) fun p hp =>
                      hp.elim (hfp5.2 p) (· ▸ denVOfHC_liveObjAtH hdInst)
                  have hSsubI : ∀ p, S p → Si p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                  have hIIn : Si instRaw := TwoZoneReach.root (Or.inr rfl)
                  refine cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                      (Nat.zero_le M)) hmemWCC
                    (hpf.cut.whnfCoreCached_ok (Nat.le_refl f) hv hm5 hfpSi hIIn hdInst
                      (IsDefEqCastB.refl_r hdeqInst) fun okL rl errL H6 m6 hbr6 hm6 hrl => ?_)
                  dsimp only; cases okL
                  · simp only [↓reduceIte]
                    have hfrInst6 := freshOwnedH_comp_borrow hfp hSsubI hIIn (hs.inv_wf hm6)
                      (hs.inv_noDangling hm6) hfrInst hbr6
                    ecall2 hs.dec_drop_ok H6 S Fr Δ lps f instRaw m6 _ hm6
                      (liveFootprint_mono_on hfp hfrInst6.1.1) hfrInst6.2.1
                      fun _ H7 m7 hst7 hm7 =>
                        honErrR errL H7 m7
                          (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                            (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrInst6 hst7) hm7
                  · simp only [Bool.true_eq_false, ↓reduceIte]
                    obtain ⟨hfrRl, _, _, _, rl', hdrl, hdeqRl⟩ := hrl rfl
                    ecall2 hs.dec_scalar_ok H6 Fr Δ lps f m6 _ hm6 fun _ m7 hm7 => ?_
                    ecall2 hs.dec_scalar_ok H6 Fr Δ lps f m7 _ hm7 fun _ m8 hm8 => ?_
                    have hbr06 := borrowStepH_trans hbr05 (borrowStepH_anti hSsubI hbr6)
                    have hfp6 := liveFootprint_mono_on hfp hbr06.1
                    let Srl := HeapReach H6 (fun p => S p ∨ p = rl)
                    have hfpSrl : LiveFootprint H6 Srl :=
                      liveFootprint_reach (hs.inv_noDangling hm8) fun p hp =>
                        hp.elim (hfp6.2 p) (· ▸ denVOfHC_liveObjAtH hdrl)
                    have hSafeIR : LkHandlesSafe H6 S [instRaw, rl] :=
                      hfrRl.2.2 S [instRaw] [] hfp5 hSsubI
                        (fun _ hx => by simp at hx; subst hx; exact hIIn)
                        (lkHandlesSafe_singleton_of_fresh hfp hfrInst)
                    have hDropInst : LkDecDropSafe H6 Srl instRaw := by
                      have h0 := (hSafeIR H6 (hs.inv_wf hm8) (hs.inv_noDangling hm8)
                        (LkHeapExt.refl H6)).1
                      have hEq : (fun p => S p ∨ ∃ x ∈ [rl], p = x) =
                          (fun p => S p ∨ p = rl) := by funext p; simp
                      rwa [hEq] at h0
                    ecall2 hs.dec_drop_ok H6 Srl Fr Δ lps f instRaw m8 _ hm8 hfpSrl hDropInst
                      fun _ H7 m9 hst7 hm9 => ?_
                    have hfrRl7 := freshOwnedH_drop_keep_other hfp (hs.inv_wf hm8)
                      (hs.inv_noDangling hm8) (hs.inv_wf hm9) (hs.inv_noDangling hm9)
                      hfrInst hfrRl hst7
                    exact hstore H7 rl rl' m9 hfrRl7 hm9
                      (denVOfHC_mono_on hst7.1 hfpSrl.1 (TwoZoneReach.root (Or.inr rfl)) hdrl)
                      (.trans hdeqInst hdeqRl)
          have hafterEasy : ∀ tag m1, invH H Fr Δ lps f m1 →
              ((tag = 1#32 ∨ tag = 11#32 ∨ tag = 5#32) ∨
                ∃ nm ty v b nd, eE = .letE nm ty v b nd) →
              (tag = 11#32 → ∃ snN idxN pe, eE = .proj snN idxN pe) →
              (tag = 5#32 → ∃ fE aE, eE = .app fE aE) →
              leanTcWhnfCoreAfterEasy (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                rt tc e tag cr cp cache Q m1 :=
            fun tag m1 hm1 htagLet h11' h5' => by
            dsimp only [leanTcWhnfCoreAfterEasy]
            obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H Fr Δ lps f m1 hm1
            refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
            cases cache
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hdisp H tag m1 (borrowStepH_refl_2 S H) hm1 htagLet h11' h5'
            · simp only [↓reduceIte]
              ecall2 hs.syncEnv_ok H Fr Δ lps f m1 _ hm1 fun m2 hm2 => ?_
              ecall2 hs.mapFind_whnf_sound H S Fr Δ lps f (st + 88#64) e e' A m2 _ hv hm2 hfp
                (Or.inl rfl) hdV heT fun hit H3 m3 hbr3 hm3 hhit => ?_; dsimp only
              have hfp3 := liveFootprint_mono_on hfp hbr3.1
              by_cases h2' : hit = 2#64
              · rw [ite_eq_left h2']
                exact fullFailH hs hm3 hfp3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                  fun ec H4 m4 hbr4 hm4 => honErr ec H4 m4 (borrowStepH_trans hbr3 hbr4) hm4
              · rw [ite_eq_right h2']; by_cases hh0 : hit ≠ 0#64
                · rw [ite_eq_left hh0]; obtain ⟨r', hdr', hdeq'⟩ := hhit h2' hh0
                  let Sh := HeapReach H3 (fun p => S p ∨ p = hit)
                  have hfpSh : LiveFootprint H3 Sh :=
                    liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
                      hp.elim (hfp3.2 p) (· ▸ denVOfHC_liveObjAtH hdr')
                  have hSsubH : ∀ p, S p → Sh p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                  ecall2 hs.inc_ok H3 Sh Fr Δ lps f hit m3 _ hm3 hfpSh (denVOfHC_liveObjAtH hdr')
                    fun H4 m4 hbr4 hfrH hm4 =>
                      fullRecDepthExitH hs hm4 fun m5 hm5 =>
                        hQ true hit 0#32 H4 m5
                          (borrowStepH_trans hbr3 (borrowStepH_anti hSsubH hbr4))
                          (hs.inv_mono (Nat.le_succ f) hm5) fun _ =>
                            ⟨freshOwnedH_borrow_pre hbr3 (freshOwnedH_anti hSsubH hfrH),
                             f, Nat.lt_succ_self f, hm5, r',
                             denVOfHC_mono_on hbr4.1 hfpSh.1 (TwoZoneReach.root (Or.inr rfl)) hdr',
                             hdeq'⟩
                · rw [ite_eq_right hh0]; exact hdisp H3 tag m3 hbr3 hm3 htagLet h11' h5'
          ecall2 hs.tag_ok H Fr Δ lps f e eE m0 _ hm0f hdE
            fun tag m1 hm1 _ h10 _ _ _ h5 h11 _ _ _ hvalid => ?_; dsimp only
          by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
              tag = 6#32 ∨ tag = 9#32
          · rw [ite_eq_left heasy]
            ecall2 hs.inc_ok H S Fr Δ lps f e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
              fun H2 m2 hbr2 hfrE hm2 =>
                fullRecDepthExitH hs hm2 fun m3 hm3 =>
                  hQ true e 0#32 H2 m3 hbr2 (hs.inv_mono (Nat.le_succ f) hm3) fun _ =>
                    ⟨hfrE, f, Nat.lt_succ_self f, hm3, e',
                     denVOfHC_mono_on hbr2.1 hfp.1 hSe hdV, heT⟩
          · rw [ite_eq_right heasy]; by_cases hmd : tag = 10#32
            · rw [ite_eq_left hmd]; obtain ⟨md, ch, rfl⟩ := h10 hmd
              have htrCh : TrExprS env lkenv lps Δ ch e' := tc_whnf_mdata_sound htrE
              ecall2 hs.ctorGet_ok H Fr Δ lps f e (.mdata md ch) 1#32 m1 _ hm1 hdE
                (by simp [lkExprNumObjFields]) fun chP m2 hm2 hchS _ _ hch _ _ _ _ _ _ _ _ _ => ?_
              refine cCall_fullRec_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                  (Nat.zero_le M)) hmemWCC
                (hpf.cut.whnfCoreCached_ok (Nat.le_refl f) hv hm2 hfp (hchS hfp.1 hSe)
                  ⟨ch, hch rfl md ch rfl, hlcE, hcohE.2, htrCh⟩ heT
                  fun ok r err H3 m3 hbr3 hm3 hr => ?_)
              exact fullRecDepthExitH hs hm3 fun m4 hm4 =>
                hQ ok r err H3 m4 hbr3 (hs.inv_mono (Nat.le_succ f) hm4) fun hok =>
                  let ⟨hfr3, _, _, _, r', hdr', hdeq'⟩ := hr hok
                  ⟨hfr3, f, Nat.lt_succ_self f, hm4, r', hdr', hdeq'⟩
            · rw [ite_eq_right hmd]
              have hrem : (tag = 1#32 ∨ tag = 11#32 ∨ tag = 5#32) ∨
                  ∃ nm ty v b nd, eE = .letE nm ty v b nd := by
                rcases hvalid with h0 | hlet
                · rcases h0 with h | h | h | h | h | h | h | h | h | h | h
                  · exact absurd (Or.inl h) heasy
                  · exact absurd (Or.inr (Or.inl h)) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inl h))) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h)))) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) heasy
                  · exact absurd h hmd
                  · exact Or.inl (Or.inl h)
                  · exact Or.inl (Or.inr (Or.inl h))
                  · exact Or.inl (Or.inr (Or.inr h))
                · exact Or.inr hlet
              by_cases hfv : tag = 1#32
              · rw [ite_eq_left hfv]
                ecall2 hs.isLetFvar_ok H Fr Δ lps f e eE m1 _ hm1 hdE fun (il, ()) m2 hm2 => ?_
                dsimp only; by_cases hil : il = 0#32
                · rw [ite_eq_left hil]
                  ecall2 hs.inc_ok H S Fr Δ lps f e m2 _ hm2 hfp (liveExprIn_liveObjAtH hdE)
                    fun H3 m3 hbr3 hfrE hm3 =>
                      fullRecDepthExitH hs hm3 fun m4 hm4 =>
                        hQ true e 0#32 H3 m4 hbr3 (hs.inv_mono (Nat.le_succ f) hm4) fun _ =>
                          ⟨hfrE, f, Nat.lt_succ_self f, hm4, e',
                           denVOfHC_mono_on hbr3.1 hfp.1 hSe hdV, heT⟩
                · rw [ite_eq_right hil]; exact hafterEasy tag m2 hm2 hrem h11 h5
              · rw [ite_eq_right hfv]; exact hafterEasy tag m1 hm1 hrem h11 h5

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 fuelCut_inferTypeCoreH
#assert_std3 fuelCut_inferTypeCore_sortH
#assert_std3 fuelCut_whnfCoreCachedH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicFuel

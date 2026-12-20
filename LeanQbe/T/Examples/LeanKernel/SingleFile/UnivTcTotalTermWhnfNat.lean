/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total Memory-Safe Termination of Projection & Nat Reduction (`SingleFile/UnivTcTotalTermWhnfNat`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Track `hSafe-A1` shard proving
total memory-safe termination for ALL projection & `Nat` reduction functions of `lkTcFullRecMod`:
`reduce_proj_core`, `lk_tc_reduce_proj_core`, `reduce_proj`, `reduce_bin_nat_op`, `reduce_pow`,
`reduce_shiftLeft`, `reduce_bin_nat_pred`, `reduce_nat`, and `lk_tc_reduce_nat`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWhnfNat

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
  (lkNatSizeInBytes limbLenNat_le_of_lt_pow)
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum (limbLenNat)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
  (kBudget kBudget_pos kBudget_sub1_rank)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rc_le_add1 bufA bufF lkNatBinOpEval)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat (lkNatBinOpStrictOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermWhnfNat leaked arch imports: {arch.toList}"

private theorem ext_mem_wn (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_ext_wn {Γext : Env} {n : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext n) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_wn _ hex) h

local macro "ecallC" h:term : tactic =>
  `(tactic| (refine cCall_ext_wn ($h) (by decide)))

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 5. Projection & Nat Reduction Total Termination (`reduce_proj*`, `reduce_nat*`) -/

private theorem msReduceProjCoreBody {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k sname snN idx ownC cur curE m Q} (isOwn : Bool)
    (hOwn : isOwn = false → ownC = 1#64)
    (hm : invMs H (if isOwn = true then rcAdd1 R ownC else R) A F d k m)
    (hsn : LiveNameIn H sname snN) (hcur : LiveExprIn H cur curE)
    (hRcur : RcReachMs R_env (if isOwn = true then rcAdd1 R ownC else R) H cur)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    leanTcReduceProjCoreBody (lkTcFullStepPrev Γext n) rt tc sname idx ownC cur Q m := by
  dsimp only [leanTcReduceProjCoreBody]
  let Rcur : BitVec 64 → Nat := if isOwn = true then rcAdd1 R ownC else R
  have hLeR : ∀ p, R p ≤ Rcur p := fun p => by
    dsimp only [Rcur]; cases isOwn
    · exact Nat.le_refl _
    · simp only [↓reduceIte, rcAdd1]; omega
  have hDropOwn : ∀ {H1 R1 m1} {cont : Mem 64 → Prop},
      invMs H1 (if isOwn = true then rcAdd1 R1 ownC else R1) A F d k m1 →
      (∀ H2 m2, MsStep R_env R1 H1 H2 → invMs H2 R1 A F d k m2 → cont m2) →
      cDec (lkTcFullStepPrev Γext n) rt ownC cont m1 := fun {H1 R1 m1 cont} hm1 hk => by
    cases isOwn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm1; rw [hOwn rfl]
      ecallC hs.inv.dec_scalar_ok hm1 fun _ m2 hm2 => hk H1 m2 (msStep_refl _ _ H1) hm2
    · simp only [↓reduceIte] at hm1
      ecallC hs.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 => hk H2 m2 hst2 hm2
  refine msCollectAppArgs hs hm hcur hRcur
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m2 hext1 hm2 => by
          have hm2b : invMs H1 Rcur (bufA A 0#64 0) (bufF 0#64 0 [] F) d k m2 := by
            simpa [bufA, bufF, Rcur] using hm2
          ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm2b fun m3 hm3 =>
            hDropOwn hm3 fun H2 m4 hst2 hm4 =>
              hQ false false 0#64 ec H2 m4
                (msStep_trans_le hs.inv hLeR hm (msStep_weaken hLeR (msStep_of_heapExt hext1)) hst2)
                (by simpa using hm4) fun h => by cases h)
    fun data sz mk mkE capB ptrs m1 hmk0 hlen hszLe hda0 htok hmk hRmk hptrs hm1 => ?_
  rw [ite_eq_right hmk0]
  have hFree : ∀ res H1 m2, MsStep R_env Rcur H H1 →
      invMs H1 (if res.1 = true ∧ res.2.1 = true then rcAdd1 Rcur res.2.2.1 else Rcur)
        (bufA A data capB) (bufF data capB ptrs F) d k m2 →
      (res.1 = true → res.2.1 = true → ∃ rE, LiveExprIn H1 res.2.2.1 rE) →
      cCall0 (lkTcFullStepPrev Γext n) "lk_tc_u64_vec_free" t2 (rt, data, ())
        (cDec (lkTcFullStepPrev Γext n) rt ownC (fun m' => Q res m')) m2 := by
    rintro ⟨ok, hv, r, err, ⟨⟩⟩ H1 m2 hst1 hm2 hres
    dsimp only at hm2 hres
    ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm2 fun m3 hm3 => ?_
    by_cases hokv : ok = true ∧ hv = true
    · rw [ite_eq_left hokv] at hm3
      obtain ⟨rE, hrE⟩ := hres hokv.1 hokv.2
      have hcomm : rcAdd1 Rcur r =
          if isOwn = true then rcAdd1 (rcAdd1 R r) ownC else rcAdd1 R r := by
        dsimp only [Rcur]; cases isOwn <;> simp [rcAdd1_comm_c]
      have hm3' := hs.inv.inv_R_eq hcomm hm3
      refine hDropOwn hm3' fun H2 m4 hst2 hm4 =>
        hQ ok hv r err H2 m4
          (msStep_trans_le hs.inv hLeR hm (msStep_weaken hLeR hst1) (msStep_weaken_add1 hst2))
          (by rw [ite_eq_left hokv]; exact hm4) fun _ _ =>
            ⟨rE, liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 r) hrE⟩
    · rw [ite_eq_right hokv] at hm3
      refine hDropOwn hm3 fun H2 m4 hst2 hm4 =>
        hQ ok hv r err H2 m4 (msStep_trans_le hs.inv hLeR hm (msStep_weaken hLeR hst1) hst2)
          (by rw [ite_eq_right hokv]; exact hm4) fun h1 h2 => absurd ⟨h1, h2⟩ hokv
  ecallC hs.inv.tag_expr_ok hm1 hmk fun mt _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hmt : mt ≠ 4#32
  · rw [ite_eq_left hmt]
    exact hFree (true, false, 0#64, 0#32, ()) H m1 (msStep_refl _ _ H)
      (by simpa using hm1) fun _ h => by cases h
  · rw [ite_eq_right hmt]; have hmt4 : mt = 4#32 := Decidable.of_not_not hmt
    obtain ⟨mkN, mkUs, rfl⟩ := h4 hmt4
    refine cgetConst0 hs.inv hm1 hmk hRmk fun mkNm _ hmkN => ?_
    dsimp only [whnfTcGetCinfo]
    refine msWhnfFindCinfo hs hm1 hmkN fun ci hci => ?_
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (liveObj_of_name_c hmkN)
        fun ec H1 m2 hext1 hm2 =>
          hFree (false, false, 0#64, ec, ()) H1 m2 (msStep_of_heapExt hext1)
            (by simpa using hm2) fun h => by cases h
    · rw [ite_eq_right hci0]
      obtain ⟨cinfo, hciL, hRci⟩ := hci hci0
      ecallC hs.env.cinfoIsCtor_ok hm1 hciL fun isc hisc => ?_; dsimp only
      by_cases hisc0 : isc = 0#32
      · rw [ite_eq_left hisc0]
        exact hFree (true, false, 0#64, 0#32, ()) H m1 (msStep_refl _ _ H)
          (by simpa using hm1) fun _ h => by cases h
      · rw [ite_eq_right hisc0]; obtain ⟨cv, rfl⟩ := hisc hisc0
        ecallC hs.env.cinfoVal_ok hm1 hciL hRci fun cval hRcval _ _ hcv _ => ?_
        ecallC hs.env.ctorValInduct_ok hm1 (hcv cv rfl) hRcval fun indNm hindNm _ => ?_
        obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm1
        refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
        refine msWhnfNameEq hs hm1 hindNm hsn fun eqN => ?_; dsimp only
        cases eqN
        · simp only [↓reduceIte]
          exact hFree (true, false, 0#64, 0#32, ()) H m1 (msStep_refl _ _ H)
            (by simpa using hm1) fun _ h => by cases h
        · simp only [Bool.true_eq_false, ↓reduceIte]
          ecallC hs.env.ctorValNparams_ok hm1 (hcv cv rfl) hRcval fun npObj hnpObj _ => ?_
          ecallC hs.expr.natToU64Sat_ok hm1 hnpObj fun np _ => ?_; dsimp only
          by_cases hRng : idx.ult sz = true ∧ np.ult (sz - idx) = true
          · rw [ite_eq_left hRng]
            have hidxLt : idx.toNat < sz.toNat := by
              have h := hRng.1; simp only [BitVec.ult, decide_eq_true_eq] at h; exact h
            have hnpLt : np.toNat < (sz - idx).toNat := by
              have h := hRng.2; simp only [BitVec.ult, decide_eq_true_eq] at h; exact h
            have hsub : (sz - idx).toNat = sz.toNat - idx.toNat :=
              BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
            have hsumLt : np.toNat + idx.toNat < ptrs.length := by omega
            have hdNe : data ≠ 0#64 := fun hd => by
              have hsz0 := (hda0 hd).1; rw [hsz0] at hidxLt; simp at hidxLt
            have hOff : data + (np + idx) * 8#64 =
                data + BitVec.ofNat 64 ((np.toNat + idx.toNat) * 8) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            obtain ⟨Ra, hma⟩ := hs.inv.inv_bufF_rd64 hm1 hdNe (np.toNat + idx.toNat) hsumLt
            rw [← hOff] at hma
            refine ⟨ptrs[np.toNat + idx.toNat], Ra, hma, ?_⟩
            obtain ⟨argE, hargE, _⟩ := hptrs _ (List.getElem_mem hsumLt)
            ecallC hs.inv.inc_ok hm1 (liveExprIn_liveObjAtH hargE) fun H1 m2 hext1 hm2 =>
              hFree (true, true, ptrs[np.toNat + idx.toNat], 0#32, ()) H1 m2
                (msStep_of_heapExt hext1) (by simpa using hm2) fun _ _ =>
                  ⟨argE, liveExprIn_mono hext1.1 hargE⟩
          · rw [ite_eq_right hRng]
            exact hFree (true, false, 0#64, 0#32, ()) H m1 (msStep_refl _ _ H)
              (by simpa using hm1) fun _ h => by cases h

theorem msRank3_reduceProjCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k c sname idx cE snN m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (hc : LiveExprIn H c cE) (hRc : RcReachMs R_env R H c)
    (hsn : LiveNameIn H sname snN) (hRsn : RcReachMs R_env R H sname)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_proj_core" t5 tExpOE
      (rt, tc, c, sname, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_proj_core ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_proj_core) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcReduceProjCoreSpec]
  have hScalarBody : ∀ m0, invMs H R A F d k m0 →
      leanTcReduceProjCoreBody (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt tc sname idx
        1#64 c Q m0 := fun m0 hm0 =>
    msReduceProjCoreBody hs false (fun _ => rfl) (by simpa using hm0) hsn hc (by simpa using hRc) hQ
  ecallC hs.inv.tag_expr_ok hm hc fun ct _ _ _ _ _ _ _ _ _ h9 _ _ _ => ?_; dsimp only
  by_cases hct9 : ct = 9#32
  · rw [ite_eq_left hct9]; obtain ⟨litV, rfl⟩ := h9 hct9
    refine cgetLit hs.inv hm hc hRc fun lit _ hlit => ?_
    ecallC hs.inv.tag_lit_ok hm hlit fun lt _ _ => ?_; dsimp only
    by_cases hlt1 : lt = 1#32
    · rw [ite_eq_left hlt1]
      ecallC hs.expr.strLitToCtor_ok hm hc hRc fun scRaw H1 m1 hst1 hm1 hsc => ?_
      refine msAdoptExpr hs.inv hm1
        (fun ec H2 m2 hext2 hm2 => by
          ecallC hs.inv.dec_scalar_ok hm2 fun _ m3 hm3 =>
            hQ false false 0#64 ec H2 m3 (msStep_ext_inv hs.inv hm hst1 hext2)
              (by simpa using hm3) fun h => by cases h)
        fun hsc0 hm1' => ?_
      obtain ⟨scE, hscE⟩ := hsc hsc0
      have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm1' hscE)) hmemW
        (msRank2_whnf hs hcut hprev hk hm1' hscE (rcReachMs_self_add1 R_env R H1 scRaw)
          fun okW wc errW H2 m2 hst2 hm2 hwc => ?_)
      have hst02R : MsStep R_env R H H2 :=
        msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
      cases okW
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 => by
          ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 =>
            hQ false false 0#64 errW H3 m4 (msStep_trans_inv hs.inv hm hst02R hst3)
              (by simpa using hm4) fun h => by cases h
      · simp only [↓reduceIte] at hm2 ⊢
        obtain ⟨wcE, hwcE⟩ := hwc rfl
        ecallC hs.inv.dec_scalar_ok hm2 fun _ m3 hm3 => by
          ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 => ?_
          have hm4' := hs.inv.inv_R_eq (rcAdd1_comm_c R scRaw wc) hm4
          ecallC hs.inv.dec_ok hm4' fun _ H3 m5 hst3 hm5 =>
            have hst03R := msStep_trans_inv hs.inv hm hst02R (msStep_weaken_add1 hst3)
            msReduceProjCoreBody hs true (fun h => by cases h) (by simpa using hm5)
              (liveNameIn_msStep hst03R hRsn hsn)
              (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 wc) hwcE)
              (by simpa using rcReachMs_self_add1 R_env R H3 wc)
              fun ok hv r err H4 m6 hst4 hm6 hres =>
                hQ ok hv r err H4 m6 (msStep_trans_inv hs.inv hm hst03R hst4) hm6 hres
    · rw [ite_eq_right hlt1]; exact hScalarBody m hm
  · rw [ite_eq_right hct9]; exact hScalarBody m hm

theorem msRank4_lkReduceProjCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k c sname idx cE snN m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (hc : LiveExprIn H c cE) (hRc : RcReachMs R_env R H c)
    (hsn : LiveNameIn H sname snN) (hRsn : RcReachMs R_env R H sname)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_reduce_proj_core" t4 t1
      (tc, c, sname, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_proj_core ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lk_tc_reduce_proj_core) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, lkTcReduceProjCoreSpec]
  exact msWrapExpOE (fn := lean__tc_reduce_proj_core) hs.inv
    (lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC))
    rfl rfl (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hm
    (fun _ h => msRank3_reduceProjCore hs hcut hprev hk hm hc hRc hsn hRsn h) hQ

theorem msRank4_reduceProj {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e sn idx pe cr cp m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.proj sn idx pe)) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_reduce_proj" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_proj ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_reduce_proj) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcReduceProjSpec]
  refine cgetProj1 hs.inv hm he hRe fun idxNat _ hidxNat => ?_
  ecallC hs.expr.toProjIdx_ok hm hidxNat fun idxV => ?_; dsimp only
  by_cases hbad : idxV = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hbad]
    exact hQ true false 0#64 0#32 H m (msStep_refl R_env R H) (by simpa using hm)
      fun _ h => by cases h
  · rw [ite_eq_right hbad]
    refine cgetProj2 hs.inv hm he hRe fun inner hRin hpe => ?_
    have hafterC : ∀ c cE H1 m1, MsStep R_env R H H1 → invMs H1 (rcAdd1 R c) A F d k m1 →
        LiveExprIn H1 c cE →
        cGet (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) e 0#32 (fun snP =>
          cCall (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) "lean__tc_reduce_proj_core" t5 tExpOE
            (rt, tc, c, snP, idxV, ()) (fun res =>
              cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt c
                (fun m' => Q res m'))) m1 := by
      intro c cE H1 m1 hst1 hm1 hc1
      have he1 := liveExprIn_msStep hst1 hRe he
      have hRe1 := rcReach_step_inv hs.inv hm hst1 hRe
      refine cgetProj0 hs.inv hm1 he1 (rcReachMs_add1 hRe1) fun snP hRsn hsn => ?_
      have hmemP : lean__tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemP
        (msRank3_reduceProjCore hs hcut hprev hk hm1 hc1 (rcReachMs_self_add1 R_env R H1 c)
          hsn hRsn fun ok hv r err H2 m2 hst2 hm2 hres => ?_)
      by_cases hokv : ok = true ∧ hv = true
      · rw [ite_eq_left hokv] at hm2
        obtain ⟨rE, hrE⟩ := hres hokv.1 hokv.2
        have hm2' := hs.inv.inv_R_eq (rcAdd1_comm_c R c r) hm2
        ecallC hs.inv.dec_ok hm2' fun _ H3 m3 hst3 hm3 =>
          hQ ok hv r err H3 m3
            (msStep_trans_inv hs.inv hm hst1
              (msStep_trans_le hs.inv (rc_le_add1 R c) hm1
                (msStep_weaken_add1 hst2) (msStep_weaken_add1 hst3)))
            (by rw [ite_eq_left hokv]; exact hm3) fun _ _ =>
              ⟨rE, liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 r) hrE⟩
      · rw [ite_eq_right hokv] at hm2
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          hQ ok hv r err H3 m3
            (msStep_trans_inv hs.inv hm hst1
              (msStep_trans_le hs.inv (rc_le_add1 R c) hm1 (msStep_weaken_add1 hst2) hst3))
            (by rw [ite_eq_right hokv]; exact hm3) fun h1 h2 => absurd ⟨h1, h2⟩ hokv
    cases cp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm hpe)) hmemW
        (msRank2_whnf hs hcut hprev hk hm hpe hRin fun ok w err H1 m1 hst1 hm1 hw => ?_)
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
        ecallC hs.inv.dec_scalar_ok hm1 fun _ m2 hm2 =>
          hQ false false 0#64 err H1 m2 hst1 (by simpa using hm2) fun h => by cases h
      · simp only [↓reduceIte] at hm1 ⊢
        obtain ⟨wE, hwE⟩ := hw rfl
        ecallC hs.inv.dec_scalar_ok hm1 fun _ m2 hm2 => by
          ecallC hs.inv.dec_scalar_ok hm2 fun _ m3 hm3 => hafterC w wE H1 m3 hst1 hm3 hwE
    · simp only [↓reduceIte]
      have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemWC
        (msRank1_whnfCore hcut hk hm hpe hRin fun ok wc err H1 m1 hst1 hm1 hwc => ?_)
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
        ecallC hs.inv.dec_scalar_ok hm1 fun _ m2 hm2 =>
          hQ false false 0#64 err H1 m2 hst1 (by simpa using hm2) fun h => by cases h
      · simp only [↓reduceIte] at hm1 ⊢
        obtain ⟨_, _, _, wcE, hwcE⟩ := hwc rfl
        ecallC hs.inv.dec_scalar_ok hm1 fun _ m2 hm2 => by
          ecallC hs.inv.dec_scalar_ok hm2 fun _ m3 hm3 => hafterC wc wcE H1 m3 hst1 hm3 hwcE

private theorem msLimbLen_lt_of_lt_pow64 {n : Nat}
    (hlt : n < 2 ^ (64 * (lkMaxMpzLimbs - 1))) : limbLenNat n ≠ lkMaxMpzLimbs := by
  have hle := limbLenNat_le_of_lt_pow hlt
  have hpos : 0 < lkMaxMpzLimbs := by decide
  omega

private theorem msPow_strictOk_small {n1 n2 : Nat} (h : n1 = 0 ∨ n1 = 1 ∨ n2 = 0) :
    lkNatBinOpStrictOk 8#32 n1 n2 := by
  intro _; simp only [lkNatBinOpEval, show (8#32 : BitVec 32) ≠ 2#32 by decide,
    show (8#32 : BitVec 32) ≠ 3#32 by decide, show (8#32 : BitVec 32) ≠ 4#32 by decide,
    show (8#32 : BitVec 32) ≠ 5#32 by decide, show (8#32 : BitVec 32) ≠ 6#32 by decide,
    show (8#32 : BitVec 32) ≠ 7#32 by decide, ↓reduceIte]
  have hle1 : n1 ^ n2 ≤ 1 := by
    rcases h with rfl | rfl | rfl
    · cases n2 <;> simp
    · simp
    · simp
  exact msLimbLen_lt_of_lt_pow64 (Nat.lt_of_le_of_lt hle1
    (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) (by unfold lkMaxMpzLimbs; omega))))

private theorem msPow_strictOk_guarded {n1 n2 : Nat} {maxSz kCnt : BitVec 64}
    (hkNe : kCnt ≠ 0#64) (hkEq : kCnt.toNat = n2)
    (hmax : maxSz.toNat < (lkMaxMpzLimbs - 1) * 8)
    (hn1 : n1 < 2 ^ (8 * (lkNatSizeInBytes n1).toNat))
    (hguard : (maxSz / kCnt).ult (lkNatSizeInBytes n1) = false) :
    lkNatBinOpStrictOk 8#32 n1 n2 := by
  intro _; simp only [lkNatBinOpEval, show (8#32 : BitVec 32) ≠ 2#32 by decide,
    show (8#32 : BitVec 32) ≠ 3#32 by decide, show (8#32 : BitVec 32) ≠ 4#32 by decide,
    show (8#32 : BitVec 32) ≠ 5#32 by decide, show (8#32 : BitVec 32) ≠ 6#32 by decide,
    show (8#32 : BitVec 32) ≠ 7#32 by decide, ↓reduceIte]
  have hkPos : 0 < n2 := by
    rw [← hkEq]; exact Nat.pos_of_ne_zero fun h => hkNe (BitVec.eq_of_toNat_eq h)
  have hleDiv : (lkNatSizeInBytes n1).toNat ≤ (maxSz / kCnt).toNat := by
    unfold BitVec.ult at hguard; simp only [decide_eq_false_iff_not, Nat.not_lt] at hguard
    exact hguard
  rw [BitVec.toNat_udiv, hkEq] at hleDiv
  have hmul : (lkNatSizeInBytes n1).toNat * n2 ≤ maxSz.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right n2 hleDiv) (Nat.div_mul_le_self maxSz.toNat n2)
  have hlt1 : n1 ^ n2 < (2 ^ (8 * (lkNatSizeInBytes n1).toNat)) ^ n2 :=
    Nat.pow_lt_pow_left hn1 (Nat.ne_of_gt hkPos)
  rw [← Nat.pow_mul] at hlt1
  have hlt2 : 2 ^ (8 * (lkNatSizeInBytes n1).toNat * n2) ≤ 2 ^ (64 * (lkMaxMpzLimbs - 1)) :=
    Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; omega)
  exact msLimbLen_lt_of_lt_pow64 (Nat.lt_of_lt_of_le hlt1 hlt2)

private theorem msShl_strictOk_guarded {n1 n2 : Nat} {maxSz kCnt : BitVec 64}
    (hkEq : kCnt.toNat = n2) (hmax : maxSz.toNat < (lkMaxMpzLimbs - 1) * 8)
    (hn1 : n1 < 2 ^ (8 * (lkNatSizeInBytes n1).toNat))
    (hguard : ¬ (maxSz.ult (lkNatSizeInBytes n1) = true ∨
      (maxSz - lkNatSizeInBytes n1).ult ((kCnt >>> 3#64) + 1#64) = true)) :
    lkNatBinOpStrictOk 14#32 n1 n2 := by
  intro _; simp only [lkNatBinOpEval, show (14#32 : BitVec 32) ≠ 2#32 by decide,
    show (14#32 : BitVec 32) ≠ 3#32 by decide, show (14#32 : BitVec 32) ≠ 4#32 by decide,
    show (14#32 : BitVec 32) ≠ 5#32 by decide, show (14#32 : BitVec 32) ≠ 6#32 by decide,
    show (14#32 : BitVec 32) ≠ 7#32 by decide, show (14#32 : BitVec 32) ≠ 8#32 by decide,
    show (14#32 : BitVec 32) ≠ 11#32 by decide, show (14#32 : BitVec 32) ≠ 12#32 by decide,
    show (14#32 : BitVec 32) ≠ 13#32 by decide, ↓reduceIte]
  have h1 : (lkNatSizeInBytes n1).toNat ≤ maxSz.toNat := by
    have hnot : maxSz.ult (lkNatSizeInBytes n1) ≠ true := fun h => hguard (Or.inl h)
    unfold BitVec.ult at hnot; exact Nat.le_of_not_lt fun h => hnot (decide_eq_true h)
  have h2 : ((kCnt >>> 3#64) + 1#64).toNat ≤ (maxSz - lkNatSizeInBytes n1).toNat := by
    have hnot : (maxSz - lkNatSizeInBytes n1).ult ((kCnt >>> 3#64) + 1#64) ≠ true :=
      fun h => hguard (Or.inr h)
    unfold BitVec.ult at hnot; exact Nat.le_of_not_lt fun h => hnot (decide_eq_true h)
  have hsub : (maxSz - lkNatSizeInBytes n1).toNat = maxSz.toNat - (lkNatSizeInBytes n1).toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
  have hshr : ((kCnt >>> 3#64) + 1#64).toNat = n2 / 8 + 1 := by
    have hlt := kCnt.isLt
    have hs : (kCnt >>> 3#64).toNat = n2 / 8 := by
      rw [← hkEq, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
        show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_add, hs, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [hsub, hshr] at h2
  rw [Nat.shiftLeft_eq]
  have hlt1 : n1 * 2 ^ n2 < 2 ^ (8 * (lkNatSizeInBytes n1).toNat) * 2 ^ (8 * (n2 / 8 + 1)) :=
    Nat.mul_lt_mul_of_lt_of_le hn1 (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_pos (by decide))
  rw [← Nat.pow_add] at hlt1
  have hlt2 : 2 ^ (8 * (lkNatSizeInBytes n1).toNat + 8 * (n2 / 8 + 1)) ≤
      2 ^ (64 * (lkMaxMpzLimbs - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  exact msLimbLen_lt_of_lt_pow64 (Nat.lt_of_lt_of_le hlt1 hlt2)

theorem msRank3_reduceBinNatOp {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k op e f a1 a2 checkSize m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.app (.app f a1) a2))
    (hRe : RcReachMs R_env R H e)
    (hcs : (checkSize = true → op = 2#32 ∨ op = 3#32 ∨ op = 4#32) ∧
      (checkSize = false → op ≠ 2#32 ∧ op ≠ 4#32 ∧ op ≠ 8#32 ∧ op ≠ 14#32))
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_bin_nat_op" tBinNat tExpOE
      (rt, tc, op, e, checkSize, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_bin_nat_op ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_bin_nat_op) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcReduceBinNatOpSpec]
  refine cgetApp0 hs.inv hm he hRe fun ef hRef hef => ?_
  refine cgetApp1 hs.inv hm hef hRef fun a1P hRa1 ha1 => ?_
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm ha1)) hmemW
    (msRank2_whnf hs hcut hprev hk hm ha1 hRa1 fun ok1 arg1 err1 H1 m1 hst1 hm1 harg1 => ?_)
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
    exact hQ false false 0#64 err1 H1 m1 hst1 (by simpa using hm1) fun h => by cases h
  · simp only [↓reduceIte] at hm1 ⊢
    obtain ⟨arg1E, harg1E⟩ := harg1 rfl
    ecallC hs.expr.exprToNatVal_ok hm1 harg1E (rcReachMs_self_add1 R_env R H1 arg1)
      fun v1 hv1 => ?_; dsimp only
    by_cases hv10 : v1 = 0#64
    · rw [ite_eq_left hv10]
      ecallC hs.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 =>
        hQ true false 0#64 0#32 H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2)
          (by simpa using hm2) fun _ h => by cases h
    · rw [ite_eq_right hv10]; obtain ⟨n1, hv1N, hRv1⟩ := hv1 hv10
      have he1 := liveExprIn_msStep hst1 hRe he
      have hRe1 := rcReach_step_inv hs.inv hm hst1 hRe
      refine cgetApp1 hs.inv hm1 he1 (rcReachMs_add1 hRe1) fun a2P hRa2 ha2 => ?_
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm1 ha2)) hmemW
        (msRank2_whnf hs hcut hprev hk hm1 ha2 hRa2 fun ok2 arg2 err2 H2 m2 hst2 hm2 harg2 => ?_)
      have hst02R := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
      cases ok2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          hQ false false 0#64 err2 H3 m3 (msStep_trans_inv hs.inv hm hst02R hst3)
            (by simpa using hm3) fun h => by cases h
      · simp only [↓reduceIte] at hm2 ⊢
        obtain ⟨arg2E, harg2E⟩ := harg2 rfl
        ecallC hs.expr.exprToNatVal_ok hm2 harg2E (rcReachMs_self_add1 R_env _ H2 arg2)
          fun v2 hv2 => ?_; dsimp only
        by_cases hv20 : v2 = 0#64
        · rw [ite_eq_left hv20]
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 => by
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
              hQ true false 0#64 0#32 H4 m4
                (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm hst02R (msStep_weaken_add1 hst3)) hst4)
                (by simpa using hm4) fun _ h => by cases h
        · rw [ite_eq_right hv20]; obtain ⟨n2, hv2N, hRv2⟩ := hv2 hv20
          obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm2
          refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
          have hv1_2 := liveNatIn_msStep hst2 hRv1 hv1N
          have hRv1_2 := rcReachMs_add1 (x := arg2) (rcReach_step_inv hs.inv hm1 hst2 hRv1)
          have hNormal : ∀ rRaw H3 m3, MsStep R_env (rcAdd1 (rcAdd1 R arg1) arg2) H2 H3 →
              invMs H3 (if rRaw = 0#64 then rcAdd1 (rcAdd1 R arg1) arg2
                else rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) rRaw) A F d k m3 →
              (rRaw ≠ 0#64 → ∃ rE, LiveExprIn H3 rRaw rE ∧
                ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32) → ∃ n, rE = .lit (.natVal n))) →
              mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) tc rRaw
                (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                  (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                    (fun m' => Q (false, false, 0#64, ec, ()) m')))
                (fun res m5 =>
                  if checkSize = true then
                    cGet (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) res 0#32 (fun lit =>
                    cGet (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) lit 0#32 (fun rnat =>
                    cCall1 (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) "lk_nat_size_in_bytes"
                      t1 i64 (rnat, ()) (fun nb =>
                    cCall1 (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) "lk_tc_check_nat_size"
                      t2 i32 (tc, nb, ()) (fun okS m6 =>
                    if okS = 0#32 then
                      mRd32 (tc + 72#64) (fun ec =>
                        cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt res
                          (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                            (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                              (fun m' => Q (false, false, 0#64, ec, ()) m')))) m6
                    else
                      cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                          (fun m' => Q (true, true, res, 0#32, ()) m')) m6)))) m5
                  else
                    cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                        (fun m' => Q (true, true, res, 0#32, ()) m')) m5) m3 := by
            intro rRaw H3 m3 hst3 hm3 hrRaw
            have hst03R := msStep_trans_inv hs.inv hm hst02R
              (msStep_weaken_add1 (msStep_weaken_add1 hst3))
            refine msAdoptExpr hs.inv hm3
              (fun ec H4 m4 hext4 hm4 => by
                ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
                  ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
                    hQ false false 0#64 ec H6 m6
                      (msStep_trans_inv hs.inv hm
                        (msStep_trans_inv hs.inv hm
                          (msStep_trans_inv hs.inv hm hst03R (msStep_of_heapExt hext4))
                          (msStep_weaken_add1 hst5)) hst6)
                      (by simpa using hm6) fun h => by cases h)
              fun hr0 hm3' => ?_
            obtain ⟨rE, hrE, hNat⟩ := hrRaw hr0
            have hRetOk : ∀ H4 m4,
                MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) rRaw) H3 H4 →
                invMs H4 (rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) rRaw) A F d k m4 →
                cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                  (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                    (fun m' => Q (true, true, rRaw, 0#32, ()) m')) m4 := by
              intro H4 m4 hst4 hm4
              have hrE4 := liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env _ H3 rRaw) hrE
              have hm4' := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R arg1) arg2 rRaw) hm4
              ecallC hs.inv.dec_ok hm4' fun _ H5 m5 hst5 hm5 => by
                have hm5' := hs.inv.inv_R_eq (rcAdd1_comm_c R arg1 rRaw) hm5
                ecallC hs.inv.dec_ok hm5' fun _ H6 m6 hst6 hm6 =>
                  have hst46r : MsStep R_env (rcAdd1 R rRaw) H4 H6 :=
                    msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm4'
                      (msStep_weaken (fun p => by unfold rcAdd1; omega) hst5) hst6
                  hQ true true rRaw 0#32 H6 m6
                    (msStep_trans_inv hs.inv hm
                      (msStep_trans_inv hs.inv hm
                        (msStep_trans_inv hs.inv hm hst03R
                          (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst4))))
                        (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                      (msStep_weaken_add1 hst6))
                    (by simpa using hm6) fun _ _ =>
                      ⟨rE, liveExprIn_msStep hst46r (rcReachMs_self_add1 R_env R H4 rRaw) hrE4⟩
            cases checkSize
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hRetOk H3 m3 (msStep_refl _ _ H3) hm3'
            · simp only [↓reduceIte]
              obtain ⟨rn, rfl⟩ := hNat (hcs.1 rfl)
              refine cgetLit hs.inv hm3' hrE (rcReachMs_self_add1 R_env _ H3 rRaw)
                fun lit hRlit hlit => ?_
              ecallC hs.inv.ctorGet_litNat_ok hm3' hlit hRlit fun rnat _ hrnat => ?_
              ecallC hs.expr.natSizeInBytes_ok hm3' hrnat fun _ => ?_
              ecallC hs.expr.checkNatSize_ok hm3' fun okS m4 hm4 => ?_; dsimp only
              by_cases hokS0 : okS = 0#32
              · rw [ite_eq_left hokS0]
                obtain ⟨ec, Rec, hmec⟩ := hs.inv.inv_err hm4
                refine ⟨ec, Rec, hmec, ?_⟩
                ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 => by
                  ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 => by
                    ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 =>
                      hQ false false 0#64 ec H6 m7
                        (msStep_trans_inv hs.inv hm
                          (msStep_trans_inv hs.inv hm
                            (msStep_trans_inv hs.inv hm hst03R
                              (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
                            (msStep_weaken_add1 hst5)) hst6)
                        (by simpa using hm7) fun h => by cases h
              · rw [ite_eq_right hokS0]; exact hRetOk H3 m4 (msStep_refl _ _ H3) hm4
          by_cases hck : checkSize = false
          · have hstOk : lkNatBinOpStrictOk op n1 n2 := by
              intro h; obtain ⟨h2, h4, h8, h14⟩ := hcs.2 hck
              rcases h with rfl | rfl | rfl | rfl <;> contradiction
            ecallC hs.expr.reduceNatBinop_strict_ok hm2 hv1_2 hRv1_2 hv2N hRv2 hstOk
              fun rRaw H3 m3 hst3 hm3 hrRaw => hNormal rRaw H3 m3 hst3 hm3 hrRaw
          · have hckT : checkSize = true := by cases checkSize <;> simp_all
            by_cases hop3 : op = 3#32
            · have hstOk : lkNatBinOpStrictOk op n1 n2 := by
                intro h; subst hop3
                rcases h with h | h | h | h <;> cases h
              ecallC hs.expr.reduceNatBinop_strict_ok hm2 hv1_2 hRv1_2 hv2N hRv2 hstOk
                fun rRaw H3 m3 hst3 hm3 hrRaw => hNormal rRaw H3 m3 hst3 hm3 hrRaw
            · have h24 : op = 2#32 ∨ op = 4#32 := by
                rcases hcs.1 hckT with h2 | h3 | h4
                · exact Or.inl h2
                · exact absurd h3 hop3
                · exact Or.inr h4
              ecallC hs.expr.reduceNatBinop_checked_ok hm2 hv1_2 hRv1_2 hv2N hRv2 h24
                fun rRaw H3 m3 hst3 hbr => ?_
              rcases hbr with ⟨hm3, hrRaw⟩ | ⟨hr0, hOv⟩
              · exact hNormal rRaw H3 m3 hst3 hm3 fun hr0 =>
                  let ⟨n, hn⟩ := hrRaw hr0; ⟨.lit (.natVal n), hn, fun _ => ⟨n, rfl⟩⟩
              · dsimp only [mAdoptExpr]; rw [ite_eq_right hr0, hckT]; simp only [↓reduceIte]
                have hst03R := msStep_trans_inv hs.inv hm hst02R
                  (msStep_weaken_add1 (msStep_weaken_add1 hst3))
                exact hOv (Γ' := lkTcFullStepPrev Γext (kBudget M k 3 0 - 1))
                  (cont := fun ec m5 =>
                    cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                        (fun m' => Q (false, false, 0#64, ec, ()) m')) m5)
                  (fun hex _ _ _ h => lkTcFullStepPrev_ext hex h)
                  fun ec H4 m5 hst4 hm5 => by
                    ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 => by
                      ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 =>
                        hQ false false 0#64 ec H6 m7
                          (msStep_trans_inv hs.inv hm
                            (msStep_trans_inv hs.inv hm
                              (msStep_trans_inv hs.inv hm hst03R
                                (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
                              (msStep_weaken_add1 hst5)) hst6)
                          (by simpa using hm7) fun h => by cases h

theorem msRank3_reducePow {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e f a1 a2 m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.app (.app f a1) a2))
    (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_pow" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_pow ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_pow) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcReducePowSpec]
  refine cgetApp0 hs.inv hm he hRe fun ef hRef hef => ?_
  refine cgetApp1 hs.inv hm hef hRef fun a1P hRa1 ha1 => ?_
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm ha1)) hmemW
    (msRank2_whnf hs hcut hprev hk hm ha1 hRa1 fun ok1 arg1 err1 H1 m1 hst1 hm1 harg1 => ?_)
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
    exact hQ false false 0#64 err1 H1 m1 hst1 (by simpa using hm1) fun h => by cases h
  · simp only [↓reduceIte] at hm1 ⊢
    obtain ⟨arg1E, harg1E⟩ := harg1 rfl
    ecallC hs.expr.exprToNatVal_ok hm1 harg1E (rcReachMs_self_add1 R_env R H1 arg1)
      fun base hbase => ?_; dsimp only
    by_cases hb0 : base = 0#64
    · rw [ite_eq_left hb0]
      ecallC hs.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 =>
        hQ true false 0#64 0#32 H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2)
          (by simpa using hm2) fun _ h => by cases h
    · rw [ite_eq_right hb0]; obtain ⟨n1, hbN, hRb⟩ := hbase hb0
      have he1 := liveExprIn_msStep hst1 hRe he
      have hRe1 := rcReach_step_inv hs.inv hm hst1 hRe
      refine cgetApp1 hs.inv hm1 he1 (rcReachMs_add1 hRe1) fun a2P hRa2 ha2 => ?_
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm1 ha2)) hmemW
        (msRank2_whnf hs hcut hprev hk hm1 ha2 hRa2 fun ok2 arg2 err2 H2 m2 hst2 hm2 harg2 => ?_)
      have hst02R := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
      cases ok2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          hQ false false 0#64 err2 H3 m3 (msStep_trans_inv hs.inv hm hst02R hst3)
            (by simpa using hm3) fun h => by cases h
      · simp only [↓reduceIte] at hm2 ⊢
        obtain ⟨arg2E, harg2E⟩ := harg2 rfl
        ecallC hs.expr.exprToNatVal_ok hm2 harg2E (rcReachMs_self_add1 R_env _ H2 arg2)
          fun exp hexp => ?_; dsimp only
        by_cases hx0 : exp = 0#64
        · rw [ite_eq_left hx0]
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 => by
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
              hQ true false 0#64 0#32 H4 m4
                (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm hst02R (msStep_weaken_add1 hst3)) hst4)
                (by simpa using hm4) fun _ h => by cases h
        · rw [ite_eq_right hx0]; obtain ⟨n2, hxN, hRx⟩ := hexp hx0
          have hb2 := liveNatIn_msStep hst2 hRb hbN
          have hRb2 := rcReachMs_add1 (x := arg2) (rcReach_step_inv hs.inv hm1 hst2 hRb)
          ecallC hs.expr.getCountArg_ok hm2 hxN fun kCnt H3 m3 hext3 hm3 hkEq => ?_; dsimp only
          have hst23 := msStep_of_heapExt (R_env := R_env) (R := rcAdd1 (rcAdd1 R arg1) arg2) hext3
          have hst03R := msStep_trans_inv hs.inv hm hst02R (msStep_of_heapExt hext3)
          have hb3 := liveNatIn_msStep hst23 hRb2 hb2
          have hRb3 := rcReach_step_inv hs.inv hm2 hst23 hRb2
          have hx3 := liveNatIn_msStep hst23 hRx hxN
          have hRx3 := rcReach_step_inv hs.inv hm2 hst23 hRx
          have hDoPow : ∀ m4, lkNatBinOpStrictOk 8#32 n1 n2 →
              invMs H3 (rcAdd1 (rcAdd1 R arg1) arg2) A F d k m4 →
              mTcStPool tc (fun _ pool0 =>
                cCall1 (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) "lk_reduce_nat_binop"
                  [i64, i64, i32, i64, i64] i64 (rt, pool0, 8#32, base, exp, ()) (fun rRaw =>
                  mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) tc rRaw
                    (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                        (fun m' => Q (false, false, 0#64, ec, ()) m')))
                    (fun res => cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                        (fun m' => Q (true, true, res, 0#32, ()) m'))))) m4 := by
            intro m4 hstOk hm4
            obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm4
            refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
            ecallC hs.expr.reduceNatBinop_strict_ok hm4 hb3 hRb3 hx3 hRx3 hstOk
              fun rRaw H4 m5 hst4 hm5 hrRaw => ?_
            have hst04R := msStep_trans_inv hs.inv hm hst03R
              (msStep_weaken_add1 (msStep_weaken_add1 hst4))
            refine msAdoptExpr hs.inv hm5
              (fun ec H5 m6 hext5 hm6 => by
                ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 => by
                  ecallC hs.inv.dec_ok hm7 fun _ H7 m8 hst7 hm8 =>
                    hQ false false 0#64 ec H7 m8
                      (msStep_trans_inv hs.inv hm
                        (msStep_trans_inv hs.inv hm
                          (msStep_trans_inv hs.inv hm hst04R (msStep_of_heapExt hext5))
                          (msStep_weaken_add1 hst6)) hst7)
                      (by simpa using hm8) fun h => by cases h)
              fun hr0 hm5' => ?_
            obtain ⟨rE, hrE, _⟩ := hrRaw hr0
            have hm5r := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R arg1) arg2 rRaw) hm5'
            ecallC hs.inv.dec_ok hm5r fun _ H5 m6 hst5 hm6 => by
              have hm6r := hs.inv.inv_R_eq (rcAdd1_comm_c R arg1 rRaw) hm6
              ecallC hs.inv.dec_ok hm6r fun _ H6 m7 hst6 hm7 =>
                have hst46r : MsStep R_env (rcAdd1 R rRaw) H4 H6 :=
                  msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm5r
                    (msStep_weaken (fun p => by unfold rcAdd1; omega) hst5) hst6
                hQ true true rRaw 0#32 H6 m7
                  (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm hst04R
                      (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                    (msStep_weaken_add1 hst6))
                  (by simpa using hm7) fun _ _ =>
                    ⟨rE, liveExprIn_msStep hst46r (rcReachMs_self_add1 R_env R H4 rRaw) hrE⟩
          by_cases hkBad : kCnt = 0xFFFFFFFFFFFFFFFF#64
          · rw [ite_eq_left hkBad]
            obtain ⟨ec, Rec, hmec⟩ := hs.inv.inv_err hm3
            refine ⟨ec, Rec, hmec, ?_⟩
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
              ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
                hQ false false 0#64 ec H5 m5
                  (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm hst03R (msStep_weaken_add1 hst4)) hst5)
                  (by simpa using hm5) fun h => by cases h
          · rw [ite_eq_right hkBad]
            by_cases hchk : base ≠ 1#64 ∧ base ≠ 3#64 ∧ kCnt ≠ 0#64
            · rw [ite_eq_left hchk]
              ecallC hs.expr.natSizeInBytes_ok hm3 hb3 fun hn1Lt => ?_
              obtain ⟨maxSz, Rm, hmm, hmaxLt⟩ := hs.inv.inv_natMax hm3
              refine ⟨maxSz, Rm, hmm, ?_⟩; dsimp only
              by_cases hov : (maxSz / kCnt).ult (lkNatSizeInBytes n1) = true
              · rw [ite_eq_left hov]
                exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                  fun ec H4 m4 hext4 hm4 => by
                    ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
                      ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
                        hQ false false 0#64 ec H6 m6
                          (msStep_trans_inv hs.inv hm
                            (msStep_trans_inv hs.inv hm
                              (msStep_trans_inv hs.inv hm hst03R (msStep_of_heapExt hext4))
                              (msStep_weaken_add1 hst5)) hst6)
                          (by simpa using hm6) fun h => by cases h
              · rw [ite_eq_right hov]
                exact hDoPow m3 (msPow_strictOk_guarded hchk.2.2 (hkEq hkBad) hmaxLt hn1Lt
                  (Bool.eq_false_iff.mpr hov)) hm3
            · rw [ite_eq_right hchk]
              have hsm : n1 = 0 ∨ n1 = 1 ∨ n2 = 0 := by
                by_cases hb1 : base = 1#64
                · exact Or.inl (liveNatIn_func (hs.inv.inv_wf hm3) (hb1 ▸ hb3)
                    (Or.inl (Or.inl ⟨Nat.zero_le _, by decide⟩)))
                · by_cases hb3' : base = 3#64
                  · exact Or.inr (Or.inl (liveNatIn_func (hs.inv.inv_wf hm3) (hb3' ▸ hb3)
                      (Or.inl (Or.inl ⟨by decide, by decide⟩))))
                  · have hk0 : kCnt = 0#64 := Classical.byContradiction fun hne =>
                      hchk ⟨hb1, hb3', hne⟩
                    exact Or.inr (Or.inr (by rw [← hkEq hkBad, hk0]; rfl))
              exact hDoPow m3 (msPow_strictOk_small hsm) hm3

theorem msRank3_reduceShiftLeft {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e f a1 a2 m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.app (.app f a1) a2))
    (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_shiftLeft" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_shiftLeft ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_shiftLeft) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcReduceShiftLeftSpec]
  refine cgetApp0 hs.inv hm he hRe fun ef hRef hef => ?_
  refine cgetApp1 hs.inv hm hef hRef fun a1P hRa1 ha1 => ?_
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm ha1)) hmemW
    (msRank2_whnf hs hcut hprev hk hm ha1 hRa1 fun ok1 arg1 err1 H1 m1 hst1 hm1 harg1 => ?_)
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
    exact hQ false false 0#64 err1 H1 m1 hst1 (by simpa using hm1) fun h => by cases h
  · simp only [↓reduceIte] at hm1 ⊢
    obtain ⟨arg1E, harg1E⟩ := harg1 rfl
    ecallC hs.expr.exprToNatVal_ok hm1 harg1E (rcReachMs_self_add1 R_env R H1 arg1)
      fun v hv => ?_; dsimp only
    by_cases hv0 : v = 0#64
    · rw [ite_eq_left hv0]
      ecallC hs.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 =>
        hQ true false 0#64 0#32 H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2)
          (by simpa using hm2) fun _ h => by cases h
    · rw [ite_eq_right hv0]; obtain ⟨n1, hvN, hRv⟩ := hv hv0
      have he1 := liveExprIn_msStep hst1 hRe he
      have hRe1 := rcReach_step_inv hs.inv hm hst1 hRe
      refine cgetApp1 hs.inv hm1 he1 (rcReachMs_add1 hRe1) fun a2P hRa2 ha2 => ?_
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm1 ha2)) hmemW
        (msRank2_whnf hs hcut hprev hk hm1 ha2 hRa2 fun ok2 arg2 err2 H2 m2 hst2 hm2 harg2 => ?_)
      have hst02R := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
      cases ok2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          hQ false false 0#64 err2 H3 m3 (msStep_trans_inv hs.inv hm hst02R hst3)
            (by simpa using hm3) fun h => by cases h
      · simp only [↓reduceIte] at hm2 ⊢
        obtain ⟨arg2E, harg2E⟩ := harg2 rfl
        ecallC hs.expr.exprToNatVal_ok hm2 harg2E (rcReachMs_self_add1 R_env _ H2 arg2)
          fun sh hsh => ?_; dsimp only
        by_cases hsh0 : sh = 0#64
        · rw [ite_eq_left hsh0]
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 => by
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
              hQ true false 0#64 0#32 H4 m4
                (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm hst02R (msStep_weaken_add1 hst3)) hst4)
                (by simpa using hm4) fun _ h => by cases h
        · rw [ite_eq_right hsh0]; obtain ⟨n2, hshN, hRsh⟩ := hsh hsh0
          have hv2 := liveNatIn_msStep hst2 hRv hvN
          have hRv2 := rcReachMs_add1 (x := arg2) (rcReach_step_inv hs.inv hm1 hst2 hRv)
          have hDoShl : ∀ H3 m3, lkNatBinOpStrictOk 14#32 n1 n2 → LkHeapExt H2 H3 →
              invMs H3 (rcAdd1 (rcAdd1 R arg1) arg2) A F d k m3 →
              mTcStPool tc (fun _ pool0 =>
                cCall1 (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) "lk_reduce_nat_binop"
                  [i64, i64, i32, i64, i64] i64 (rt, pool0, 14#32, v, sh, ()) (fun rRaw =>
                  mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) tc rRaw
                    (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                        (fun m' => Q (false, false, 0#64, ec, ()) m')))
                    (fun res => cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg2
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 3 0 - 1)) rt arg1
                        (fun m' => Q (true, true, res, 0#32, ()) m'))))) m3 := by
            intro H3 m3 hstOk hext3 hm3
            have hst23 := msStep_of_heapExt (R_env := R_env)
              (R := rcAdd1 (rcAdd1 R arg1) arg2) hext3
            have hst03R := msStep_trans_inv hs.inv hm hst02R (msStep_of_heapExt hext3)
            obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm3
            refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
            ecallC hs.expr.reduceNatBinop_strict_ok hm3 (liveNatIn_msStep hst23 hRv2 hv2)
              (rcReach_step_inv hs.inv hm2 hst23 hRv2) (liveNatIn_msStep hst23 hRsh hshN)
              (rcReach_step_inv hs.inv hm2 hst23 hRsh) hstOk fun rRaw H4 m5 hst4 hm5 hrRaw => ?_
            have hst04R := msStep_trans_inv hs.inv hm hst03R
              (msStep_weaken_add1 (msStep_weaken_add1 hst4))
            refine msAdoptExpr hs.inv hm5
              (fun ec H5 m6 hext5 hm6 => by
                ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 => by
                  ecallC hs.inv.dec_ok hm7 fun _ H7 m8 hst7 hm8 =>
                    hQ false false 0#64 ec H7 m8
                      (msStep_trans_inv hs.inv hm
                        (msStep_trans_inv hs.inv hm
                          (msStep_trans_inv hs.inv hm hst04R (msStep_of_heapExt hext5))
                          (msStep_weaken_add1 hst6)) hst7)
                      (by simpa using hm8) fun h => by cases h)
              fun hr0 hm5' => ?_
            obtain ⟨rE, hrE, _⟩ := hrRaw hr0
            have hm5r := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R arg1) arg2 rRaw) hm5'
            ecallC hs.inv.dec_ok hm5r fun _ H5 m6 hst5 hm6 => by
              have hm6r := hs.inv.inv_R_eq (rcAdd1_comm_c R arg1 rRaw) hm6
              ecallC hs.inv.dec_ok hm6r fun _ H6 m7 hst6 hm7 =>
                have hst46r : MsStep R_env (rcAdd1 R rRaw) H4 H6 :=
                  msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm5r
                    (msStep_weaken (fun p => by unfold rcAdd1; omega) hst5) hst6
                hQ true true rRaw 0#32 H6 m7
                  (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm hst04R
                      (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                    (msStep_weaken_add1 hst6))
                  (by simpa using hm7) fun _ _ =>
                    ⟨rE, liveExprIn_msStep hst46r (rcReachMs_self_add1 R_env R H4 rRaw) hrE⟩
          by_cases hv1ne : v ≠ 1#64
          · rw [ite_eq_left hv1ne]
            ecallC hs.expr.getCountArg_ok hm2 hshN fun kCnt H3 m3 hext3 hm3 hkEq => ?_; dsimp only
            have hst03R := msStep_trans_inv hs.inv hm hst02R (msStep_of_heapExt hext3)
            by_cases hkBad : kCnt = 0xFFFFFFFFFFFFFFFF#64
            · rw [ite_eq_left hkBad]
              obtain ⟨ec, Rec, hmec⟩ := hs.inv.inv_err hm3
              refine ⟨ec, Rec, hmec, ?_⟩
              ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
                ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
                  hQ false false 0#64 ec H5 m5
                    (msStep_trans_inv hs.inv hm
                      (msStep_trans_inv hs.inv hm hst03R (msStep_weaken_add1 hst4)) hst5)
                    (by simpa using hm5) fun h => by cases h
            · rw [ite_eq_right hkBad]
              have hv3 := liveNatIn_msStep (msStep_of_heapExt hext3) hRv2 hv2
              ecallC hs.expr.natSizeInBytes_ok hm3 hv3 fun hn1Lt => ?_
              obtain ⟨maxSz, Rm, hmm, hmaxLt⟩ := hs.inv.inv_natMax hm3
              refine ⟨maxSz, Rm, hmm, ?_⟩; dsimp only
              by_cases hov : maxSz.ult (lkNatSizeInBytes n1) = true ∨
                  (maxSz - lkNatSizeInBytes n1).ult ((kCnt >>> 3#64) + 1#64) = true
              · rw [ite_eq_left hov]
                exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                  fun ec H4 m4 hext4 hm4 => by
                    ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
                      ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
                        hQ false false 0#64 ec H6 m6
                          (msStep_trans_inv hs.inv hm
                            (msStep_trans_inv hs.inv hm
                              (msStep_trans_inv hs.inv hm hst03R (msStep_of_heapExt hext4))
                              (msStep_weaken_add1 hst5)) hst6)
                          (by simpa using hm6) fun h => by cases h
              · rw [ite_eq_right hov]
                exact hDoShl H3 m3
                  (msShl_strictOk_guarded (hkEq hkBad) hmaxLt hn1Lt hov) hext3 hm3
          · rw [ite_eq_right hv1ne]
            have hv1 : v = 1#64 := Decidable.of_not_not hv1ne
            have hn10 : n1 = 0 := liveNatIn_func (hs.inv.inv_wf hm2) (hv1 ▸ hv2)
              (Or.inl (Or.inl ⟨Nat.zero_le _, by decide⟩))
            have hst0 : lkNatBinOpStrictOk 14#32 n1 n2 := by
              intro _; subst hn10
              simp only [lkNatBinOpEval, show (14#32 : BitVec 32) ≠ 2#32 by decide,
                show (14#32 : BitVec 32) ≠ 3#32 by decide,
                show (14#32 : BitVec 32) ≠ 4#32 by decide,
                show (14#32 : BitVec 32) ≠ 5#32 by decide,
                show (14#32 : BitVec 32) ≠ 6#32 by decide,
                show (14#32 : BitVec 32) ≠ 7#32 by decide,
                show (14#32 : BitVec 32) ≠ 8#32 by decide,
                show (14#32 : BitVec 32) ≠ 11#32 by decide,
                show (14#32 : BitVec 32) ≠ 12#32 by decide,
                show (14#32 : BitVec 32) ≠ 13#32 by decide, ↓reduceIte, Nat.zero_shiftLeft]
              exact msLimbLen_lt_of_lt_pow64 (Nat.pow_pos (by decide))
            exact hDoShl H2 m2 hst0 (LkHeapExt.refl H2) hm2

theorem msRank3_reduceBinNatPred {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k op e f a1 a2 m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.app (.app f a1) a2))
    (hRe : RcReachMs R_env R H e) (hop : op = 9#32 ∨ op = 10#32)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE
      (rt, tc, op, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_bin_nat_pred ∈ lkTcWhnfRemFns := by
    dsimp only [lkTcWhnfRemFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_bin_nat_pred) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcReduceBinNatPredSpec]
  refine cgetApp0 hs.inv hm he hRe fun ef hRef hef => ?_
  refine cgetApp1 hs.inv hm hef hRef fun a1P hRa1 ha1 => ?_
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm ha1)) hmemW
    (msRank2_whnf hs hcut hprev hk hm ha1 hRa1 fun ok1 arg1 err1 H1 m1 hst1 hm1 harg1 => ?_)
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
    exact hQ false false 0#64 err1 H1 m1 hst1 (by simpa using hm1) fun h => by cases h
  · simp only [↓reduceIte] at hm1 ⊢
    obtain ⟨arg1E, harg1E⟩ := harg1 rfl
    ecallC hs.expr.exprToNatVal_ok hm1 harg1E (rcReachMs_self_add1 R_env R H1 arg1)
      fun v1 hv1 => ?_; dsimp only
    by_cases hv10 : v1 = 0#64
    · rw [ite_eq_left hv10]
      ecallC hs.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 =>
        hQ true false 0#64 0#32 H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2)
          (by simpa using hm2) fun _ h => by cases h
    · rw [ite_eq_right hv10]; obtain ⟨n1, hv1N, hRv1⟩ := hv1 hv10
      have he1 := liveExprIn_msStep hst1 hRe he
      have hRe1 := rcReach_step_inv hs.inv hm hst1 hRe
      refine cgetApp1 hs.inv hm1 he1 (rcReachMs_add1 hRe1) fun a2P hRa2 ha2 => ?_
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm1 ha2)) hmemW
        (msRank2_whnf hs hcut hprev hk hm1 ha2 hRa2 fun ok2 arg2 err2 H2 m2 hst2 hm2 harg2 => ?_)
      have hst02R := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
      cases ok2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          hQ false false 0#64 err2 H3 m3 (msStep_trans_inv hs.inv hm hst02R hst3)
            (by simpa using hm3) fun h => by cases h
      · simp only [↓reduceIte] at hm2 ⊢
        obtain ⟨arg2E, harg2E⟩ := harg2 rfl
        ecallC hs.expr.exprToNatVal_ok hm2 harg2E (rcReachMs_self_add1 R_env _ H2 arg2)
          fun v2 hv2 => ?_; dsimp only
        by_cases hv20 : v2 = 0#64
        · rw [ite_eq_left hv20]
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 => by
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
              hQ true false 0#64 0#32 H4 m4
                (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm hst02R (msStep_weaken_add1 hst3)) hst4)
                (by simpa using hm4) fun _ h => by cases h
        · rw [ite_eq_right hv20]; obtain ⟨n2, hv2N, hRv2⟩ := hv2 hv20
          obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm2
          refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
          have hstPred : lkNatBinOpStrictOk op n1 n2 := by
            intro h; rcases hop with rfl | rfl <;> rcases h with h | h | h | h <;> cases h
          ecallC hs.expr.reduceNatBinop_strict_ok hm2 (liveNatIn_msStep hst2 hRv1 hv1N)
            (rcReachMs_add1 (rcReach_step_inv hs.inv hm1 hst2 hRv1)) hv2N hRv2 hstPred
            fun rRaw H3 m3 hst3 hm3 hrRaw => ?_
          have hst03R := msStep_trans_inv hs.inv hm hst02R
            (msStep_weaken_add1 (msStep_weaken_add1 hst3))
          refine msAdoptExpr hs.inv hm3
            (fun ec H4 m4 hext4 hm4 => by
              ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
                ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
                  hQ false false 0#64 ec H6 m6
                    (msStep_trans_inv hs.inv hm
                      (msStep_trans_inv hs.inv hm
                        (msStep_trans_inv hs.inv hm hst03R (msStep_of_heapExt hext4))
                        (msStep_weaken_add1 hst5)) hst6)
                    (by simpa using hm6) fun h => by cases h)
            fun hr0 hm3' => ?_
          obtain ⟨rE, hrE, _⟩ := hrRaw hr0
          have hm3r := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R arg1) arg2 rRaw) hm3'
          ecallC hs.inv.dec_ok hm3r fun _ H4 m4 hst4 hm4 => by
            have hm4r := hs.inv.inv_R_eq (rcAdd1_comm_c R arg1 rRaw) hm4
            ecallC hs.inv.dec_ok hm4r fun _ H5 m5 hst5 hm5 =>
              have hst35r : MsStep R_env (rcAdd1 R rRaw) H3 H5 :=
                msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm3r
                  (msStep_weaken (fun p => by unfold rcAdd1; omega) hst4) hst5
              hQ true true rRaw 0#32 H5 m5
                (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm hst03R
                    (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
                  (msStep_weaken_add1 hst5))
                (by simpa using hm5) fun _ _ =>
                  ⟨rE, liveExprIn_msStep hst35r (rcReachMs_self_add1 R_env R H3 rRaw) hrE⟩

theorem msRank4_reduceNat {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_reduce_nat" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_nat) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcReduceNatSpec]
  ecallC hs.expr.getAppNumArgs_ok hm he fun nargs _ h1 h2 _ => ?_; dsimp only
  by_cases hn1 : nargs = 1#64
  · rw [ite_eq_left hn1]; obtain ⟨fE, aE, rfl⟩ := h1 hn1
    refine cgetApp0 hs.inv hm he hRe fun fP hRf hf => ?_
    ecallC hs.inv.tag_expr_ok hm hf fun ft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
    by_cases hft4 : ft ≠ 4#32
    · rw [ite_eq_left hft4]
      exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
        fun _ h => by cases h
    · rw [ite_eq_right hft4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not hft4)
      refine cgetConst1 hs.inv hm hf hRf fun lvls _ _ => ?_
      by_cases hlv0 : (lvls &&& 1#64) = 0#64
      · rw [ite_eq_left hlv0]
        exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
          fun _ h => by cases h
      · rw [ite_eq_right hlv0]
        refine cgetConst0 hs.inv hm hf hRf fun fnm _ hfnm => ?_
        ecallC hs.expr.nameIsNatOp_ok hm hfnm fun op => ?_; dsimp only
        by_cases hop1 : op ≠ 1#32
        · rw [ite_eq_left hop1]
          exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
            fun _ h => by cases h
        · rw [ite_eq_right hop1]
          refine msNatDepthEnter hs.inv hm
            (fun H1 m1 hext1 hm1 => msErrCode hs.inv hm1 fun ec H2 m2 hext2 hm2 =>
              hQ false false 0#64 ec H2 m2 (msStep_of_heapExt (hext1.trans hext2))
                (by simpa using hm2) fun h => by cases h)
            fun m1 hm1 => ?_
          dsimp only [leanTcReduceNatSuccBody]
          refine cgetApp1 hs.inv hm1 he hRe fun aP hRa ha => ?_
          have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
          refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm1 ha)) hmemW
            (msRank2_whnf hs hcut hprev hk hm1 ha hRa fun okA arg errA H2 m2 hst2 hm2 harg => ?_)
          cases okA
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
            exact msNatDepthExit hs.inv hm2 fun m3 hm3 =>
              hQ false false 0#64 errA H2 m3 hst2 (by simpa using hm3) fun h => by cases h
          · simp only [↓reduceIte] at hm2 ⊢
            obtain ⟨argE, hargE⟩ := harg rfl
            ecallC hs.expr.exprToNatVal_ok hm2 hargE (rcReachMs_self_add1 R_env R H2 arg)
              fun v0 hv0 => ?_; dsimp only
            by_cases hv0z : v0 = 0#64
            · rw [ite_eq_left hv0z]
              ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
                msNatDepthExit hs.inv hm3 fun m4 hm4 =>
                  hQ true false 0#64 0#32 H3 m4 (msStep_trans_inv hs.inv hm1 hst2 hst3)
                    (by simpa using hm4) fun _ h => by cases h
            · rw [ite_eq_right hv0z]; obtain ⟨n0, hv0N, hRv0⟩ := hv0 hv0z
              obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm2
              refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
              ecallC hs.expr.natSucc_ok hm2 hv0N hRv0 fun v1Raw H3 m3 hst3 hbr => ?_
              have hst03R := msStep_trans_inv hs.inv hm1 hst2 (msStep_weaken_add1 hst3)
              rcases hbr with ⟨hm3, hv1⟩ | ⟨hv10, hOv⟩
              · refine msAdoptExpr hs.inv hm3
                  (fun ec H4 m4 hext4 hm4 => by
                    ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
                      msNatDepthExit hs.inv hm5 fun m6 hm6 =>
                        hQ false false 0#64 ec H5 m6
                          (msStep_trans_inv hs.inv hm1
                            (msStep_trans_inv hs.inv hm1 hst03R (msStep_of_heapExt hext4)) hst5)
                          (by simpa using hm6) fun h => by cases h)
                  fun hv10 hm3' => ?_
                obtain ⟨n1, hv1N⟩ := hv1 hv10
                ecallC hs.expr.natSizeInBytes_ok hm3' hv1N fun _ => ?_
                ecallC hs.expr.checkNatSize_ok hm3' fun okS m4 hm4 => ?_; dsimp only
                by_cases hokS0 : okS = 0#32
                · rw [ite_eq_left hokS0]
                  obtain ⟨ec, Rec, hmec⟩ := hs.inv.inv_err hm4
                  refine ⟨ec, Rec, hmec, ?_⟩
                  ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 => by
                    ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 =>
                      msNatDepthExit hs.inv hm6 fun m7 hm7 =>
                        hQ false false 0#64 ec H5 m7
                          (msStep_trans_inv hs.inv hm1
                            (msStep_trans_inv hs.inv hm1 hst03R (msStep_weaken_add1 hst4)) hst5)
                          (by simpa using hm7) fun h => by cases h
                · rw [ite_eq_right hokS0]
                  ecallC hs.expr.litMkNat_ok hm4 hv1N fun litRaw H4 m5 hst4 hm5 hlit => ?_
                  have hst04R := msStep_trans_inv hs.inv hm1 hst03R (msStep_weaken_add1 hst4)
                  refine msAdoptExpr hs.inv hm5
                    (fun ec H5 m6 hext5 hm6 => by
                      ecallC hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 => by
                        ecallC hs.inv.dec_ok hm7 fun _ H6 m8 hst6 hm8 =>
                          msNatDepthExit hs.inv hm8 fun m9 hm9 =>
                            hQ false false 0#64 ec H6 m9
                              (msStep_trans_inv hs.inv hm1
                                (msStep_trans_inv hs.inv hm1 hst04R (msStep_of_heapExt hext5)) hst6)
                              (by simpa using hm9) fun h => by cases h)
                    fun hlit0 hm5' => ?_
                  obtain ⟨litV, hlitV⟩ := hlit hlit0
                  ecallC hs.expr.exprMkLit_ok hm5' hlitV fun reRaw H5 m6 hst5 hm6 hre => ?_
                  have hst05R := msStep_trans_inv hs.inv hm1 hst04R (msStep_weaken_add1 hst5)
                  refine msAdoptExpr hs.inv hm6
                    (fun ec H6 m7 hext6 hm7 => by
                      ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => by
                        ecallC hs.inv.dec_scalar_ok hm8 fun _ m9 hm9 => by
                          ecallC hs.inv.dec_ok hm9 fun _ H7 m10 hst7 hm10 =>
                            msNatDepthExit hs.inv hm10 fun m11 hm11 =>
                              hQ false false 0#64 ec H7 m11
                                (msStep_trans_inv hs.inv hm1
                                  (msStep_trans_inv hs.inv hm1 hst05R (msStep_of_heapExt hext6))
                                  hst7)
                                (by simpa using hm11) fun h => by cases h)
                    fun hre0 hm6' => ?_
                  obtain ⟨reE, hreE⟩ := hre hre0
                  ecallC hs.inv.dec_scalar_ok hm6' fun _ m7 hm7 => by
                    ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => ?_
                    have hm8r := hs.inv.inv_R_eq (rcAdd1_comm_c R arg reRaw) hm8
                    ecallC hs.inv.dec_ok hm8r fun _ H6 m9 hst6 hm9 =>
                      msNatDepthExit hs.inv hm9 fun m10 hm10 =>
                        hQ true true reRaw 0#32 H6 m10
                          (msStep_trans_inv hs.inv hm1 hst05R (msStep_weaken_add1 hst6))
                          (by simpa using hm10) fun _ _ =>
                            ⟨reE, liveExprIn_msStep hst6 (rcReachMs_self_add1 R_env R H5 reRaw)
                              hreE⟩
              · dsimp only [mAdoptExpr]; rw [ite_eq_right hv10]
                exact hOv (Γ' := lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                  (cont := fun ec m5 =>
                    cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt arg
                      (scopedNatDepthExit tc (fun m' => Q (false, false, 0#64, ec, ()) m')) m5)
                  (fun hex _ _ _ h => lkTcFullStepPrev_ext hex h)
                  fun ec H4 m5 hst4 hm5 => by
                    ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 =>
                      msNatDepthExit hs.inv hm6 fun m7 hm7 =>
                        hQ false false 0#64 ec H5 m7
                          (msStep_trans_inv hs.inv hm1
                            (msStep_trans_inv hs.inv hm1 hst03R (msStep_weaken_add1 hst4)) hst5)
                          (by simpa using hm7) fun h => by cases h
  · rw [ite_eq_right hn1]
    by_cases hn2 : nargs = 2#64
    · rw [ite_eq_left hn2]; obtain ⟨fE, a1E, a2E, rfl⟩ := h2 hn2
      refine cgetApp0 hs.inv hm he hRe fun ef hRef hef => ?_
      refine cgetApp0 hs.inv hm hef hRef fun fP hRf hf => ?_
      ecallC hs.inv.tag_expr_ok hm hf fun ft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases hft4 : ft ≠ 4#32
      · rw [ite_eq_left hft4]
        exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
          fun _ h => by cases h
      · rw [ite_eq_right hft4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not hft4)
        refine cgetConst1 hs.inv hm hf hRf fun lvls _ _ => ?_
        by_cases hlv0 : (lvls &&& 1#64) = 0#64
        · rw [ite_eq_left hlv0]
          exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
            fun _ h => by cases h
        · rw [ite_eq_right hlv0]
          refine cgetConst0 hs.inv hm hf hRf fun fnm _ hfnm => ?_
          ecallC hs.expr.nameIsNatOp_ok hm hfnm fun op => ?_; dsimp only
          by_cases hop01 : op = 0#32 ∨ op = 1#32
          · rw [ite_eq_left hop01]
            exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
              fun _ h => by cases h
          · rw [ite_eq_right hop01]
            refine msNatDepthEnter hs.inv hm
              (fun H1 m1 hext1 hm1 => msErrCode hs.inv hm1 fun ec H2 m2 hext2 hm2 =>
                hQ false false 0#64 ec H2 m2 (msStep_of_heapExt (hext1.trans hext2))
                  (by simpa using hm2) fun h => by cases h)
              fun m1 hm1 => ?_
            dsimp only [leanTcReduceNatBinBody]
            have hExit : ∀ ok hv r err H' m', MsStep R_env R H H' →
                invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
                (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) →
                scopedNatDepthExit tc (fun m'' => Q (ok, hv, r, err, ()) m'') m' :=
              fun ok hv r err H' m' hst hm' hres =>
                msNatDepthExit hs.inv hm' fun m'' hm'' => hQ ok hv r err H' m'' hst hm'' hres
            have hlt34 := kBudget_sub1_rank (M := M) (fl := k) (rk' := 3) (rk := 4)
              (md' := 0) (md := 0) (by decide) (Nat.zero_le M)
            have hmemBO : lean__tc_reduce_bin_nat_op ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC)
            have hmemPw : lean__tc_reduce_pow ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC)
            have hmemBP : lean__tc_reduce_bin_nat_pred ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC)
            have hmemSL : lean__tc_reduce_shiftLeft ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC)
            by_cases h234 : op = 2#32 ∨ op = 3#32 ∨ op = 4#32
            · rw [ite_eq_left h234]
              exact cCall_fullRec_fn hlt34 hmemBO
                (msRank3_reduceBinNatOp (checkSize := true) hs hcut hprev hk hm1 he hRe
                  ⟨fun _ => h234, (fun hc => by cases hc)⟩ hExit)
            · rw [ite_eq_right h234]
              by_cases h8 : op = 8#32
              · rw [ite_eq_left h8]
                exact cCall_fullRec_fn hlt34 hmemPw
                  (msRank3_reducePow hs hcut hprev hk hm1 he hRe hExit)
              · rw [ite_eq_right h8]
                by_cases hbin : op = 7#32 ∨ op = 6#32 ∨ op = 5#32 ∨ op = 11#32 ∨
                    op = 12#32 ∨ op = 13#32 ∨ op = 15#32
                · rw [ite_eq_left hbin]
                  have hne4 : op ≠ 2#32 ∧ op ≠ 4#32 ∧ op ≠ 8#32 ∧ op ≠ 14#32 := by
                    rcases hbin with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                  exact cCall_fullRec_fn hlt34 hmemBO
                    (msRank3_reduceBinNatOp (checkSize := false) hs hcut hprev hk hm1 he hRe
                      ⟨(fun hc => by cases hc), fun _ => hne4⟩ hExit)
                · rw [ite_eq_right hbin]
                  by_cases hpred : op = 9#32 ∨ op = 10#32
                  · rw [ite_eq_left hpred]
                    exact cCall_fullRec_fn hlt34 hmemBP
                      (msRank3_reduceBinNatPred hs hcut hprev hk hm1 he hRe hpred hExit)
                  · rw [ite_eq_right hpred]
                    by_cases h14 : op = 14#32
                    · rw [ite_eq_left h14]
                      exact cCall_fullRec_fn hlt34 hmemSL
                        (msRank3_reduceShiftLeft hs hcut hprev hk hm1 he hRe hExit)
                    · rw [ite_eq_right h14]
                      exact hExit true false 0#64 0#32 H m1 (msStep_refl _ _ H)
                        (by simpa using hm1) fun _ h => by cases h
    · rw [ite_eq_right hn2]
      exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
        fun _ h => by cases h

theorem msRank5_lkReduceNat {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lk_tc_reduce_nat" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlistC
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lk_tc_reduce_nat) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, lkTcReduceNatSpec]
  exact msWrapExpOE (fn := lean__tc_reduce_nat) hs.inv
    (lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC))
    rfl rfl (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hm
    (fun _ h => msRank4_reduceNat hs hcut hprev hk hm he hRe h) hQ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msRank3_reduceProjCore
#assert_std3 msRank4_lkReduceProjCore
#assert_std3 msRank4_reduceProj
#assert_std3 msRank3_reduceBinNatOp
#assert_std3 msRank3_reducePow
#assert_std3 msRank3_reduceShiftLeft
#assert_std3 msRank3_reduceBinNatPred
#assert_std3 msRank4_reduceNat
#assert_std3 msRank5_lkReduceNat

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWhnfNat

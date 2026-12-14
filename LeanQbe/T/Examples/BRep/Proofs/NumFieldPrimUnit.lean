/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NumFieldPrim
public import LeanQbe.T.Examples.BRep.Spec.NumFieldPrim
public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsUnit
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.NumFieldMath
import LeanQbe.T.Examples.BRep.Proofs.NumFieldPrimMath
import LeanQbe.T.Examples.BRep.Proofs.NumFieldPrimWp
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# D5 Dynamic-Splitting `inv`/`sgn` WP Proofs & Closed `336`-Fn `ModuleOk` / `QbeUnit`
  (`BRep/Proofs/NumFieldPrimUnit.lean`)

Completes `BREP_NF_PRIMITIVE` + D5 Dynamic Splitting verification:
1. `brep_nfp_d5_inv_wp` (`Fn 9`): D5 dynamic-splitting exact inverse over squarefree possibly
   reducible `M(z)` (`1 ≤ deg ≤ 16`) via `fmpq_poly_xgcd`, exact cofactor `Q = M / G`
   (`fmpq_poly_divrem`), `brep_nfp_d5_decide_factor`, and cofactor Bézout inversion.
2. `brep_nfp_d5_sgn_wp` (`Fn 10`): D5 dynamic-splitting exact sign certifying `a(θ) = 0` via
   `gcd(a, M)` + D5 split even when `a ≠ 0 mod M`, and separating exact `±1` via
   `brep_nfp_eval_sgn`.
3. `brepNumFieldPrimSegCert`: `Γ`-parametric segment certificate for all `10` functions.
4. `brepNumFieldPrimMod_ok` & `brepNumFieldPrimUnit : QbeUnit`: unconditional closed **`336`-fn**
   (`326` `flintQqbarRootsMod` + `10` `brepNumFieldPrim_fns`; `0` externs, `0` exits, strictly
   acyclic via `Module.checkAcyclicTrie`, `<= std3`, `0 sorry`) verification unit!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.NumFieldPrim
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private D5 Cleanup & `ModuleOk` Lifting Helpers -/

private theorem nfp_numFieldPrimAt_mono_sep {st st' : PoolState} {p : BitVec 64} {F : NumFieldRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (NumFieldPrimAt st p F ⋆ R) m) : (NumFieldPrimAt st' p F ⋆ R) m := by
  obtain ⟨Pz, alM, dM, hWf, hU⟩ := nfp_numFieldPrimAt_unpack_minPoly hm
  have hM := nfp_withDom_atCap_mono_sep hExt (by framecalc using hU :
    (WithDom (FmpqPolyAtCap st p F.minPoly alM) dM ⋆ _) m)
  exact nfp_numFieldPrimAt_repack_minPoly hWf hExt (m := m) (by framecalc using hM)

private theorem nfp_retire2_wf_ext {ar0 ar : ArenaState} {d1 d2 : BitVec 64 → Prop}
    (hW : ar.Wf) (hE : ar0.Extends ar) :
    ((ar.retire d1).retire d2).Wf ∧ ar0.Extends ((ar.retire d1).retire d2) :=
  ⟨ArenaState.Wf.retire (ArenaState.Wf.retire hW),
   ArenaState.Extends.trans hE
     (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _))⟩

private theorem nfp_retire3_wf_ext {ar0 ar : ArenaState} {d1 d2 d3 : BitVec 64 → Prop}
    (hW : ar.Wf) (hE : ar0.Extends ar) :
    (((ar.retire d1).retire d2).retire d3).Wf ∧
    ar0.Extends (((ar.retire d1).retire d2).retire d3) :=
  ⟨ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire hW)),
   ArenaState.Extends.trans hE
     (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
       (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))⟩

private theorem nfp_qqbarCtx_retire_withDom {qctxPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {P : Mem 64 → Prop} {D : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ WithDom P D ⋆ R) m) :
    (QqbarCtxAt qctxPtr st (ar.retire D) scrPtr scrCap ⋆ R) m := by
  obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hLt, h1⟩ := nfp_qqbarCtx_unpack_ptrs
    (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  have h2 := nfp_ctxPtrs_retire_withDom (by framecalc using h1 :
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆ WithDom P D ⋆ _) m)
  have h3 := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := st) (ar := ar.retire D) (m := m) hLt (by framecalc using h2)
  fperm h3

private theorem nfp_ofTable_le_of_sat {Γ : Env} :
    ∀ {tbl : List SpecEntry}, Γ.Sat tbl →
      ∀ f as bs xs m Q X, Env.ofTable tbl f as bs xs m Q X → Γ f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, h => False.elim h
  | e :: es, hSat, f, as, bs, xs, m, Q, X, h => by
    rcases h with ⟨⟨rfl, rfl, rfl⟩, he⟩ | ⟨_, hrest⟩
    · exact hSat e (List.mem_cons_self ..) xs m Q X he
    · exact nfp_ofTable_le_of_sat (fun e' he' => hSat e' (List.mem_cons_of_mem _ he'))
        f as bs xs m Q X hrest

private theorem nfp_tableImpl_of_moduleOk_aux {Γ : Env} {tblAll : List SpecEntry} {M : Module}
    (hOk : ModuleOk (Env.ofTable tblAll) M)
    (hndTbl : (tblAll.map SpecEntry.name).Nodup)
    (hLe : ∀ g as bs xs m Q X, Env.ofTable tblAll g as bs xs m Q X → Γ g as bs xs m Q X) :
    ∀ (pre fs : List Fn) (es : List SpecEntry),
      M.fns = pre ++ fs →
      (∀ e ∈ es, e ∈ tblAll) →
      es.map SpecEntry.sig = fs.map Fn.sig →
      TableImpl Γ fs es
  | _, [], [], _, _, _ => trivial
  | _, _ :: _, [], _, _, hsigs => by simp at hsigs
  | _, [], _ :: _, _, _, hsigs => by simp at hsigs
  | pre, fn :: fs, e :: es, hsplit, hsub, hsigs => by
    simp only [List.map_cons, List.cons.injEq, SpecEntry.sig, Fn.sig, Prod.mk.injEq] at hsigs
    rcases hsigs with ⟨⟨hnm, has, hrs⟩, hsigs'⟩
    have hMem : e ∈ tblAll := hsub e (List.mem_cons_self ..)
    have hFnOk := hOk.fnsOk pre fn fs hsplit
    refine ⟨⟨⟨hnm, has, hrs⟩, fun xs m Q X hs => ?_⟩,
      nfp_tableImpl_of_moduleOk_aux hOk hndTbl hLe (pre ++ [fn]) fs es
        (by simpa [List.append_assoc] using hsplit)
        (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hsigs'⟩
    cases e with
    | mk enm eas ers espec eno =>
      dsimp only at hnm has hrs hs ⊢
      subst hnm; subst has; subst hrs
      have hOf : Env.ofTable tblAll fn.name fn.as fn.rs xs m Q X :=
        Env.ofTable_of_mem hMem hndTbl hs
      exact wp_env_mono hLe (fn.body Val Cont xs) m (hFnOk.2.2 xs m Q X hOf)

private theorem nfp_segCert_of_moduleOk {M : Module} {tbl : List SpecEntry}
    (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig)
    (hOk : ModuleOk (Env.ofTable tbl) M) :
    SegCert [] M.fns tbl := by
  intro Γ _ hOwn
  have hndFns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hOk.nodup).1
  have hndTbl : (tbl.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq hsigs]; exact hndFns
  exact nfp_tableImpl_of_moduleOk_aux hOk hndTbl (nfp_ofTable_le_of_sat hOwn)
    [] M.fns tbl rfl (fun _ h => h) hsigs

/-! ## 2. D5 Dynamic-Splitting Exact Inverse (`9`: `brep_nfp_d5_inv_wp`) -/

private theorem nfp_d5_inv_rem_tail_wp (Γ : Env)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    {qctxPtr polyPtr poolPtr arenaPtr scrPtr nfPtr resPtr aPtr sPtr modPtr : BitVec 64}
    {scrCap allocRes allocA allocS allocMod : Nat}
    {st st0 : PoolState} {ar ar0 : ArenaState}
    {F : NumFieldRef} {A Mod S T : FmpqPoly}
    {dRes dA dS dMod : BitVec 64 → Prop} {R1 R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hStWf : st.Wf) (hStExt0 : st0.Extends st) (hArWf : ar.Wf)
    (hScrCapLt : scrCap < 2 ^ 58) (hResNe : resPtr ≠ 0#64)
    (hModNorm : qPolyIsNormal Mod) (hModGe2 : 2 ≤ Mod.length)
    (hModLe : Mod.length ≤ F.minPoly.length) (hMod0 : evalNumFieldElem F Mod = (0 : CReal))
    (hXgcd : qPolyXgcdSpec qPolyOne S T A Mod)
    (hFinish : ∀ {st' : PoolState} {ar' : ArenaState} {m' : Mem 64} {R2 : Mem 64 → Prop},
      st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpqPolyAtCap st' modPtr Mod allocMod) dMod ⋆ R1 ⋆ R2) m' →
      ∃ arF : ArenaState, arF.Wf ∧ ar0.Extends arF ∧
        (QqbarCtxAt qctxPtr st' arF scrPtr scrCap ⋆ NumFieldPrimAt st' nfPtr F ⋆ R2 ⋆ R) m')
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      WithDom (FmpqPolyAtCap st sPtr S allocS) dS ⋆
      WithDom (FmpqPolyAtCap st modPtr Mod allocMod) dMod ⋆
      WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ R1) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) →
      st'.Wf → st0.Extends st' → ar'.Wf → ar0.Extends ar' →
      (rc = 3#64 → evalNumFieldElem F A = (0 : CReal)) →
      (rc = 1#64 → NumFieldPrimElemWf F C →
        evalNumFieldElem F A * evalNumFieldElem F C = (1 : CReal) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ NumFieldPrimAt st' nfPtr F ⋆
         FmpqPolyAt st' resPtr C ⋆ FmpqPolyAt st' aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc ≠ 1#64 →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ NumFieldPrimAt st' nfPtr F ⋆
         FmpqPolySlot resPtr ⋆ FmpqPolyAt st' aPtr A ⋆ R) m' → Q (rc, ()) m')) :
    wp Γ Q X (Expr.call "fmpq_poly_rem" (as := [i64, i64, i64, i64]) (rs := [i64])
      (Arg.var polyPtr, Arg.var resPtr, Arg.var sPtr, Arg.var modPtr, ())
      fun (p : Tup Val [i64]) => Expr.ret (Arg.var p.fst, ())) m := by
  have _ := hScrCapLt
  apply wp_call_of_spec; apply hRem; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, S, Mod, allocRes, allocS, allocMod, dRes, dS, dMod,
    WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ R1, hStWf, hArWf, hResNe, by fperm hm, ?_⟩
  dsimp only; intro rc st' ar' allocRes' dRes' m' _ hSt'Wf hStExt hAr'Wf hArExt _ _
  have hStExt0' := PoolState.Extends.trans hStExt0 hStExt
  let arRet := ar'.retire dS
  have hArRetWf : arRet.Wf := ArenaState.Wf.retire hAr'Wf
  have hArRetExt : ar.Extends arRet :=
    ArenaState.Extends.trans hArExt (ArenaState.Extends.retire ar' dS)
  constructor
  · intro _ Rp ⟨Kp, hdiv⟩ hm'; wp_unfold
    have h1 := nfp_ctxPtrs_retire_withDom (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpqPolyAtCap st' sPtr S allocS) dS ⋆ _) m')
    have h2 := nfp_withDom_atCap_to_at (by framecalc using h1 :
      (WithDom (FmpqPolyAtCap st' resPtr Rp allocRes') dRes' ⋆ _) m')
    have h3 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt (by framecalc using h2 :
      (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m'))
    obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hFinish (m' := m') hStExt hArRetWf hArRetExt
      (R2 := FmpqPolyAt st' resPtr Rp ⋆ FmpqPolyAt st' aPtr A) (by framecalc using h3)
    obtain ⟨hRwf, hRev⟩ := nfp_xgcd_rem_inv_sound hModNorm hModGe2 hModLe hMod0 hXgcd hdiv
    exact (hQ 1#64 st' arF Rp m' (Or.inr (Or.inl rfl)) hSt'Wf hStExt0' hArFWf hArFExt
      (fun h => absurd h (by decide))).1 rfl hRwf hRev (by fperm hFin)
  · intro _ hm'; wp_unfold
    have h1 := nfp_ctxPtrs_retire_withDom (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpqPolyAtCap st' sPtr S allocS) dS ⋆ _) m')
    have h2 := nfp_withDom_slotCap_to_slot (by framecalc using h1 :
      (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m')
    have h3 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt (by framecalc using h2 :
      (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m'))
    obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hFinish (m' := m') hStExt hArRetWf hArRetExt
      (R2 := FmpqPolySlot resPtr ⋆ FmpqPolyAt st' aPtr A) (by framecalc using h3)
    exact (hQ 0#64 st' arF [] m' (Or.inl rfl) hSt'Wf hStExt0' hArFWf hArFExt
      (fun h => absurd h (by decide))).2 (by decide) (by fperm hFin)

public theorem brep_nfp_d5_inv_wp (Γ : Env)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    (hXgcd : Γ.Has "fmpq_poly_xgcd" fmpqPolyXgcdCapSpec)
    (hDecide : Γ.Has "brep_nfp_d5_decide_factor" brepNfpD5DecideFactorSpec) :
    ∀ xs m Q X, brepNfpD5InvSpec xs m Q X → Func.wp Γ brep_nfp_d5_inv.body xs m Q X := by
  dsimp [brep_nfp_d5_inv]
  rintro ⟨qctxPtr, nfPtr, resPtr, aPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, A, R, hStWf, hArWf, hScrPos, hScrFit, hResNe, hAnorm, hm, hQ⟩
  obtain ⟨hALt, hLdALen⟩ := nfp_fmpqPolyAt_load_len (by framecalc using hm :
    (FmpqPolyAt st aPtr A ⋆ _) m)
  have hALenNat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_nfp_d5_inv_body; wp_unfold
  refine ⟨BitVec.ofNat 64 A.length, hLdALen, ?_⟩
  constructor
  · intro hA0
    have hAnil : A = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hA0; rwa [hALenNat] at this)
    exact (hQ 3#64 st ar [] m (Or.inr (Or.inr (Or.inr rfl))) hStWf (PoolState.Extends.refl st)
      hArWf (ArenaState.Extends.refl ar) (fun _ => by rw [hAnil]; rfl)).2 (by decide) hm
  · intro _hAnz
    obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hQ1⟩ := nfp_qqbarCtx_unpack_ptrs
      (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
    obtain ⟨Pz, allocM, dM, hWf, hQ2⟩ := nfp_numFieldPrimAt_unpack_minPoly
      (by framecalc using hQ1 : (NumFieldPrimAt st nfPtr F ⋆ _) m)
    obtain ⟨allocRes, dRes, hQ3⟩ := nfp_slot_to_withDom_slotCap
      (by framecalc using hQ2 : (FmpqPolySlot resPtr ⋆ _) m)
    obtain ⟨allocA, dA, hQ4⟩ := nfp_at_to_withDom_atCap
      (by framecalc using hQ3 : (FmpqPolyAt st aPtr A ⋆ _) m)
    have hMge2 : 2 ≤ F.minPoly.length := hWf.2.1
    have hMle17 : F.minPoly.length ≤ 17 := hWf.2.2.1
    have hDegNat : (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat = F.minPoly.length - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hCapNat : (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64)).toNat =
        F.minPoly.length := by rw [BitVec.toNat_add, hDegNat]; simp; omega
    have hCap1Nat : (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64) +
        (1 : BitVec 64)).toNat = F.minPoly.length + 1 := by
      rw [BitVec.toNat_add, hCapNat]; simp; omega
    let ctxTail : Mem 64 → Prop :=
      cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap
    have hQ5 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
        WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
        WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ ctxTail ⋆ R) m := by
      dsimp only [ctxTail]; fperm hQ4
    have hFailOom : ∀ {st1 : PoolState} {ar1 : ArenaState} {m1 : Mem 64},
        st1.Wf → st.Extends st1 → ar1.Wf → ar.Extends ar1 →
        (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
         WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
         WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st1 nfPtr F.minPoly allocM) dM ⋆
         QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
         cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ ctxTail ⋆ R) m1 →
        Q (0#64, ()) m1 := by
      intro st1 ar1 m1 h1W h1E hA1W hA1E hm1
      have h1 := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
        (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
        (st := st1) (ar := ar1) (m := m1) hScrCapLt
        (by dsimp only [ctxTail] at hm1; framecalc using hm1)
      have h2 := nfp_numFieldPrimAt_repack_minPoly hWf h1E (m := m1) (by framecalc using h1)
      have h3 := nfp_withDom_slotCap_to_slot (by framecalc using h2 :
        (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m1)
      have h4 := nfp_withDom_atCap_to_at (by framecalc using h3 :
        (WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆ _) m1)
      exact (hQ 0#64 st1 ar1 [] m1 (Or.inl rfl) h1W h1E hA1W hA1E
        (fun h => absurd h (by decide))).2 (by decide) (by fperm h4)
    have hUnp0 : (cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
        WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
        WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ ctxTail ⋆ R) m := by
      unfold FlintPolyCtxPtrs at hQ5; fperm hQ5
    refine ⟨polyPtr, loadVal_cell64 (by dsimp only [ctxTail] at hUnp0; framecalc using hUnp0),
      arenaPtr, loadVal_cell64 (by framecalc using hUnp0),
      BitVec.ofNat 64 (F.minPoly.length - 1), loadVal_cell64 (by framecalc using hUnp0), ?_⟩
    apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
    refine ⟨ar, _, hArWf, by omega, by omega, by framecalc using hUnp0, ?_⟩
    dsimp only; intro gPtr ar1 m1 hAr1Wf hArExt1 hAlG
    rcases hAlG with ⟨rfl, _, hm1⟩ | ⟨_, hGne, _, hm1⟩
    · wp_unfold; refine ⟨fun _ => hFailOom hStWf (PoolState.Extends.refl st) hAr1Wf hArExt1
        (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; framecalc using hm1),
        fun hne => absurd rfl hne⟩
    · wp_unfold; refine ⟨fun h0 => absurd h0 hGne, fun _ => ?_⟩
      apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
      refine ⟨ar1, _, hAr1Wf, by omega, by omega, by framecalc using hm1, ?_⟩
      dsimp only; intro sPtr ar2 m2 hAr2Wf hArExt12 hAlS
      have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
      rcases hAlS with ⟨rfl, _, hm2⟩ | ⟨_, hSne, _, hm2⟩
      · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
        have hRet := nfp_retire_withDom (by framecalc using hm2 :
          (FlintArenaAt arenaPtr ar2 ⋆ WithDom (FmpqPolySlotCap gPtr _) _ ⋆ _) m2)
        exact hFailOom hStWf (PoolState.Extends.refl st) (ArenaState.Wf.retire hAr2Wf)
          (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 _))
          (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; framecalc using hRet)
      · wp_unfold; refine ⟨fun h0 => absurd h0 hSne, fun _ => ?_⟩
        let capG := (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64)).toNat
        let capS := (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64) +
          (1 : BitVec 64)).toNat
        apply wp_call_of_spec; apply hXgcd; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, arenaPtr, st, ar2, A, F.minPoly, capG, capS, 0, allocA, allocM,
          inRange gPtr (32 + 8 * capG), inRange sPtr (32 + 8 * capS), (fun _ => False), dA, dM,
          WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
          QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
          cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ ctxTail ⋆ R,
          hStWf, hAr2Wf, ?_, ?_⟩
        · have hZ0 : (0 : BitVec 64) = 0#64 := rfl
          unfold FmpqPolyOptSlotCap FlintPolyCtxPtrs
          simp only [hGne, hSne, hZ0, ↓reduceIte]; dsimp only [capG, capS, ctxTail]
          framecalc using hm2
        · dsimp only; intro rcX st3 ar3 alG3 alS3 _ dG3 dS3 _ m3 _ hSt3Wf hStExt3 hAr3Wf hArExt23
            _ _
          have hZ0 : (0 : BitVec 64) = 0#64 := rfl
          have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
          constructor
          · intro _ G S T hXg3 hm3
            unfold FmpqPolyOptAtCap at hm3; simp only [hGne, hSne, hZ0, ↓reduceIte] at hm3
            obtain ⟨hGLt, hLdGLen⟩ := nfp_fmpqPolyAtCap_load_len (by framecalc using hm3 :
              (WithDom (FmpqPolyAtCap st3 gPtr G alG3) dG3 ⋆ _) m3)
            have hGLenNat : (BitVec.ofNat 64 G.length).toNat = G.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hGmon : qPolyIsMonic G :=
              nfp_gcd_monic_of_right_ne (by rw [← hWf.1.1]; exact hWf.1.2.1) hXg3.1
            wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ =>
              ⟨BitVec.ofNat 64 G.length, hLdGLen, ?_⟩⟩
            constructor
            · intro hGle1
              have hGeq1 : G = qPolyOne := by
                have hle : G.length ≤ 1 := by
                  have h1 : (BitVec.ofNat 64 G.length).toNat ≤ 1 := by c0_grind
                  rwa [hGLenNat] at h1
                have hpos : 1 ≤ G.length := by
                  cases h : G with | nil => exact absurd h hGmon.2.1 | cons _ _ => simp
                exact nfp_monic_len1_eq_one hGmon (by omega)
              rw [hGeq1] at hXg3
              have hRetG := nfp_ctxPtrs_retire_withDom (by framecalc using hm3 :
                (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
                 WithDom (FmpqPolyAtCap st3 gPtr G alG3) dG3 ⋆ _) m3)
              exact nfp_d5_inv_rem_tail_wp Γ hRem (allocMod := allocM) (dMod := dM) (dS := dS3)
                hSt3Wf hStExt3 (ArenaState.Wf.retire hAr3Wf)
                hScrCapLt hResNe hWf.1.1 hMge2 (Nat.le_refl _) hWf.2.2.2.2 hXg3
                (R1 := QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
                  cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ ctxTail ⋆ R)
                (fun {st' ar' m' R2} hE' hAW' hAE' hm' => by
                  have hStTot := PoolState.Extends.trans hStExt3 hE'
                  have h1 := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
                    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr)
                    (scrPtr := scrPtr) (st := st') (ar := ar') (m := m') hScrCapLt
                    (by dsimp only [ctxTail] at hm'; framecalc using hm')
                  have h2 := nfp_numFieldPrimAt_repack_minPoly hWf hStTot (m := m')
                    (by framecalc using h1)
                  exact ⟨ar', hAW', ArenaState.Extends.trans
                    (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.retire ar3 dG3)) hAE',
                    by fperm h2⟩)
                (by dsimp only [ctxTail]; framecalc using hRetG) hQ
            · intro hGgt1
              have hGge2 : 2 ≤ G.length := by
                have h1 : 1 < (BitVec.ofNat 64 G.length).toNat := by c0_grind
                rw [hGLenNat] at h1; omega
              refine ⟨BitVec.ofNat 64 G.length, hLdGLen, ?_⟩
              constructor
              · intro hGgtDeg
                have hGgeM : F.minPoly.length ≤ G.length := by
                  have h1 : (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat <
                      (BitVec.ofNat 64 G.length).toNat := by c0_grind
                  rw [hDegNat, hGLenNat] at h1; omega
                have hA0 : evalNumFieldElem F A = (0 : CReal) :=
                  nfp_gcd_full_eval_zero hWf hXg3.1 hGgeM
                have hR1 := nfp_ctxPtrs_retire_withDom (by framecalc using hm3 :
                  (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
                   WithDom (FmpqPolyAtCap st3 gPtr G alG3) dG3 ⋆ _) m3)
                have hR2 := nfp_ctxPtrs_retire_withDom (by framecalc using hR1 :
                  (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 _ ⋆
                   WithDom (FmpqPolyAtCap st3 sPtr S alS3) dS3 ⋆ _) m3)
                have hQctx := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
                  (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
                  (st := st3) (ar := (ar3.retire dG3).retire dS3) (m := m3) hScrCapLt
                  (by framecalc using hR2)
                have hNf := nfp_numFieldPrimAt_repack_minPoly hWf hStExt3 (m := m3)
                  (by framecalc using hQctx)
                have hRes := nfp_withDom_slotCap_to_slot (by framecalc using hNf :
                  (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m3)
                have hA := nfp_withDom_atCap_to_at (by framecalc using hRes :
                  (WithDom (FmpqPolyAtCap st3 aPtr A allocA) dA ⋆ _) m3)
                obtain ⟨hRW, hRE⟩ := nfp_retire2_wf_ext (d1 := dG3) (d2 := dS3) hAr3Wf hArExt03
                exact (hQ 3#64 st3 _ [] m3 (Or.inr (Or.inr (Or.inr rfl))) hSt3Wf hStExt3 hRW hRE
                  (fun _ => hA0)).2 (by decide) (by fperm hA)
              · intro hGleDeg
                have hGltM : G.length < F.minPoly.length := by
                  have h1 : (BitVec.ofNat 64 G.length).toNat ≤
                      (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat := by c0_grind
                  rw [hDegNat, hGLenNat] at h1; omega
                have hUnp3 : (FlintArenaAt arenaPtr ar3 ⋆
                    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                    BiPool.At poolPtr st3 ⋆
                    WithDom (FmpqPolyAtCap st3 gPtr G alG3) dG3 ⋆
                    WithDom (FmpqPolyAtCap st3 sPtr S alS3) dS3 ⋆
                    WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
                    WithDom (FmpqPolyAtCap st3 aPtr A allocA) dA ⋆
                    WithDom (FmpqPolyAtCap st3 nfPtr F.minPoly allocM) dM ⋆
                    QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
                    cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
                    ctxTail ⋆ R) m3 := by unfold FlintPolyCtxPtrs at hm3; fperm hm3
                apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
                refine ⟨ar3, _, hAr3Wf, by omega, by omega, by framecalc using hUnp3, ?_⟩
                dsimp only; intro qPtr ar4 m4 hAr4Wf hArExt34 hAlQ
                have hArExt04 := ArenaState.Extends.trans hArExt03 hArExt34
                rcases hAlQ with ⟨rfl, _, hm4⟩ | ⟨_, hQne, _, hm4⟩
                · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                  have hR1 := nfp_retire_withDom (by framecalc using hm4 :
                    (FlintArenaAt arenaPtr ar4 ⋆
                     WithDom (FmpqPolyAtCap st3 gPtr G alG3) dG3 ⋆ _) m4)
                  have hR2 := nfp_retire_withDom (by framecalc using hR1 :
                    (FlintArenaAt arenaPtr _ ⋆
                     WithDom (FmpqPolyAtCap st3 sPtr S alS3) dS3 ⋆ _) m4)
                  obtain ⟨hRW, hRE⟩ := nfp_retire2_wf_ext (d1 := dG3) (d2 := dS3) hAr4Wf hArExt04
                  exact hFailOom hSt3Wf hStExt3 hRW hRE
                    (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; framecalc using hR2)
                · wp_unfold; refine ⟨fun h0 => absurd h0 hQne, fun _ => ?_⟩
                  let capQ := (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64)).toNat
                  apply wp_call_of_spec; apply hDivrem; dsimp only [vals, Arg.val]
                  refine ⟨poolPtr, arenaPtr, st3, ar4, F.minPoly, G, capQ, 0, allocM, alG3,
                    inRange qPtr (32 + 8 * capQ), (fun _ => False), dM, dG3,
                    WithDom (FmpqPolyAtCap st3 sPtr S alS3) dS3 ⋆
                    WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
                    WithDom (FmpqPolyAtCap st3 aPtr A allocA) dA ⋆
                    QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
                    cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
                    ctxTail ⋆ R, hSt3Wf, hAr4Wf, ?_, ?_⟩
                  · unfold FmpqPolyOptSlotCap FlintPolyCtxPtrs; simp only [hQne, hZ0, ↓reduceIte]
                    dsimp only [capQ, ctxTail]; framecalc using hm4
                  · dsimp only; intro rcD st5 ar5 alQ5 _ dQ5 _ m5 _ hSt5Wf hStExt35 hAr5Wf hArExt45
                      _ _
                    have hStExt05 := PoolState.Extends.trans hStExt3 hStExt35
                    have hArExt05 := ArenaState.Extends.trans hArExt04 hArExt45
                    constructor
                    · intro _ Qp Rp hDiv5 hm5
                      unfold FmpqPolyOptAtCap at hm5; simp only [hQne, hZ0, ↓reduceIte] at hm5
                      obtain ⟨_, hMmulEq⟩ := nfp_d5_cofactor_exact hWf.1.1 hGmon.1
                        hXg3.1.2.2.2.1 hDiv5
                      have hQnorm : qPolyIsNormal Qp := hDiv5.2.1
                      obtain ⟨hQneP, hQge2, hQltM⟩ := nfp_d5_cofactor_bounds hGmon.1 hQnorm
                        hGge2 hGltM hMmulEq
                      have hCopAQ : qPolyIsGcd qPolyOne A Qp :=
                        nfp_d5_cofactor_coprime hWf.2.2.2.1 hWf.1.1 hWf.1.2.1 hXg3.1 hMmulEq
                      have hA5 := nfp_withDom_atCap_mono_sep hStExt35 (by framecalc using hm5 :
                        (WithDom (FmpqPolyAtCap st3 aPtr A allocA) dA ⋆ _) m5)
                      have hS5 := nfp_withDom_atCap_mono_sep hStExt35 (by framecalc using hA5 :
                        (WithDom (FmpqPolyAtCap st3 sPtr S alS3) dS3 ⋆ _) m5)
                      have hQctx5 := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr)
                        (polyPtr := polyPtr) (arbPtr := arbPtr) (poolPtr := poolPtr)
                        (arenaPtr := arenaPtr) (scrPtr := scrPtr) (st := st5) (ar := ar5)
                        (m := m5) hScrCapLt (by framecalc using hS5)
                      have hNf5 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt05 (m := m5)
                        (by framecalc using hQctx5)
                      have hGw5 := nfp_withDom_atCap_to_withDom_at (by framecalc using hNf5 :
                        (WithDom (FmpqPolyAtCap st5 gPtr G alG3) dG3 ⋆ _) m5)
                      have hQw5 := nfp_withDom_atCap_to_withDom_at (by framecalc using hGw5 :
                        (WithDom (FmpqPolyAtCap st5 qPtr Qp alQ5) dQ5 ⋆ _) m5)
                      wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                      apply wp_call_of_spec; apply hDecide; dsimp only [vals, Arg.val]
                      refine ⟨st5, ar5, scrPtr, scrCap, F, G, Qp, dG3, dQ5,
                        WithDom (FmpqPolyAtCap st5 sPtr S alS3) dS3 ⋆
                        WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
                        WithDom (FmpqPolyAtCap st5 aPtr A allocA) dA ⋆ R,
                        hSt5Wf, hAr5Wf, hScrPos, hScrFit, hGmon.1, hQnorm, hMmulEq.symm,
                        by fperm hQw5, ?_⟩
                      dsimp only; intro rcD5 st6 ar6 m6 hRcD5 hSt6Wf hStExt56 hAr6Wf hArExt56
                        hD50 hD51 hm6
                      have hStExt06 := PoolState.Extends.trans hStExt05 hStExt56
                      have hArExt06 := ArenaState.Extends.trans hArExt05 hArExt56
                      have hRetNonOk : ∀ (rcOut : BitVec 64),
                          (rcOut = 0#64 ∨ rcOut = 1#64 ∨ rcOut = 2#64 ∨ rcOut = 3#64) →
                          rcOut ≠ 1#64 → (rcOut = 3#64 → evalNumFieldElem F A = (0 : CReal)) →
                          Q (rcOut, ()) m6 := by
                        intro rcOut hRc hNe1 hZero
                        have hR1 := nfp_qqbarCtx_retire_withDom (by framecalc using hm6 :
                          (QqbarCtxAt qctxPtr st6 ar6 scrPtr scrCap ⋆
                           WithDom (FmpqPolyAt st6 gPtr G) dG3 ⋆ _) m6)
                        have hR2 := nfp_qqbarCtx_retire_withDom (by framecalc using hR1 :
                          (QqbarCtxAt qctxPtr st6 _ scrPtr scrCap ⋆
                           WithDom (FmpqPolyAt st6 qPtr Qp) dQ5 ⋆ _) m6)
                        have hR3 := nfp_qqbarCtx_retire_withDom (by framecalc using hR2 :
                          (QqbarCtxAt qctxPtr st6 _ scrPtr scrCap ⋆
                           WithDom (FmpqPolyAtCap st5 sPtr S alS3) dS3 ⋆ _) m6)
                        have hRes6 := nfp_withDom_slotCap_to_slot (by framecalc using hR3 :
                          (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m6)
                        have hA6 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt56
                          (by framecalc using hRes6 :
                            (WithDom (FmpqPolyAtCap st5 aPtr A allocA) dA ⋆ _) m6))
                        obtain ⟨hRW, hRE⟩ :=
                          nfp_retire3_wf_ext (d1 := dG3) (d2 := dQ5) (d3 := dS3) hAr6Wf hArExt06
                        exact (hQ rcOut st6 _ [] m6 hRc hSt6Wf hStExt06 hRW hRE hZero).2
                          hNe1 (by fperm hA6)
                      wp_unfold; constructor
                      · intro hEq1
                        exact hRetNonOk 3#64 (Or.inr (Or.inr (Or.inr rfl))) (by decide)
                          (fun _ => nfp_eval_zero_of_dvd hXg3.1.2.2.1 (hD51 hEq1).2)
                      · intro _hNe1; constructor
                        · intro _hEq2
                          exact hRetNonOk 2#64 (Or.inr (Or.inr (Or.inl rfl))) (by decide)
                            (fun h => absurd h (by decide))
                        · intro _hNe2; constructor
                          · intro _hNe0
                            exact hRetNonOk 0#64 (Or.inl rfl) (by decide)
                              (fun h => absurd h (by decide))
                          · intro hEq0
                            have hQp0 : evalNumFieldElem F Qp = (0 : CReal) := (hD50 hEq0).2
                            obtain ⟨poly2, arb2, pool2, arena2, hLt2, hQ6⟩ :=
                              nfp_qqbarCtx_unpack_ptrs (by framecalc using hm6 :
                                (QqbarCtxAt qctxPtr st6 ar6 scrPtr scrCap ⋆ _) m6)
                            obtain ⟨alG6, hG6⟩ := nfp_withDom_at_to_atCap (by framecalc using hQ6 :
                              (WithDom (FmpqPolyAt st6 gPtr G) dG3 ⋆ _) m6)
                            obtain ⟨alQ6, hQ6'⟩ := nfp_withDom_at_to_atCap (by framecalc using hG6 :
                              (WithDom (FmpqPolyAt st6 qPtr Qp) dQ5 ⋆ _) m6)
                            have hGsl := nfp_withDom_atCap_to_slotCap (by framecalc using hQ6' :
                              (WithDom (FmpqPolyAtCap st6 gPtr G alG6) dG3 ⋆ _) m6)
                            have hSsl := nfp_withDom_atCap_to_slotCap (by framecalc using hGsl :
                              (WithDom (FmpqPolyAtCap st5 sPtr S alS3) dS3 ⋆ _) m6)
                            have hA6 := nfp_withDom_atCap_mono_sep hStExt56
                              (by framecalc using hSsl :
                                (WithDom (FmpqPolyAtCap st5 aPtr A allocA) dA ⋆ _) m6)
                            refine ⟨poly2, loadVal_cell64 (by framecalc using hA6), ?_⟩
                            apply wp_call_of_spec; apply hXgcd; dsimp only [vals, Arg.val]
                            refine ⟨pool2, arena2, st6, ar6, A, Qp, alG6, alS3, 0, allocA, alQ6,
                              dG3, dS3, (fun _ => False), dA, dQ5,
                              WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
                              NumFieldPrimAt st6 nfPtr F ⋆ cell64 qctxPtr poly2 ⋆
                              cell64 (qctxPtr + 8#64) arb2 ⋆ cell64 arb2 pool2 ⋆
                              cell64 (arb2 + 8#64) scrPtr ⋆
                              cell64 (arb2 + 16#64) (BitVec.ofNat 64 scrCap) ⋆
                              region scrPtr scrCap ⋆ R, hSt6Wf, hAr6Wf, ?_, ?_⟩
                            · unfold FmpqPolyOptSlotCap; simp only [hGne, hSne, hZ0, ↓reduceIte]
                              framecalc using hA6
                            · dsimp only; intro rcX2 st7 ar7 alG7 alS7 _ dG7 dS7 _ m7 _
                                hSt7Wf hStExt67 hAr7Wf hArExt67 _ _
                              have hStExt07 := PoolState.Extends.trans hStExt06 hStExt67
                              have hArExt07 := ArenaState.Extends.trans hArExt06 hArExt67
                              constructor
                              · intro _ G2 S2 T2 hXg7 hm7
                                unfold FmpqPolyOptAtCap at hm7
                                simp only [hGne, hSne, hZ0, ↓reduceIte] at hm7
                                have hG2eq : G2 = qPolyOne := nfp_gcd_eq_one_of_coprime
                                  (by rw [← hQnorm]; exact hQneP) hCopAQ hXg7.1
                                rw [hG2eq] at hXg7
                                have hRetG7 := nfp_ctxPtrs_retire_withDom (by framecalc using hm7 :
                                  (FlintPolyCtxPtrs poly2 pool2 arena2 st7 ar7 ⋆
                                   WithDom (FmpqPolyAtCap st7 gPtr G2 alG7) dG7 ⋆ _) m7)
                                wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                                exact nfp_d5_inv_rem_tail_wp Γ hRem (poolPtr := pool2)
                                  (arenaPtr := arena2) (allocMod := alQ6) (dMod := dQ5) (dS := dS7)
                                  hSt7Wf hStExt07 (ArenaState.Wf.retire hAr7Wf)
                                  hLt2 hResNe hQnorm hQge2 (by omega) hQp0 hXg7
                                  (R1 := NumFieldPrimAt st6 nfPtr F ⋆ cell64 qctxPtr poly2 ⋆
                                    cell64 (qctxPtr + 8#64) arb2 ⋆ cell64 arb2 pool2 ⋆
                                    cell64 (arb2 + 8#64) scrPtr ⋆
                                    cell64 (arb2 + 16#64) (BitVec.ofNat 64 scrCap) ⋆
                                    region scrPtr scrCap ⋆ R)
                                  (fun {st' ar' m' R2} hE' hAW' hAE' hm' => by
                                    have hSt6' := PoolState.Extends.trans hStExt67 hE'
                                    have hRetQ := nfp_ctxPtrs_retire_withDom (by
                                      framecalc using hm' :
                                        (FlintPolyCtxPtrs poly2 pool2 arena2 st' ar' ⋆
                                         WithDom (FmpqPolyAtCap st' qPtr Qp alQ6) dQ5 ⋆ _) m')
                                    have hQctx := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr)
                                      (polyPtr := poly2) (arbPtr := arb2) (poolPtr := pool2)
                                      (arenaPtr := arena2) (scrPtr := scrPtr) (st := st')
                                      (ar := ar'.retire dQ5) (m := m') hLt2
                                      (by framecalc using hRetQ)
                                    have hNf' := nfp_numFieldPrimAt_mono_sep hSt6'
                                      (by framecalc using hQctx :
                                        (NumFieldPrimAt st6 nfPtr F ⋆ _) m')
                                    exact ⟨ar'.retire dQ5, ArenaState.Wf.retire hAW',
                                      ArenaState.Extends.trans
                                        (ArenaState.Extends.trans hArExt07
                                          (ArenaState.Extends.retire _ _))
                                        (ArenaState.Extends.trans hAE'
                                          (ArenaState.Extends.retire _ _)), by fperm hNf'⟩)
                                  (by framecalc using hRetG7) hQ
                              · intro _ hm7; wp_unfold
                                refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                                unfold FmpqPolyOptSlotCap at hm7
                                simp only [hGne, hSne, hZ0, ↓reduceIte] at hm7
                                have hR1 := nfp_ctxPtrs_retire_withDom (by framecalc using hm7 :
                                  (FlintPolyCtxPtrs poly2 pool2 arena2 st7 ar7 ⋆
                                   WithDom (FmpqPolySlotCap gPtr alG7) dG7 ⋆ _) m7)
                                have hR2 := nfp_ctxPtrs_retire_withDom (by framecalc using hR1 :
                                  (FlintPolyCtxPtrs poly2 pool2 arena2 st7 _ ⋆
                                   WithDom (FmpqPolySlotCap sPtr alS7) dS7 ⋆ _) m7)
                                have hR3 := nfp_ctxPtrs_retire_withDom (by framecalc using hR2 :
                                  (FlintPolyCtxPtrs poly2 pool2 arena2 st7 _ ⋆
                                   WithDom (FmpqPolyAtCap st7 qPtr Qp alQ6) dQ5 ⋆ _) m7)
                                have hQctx := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr)
                                  (polyPtr := poly2) (arbPtr := arb2) (poolPtr := pool2)
                                  (arenaPtr := arena2) (scrPtr := scrPtr) (st := st7)
                                  (ar := ((ar7.retire dG7).retire dS7).retire dQ5) (m := m7) hLt2
                                  (by framecalc using hR3)
                                have hNf7 := nfp_numFieldPrimAt_mono_sep hStExt67
                                  (by framecalc using hQctx : (NumFieldPrimAt st6 nfPtr F ⋆ _) m7)
                                have hRes7 := nfp_withDom_slotCap_to_slot (by framecalc using hNf7 :
                                  (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m7)
                                have hA7 := nfp_withDom_atCap_to_at (by framecalc using hRes7 :
                                  (WithDom (FmpqPolyAtCap st7 aPtr A allocA) dA ⋆ _) m7)
                                obtain ⟨hRW, hRE⟩ := nfp_retire3_wf_ext
                                  (d1 := dG7) (d2 := dS7) (d3 := dQ5) hAr7Wf hArExt07
                                exact (hQ 0#64 st7 _ [] m7 (Or.inl rfl) hSt7Wf hStExt07 hRW hRE
                                  (fun h => absurd h (by decide))).2 (by decide) (by fperm hA7)
                    · intro _ hm5; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                      unfold FmpqPolyOptSlotCap at hm5; simp only [hQne, hZ0, ↓reduceIte] at hm5
                      have hR1 := nfp_ctxPtrs_retire_withDom (by framecalc using hm5 :
                        (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st5 ar5 ⋆
                         WithDom (FmpqPolySlotCap qPtr alQ5) dQ5 ⋆ _) m5)
                      have hR2 := nfp_ctxPtrs_retire_withDom (by framecalc using hR1 :
                        (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st5 _ ⋆
                         WithDom (FmpqPolyAtCap st5 gPtr G alG3) dG3 ⋆ _) m5)
                      have hR3 := nfp_ctxPtrs_retire_withDom (by framecalc using hR2 :
                        (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st5 _ ⋆
                         WithDom (FmpqPolyAtCap st3 sPtr S alS3) dS3 ⋆ _) m5)
                      have hA5 := nfp_withDom_atCap_mono_sep hStExt35 (by framecalc using hR3 :
                        (WithDom (FmpqPolyAtCap st3 aPtr A allocA) dA ⋆ _) m5)
                      obtain ⟨hRW, hRE⟩ :=
                        nfp_retire3_wf_ext (d1 := dQ5) (d2 := dG3) (d3 := dS3) hAr5Wf hArExt05
                      exact hFailOom hSt5Wf hStExt05 hRW hRE
                        (by dsimp only [ctxTail]; framecalc using hA5)
          · intro _ hm3; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
            unfold FmpqPolyOptSlotCap at hm3; simp only [hGne, hSne, hZ0, ↓reduceIte] at hm3
            have hR1 := nfp_ctxPtrs_retire_withDom (by framecalc using hm3 :
              (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
               WithDom (FmpqPolySlotCap gPtr alG3) dG3 ⋆ _) m3)
            have hR2 := nfp_ctxPtrs_retire_withDom (by framecalc using hR1 :
              (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 _ ⋆
               WithDom (FmpqPolySlotCap sPtr alS3) dS3 ⋆ _) m3)
            obtain ⟨hRW, hRE⟩ := nfp_retire2_wf_ext (d1 := dG3) (d2 := dS3) hAr3Wf hArExt03
            exact hFailOom hSt3Wf hStExt3 hRW hRE
              (by dsimp only [ctxTail]; framecalc using hR2)

/-! ## 3. D5 Dynamic-Splitting Exact Sign (`10`: `brep_nfp_d5_sgn_wp`) -/

public theorem brep_nfp_d5_sgn_wp (Γ : Env)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hXgcd : Γ.Has "fmpq_poly_xgcd" fmpqPolyXgcdCapSpec)
    (hDecide : Γ.Has "brep_nfp_d5_decide_factor" brepNfpD5DecideFactorSpec)
    (hEvalSgn : Γ.Has "brep_nfp_eval_sgn" brepNfpEvalSgnSpec) :
    ∀ xs m Q X, brepNfpD5SgnSpec xs m Q X → Func.wp Γ brep_nfp_d5_sgn.body xs m Q X := by
  dsimp [brep_nfp_d5_sgn]
  rintro ⟨qctxPtr, nfPtr, sgnPtr, aPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, A, oldSgn, R, hStWf, hArWf, hScrPos, hScrFit, hAnorm, hm, hQ⟩
  obtain ⟨hALt, hLdALen⟩ := nfp_fmpqPolyAt_load_len (by framecalc using hm :
    (FmpqPolyAt st aPtr A ⋆ _) m)
  unfold Func.wp brep_nfp_d5_sgn_body; wp_unfold
  refine ⟨BitVec.ofNat 64 A.length, hLdALen, ?_⟩
  constructor
  · intro _hALe1
    apply wp_call_of_spec; apply hEvalSgn; dsimp only [vals, Arg.val]
    exact ⟨st, ar, scrPtr, scrCap, F, A, oldSgn, R, hStWf, hArWf, hScrPos, hScrFit, hAnorm, hm, hQ⟩
  · intro _hAGt1
    obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hQ1⟩ := nfp_qqbarCtx_unpack_ptrs
      (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
    obtain ⟨Pz, allocM, dM, hWf, hQ2⟩ := nfp_numFieldPrimAt_unpack_minPoly
      (by framecalc using hQ1 : (NumFieldPrimAt st nfPtr F ⋆ _) m)
    obtain ⟨allocA, dA, hQ3⟩ := nfp_at_to_withDom_atCap
      (by framecalc using hQ2 : (FmpqPolyAt st aPtr A ⋆ _) m)
    have hMge2 : 2 ≤ F.minPoly.length := hWf.2.1
    have hMle17 : F.minPoly.length ≤ 17 := hWf.2.2.1
    have hDegNat : (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat = F.minPoly.length - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hCapNat : (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64)).toNat =
        F.minPoly.length := by rw [BitVec.toNat_add, hDegNat]; simp; omega
    let ctxTail : Mem 64 → Prop :=
      cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap
    have hUnp0 : (cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
        WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
        cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R) m := by
      unfold FlintPolyCtxPtrs at hQ3; dsimp only [ctxTail]; fperm hQ3
    have hRepackCtx : ∀ {st1 : PoolState} {ar1 : ArenaState} {m1 : Mem 64},
        st.Extends st1 →
        (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
         WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st1 nfPtr F.minPoly allocM) dM ⋆
         QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
         cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
         cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R) m1 →
        (QqbarCtxAt qctxPtr st1 ar1 scrPtr scrCap ⋆ NumFieldPrimAt st1 nfPtr F ⋆
         cell64 sgnPtr oldSgn ⋆ FmpqPolyAt st1 aPtr A ⋆ R) m1 := by
      intro st1 ar1 m1 h1E hm1
      have h1 := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
        (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
        (st := st1) (ar := ar1) (m := m1) hScrCapLt
        (by dsimp only [ctxTail] at hm1; framecalc using hm1)
      have h2 := nfp_numFieldPrimAt_repack_minPoly hWf h1E (m := m1) (by framecalc using h1)
      have h3 := nfp_withDom_atCap_to_at (by framecalc using h2 :
        (WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆ _) m1)
      fperm h3
    refine ⟨polyPtr, loadVal_cell64 (by dsimp only [ctxTail] at hUnp0; framecalc using hUnp0),
      arenaPtr, loadVal_cell64 (by framecalc using hUnp0),
      BitVec.ofNat 64 (F.minPoly.length - 1), loadVal_cell64 (by framecalc using hUnp0), ?_⟩
    apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
    refine ⟨ar, _, hArWf, by omega, by omega, by framecalc using hUnp0, ?_⟩
    dsimp only; intro gPtr ar1 m1 hAr1Wf hArExt1 hAlG
    rcases hAlG with ⟨rfl, _, hm1⟩ | ⟨_, hGne, _, hm1⟩
    · wp_unfold; refine ⟨fun _ => hQ 0#64 oldSgn st ar1 m1 (Or.inl rfl) hStWf
        (PoolState.Extends.refl st) hAr1Wf hArExt1 (fun h => absurd h (by decide))
        (hRepackCtx (PoolState.Extends.refl st)
          (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; framecalc using hm1)),
        fun hne => absurd rfl hne⟩
    · wp_unfold; refine ⟨fun h0 => absurd h0 hGne, fun _ => ?_⟩
      let capG := (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64)).toNat
      apply wp_call_of_spec; apply hXgcd; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, arenaPtr, st, ar1, A, F.minPoly, capG, 0, 0, allocA, allocM,
        inRange gPtr (32 + 8 * capG), (fun _ => False), (fun _ => False), dA, dM,
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
        cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R, hStWf, hAr1Wf, ?_, ?_⟩
      · have hZ0 : (0 : BitVec 64) = 0#64 := rfl
        unfold FmpqPolyOptSlotCap FlintPolyCtxPtrs; simp only [hGne, hZ0, ↓reduceIte]
        dsimp only [capG, ctxTail]; framecalc using hm1
      · dsimp only; intro rcX st2 ar2 alG2 _ _ dG2 _ _ m2 _ hSt2Wf hStExt2 hAr2Wf hArExt12 _ _
        have hZ0 : (0 : BitVec 64) = 0#64 := rfl
        have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
        constructor
        · intro _ G S T hXg2 hm2
          unfold FmpqPolyOptAtCap at hm2; simp only [hGne, hZ0, ↓reduceIte] at hm2
          obtain ⟨hGLt, hLdGLen⟩ := nfp_fmpqPolyAtCap_load_len (by framecalc using hm2 :
            (WithDom (FmpqPolyAtCap st2 gPtr G alG2) dG2 ⋆ _) m2)
          have hGLenNat : (BitVec.ofNat 64 G.length).toNat = G.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hGmon : qPolyIsMonic G :=
            nfp_gcd_monic_of_right_ne (by rw [← hWf.1.1]; exact hWf.1.2.1) hXg2.1
          wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ =>
            ⟨BitVec.ofNat 64 G.length, hLdGLen, ?_⟩⟩
          constructor
          · intro hGgtDeg
            have hGgeM : F.minPoly.length ≤ G.length := by
              have h1 : (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat <
                  (BitVec.ofNat 64 G.length).toNat := by c0_grind
              rw [hDegNat, hGLenNat] at h1; omega
            have hA0 : evalNumFieldElem F A = (0 : CReal) :=
              nfp_gcd_full_eval_zero hWf hXg2.1 hGgeM
            have hRet := nfp_ctxPtrs_retire_withDom (by framecalc using hm2 :
              (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar2 ⋆
               WithDom (FmpqPolyAtCap st2 gPtr G alG2) dG2 ⋆ _) m2)
            have hPack := hRepackCtx (m1 := m2) hStExt2
              (by dsimp only [ctxTail]; framecalc using hRet)
            have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
            obtain ⟨hstSgn, hmSgn⟩ := store_cell64 0#64
              (by framecalc using hPack : (cell64 sgnPtr oldSgn ⋆ _) m2)
            exact ⟨hstSgn, hQ 1#64 0#64 st2 (ar2.retire dG2) _ (Or.inr (Or.inl rfl)) hSt2Wf
              hStExt2 (ArenaState.Wf.retire hAr2Wf)
              (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dG2))
              (fun _ => nf_sgn_tri_zero hA0) (by rw [hSext0]; fperm hmSgn)⟩
          · intro hGleDeg
            have hGltM : G.length < F.minPoly.length := by
              have h1 : (BitVec.ofNat 64 G.length).toNat ≤
                  (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat := by c0_grind
              rw [hDegNat, hGLenNat] at h1; omega
            refine ⟨BitVec.ofNat 64 G.length, hLdGLen, ?_⟩
            constructor
            · intro _hGle1
              have hRet := nfp_ctxPtrs_retire_withDom (by framecalc using hm2 :
                (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar2 ⋆
                 WithDom (FmpqPolyAtCap st2 gPtr G alG2) dG2 ⋆ _) m2)
              have hPack := hRepackCtx (m1 := m2) hStExt2
                (by dsimp only [ctxTail]; framecalc using hRet)
              apply wp_call_of_spec; apply hEvalSgn; dsimp only [vals, Arg.val]
              exact ⟨st2, ar2.retire dG2, scrPtr, scrCap, F, A, oldSgn, R, hSt2Wf,
                ArenaState.Wf.retire hAr2Wf, hScrPos, hScrFit, hAnorm, hPack,
                fun rc sgn st' ar' m' hRc hSt'Wf hStE' hAr'Wf hArE' hSgn hm' =>
                  hQ rc sgn st' ar' m' hRc hSt'Wf (PoolState.Extends.trans hStExt2 hStE') hAr'Wf
                    (ArenaState.Extends.trans hArExt02
                      (ArenaState.Extends.trans (ArenaState.Extends.retire ar2 dG2) hArE'))
                    hSgn hm'⟩
            · intro hGgt1
              have hGge2 : 2 ≤ G.length := by
                have h1 : 1 < (BitVec.ofNat 64 G.length).toNat := by c0_grind
                rw [hGLenNat] at h1; omega
              have hUnp2 : (FlintArenaAt arenaPtr ar2 ⋆
                  cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                  BiPool.At poolPtr st2 ⋆
                  WithDom (FmpqPolyAtCap st2 gPtr G alG2) dG2 ⋆
                  WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
                  WithDom (FmpqPolyAtCap st2 nfPtr F.minPoly allocM) dM ⋆
                  QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
                  cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
                  cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R) m2 := by
                unfold FlintPolyCtxPtrs at hm2; fperm hm2
              apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
              refine ⟨ar2, _, hAr2Wf, by omega, by omega, by framecalc using hUnp2, ?_⟩
              dsimp only; intro qPtr ar3 m3 hAr3Wf hArExt23 hAlQ
              have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
              rcases hAlQ with ⟨rfl, _, hm3⟩ | ⟨_, hQne, _, hm3⟩
              · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                have hRet := nfp_retire_withDom (by framecalc using hm3 :
                  (FlintArenaAt arenaPtr ar3 ⋆
                   WithDom (FmpqPolyAtCap st2 gPtr G alG2) dG2 ⋆ _) m3)
                exact hQ 0#64 oldSgn st2 (ar3.retire dG2) m3 (Or.inl rfl) hSt2Wf hStExt2
                  (ArenaState.Wf.retire hAr3Wf)
                  (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.retire ar3 dG2))
                  (fun h => absurd h (by decide))
                  (hRepackCtx (m1 := m3) hStExt2
                    (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; framecalc using hRet))
              · wp_unfold; refine ⟨fun h0 => absurd h0 hQne, fun _ => ?_⟩
                let capQ := (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64)).toNat
                apply wp_call_of_spec; apply hDivrem; dsimp only [vals, Arg.val]
                refine ⟨poolPtr, arenaPtr, st2, ar3, F.minPoly, G, capQ, 0, allocM, alG2,
                  inRange qPtr (32 + 8 * capQ), (fun _ => False), dM, dG2,
                  WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
                  QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
                  cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
                  cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R, hSt2Wf, hAr3Wf, ?_, ?_⟩
                · unfold FmpqPolyOptSlotCap FlintPolyCtxPtrs
                  simp only [hQne, hZ0, ↓reduceIte]; dsimp only [capQ, ctxTail]; framecalc using hm3
                · dsimp only; intro rcD st4 ar4 alQ4 _ dQ4 _ m4 _ hSt4Wf hStExt24 hAr4Wf hArExt34
                    _ _
                  have hStExt04 := PoolState.Extends.trans hStExt2 hStExt24
                  have hArExt04 := ArenaState.Extends.trans hArExt03 hArExt34
                  constructor
                  · intro _ Qp Rp hDiv4 hm4
                    unfold FmpqPolyOptAtCap at hm4; simp only [hQne, hZ0, ↓reduceIte] at hm4
                    obtain ⟨_, hMmulEq⟩ := nfp_d5_cofactor_exact hWf.1.1 hGmon.1
                      hXg2.1.2.2.2.1 hDiv4
                    have hA4 := nfp_withDom_atCap_mono_sep hStExt24 (by framecalc using hm4 :
                      (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m4)
                    have hQctx4 := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr)
                      (polyPtr := polyPtr) (arbPtr := arbPtr) (poolPtr := poolPtr)
                      (arenaPtr := arenaPtr) (scrPtr := scrPtr) (st := st4) (ar := ar4)
                      (m := m4) hScrCapLt (by framecalc using hA4)
                    have hNf4 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt04 (m := m4)
                      (by framecalc using hQctx4)
                    have hGw4 := nfp_withDom_atCap_to_withDom_at (by framecalc using hNf4 :
                      (WithDom (FmpqPolyAtCap st4 gPtr G alG2) dG2 ⋆ _) m4)
                    have hQw4 := nfp_withDom_atCap_to_withDom_at (by framecalc using hGw4 :
                      (WithDom (FmpqPolyAtCap st4 qPtr Qp alQ4) dQ4 ⋆ _) m4)
                    wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                    apply wp_call_of_spec; apply hDecide; dsimp only [vals, Arg.val]
                    refine ⟨st4, ar4, scrPtr, scrCap, F, G, Qp, dG2, dQ4,
                      cell64 sgnPtr oldSgn ⋆ WithDom (FmpqPolyAtCap st4 aPtr A allocA) dA ⋆ R,
                      hSt4Wf, hAr4Wf, hScrPos, hScrFit, hGmon.1, hDiv4.2.1, hMmulEq.symm,
                      by fperm hQw4, ?_⟩
                    dsimp only; intro rcD5 st5 ar5 m5 hRcD5 hSt5Wf hStExt45 hAr5Wf hArExt45
                      _ hD51 hm5
                    have hStExt05 := PoolState.Extends.trans hStExt04 hStExt45
                    have hArExt05 := ArenaState.Extends.trans hArExt04 hArExt45
                    have hRetGQ : (QqbarCtxAt qctxPtr st5 ((ar5.retire dG2).retire dQ4)
                        scrPtr scrCap ⋆ NumFieldPrimAt st5 nfPtr F ⋆
                        cell64 sgnPtr oldSgn ⋆ FmpqPolyAt st5 aPtr A ⋆ R) m5 := by
                      have hR1 := nfp_qqbarCtx_retire_withDom (by framecalc using hm5 :
                        (QqbarCtxAt qctxPtr st5 ar5 scrPtr scrCap ⋆
                         WithDom (FmpqPolyAt st5 gPtr G) dG2 ⋆ _) m5)
                      have hR2 := nfp_qqbarCtx_retire_withDom (by framecalc using hR1 :
                        (QqbarCtxAt qctxPtr st5 _ scrPtr scrCap ⋆
                         WithDom (FmpqPolyAt st5 qPtr Qp) dQ4 ⋆ _) m5)
                      have hA5 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt45
                        (by framecalc using hR2 :
                          (WithDom (FmpqPolyAtCap st4 aPtr A allocA) dA ⋆ _) m5))
                      fperm hA5
                    let arRet5 := (ar5.retire dG2).retire dQ4
                    have hArRet5Wf : arRet5.Wf := ArenaState.Wf.retire (ArenaState.Wf.retire hAr5Wf)
                    have hArRet5Ext : ar.Extends arRet5 := ArenaState.Extends.trans hArExt05
                      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                        (ArenaState.Extends.retire _ _))
                    wp_unfold; constructor
                    · intro hEq1
                      have hA0 : evalNumFieldElem F A = (0 : CReal) :=
                        nfp_eval_zero_of_dvd hXg2.1.2.2.1 (hD51 hEq1).2
                      have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
                      obtain ⟨hstSgn, hmSgn⟩ := store_cell64 0#64
                        (by framecalc using hRetGQ : (cell64 sgnPtr oldSgn ⋆ _) m5)
                      exact ⟨hstSgn, hQ 1#64 0#64 st5 arRet5 _ (Or.inr (Or.inl rfl)) hSt5Wf
                        hStExt05 hArRet5Wf hArRet5Ext (fun _ => nf_sgn_tri_zero hA0)
                        (by rw [hSext0]; fperm hmSgn)⟩
                    · intro _hNe1; constructor
                      · intro _hEq2
                        exact hQ 2#64 oldSgn st5 arRet5 m5 (Or.inr (Or.inr rfl)) hSt5Wf hStExt05
                          hArRet5Wf hArRet5Ext (fun h => absurd h (by decide)) hRetGQ
                      · intro _hNe2; constructor
                        · intro _hNe0
                          exact hQ 0#64 oldSgn st5 arRet5 m5 (Or.inl rfl) hSt5Wf hStExt05
                            hArRet5Wf hArRet5Ext (fun h => absurd h (by decide)) hRetGQ
                        · intro _hEq0
                          apply wp_call_of_spec; apply hEvalSgn; dsimp only [vals, Arg.val]
                          exact ⟨st5, arRet5, scrPtr, scrCap, F, A, oldSgn, R, hSt5Wf, hArRet5Wf,
                            hScrPos, hScrFit, hAnorm, hRetGQ,
                            fun rc sgn st' ar' m' hRc hSt'Wf hStE' hAr'Wf hArE' hSgn hm' =>
                              hQ rc sgn st' ar' m' hRc hSt'Wf
                                (PoolState.Extends.trans hStExt05 hStE') hAr'Wf
                                (ArenaState.Extends.trans hArRet5Ext hArE') hSgn hm'⟩
                  · intro _ hm4; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                    unfold FmpqPolyOptSlotCap at hm4; simp only [hQne, hZ0, ↓reduceIte] at hm4
                    have hR1 := nfp_ctxPtrs_retire_withDom (by framecalc using hm4 :
                      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 ar4 ⋆
                       WithDom (FmpqPolySlotCap qPtr alQ4) dQ4 ⋆ _) m4)
                    have hR2 := nfp_ctxPtrs_retire_withDom (by framecalc using hR1 :
                      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 _ ⋆
                       WithDom (FmpqPolyAtCap st4 gPtr G alG2) dG2 ⋆ _) m4)
                    have hA4 := nfp_withDom_atCap_mono_sep hStExt24 (by framecalc using hR2 :
                      (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m4)
                    obtain ⟨hRW, hRE⟩ := nfp_retire2_wf_ext (d1 := dQ4) (d2 := dG2) hAr4Wf hArExt04
                    exact hQ 0#64 oldSgn st4 _ m4 (Or.inl rfl) hSt4Wf hStExt04 hRW hRE
                      (fun h => absurd h (by decide))
                      (hRepackCtx (m1 := m4) hStExt04
                        (by dsimp only [ctxTail]; framecalc using hA4))
        · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
          unfold FmpqPolyOptSlotCap at hm2; simp only [hGne, hZ0, ↓reduceIte] at hm2
          have hR1 := nfp_ctxPtrs_retire_withDom (by framecalc using hm2 :
            (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar2 ⋆
             WithDom (FmpqPolySlotCap gPtr alG2) dG2 ⋆ _) m2)
          exact hQ 0#64 oldSgn st2 (ar2.retire dG2) m2 (Or.inl rfl) hSt2Wf hStExt2
            (ArenaState.Wf.retire hAr2Wf)
            (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dG2))
            (fun h => absurd h (by decide))
            (hRepackCtx (m1 := m2) hStExt2 (by dsimp only [ctxTail]; framecalc using hR1))

/-! ## 4. `10`-Fn Segment Certificate & Closed `336`-Fn `ModuleOk` / `QbeUnit` -/

public theorem brepNumFieldPrim_allFns_wf : AllFns Fn.Wf brepNumFieldPrim_fns := by
  simp only [AllFns, brepNumFieldPrim_fns]
  exact ⟨brep_nfp_check_deg_wf, brep_nfp_reduce_wf, brep_nfp_add_wf, brep_nfp_sub_wf,
    brep_nfp_neg_wf, brep_nfp_mul_wf, brep_nfp_d5_decide_factor_wf, brep_nfp_eval_sgn_wf,
    brep_nfp_d5_inv_wf, brep_nfp_d5_sgn_wf, trivial⟩

public theorem brepNumFieldPrimSpecs_sigs :
    brepNumFieldPrimSpecs.map SpecEntry.sig = brepNumFieldPrim_fns.map Fn.sig := rfl

public theorem brepNumFieldPrimSegCert :
    SegCert
      (bigNumSpecs ++ flintFmpzPolyFullSpecs ++ flintFmpqPolyFullSpecs ++
       flintArbFullSpecs ++ flintAcbFullSpecs ++ flintQqbarFullSpecs)
      brepNumFieldPrim_fns brepNumFieldPrimSpecs := by
  intro Γ hDeps hOwn
  have hBn : Γ.Sat bigNumSpecs := fun e he => hDeps e (by simp [he])
  have hZp : Γ.Sat flintFmpzPolyFullSpecs := fun e he => hDeps e (by simp [he])
  have hQp : Γ.Sat flintFmpqPolyFullSpecs := fun e he => hDeps e (by simp [he])
  have hArb : Γ.Sat flintArbFullSpecs := fun e he => hDeps e (by simp [he])
  have hAcb : Γ.Sat flintAcbFullSpecs := fun e he => hDeps e (by simp [he])
  have hQq : Γ.Sat flintQqbarFullSpecs := fun e he => hDeps e (by simp [he])
  have hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec :=
    has_bi_is_neg (fun e he => hBn e (List.mem_append_left _ he))
  have hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec :=
    has_fmpz_poly_arena_alloc hZp
  have hAllocTmp := has_fmpq_poly_alloc_temp hQp
  have hSet := has_fmpq_poly_set hQp
  have hNeg := has_fmpq_poly_neg hQp
  have hAdd := has_fmpq_poly_add hQp
  have hSub := has_fmpq_poly_sub hQp
  have hMul := has_fmpq_poly_mul_cap hQp
  have hDivrem := has_fmpq_poly_divrem_cap hQp
  have hRem := has_fmpq_poly_rem_cap hQp
  have hXgcd := has_fmpq_poly_xgcd_cap hQp
  have hAcbSet := has_acb_set_disj hAcb
  have hArbPos := has_arb_is_positive hArb
  have hArbNeg := has_arb_is_negative hArb
  have hEvalAcb := has_qqbar_eval_poly_acb hQq
  have hRefine := has_qqbar_refine_enclosure hQq
  have hDecide : Γ.Has "brep_nfp_d5_decide_factor" brepNfpD5DecideFactorSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_nfp_d5_decide_factor", as := [i64, i64, i64, i64, i64],
              rs := [i64], spec := brepNfpD5DecideFactorSpec })
      hOwn (by simp [brepNumFieldPrimSpecs]) rfl
  have hEvalSgn : Γ.Has "brep_nfp_eval_sgn" brepNfpEvalSgnSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_nfp_eval_sgn", as := [i64, i64, i64, i64, i64],
              rs := [i64], spec := brepNfpEvalSgnSpec })
      hOwn (by simp [brepNumFieldPrimSpecs]) rfl
  simp only [TableImpl, brepNumFieldPrim_fns, brepNumFieldPrimSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_check_deg_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_reduce_wp Γ hSet hRem⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_add_wp Γ hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_sub_wp Γ hSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_neg_wp Γ hNeg⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_mul_wp Γ hAllocTmp hSet hMul hRem⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_d5_decide_factor_wp Γ hAlloc hAcbSet hArbPos hArbNeg hEvalAcb
      hRefine⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_eval_sgn_wp Γ hIsNeg hAlloc hAcbSet hArbPos hArbNeg hEvalAcb
      hRefine⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_d5_inv_wp Γ hAllocTmp hDivrem hRem hXgcd hDecide⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nfp_d5_sgn_wp Γ hAllocTmp hDivrem hXgcd hDecide hEvalSgn⟩,
    trivial⟩

/-- Closed self-contained `336`-function QBE `Module` (`326` `flintQqbarRootsMod` + `10`
`brepNumFieldPrim_fns`; `0` externs, `0` exits, strictly acyclic). -/
@[expose] public def brepNumFieldPrimMod : Module :=
  { fns := flintQqbarRootsMod.fns ++ brepNumFieldPrim_fns, externs := [], exits := [] }

/-- Closed `336`-row specification table for `brepNumFieldPrimMod`. -/
@[expose] public def brepNumFieldPrimModSpecs : List SpecEntry :=
  flintQqbarRootsModSpecs ++ brepNumFieldPrimSpecs

/-- Closed `336`-function specification environment for `brepNumFieldPrimMod`. -/
@[expose] public def brepNumFieldPrimModEnv : Env :=
  Env.ofTable brepNumFieldPrimModSpecs

public theorem brepNumFieldPrimMod_len : brepNumFieldPrimMod.fns.length = 336 := by
  decide +kernel

public theorem brepNumFieldPrimMod_checkAcyclicTrie :
    brepNumFieldPrimMod.checkAcyclicTrie = true := by
  decide +kernel

public theorem brepNumFieldPrimMod_allFns_wf : AllFns Fn.Wf brepNumFieldPrimMod.fns :=
  AllFns.append flintQqbarRootsMod_allFns_wf brepNumFieldPrim_allFns_wf

public theorem brepNumFieldPrimMod_sigs :
    brepNumFieldPrimModSpecs.map SpecEntry.sig = brepNumFieldPrimMod.fns.map Fn.sig := by
  simp only [brepNumFieldPrimModSpecs, brepNumFieldPrimMod, List.map_append,
    flintQqbarRootsMod_sigs, brepNumFieldPrimSpecs_sigs]

private theorem sat_nfpDeps_of_qqbarRoots {Γ : Env} (h : Γ.Sat flintQqbarRootsModSpecs) :
    Γ.Sat (bigNumSpecs ++ flintFmpzPolyFullSpecs ++ flintFmpqPolyFullSpecs ++
      flintArbFullSpecs ++ flintAcbFullSpecs ++ flintQqbarFullSpecs) := by
  have hPreQr := h.left
  have hPreQp := hPreQr.left; have hQp := hPreQr.right
  have hPreQb := hPreQp.left; have hQb := hPreQp.right
  have hPreZp := hPreQb.left; have hZp := hPreQb.right
  have hPreAcb := hPreZp.left; have hAcb := hPreZp.right
  have hPreArb := hPreAcb.left; have hArb := hPreAcb.right
  have hPreArf := hPreArb.left; have hQrBn := hPreArf.left
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hQrBn
  have hBn : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom (sat_bigNumOomSpecs_of_fmpqMat hBnMat)
  have hZpFull : Γ.Sat flintFmpzPolyFullSpecs := sat_fmpzPolyFullSpecs_of_qqbar hZp
  have hQbFull : Γ.Sat flintQqbarFullSpecs := sat_qqbarFullSpecs_of_module hQb
  exact ((((hBn.append hZpFull).append hQp).append hArb).append hAcb).append hQbFull

/-- Unconditional closed **`336`-function** `ModuleOk` for `BREP_NF_PRIMITIVE` + D5 Dynamic
Splitting (`326` `flintQqbarRootsMod` + `10` `brepNumFieldPrim_fns`; `0` externs, `0` exits,
strictly acyclic, `<= std3`, `0 sorry`). -/
public theorem brepNumFieldPrimMod_ok :
    ModuleOk brepNumFieldPrimModEnv brepNumFieldPrimMod := by
  refine ModuleOk.ofCanonicalTrie brepNumFieldPrimMod_checkAcyclicTrie
    brepNumFieldPrimMod_allFns_wf (names_eq_of_sigs_eq brepNumFieldPrimMod_sigs)
    (fun Γ hSat => ?_)
  have hQr : Γ.Sat flintQqbarRootsModSpecs := hSat.left
  have hNfp : Γ.Sat brepNumFieldPrimSpecs := hSat.right
  have hBase := nfp_segCert_of_moduleOk flintQqbarRootsMod_sigs flintQqbarRootsMod_ok
    Γ (Env.Sat.nil Γ) hQr
  have hPrim := brepNumFieldPrimSegCert Γ (sat_nfpDeps_of_qqbarRoots hQr) hNfp
  exact TableImpl.append_sigs hBase flintQqbarRootsMod_sigs hPrim

/-- Unconditional verified arch-free `QbeUnit` for `BREP_NF_PRIMITIVE` + D5 (`336` functions). -/
@[expose] public def brepNumFieldPrimUnit : QbeUnit :=
  ⟨brepNumFieldPrimMod, brepNumFieldPrimModEnv, brepNumFieldPrimMod_ok⟩

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 brep_nfp_d5_inv_wp
#assert_std3 brep_nfp_d5_sgn_wp
#assert_std3 brepNumFieldPrim_allFns_wf
#assert_std3 brepNumFieldPrimSpecs_sigs
#assert_std3 brepNumFieldPrimSegCert
#assert_std3 brepNumFieldPrimMod
#assert_std3 brepNumFieldPrimModSpecs
#assert_std3 brepNumFieldPrimModEnv
#assert_std3 brepNumFieldPrimMod_len
#assert_std3 brepNumFieldPrimMod_checkAcyclicTrie
#assert_std3 brepNumFieldPrimMod_allFns_wf
#assert_std3 brepNumFieldPrimMod_sigs
#assert_std3 brepNumFieldPrimMod_ok
#assert_std3 brepNumFieldPrimUnit

end LeanQbe.T.Examples.BRep.Proofs

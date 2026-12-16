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

/-! ## 0. Private FrameCalc V2.10b & Nat Micro-Kit -/

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {k : Expr Val Cont rs}
    (v : BitVec 64) (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem bv_ofNat_toNat_58 {n : Nat} (h : n < 2 ^ 58) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem bv_deg_toNat {n : Nat} (h17 : n ≤ 17) :
    (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt h17 (by decide)))]

private theorem bv_cap_toNat {n : Nat} (h2 : 2 ≤ n) (h17 : n ≤ 17) :
    (BitVec.ofNat 64 (n - 1) + (1 : BitVec 64)).toNat = n := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, bv_deg_toNat h17, h1,
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) h2),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h17 (by decide))]

private theorem bv_cap1_toNat {n : Nat} (h2 : 2 ≤ n) (h17 : n ≤ 17) :
    (BitVec.ofNat 64 (n - 1) + (1 : BitVec 64) + (1 : BitVec 64)).toNat = n + 1 := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, bv_cap_toNat h2 h17, h1,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right h17 1) (by decide))]

private theorem cap_ge1 {n : Nat} (h2 : 2 ≤ n) (h17 : n ≤ 17) :
    1 ≤ (BitVec.ofNat 64 (n - 1) + (1 : BitVec 64)).toNat := by
  rw [bv_cap_toNat h2 h17]; exact Nat.le_trans (Nat.le_succ 1) h2

private theorem cap_lt60 {n : Nat} (h2 : 2 ≤ n) (h17 : n ≤ 17) :
    (BitVec.ofNat 64 (n - 1) + (1 : BitVec 64)).toNat < 2 ^ 60 := by
  rw [bv_cap_toNat h2 h17]; exact Nat.lt_of_le_of_lt h17 (by decide)

private theorem cap1_ge1 {n : Nat} (h2 : 2 ≤ n) (h17 : n ≤ 17) :
    1 ≤ (BitVec.ofNat 64 (n - 1) + (1 : BitVec 64) + (1 : BitVec 64)).toNat := by
  rw [bv_cap1_toNat h2 h17]; exact Nat.succ_le_succ (Nat.zero_le _)

private theorem cap1_lt60 {n : Nat} (h2 : 2 ≤ n) (h17 : n ≤ 17) :
    (BitVec.ofNat 64 (n - 1) + (1 : BitVec 64) + (1 : BitVec 64)).toNat < 2 ^ 60 := by
  rw [bv_cap1_toNat h2 h17]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h17 1) (by decide)

private theorem nat_ge_of_sub1_lt {m g : Nat} (h2 : 2 ≤ m) (h : m - 1 < g) : m ≤ g := by
  rw [← Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) h2)]; exact h

private theorem nat_lt_of_le_sub1 {m g : Nat} (h2 : 2 ≤ m) (h : g ≤ m - 1) : g < m :=
  Nat.lt_of_le_of_lt h (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h2) (by decide))

/-! ## 1. Private D5 Cleanup & `ModuleOk` Lifting Helpers -/

private theorem nfp_numFieldPrimAt_mono_sep {st st' : PoolState} {p : BitVec 64} {F : NumFieldRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (NumFieldPrimAt st p F ⋆ R) m) : (NumFieldPrimAt st' p F ⋆ R) m := by
  obtain ⟨Pz, alM, dM, hWf, hU⟩ := nfp_numFieldPrimAt_unpack_minPoly hm
  have hM := nfp_withDom_atCap_mono_sep hExt (fperm% hU :
    (WithDom (FmpqPolyAtCap st p F.minPoly alM) dM ⋆ _) m)
  exact nfp_numFieldPrimAt_repack_minPoly hWf hExt (m := m) (fperm% hM)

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
    (fperm% hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  have h2 := nfp_ctxPtrs_retire_withDom (fperm% h1 :
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆ WithDom P D ⋆ _) m)
  have h3 := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := st) (ar := ar.retire D) (m := m) hLt (fperm% h2)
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
  · intro _ Rp ⟨Kp, hdiv⟩ hm'; fsteps_straight
    have h1 := nfp_ctxPtrs_retire_withDom (fperm% hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpqPolyAtCap st' sPtr S allocS) dS ⋆ _) m')
    have h2 := nfp_withDom_atCap_to_at (fperm% h1 :
      (WithDom (FmpqPolyAtCap st' resPtr Rp allocRes') dRes' ⋆ _) m')
    have h3 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt (fperm% h2 :
      (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m'))
    obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hFinish (m' := m') hStExt hArRetWf hArRetExt
      (R2 := FmpqPolyAt st' resPtr Rp ⋆ FmpqPolyAt st' aPtr A) (fperm% h3)
    obtain ⟨hRwf, hRev⟩ := nfp_xgcd_rem_inv_sound hModNorm hModGe2 hModLe hMod0 hXgcd hdiv
    exact (hQ 1#64 st' arF Rp m' (Or.inr (Or.inl rfl)) hSt'Wf hStExt0' hArFWf hArFExt
      (fun h => absurd h (by decide))).1 rfl hRwf hRev (by fperm hFin)
  · intro _ hm'; fsteps_straight
    have h1 := nfp_ctxPtrs_retire_withDom (fperm% hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpqPolyAtCap st' sPtr S allocS) dS ⋆ _) m')
    have h2 := nfp_withDom_slotCap_to_slot (fperm% h1 :
      (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m')
    have h3 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt (fperm% h2 :
      (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m'))
    obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hFinish (m' := m') hStExt hArRetWf hArRetExt
      (R2 := FmpqPolySlot resPtr ⋆ FmpqPolyAt st' aPtr A) (fperm% h3)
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
  obtain ⟨hALt, hLdALen⟩ := nfp_fmpqPolyAt_load_len (fperm% hm :
    (FmpqPolyAt st aPtr A ⋆ _) m)
  have hALenNat := bv_ofNat_toNat_58 hALt
  unfold Func.wp brep_nfp_d5_inv_body; fsteps_straight
  refine wp_ld hLdALen ?_; fguard => hA0 _hAnz
  · fsteps_straight
    have hAnil : A = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hA0; rwa [hALenNat] at this)
    exact (hQ 3#64 st ar [] m (Or.inr (Or.inr (Or.inr rfl))) hStWf (PoolState.Extends.refl st)
      hArWf (ArenaState.Extends.refl ar) (fun _ => by rw [hAnil]; rfl)).2 (by decide) hm
  · fsteps_straight
    obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hQ1⟩ := nfp_qqbarCtx_unpack_ptrs
      (fperm% hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
    obtain ⟨Pz, allocM, dM, hWf, hQ2⟩ := nfp_numFieldPrimAt_unpack_minPoly
      (fperm% hQ1 : (NumFieldPrimAt st nfPtr F ⋆ _) m)
    obtain ⟨allocRes, dRes, hQ3⟩ := nfp_slot_to_withDom_slotCap
      (fperm% hQ2 : (FmpqPolySlot resPtr ⋆ _) m)
    obtain ⟨allocA, dA, hQ4⟩ := nfp_at_to_withDom_atCap
      (fperm% hQ3 : (FmpqPolyAt st aPtr A ⋆ _) m)
    have hMge2 : 2 ≤ F.minPoly.length := hWf.2.1
    have hMle17 : F.minPoly.length ≤ 17 := hWf.2.2.1
    have hDegNat := bv_deg_toNat hMle17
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
        (by dsimp only [ctxTail] at hm1; fperm hm1)
      have h2 := nfp_numFieldPrimAt_repack_minPoly hWf h1E (m := m1) (fperm% h1)
      have h3 := nfp_withDom_slotCap_to_slot (fperm% h2 :
        (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m1)
      have h4 := nfp_withDom_atCap_to_at (fperm% h3 :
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
    refine wp_ld (loadVal_cell64 (fperm% [ctxTail] hUnp0)) ?_; fsteps_straight
    refine wp_ld (loadVal_cell64 (fperm% hUnp0)) ?_; fsteps_straight
    refine wp_ld (loadVal_cell64 (fperm% hUnp0)) ?_; fsteps_straight
    apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
    refine ⟨ar, _, hArWf, cap_ge1 hMge2 hMle17, cap_lt60 hMge2 hMle17, fperm% hUnp0, ?_⟩
    dsimp only; intro gPtr ar1 m1 hAr1Wf hArExt1 hAlG
    rcases hAlG with ⟨rfl, _, hm1⟩ | ⟨_, hGne, _, hm1⟩
    · fguard; fsteps_straight
      exact hFailOom hStWf (PoolState.Extends.refl st) hAr1Wf hArExt1
        (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; fperm hm1)
    · fguard; fsteps_straight
      apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
      refine ⟨ar1, _, hAr1Wf, cap1_ge1 hMge2 hMle17, cap1_lt60 hMge2 hMle17, fperm% hm1, ?_⟩
      dsimp only; intro sPtr ar2 m2 hAr2Wf hArExt12 hAlS
      have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
      rcases hAlS with ⟨rfl, _, hm2⟩ | ⟨_, hSne, _, hm2⟩
      · fguard; fsteps_straight
        have hRet := nfp_retire_withDom (fperm% hm2 :
          (FlintArenaAt arenaPtr ar2 ⋆ WithDom (FmpqPolySlotCap gPtr _) _ ⋆ _) m2)
        exact hFailOom hStWf (PoolState.Extends.refl st) (ArenaState.Wf.retire hAr2Wf)
          (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 _))
          (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; fperm hRet)
      · fguard; fsteps_straight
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
          fperm hm2
        · dsimp only; intro rcX st3 ar3 alG3 alS3 _ dG3 dS3 _ m3 _ hSt3Wf hStExt3 hAr3Wf hArExt23
            _ _
          have hZ0 : (0 : BitVec 64) = 0#64 := rfl
          have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
          constructor
          · intro _ G S T hXg3 hm3
            unfold FmpqPolyOptAtCap at hm3; simp only [hGne, hSne, hZ0, ↓reduceIte] at hm3
            obtain ⟨hGLt, hLdGLen⟩ := nfp_fmpqPolyAtCap_load_len (fperm% hm3 :
              (WithDom (FmpqPolyAtCap st3 gPtr G alG3) dG3 ⋆ _) m3)
            have hGLenNat := bv_ofNat_toNat_58 hGLt
            have hGmon : qPolyIsMonic G :=
              nfp_gcd_monic_of_right_ne (by rw [← hWf.1.1]; exact hWf.1.2.1) hXg3.1
            fguard; fsteps_straight; refine wp_ld hLdGLen ?_; fsteps_straight
            fguard => hGle1 hGgt1
            · fsteps_straight
              have hGeq1 : G = qPolyOne := by
                have hle : G.length ≤ 1 := hGLenNat ▸ hGle1
                have hpos : 1 ≤ G.length := by
                  cases h : G with
                  | nil => exact absurd h hGmon.2.1
                  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
                exact nfp_monic_len1_eq_one hGmon (Nat.le_antisymm hle hpos)
              rw [hGeq1] at hXg3
              have hRetG := nfp_ctxPtrs_retire_withDom (fperm% hm3 :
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
                    (by dsimp only [ctxTail] at hm'; fperm hm')
                  have h2 := nfp_numFieldPrimAt_repack_minPoly hWf hStTot (m := m')
                    (fperm% h1)
                  exact ⟨ar', hAW', ArenaState.Extends.trans
                    (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.retire ar3 dG3)) hAE',
                    by fperm h2⟩)
                (by dsimp only [ctxTail]; fperm hRetG) hQ
            · fsteps_straight
              have hGge2 : 2 ≤ G.length := hGLenNat ▸ hGgt1
              refine wp_ld hLdGLen ?_; fguard => hGgtDeg hGleDeg
              · fsteps_straight
                have hGgeM : F.minPoly.length ≤ G.length :=
                  nat_ge_of_sub1_lt hMge2 (hDegNat ▸ hGLenNat ▸ hGgtDeg)
                have hA0 : evalNumFieldElem F A = (0 : CReal) :=
                  nfp_gcd_full_eval_zero hWf hXg3.1 hGgeM
                have hR2 := hm3
                fsep_apply [nfp_ctxPtrs_retire_withDom (D := dG3),
                  nfp_ctxPtrs_retire_withDom (D := dS3)] at hR2
                have hQctx := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
                  (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
                  (st := st3) (ar := (ar3.retire dG3).retire dS3) (m := m3) hScrCapLt
                  (fperm% hR2)
                have hNf := nfp_numFieldPrimAt_repack_minPoly hWf hStExt3 (m := m3)
                  (fperm% hQctx)
                have hRes := nfp_withDom_slotCap_to_slot (fperm% hNf :
                  (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m3)
                have hA := nfp_withDom_atCap_to_at (fperm% hRes :
                  (WithDom (FmpqPolyAtCap st3 aPtr A allocA) dA ⋆ _) m3)
                obtain ⟨hRW, hRE⟩ := nfp_retire2_wf_ext (d1 := dG3) (d2 := dS3) hAr3Wf hArExt03
                exact (hQ 3#64 st3 _ [] m3 (Or.inr (Or.inr (Or.inr rfl))) hSt3Wf hStExt3 hRW hRE
                  (fun _ => hA0)).2 (by decide) (by fperm hA)
              · fsteps_straight
                have hGltM : G.length < F.minPoly.length :=
                  nat_lt_of_le_sub1 hMge2 (hDegNat ▸ hGLenNat ▸ hGleDeg)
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
                refine ⟨ar3, _, hAr3Wf, cap_ge1 hMge2 hMle17, cap_lt60 hMge2 hMle17,
                  fperm% hUnp3, ?_⟩
                dsimp only; intro qPtr ar4 m4 hAr4Wf hArExt34 hAlQ
                have hArExt04 := ArenaState.Extends.trans hArExt03 hArExt34
                rcases hAlQ with ⟨rfl, _, hm4⟩ | ⟨_, hQne, _, hm4⟩
                · fguard; fsteps_straight
                  have hR1 := nfp_retire_withDom (fperm% hm4 :
                    (FlintArenaAt arenaPtr ar4 ⋆
                     WithDom (FmpqPolyAtCap st3 gPtr G alG3) dG3 ⋆ _) m4)
                  have hR2 := nfp_retire_withDom (fperm% hR1 :
                    (FlintArenaAt arenaPtr _ ⋆
                     WithDom (FmpqPolyAtCap st3 sPtr S alS3) dS3 ⋆ _) m4)
                  obtain ⟨hRW, hRE⟩ := nfp_retire2_wf_ext (d1 := dG3) (d2 := dS3) hAr4Wf hArExt04
                  exact hFailOom hSt3Wf hStExt3 hRW hRE
                    (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; fperm hR2)
                · fguard; fsteps_straight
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
                    dsimp only [capQ, ctxTail]; fperm hm4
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
                      have hA5 := nfp_withDom_atCap_mono_sep hStExt35 (fperm% hm5 :
                        (WithDom (FmpqPolyAtCap st3 aPtr A allocA) dA ⋆ _) m5)
                      have hS5 := nfp_withDom_atCap_mono_sep hStExt35 (fperm% hA5 :
                        (WithDom (FmpqPolyAtCap st3 sPtr S alS3) dS3 ⋆ _) m5)
                      have hQctx5 := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr)
                        (polyPtr := polyPtr) (arbPtr := arbPtr) (poolPtr := poolPtr)
                        (arenaPtr := arenaPtr) (scrPtr := scrPtr) (st := st5) (ar := ar5)
                        (m := m5) hScrCapLt (fperm% hS5)
                      have hNf5 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt05 (m := m5)
                        (fperm% hQctx5)
                      have hGw5 := nfp_withDom_atCap_to_withDom_at (fperm% hNf5 :
                        (WithDom (FmpqPolyAtCap st5 gPtr G alG3) dG3 ⋆ _) m5)
                      have hQw5 := nfp_withDom_atCap_to_withDom_at (fperm% hGw5 :
                        (WithDom (FmpqPolyAtCap st5 qPtr Qp alQ5) dQ5 ⋆ _) m5)
                      fguard; fsteps_straight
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
                        have hR3 := hm6
                        fsep_apply [nfp_qqbarCtx_retire_withDom (D := dG3),
                          nfp_qqbarCtx_retire_withDom (D := dQ5),
                          nfp_qqbarCtx_retire_withDom (D := dS3)] at hR3
                        have hRes6 := nfp_withDom_slotCap_to_slot (fperm% hR3 :
                          (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m6)
                        have hA6 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt56
                          (fperm% hRes6 :
                            (WithDom (FmpqPolyAtCap st5 aPtr A allocA) dA ⋆ _) m6))
                        obtain ⟨hRW, hRE⟩ :=
                          nfp_retire3_wf_ext (d1 := dG3) (d2 := dQ5) (d3 := dS3) hAr6Wf hArExt06
                        exact (hQ rcOut st6 _ [] m6 hRc hSt6Wf hStExt06 hRW hRE hZero).2
                          hNe1 (by fperm hA6)
                      fguard => hEq1 _hNe1
                      · fsteps_straight
                        exact hRetNonOk 3#64 (Or.inr (Or.inr (Or.inr rfl))) (by decide)
                          (fun _ => nfp_eval_zero_of_dvd hXg3.1.2.2.1 (hD51 hEq1).2)
                      · fguard => _hEq2 _hNe2
                        · fsteps_straight
                          exact hRetNonOk 2#64 (Or.inr (Or.inr (Or.inl rfl))) (by decide)
                            (fun h => absurd h (by decide))
                        · fguard => _hNe0 hEq0
                          · fsteps_straight
                            exact hRetNonOk 0#64 (Or.inl rfl) (by decide)
                              (fun h => absurd h (by decide))
                          · fsteps_straight
                            have hQp0 : evalNumFieldElem F Qp = (0 : CReal) := (hD50 hEq0).2
                            obtain ⟨poly2, arb2, pool2, arena2, hLt2, hQ6⟩ :=
                              nfp_qqbarCtx_unpack_ptrs (fperm% hm6 :
                                (QqbarCtxAt qctxPtr st6 ar6 scrPtr scrCap ⋆ _) m6)
                            obtain ⟨alG6, hG6⟩ := nfp_withDom_at_to_atCap (fperm% hQ6 :
                              (WithDom (FmpqPolyAt st6 gPtr G) dG3 ⋆ _) m6)
                            obtain ⟨alQ6, hQ6'⟩ := nfp_withDom_at_to_atCap (fperm% hG6 :
                              (WithDom (FmpqPolyAt st6 qPtr Qp) dQ5 ⋆ _) m6)
                            have hGsl := nfp_withDom_atCap_to_slotCap (fperm% hQ6' :
                              (WithDom (FmpqPolyAtCap st6 gPtr G alG6) dG3 ⋆ _) m6)
                            have hSsl := nfp_withDom_atCap_to_slotCap (fperm% hGsl :
                              (WithDom (FmpqPolyAtCap st5 sPtr S alS3) dS3 ⋆ _) m6)
                            have hA6 := nfp_withDom_atCap_mono_sep hStExt56
                              (fperm% hSsl :
                                (WithDom (FmpqPolyAtCap st5 aPtr A allocA) dA ⋆ _) m6)
                            refine wp_ld (loadVal_cell64 (fperm% hA6)) ?_; fsteps_straight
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
                              fperm hA6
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
                                have hRetG7 := nfp_ctxPtrs_retire_withDom (fperm% hm7 :
                                  (FlintPolyCtxPtrs poly2 pool2 arena2 st7 ar7 ⋆
                                   WithDom (FmpqPolyAtCap st7 gPtr G2 alG7) dG7 ⋆ _) m7)
                                fguard; fsteps_straight
                                exact nfp_d5_inv_rem_tail_wp Γ hRem (poolPtr := pool2)
                                  (arenaPtr := arena2) (allocMod := alQ6) (dMod := dQ5) (dS := dS7)
                                  hSt7Wf hStExt07 (ArenaState.Wf.retire hAr7Wf)
                                  hLt2 hResNe hQnorm hQge2 (Nat.le_of_lt hQltM) hQp0 hXg7
                                  (R1 := NumFieldPrimAt st6 nfPtr F ⋆ cell64 qctxPtr poly2 ⋆
                                    cell64 (qctxPtr + 8#64) arb2 ⋆ cell64 arb2 pool2 ⋆
                                    cell64 (arb2 + 8#64) scrPtr ⋆
                                    cell64 (arb2 + 16#64) (BitVec.ofNat 64 scrCap) ⋆
                                    region scrPtr scrCap ⋆ R)
                                  (fun {st' ar' m' R2} hE' hAW' hAE' hm' => by
                                    have hSt6' := PoolState.Extends.trans hStExt67 hE'
                                    have hRetQ := nfp_ctxPtrs_retire_withDom (by
                                      fperm hm' :
                                        (FlintPolyCtxPtrs poly2 pool2 arena2 st' ar' ⋆
                                         WithDom (FmpqPolyAtCap st' qPtr Qp alQ6) dQ5 ⋆ _) m')
                                    have hQctx := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr)
                                      (polyPtr := poly2) (arbPtr := arb2) (poolPtr := pool2)
                                      (arenaPtr := arena2) (scrPtr := scrPtr) (st := st')
                                      (ar := ar'.retire dQ5) (m := m') hLt2
                                      (fperm% hRetQ)
                                    have hNf' := nfp_numFieldPrimAt_mono_sep hSt6'
                                      (fperm% hQctx :
                                        (NumFieldPrimAt st6 nfPtr F ⋆ _) m')
                                    exact ⟨ar'.retire dQ5, ArenaState.Wf.retire hAW',
                                      ArenaState.Extends.trans
                                        (ArenaState.Extends.trans hArExt07
                                          (ArenaState.Extends.retire _ _))
                                        (ArenaState.Extends.trans hAE'
                                          (ArenaState.Extends.retire _ _)), by fperm hNf'⟩)
                                  (fperm% hRetG7) hQ
                              · intro _ hm7; fguard; fsteps_straight
                                unfold FmpqPolyOptSlotCap at hm7
                                simp only [hGne, hSne, hZ0, ↓reduceIte] at hm7
                                have hR3 := hm7
                                fsep_apply [nfp_ctxPtrs_retire_withDom (D := dG7),
                                  nfp_ctxPtrs_retire_withDom (D := dS7),
                                  nfp_ctxPtrs_retire_withDom (D := dQ5)] at hR3
                                have hQctx := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr)
                                  (polyPtr := poly2) (arbPtr := arb2) (poolPtr := pool2)
                                  (arenaPtr := arena2) (scrPtr := scrPtr) (st := st7)
                                  (ar := ((ar7.retire dG7).retire dS7).retire dQ5) (m := m7) hLt2
                                  (fperm% hR3)
                                have hNf7 := nfp_numFieldPrimAt_mono_sep hStExt67
                                  (fperm% hQctx : (NumFieldPrimAt st6 nfPtr F ⋆ _) m7)
                                have hRes7 := nfp_withDom_slotCap_to_slot (fperm% hNf7 :
                                  (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m7)
                                have hA7 := nfp_withDom_atCap_to_at (fperm% hRes7 :
                                  (WithDom (FmpqPolyAtCap st7 aPtr A allocA) dA ⋆ _) m7)
                                obtain ⟨hRW, hRE⟩ := nfp_retire3_wf_ext
                                  (d1 := dG7) (d2 := dS7) (d3 := dQ5) hAr7Wf hArExt07
                                exact (hQ 0#64 st7 _ [] m7 (Or.inl rfl) hSt7Wf hStExt07 hRW hRE
                                  (fun h => absurd h (by decide))).2 (by decide) (by fperm hA7)
                    · intro _ hm5; fguard; fsteps_straight
                      unfold FmpqPolyOptSlotCap at hm5; simp only [hQne, hZ0, ↓reduceIte] at hm5
                      have hR3 := hm5
                      fsep_apply [nfp_ctxPtrs_retire_withDom (D := dQ5),
                        nfp_ctxPtrs_retire_withDom (D := dG3),
                        nfp_ctxPtrs_retire_withDom (D := dS3)] at hR3
                      have hA5 := nfp_withDom_atCap_mono_sep hStExt35 (fperm% hR3 :
                        (WithDom (FmpqPolyAtCap st3 aPtr A allocA) dA ⋆ _) m5)
                      obtain ⟨hRW, hRE⟩ :=
                        nfp_retire3_wf_ext (d1 := dQ5) (d2 := dG3) (d3 := dS3) hAr5Wf hArExt05
                      exact hFailOom hSt5Wf hStExt05 hRW hRE
                        (by dsimp only [ctxTail]; fperm hA5)
          · intro _ hm3; fguard; fsteps_straight
            unfold FmpqPolyOptSlotCap at hm3; simp only [hGne, hSne, hZ0, ↓reduceIte] at hm3
            have hR2 := hm3
            fsep_apply [nfp_ctxPtrs_retire_withDom (D := dG3),
              nfp_ctxPtrs_retire_withDom (D := dS3)] at hR2
            obtain ⟨hRW, hRE⟩ := nfp_retire2_wf_ext (d1 := dG3) (d2 := dS3) hAr3Wf hArExt03
            exact hFailOom hSt3Wf hStExt3 hRW hRE
              (by dsimp only [ctxTail]; fperm hR2)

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
  obtain ⟨hALt, hLdALen⟩ := nfp_fmpqPolyAt_load_len (fperm% hm :
    (FmpqPolyAt st aPtr A ⋆ _) m)
  unfold Func.wp brep_nfp_d5_sgn_body; fsteps_straight
  refine wp_ld hLdALen ?_; fguard => _hALe1 _hAGt1
  · fsteps_straight
    apply wp_call_of_spec; apply hEvalSgn; dsimp only [vals, Arg.val]
    exact ⟨st, ar, scrPtr, scrCap, F, A, oldSgn, R, hStWf, hArWf, hScrPos, hScrFit, hAnorm, hm, hQ⟩
  · fsteps_straight
    obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hQ1⟩ := nfp_qqbarCtx_unpack_ptrs
      (fperm% hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
    obtain ⟨Pz, allocM, dM, hWf, hQ2⟩ := nfp_numFieldPrimAt_unpack_minPoly
      (fperm% hQ1 : (NumFieldPrimAt st nfPtr F ⋆ _) m)
    obtain ⟨allocA, dA, hQ3⟩ := nfp_at_to_withDom_atCap
      (fperm% hQ2 : (FmpqPolyAt st aPtr A ⋆ _) m)
    have hMge2 : 2 ≤ F.minPoly.length := hWf.2.1
    have hMle17 : F.minPoly.length ≤ 17 := hWf.2.2.1
    have hDegNat := bv_deg_toNat hMle17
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
        (by dsimp only [ctxTail] at hm1; fperm hm1)
      have h2 := nfp_numFieldPrimAt_repack_minPoly hWf h1E (m := m1) (fperm% h1)
      have h3 := nfp_withDom_atCap_to_at (fperm% h2 :
        (WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆ _) m1)
      fperm h3
    refine wp_ld (loadVal_cell64 (fperm% [ctxTail] hUnp0)) ?_; fsteps_straight
    refine wp_ld (loadVal_cell64 (fperm% hUnp0)) ?_; fsteps_straight
    refine wp_ld (loadVal_cell64 (fperm% hUnp0)) ?_; fsteps_straight
    apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
    refine ⟨ar, _, hArWf, cap_ge1 hMge2 hMle17, cap_lt60 hMge2 hMle17, fperm% hUnp0, ?_⟩
    dsimp only; intro gPtr ar1 m1 hAr1Wf hArExt1 hAlG
    rcases hAlG with ⟨rfl, _, hm1⟩ | ⟨_, hGne, _, hm1⟩
    · fguard; fsteps_straight
      exact hQ 0#64 oldSgn st ar1 m1 (Or.inl rfl) hStWf
        (PoolState.Extends.refl st) hAr1Wf hArExt1 (fun h => absurd h (by decide))
        (hRepackCtx (PoolState.Extends.refl st)
          (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; fperm hm1))
    · fguard; fsteps_straight
      let capG := (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64)).toNat
      apply wp_call_of_spec; apply hXgcd; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, arenaPtr, st, ar1, A, F.minPoly, capG, 0, 0, allocA, allocM,
        inRange gPtr (32 + 8 * capG), (fun _ => False), (fun _ => False), dA, dM,
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
        cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R, hStWf, hAr1Wf, ?_, ?_⟩
      · have hZ0 : (0 : BitVec 64) = 0#64 := rfl
        unfold FmpqPolyOptSlotCap FlintPolyCtxPtrs; simp only [hGne, hZ0, ↓reduceIte]
        dsimp only [capG, ctxTail]; fperm hm1
      · dsimp only; intro rcX st2 ar2 alG2 _ _ dG2 _ _ m2 _ hSt2Wf hStExt2 hAr2Wf hArExt12 _ _
        have hZ0 : (0 : BitVec 64) = 0#64 := rfl
        have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
        constructor
        · intro _ G S T hXg2 hm2
          unfold FmpqPolyOptAtCap at hm2; simp only [hGne, hZ0, ↓reduceIte] at hm2
          obtain ⟨hGLt, hLdGLen⟩ := nfp_fmpqPolyAtCap_load_len (fperm% hm2 :
            (WithDom (FmpqPolyAtCap st2 gPtr G alG2) dG2 ⋆ _) m2)
          have hGLenNat := bv_ofNat_toNat_58 hGLt
          have hGmon : qPolyIsMonic G :=
            nfp_gcd_monic_of_right_ne (by rw [← hWf.1.1]; exact hWf.1.2.1) hXg2.1
          fguard; fsteps_straight; refine wp_ld hLdGLen ?_; fsteps_straight
          fguard => hGgtDeg hGleDeg
          · fsteps_straight
            have hGgeM : F.minPoly.length ≤ G.length :=
              nat_ge_of_sub1_lt hMge2 (hDegNat ▸ hGLenNat ▸ hGgtDeg)
            have hA0 : evalNumFieldElem F A = (0 : CReal) :=
              nfp_gcd_full_eval_zero hWf hXg2.1 hGgeM
            have hRet := nfp_ctxPtrs_retire_withDom (fperm% hm2 :
              (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar2 ⋆
               WithDom (FmpqPolyAtCap st2 gPtr G alG2) dG2 ⋆ _) m2)
            have hPack := hRepackCtx (m1 := m2) hStExt2
              (by dsimp only [ctxTail]; fperm hRet)
            obtain ⟨hstSgn, hmSgn⟩ := store_cell64 0#64
              (fperm% hPack : (cell64 sgnPtr oldSgn ⋆ _) m2)
            refine wp_st 0#64 hstSgn ?_; fsteps_straight
            exact hQ 1#64 0#64 st2 (ar2.retire dG2) _ (Or.inr (Or.inl rfl)) hSt2Wf
              hStExt2 (ArenaState.Wf.retire hAr2Wf)
              (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dG2))
              (fun _ => nf_sgn_tri_zero hA0) (fperm% hmSgn)
          · fsteps_straight
            have hGltM : G.length < F.minPoly.length :=
              nat_lt_of_le_sub1 hMge2 (hDegNat ▸ hGLenNat ▸ hGleDeg)
            refine wp_ld hLdGLen ?_; fguard => _hGle1 hGgt1
            · fsteps_straight
              have hRet := nfp_ctxPtrs_retire_withDom (fperm% hm2 :
                (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar2 ⋆
                 WithDom (FmpqPolyAtCap st2 gPtr G alG2) dG2 ⋆ _) m2)
              have hPack := hRepackCtx (m1 := m2) hStExt2
                (by dsimp only [ctxTail]; fperm hRet)
              apply wp_call_of_spec; apply hEvalSgn; dsimp only [vals, Arg.val]
              exact ⟨st2, ar2.retire dG2, scrPtr, scrCap, F, A, oldSgn, R, hSt2Wf,
                ArenaState.Wf.retire hAr2Wf, hScrPos, hScrFit, hAnorm, hPack,
                fun rc sgn st' ar' m' hRc hSt'Wf hStE' hAr'Wf hArE' hSgn hm' =>
                  hQ rc sgn st' ar' m' hRc hSt'Wf (PoolState.Extends.trans hStExt2 hStE') hAr'Wf
                    (ArenaState.Extends.trans hArExt02
                      (ArenaState.Extends.trans (ArenaState.Extends.retire ar2 dG2) hArE'))
                    hSgn hm'⟩
            · fsteps_straight
              have hGge2 : 2 ≤ G.length := hGLenNat ▸ hGgt1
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
              refine ⟨ar2, _, hAr2Wf, cap_ge1 hMge2 hMle17, cap_lt60 hMge2 hMle17,
                fperm% hUnp2, ?_⟩
              dsimp only; intro qPtr ar3 m3 hAr3Wf hArExt23 hAlQ
              have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
              rcases hAlQ with ⟨rfl, _, hm3⟩ | ⟨_, hQne, _, hm3⟩
              · fguard; fsteps_straight
                have hRet := nfp_retire_withDom (fperm% hm3 :
                  (FlintArenaAt arenaPtr ar3 ⋆
                   WithDom (FmpqPolyAtCap st2 gPtr G alG2) dG2 ⋆ _) m3)
                exact hQ 0#64 oldSgn st2 (ar3.retire dG2) m3 (Or.inl rfl) hSt2Wf hStExt2
                  (ArenaState.Wf.retire hAr3Wf)
                  (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.retire ar3 dG2))
                  (fun h => absurd h (by decide))
                  (hRepackCtx (m1 := m3) hStExt2
                    (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; fperm hRet))
              · fguard; fsteps_straight
                let capQ := (BitVec.ofNat 64 (F.minPoly.length - 1) + (1 : BitVec 64)).toNat
                apply wp_call_of_spec; apply hDivrem; dsimp only [vals, Arg.val]
                refine ⟨poolPtr, arenaPtr, st2, ar3, F.minPoly, G, capQ, 0, allocM, alG2,
                  inRange qPtr (32 + 8 * capQ), (fun _ => False), dM, dG2,
                  WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
                  QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
                  cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
                  cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R, hSt2Wf, hAr3Wf, ?_, ?_⟩
                · unfold FmpqPolyOptSlotCap FlintPolyCtxPtrs
                  simp only [hQne, hZ0, ↓reduceIte]; dsimp only [capQ, ctxTail]; fperm hm3
                · dsimp only; intro rcD st4 ar4 alQ4 _ dQ4 _ m4 _ hSt4Wf hStExt24 hAr4Wf hArExt34
                    _ _
                  have hStExt04 := PoolState.Extends.trans hStExt2 hStExt24
                  have hArExt04 := ArenaState.Extends.trans hArExt03 hArExt34
                  constructor
                  · intro _ Qp Rp hDiv4 hm4
                    unfold FmpqPolyOptAtCap at hm4; simp only [hQne, hZ0, ↓reduceIte] at hm4
                    obtain ⟨_, hMmulEq⟩ := nfp_d5_cofactor_exact hWf.1.1 hGmon.1
                      hXg2.1.2.2.2.1 hDiv4
                    have hA4 := nfp_withDom_atCap_mono_sep hStExt24 (fperm% hm4 :
                      (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m4)
                    have hQctx4 := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr)
                      (polyPtr := polyPtr) (arbPtr := arbPtr) (poolPtr := poolPtr)
                      (arenaPtr := arenaPtr) (scrPtr := scrPtr) (st := st4) (ar := ar4)
                      (m := m4) hScrCapLt (fperm% hA4)
                    have hNf4 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt04 (m := m4)
                      (fperm% hQctx4)
                    have hGw4 := nfp_withDom_atCap_to_withDom_at (fperm% hNf4 :
                      (WithDom (FmpqPolyAtCap st4 gPtr G alG2) dG2 ⋆ _) m4)
                    have hQw4 := nfp_withDom_atCap_to_withDom_at (fperm% hGw4 :
                      (WithDom (FmpqPolyAtCap st4 qPtr Qp alQ4) dQ4 ⋆ _) m4)
                    fguard; fsteps_straight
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
                      have hR2 := hm5
                      fsep_apply [nfp_qqbarCtx_retire_withDom (D := dG2),
                        nfp_qqbarCtx_retire_withDom (D := dQ4)] at hR2
                      have hA5 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt45
                        (fperm% hR2 :
                          (WithDom (FmpqPolyAtCap st4 aPtr A allocA) dA ⋆ _) m5))
                      fperm hA5
                    let arRet5 := (ar5.retire dG2).retire dQ4
                    have hArRet5Wf : arRet5.Wf := ArenaState.Wf.retire (ArenaState.Wf.retire hAr5Wf)
                    have hArRet5Ext : ar.Extends arRet5 := ArenaState.Extends.trans hArExt05
                      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                        (ArenaState.Extends.retire _ _))
                    fguard => hEq1 _hNe1
                    · fsteps_straight
                      have hA0 : evalNumFieldElem F A = (0 : CReal) :=
                        nfp_eval_zero_of_dvd hXg2.1.2.2.1 (hD51 hEq1).2
                      obtain ⟨hstSgn, hmSgn⟩ := store_cell64 0#64
                        (fperm% hRetGQ : (cell64 sgnPtr oldSgn ⋆ _) m5)
                      refine wp_st 0#64 hstSgn ?_; fsteps_straight
                      exact hQ 1#64 0#64 st5 arRet5 _ (Or.inr (Or.inl rfl)) hSt5Wf
                        hStExt05 hArRet5Wf hArRet5Ext (fun _ => nf_sgn_tri_zero hA0)
                        (fperm% hmSgn)
                    · fguard => _hEq2 _hNe2
                      · fsteps_straight
                        exact hQ 2#64 oldSgn st5 arRet5 m5 (Or.inr (Or.inr rfl)) hSt5Wf hStExt05
                          hArRet5Wf hArRet5Ext (fun h => absurd h (by decide)) hRetGQ
                      · fguard => _hNe0 _hEq0
                        · fsteps_straight
                          exact hQ 0#64 oldSgn st5 arRet5 m5 (Or.inl rfl) hSt5Wf hStExt05
                            hArRet5Wf hArRet5Ext (fun h => absurd h (by decide)) hRetGQ
                        · fsteps_straight
                          apply wp_call_of_spec; apply hEvalSgn; dsimp only [vals, Arg.val]
                          exact ⟨st5, arRet5, scrPtr, scrCap, F, A, oldSgn, R, hSt5Wf, hArRet5Wf,
                            hScrPos, hScrFit, hAnorm, hRetGQ,
                            fun rc sgn st' ar' m' hRc hSt'Wf hStE' hAr'Wf hArE' hSgn hm' =>
                              hQ rc sgn st' ar' m' hRc hSt'Wf
                                (PoolState.Extends.trans hStExt05 hStE') hAr'Wf
                                (ArenaState.Extends.trans hArRet5Ext hArE') hSgn hm'⟩
                  · intro _ hm4; fguard; fsteps_straight
                    unfold FmpqPolyOptSlotCap at hm4; simp only [hQne, hZ0, ↓reduceIte] at hm4
                    have hR2 := hm4
                    fsep_apply [nfp_ctxPtrs_retire_withDom (D := dQ4),
                      nfp_ctxPtrs_retire_withDom (D := dG2)] at hR2
                    have hA4 := nfp_withDom_atCap_mono_sep hStExt24 (fperm% hR2 :
                      (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m4)
                    obtain ⟨hRW, hRE⟩ := nfp_retire2_wf_ext (d1 := dQ4) (d2 := dG2) hAr4Wf hArExt04
                    exact hQ 0#64 oldSgn st4 _ m4 (Or.inl rfl) hSt4Wf hStExt04 hRW hRE
                      (fun h => absurd h (by decide))
                      (hRepackCtx (m1 := m4) hStExt04
                        (by dsimp only [ctxTail]; fperm hA4))
        · intro _ hm2; fguard; fsteps_straight
          unfold FmpqPolyOptSlotCap at hm2; simp only [hGne, hZ0, ↓reduceIte] at hm2
          have hR1 := nfp_ctxPtrs_retire_withDom (fperm% hm2 :
            (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar2 ⋆
             WithDom (FmpqPolySlotCap gPtr alG2) dG2 ⋆ _) m2)
          exact hQ 0#64 oldSgn st2 (ar2.retire dG2) m2 (Or.inl rfl) hSt2Wf hStExt2
            (ArenaState.Wf.retire hAr2Wf)
            (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dG2))
            (fun h => absurd h (by decide))
            (hRepackCtx (m1 := m2) hStExt2 (by dsimp only [ctxTail]; fperm hR1))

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

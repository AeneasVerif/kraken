/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyModule
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerBuchbergerMath
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerExp
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerScale
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerComb
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerCert
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerLift
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerNullst
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerSPoly
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerDivremQ
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerBuchberger
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for FLINT Multivariate Gröbner Bases
(`Flint/Proofs/GroebnerModule.lean`)

Assembles all `11` multivariate Gröbner / Nullstellensatz / Buchberger C0 FrameCalc WP proofs
together with `bigNumOomSegCert` (`40` fns) and `flintFmpzMpolySegCert` (`43` fns) into:
* `flintGroebnerSegCert`: reusable `Γ`-parametric segment certificate for all `11` Gröbner C0 fns
* `flintGroebnerMod_ok : ModuleOk flintGroebnerModEnv flintGroebnerMod` (`94` functions, `0`
  externs, `0` exits, strictly acyclic, `<= std3`, `0` `sorry`)
* `flintGroebnerUnit : QbeUnit` & `@[interp_realization] flintGroebnerInterpReal`
* End-to-end closed-module complex-zero headlines `flintGroebner_ideal_mem_sound` and
  `flintGroebner_nullstellensatz_sound`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec

@[expose] public section

/-- Complete closed `94`-row specification table for `flintGroebnerMod`. -/
def flintGroebnerModSpecs : List SpecEntry :=
  bigNumOomSpecs ++ flintFmpzMpolyFullSpecs ++ flintGroebnerFullSpecs

/-- Closed `94`-function specification environment for `flintGroebnerMod`. -/
abbrev flintGroebnerModEnv : Env := Env.ofTable flintGroebnerModSpecs

end

private theorem has_gb_at {Γ : Env} (h : Γ.Sat flintGroebnerFullSpecs) (i : Nat)
    {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : flintGroebnerFullSpecs[i]? = some ⟨nm, as, rs, S, false⟩) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? hi) rfl

public section

theorem flintGroebner_allFns_wf : AllFns Fn.Wf flintGroebner_fns := by
  simp only [AllFns, flintGroebner_fns]
  exact ⟨mpoly_exp_lcm_wf, mpoly_exp_disjoint_wf, fmpz_mpoly_scalar_mul_fmpz_wf,
    gb_linear_comb_wf, gb_check_ideal_mem_wf, fmpz_mpoly_lift_var_wf, gb_build_rabinowitsch_wf,
    gb_check_nullstellensatz_wf, fmpz_mpoly_spoly_wf, fmpz_mpoly_divrem_ideal_q_wf,
    fmpz_mpoly_buchberger_wf, trivial⟩

theorem flintGroebnerMod_allFns_wf : AllFns Fn.Wf flintGroebnerMod.fns :=
  AllFns.append flintFmpzMpolyMod_allFns_wf flintGroebner_allFns_wf

theorem flintGroebnerFullSpecs_sigs :
    flintGroebnerFullSpecs.map SpecEntry.sig = flintGroebner_fns.map Fn.sig := rfl

theorem flintGroebnerMod_sigs :
    flintGroebnerModSpecs.map SpecEntry.sig = flintGroebnerMod.fns.map Fn.sig := by
  simp only [flintGroebnerModSpecs, flintGroebnerMod, List.map_append]
  rw [← List.map_append, flintFmpzMpolyMod_sigs, flintGroebnerFullSpecs_sigs]

theorem flintGroebnerMod_checkAcyclicTrie : flintGroebnerMod.checkAcyclicTrie = true := by
  decide +kernel

/-- Reusable `Γ`-parametric segment certificate for all `11` FLINT Gröbner / Nullstellensatz /
Buchberger C0 functions over `bigNumOomSpecs ++ flintFmpzMpolyFullSpecs`. -/
theorem flintGroebnerSegCert :
    SegCert (bigNumOomSpecs ++ flintFmpzMpolyFullSpecs) flintGroebner_fns
      flintGroebnerFullSpecs := by
  intro Γ hDeps hOwn
  have hBn : Γ.Sat bigNumOomSpecs := hDeps.left
  have hMp : Γ.Sat flintFmpzMpolyFullSpecs := hDeps.right
  have hBi := sat_biSpecs_of_bigNumSpecs (sat_bigNumSpecs_of_oom hBn)
  -- BigNum dependencies
  have hIsNeg := has_bi_is_neg hBi
  have hCmp := has_bi_cmp hBi
  have hNegOom := has_bi_neg_oom hBn
  have hMulOom := has_bi_mul_oom hBn
  -- FmpzMpoly dependencies
  have hAlloc := has_fmpz_mpoly_arena_alloc hMp
  have hExpCopy := has_mpoly_exp_copy_full hMp
  have hExpZero := has_mpoly_exp_zero hMp
  have hExpDiv := has_mpoly_exp_divides hMp
  have hExpSub := has_mpoly_exp_sub hMp
  have hFit := has_fmpz_mpoly_fit_length hMp
  have hPush := has_fmpz_mpoly_push_term hMp
  have hOne := has_fmpz_mpoly_one hMp
  have hSet := has_fmpz_mpoly_set hMp
  have hEq := has_fmpz_mpoly_equal_full hMp
  have hAddCap := has_fmpz_mpoly_add_cap hMp
  have hSubCap := has_fmpz_mpoly_sub_cap hMp
  have hMulCap := has_fmpz_mpoly_mul_cap hMp
  have hMulTerm := has_fmpz_mpoly_mul_term hMp
  have hPrim := has_fmpz_mpoly_primitive_part_inplace hMp
  -- Internal Groebner dependencies
  have hLcm : Γ.Has "mpoly_exp_lcm" mpolyExpLcmSpec := has_gb_at hOwn 0 rfl
  have hDisj : Γ.Has "mpoly_exp_disjoint" mpolyExpDisjointSpec := has_gb_at hOwn 1 rfl
  have hScale : Γ.Has "fmpz_mpoly_scalar_mul_fmpz" fmpzMpolyScalarMulSpec := has_gb_at hOwn 2 rfl
  have hComb : Γ.Has "gb_linear_comb" gbLinearCombSpec := has_gb_at hOwn 3 rfl
  have hCheckMem : Γ.Has "gb_check_ideal_mem" gbCheckIdealMemSpec := has_gb_at hOwn 4 rfl
  have hLift : Γ.Has "fmpz_mpoly_lift_var" fmpzMpolyLiftVarSpec := has_gb_at hOwn 5 rfl
  have hRab : Γ.Has "gb_build_rabinowitsch" gbBuildRabinowitschSpec := has_gb_at hOwn 6 rfl
  have hSPoly : Γ.Has "fmpz_mpoly_spoly" fmpzMpolySPolySpec := has_gb_at hOwn 8 rfl
  have hDivQ : Γ.Has "fmpz_mpoly_divrem_ideal_q" fmpzMpolyDivremIdealQSpec := has_gb_at hOwn 9 rfl
  simp only [TableImpl, flintGroebner_fns, flintGroebnerFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, mpoly_exp_lcm_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mpoly_exp_disjoint_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_scalar_mul_fmpz_wp Γ hAlloc hExpZero hMulTerm hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, gb_linear_comb_wp Γ hAlloc hMulCap hAddCap hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, gb_check_ideal_mem_wp Γ hCmp hAlloc hScale hComb hEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_lift_var_wp Γ hFit hExpCopy⟩,
    ⟨⟨rfl, rfl, rfl⟩, gb_build_rabinowitsch_wp Γ hAlloc hLift hExpZero hMulTerm hOne hSubCap⟩,
    ⟨⟨rfl, rfl, rfl⟩, gb_check_nullstellensatz_wp Γ hCmp hAlloc hRab hLift hOne hCheckMem⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_spoly_wp Γ hSet hAlloc hLcm hExpSub hMulTerm hSubCap⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_divrem_ideal_q_wp Γ hIsNeg hCmp hNegOom hMulOom hAlloc hExpCopy
      hExpDiv hExpSub hPush hSet hMulTerm hSubCap hScale⟩,
    ⟨⟨rfl, rfl, rfl⟩, fmpz_mpoly_buchberger_wp Γ hSet hPrim hAlloc hDisj hSPoly hDivQ⟩,
    trivial⟩

/-- Unconditional closed `94`-function `ModuleOk` for FLINT multivariate Gröbner bases (`40`
`BigNum` + `43` `FmpzMpoly` + `11` `Groebner`; `0` externs, `0` exits, strictly acyclic,
`<= std3`, `0` `sorry`). -/
theorem flintGroebnerMod_ok : ModuleOk flintGroebnerModEnv flintGroebnerMod := by
  refine ModuleOk.ofCanonicalTrie flintGroebnerMod_checkAcyclicTrie flintGroebnerMod_allFns_wf
    (names_eq_of_sigs_eq flintGroebnerMod_sigs) (fun Γ hSat => ?_)
  have hBnMp : Γ.Sat (bigNumOomSpecs ++ flintFmpzMpolyFullSpecs) := hSat.left
  have hGb : Γ.Sat flintGroebnerFullSpecs := hSat.right
  have hBn : Γ.Sat bigNumOomSpecs := hBnMp.left
  have hMp : Γ.Sat flintFmpzMpolyFullSpecs := hBnMp.right
  have h1 := TableImpl.append_sigs (bigNumOomSegCert Γ (Env.Sat.nil Γ) hBn) bigNumOomSpecs_sigs
    (flintFmpzMpolySegCert Γ hBn hMp)
  have h2 := TableImpl.append_sigs h1 flintFmpzMpolyMod_sigs (flintGroebnerSegCert Γ hBnMp hGb)
  simpa only [flintGroebnerMod, flintFmpzMpolyMod, flintGroebnerModSpecs, List.append_assoc]
    using h2

/-- Unconditional verified arch-free `QbeUnit` for FLINT multivariate Gröbner bases (`94` fns). -/
@[expose] def flintGroebnerUnit : QbeUnit :=
  ⟨flintGroebnerMod, flintGroebnerModEnv, flintGroebnerMod_ok⟩

/-- Registered verified interpreter realization for `flintGroebnerUnit`. -/
@[interp_realization]
public noncomputable def flintGroebnerInterpReal : InterpRealization flintGroebnerUnit :=
  InterpRealization.ofUnit flintGroebnerUnit rfl

private theorem flintGroebnerModEnv_sat : flintGroebnerModEnv.Sat flintGroebnerModSpecs := by
  have hndM : (flintGroebnerMod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp flintGroebnerMod_ok.nodup).1
  have hndS : (flintGroebnerModSpecs.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq flintGroebnerMod_sigs]; exact hndM
  exact Env.Sat.ofTable_self hndS

private theorem flintGroebner_wp_of_has {fn : Fn} {S : Spec fn.as fn.rs}
    (hMem : fn ∈ flintGroebnerMod.fns) (hHas : flintGroebnerModEnv.Has fn.name S) :
    ∀ xs m Q X, S xs m Q X → Func.wp flintGroebnerModEnv fn.body xs m Q X := by
  obtain ⟨pre, post, hSplit⟩ := List.append_of_mem hMem
  have ⟨_, _, hwp⟩ := flintGroebnerMod_ok.fnsOk pre fn post hSplit
  intro xs m Q X hS
  exact hwp xs m Q X (hHas xs m Q X hS)

private theorem fmpzMpolyArrayAt_canon {st : PoolState} {p : BitVec 64} {Gs : List FmpzMpoly}
    {m : Mem 64} (h : FmpzMpolyArrayAt st p Gs m) : ∀ g ∈ Gs, mpolyIsCanonical g := by
  induction Gs generalizing p m with
  | nil => intro _ hg; cases hg
  | cons g gs ih =>
    obtain ⟨m1, m2, _, _, h1, h2⟩ := sep_iff.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · obtain ⟨_, _, _, _, _, hCan, _⟩ := h1; exact hCan
    · exact ih h2 x hxs

/-- End-to-end closed-module soundness of `gb_check_ideal_mem` (`94` fns, `0` externs, `<= std3`):
returning `rc = 1` certifies exact ideal membership `InIdealQ Gs F` and complex vanishing
`evalMpolyC F v = (0, 0)` on every common complex zero `v` of `Gs`. -/
theorem flintGroebner_ideal_mem_sound
    {ctxPtr fPtr gensPtr qsPtr ngens scaleH : BitVec 64} {st : PoolState} {ar : ArenaState}
    {F : FmpzMpoly} {Gs Qs : List FmpzMpoly} {d : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hnv56 : F.nvars < 2 ^ 56)
    (hGsLen : Gs.length = ngens.toNat) (hQsLen : Qs.length = ngens.toNat)
    (hGsNv : ∀ g ∈ Gs, g.nvars = F.nvars) (hQsNv : ∀ q ∈ Qs, q.nvars = F.nvars)
    (hSc : BigInt.Denotes st scaleH d)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyAt st fPtr F ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr Qs ⋆ R) m) :
    Func.wp flintGroebnerModEnv gb_check_ideal_mem.body
      (ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        (r.1 = 1#64 → InIdealQ Gs F ∧
          ∀ v : Nat → CComplex, (∀ g ∈ Gs, evalMpolyC g v = (0, 0)) →
            evalMpolyC F v = (0, 0)) ∧
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' fPtr F ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆ FmpzMpolyArrayAt st' qsPtr Qs ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hMem : gb_check_ideal_mem ∈ flintGroebnerMod.fns := by
    simp [flintGroebnerMod, flintGroebner_fns]
  have hHas : flintGroebnerModEnv.Has "gb_check_ideal_mem" gbCheckIdealMemSpec :=
    has_gb_at flintGroebnerModEnv_sat.right 4 rfl
  refine flintGroebner_wp_of_has hMem hHas _ m _ _
    ⟨st, ar, F, Gs, Qs, d, R, hst, har, hnv56, hGsLen, hQsLen, hGsNv, hQsNv, hSc, hm, ?_⟩
  intro rc st' ar' m' hrc hst' hExtSt har' hExtAr hCert hm'
  have hCanGs : ∀ g ∈ Gs, mpolyIsCanonical g := by
    obtain ⟨_, _, _, _, hGs, _⟩ := sep_iff.mp
      (by framecalc using hm' : (FmpzMpolyArrayAt st' gensPtr Gs ⋆ _) m')
    exact fmpzMpolyArrayAt_canon hGs
  refine ⟨st', ar', hrc, hst', hExtSt, har', hExtAr, fun h1 => ?_, hm'⟩
  have hSnd := idealMemCert_sound Gs F ⟨d, Qs⟩ (hCert h1)
  exact ⟨hSnd.1, fun v hv => hSnd.2 v (fun g hg => ⟨hGsNv g hg, hCanGs g hg, hv g hg⟩)⟩

/-- End-to-end closed-module soundness of `gb_check_nullstellensatz` (`94` fns, `0` externs,
`<= std3`): returning `rc = 1` certifies exact Hilbert Nullstellensatz radical membership and
complex vanishing `evalMpolyC F v = (0, 0)` on every common complex zero `v` of `Gs`. -/
theorem flintGroebner_nullstellensatz_sound
    {ctxPtr fPtr gensPtr qsPtr ngens scaleH : BitVec 64} {st : PoolState} {ar : ArenaState}
    {F qRab : FmpzMpoly} {Gs Qs : List FmpzMpoly} {d : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hnv56 : F.nvars + 1 < 2 ^ 56)
    (hGsLen : Gs.length = ngens.toNat) (hQsLen : Qs.length = ngens.toNat)
    (hng56 : ngens.toNat + 1 < 2 ^ 56) (hGsNv : ∀ g ∈ Gs, g.nvars = F.nvars)
    (hqRabNv : qRab.nvars = F.nvars + 1) (hQsNv : ∀ q ∈ Qs, q.nvars = F.nvars + 1)
    (hSc : BigInt.Denotes st scaleH d)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyAt st fPtr F ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr (qRab :: Qs) ⋆ R) m) :
    Func.wp flintGroebnerModEnv gb_check_nullstellensatz.body
      (ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        (r.1 = 1#64 → NullstellensatzCert.Valid Gs F ⟨d, qRab, Qs⟩ ∧
          ∀ v : Nat → CComplex, (∀ g ∈ Gs, evalMpolyC g v = (0, 0)) →
            evalMpolyC F v = (0, 0)) ∧
        (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' fPtr F ⋆
         FmpzMpolyArrayAt st' gensPtr Gs ⋆ FmpzMpolyArrayAt st' qsPtr (qRab :: Qs) ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hMem : gb_check_nullstellensatz ∈ flintGroebnerMod.fns := by
    simp [flintGroebnerMod, flintGroebner_fns]
  have hHas : flintGroebnerModEnv.Has "gb_check_nullstellensatz" gbCheckNullstellensatzSpec :=
    has_gb_at flintGroebnerModEnv_sat.right 7 rfl
  refine flintGroebner_wp_of_has hMem hHas _ m _ _
    ⟨st, ar, F, qRab, Gs, Qs, d, R, hst, har, hnv56, hGsLen, hQsLen, hng56, hGsNv, hqRabNv,
      hQsNv, hSc, hm, ?_⟩
  intro rc st' ar' m' hrc hst' hExtSt har' hExtAr hCert hm'
  have hCanF : mpolyIsCanonical F := by
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, hCan, _⟩, _⟩ := sep_iff.mp
      (by framecalc using hm' : (FmpzMpolyAt st' fPtr F ⋆ _) m')
    exact hCan
  have hCanGs : ∀ g ∈ Gs, mpolyIsCanonical g := by
    obtain ⟨_, _, _, _, hGs, _⟩ := sep_iff.mp
      (by framecalc using hm' : (FmpzMpolyArrayAt st' gensPtr Gs ⋆ _) m')
    exact fmpzMpolyArrayAt_canon hGs
  refine ⟨st', ar', hrc, hst', hExtSt, har', hExtAr, fun h1 => ?_, hm'⟩
  have hV := hCert h1
  exact ⟨hV, fun v hv =>
    nullstellensatzCert_sound Gs F ⟨d, qRab, Qs⟩ hCanF hV v
      (fun g hg => ⟨hGsNv g hg, hCanGs g hg, hv g hg⟩)⟩

/-- End-to-end closed-module soundness of `fmpz_mpoly_divrem_ideal_q` (`94` fns, `0` externs,
`<= std3`): returning `rc = 1` certifies exact non-monic cofactor pseudo-division
`d · F = ∑ q_i · g_i + Rem` (`d > 0`), leading-monomial bound `lm(q_i · g_i) ≤ lm(F)` on every
summand, and complex zero-locus equivalence `F(v) = 0 ↔ Rem(v) = 0` on `V(Gs)`. -/
theorem flintGroebner_divrem_ideal_q_sound
    {ctxPtr scPtr rPtr fPtr gensPtr ngens : BitVec 64} {st : PoolState} {ar : ArenaState}
    {F : FmpzMpoly} {Gs : List FmpzMpoly} {wSc : BitVec 64} {dRem : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hnv56 : F.nvars < 2 ^ 56)
    (hGsLen : Gs.length = ngens.toNat) (hGsNv : ∀ g ∈ Gs, g.nvars = F.nvars)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ Spec.optCell64 scPtr wSc ⋆
      WithDom (FmpzMpolySlot rPtr) dRem ⋆ FmpzMpolyAt st fPtr F ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m) :
    Func.wp flintGroebnerModEnv fmpz_mpoly_divrem_ideal_q.body
      (ctxPtr, scPtr, rPtr, fPtr, gensPtr, ngens, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (d : Int) (Rem : FmpzMpoly)
        (dRem' : BitVec 64 → Prop),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        (r.1 = 1#64 →
          (∃ Qs : List FmpzMpoly, mpolyDivremIdealQSpec d Qs Rem F Gs ∧
            (∀ ltf, F.terms.head? = some ltf →
              ∀ p ∈ Qs.zip Gs, mpolyLeadLe ltf.exp (mpolyMul p.1 p.2))) ∧
          (∀ v : Nat → CComplex, (∀ g ∈ Gs, evalMpolyC g v = (0, 0)) →
            (evalMpolyC F v = (0, 0) ↔ evalMpolyC Rem v = (0, 0))) ∧
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ optScaleOutAt st' scPtr d ⋆
           WithDom (FmpzMpolyAt st' rPtr Rem) dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m') ∧
        (r.1 = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ Spec.optCell64 scPtr wSc ⋆
           WithDom (FmpzMpolySlot rPtr) dRem' ⋆ FmpzMpolyAt st' fPtr F ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  have hMem : fmpz_mpoly_divrem_ideal_q ∈ flintGroebnerMod.fns := by
    simp [flintGroebnerMod, flintGroebner_fns]
  have hHas : flintGroebnerModEnv.Has "fmpz_mpoly_divrem_ideal_q" fmpzMpolyDivremIdealQSpec :=
    has_gb_at flintGroebnerModEnv_sat.right 9 rfl
  refine flintGroebner_wp_of_has hMem hHas _ m _ _
    ⟨st, ar, F, Gs, wSc, dRem, R, hst, har, hnv56, hGsLen, hGsNv, hm, ?_⟩
  intro rc st' ar' d Rem dRem' m' hrc hst' hExtSt har' hExtAr
  refine ⟨fun h1 ⟨Qs, hDiv, hLead⟩ hm' => ?_, fun h0 hm' => ?_⟩
  · subst h1
    have hCanGs : ∀ g ∈ Gs, mpolyIsCanonical g := by
      obtain ⟨_, _, _, _, hGs, _⟩ := sep_iff.mp
        (by framecalc using hm' : (FmpzMpolyArrayAt st' gensPtr Gs ⋆ _) m')
      exact fmpzMpolyArrayAt_canon hGs
    refine ⟨st', ar', d, Rem, dRem', Or.inr rfl, hst', hExtSt, har', hExtAr,
      fun _ => ⟨⟨Qs, hDiv, hLead⟩, fun v hv =>
        evalMpolyC_eq_zero_iff_of_divremIdealQ d Qs Rem F Gs v
          (fun g hg => ⟨hGsNv g hg, hCanGs g hg, hv g hg⟩) hDiv, hm'⟩,
      fun h0 => absurd h0 (by decide)⟩
  · subst h0
    exact ⟨st', ar', d, Rem, dRem', Or.inl rfl, hst', hExtSt, har', hExtAr,
      fun h1 => absurd h1 (by decide), fun _ => hm'⟩

/-- End-to-end closed-module soundness of `fmpz_mpoly_buchberger` (`94` fns, `0` externs,
`<= std3`): returning `rc ∈ {1, 2}` certifies `IdealEquivQ InGs OutGs`, and returning `rc = 1`
unconditionally certifies `IdealEquivQ InGs OutGs ∧ IsGroebnerBasis OutGs nv` via Buchberger's
Criterion. -/
theorem flintGroebner_buchberger_sound
    {ctxPtr outPtr outLenPtr inPtr inLen maxGens : BitVec 64} {st : PoolState} {ar : ArenaState}
    {nv : Nat} {InGs : List FmpzMpoly} {wLen : BitVec 64} {dOut : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hnv56 : nv < 2 ^ 56)
    (hInLen : InGs.length = inLen.toNat) (hMax56 : maxGens.toNat < 2 ^ 56)
    (hInNv : ∀ g ∈ InGs, g.nvars = nv)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆
      WithDom (FmpzMpolySlotsAt outPtr maxGens.toNat) dOut ⋆
      cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st inPtr InGs ⋆ R) m) :
    Func.wp flintGroebnerModEnv fmpz_mpoly_buchberger.body
      (ctxPtr, outPtr, outLenPtr, inPtr, inLen, maxGens, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (OutGs : List FmpzMpoly)
        (dOut' : BitVec 64 → Prop),
        (r.1 = 0#64 ∨ r.1 = 1#64 ∨ r.1 = 2#64) ∧
        st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        ((r.1 = 1#64 ∨ r.1 = 2#64) →
          OutGs.length ≤ maxGens.toNat ∧
          (∀ g ∈ OutGs, g.nvars = nv ∧ g.terms ≠ []) ∧
          IdealEquivQ InGs OutGs ∧
          (r.1 = 1#64 → IdealEquivQ InGs OutGs ∧ IsGroebnerBasis OutGs nv) ∧
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpzMpolyArrayAt st' outPtr OutGs ⋆
             FmpzMpolySlotsAt (outPtr + BitVec.ofNat 64 (40 * OutGs.length))
               (maxGens.toNat - OutGs.length)) dOut' ⋆
           cell64 outLenPtr (BitVec.ofNat 64 OutGs.length) ⋆
           FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m') ∧
        (r.1 = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆
           WithDom (FmpzMpolySlotsAt outPtr maxGens.toNat) dOut' ⋆
           cell64 outLenPtr wLen ⋆ FmpzMpolyArrayAt st' inPtr InGs ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  have hMem : fmpz_mpoly_buchberger ∈ flintGroebnerMod.fns := by
    simp [flintGroebnerMod, flintGroebner_fns]
  have hHas : flintGroebnerModEnv.Has "fmpz_mpoly_buchberger" fmpzMpolyBuchbergerSpec :=
    has_gb_at flintGroebnerModEnv_sat.right 10 rfl
  refine flintGroebner_wp_of_has hMem hHas _ m _ _
    ⟨st, ar, nv, InGs, wLen, dOut, R, hst, har, hnv56, hInLen, hMax56, hInNv, hm, ?_⟩
  intro rc st' ar' OutGs dOut' m' hrc hst' hExtSt har' hExtAr
  refine ⟨fun h12 hLen hInv hEq hGB hm' => ?_, fun h0 hm' => ?_⟩
  · refine ⟨st', ar', OutGs, dOut', hrc, hst', hExtSt, har', hExtAr,
      fun _ => ⟨hLen, hInv, hEq, fun h1 => ⟨hEq, hGB h1⟩, hm'⟩,
      fun h0 => by
        rcases h12 with h1 | h2
        · exact absurd (h0.symm.trans h1) (by decide)
        · exact absurd (h0.symm.trans h2) (by decide)⟩
  · subst h0
    refine ⟨st', ar', OutGs, dOut', Or.inl rfl, hst', hExtSt, har', hExtAr, ?_, fun _ => hm'⟩
    intro h12
    rcases h12 with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)

#assert_std3 flintGroebnerSegCert
#assert_std3 flintGroebnerMod_ok
#assert_std3 flintGroebnerUnit
#assert_std3 flintGroebner_ideal_mem_sound
#assert_std3 flintGroebner_nullstellensatz_sound
#assert_std3 flintGroebner_divrem_ideal_q_sound
#assert_std3 flintGroebner_buchberger_sound

end

end LeanQbe.T.Examples.Flint.Proofs

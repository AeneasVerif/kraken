/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotMut
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Full `QuotHeapFaithful` Discharge on `sfOpsLkHeapDenFramedWf` (`UnivAddDeclCoreWpQuot`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) discharge of
`DeclCicBridgeCore.QuotHeapFaithful` on `sfOpsLkHeapDenFramedWf ... true` with ZERO `StickyHeap`,
ZERO `IntervalNotInLive`, real one-way `AddDeclCoreExtCompat`, and genuine ST freeing temporary
drops during `lk_lean_check_eq_type`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuot

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotAst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotMut

/-! ## 0. Architecture Guard (`0` ISA Imports) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let mods := env.header.moduleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuot leaked forbidden ISA imports: {bad.toList}"

private theorem sep_here_q {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l_q {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r_q {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l_q (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here_q $h
      | (refine sep_in_r_q $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l_q $h fun $h => ?_; sep_pick $h))

/-! ## 4. Main `QuotHeapFaithful` Theorem on `univAddDeclDen` -/

private theorem lkQuotMkNameExpSpec_mono_q : SpecMono lkQuotMkNameExpSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkNameSpec_mono_q h fun ⟨nm, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hz : nm = 0#64
    · rw [ite_eq_left hz] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hz] at h1 ⊢; exact hi _ _ h1

private theorem lkQuotCheckFreshSpec_mono_q : SpecMono lkQuotCheckFreshSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkEnvContainsSpec_mono h fun ⟨c, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hc : c ≠ 0#32
    · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hc] at h1 ⊢; exact hi _ _ h1

private theorem lkQuotMkLpsUVSpec_mono_q : SpecMono lkQuotMkLpsUVSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkIncSpec_mono h fun _ _ h1 =>
    lkCps_mono lkListConsSpec_mono_q h1 fun ⟨tl, ⟨⟩⟩ m' h2 => by
      dsimp only at h2 ⊢; by_cases ht : tl = 0#64
      · rw [ite_eq_left ht] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right ht] at h2 ⊢
        exact lkCps_mono lkIncSpec_mono h2 fun _ _ h3 => lkCps_mono lkListConsSpec_mono_q h3 hi

private theorem lkQuotMkTypeSpec_mono_q : SpecMono lkQuotMkTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkLevelMkOneSpec_mono_q h fun ⟨one, ⟨⟩⟩ _ h1 => by
    dsimp only at h1 ⊢; by_cases h0 : one = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right h0] at h1 ⊢
      refine lkCps_mono lkIncSpec_mono h1 fun _ _ h2 =>
        lkCps_mono lkLevelMkMaxRawSpec_mono_q h2 fun ⟨mx, ⟨⟩⟩ _ h3 => ?_
      dsimp only at h3 ⊢; by_cases hm : mx = 0#64
      · rw [ite_eq_left hm] at h3 ⊢; exact hi _ _ h3
      · rw [ite_eq_right hm] at h3 ⊢
        exact lkCps_mono lkExprMkSortSpec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkQuotMkRelTySpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkIncSpec_mono h6 fun _ _ h7 =>
                lkCps_mono lkExprMkSortSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkQuotMkForallSpec_mono_q h8 hi

private theorem lkQuotMkMkTypeSpec_mono_q : SpecMono lkQuotMkMkTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkConst1Spec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkApp2Spec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkRelTySpec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkQuotMkForallSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkIncSpec_mono h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkSortSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkQuotMkForallSpec_mono_q h10 hi

private theorem lkQuotMkLiftTypeSpec_mono_q : SpecMono lkQuotMkLiftTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkConst1Spec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkApp2Spec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkLiftSanitySpec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkQuotMkForallSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkExprMkBVarSpec_mono_q h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkBVarSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkQuotMkForallSpec_mono_q h10 fun _ _ h11 =>
                        lkCps_mono lkQuotMkForallSpec_mono_q h11 fun _ _ h12 =>
                          lkCps_mono lkIncSpec_mono h12 fun _ _ h13 =>
                            lkCps_mono lkExprMkSortSpec_mono_q h13 fun _ _ h14 =>
                              lkCps_mono lkQuotMkForallSpec_mono_q h14 fun _ _ h15 =>
                                lkCps_mono lkQuotMkRelTySpec_mono_q h15 fun _ _ h16 =>
                                  lkCps_mono lkQuotMkForallSpec_mono_q h16 fun _ _ h17 =>
                                    lkCps_mono lkIncSpec_mono h17 fun _ _ h18 =>
                                      lkCps_mono lkExprMkSortSpec_mono_q h18 fun _ _ h19 =>
                                        lkCps_mono lkQuotMkForallSpec_mono_q h19 hi

private theorem lkQuotMkIndTypeSpec_mono_q : SpecMono lkQuotMkIndTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkExprMkBVarSpec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkQuotMkAppSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkConst1Spec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkExprMkBVarSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkApp2Spec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkQuotMkForallSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkQuotMkConst1Spec_mono_q h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkBVarSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkExprMkBVarSpec_mono_q h10 fun _ _ h11 =>
                        lkCps_mono lkExprMkBVarSpec_mono_q h11 fun _ _ h12 =>
                          lkCps_mono lkQuotMkApp3Spec_mono_q h12 fun _ _ h13 =>
                            lkCps_mono lkExprMkBVarSpec_mono_q h13 fun _ _ h14 =>
                              lkCps_mono lkQuotMkAppSpec_mono_q h14 fun _ _ h15 =>
                                lkCps_mono lkExprMkBVarSpec_mono_q h15 fun _ _ h16 =>
                                  lkCps_mono lkQuotMkForallSpec_mono_q h16 fun _ _ h17 =>
                                    lkCps_mono lkQuotMkForallSpec_mono_q h17 fun _ _ h18 =>
                                      lkCps_mono lkQuotMkConst1Spec_mono_q h18 fun _ _ h19 =>
                                        lkCps_mono lkExprMkBVarSpec_mono_q h19 fun _ _ h20 =>
                                          lkCps_mono lkExprMkBVarSpec_mono_q h20 fun _ _ h21 =>
                                            lkCps_mono lkQuotMkApp2Spec_mono_q h21 fun _ _ h22 =>
                                              lkCps_mono lkExprMkSortSpec_mono_q h22 fun _ _ h23 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h23 fun _ _ h24 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h24 fun _ _ h25 =>
    lkCps_mono lkQuotMkRelTySpec_mono_q h25 fun _ _ h26 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h26 fun _ _ h27 =>
    lkCps_mono lkIncSpec_mono h27 fun _ _ h28 =>
    lkCps_mono lkExprMkSortSpec_mono_q h28 fun _ _ h29 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h29 hi

private theorem lkQuotMkCinfoExpSpec_mono_q : SpecMono lkQuotMkCinfoExpSpec := by
  rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkQuotMkCinfoExpSpec, lkQuotMkCinfoSpec, lkCvalMkSpec, lkQuotValMkSpec,
    lkWrap1Spec, lkCps] at h ⊢
  by_cases ht : ty = 0#64
  · rw [ite_eq_left ht] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right ht] at h ⊢
    refine lkCps_mono lkIncSpec_mono h fun _ _ h1 =>
      lkCps_mono lkIncSpec_mono h1 fun _ _ h2 => by
        dsimp only [lkCps, lkCvalMkSpec] at h2 ⊢
        refine lkMkCtorSpecCore_mono h2 fun ⟨cv, ⟨⟩⟩ _ h3 => ?_
        dsimp only at h3 ⊢; by_cases hcv : cv = 0#64
        · rw [ite_eq_left hcv] at h3 ⊢; exact hi _ _ h3
        · rw [ite_eq_right hcv] at h3 ⊢
          refine lkMkCtorSpecCore_mono h3 fun ⟨qv, ⟨⟩⟩ _ h4 => ?_
          dsimp only at h4 ⊢; by_cases hqv : qv = 0#64
          · rw [ite_eq_left hqv] at h4 ⊢; exact hi _ _ h4
          · rw [ite_eq_right hqv] at h4 ⊢
            exact lkMkCtorSpecCore_mono h4 fun ⟨ci, ⟨⟩⟩ _ h5 => by
              dsimp only at h5 ⊢; by_cases hci : ci = 0#64
              · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
              · rw [ite_eq_right hci] at h5 ⊢; exact hi _ _ h5

private theorem lkQuotAddConstExpSpec_mono_q {S_add : Spec [i64, i64, i64, i64] [i32]}
    (hM : SpecMono S_add) : SpecMono (lkQuotAddConstExpSpec S_add) :=
  fun _ _ _ _ _ _ h hi => lkCps_mono hM h fun ⟨rc, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hr : rc ≠ 0#32
    · rw [ite_eq_left hr] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hr] at h1 ⊢; exact hi _ _ h1

private theorem lkEnvMarkQuotInitSpec_mono_q : SpecMono lkEnvMarkQuotInitSpec :=
  fun _ _ _ _ _ _ ⟨o, v, R, hm, hk⟩ hi => ⟨o, v, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem lkQuotRbUnwind_mono_q {rt pool env n2 n1 n0 : BitVec 64} {os : List (BitVec 64)}
    {m : Mem 64} {Q1 Q2 : Post []} (h : lkQuotRbUnwind rt pool env n2 n1 n0 os Q1 m)
    (hi : ∀ m', Q1 () m' → Q2 () m') : lkQuotRbUnwind rt pool env n2 n1 n0 os Q2 m := by
  have hEM : SpecMono lkEnvEraseSpec := by
    rintro ⟨rt_, pool_, env_, nm_, ⟨⟩⟩ m0 Q1_ Q2_ _ _ h_ hi_
    dsimp only [lkEnvEraseSpec] at h_ ⊢
    by_cases hb : env_ = 0#64 ∨ nm_ = 0#64
    · rw [ite_eq_left hb] at h_ ⊢; exact hi_ _ _ h_
    rw [ite_eq_right hb] at h_ ⊢
    rcases h_ with ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, hbr⟩
    refine ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, ?_⟩
    by_cases hc : cap = 0#64 ∨ es = 0#64
    · rw [ite_eq_left hc] at hbr ⊢; exact ⟨hbr.1, hi_ _ _ hbr.2⟩
    rw [ite_eq_right hc] at hbr ⊢
    rcases hbr with ⟨slots, kns, qnm, hpow, hclt, hsl, hms, hqn, hme, hres⟩
    refine ⟨slots, kns, qnm, hpow, hclt, hsl, hms, hqn, hme, ?_⟩
    cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
        cap.toNat with
    | none => rw [hfs] at hres; exact hi_ _ _ hres
    | some j =>
      rw [hfs] at hres; dsimp only at hres ⊢; intro m1 hm1
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hres m1 hm1) fun _ _ h2 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ hq => hi_ _ _ hq
  exact lkCps_mono hEM h fun _ _ h1 => lkCps_mono hEM h1 fun _ _ h2 =>
    lkCps_mono hEM h2 fun _ _ h3 => lkDecList_mono rt os h3 hi

private theorem lkLeanCheckEqTypeSpec_mono_q {S_eqv : Spec [i64, i64, i64, i64] [i32]}
    {S_find : Spec [i64, i64, i64, i64] [i64]} (hEqv : SpecMono S_eqv) (hFind : SpecMono S_find) :
    SpecMono (lkLeanCheckEqTypeSpec S_eqv S_find) := by
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanCheckEqTypeSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono lkQuotMkNameExpSpec_mono_q h fun ⟨ok, nmEq, err, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hok : (!ok) = true
  · rw [ite_eq_left hok] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hok] at h1 ⊢
  refine lkCps_mono hFind h1 fun ⟨eqInfo, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢; by_cases he0 : eqInfo = 0#64
  · rw [ite_eq_left he0] at h2 ⊢; exact lkDecList_mono rt _ h2 fun _ hq => hi _ _ hq
  rw [ite_eq_right he0] at h2 ⊢
  have hIK : SpecMono (lkCinfoIsKindSpec 5#32) := by
    rintro ⟨p, ⟨⟩⟩ m0 Q1_ Q2_ _ _ h_ hi_
    dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec] at h_ ⊢
    by_cases hs : isTaggedScalar p = true
    · rw [ite_eq_left hs] at h_ ⊢; exact hi_ _ _ h_
    · rw [ite_eq_right hs] at h_ ⊢; rcases h_ with ⟨hd, R, hm, hq⟩; exact ⟨hd, R, hm, hi_ _ _ hq⟩
  have hCV : ∀ idx, SpecMono (lkCinfoCValFieldSpec idx) := fun _ _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3,
    h1_, h2_, h3_, hq⟩ hi_ => ⟨a, b, c, R1, R2, R3, h1_, h2_, h3_, hi_ _ _ hq⟩
  have hFG : ∀ idx, SpecMono (lkFieldGetSpec idx) := fun _ _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi_ =>
    ⟨v, R, hm, hi_ _ _ hq⟩
  have hExp1 : SpecMono lkQuotMkExpectedEqTypeSpec := fun _ _ _ _ _ _ h_ hi_ =>
    lkCps_mono lkIncSpec_mono h_ fun _ _ ha =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hj =>
        ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
          fun _ _ hq => hj _ _ hq, fun _ _ hp => hj _ _ (hK _ _ hp)⟩) ha fun ⟨u, ⟨⟩⟩ _ hb => by
        dsimp only at hb ⊢; by_cases hu : u = 0#64
        · rw [ite_eq_left hu] at hb ⊢; exact hi_ _ _ hb
        · rw [ite_eq_right hu] at hb ⊢
          exact lkCps_mono lkExprMkSortSpec_mono_q hb fun _ _ hc =>
            lkCps_mono lkQuotMkRelTySpec_mono_q hc fun _ _ hd =>
              lkCps_mono lkQuotMkForallSpec_mono_q hd hi_
  have hExp2 : SpecMono lkQuotMkExpectedEqReflTypeSpec := fun _ _ _ _ _ _ h_ hi_ =>
    lkCps_mono lkIncSpec_mono h_ fun _ _ ha =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hj =>
        ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
          fun _ _ hq => hj _ _ hq, fun _ _ hp => hj _ _ (hK _ _ hp)⟩) ha fun ⟨u, ⟨⟩⟩ _ hb => by
        dsimp only at hb ⊢; by_cases hu : u = 0#64
        · rw [ite_eq_left hu] at hb ⊢; exact hi_ _ _ hb
        · rw [ite_eq_right hu] at hb ⊢
          exact lkCps_mono lkQuotMkConst1Spec_mono_q hb fun _ _ hc =>
            lkCps_mono lkExprMkBVarSpec_mono_q hc fun _ _ hd =>
              lkCps_mono lkExprMkBVarSpec_mono_q hd fun _ _ he =>
                lkCps_mono lkExprMkBVarSpec_mono_q he fun _ _ hf =>
                  lkCps_mono lkQuotMkApp3Spec_mono_q hf fun _ _ hg =>
                    lkCps_mono lkExprMkBVarSpec_mono_q hg fun _ _ hh =>
                      lkCps_mono lkQuotMkForallSpec_mono_q hh fun _ _ hj =>
                        lkCps_mono lkExprMkSortSpec_mono_q hj fun _ _ hk =>
                          lkCps_mono lkQuotMkForallSpec_mono_q hk hi_
  refine lkCps_mono hIK h2 fun ⟨isInd, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢; by_cases hi0 : isInd = 0#32
  · rw [ite_eq_left hi0] at h3 ⊢; exact lkDecList_mono rt _ h3 fun _ hq => hi _ _ hq
  rw [ite_eq_right hi0] at h3 ⊢
  refine lkCps_mono (hCV 1) h3 fun ⟨eqLps, ⟨⟩⟩ _ h4 =>
    lkCps_mono lkListLengthSpec_mono h4 fun ⟨nLps, ⟨⟩⟩ m4 h5 => ?_
  dsimp only at h5 ⊢; by_cases hn1 : nLps ≠ 1#64
  · rw [ite_eq_left hn1] at h5 ⊢; exact lkDecList_mono rt _ h5 fun _ hq => hi _ _ hq
  rw [ite_eq_right hn1] at h5 ⊢
  refine lkCps_mono (hFG 0) h5 fun ⟨eqVal, ⟨⟩⟩ _ h6 =>
    lkCps_mono (hFG 4) h6 fun ⟨eqCtors, ⟨⟩⟩ _ h7 =>
      lkCps_mono lkListLengthSpec_mono h7 fun ⟨nCt, ⟨⟩⟩ m5 h8 => ?_
  dsimp only at h8 ⊢; by_cases hnc : nCt ≠ 1#64
  · rw [ite_eq_left hnc] at h8 ⊢; exact lkDecList_mono rt _ h8 fun _ hq => hi _ _ hq
  rw [ite_eq_right hnc] at h8 ⊢
  refine lkCps_mono lkListHeadSpec_mono h8 fun ⟨uEq, ⟨⟩⟩ _ h9 =>
    lkCps_mono hExp1 h9 fun ⟨expEq, ⟨⟩⟩ m6 h10 => ?_
  dsimp only at h10 ⊢; by_cases hex0 : expEq = 0#64
  · rw [ite_eq_left hex0] at h10 ⊢; exact lkDecList_mono rt _ h10 fun _ hq => hi _ _ hq
  rw [ite_eq_right hex0] at h10 ⊢
  refine lkCps_mono (hCV 2) h10 fun ⟨eqTy, ⟨⟩⟩ _ h11 =>
    lkCps_mono hEqv h11 fun ⟨eq1, ⟨⟩⟩ m7 h12 => ?_
  dsimp only at h12 ⊢; by_cases h1_2 : eq1 = 2#32
  · rw [ite_eq_left h1_2] at h12 ⊢; exact lkDecList_mono rt _ h12 fun _ hq => hi _ _ hq
  rw [ite_eq_right h1_2] at h12 ⊢; by_cases h1_1 : eq1 ≠ 1#32
  · rw [ite_eq_left h1_1] at h12 ⊢; exact lkDecList_mono rt _ h12 fun _ hq => hi _ _ hq
  rw [ite_eq_right h1_1] at h12 ⊢
  refine lkDecList_mono rt [expEq] h12 fun _ h13 =>
    lkCps_mono lkListHeadSpec_mono h13 fun ⟨reflNm, ⟨⟩⟩ _ h14 =>
      lkCps_mono hFind h14 fun ⟨rInfo, ⟨⟩⟩ m8 h15 => ?_
  dsimp only at h15 ⊢; by_cases hr0 : rInfo = 0#64
  · rw [ite_eq_left hr0] at h15 ⊢; exact lkDecList_mono rt _ h15 fun _ hq => hi _ _ hq
  rw [ite_eq_right hr0] at h15 ⊢
  refine lkCps_mono (hCV 1) h15 fun ⟨rLps, ⟨⟩⟩ _ h16 =>
    lkCps_mono lkListLengthSpec_mono h16 fun ⟨nRL, ⟨⟩⟩ m9 h17 => ?_
  dsimp only at h17 ⊢; by_cases hnr : nRL ≠ 1#64
  · rw [ite_eq_left hnr] at h17 ⊢; exact lkDecList_mono rt _ h17 fun _ hq => hi _ _ hq
  rw [ite_eq_right hnr] at h17 ⊢
  refine lkCps_mono lkListHeadSpec_mono h17 fun ⟨uRefl, ⟨⟩⟩ _ h18 =>
    lkCps_mono hExp2 h18 fun ⟨expR, ⟨⟩⟩ m10 h19 => ?_
  dsimp only at h19 ⊢; by_cases her0 : expR = 0#64
  · rw [ite_eq_left her0] at h19 ⊢; exact lkDecList_mono rt _ h19 fun _ hq => hi _ _ hq
  rw [ite_eq_right her0] at h19 ⊢
  refine lkCps_mono (hCV 2) h19 fun ⟨rTy, ⟨⟩⟩ _ h20 =>
    lkCps_mono hEqv h20 fun ⟨eq2, ⟨⟩⟩ m11 h21 => ?_
  dsimp only at h21 ⊢; by_cases h2_2 : eq2 = 2#32
  · rw [ite_eq_left h2_2] at h21 ⊢; exact lkDecList_mono rt _ h21 fun _ hq => hi _ _ hq
  rw [ite_eq_right h2_2] at h21 ⊢; by_cases h2_1 : eq2 ≠ 1#32
  · rw [ite_eq_left h2_1] at h21 ⊢; exact lkDecList_mono rt _ h21 fun _ hq => hi _ _ hq
  rw [ite_eq_right h2_1] at h21 ⊢
  exact lkDecList_mono rt _ h21 fun _ hq => hi _ _ hq

private theorem quot_str_name_eqs :
    LkName.str .anonymous (lkQuotPackedBytes (0x00040004746F7551#64 >>> 48).toNat
      (0x00040004746F7551#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "Quot" ∧
    LkName.str (lkStrName1 "Quot") (lkQuotPackedBytes (0x0002000200006B6D#64 >>> 48).toNat
      (0x0002000200006B6D#64 &&& 0xFFFFFFFF#64)) = lkStrName2 "Quot" "mk" ∧
    LkName.str (lkStrName1 "Quot") (lkQuotPackedBytes (0x000400047466696C#64 >>> 48).toNat
      (0x000400047466696C#64 &&& 0xFFFFFFFF#64)) = lkStrName2 "Quot" "lift" ∧
    LkName.str (lkStrName1 "Quot") (lkQuotPackedBytes (0x0003000300646E69#64 >>> 48).toNat
      (0x0003000300646E69#64 &&& 0xFFFFFFFF#64)) = lkStrName2 "Quot" "ind" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0002000200007145#64 >>> 48).toNat
      (0x0002000200007145#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "Eq" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000075#64 >>> 48).toNat
      (0x0001000100000075#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "u" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000076#64 >>> 48).toNat
      (0x0001000100000076#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "v" := by
  unfold lkStrName2 lkStrName1
  exact ⟨congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl)⟩

private theorem quot_names_ne :
    lkStrName1 "Quot" ≠ lkStrName2 "Quot" "mk" ∧
    lkStrName1 "Quot" ≠ lkStrName2 "Quot" "lift" ∧
    lkStrName1 "Quot" ≠ lkStrName2 "Quot" "ind" ∧
    lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "lift" ∧
    lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "ind" ∧
    lkStrName2 "Quot" "lift" ≠ lkStrName2 "Quot" "ind" := by
  have h1 : ∀ a b c : String, lkStrName1 c ≠ lkStrName2 a b := fun a b c he => by
    unfold lkStrName1 lkStrName2 at he; injection he with hp _; cases hp
  have hmk : "mk".toUTF8.toList =
      lkQuotPackedBytes (0x0002000200006B6D#64 >>> 48).toNat
        (0x0002000200006B6D#64 &&& 0xFFFFFFFF#64) :=
    (packed_bytes_toUTF8 0x0002000200006B6D#64 "mk" rfl).symm
  have hlift : "lift".toUTF8.toList =
      lkQuotPackedBytes (0x000400047466696C#64 >>> 48).toNat
        (0x000400047466696C#64 &&& 0xFFFFFFFF#64) :=
    (packed_bytes_toUTF8 0x000400047466696C#64 "lift" rfl).symm
  have hind : "ind".toUTF8.toList =
      lkQuotPackedBytes (0x0003000300646E69#64 >>> 48).toNat
        (0x0003000300646E69#64 &&& 0xFFFFFFFF#64) :=
    (packed_bytes_toUTF8 0x0003000300646E69#64 "ind" rfl).symm
  refine ⟨h1 _ _ _, h1 _ _ _, h1 _ _ _, fun he => ?_, fun he => ?_, fun he => ?_⟩
  · unfold lkStrName2 at he; injection he with _ hs; rw [hmk, hlift] at hs
    exact absurd hs (by decide)
  · unfold lkStrName2 at he; injection he with _ hs; rw [hmk, hind] at hs
    exact absurd hs (by decide)
  · unfold lkStrName2 at he; injection he with _ hs; rw [hlift, hind] at hs
    exact absurd hs (by decide)

private theorem lkEnvAddQuot_phase2 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64}
    {HBase : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv}
    {nmQ nmMk nmL nmI nmEq nmU nmV lvlU lvlV lpsU lpsUV : BitVec 64}
    {H14 : LkHeapMap} {m14 : Mem 64} {Q : Post [i32]}
    (hLeB_14 : LkHeapLeOn (HeapReach HBase Roots) HBase H14)
    (hqif : lkenv.quotInit = false) (hChkPure : lkQuotCheckEqTypePure lkenv = true)
    (hFrQ : lkenv.contains (lkStrName1 "Quot") = false)
    (hFrMk : lkenv.contains (lkStrName2 "Quot" "mk") = false)
    (hFrL : lkenv.contains (lkStrName2 "Quot" "lift") = false)
    (hFrI : lkenv.contains (lkStrName2 "Quot" "ind") = false)
    (hNd14 : ([lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ] :
      List (BitVec 64)).Nodup)
    (hIn14 : ∀ x ∈ ([lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ] :
      List (BitVec 64)), ∃ o, H14 x = some o)
    (hNL_V14 : ∃ o, H14 nmV = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hNL_U14 : ∃ o, H14 nmU = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hNL_Q14 : ∃ o, H14 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hLvU14 : LiveLevelIn H14 lvlU (.param (lkStrName1 "u")))
    (hLvV14 : LiveLevelIn H14 lvlV (.param (lkStrName1 "v")))
    (hLpsU14 : LiveLpsIn H14 lpsU [lkStrName1 "u"])
    (hLpsUV14 : LiveLpsIn H14 lpsUV [lkStrName1 "u", lkStrName1 "v"])
    (hNmQ14 : LiveNameIn H14 nmQ (lkStrName1 "Quot"))
    (hNmMk14 : LiveNameIn H14 nmMk (lkStrName2 "Quot" "mk"))
    (hNmL14 : LiveNameIn H14 nmL (lkStrName2 "Quot" "lift"))
    (hNmI14 : LiveNameIn H14 nmI (lkStrName2 "Quot" "ind"))
    (hNmEq14 : LiveNameIn H14 nmEq (lkStrName1 "Eq"))
    (hE14 : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H14 m14)
    (h18 :
      let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
      let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
        lkDecList rt os (fun () m'' => Q (e, ()) m'') m'
      let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
          (m' : Mem 64) : Prop :=
        lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m'' => Q (e, ()) m'') m'
      let addS := lkQuotAddConstExpSpec
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
      lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
        (decErr (ciQ :: pre11)) fun ciMk =>
      lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
        (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
      lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
        (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
      let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
      lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
      (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
        lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
          let kEnd := lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15
            (fun () m' => Q (0#32, ()) m')
          if ec ≠ 0#32 then
            lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
              (fun () => kEnd) mC
          else kEnd mC)))))))))) m14) :
    let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ lkenv',
        sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame KeepMeta true m' envPtr lkenv' ∧
        lkEnvAddQuotPure lkenv = .ok lkenv')
    let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkDecList rt os (fun () m'' => Qpost (e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
        (m' : Mem 64) : Prop :=
      lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m'' => Qpost (e, ()) m'') m'
    let addS := lkQuotAddConstExpSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
    lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15
          (fun () m' => Qpost (0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m14 := by
  dsimp only
  let Γb := lkFullLayer3Base Γext Ψ ro
  let S_add := cSpec Γb "lk_env_add_const" t4 [i32]
  let pre11 : List (BitVec 64) := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
  let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ lkenv',
      sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame KeepMeta true m' envPtr lkenv' ∧
      lkEnvAddQuotPure lkenv = .ok lkenv')
  have hErrQ : ∀ e mx, e ≠ 0#32 → Q (e, ()) mx → Qpost (e, ()) mx := fun _ _ he hq =>
    ⟨hq, fun h0 => absurd h0 he⟩
  have hDecErr : ∀ os e mx, e ≠ 0#32 → lkDecList rt os (fun () m' => Q (e, ()) m') mx →
      lkDecList rt os (fun () m' => Qpost (e, ()) m') mx := fun _ _ _ he h =>
    lkDecList_mono rt _ h fun _ hq => hErrQ _ _ he hq
  have hRbErr : ∀ n2 n1 n0 os e mx, e ≠ 0#32 →
      lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m' => Q (e, ()) m') mx →
      lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m' => Qpost (e, ()) m') mx :=
    fun _ _ _ _ _ _ he h => lkQuotRbUnwind_mono_q h fun _ hq => hErrQ _ _ he hq
  have hStepCinfo : ∀ {H : LkHeapMap} {nm lps ty : BitVec 64} {kind : BitVec 32}
      {nmVal : LkName} {lpsVal : List LkName} {tyVal : LkExpr} {kindVal : LkQuotKind}
      {mx : Mem 64} {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      kind.toNat ≤ 3 →
      (kind.setWidth 8).toNat.toUInt8 = kindVal.toU8.toNat.toUInt8 →
      (ty ≠ 0#64 → ∃ H1, LkHeapLeInc H H1 ∧ LiveNameIn H1 nm nmVal ∧
        LiveLpsIn H1 lps lpsVal ∧ LiveExprIn H1 ty tyVal ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H1 mx) →
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ ci m' H', ci ≠ 0#64 → H ci = none → LkHeapLeInc H H' →
        (∀ eo, H' nm = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        (∀ eo, H' lps = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        LiveCInfoIn H' ci (.quotInfo ⟨⟨nmVal, lpsVal, tyVal⟩, kindVal⟩) →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H' m' → kOk ci m' →
          kOk' ci m') →
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) kErr' kOk' mx := by
    intro H nm lps ty kind nmVal lpsVal tyVal kindVal mx kErr kOk kErr' kOk'
      hkLe hkEq hTyPre hS hFE hFK
    dsimp only [lkExpValCps] at hS ⊢
    refine lkCps_mono lkQuotMkCinfoExpSpec_mono_q
      (univEnvAt_quotMkCinfoExp_step hkLe hkEq hTyPre (lkQuotMkCinfoExpSpec_err_ne0 hS)) ?_
    rintro ⟨ok, ci, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨h0, H', hNone, hLe, hNLn, hNLl, hCi, hE'⟩ := hres rfl
      exact hFK ci m' H' h0 hNone hLe hNLn hNLl hCi hE' hbr
  have hStepAdd : ∀ {lke : LkEnv} {H : LkHeapMap} {ciPtr : BitVec 64} {ci : LkConstInfo}
      {mx : Mem 64} {kErr : BitVec 32 → Mem 64 → Prop} {kOk : Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : Mem 64 → Prop},
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lke false H mx → LiveCInfoIn H ciPtr ci →
      lke.find? ci.name = none →
      lkExpVoidCps (lkQuotAddConstExpSpec S_add) (rt, pool, envPtr, ciPtr, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ m' H' lke', LkHeapLeInc H H' →
        (∀ eo, H' ciPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lke' false H' m' →
          lke.addConst ci = some lke' →
        kOk m' → kOk' m') →
      lkExpVoidCps (lkQuotAddConstExpSpec S_add) (rt, pool, envPtr, ciPtr, ()) kErr' kOk' mx := by
    intro lke H ciPtr ci mx kErr kOk kErr' kOk' hE hCi hFr hS hFE hFK
    dsimp only [lkExpVoidCps] at hS ⊢
    refine lkCps_mono (lkQuotAddConstExpSpec_mono_q (cSpec_mono Γb "lk_env_add_const" t4 [i32]))
      (univEnvAt_quotAddConstExp_step hE hCi hFr
        (lkQuotAddConstExpSpec_err_ne0 (cSpec_mono Γb "lk_env_add_const" t4 [i32]) hS)) ?_
    rintro ⟨ok, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨H', lke', hLe, hNL, hE', hAdd⟩ := hres rfl
      exact hFK m' H' lke' hLe hNL hE' hAdd hbr
  have hCinfoOnZero : ∀ {nm lps : BitVec 64} {kind : BitVec 32} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, 0#64, kind, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, 0#64, kind, ()) kErr' kOk' mx := by
    intro nm lps kind mx kErr kOk kErr' kOk' hS hFE
    dsimp only [lkExpValCps, lkQuotMkCinfoExpSpec, lkQuotMkCinfoSpec, lkCps] at hS ⊢
    rw [ite_eq_left rfl, ite_eq_left rfl] at hS ⊢
    rw [ite_eq_left rfl] at hS ⊢; exact hFE 15#32 mx (by decide) hS
  refine lkCps_mono lkQuotMkTypeSpec_mono_q (univEnvAt_quotMkType_step hE14 hLvU14 h18) ?_
  rintro ⟨tQ, ⟨⟩⟩ m15a ⟨h19a, hResQ⟩
  by_cases htQ0 : tQ = 0#64
  · subst htQ0; exact hCinfoOnZero h19a (hDecErr _)
  obtain ⟨H15a, hLe14_15a, hNL_lvU_15a, hLtQ, hE15a⟩ := hResQ htQ0
  refine hStepCinfo (H := H15a) (kindVal := .type) (by decide) (by decide)
    (fun _ => ⟨H15a, LkHeapLeInc.refl H15a, liveNameIn_mono hLe14_15a.1 hNmQ14,
      liveLpsIn_mono hLe14_15a.1 hLpsU14, hLtQ, hE15a⟩)
    h19a (hDecErr _) fun ciQ m15 H15 _ hN_ciQ_a hLe15a _ hNL_lpsU hCiQ15 hE15 h19 => ?_
  have hLe15 : LkHeapLeInc H14 H15 := hLe14_15a.trans hLe15a
  have hN_ciQ : H14 ciQ = none := h0_none_of_fresh hLe14_15a.1 hN_ciQ_a
  have hNd15 : (ciQ :: pre11).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn14 ciQ hm; (by rw [hN_ciQ] at ho; cases ho), hNd14⟩
  have hIn15 : ∀ x ∈ (ciQ :: pre11), ∃ o, H15 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiQ15 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn14 x hx; obtain ⟨o', ho', _⟩ := hLe15.1 x o trivial ho
      exact ⟨o', ho'⟩
  refine lkCps_mono lkQuotMkMkTypeSpec_mono_q
    (univEnvAt_quotMkMkType_step hE15 (liveNameIn_mono hLe15.1 hNmQ14)
      (liveLevelIn_mono hLe15.1 hLvU14) h19) ?_
  rintro ⟨tMk, ⟨⟩⟩ m16a ⟨h20a, hResMk⟩
  by_cases htMk0 : tMk = 0#64
  · subst htMk0; exact hCinfoOnZero h20a (hDecErr _)
  obtain ⟨H16a, hLe15_16a, hLtMk, hE16a⟩ := hResMk htMk0
  refine hStepCinfo (H := H15) (kindVal := .ctor) (by decide) (by decide)
    (fun _ => ⟨H16a, hLe15_16a, liveNameIn_mono (hLe15.1.trans hLe15_16a.1) hNmMk14,
      liveLpsIn_mono (hLe15.1.trans hLe15_16a.1) hLpsU14, hLtMk, hE16a⟩)
    h20a (hDecErr _) fun ciMk m16 H16 _ hN_ciMk hLe16 hNL_nmMk _ hCiMk16 hE16 h20 => ?_
  have hNd16 : (ciMk :: ciQ :: pre11).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn15 ciMk hm; (by rw [hN_ciMk] at ho; cases ho), hNd15⟩
  have hIn16 : ∀ x ∈ (ciMk :: ciQ :: pre11), ∃ o, H16 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiMk16 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn15 x hx; obtain ⟨o', ho', _⟩ := hLe16.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hLe14_16 : LkHeapLeInc H14 H16 := hLe15.trans hLe16
  refine lkCps_mono lkQuotMkLiftTypeSpec_mono_q
    (univEnvAt_quotMkLiftType_step hE16 (liveNameIn_mono hLe14_16.1 hNmEq14)
      (liveNameIn_mono hLe14_16.1 hNmQ14) (liveLevelIn_mono hLe14_16.1 hLvU14)
      (liveLevelIn_mono hLe14_16.1 hLvV14) h20) ?_
  rintro ⟨tL, ⟨⟩⟩ m17a ⟨h21a, hResL⟩
  by_cases htL0 : tL = 0#64
  · subst htL0; exact hCinfoOnZero h21a (hDecErr _)
  obtain ⟨H17a, hLe16_17a, hNL_eq_17a, hNL_lvV_17a, hLtL, hE17a⟩ := hResL htL0
  refine hStepCinfo (H := H17a) (kindVal := .lift) (by decide) (by decide)
    (fun _ => ⟨H17a, LkHeapLeInc.refl H17a,
      liveNameIn_mono (hLe14_16.1.trans hLe16_17a.1) hNmL14,
      liveLpsIn_mono (hLe14_16.1.trans hLe16_17a.1) hLpsUV14, hLtL, hE17a⟩)
    h21a (hDecErr _) fun ciL m17 H17 _ hN_ciL_a hLe17a hNL_nmL hNL_lpsUV hCiL17 hE17 h21 => ?_
  have hLe17 : LkHeapLeInc H16 H17 := hLe16_17a.trans hLe17a
  have hN_ciL : H16 ciL = none := h0_none_of_fresh hLe16_17a.1 hN_ciL_a
  have hNd17 : (ciL :: ciMk :: ciQ :: pre11).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn16 ciL hm; (by rw [hN_ciL] at ho; cases ho), hNd16⟩
  have hIn17 : ∀ x ∈ (ciL :: ciMk :: ciQ :: pre11), ∃ o, H17 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiL17 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn16 x hx; obtain ⟨o', ho', _⟩ := hLe17.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hLe14_17 : LkHeapLeInc H14 H17 := hLe14_16.trans hLe17
  refine lkCps_mono lkQuotMkIndTypeSpec_mono_q
    (univEnvAt_quotMkIndType_step hE17 (liveNameIn_mono hLe14_17.1 hNmQ14)
      (liveNameIn_mono hLe14_17.1 hNmMk14) (liveLevelIn_mono hLe14_17.1 hLvU14) h21) ?_
  rintro ⟨tI, ⟨⟩⟩ m18a ⟨h22a, hResI⟩
  by_cases htI0 : tI = 0#64
  · subst htI0; exact hCinfoOnZero h22a (hDecErr _)
  obtain ⟨H18a, hLe17_18a, hLtI, hE18a⟩ := hResI htI0
  refine hStepCinfo (H := H17) (kindVal := .ind) (by decide) (by decide)
    (fun _ => ⟨H18a, hLe17_18a, liveNameIn_mono (hLe14_17.1.trans hLe17_18a.1) hNmI14,
      liveLpsIn_mono (hLe14_17.1.trans hLe17_18a.1) hLpsU14, hLtI, hE18a⟩)
    h22a (hDecErr _) fun ciI m18 H18 _ hN_ciI hLe18 hNL_nmI _ hCiI18 hE18 h22 => ?_
  let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
  have hNd18 : all15.Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn17 ciI hm; (by rw [hN_ciI] at ho; cases ho), hNd17⟩
  have hIn18 : ∀ x ∈ all15, ∃ o, H18 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiI18 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn17 x hx; obtain ⟨o', ho', _⟩ := hLe18.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hFindNone : ∀ nm, lkenv.contains nm = false → lkenv.find? nm = none := fun nm hc => by
    unfold LkEnv.contains at hc; cases hf : lkenv.find? nm with
    | none => rfl | some _ => rw [hf] at hc; cases hc
  have hCiQ18 := liveCInfoIn_mono (hLe16.1.trans (hLe17.1.trans hLe18.1)) hCiQ15
  have hCiMk18 := liveCInfoIn_mono (hLe17.1.trans hLe18.1) hCiMk16
  have hCiL18 := liveCInfoIn_mono hLe18.1 hCiL17
  refine hStepAdd hE18 hCiQ18 (hFindNone _ hFrQ) h22 (hRbErr _ _ _ _)
    fun m19 H19 lke1 hLe19 hNL_ciQ hE19 hAdd1 h23 => ?_
  have hLke1Eq : lke1 = { lkenv with
      constants := (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd1
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd1
    simp only [hFrQ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd1
    exact hAdd1.symm
  have hFrMk1 : lke1.find? (lkStrName2 "Quot" "mk") = none := by
    rw [hLke1Eq]; unfold LkEnv.find?
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr quot_names_ne.1]
    exact hFindNone _ hFrMk
  refine hStepAdd hE19 (liveCInfoIn_mono hLe19.1 hCiMk18) hFrMk1 h23 (hRbErr _ _ _ _)
    fun m20 H20 lke2 hLe20 hNL_ciMk hE20 hAdd2 h24 => ?_
  have hLke2Eq : lke2 = { lkenv with
      constants := (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd2
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd2
    have hcMk1 : lke1.contains (lkStrName2 "Quot" "mk") = false := by
      unfold LkEnv.contains; rw [hFrMk1]; rfl
    simp only [hcMk1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd2
    rw [← hAdd2, hLke1Eq]; rfl
  have hFrL2 : lke2.find? (lkStrName2 "Quot" "lift") = none := by
    rw [hLke2Eq]; unfold LkEnv.find?
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr quot_names_ne.2.2.2.1,
      beq_eq_false_iff_ne.mpr quot_names_ne.2.1]
    exact hFindNone _ hFrL
  refine hStepAdd hE20 (liveCInfoIn_mono (hLe19.1.trans hLe20.1) hCiL18) hFrL2 h24
    (hRbErr _ _ _ _) fun m21 H21 lke3 hLe21 hNL_ciL hE21 hAdd3 h25 => ?_
  have hLke3Eq : lke3 = { lkenv with
      constants := (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
        (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd3
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd3
    have hcL2 : lke2.contains (lkStrName2 "Quot" "lift") = false := by
      unfold LkEnv.contains; rw [hFrL2]; rfl
    simp only [hcL2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd3
    rw [← hAdd3, hLke2Eq]; rfl
  have hFrI3 : lke3.find? (lkStrName2 "Quot" "ind") = none := by
    rw [hLke3Eq]; unfold LkEnv.find?
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr quot_names_ne.2.2.2.2.2,
      beq_eq_false_iff_ne.mpr quot_names_ne.2.2.2.2.1, beq_eq_false_iff_ne.mpr quot_names_ne.2.2.1]
    exact hFindNone _ hFrI
  refine hStepAdd hE21 (liveCInfoIn_mono (hLe19.1.trans (hLe20.1.trans hLe21.1)) hCiI18)
    hFrI3 h25 (hRbErr _ _ _ _) fun m22 H22 lke4 hLe22 hNL_ciI hE22 hAdd4 h26 => ?_
  have hLke4Eq : lke4 = { lkenv with
      constants := (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
        (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
        (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd4
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd4
    have hcI3 : lke3.contains (lkStrName2 "Quot" "ind") = false := by
      unfold LkEnv.contains; rw [hFrI3]; rfl
    simp only [hcI3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd4
    rw [← hAdd4, hLke3Eq]; rfl
  refine lkCps_mono lkEnvMarkQuotInitSpec_mono_q (univEnvAt_markQuotInit_step hE22 h26) ?_
  rintro ⟨⟩ m23 ⟨h27, hE23⟩
  let lkenvFinal := { lke4 with quotInit := true }
  have hPureOk : lkEnvAddQuotPure lkenv = .ok lkenvFinal := by
    unfold lkEnvAddQuotPure; simp [hqif, hChkPure, hFrQ, hFrMk, hFrL, hFrI, lkenvFinal, hLke4Eq]
  have hLe18_22 : LkHeapLeInc H18 H22 := hLe19.trans (hLe20.trans (hLe21.trans hLe22))
  have hLe17_22 : LkHeapLeInc H17 H22 := hLe18.trans hLe18_22
  have hLe16_22 : LkHeapLeInc H16 H22 := hLe17.trans hLe17_22
  have hLe15_22 : LkHeapLeInc H15 H22 := hLe16.trans hLe16_22
  have hLe14_22 : LkHeapLeInc H14 H22 := hLe15.trans hLe15_22
  have hLeB_22 : LkHeapLeOn (HeapReach HBase Roots) HBase H22 := hLeB_14.trans hLe14_22.1.to_on
  have hAll22 : ∀ x ∈ all15, ∃ eo, H22 x = some eo ∧ lkRcIsLastRef eo.hdr.rc = false := by
    have ofNL : ∀ {Ha : LkHeapMap} {p : BitVec 64}, LkHeapLeInc Ha H22 →
        (∃ o, Ha p = some o) → (∀ eo, Ha p = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        ∃ eo, H22 p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false :=
      fun {Ha p} hle ⟨o, ho⟩ hnl => hle.2 p o ho (hnl o ho)
    intro x hx
    have hIn22 : ∀ y ∈ all15, ∃ o, H22 y = some o := fun y hy =>
      let ⟨o, ho⟩ := hIn18 y hy
      let ⟨o', ho', _⟩ := hLe18_22.1 y o trivial ho; ⟨o', ho'⟩
    simp only [all15, pre11, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
    · subst x; exact ofNL (LkHeapLeInc.refl H22) (hIn22 ciI (by simp [all15])) hNL_ciI
    · subst x; exact ofNL hLe22 (let ⟨o, ho⟩ := hIn18 ciL (by simp [all15])
        let ⟨o', ho', _⟩ := (hLe19.trans (hLe20.trans hLe21)).1 ciL o trivial ho
        ⟨o', ho'⟩) hNL_ciL
    · subst x; exact ofNL (hLe21.trans hLe22) (let ⟨o, ho⟩ := hIn18 ciMk (by simp [all15])
        let ⟨o', ho', _⟩ := (hLe19.trans hLe20).1 ciMk o trivial ho; ⟨o', ho'⟩) hNL_ciMk
    · subst x; exact ofNL (hLe20.trans (hLe21.trans hLe22))
        (let ⟨o, ho⟩ := hIn18 ciQ (by simp [all15])
         let ⟨o', ho', _⟩ := hLe19.1 ciQ o trivial ho; ⟨o', ho'⟩) hNL_ciQ
    · subst x; exact ofNL hLe17_22 (let ⟨o, ho⟩ := hIn17 lpsUV (by simp [pre11]); ⟨o, ho⟩)
        hNL_lpsUV
    · subst x; exact ofNL hLe15_22 (let ⟨o, ho⟩ := hIn15 lpsU (by simp [pre11]); ⟨o, ho⟩) hNL_lpsU
    · subst x; exact ofNL (hLe17a.trans hLe17_22)
        (let ⟨o, ho⟩ := hIn16 lvlV (by simp [pre11])
         let ⟨o', ho', _⟩ := hLe16_17a.1 lvlV o trivial ho; ⟨o', ho'⟩) hNL_lvV_17a
    · subst x; exact ofNL (hLe15a.trans hLe15_22)
        (let ⟨o, ho⟩ := hIn14 lvlU (by simp)
         let ⟨o', ho', _⟩ := hLe14_15a.1 lvlU o trivial ho; ⟨o', ho'⟩) hNL_lvU_15a
    · subst x; exact let ⟨o, ho, hnl⟩ := hNL_V14; hLe14_22.2 nmV o ho hnl
    · subst x; exact let ⟨o, ho, hnl⟩ := hNL_U14; hLe14_22.2 nmU o ho hnl
    · subst x; exact ofNL (hLe17a.trans hLe17_22)
        (let ⟨o, ho⟩ := hIn16 nmEq (by simp [pre11])
         let ⟨o', ho', _⟩ := hLe16_17a.1 nmEq o trivial ho; ⟨o', ho'⟩) hNL_eq_17a
    · subst x; exact ofNL hLe18_22 (let ⟨o, ho⟩ := hIn18 nmI (by simp [all15, pre11]); ⟨o, ho⟩)
        hNL_nmI
    · subst x; exact ofNL hLe17_22 (let ⟨o, ho⟩ := hIn17 nmL (by simp [pre11]); ⟨o, ho⟩) hNL_nmL
    · subst x; exact ofNL hLe16_22 (let ⟨o, ho⟩ := hIn16 nmMk (by simp [pre11]); ⟨o, ho⟩) hNL_nmMk
    · subst x; exact let ⟨o, ho, hnl⟩ := hNL_Q14; hLe14_22.2 nmQ o ho hnl
  have hFinish : ∀ mx, UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenvFinal false H22 mx →
      lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15 (fun () m' => Q (0#32, ()) m') mx →
      lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15 (fun () m' => Qpost (0#32, ()) m') mx := by
    intro mx hEmx hRb
    refine lkQuotRbUnwind_mono_q (univEnvAt_quotRbUnwind0_step hNd18 hAll22 hEmx hRb)
      fun m' ⟨hq, H_end, hLeEnd, hE_end⟩ => ⟨hq, fun _ => ⟨lkenvFinal, ?_, hPureOk⟩⟩
    exact univEnvAt_to_sfOpsDenEnv_quotInit rfl (hLeB_22.trans hLeEnd.to_on) hE_end
  refine lkEnvIsEntryCleanSpec_mono _ _ _ _ _ _ (univEnvAt_isEntryClean_step h27) ?_
  rintro ⟨ec, ⟨⟩⟩ m24 ⟨h28, rfl⟩; dsimp only at h28 ⊢
  by_cases hec : ec ≠ 0#32
  · rw [ite_eq_left hec] at h28 ⊢
    refine lkEnvMarkQuotClean4Spec_mono _ _ _ _ _ _ (univEnvAt_markQuotClean4_step hE23 h28) ?_
    rintro ⟨⟩ m25 ⟨h29, hE25⟩; exact hFinish m25 hE25 h29
  · rw [ite_eq_right hec] at h28 ⊢; exact hFinish m24 hE23 h28

private theorem lkEnvAddQuot_phase1b {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64}
    {HBase : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv}
    {nmQ nmMk nmL nmI : BitVec 64} {H4 : LkHeapMap} {m4 : Mem 64} {Q : Post [i32]}
    (hLeB_4 : LkHeapLeOn (HeapReach HBase Roots) HBase H4)
    (hqif : lkenv.quotInit = false) (hChkPure : lkQuotCheckEqTypePure lkenv = true)
    (hFrQ : lkenv.contains (lkStrName1 "Quot") = false)
    (hFrMk : lkenv.contains (lkStrName2 "Quot" "mk") = false)
    (hFrL : lkenv.contains (lkStrName2 "Quot" "lift") = false)
    (hFrI : lkenv.contains (lkStrName2 "Quot" "ind") = false)
    (hNd4 : ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)).Nodup)
    (hIn4 : ∀ x ∈ ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)), ∃ o, H4 x = some o)
    (hNL_Q4 : ∃ o, H4 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hNmQ4 : LiveNameIn H4 nmQ (lkStrName1 "Quot"))
    (hNmMk4 : LiveNameIn H4 nmMk (lkStrName2 "Quot" "mk"))
    (hNmL4 : LiveNameIn H4 nmL (lkStrName2 "Quot" "lift"))
    (hNmI4 : LiveNameIn H4 nmI (lkStrName2 "Quot" "ind"))
    (hE4 : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H4 m4)
    (h8 :
      let nms4 := [nmI, nmL, nmMk, nmQ]
      let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
        lkDecList rt os (fun () m'' => Q (e, ()) m'') m'
      let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
          (m' : Mem 64) : Prop :=
        lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m'' => Q (e, ()) m'') m'
      let addS := lkQuotAddConstExpSpec
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0002000200007145#64, ())
        (decErr nms4) fun nmEq =>
      lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000075#64, ())
        (decErr (nmEq :: nms4)) fun nmU =>
      lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000076#64, ())
        (decErr (nmU :: nmEq :: nms4)) fun nmV =>
      let nms7 := nmV :: nmU :: nmEq :: nms4
      lkCps lkIncSpec (nmU, ()) (fun () =>
      lkCps lkLevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
      if lvlU = 0#64 then decErr nms7 15#32 m14
      else lkCps lkIncSpec (nmV, ()) (fun () =>
      lkCps lkLevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
      if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
      else lkCps lkIncSpec (nmU, ()) (fun () =>
      lkCps lkListConsSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
      if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
      else lkCps lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
      let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
      if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
      else lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
      lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
        (decErr (ciQ :: pre11)) fun ciMk =>
      lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
        (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
      lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
        (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
      let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
      lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
      (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
        lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
          let kEnd := lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15
            (fun () m' => Q (0#32, ()) m')
          if ec ≠ 0#32 then
            lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
              (fun () => kEnd) mC
          else kEnd mC)))))))))) m17) m16)) m15)) m14))) m4) :
    let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ lkenv',
        sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame KeepMeta true m' envPtr lkenv' ∧
        lkEnvAddQuotPure lkenv = .ok lkenv')
    let nms4 := [nmI, nmL, nmMk, nmQ]
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkDecList rt os (fun () m'' => Qpost (e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
        (m' : Mem 64) : Prop :=
      lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m'' => Qpost (e, ()) m'') m'
    let addS := lkQuotAddConstExpSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
    (lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0002000200007145#64, ()) (decErr nms4) fun nmEq =>
    lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000075#64, ())
      (decErr (nmEq :: nms4)) fun nmU =>
    lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000076#64, ())
      (decErr (nmU :: nmEq :: nms4)) fun nmV =>
    let nms7 := nmV :: nmU :: nmEq :: nms4
    lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
    if lvlU = 0#64 then decErr nms7 15#32 m14
    else lkCps lkIncSpec (nmV, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
    if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
    else lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkListConsSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
    if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
    else lkCps lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
    let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
    if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
    else lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15
          (fun () m' => Qpost (0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m17) m16)) m15)) m14))) m4 := by
  dsimp only
  let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ lkenv',
      sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame KeepMeta true m' envPtr lkenv' ∧
      lkEnvAddQuotPure lkenv = .ok lkenv')
  have hDecErr : ∀ os e mx, e ≠ 0#32 → lkDecList rt os (fun () m' => Q (e, ()) m') mx →
      lkDecList rt os (fun () m' => Qpost (e, ()) m') mx := fun _ _ _ he h =>
    lkDecList_mono rt _ h fun _ hq => ⟨hq, fun h0 => absurd h0 he⟩
  have hStepNm : ∀ {H : LkHeapMap} {pre spec : BitVec 64} {preNm : LkName} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      (spec >>> 48).toNat ≤ 4 →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H mx →
      LiveNameIn H pre preNm →
      lkExpValCps lkQuotMkNameExpSpec (rt, pre, spec, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ nm m' H', nm ≠ 0#64 → H nm = none → LkHeapLeInc H H' →
        (∀ eo, H pre = some eo → ∃ eo', H' pre = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) →
        LiveNameIn H' nm (.str preNm (lkQuotPackedBytes (spec >>> 48).toNat
          (spec &&& 0xFFFFFFFF#64))) →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H' m' → kOk nm m' →
          kOk' nm m') →
      lkExpValCps lkQuotMkNameExpSpec (rt, pre, spec, ()) kErr' kOk' mx := by
    intro H pre spec preNm mx kErr kOk kErr' kOk' hbl hE hP hS hFE hFK
    dsimp only [lkExpValCps] at hS ⊢
    refine lkCps_mono lkQuotMkNameExpSpec_mono_q
      (univEnvAt_quotMkNameExp_step hbl hE hP (lkQuotMkNameExpSpec_err_ne0 hS)) ?_
    rintro ⟨ok, nm, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨h0, H', _, _, _, _, hNone, _, _, _, _, _, hLog, hNL, hLive, hE', _⟩ := hres rfl
      exact hFK nm m' H' h0 hNone hLog.1 hNL hLive hE' hbr
  refine hStepNm (by decide) hE4 (preNm := .anonymous) rfl h8 (hDecErr _)
    fun nmEq m5 H5 _ hN_Eq hLe5 _ hNmEq5 hE5 h9 => ?_
  rw [quot_str_name_eqs.2.2.2.2.1] at hNmEq5
  have hNd5 : (nmEq :: [nmI, nmL, nmMk, nmQ]).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn4 nmEq hm; (by rw [hN_Eq] at ho; cases ho), hNd4⟩
  have hIn5 : ∀ x ∈ (nmEq :: [nmI, nmL, nmMk, nmQ]), ∃ o, H5 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact (liveNameIn_heap_of_nonSc_q hNmEq5
        (by rcases hNmEq5 with ⟨_, _, ⟨_, h, _⟩, _, _⟩; exact h)).2
    · obtain ⟨o, ho⟩ := hIn4 x hx; obtain ⟨o', ho', _⟩ := hLe5.1 x o trivial ho; exact ⟨o', ho'⟩
  refine hStepNm (by decide) hE5 (preNm := .anonymous) rfl h9 (hDecErr _)
    fun nmU m6 H6 _ hN_U hLe6 _ hNmU6 hE6 h10 => ?_
  rw [quot_str_name_eqs.2.2.2.2.2.1] at hNmU6
  have hNd6 : (nmU :: nmEq :: [nmI, nmL, nmMk, nmQ]).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn5 nmU hm; (by rw [hN_U] at ho; cases ho), hNd5⟩
  have hIn6 : ∀ x ∈ (nmU :: nmEq :: [nmI, nmL, nmMk, nmQ]), ∃ o, H6 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact (liveNameIn_heap_of_nonSc_q hNmU6
        (by rcases hNmU6 with ⟨_, _, ⟨_, h, _⟩, _, _⟩; exact h)).2
    · obtain ⟨o, ho⟩ := hIn5 x hx; obtain ⟨o', ho', _⟩ := hLe6.1 x o trivial ho; exact ⟨o', ho'⟩
  refine hStepNm (by decide) hE6 (preNm := .anonymous) rfl h10 (hDecErr _)
    fun nmV m7 H7 _ hN_V hLe7 _ hNmV7 hE7 h11 => ?_
  rw [quot_str_name_eqs.2.2.2.2.2.2] at hNmV7
  let nms7 := nmV :: nmU :: nmEq :: [nmI, nmL, nmMk, nmQ]
  have hNd7 : nms7.Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn6 nmV hm; (by rw [hN_V] at ho; cases ho), hNd6⟩
  have hIn7 : ∀ x ∈ nms7, ∃ o, H7 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact (liveNameIn_heap_of_nonSc_q hNmV7
        (by rcases hNmV7 with ⟨_, _, ⟨_, h, _⟩, _, _⟩; exact h)).2
    · obtain ⟨o, ho⟩ := hIn6 x hx; obtain ⟨o', ho', _⟩ := hLe7.1 x o trivial ho; exact ⟨o', ho'⟩
  have hNmU7 := liveNameIn_mono hLe7.1 hNmU6
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE7 (liveNameIn_in_heap_or_scalar_q hNmU7) h11) ?_
  rintro ⟨⟩ m8 ⟨h12, hLog8, hNL_U, hE8, _⟩
  let H8 := H7.incAtN nmU 1
  have hNmU8 := liveNameIn_mono hLog8.1.1 hNmU7
  have hU_nl8 : ∃ o, H8 nmU = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho⟩ := hIn7 nmU (by simp [nms7]); hNL_U o ho
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hi =>
      ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
        fun _ _ hq => hi _ _ hq, fun _ _ hp => hi _ _ (hK _ _ hp)⟩)
    (univEnvAt_levelMkParam_step hE8 hNmU8 h12) ?_
  rintro ⟨lvlU, ⟨⟩⟩ m9 ⟨h13, hRes9⟩; dsimp only at h13 ⊢
  by_cases hlu0 : lvlU = 0#64
  · rw [ite_eq_left hlu0] at h13 ⊢; exact hDecErr _ _ _ (by decide) h13
  rw [ite_eq_right hlu0] at h13 ⊢
  obtain ⟨o_lu, hN_lu, _, hLog9, hLvU9, hE9, _⟩ := hRes9 hlu0
  let H9 := H8.insert lvlU o_lu
  have hLe79 : LkHeapLeInc H7 H9 := hLog8.1.trans hLog9.1
  have hNd9 : (lvlU :: nms7).Nodup := List.nodup_cons.mpr ⟨fun hm => (by
    obtain ⟨o, ho⟩ := hIn7 lvlU hm; obtain ⟨_, h8, _⟩ := hLog8.1.1 lvlU o trivial ho
    rw [hN_lu] at h8; cases h8), hNd7⟩
  have hIn9 : ∀ x ∈ (lvlU :: nms7), ∃ o, H9 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o_lu, by dsimp only [H9]; simp [LkHeapMap.insert]⟩
    · obtain ⟨o, ho⟩ := hIn7 x hx; obtain ⟨o', ho', _⟩ := hLe79.1 x o trivial ho; exact ⟨o', ho'⟩
  have hNmV9 := liveNameIn_mono hLe79.1 hNmV7
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE9 (liveNameIn_in_heap_or_scalar_q hNmV9) h13) ?_
  rintro ⟨⟩ m10 ⟨h14, hLog10, hNL_V, hE10, _⟩
  let H10 := H9.incAtN nmV 1
  have hNmV10 := liveNameIn_mono hLog10.1.1 hNmV9
  have hV_nl10 : ∃ o, H10 nmV = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho⟩ := hIn9 nmV (by simp [nms7]); hNL_V o ho
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hi =>
      ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
        fun _ _ hq => hi _ _ hq, fun _ _ hp => hi _ _ (hK _ _ hp)⟩)
    (univEnvAt_levelMkParam_step hE10 hNmV10 h14) ?_
  rintro ⟨lvlV, ⟨⟩⟩ m11 ⟨h15, hRes11⟩; dsimp only at h15 ⊢
  by_cases hlv0 : lvlV = 0#64
  · rw [ite_eq_left hlv0] at h15 ⊢; exact hDecErr _ _ _ (by decide) h15
  rw [ite_eq_right hlv0] at h15 ⊢
  obtain ⟨o_lv, hN_lv, _, hLog11, hLvV11, hE11, _⟩ := hRes11 hlv0
  let H11 := H10.insert lvlV o_lv
  have hLe9_11 : LkHeapLeInc H9 H11 := hLog10.1.trans hLog11.1
  have hNd11 : (lvlV :: lvlU :: nms7).Nodup := List.nodup_cons.mpr ⟨fun hm => (by
    obtain ⟨o, ho⟩ := hIn9 lvlV hm; obtain ⟨_, h10_, _⟩ := hLog10.1.1 lvlV o trivial ho
    rw [hN_lv] at h10_; cases h10_), hNd9⟩
  have hIn11 : ∀ x ∈ (lvlV :: lvlU :: nms7), ∃ o, H11 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o_lv, by dsimp only [H11]; simp [LkHeapMap.insert]⟩
    · obtain ⟨o, ho⟩ := hIn9 x hx; obtain ⟨o', ho', _⟩ := hLe9_11.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNmU11 := liveNameIn_mono (hLog9.1.1.trans hLe9_11.1) hNmU8
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE11 (liveNameIn_in_heap_or_scalar_q hNmU11) h15) ?_
  rintro ⟨⟩ m12 ⟨h16, hLog12, _, hE12, _⟩
  let H12 := H11.incAtN nmU 1
  have hNmU12 := liveNameIn_mono hLog12.1.1 hNmU11
  refine lkCps_mono lkListConsSpec_mono_q
    (univEnvAt_listCons_step (R_el := fun H' x p => LiveNameIn H' p x)
      (fun hle h => liveNameIn_mono hle h) hE12 hNmU12 (as := []) rfl h16) ?_
  rintro ⟨lpsU, ⟨⟩⟩ m13 ⟨h17, hRes13⟩; dsimp only at h17 ⊢
  by_cases hlpu0 : lpsU = 0#64
  · rw [ite_eq_left hlpu0] at h17 ⊢; exact hDecErr _ _ _ (by decide) h17
  rw [ite_eq_right hlpu0] at h17 ⊢
  obtain ⟨o_lpu, hN_lpu, _, hLog13, hLpsU13, hE13, _⟩ := hRes13 hlpu0
  let H13 := H12.insert lpsU o_lpu
  have hLe11_13 : LkHeapLeInc H11 H13 := hLog12.1.trans hLog13.1
  have hNd13 : (lpsU :: lvlV :: lvlU :: nms7).Nodup := List.nodup_cons.mpr ⟨fun hm => (by
    obtain ⟨o, ho⟩ := hIn11 lpsU hm; obtain ⟨_, h12_, _⟩ := hLog12.1.1 lpsU o trivial ho
    rw [hN_lpu] at h12_; cases h12_), hNd11⟩
  have hIn13 : ∀ x ∈ (lpsU :: lvlV :: lvlU :: nms7), ∃ o, H13 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o_lpu, by dsimp only [H13]; simp [LkHeapMap.insert]⟩
    · obtain ⟨o, ho⟩ := hIn11 x hx; obtain ⟨o', ho', _⟩ := hLe11_13.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNmU13 := liveNameIn_mono hLog13.1.1 hNmU12
  have hNmV13 := liveNameIn_mono (hLog11.1.1.trans hLe11_13.1) hNmV10
  refine lkCps_mono lkQuotMkLpsUVSpec_mono_q (univEnvAt_quotMkLpsUV_step hE13 hNmU13 hNmV13 h17) ?_
  rintro ⟨lpsUV, ⟨⟩⟩ m14 ⟨h18, hRes14⟩; dsimp only at h18 ⊢
  let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
  by_cases hlpuv0 : lpsUV = 0#64
  · rw [ite_eq_left hlpuv0] at h18 ⊢; exact hDecErr _ _ _ (by decide) h18
  rw [ite_eq_right hlpuv0] at h18 ⊢
  obtain ⟨H14, hN_lpuv, hLe13_14, hLpsUV14, hE14⟩ := hRes14 hlpuv0
  have hN_lpuv' : H13 lpsUV = none := hN_lpuv
  have hNd14 : pre11.Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn13 lpsUV hm; (by rw [hN_lpuv'] at ho; cases ho), hNd13⟩
  have hIn14 : ∀ x ∈ pre11, ∃ o, H14 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hLpsUV14 with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn13 x hx; obtain ⟨o', ho', _⟩ := hLe13_14.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hLe4_14 : LkHeapLeInc H4 H14 :=
    hLe5.trans (hLe6.trans (hLe7.trans (hLe79.trans (hLe9_11.trans (hLe11_13.trans hLe13_14)))))
  have hLe9_14 : LkHeapLeInc H9 H14 := hLe9_11.trans (hLe11_13.trans hLe13_14)
  have hLe11_14 : LkHeapLeInc H11 H14 := hLe11_13.trans hLe13_14
  have hLvU14 := liveLevelIn_mono hLe9_14.1 hLvU9
  have hLvV14 := liveLevelIn_mono hLe11_14.1 hLvV11
  have hLpsU14 := liveLpsIn_mono hLe13_14.1 hLpsU13
  have hNmQ14 := liveNameIn_mono hLe4_14.1 hNmQ4
  have hNmMk14 := liveNameIn_mono hLe4_14.1 hNmMk4
  have hNmL14 := liveNameIn_mono hLe4_14.1 hNmL4
  have hNmI14 := liveNameIn_mono hLe4_14.1 hNmI4
  have hNmEq14 := liveNameIn_mono
    (hLe6.trans (hLe7.trans (hLe79.trans (hLe9_11.trans (hLe11_13.trans hLe13_14))))).1 hNmEq5
  have hLeB_14 : LkHeapLeOn (HeapReach HBase Roots) HBase H14 := hLeB_4.trans hLe4_14.1.to_on
  have hNL_V14 : ∃ o, H14 nmV = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hV_nl10; (hLog11.1.trans hLe11_14).2 nmV o ho hnl
  have hNL_U14 : ∃ o, H14 nmU = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hU_nl8; (hLog9.1.trans hLe9_14).2 nmU o ho hnl
  have hNL_Q14 : ∃ o, H14 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hNL_Q4; hLe4_14.2 nmQ o ho hnl
  exact lkEnvAddQuot_phase2 hLeB_14 hqif hChkPure hFrQ hFrMk hFrL hFrI
    hNd14 hIn14 hNL_V14 hNL_U14 hNL_Q14 hLvU14 hLvV14 hLpsU14 hLpsUV14
    hNmQ14 hNmMk14 hNmL14 hNmI14 hNmEq14 hE14 h18

private theorem lkEnvAddQuot_ok_step {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64}
    {HBase : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {m : Mem 64} {Q : Post [i32]}
    (hExt : AddDeclCoreExtCompat Γext) (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hqif : lkenv.quotInit = false)
    (hEnvDen : sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame KeepMeta true m envPtr
      lkenv)
    (hSpec : lkEnvAddQuotSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1) (rt, pool, envPtr, ()) m Q
      (fun _ _ _ _ => False)) :
    lkEnvAddQuotSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1) (rt, pool, envPtr, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → ∃ lkenv',
          sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame KeepMeta true m' envPtr lkenv' ∧
          lkEnvAddQuotPure lkenv = .ok lkenv'))
      (fun _ _ _ _ => False) := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ lkenv',
      sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame KeepMeta true m' envPtr lkenv' ∧
      lkEnvAddQuotPure lkenv = .ok lkenv')
  have hErrQ : ∀ e mx, e ≠ 0#32 → Q (e, ()) mx → Qpost (e, ()) mx := fun _ _ he hq =>
    ⟨hq, fun h0 => absurd h0 he⟩
  have hDecErr : ∀ os e mx, e ≠ 0#32 → lkDecList rt os (fun () m' => Q (e, ()) m') mx →
      lkDecList rt os (fun () m' => Qpost (e, ()) m') mx := fun _ _ _ he h =>
    lkDecList_mono rt _ h fun _ hq => hErrQ _ _ he hq
  have hStepNm : ∀ {H : LkHeapMap} {pre spec : BitVec 64} {preNm : LkName} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      (spec >>> 48).toNat ≤ 4 →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H mx →
      LiveNameIn H pre preNm →
      lkExpValCps lkQuotMkNameExpSpec (rt, pre, spec, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ nm m' H', nm ≠ 0#64 → H nm = none → LkHeapLeInc H H' →
        (∀ eo, H pre = some eo → ∃ eo', H' pre = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) →
        LiveNameIn H' nm (.str preNm (lkQuotPackedBytes (spec >>> 48).toNat
          (spec &&& 0xFFFFFFFF#64))) →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H' m' → kOk nm m' →
          kOk' nm m') →
      lkExpValCps lkQuotMkNameExpSpec (rt, pre, spec, ()) kErr' kOk' mx := by
    intro H pre spec preNm mx kErr kOk kErr' kOk' hbl hE hP hS hFE hFK
    dsimp only [lkExpValCps] at hS ⊢
    refine lkCps_mono lkQuotMkNameExpSpec_mono_q
      (univEnvAt_quotMkNameExp_step hbl hE hP (lkQuotMkNameExpSpec_err_ne0 hS)) ?_
    rintro ⟨ok, nm, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨h0, H', _, _, _, _, hNone, _, _, _, _, _, hLog, hNL, hLive, hE', _⟩ := hres rfl
      exact hFK nm m' H' h0 hNone hLog.1 hNL hLive hE' hbr
  have hStepFresh : ∀ {H : LkHeapMap} {nm : BitVec 64} {nmVal : LkName} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : Mem 64 → Prop},
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H mx → LiveNameIn H nm nmVal →
      lkExpVoidCps lkQuotCheckFreshSpec (rt, pool, envPtr, nm, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (lkenv.contains nmVal = false → kOk mx → kOk' mx) →
      lkExpVoidCps lkQuotCheckFreshSpec (rt, pool, envPtr, nm, ()) kErr' kOk' mx := by
    intro H nm nmVal mx kErr kOk kErr' kOk' hE hNm hS hFE hFK
    dsimp only [lkExpVoidCps] at hS ⊢
    refine lkCps_mono lkQuotCheckFreshSpec_mono_q
      (univEnvAt_quotCheckFresh_step hE hNm (lkQuotCheckFreshSpec_err_ne0 hS)) ?_
    rintro ⟨ok, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨rfl, hcf⟩ := hres rfl; exact hFK hcf hbr
  obtain ⟨H0, hLeB_0, hEnv0⟩ := denEnv_to_univEnvAt_exact hKmF hqif hEnvDen
  unfold lkEnvAddQuotSpec lkLeanEnvAddQuotSpec at hSpec ⊢
  dsimp only [lkCps] at hSpec ⊢
  by_cases hbad : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErrQ _ _ (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  dsimp only [lkEnvIsQuotInitSpec] at hSpec ⊢
  rcases hSpec with ⟨q, up, Rq, hmq, hbrQ⟩
  have hQ0 : (q &&& 1#32) = 0#32 ∧ up = 0#64 := by
    obtain ⟨_, _, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, _, _,
      _, _, _, _, _, hqi0, _, _, _, _, _, _, _, _, _, hmem0⟩ := univEnvAt_unpack_mem hEnv0
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2; dsimp only [lkEnvFullMem, lkEnvStructMem] at hf2
    have hqEq : q = qi0 := by
      have l1 := loadVal_cell (t := i32) (by decide) (by rwa [sep_assoc] at hmq)
      have h3 : ∃ F3, (cell (t := i32) (envPtr + 32#64) qi0 ⋆ F3) m := by sep_pick hf2
      obtain ⟨F3, hf3⟩ := h3
      have l2 := loadVal_cell (t := i32) (by decide) hf3
      rw [l1] at l2; exact Option.some.inj l2
    have huEq : up = 0#64 := upCell64_det (by sep_pick hmq) (by sep_pick hf2)
    subst hqEq huEq; rw [hqif] at hqi0; exact ⟨by simpa using hqi0, rfl⟩
  refine ⟨q, up, Rq, hmq, ?_⟩
  rw [ite_eq_right (Classical.not_not.mpr hQ0.1), ite_eq_left hQ0.2] at hbrQ ⊢
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at hbrQ ⊢
  dsimp only [lkExpVoidCps] at hbrQ ⊢
  refine lkCps_mono (lkLeanCheckEqTypeSpec_mono_q (cSpec_mono Γb "lk_expr_eqv" t4 [i32])
      (cSpec_mono Γb "lk_env_find_rt" t4 t1))
    (univEnvAt_leanCheckEqType_step hExt hEnv0 hbrQ) ?_
  rintro ⟨okChk, errChk, ⟨⟩⟩ mChk ⟨hChk, hErrChk, hResChk⟩; dsimp only at hChk ⊢
  cases okChk
  · rw [ite_eq_left rfl] at hChk ⊢; exact hErrQ _ _ (hErrChk rfl) hChk
  rw [ite_eq_right (by decide : ¬ true = false)] at hChk ⊢
  obtain ⟨Hc, hLe0c, hEnvC_, hChkPure⟩ := hResChk rfl
  have hEnvC : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false Hc mChk :=
    univEnvAt_drop_exact hEnvC_
  refine hStepNm (by decide) hEnvC (preNm := .anonymous) rfl hChk hErrQ
    fun nmQ m1 H1 _ hN_Q hLe1 _ hNmQ1 hE1 h1 => ?_
  rw [quot_str_name_eqs.1] at hNmQ1
  have hQ_in1 : ∃ o, H1 nmQ = some o := (liveNameIn_heap_of_nonSc_q hNmQ1 (by
    rcases hNmQ1 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
  refine hStepNm (by decide) hE1 hNmQ1 h1 (hDecErr _)
    fun nmMk m2 H2 _ hN_Mk hLe2 hNL_Q hNmMk2 hE2 h2 => ?_
  rw [quot_str_name_eqs.2.1] at hNmMk2
  have hQ_nl2 : ∃ o, H2 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho⟩ := hQ_in1; hNL_Q o ho
  have hMk_in2 : ∃ o, H2 nmMk = some o := (liveNameIn_heap_of_nonSc_q hNmMk2 (by
    rcases hNmMk2 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
  have hNd2 : ([nmMk, nmQ] : List (BitVec 64)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    have := List.mem_singleton.mp hm; obtain ⟨o, ho⟩ := hQ_in1; rw [← this, hN_Mk] at ho; cases ho
  have hNmQ2 := liveNameIn_mono hLe2.1 hNmQ1
  refine hStepNm (by decide) hE2 hNmQ2 h2 (hDecErr _)
    fun nmL m3 H3 _ hN_L hLe3 _ hNmL3 hE3 h3 => ?_
  rw [quot_str_name_eqs.2.2.1] at hNmL3
  have hL_in3 : ∃ o, H3 nmL = some o := (liveNameIn_heap_of_nonSc_q hNmL3 (by
    rcases hNmL3 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
  have hIn2_3 : ∀ x ∈ ([nmMk, nmQ] : List (BitVec 64)), ∃ o, H2 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hMk_in2
    · exact (List.mem_singleton.mp hx) ▸ let ⟨o, ho, _⟩ := hQ_nl2; ⟨o, ho⟩
  have hNd3 : ([nmL, nmMk, nmQ] : List (BitVec 64)).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn2_3 nmL hm; (by rw [hN_L] at ho; cases ho), hNd2⟩
  have hNmQ3 := liveNameIn_mono hLe3.1 hNmQ2
  refine hStepNm (by decide) hE3 hNmQ3 h3 (hDecErr _)
    fun nmI m4 H4 _ hN_I hLe4 _ hNmI4 hE4 h4 => ?_
  rw [quot_str_name_eqs.2.2.2.1] at hNmI4
  have hI_in4 : ∃ o, H4 nmI = some o := (liveNameIn_heap_of_nonSc_q hNmI4 (by
    rcases hNmI4 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
  have hIn3 : ∀ x ∈ ([nmL, nmMk, nmQ] : List (BitVec 64)), ∃ o, H3 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hL_in3
    · obtain ⟨o, ho⟩ := hIn2_3 x hx; obtain ⟨o', ho', _⟩ := hLe3.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNd4 : ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn3 nmI hm; (by rw [hN_I] at ho; cases ho), hNd3⟩
  have hIn4 : ∀ x ∈ ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)), ∃ o, H4 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hI_in4
    · obtain ⟨o, ho⟩ := hIn3 x hx; obtain ⟨o', ho', _⟩ := hLe4.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNmQ4 := liveNameIn_mono hLe4.1 hNmQ3
  have hNmMk4 := liveNameIn_mono (hLe3.1.trans hLe4.1) hNmMk2
  have hNmL4 := liveNameIn_mono hLe4.1 hNmL3
  have hLeB_4 : LkHeapLeOn (HeapReach HBase Roots) HBase H4 :=
    hLeB_0.trans (hLe0c.trans (hLe1.1.trans (hLe2.1.trans (hLe3.1.trans hLe4.1)))).to_on
  have hNL_Q4 : ∃ o, H4 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hQ_nl2; (hLe3.trans hLe4).2 nmQ o ho hnl
  refine hStepFresh hE4 hNmQ4 h4 (hDecErr _) fun hFrQ h5 =>
    hStepFresh hE4 hNmMk4 h5 (hDecErr _) fun hFrMk h6 =>
    hStepFresh hE4 hNmL4 h6 (hDecErr _) fun hFrL h7 =>
    hStepFresh hE4 hNmI4 h7 (hDecErr _) fun hFrI h8 =>
      lkEnvAddQuot_phase1b hLeB_4 hqif hChkPure hFrQ hFrMk hFrL hFrI
        hNd4 hIn4 hNL_Q4 hNmQ4 hNmMk4 hNmL4 hNmI4 hE4 h8


public section

/-- Complete `QuotHeapFaithful` proof on `sfOpsLkHeapDenFramedWf ... true` (`quot_flag_faithful` +
`quot_install_faithful`), supporting normal ST refcounts, live `opsPtr`/`envPtr`/`ExtFrame`,
big-Nat `.mpz`, `0` `StickyHeap`, `0` `sorry`, `0` `maxHeartbeats`, `<= std3`. -/
theorem sfOpsDen_quotHeapFaithful {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {env : Spec.VEnv} {lps : List LkName} {lkenv : LkEnv}
    (hExt : AddDeclCoreExtCompat Γext) (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta) :
    QuotHeapFaithful
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lps true)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1)
      rt pool envPtr lkenv where
  quot_flag_faithful := fun {m} {Q} hEnv hQi => by
    dsimp only [lkEnvIsQuotInitSpec] at hQi ⊢
    rcases hQi with ⟨q, up, Rq, hmq, hbr⟩
    rcases hEnv with ⟨H, errBuf, pad, F, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
      _, _, hsep, _⟩
    have h1 : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
      have e : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
        (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
      exact e ▸ hsep
    obtain ⟨mS, mR, huS, hdS, hS, _⟩ := sep_iff.mp h1
    rcases hS with ⟨_, _, _, _, _, _, _, _, hqi0, _, _, _, _, _, _, _, _, _, hmS⟩
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      have hmFull : ((MultiHeapInv rt _ _ ⋆ lkRtMetaMem rt _ ⋆ lkHeapObjsMem H _ ⋆
          LkDelStackIdleMem _ _ ⋆
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
           (if cap0 = 0#64 then emp
            else lkEnvSlots es0 slots0 ⋆
                 region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                   (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆ Eq mR) m :=
        sep_iff.mpr ⟨mS, mR, huS, hdS, hmS, rfl⟩
      sep_pick hmFull
    obtain ⟨F2, hf2⟩ := h2; dsimp only [lkEnvFullMem, lkEnvStructMem] at hf2
    have hqEq : q = qi0 := by
      have l1 := loadVal_cell (t := i32) (by decide) (by rwa [sep_assoc] at hmq)
      have h3 : ∃ F3, (cell (t := i32) (envPtr + 32#64) qi0 ⋆ F3) m := by sep_pick hf2
      obtain ⟨F3, hf3⟩ := h3
      have l2 := loadVal_cell (t := i32) (by decide) hf3
      rw [l1] at l2; exact Option.some.inj l2
    have huEq : up = 0#64 := upCell64_det (by sep_pick hmq) (by sep_pick hf2)
    subst hqEq huEq
    refine ⟨q, 0#64, Rq, hmq, ?_⟩
    by_cases h1 : (q &&& 1#32) ≠ 0#32
    · rw [ite_eq_left h1] at hbr ⊢
      have hqt : lkenv.quotInit = true := by rw [← hqi0]; simp [h1]
      exact ⟨hbr, rfl, ⟨fun _ => hqt, fun _ => by decide⟩⟩
    · rw [ite_eq_right h1, ite_eq_left rfl] at hbr ⊢
      have hqf : lkenv.quotInit = false := by rw [← hqi0]; simp [Classical.not_not.mp h1]
      exact ⟨hbr, rfl, ⟨fun h => absurd rfl h, fun h => Bool.noConfusion (hqf.symm.trans h)⟩⟩
  quot_install_faithful hqif := fun hEnv hAddQ => lkEnvAddQuot_ok_step hExt hKmF hqif hEnv hAddQ

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfOpsDen_quotHeapFaithful

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuot

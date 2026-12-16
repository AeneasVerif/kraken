/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Env.Inductive
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Wave 4b `c0++1` `Env/Inductive` & `C0pp1Prelude` WP Expansion (`Env/InductiveWp4.lean`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) FrameCalc V2.10 WP expansion for Wave 4 `c0++1` functions:
1. **`lk_env_erase_vec`** (`Env/C0pp1Prelude.lean`) + live-hash-table rollback soundness bridge
   `lk_env_erase_vec_rollback_sound` (`→ lkEnvRollbackPure_restores`),
2. **Outlined RAII & Collector `c0++1` Methods**: `lk_ind_objvec_delete`, `lk_ind_lctx_delete`,
   `lean__add_inductive_fn__collect_Cs`, `lean__add_inductive_fn__collect_minor_premises`,
3. **Closed `204`-Function `ModuleOk` Certificate** (`lkIndWp4CertMod_moduleOk`,
   `lkIndWp4CertUnit`),
4. **ALL `6/6` `add_inductive_fn` `Func.wpRoInd` Indirect-Call TC Bridges** (`whnf`, `infer_type`,
   `tc_check`, `ensure_sort`, `ensure_type`, `is_def_eq`) + live `check_positivity` composition,
5. **Higher-Level `c0++1` `add_inductive_fn` & Pre-Check WPs** + `Func.wp`-backed
   `lean__add_inductive_fn__init_projs_eta_wp_sound` soundness bridge,
6. **Concrete Finite `Mem 64` Non-Vacuity Witnesses** + unified `LkIndWp4Cert` + `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
  LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
  LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
  LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
  LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
  LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
  LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.Spec
  LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
  LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
  LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2 LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.Environment
  LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude LeanQbe.T.Examples.LeanKernel.Env.Spec
  LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
  LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
  LeanQbe.T.Examples.LeanKernel.Env.Inductive LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
  LeanQbe.T.Examples.LeanKernel.Env.InductiveWp LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
  LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
  LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
  LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs LeanQbe.T.Examples.LeanKernel.Spec
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveWp4 leaked forbidden imports: {bad.toList}"

/-! ## 1. `lk_env_erase_vec` (`Env/C0pp1Prelude`) + Live Rollback Soundness Bridge -/

public section

/-- Exact WP contract for `lk_env_erase_vec(rt, pool, env, names)` (`Env/C0pp1Prelude.lean`). -/
@[expose] def lkEnvEraseVecSpec : Spec [i64, i64, i64, i64] [] :=
  fun (rt, pool, env, names, ()) m Q _ =>
    if env = 0#64 ∨ names = 0#64 then Q () m
    else
      ∃ (data sz cap : BitVec 64),
        if data = 0#64 then
          (∃ R, (lkIndObjVecMem names 0#64 sz cap ⋆ R) m) ∧ Q () m
        else
          ∃ (xs : List (BitVec 64)),
            xs.length = sz.toNat ∧ sz.toNat * 8 < 2 ^ 64 ∧
            lkIndRollbackEraseChain rt pool env
              (fun m' => ∃ Rk, (lkIndObjVecMem names data sz cap ⋆ lkU64Array data xs ⋆ Rk) m')
              xs.reverse m (fun m1 => Q () m1)

theorem lk_env_erase_vec_wp (Γ : Env) (hErase : Γ.Has "lk_env_erase" lkEnvEraseCoreSpec) :
    ∀ xs m Q X, lkEnvEraseVecSpec xs m Q X → Func.wp Γ lk_env_erase_vec.body xs m Q X := by
  dsimp [lk_env_erase_vec]; rintro ⟨rt, pool, env, names, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_erase_vec_body; dsimp only [lkEnvEraseVecSpec] at hspec
  by_cases h0 : env = 0#64 ∨ names = 0#64
  · rw [ite_eq_left h0] at hspec
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      sym => fsteps
  rw [ite_eq_right h0] at hspec
  have henv : env ≠ 0#64 := fun h => h0 (Or.inl h)
  have hnm : names ≠ 0#64 := fun h => h0 (Or.inr h)
  rcases hspec with ⟨data, sz, cap, hbr⟩
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hbr; subst hd; rcases hbr with ⟨⟨R, hm⟩, hQ⟩
    unfold lkIndObjVecMem at hm; sym => fsteps
  rw [ite_eq_right hd] at hbr; rcases hbr with ⟨xs, hlen, hfit, hErCh⟩
  let Keep : Mem 64 → Prop := fun m' =>
    ∃ Rk, (lkIndObjVecMem names data sz cap ⋆ lkU64Array data xs ⋆ Rk) m'
  have hK0 : Keep m := by
    cases hr : xs.reverse with
    | nil => rw [hr] at hErCh; exact hErCh.1
    | cons _ _ => rw [hr] at hErCh; exact hErCh.1
  rcases hK0 with ⟨R0, hm0⟩; unfold lkIndObjVecMem at hm0
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64]) (α := BitVec 64)
      (fun k => (k, ())) (fun k => k.toNat) (fun k => k.toNat ≤ sz.toNat)
      (fun k m1 => lkIndRollbackEraseChain rt pool env Keep ((xs.take k.toNat).reverse) m1
        (fun m2 => Q () m2))
      emp (fun _L hL => hL sz m (Nat.le_refl _) (by
        rw [sep_emp, ← hlen, List.take_length]; exact hErCh))
      fun _L k m1 hkle hInv ih => ?_
    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hkle hInv ⊢
    by_cases hpos : 0 < k.toNat
    · have hgt : (0#64 : BitVec 64).ult k = true := by simp [BitVec.ult, hpos]
      have hkSub : (k - 1#64).toNat = k.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
          show (1#64 : BitVec 64).toNat = 1 from rfl]
      have htk : (xs.take k.toNat).reverse =
          (xs[k.toNat - 1]'(by omega)) :: (xs.take (k.toNat - 1)).reverse := by
        have h1 : k.toNat = (k.toNat - 1) + 1 := by omega
        conv => lhs; rw [h1, List.take_add_one, List.getElem?_eq_getElem (by omega)]
        simp
      rw [htk] at hInv; unfold lkIndRollbackEraseChain at hInv
      rcases hInv with ⟨⟨Rk, hmK⟩, hErStep⟩
      have hm8 : (k - 1#64) * 8#64 = BitVec.ofNat 64 ((k.toNat - 1) * 8) := by
        rw [bv64_mul8_ofNat (k - 1#64) (by rw [hkSub]; omega), hkSub]
      have hsp := lkU64Array_split data xs (k.toNat - 1) (by omega)
      have hmEl : (cell64 names data ⋆ cell64 (data + (k - 1#64) * 8#64)
          (xs[k.toNat - 1]'(by omega)) ⋆
          (cell64 (names + 8#64) sz ⋆ cell64 (names + 16#64) cap ⋆
           lkU64Array data (xs.take (k.toNat - 1)) ⋆
           lkU64Array (data + BitVec.ofNat 64 (((k.toNat - 1) + 1) * 8))
             (xs.drop ((k.toNat - 1) + 1)) ⋆ Rk)) m1 := by
        rw [hm8]; unfold lkIndObjVecMem at hmK; rw [hsp] at hmK; framecalc using hmK
      clear hmK hm0
      sym => fsteps; ftactic =>
        refine wp_call_m hErase lkEnvEraseCoreSpec_mono hErStep fun _ m2 hNext => ?_
        have hgo := ih (k - 1#64) m2 (by rw [hkSub]; omega) (by rw [hkSub]; omega)
          (by rw [sep_emp, hkSub]; exact hNext)
        clear ih; sym => fsteps
    · have hgt : (0#64 : BitVec 64).ult k = false := by simp [BitVec.ult, hpos]
      have hk0 : k.toNat = 0 := by omega
      rw [hk0] at hInv; simp only [List.take_zero, List.reverse_nil] at hInv
      unfold lkIndRollbackEraseChain at hInv; rcases hInv with ⟨_, hQ0⟩; clear ih; sym => fsteps

/-- **Live-Hash-Table Rollback Bridge (`lk_env_erase_vec` → `lkEnvRollbackPure_restores`)**:
Executing `lk_env_erase_vec(rt, pool, env, names)` on a live `LkEnv` hash table refining
`lkEnvAddAll env0 addedCIs` erases every added constant in reverse order and restores
`LkEnvSlotsRefines slotsF kns cinfoAt cap env0`
(`∀ nm, lkEnvSlotsLookup ... nm = env0.find? nm`). -/
theorem lk_env_erase_vec_rollback_sound (Γ : Env)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseCoreSpec)
    {rt pool env names es cap len tombs ver upEnv upGen addData addSz addCap : BitVec 64}
    {qi tl : BitVec 32} {NatAt : BitVec 64 → Nat → Prop}
    {kns : Nat → Option LkName} {cinfoAt : Nat → Option LkConstInfo}
    {slots0 : List LkEnvSlot} {added : List (BitVec 64)}
    {env0 : LkEnv} {addedCIs : List LkConstInfo}
    {m : Mem 64} {Q : List LkEnvSlot → Mem 64 → Prop}
    (henv0 : env ≠ 0#64) (hnames0 : names ≠ 0#64) (hdata0 : addData ≠ 0#64)
    (hfresh : ∀ ci ∈ addedCIs, env0.find? ci.name = none)
    (hLenA : added.length = addSz.toNat) (hFitA : addSz.toNat * 8 < 2 ^ 64)
    (hPairsLen : added.length = addedCIs.length)
    (hChain : lkIndLiveRollbackChain rt pool env es cap qi tl upEnv upGen NatAt kns cinfoAt
      (fun m' => ∃ Rk, (lkIndObjVecMem names addData addSz addCap ⋆
        lkU64Array addData added ⋆ Rk) m')
      (added.zip (addedCIs.map LkConstInfo.name)).reverse
      len tombs ver slots0 (lkEnvAddAll env0 addedCIs) m (fun slotsF _ m1 => Q slotsF m1)) :
    Func.wp Γ lk_env_erase_vec.body (rt, pool, env, names, ()) m
      (fun () mEnd => ∃ slotsF : List LkEnvSlot, Q slotsF mEnd ∧
        LkEnvSlotsRefines slotsF kns cinfoAt cap env0 ∧
        ∀ nm : LkName, lkEnvSlotsLookup slotsF kns cinfoAt cap nm = env0.find? nm)
      (fun _ _ _ _ => False) := by
  let KeepA : Mem 64 → Prop := fun m' =>
    ∃ Rk, (lkIndObjVecMem names addData addSz addCap ⋆ lkU64Array addData added ⋆ Rk) m'
  have hStep : ∀ (ps : List (BitVec 64 × LkName)) (qi0 : BitVec 32) (l t v : BitVec 64)
      (sl : List LkEnvSlot) (ce : LkEnv) (m0 : Mem 64)
      (Qrb : List LkEnvSlot → LkEnv → Mem 64 → Prop) (Qend : Mem 64 → Prop),
      lkIndLiveRollbackChain rt pool env es cap qi0 tl upEnv upGen NatAt kns cinfoAt KeepA
        ps l t v sl ce m0 Qrb →
      (∀ slF m1, Qrb slF (lkEnvRollbackPure ce (ps.map Prod.snd)) m1 →
        LkEnvSlotsRefines slF kns cinfoAt cap (lkEnvRollbackPure ce (ps.map Prod.snd)) →
        Qend m1) →
      lkIndRollbackEraseChain rt pool env KeepA (ps.map Prod.fst) m0 Qend := by
    intro ps; induction ps with
    | nil => intro _ _ _ _ sl _ m0 _ _ ⟨hK, hRef, hQ⟩ hCont; exact ⟨hK, hCont sl m0 hQ hRef⟩
    | cons hd rest ih =>
      rcases hd with ⟨nmPtr, qnm⟩
      intro qi0 l t v sl ce m0 Qrb Qend
        ⟨hK, henv0', hnm0, hcap0, hes0, hpow, hclt, hsl, hRef, hC, hD, hNm, hMeta, R, hmE, hM⟩ hCont
      refine ⟨hK, ?_⟩; dsimp only [lkCps, lkEnvEraseCoreSpec]
      rw [ite_eq_right (not_or.mpr ⟨henv0', hnm0⟩)]
      refine ⟨es, cap, l, t, qi0, tl, v, upEnv, upGen, R, ?_⟩
      rw [ite_eq_right (not_or.mpr ⟨hcap0, hes0⟩)]
      refine ⟨NatAt, sl, kns, qnm, hpow, hclt, hsl, hmE, hC, hD, hNm, hMeta, ?_⟩
      cases hfs : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat with
      | none => rw [hfs] at hM; exact ih qi0 l t v sl (ce.erase qnm) m0 Qrb Qend hM hCont
      | some j =>
        rw [hfs] at hM; intro m1 hm1
        exact lkCps_mono lkDecCoreSpec_mono (hM m1 hm1) fun _ _ h2 =>
          lkCps_mono lkDecCoreSpec_mono h2 fun _ m3 h3 =>
            ih _ (l - 1#64) (t + 1#64) (v + 1#64) (sl.set j LkEnvSlot.tomb) (ce.erase qnm)
              m3 Qrb Qend h3 hCont
  have hMapFst : ((added.zip (addedCIs.map LkConstInfo.name)).reverse).map Prod.fst =
      added.reverse := by rw [List.map_reverse, List.map_fst_zip (by simp [hPairsLen])]
  have hMapSnd : ((added.zip (addedCIs.map LkConstInfo.name)).reverse).map Prod.snd =
      (addedCIs.map LkConstInfo.name).reverse := by
    rw [List.map_reverse, List.map_snd_zip (by simp [hPairsLen])]
  apply lk_env_erase_vec_wp Γ hErase
  dsimp only [lkEnvEraseVecSpec]; rw [ite_eq_right (not_or.mpr ⟨henv0, hnames0⟩)]
  refine ⟨addData, addSz, addCap, ?_⟩; rw [ite_eq_right hdata0]
  refine ⟨added, hLenA, hFitA, ?_⟩; rw [← hMapFst]
  refine hStep _ qi len tombs ver slots0 (lkEnvAddAll env0 addedCIs) m _ _ hChain ?_
  intro slotsF m1 hQ hRefF
  rw [hMapSnd] at hRefF
  have hRef0 : LkEnvSlotsRefines slotsF kns cinfoAt cap env0 :=
    ⟨hRefF.1, fun nm => (hRefF.2 nm).trans (lkEnvRollbackPure_restores env0 addedCIs hfresh nm)⟩
  exact ⟨slotsF, hQ, hRef0, hRef0.2⟩

end

/-! ## 2. Outlined RAII & Collector `c0++1` Methods (`4` Closed `ModuleOk` Functions) -/

private theorem lkIndObjVecDestroySpec_mono4 : SpecMono lkIndObjVecDestroySpec := by
  have hDecCh : ∀ rt K xs m (Q1 Q2 : Mem 64 → Prop),
      lkIndDecListKeep rt K xs m Q1 → (∀ m', Q1 m' → Q2 m') →
      lkIndDecListKeep rt K xs m Q2 := by
    intro rt K xs; induction xs with
    | nil => intro m Q1 Q2 ⟨hk, hq⟩ himp; exact ⟨hk, himp _ hq⟩
    | cons x rest ih =>
      intro m Q1 Q2 ⟨hk, hs⟩ himp
      exact ⟨hk, lkCps_mono lkDecCoreSpec_mono hs fun _ m1 h1 => ih m1 Q1 Q2 h1 himp⟩
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIndObjVecDestroySpec] at h ⊢
  by_cases hv : v = 0#64; · rw [ite_eq_left hv] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hv] at h ⊢; rcases h with ⟨data, sz, cap, hbr⟩; refine ⟨data, sz, cap, ?_⟩
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hbr ⊢; rcases hbr with ⟨R, hm, hk⟩
    exact ⟨R, hm, fun m1 hm1 => himp _ _ (hk m1 hm1)⟩
  · rw [ite_eq_right hd] at hbr ⊢; rcases hbr with ⟨xs, ac, h1, h2, h3, hch⟩
    refine ⟨xs, ac, h1, h2, h3, hDecCh _ _ _ _ _ _ hch fun m1 ⟨regs, live, R1, hl, hm1, hk⟩ =>
      ⟨regs, live, R1, hl, hm1, fun r' m2 hg hm2 => himp _ _ (hk r' m2 hg hm2)⟩⟩

private theorem lkLctxDestroySpec_mono4 : SpecMono lkLctxDestroySpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h, n, p, R, hm, hk⟩ himp
  exact ⟨h, n, p, R, hm,
    fun m1 hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ _ => himp _ _⟩

private theorem lkIndObjVecPushOwnedSpec_mono4 : SpecMono lkIndObjVecPushOwnedSpec := by
  rintro ⟨rt, v, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨data, sz, cap, R, hm, hbr⟩ himp
  refine ⟨data, sz, cap, R, hm, ?_⟩
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at hbr ⊢
    let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
    by_cases hof : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
    · rw [ite_eq_left hof] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ h => himp _ _ h
    · rw [ite_eq_right hof] at hbr ⊢
      have hA : ∀ raw m1,
          (if raw = 0#64 then lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q1 (0#32, ()) m2) m1
           else ∃ old R1, (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆ cell64 (raw + sz * 8#64) o ⋆ R1) m2 →
               Q1 (1#32, ()) m2) →
          (if raw = 0#64 then lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q2 (0#32, ()) m2) m1
           else ∃ old R1, (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆ cell64 (raw + sz * 8#64) o ⋆ R1) m2 →
               Q2 (1#32, ()) m2) := by
        intro raw m1 h1
        by_cases hr : raw = 0#64
        · rw [ite_eq_left hr] at h1 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h1 fun _ _ h => himp _ _ h
        · rw [ite_eq_right hr] at h1 ⊢
          rcases h1 with ⟨old, R1, hm1, hk1⟩
          exact ⟨old, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩
      by_cases hd : data = 0#64
      · rw [ite_eq_left hd] at hbr ⊢
        exact lkCps_mono c0MheapMallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 h1 => hA raw m1 h1
      · rw [ite_eq_right hd] at hbr ⊢
        exact lkCps_mono c0MheapReallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 h1 => hA raw m1 h1
  · rw [ite_eq_right hsc] at hbr ⊢
    rcases hbr with ⟨old, R1, hm1, hk1⟩
    exact ⟨old, R1, hm1, fun m1 hm1' => himp _ _ (hk1 m1 hm1')⟩

private theorem lkIndObjVecPushBorrowedSpec_mono4 : SpecMono lkIndObjVecPushBorrowedSpec :=
  fun _ _ _ _ _ _ h himp =>
    lkCps_mono lkIncSpec_mono h fun () _ h1 =>
      lkCps_mono lkIndObjVecPushOwnedSpec_mono4 h1 fun r m' hr => himp r m' hr

private theorem bv64_add1_lt4 {i hi : BitVec 64} (hlt : i.toNat < hi.toNat) :
    (i + 1#64).toNat = i.toNat + 1 := by
  have := hi.isLt
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

public section

/-- Exact WP contract for `lk_ind_objvec_delete(rt, v)` (`IndVecBox` destructor). -/
@[expose] def lkIndObjVecDeleteSpec : Spec [i64, i64] [] :=
  fun (rt, v, ()) m Q _ =>
    if v = 0#64 then Q () m
    else lkCps lkIndObjVecDestroySpec (rt, v, ()) (fun () => lkCps c0MheapFreeSpec (rt, v, ()) Q) m

theorem lk_ind_objvec_delete_wp (Γ : Env)
    (hDest : Γ.Has "lk_ind_objvec_destroy" lkIndObjVecDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkIndObjVecDeleteSpec xs m Q X → Func.wp Γ lk_ind_objvec_delete.body xs m Q X := by
  dsimp [lk_ind_objvec_delete]; rintro ⟨rt, v, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_objvec_delete_body; dsimp only [lkIndObjVecDeleteSpec] at hspec
  by_cases hv : v = 0#64
  · rw [ite_eq_left hv] at hspec; subst hv; sym => fsteps
  rw [ite_eq_right hv] at hspec
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hDest lkIndObjVecDestroySpec_mono4 hspec fun () _ h1 => ?_
    exact wp_call_m hFree c0MheapFreeSpec_mono h1 fun () _ hq => hq

/-- Exact WP contract for `lk_ind_lctx_delete(rt, lctx)` (`LctxBox` destructor). -/
@[expose] def lkIndLctxDeleteSpec : Spec [i64, i64] [] :=
  fun (rt, lctx, ()) m Q _ =>
    if lctx = 0#64 then Q () m
    else lkCps lkLctxDestroySpec (rt, lctx, ()) (fun () => lkCps c0MheapFreeSpec (rt, lctx, ()) Q) m

theorem lk_ind_lctx_delete_wp (Γ : Env)
    (hDest : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkIndLctxDeleteSpec xs m Q X → Func.wp Γ lk_ind_lctx_delete.body xs m Q X := by
  dsimp [lk_ind_lctx_delete]; rintro ⟨rt, lctx, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_lctx_delete_body; dsimp only [lkIndLctxDeleteSpec] at hspec
  by_cases hl : lctx = 0#64
  · rw [ite_eq_left hl] at hspec; subst hl; sym => fsteps
  rw [ite_eq_right hl] at hspec
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hDest lkLctxDestroySpec_mono4 hspec fun () _ h1 => ?_
    exact wp_call_m hFree c0MheapFreeSpec_mono h1 fun () _ hq => hq

/-- CPS chain of `lk_ind_objvec_push_borrowed` returning `expected<void, KernelErr>`. -/
@[expose] def lkIndPushExpVoidList (rt dst : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → Mem 64 → Post [.bool, i32] → Prop
  | [], m, Q => Keep m ∧ Q (true, 0#32, ()) m
  | x :: rest, m, Q =>
    Keep m ∧
    lkCps lkIndObjVecPushBorrowedSpec (rt, dst, x, ()) (fun (ok, ()) m1 =>
      if ok = 0#32 then Q (false, 1#32, ()) m1
      else lkIndPushExpVoidList rt dst Keep rest m1 Q) m

/-- Exact WP contract for `lean::add_inductive_fn::collect_Cs`. -/
@[expose] def lkAddIndCollectCsSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, st, csDst, ()) m Q _ =>
    ∃ (recPtr recLen : BitVec 64) (infos : List LkIndRecInfoVal),
      infos.length = recLen.toNat ∧ recLen.toNat * 64 < 2 ^ 64 ∧
      lkIndPushExpVoidList rt csDst
        (fun m' => ∃ R, (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
          lkIndRecInfoArray recPtr infos ⋆ R) m')
        (infos.map LkIndRecInfoVal.mC) m Q

theorem lean__add_inductive_fn__collect_Cs_wp (Γ : Env)
    (hPush : Γ.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec) :
    ∀ xs m Q X, lkAddIndCollectCsSpec xs m Q X →
      Func.wp Γ lean__add_inductive_fn__collect_Cs.body xs m Q X := by
  dsimp [lean__add_inductive_fn__collect_Cs]; rintro ⟨rt, st, csDst, ⟨⟩⟩ m Q X
    ⟨recPtr, recLen, infos, hlen, hfit, hCh0⟩
  unfold Func.wp lean__add_inductive_fn__collect_Cs_body
  let Keep : Mem 64 → Prop := fun m' =>
    ∃ R, (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
      lkIndRecInfoArray recPtr infos ⋆ R) m'
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => recLen.toNat - i.toNat) (fun i => i.toNat ≤ recLen.toNat)
    (fun i m1 => lkIndPushExpVoidList rt csDst Keep ((infos.map LkIndRecInfoVal.mC).drop i.toNat)
      m1 Q)
    emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp, Keep] using hCh0))
    fun _L i m1 hile hInv ih => ?_
  rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
  by_cases hilt : i.toNat < recLen.toNat
  · have hult : i.ult recLen = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_lt4 hilt
    have hdp : (infos.map LkIndRecInfoVal.mC).drop i.toNat =
        (infos[i.toNat]'(by omega)).mC :: (infos.map LkIndRecInfoVal.mC).drop (i.toNat + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hlen]; omega), List.getElem_map]
    rw [hdp] at hInv; unfold lkIndPushExpVoidList at hInv
    rcases hInv with ⟨⟨Rk, hmK⟩, hPushStep⟩
    have hm64 : i * 64#64 = BitVec.ofNat 64 (i.toNat * 64) := bv64_mul64_ofNat i (by omega)
    have hsp := lkIndRecInfoArray_split recPtr infos i.toNat (by omega)
    have hmEl : (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
        cell64 (recPtr + i * 64#64) (infos[i.toNat]'(by omega)).mC ⋆
        (cell64 (recPtr + BitVec.ofNat 64 (i.toNat * 64) + 8#64)
           (infos[i.toNat]'(by omega)).mMajor ⋆
         lkIndObjVecMem (recPtr + BitVec.ofNat 64 (i.toNat * 64) + 16#64)
           (infos[i.toNat]'(by omega)).idxData (infos[i.toNat]'(by omega)).idxSz
           (infos[i.toNat]'(by omega)).idxCap ⋆
         lkIndObjVecMem (recPtr + BitVec.ofNat 64 (i.toNat * 64) + 40#64)
           (infos[i.toNat]'(by omega)).minData (infos[i.toNat]'(by omega)).minSz
           (infos[i.toNat]'(by omega)).minCap ⋆
         lkIndRecInfoArray recPtr (infos.take i.toNat) ⋆
         lkIndRecInfoArray (recPtr + BitVec.ofNat 64 ((i.toNat + 1) * 64))
           (infos.drop (i.toNat + 1)) ⋆ Rk)) m1 := by
      rw [hm64]; rw [hsp] at hmK; unfold LkIndRecInfoVal.atPtr at hmK; framecalc using hmK
    clear hmK
    sym => fsteps; ftactic =>
      refine wp_call_m hPush lkIndObjVecPushBorrowedSpec_mono4 hPushStep ?_
      rintro ⟨ok, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hok0 : ok = 0#32
      · rw [ite_eq_left hok0] at h2; subst hok0; clear ih; sym => fsteps
      rw [ite_eq_right hok0] at h2
      have hgo := ih (i + 1#64) m2 (by rw [hi1]; omega) (by rw [hi1]; omega)
        (by rw [sep_emp, hi1]; exact h2)
      clear ih; sym => fsteps
  · have hult : i.ult recLen = false := by simp [BitVec.ult, hilt]
    have hdnil : (infos.map LkIndRecInfoVal.mC).drop i.toNat = [] :=
      List.drop_eq_nil_of_le (by simp [hlen]; omega)
    rw [hdnil] at hInv; unfold lkIndPushExpVoidList at hInv
    rcases hInv with ⟨⟨Rk, hmK⟩, hQ0⟩; clear ih; sym => fsteps

/-- Nested CPS chain over `rec_infos` minors matching `add_inductive_fn::collect_minor_premises`. -/
@[expose] def lkAddIndCollectMinorsChain (rt msDst : BitVec 64) (Keep : Mem 64 → Prop) :
    List (List (BitVec 64)) → Mem 64 → Post [.bool, i32] → Prop
  | [], m, Q => Keep m ∧ Q (true, 0#32, ()) m
  | ms :: rest, m, Q =>
    Keep m ∧
    lkIndPushExpVoidList rt msDst Keep ms m fun (ok, err, ()) m1 =>
      if ok = false then Q (false, err, ()) m1
      else lkAddIndCollectMinorsChain rt msDst Keep rest m1 Q

/-- Exact WP contract for `lean::add_inductive_fn::collect_minor_premises`. -/
@[expose] def lkAddIndCollectMinorsSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, st, msDst, ()) m Q _ =>
    ∃ (recPtr recLen : BitVec 64) (infos : List LkIndRecInfoVal)
      (minorLists : List (List (BitVec 64))),
      infos.length = recLen.toNat ∧ minorLists.length = recLen.toNat ∧
      recLen.toNat * 64 < 2 ^ 64 ∧
      (∀ i, i < recLen.toNat →
        let info := infos.getD i ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
        (minorLists.getD i []).length = info.minSz.toNat ∧ info.minSz.toNat * 8 < 2 ^ 64) ∧
      lkAddIndCollectMinorsChain rt msDst
        (fun m' => ∃ R, (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
          lkIndRecInfoArray recPtr infos ⋆ R) m' ∧
          ∀ i, i < recLen.toNat →
            let info := infos.getD i ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
            ∃ Ri, (lkU64Array info.minData (minorLists.getD i []) ⋆ Ri) m')
        minorLists m Q

theorem lean__add_inductive_fn__collect_minor_premises_wp (Γ : Env)
    (hPush : Γ.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec) :
    ∀ xs m Q X, lkAddIndCollectMinorsSpec xs m Q X →
      Func.wp Γ lean__add_inductive_fn__collect_minor_premises.body xs m Q X := by
  dsimp [lean__add_inductive_fn__collect_minor_premises]; rintro ⟨rt, st, msDst, ⟨⟩⟩ m Q X
    ⟨recPtr, recLen, infos, minorLists, hlenI, hlenM, hfitR, hMinSz, hCh0⟩
  unfold Func.wp lean__add_inductive_fn__collect_minor_premises_body
  let Keep : Mem 64 → Prop := fun m' =>
    ∃ R, (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
      lkIndRecInfoArray recPtr infos ⋆ R) m' ∧
      ∀ i, i < recLen.toNat →
        let info := infos.getD i ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
        ∃ Ri, (lkU64Array info.minData (minorLists.getD i []) ⋆ Ri) m'
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => recLen.toNat - i.toNat) (fun i => i.toNat ≤ recLen.toNat)
    (fun i m1 => lkAddIndCollectMinorsChain rt msDst Keep (minorLists.drop i.toNat) m1 Q)
    emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp, Keep] using hCh0))
    fun _L i m1 hile hInv ih => ?_
  rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
  by_cases hilt : i.toNat < recLen.toNat
  · have hult : i.ult recLen = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_lt4 hilt
    have hdp : minorLists.drop i.toNat =
        (minorLists[i.toNat]'(by omega)) :: minorLists.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdp] at hInv; unfold lkAddIndCollectMinorsChain at hInv
    rcases hInv with ⟨⟨Rk0, hmK0, _⟩, hInner0⟩
    have hm64 : i * 64#64 = BitVec.ofNat 64 (i.toNat * 64) := bv64_mul64_ofNat i (by omega)
    let info := infos[i.toNat]'(by omega)
    have hInfoGet : infos.getD i.toNat ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩ = info := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i.toNat < infos.length),
        info]
    have hMinGet : minorLists.getD i.toNat [] = minorLists[i.toNat]'(by omega) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i.toNat < minorLists.length)]
    have ⟨hMsLen, hMsFit⟩ : (minorLists[i.toNat]'(by omega)).length = info.minSz.toNat ∧
        info.minSz.toNat * 8 < 2 ^ 64 := by
      have h := hMinSz i.toNat hilt; rwa [hInfoGet, hMinGet] at h
    sym => fsteps_nogrp; ftactic =>
      clear hmK0
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun j => (j, ())) (fun j => info.minSz.toNat - j.toNat)
        (fun j => j.toNat ≤ info.minSz.toNat)
        (fun j m2 => lkIndPushExpVoidList rt msDst Keep
          ((minorLists[i.toNat]'(by omega)).drop j.toNat) m2 fun (ok, err, ()) m3 =>
            if ok = false then Q (false, err, ()) m3
            else lkAddIndCollectMinorsChain rt msDst Keep (minorLists.drop (i.toNat + 1)) m3 Q)
        emp (fun _LJ hLJ => hLJ 0#64 m1 (Nat.zero_le _) (by simpa [sep_emp] using hInner0))
        fun _LJ j m2 hjle hInvJ ihJ => ?_
      rw [sep_emp] at hInvJ; dsimp only [Blocks.get] at hjle hInvJ ⊢
      by_cases hjlt : j.toNat < info.minSz.toNat
      · have hultJ : j.ult info.minSz = true := by simp [BitVec.ult, hjlt]
        have hj1 := bv64_add1_lt4 hjlt
        have hdpJ : (minorLists[i.toNat]'(by omega)).drop j.toNat =
            ((minorLists[i.toNat]'(by omega))[j.toNat]'(by omega)) ::
              (minorLists[i.toNat]'(by omega)).drop (j.toNat + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hdpJ] at hInvJ; unfold lkIndPushExpVoidList at hInvJ
        rcases hInvJ with ⟨⟨RkJ, hmKJ, hMinArrJ⟩, hPushJ⟩
        have hspR := lkIndRecInfoArray_split recPtr infos i.toNat (by omega)
        have hMinCells : ∀ {mA : Mem 64} {RA : Mem 64 → Prop},
            (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
             lkIndRecInfoArray recPtr infos ⋆ RA) mA →
            ∃ Rb, (cell64 (st + 152#64) recPtr ⋆
              cell64 (recPtr + i * 64#64 + 40#64) info.minData ⋆
              cell64 (recPtr + i * 64#64 + 48#64) info.minSz ⋆ Rb) mA := by
          intro mA RA hmA; rw [hspR] at hmA; unfold LkIndRecInfoVal.atPtr lkIndObjVecMem at hmA
          rw [hm64, show recPtr + BitVec.ofNat 64 (i.toNat * 64) + 48#64 =
            recPtr + BitVec.ofNat 64 (i.toNat * 64) + 40#64 + 8#64 by
              simp only [BitVec.add_assoc]; rfl]
          exact ⟨_, by framecalc using hmA⟩
        obtain ⟨_, hmRec⟩ := hMinCells hmKJ
        obtain ⟨Rmin, hmMin⟩ := hMinArrJ i.toNat hilt
        rw [hInfoGet, hMinGet] at hmMin
        have hm8J : j * 8#64 = BitVec.ofNat 64 (j.toNat * 8) := bv64_mul8_ofNat j (by omega)
        have hspM := lkU64Array_split info.minData (minorLists[i.toNat]'(by omega)) j.toNat
          (by omega)
        have hmMinEl : (cell64 (info.minData + j * 8#64)
            ((minorLists[i.toNat]'(by omega))[j.toNat]'(by omega)) ⋆
            (lkU64Array info.minData ((minorLists[i.toNat]'(by omega)).take j.toNat) ⋆
             lkU64Array (info.minData + BitVec.ofNat 64 ((j.toNat + 1) * 8))
               ((minorLists[i.toNat]'(by omega)).drop (j.toNat + 1)) ⋆ Rmin)) m2 := by
          rw [hm8J]; rw [hspM] at hmMin; framecalc using hmMin
        clear hmKJ hmMin
        sym => fsteps_nogrp; ftactic =>
          clear hmRec
          sym => fsteps; ftactic =>
            refine wp_call_m hPush lkIndObjVecPushBorrowedSpec_mono4 hPushJ ?_
            rintro ⟨ok, ⟨⟩⟩ m3 h3; dsimp only at h3
            by_cases hok0 : ok = 0#32
            · rw [ite_eq_left hok0] at h3; subst hok0; clear ih ihJ
              simp only [↓reduceIte] at h3; sym => fsteps
            rw [ite_eq_right hok0] at h3
            have hgoJ := ihJ (j + 1#64) m3 (by rw [hj1]; omega) (by rw [hj1]; omega)
              (by rw [sep_emp, hj1]; exact h3)
            clear ih ihJ; sym => fsteps
      · have hultJ : j.ult info.minSz = false := by simp [BitVec.ult, hjlt]
        have hdnilJ : (minorLists[i.toNat]'(by omega)).drop j.toNat = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hdnilJ] at hInvJ; unfold lkIndPushExpVoidList at hInvJ
        rcases hInvJ with ⟨⟨RkJ, hmKJ, _⟩, hAfterJ⟩
        simp only [Bool.true_eq_false, ↓reduceIte] at hAfterJ
        have hspR := lkIndRecInfoArray_split recPtr infos i.toNat (by omega)
        obtain ⟨_, hmRecEnd⟩ : ∃ Rb, (cell64 (st + 152#64) recPtr ⋆
            cell64 (recPtr + i * 64#64 + 48#64) info.minSz ⋆ Rb) m2 := by
          rw [hspR] at hmKJ; unfold LkIndRecInfoVal.atPtr lkIndObjVecMem at hmKJ
          rw [hm64, show recPtr + BitVec.ofNat 64 (i.toNat * 64) + 48#64 =
            recPtr + BitVec.ofNat 64 (i.toNat * 64) + 40#64 + 8#64 by
              simp only [BitVec.add_assoc]; rfl]
          exact ⟨_, by framecalc using hmKJ⟩
        clear hmKJ ihJ
        have hgo := ih (i + 1#64) m2 (by rw [hi1]; omega) (by rw [hi1]; omega)
          (by rw [sep_emp, hi1]; exact hAfterJ)
        clear ih; sym => fsteps
  · have hult : i.ult recLen = false := by simp [BitVec.ult, hilt]
    have hdnil : minorLists.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdnil] at hInv; unfold lkAddIndCollectMinorsChain at hInv
    rcases hInv with ⟨⟨Rk, hmK, _⟩, hQ0⟩; clear ih; sym => fsteps

/-! ## 3. Closed `204`-Function `ModuleOk` Certificate (`lkIndWp4CertMod_moduleOk`) -/

@[expose] def lkIndWp4Own_fns : List Fn :=
  [ lk_env_erase_vec, lk_ind_objvec_delete, lk_ind_lctx_delete
  , lean__add_inductive_fn__collect_Cs, lean__add_inductive_fn__collect_minor_premises ]

@[expose] def lkIndWp4OwnSpecs : List SpecEntry :=
  [ ⟨"lk_env_erase_vec", [i64, i64, i64, i64], [], lkEnvEraseVecSpec, false⟩
  , ⟨"lk_ind_objvec_delete", [i64, i64], [], lkIndObjVecDeleteSpec, false⟩
  , ⟨"lk_ind_lctx_delete", [i64, i64], [], lkIndLctxDeleteSpec, false⟩
  , ⟨"lean__add_inductive_fn__collect_Cs", [i64, i64, i64], [.bool, i32],
      lkAddIndCollectCsSpec, false⟩
  , ⟨"lean__add_inductive_fn__collect_minor_premises", [i64, i64, i64], [.bool, i32],
      lkAddIndCollectMinorsSpec, false⟩ ]

@[expose] def lkIndWp4CertSpecs : List SpecEntry :=
  lkIndWpCertSpecs ++ lkIndWp4OwnSpecs

/-- Closed acyclic `204`-fn module (`199` `lkIndWpCertMod` + `1` prelude + `4` `Inductive`). -/
@[expose] def lkIndWp4CertMod : LeanQbe.T.Module :=
  { fns := lkIndWpCertMod.fns ++ lkIndWp4Own_fns
    externs := []
    exits := [] }

abbrev lkIndWp4CertEnv : Env :=
  Env.ofTable lkIndWp4CertSpecs

end

private theorem sat_split4 {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_mem4 {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs} (hm : ⟨nm, as, bs, S, false⟩ ∈ tbl) :
    Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hm rfl

private theorem tableImpl_app4 {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length) (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil => cases ss1 with | nil => exact h2 | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with | nil => simp at hlen | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_app4 {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with | nil => exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

local macro "imem4" tbl:ident : tactic =>
  `(tactic| dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

theorem lkIndWp4CertMod_checkAcyclicTrie : lkIndWp4CertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkIndWp4CertSpecs_sigs :
    lkIndWp4CertSpecs.map SpecEntry.sig = lkIndWp4CertMod.fns.map Fn.sig := by
  simp only [lkIndWp4CertSpecs, lkIndWp4CertMod, List.map_append]
  rw [lkIndWpCertSpecs_sigs]; rfl

theorem lkIndWp4SegCert : SegCert [] lkIndWp4CertMod.fns lkIndWp4CertSpecs := by
  intro Γ _ hAll
  obtain ⟨hWp3, _⟩ := sat_split4 hAll
  obtain ⟨hCD, hOwn3⟩ := sat_split4 hWp3
  obtain ⟨hIndC, hDeps3⟩ := sat_split4 hCD
  obtain ⟨hCore, _⟩ := sat_split4 hIndC
  have hMh : Γ.Sat multiHeapSpecs := fun e he => hCore e (by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ he))))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
    has_mem4 hMh (by
      dsimp only [multiHeapSpecs]; exact List.mem_append_right _ (by imem4 mheapSpecs))
  have hErase : Γ.Has "lk_env_erase" lkEnvEraseCoreSpec :=
    has_mem4 hDeps3 (by imem4 lkIndWpDepsSpecs)
  have hLctxDest : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec :=
    has_mem4 hDeps3 (by imem4 lkIndWpDepsSpecs)
  have hOvDest : Γ.Has "lk_ind_objvec_destroy" lkIndObjVecDestroySpec :=
    has_mem4 hOwn3 (by imem4 lkIndWpOwnSpecs)
  have hPushB : Γ.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec :=
    has_mem4 hOwn3 (by imem4 lkIndWpOwnSpecs)
  have hOwn4Impl : TableImpl Γ lkIndWp4Own_fns lkIndWp4OwnSpecs := by
    simp only [TableImpl, lkIndWp4Own_fns, lkIndWp4OwnSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_env_erase_vec_wp Γ hErase⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_objvec_delete_wp Γ hOvDest hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_lctx_delete_wp Γ hLctxDest hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lean__add_inductive_fn__collect_Cs_wp Γ hPushB⟩,
      ⟨⟨rfl, rfl, rfl⟩, lean__add_inductive_fn__collect_minor_premises_wp Γ hPushB⟩, trivial⟩
  have hlen : lkIndWpCertMod.fns.length = lkIndWpCertSpecs.length := by
    have h := congrArg List.length lkIndWpCertSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  exact tableImpl_app4 hlen (lkIndWpSegCert Γ (Env.Sat.nil Γ) hWp3) hOwn4Impl

theorem lkIndWp4CertMod_allFns_wf : AllFns Fn.Wf lkIndWp4CertMod.fns := by
  have hOwn4Wf : AllFns Fn.Wf lkIndWp4Own_fns := by
    simp only [AllFns, lkIndWp4Own_fns]
    exact ⟨lk_env_erase_vec_wf, lk_ind_objvec_delete_wf, lk_ind_lctx_delete_wf,
      lean__add_inductive_fn__collect_Cs_wf,
      lean__add_inductive_fn__collect_minor_premises_wf, trivial⟩
  exact allFns_app4 lkIndWpCertMod_allFns_wf hOwn4Wf

/-- **Closed `204`-function whole-module `ModuleOk` proof for `lkIndWp4CertMod` (`<= std3`)!** -/
theorem lkIndWp4CertMod_moduleOk : ModuleOk lkIndWp4CertEnv lkIndWp4CertMod :=
  ModuleOk.ofCanonicalTrie lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkIndWp4CertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkIndWp4SegCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for `lkIndWp4CertMod` (`204` acyclic functions). -/
@[expose] def lkIndWp4CertUnit : QbeUnit :=
  ⟨lkIndWp4CertMod, lkIndWp4CertEnv, lkIndWp4CertMod_moduleOk⟩

theorem lkIndWp4CertMod_fns_length : lkIndWp4CertMod.fns.length = 204 := by
  simp only [lkIndWp4CertMod, lkIndWp4Own_fns, List.length_append,
    lkIndWpCertMod_fns_length, List.length_cons, List.length_nil]

/-! ## 4. ALL `6/6` `add_inductive_fn` `wpRoInd` Indirect-Call TC Bridges (`LkIndTcOps`, `56` B) -/

/-- Unconditional lift from `Func.wp` into `Func.wpRoInd ro Γ Ψ`. -/
theorem func_wp_to_wpRoInd4 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X := by
  have h0 : Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) f xs m Q X :=
    (wp_iff_wpRoInd_empty (f Val Cont xs) m).mp h
  have hce : RoState.empty.CodeExtends ro :=
    { toExtends :=
        { addr_mono := fun _ _ hp => nomatch hp
          mem_mono := fun _ _ hm => by
            simp only [RoState.empty, Std.ExtHashMap.getElem?_empty] at hm; exact nomatch hm }
      codeAddr_mono := fun _ _ hc => nomatch hc }
  exact wpRoInd_conseq hce (fun _ _ _ _ _ _ _ g => g) (fun _ _ _ _ _ _ _ hf => False.elim hf)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) (f Val Cont xs) m h0

theorem wpRoInd_call_m4 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs}
    (hS : Γ.Has f S) (hM : SpecMono S) {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : lkCps S (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ (hM _ _ _ _ _ _ hpre hcont), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem wpRoInd_callInd4 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m Q' (fun _ _ _ _ => False))
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨Q', _, hpre, hcont, fun _ _ _ _ hf => False.elim hf⟩

/-- Exact `56`-byte spatial layout of `LkIndTcOps` (`6` TC callback pointers + `tc_ctx`). -/
@[expose] def lkIndTcOpsMem (ops whnfFn inferFn checkFn ensureSortFn ensureTypeFn isDefEqFn
    tcCtx : BitVec 64) : Mem 64 → Prop :=
  cell64 ops whnfFn ⋆ cell64 (ops + 8#64) inferFn ⋆ cell64 (ops + 16#64) checkFn ⋆
  cell64 (ops + 24#64) ensureSortFn ⋆ cell64 (ops + 32#64) ensureTypeFn ⋆
  cell64 (ops + 40#64) isDefEqFn ⋆ cell64 (ops + 48#64) tcCtx

/-- Shared `wpRoInd` contract for 5-arg `add_inductive_fn` TC bridges
(`whnf`: `off=0, err=14`; `infer_type`: `off=8, err=14`; `ensure_sort`: `off=24, err=9`;
`ensure_type`: `off=32, err=9`). -/
@[expose] def lkIndTcExpr5Spec (Ψ : CodeSpecEnv) (off : BitVec 64) (errCode : BitVec 32) :
    Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun (_rt, st, t, ()) m Q _ =>
    ∃ (ops fnPtr tcCtx env : BitVec 64) (safety : BitVec 32) (R : Mem 64 → Prop),
      (cell64 (st + 24#64) ops ⋆ cell64 (ops + off) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
       cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m ∧
      Ψ fnPtr [i64, i64, i64, i32, i64] [i64] (tcCtx, env, st + 48#64, safety, t, ()) m
        (fun (r, ()) m1 =>
          if r = 0#64 then Q (false, 0#64, errCode, ()) m1 else Q (true, r, 0#32, ()) m1)
        (fun _ _ _ _ => False)

/-- `wpRoInd` contract for 6-arg `add_inductive_fn::tc_check` (`off=16, err=14`). -/
@[expose] def lkIndTcCheckSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64] [.bool, i64, i32] :=
  fun (_rt, st, t, lps, ()) m Q _ =>
    ∃ (ops fnPtr tcCtx env : BitVec 64) (safety : BitVec 32) (R : Mem 64 → Prop),
      (cell64 (st + 24#64) ops ⋆ cell64 (ops + 16#64) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
       cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m ∧
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] [i64] (tcCtx, env, st + 48#64, safety, t, lps, ()) m
        (fun (r, ()) m1 =>
          if r = 0#64 then Q (false, 0#64, 14#32, ()) m1 else Q (true, r, 0#32, ()) m1)
        (fun _ _ _ _ => False)

/-- `wpRoInd` contract for 6-arg `add_inductive_fn::is_def_eq` (`off=40, err=14`). -/
@[expose] def lkIndTcIsDefEqSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64] [.bool, .bool, i32] :=
  fun (_rt, st, t1, t2, ()) m Q _ =>
    ∃ (ops fnPtr tcCtx env : BitVec 64) (safety : BitVec 32) (R : Mem 64 → Prop),
      (cell64 (st + 24#64) ops ⋆ cell64 (ops + 40#64) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
       cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m ∧
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] [i32] (tcCtx, env, st + 48#64, safety, t1, t2, ()) m
        (fun (r, ()) m1 =>
          if r = 2#32 then Q (false, false, 14#32, ()) m1
          else Q (true, decide (r = 1#32), 0#32, ()) m1)
        (fun _ _ _ _ => False)

theorem lean__add_inductive_fn__whnf_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkIndTcExpr5Spec Ψ 0#64 14#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__whnf.body xs m Q X := by
  dsimp [lean__add_inductive_fn__whnf]
  rintro ⟨rt, st, t, ⟨⟩⟩ m Q X ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩
  unfold Func.wpRoInd lean__add_inductive_fn__whnf_body; rw [BitVec.add_zero] at hm
  sym => fsteps; ftactic =>
    refine wpRoInd_callInd4 hCall ?_; rintro ⟨r, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases hr0 : r = 0#64; · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
    rw [ite_eq_right hr0] at h1; sym => fsteps
theorem lean__add_inductive_fn__infer_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkIndTcExpr5Spec Ψ 8#64 14#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__infer_type.body xs m Q X := by
  dsimp [lean__add_inductive_fn__infer_type]
  rintro ⟨rt, st, t, ⟨⟩⟩ m Q X ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩
  unfold Func.wpRoInd lean__add_inductive_fn__infer_type_body; sym => fsteps; ftactic =>
    refine wpRoInd_callInd4 hCall ?_; rintro ⟨r, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases hr0 : r = 0#64; · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
    rw [ite_eq_right hr0] at h1; sym => fsteps
theorem lean__add_inductive_fn__tc_check_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkIndTcCheckSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__tc_check.body xs m Q X := by
  dsimp [lean__add_inductive_fn__tc_check]
  rintro ⟨rt, st, t, lps, ⟨⟩⟩ m Q X ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩
  unfold Func.wpRoInd lean__add_inductive_fn__tc_check_body; sym => fsteps; ftactic =>
    refine wpRoInd_callInd4 hCall ?_; rintro ⟨r, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases hr0 : r = 0#64; · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
    rw [ite_eq_right hr0] at h1; sym => fsteps
theorem lean__add_inductive_fn__ensure_sort_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkIndTcExpr5Spec Ψ 24#64 9#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__ensure_sort.body xs m Q X := by
  dsimp [lean__add_inductive_fn__ensure_sort]
  rintro ⟨rt, st, t, ⟨⟩⟩ m Q X ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩
  unfold Func.wpRoInd lean__add_inductive_fn__ensure_sort_body; sym => fsteps; ftactic =>
    refine wpRoInd_callInd4 hCall ?_; rintro ⟨r, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases hr0 : r = 0#64; · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
    rw [ite_eq_right hr0] at h1; sym => fsteps
theorem lean__add_inductive_fn__ensure_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkIndTcExpr5Spec Ψ 32#64 9#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__ensure_type.body xs m Q X := by
  dsimp [lean__add_inductive_fn__ensure_type]
  rintro ⟨rt, st, t, ⟨⟩⟩ m Q X ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩
  unfold Func.wpRoInd lean__add_inductive_fn__ensure_type_body; sym => fsteps; ftactic =>
    refine wpRoInd_callInd4 hCall ?_; rintro ⟨r, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases hr0 : r = 0#64; · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
    rw [ite_eq_right hr0] at h1; sym => fsteps
theorem lean__add_inductive_fn__is_def_eq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkIndTcIsDefEqSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__is_def_eq.body xs m Q X := by
  dsimp [lean__add_inductive_fn__is_def_eq]
  rintro ⟨rt, st, t1, t2, ⟨⟩⟩ m Q X ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩
  unfold Func.wpRoInd lean__add_inductive_fn__is_def_eq_body; sym => fsteps; ftactic =>
    refine wpRoInd_callInd4 hCall ?_; rintro ⟨r, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases hr2 : r = 2#32; · rw [ite_eq_left hr2] at h1; subst hr2; sym => fsteps
    rw [ite_eq_right hr2] at h1; sym => fsteps

/-! ## 5. Higher-Level `c0++1` `add_inductive_fn` & Pre-Check WPs (`9` Functions + Soundness) -/

/-- `SpecMono` for `lkIndObjVecDeleteSpec`. -/
theorem lkIndObjVecDeleteSpec_mono : SpecMono lkIndObjVecDeleteSpec := by
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIndObjVecDeleteSpec] at h ⊢
  by_cases hv : v = 0#64
  · rw [ite_eq_left hv] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hv] at h ⊢
    exact lkCps_mono lkIndObjVecDestroySpec_mono4 h fun () _ h1 =>
      lkCps_mono c0MheapFreeSpec_mono h1 fun () _ h2 => himp _ _ h2

/-- `SpecMono` for `lkIndTcExpr5Spec` under `CodeSpecMono Ψ`. -/
theorem lkIndTcExpr5Spec_mono {Ψ : CodeSpecEnv} (hΨ : ∀ fn as bs xs m Q1 Q2,
    Ψ fn as bs xs m Q1 (fun _ _ _ _ => False) → (∀ r m', Q1 r m' → Q2 r m') →
    Ψ fn as bs xs m Q2 (fun _ _ _ _ => False)) (off : BitVec 64) (ec : BitVec 32) :
    SpecMono (lkIndTcExpr5Spec Ψ off ec) := by
  rintro ⟨rt, st, t, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hc⟩ himp
  refine ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hΨ _ _ _ _ _ _ _ hc fun ⟨r, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢; by_cases hr : r = 0#64
  · rw [ite_eq_left hr] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right hr] at h1 ⊢; exact himp _ _ h1

/-- Direct `Func.wpRoInd` composition plugging `lean__add_inductive_fn__whnf_wp`'s `LkIndTcOps`
contract directly into `InductiveWp2`'s `lk_ind_check_positivity_wp`! -/
theorem lk_ind_check_positivity_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨ : ∀ fn as bs xs m Q1 Q2, Ψ fn as bs xs m Q1 (fun _ _ _ _ => False) →
      (∀ r m', Q1 r m' → Q2 r m') → Ψ fn as bs xs m Q2 (fun _ _ _ _ => False))
    (S_hasOcc : Spec [i64, i64] [i32]) (hOccM : SpecMono S_hasOcc)
    (S_mkLoc : Spec [i64, i64] [i64]) (hMkLocM : SpecMono S_mkLoc)
    (S_inst1 : Spec [i64, i64, i64] [i64]) (hInstM : SpecMono S_inst1)
    (S_validApp : Spec [i64, i64] [i64]) (hValM : SpecMono S_validApp)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hWhnf : Γ.Has "lean__add_inductive_fn__whnf" (lkIndTcExpr5Spec Ψ 0#64 14#32))
    (hOcc : Γ.Has "lk_ind_has_ind_occ" S_hasOcc)
    (hMkLoc : Γ.Has "lk_ind_mk_local_decl_for" S_mkLoc)
    (hInst : Γ.Has "lk_expr_instantiate1" S_inst1)
    (hVal : Γ.Has "lk_ind_is_valid_ind_app" S_validApp) :
    ∀ xs m Q X, lkIndCheckPositivitySpec (lkIndTcExpr5Spec Ψ 0#64 14#32)
        S_hasOcc S_mkLoc S_inst1 S_validApp xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_ind_check_positivity.body xs m Q X :=
  fun xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_ind_check_positivity_wp Γ (lkIndTcExpr5Spec Ψ 0#64 14#32)
      (lkIndTcExpr5Spec_mono hΨ 0#64 14#32) S_hasOcc hOccM S_mkLoc hMkLocM S_inst1 hInstM
      S_validApp hValM hInc hDec hTag hGet hWhnf hOcc hMkLoc hInst hVal xs m Q X h)

/-- Exact WP contract for `lean::add_inductive_fn::add_const_tracked`
(with transactional `lk_env_erase` rollback on push-OOM). -/
@[expose] def lkAddIndAddConstTrackedSpec (S_add : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, st, ci, nm, ()) m Q _ =>
    ∃ (pool env : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆ R0) m ∧
      lkCps S_add (rt, pool, env, ci, ()) (fun (rc, ()) m1 =>
        if rc = 2#32 then Q (false, 4#32, ()) m1
        else if rc ≠ 0#32 then Q (false, 1#32, ()) m1
        else
          lkCps lkIndObjVecPushBorrowedSpec (rt, st + 240#64, nm, ()) (fun (ok, ()) m2 =>
            if ok = 0#32 then
              ∃ (pool2 env2 : BitVec 64) (R2 : Mem 64 → Prop),
                (cell64 (st + 8#64) pool2 ⋆ cell64 (st + 16#64) env2 ⋆ R2) m2 ∧
                lkCps lkEnvEraseCoreSpec (rt, pool2, env2, nm, ())
                  (fun _ m3 => Q (false, 1#32, ()) m3) m2
            else Q (true, 0#32, ()) m2) m1) m

theorem lean__add_inductive_fn__add_const_tracked_wp (Γ : Env)
    (S_add : Spec [i64, i64, i64, i64] [i32]) (hAddM : SpecMono S_add)
    (hAdd : Γ.Has "lk_env_add_const" S_add)
    (hPush : Γ.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseCoreSpec) :
    ∀ xs m Q X, lkAddIndAddConstTrackedSpec S_add xs m Q X →
      Func.wp Γ lean__add_inductive_fn__add_const_tracked.body xs m Q X := by
  dsimp [lean__add_inductive_fn__add_const_tracked]; rintro ⟨rt, st, ci, nm, ⟨⟩⟩ m Q X
    ⟨pool, env, R0, hm0, hAddS⟩
  unfold Func.wp lean__add_inductive_fn__add_const_tracked_body
  sym => fsteps_nogrp; ftactic =>
    clear hm0
    refine wp_call_m hAdd hAddM hAddS ?_; rintro ⟨rc, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases hrc2 : rc = 2#32
    · rw [ite_eq_left hrc2] at h1; subst hrc2; sym => fsteps
    rw [ite_eq_right hrc2] at h1
    by_cases hrc0 : rc ≠ 0#32
    · rw [ite_eq_left hrc0] at h1; sym => fsteps
    rw [ite_eq_right hrc0] at h1; have h0 : rc = 0#32 := Decidable.of_not_not hrc0; subst h0
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hPush lkIndObjVecPushBorrowedSpec_mono4 h1 ?_
      rintro ⟨ok, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hok0 : ok = 0#32
      · rw [ite_eq_left hok0] at h2; subst hok0; rcases h2 with ⟨pool2, env2, R2, hm2, hEr⟩
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hErase lkEnvEraseCoreSpec_mono hEr fun _ _ hq => by sym => fsteps
      rw [ite_eq_right hok0] at h2; sym => fsteps

/-- Exact WP contract for `lk_ind_is_valid_ind_app_i` (C ABI wrapper over `c0++1` method). -/
@[expose] def lkIndIsValidIndAppICWrapSpec
    (S_m : Spec [i64, i64, i64, i64] [.bool, .bool, i32]) : Spec [i64, i64, i64] [i32] :=
  fun (st, t, idx, ()) m Q _ =>
    ∃ (rt : BitVec 64) (R : Mem 64 → Prop), (cell64 st rt ⋆ R) m ∧
      lkCps S_m (rt, st, t, idx, ()) (fun (ok, b, _err, ()) m1 =>
        Q (if ok = false then 2#32 else if b then 1#32 else 0#32, ()) m1) m

theorem lk_ind_is_valid_ind_app_i_wp (Γ : Env)
    (S_m : Spec [i64, i64, i64, i64] [.bool, .bool, i32]) (hM : SpecMono S_m)
    (hMethod : Γ.Has "lean__add_inductive_fn__is_valid_ind_app_i" S_m) :
    ∀ xs m Q X, lkIndIsValidIndAppICWrapSpec S_m xs m Q X →
      Func.wp Γ lk_ind_is_valid_ind_app_i.body xs m Q X := by
  dsimp [lk_ind_is_valid_ind_app_i]; rintro ⟨st, t, idx, ⟨⟩⟩ m Q X ⟨rt, R, hm, hCall⟩
  unfold Func.wp lk_ind_is_valid_ind_app_i_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hMethod hM hCall ?_; rintro ⟨ok, b, err, ⟨⟩⟩ m1 h1; dsimp only at h1
    cases ok
    · simp only [↓reduceIte] at h1; sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h1; cases b <;> sym => fsteps

/-- Shared C ABI wrapper contract (`expected<void, KernelErr>` → `u32`). -/
@[expose] def lkIndCWrapVoid3Spec (S_m : Spec [i64, i64, i64] [.bool, i32]) :
    Spec [i64, i64, i64] [i32] :=
  fun (rt, pool, decl, ()) m Q _ =>
    lkCps S_m (rt, pool, decl, ()) (fun (ok, err, ()) m1 =>
      Q (if ok then 0#32 else err, ()) m1) m

theorem lk_ind_check_uniform_ind_occs_wp (Γ : Env)
    (S_m : Spec [i64, i64, i64] [.bool, i32]) (hM : SpecMono S_m)
    (hMethod : Γ.Has "lean__check_uniform_ind_occs" S_m) :
    ∀ xs m Q X, lkIndCWrapVoid3Spec S_m xs m Q X →
      Func.wp Γ lk_ind_check_uniform_ind_occs.body xs m Q X := by
  dsimp [lk_ind_check_uniform_ind_occs]; rintro ⟨rt, pool, decl, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_ind_check_uniform_ind_occs_body; dsimp only [lkIndCWrapVoid3Spec] at h
  refine wp_call_m hMethod hM h ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h1; cases ok <;> sym => fsteps

theorem lk_ind_precheck_decl_wp (Γ : Env)
    (S_m : Spec [i64, i64, i64] [.bool, i32]) (hM : SpecMono S_m)
    (hMethod : Γ.Has "lean__precheck_decl" S_m) :
    ∀ xs m Q X, lkIndCWrapVoid3Spec S_m xs m Q X →
      Func.wp Γ lk_ind_precheck_decl.body xs m Q X := by
  dsimp [lk_ind_precheck_decl]; rintro ⟨rt, pool, decl, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_ind_precheck_decl_body; dsimp only [lkIndCWrapVoid3Spec] at h
  refine wp_call_m hMethod hM h ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h1; cases ok <;> sym => fsteps

/-- Inner Pi-domain loop CPS contract for `lean::add_inductive_fn::is_rec`. -/
@[expose] def lkIsRecPiLoop (S_hasOcc : Spec [i64, i64] [i32]) (st : BitVec 64) :
    Nat → BitVec 64 → Mem 64 → Post [.bool, .bool, i32] → (Mem 64 → Prop) → Prop
  | 0, _, _, _, _ => False
  | fuel + 1, t, m, Q, Knext =>
    lkCps lkObjTagSpec (t, ()) (fun (tag, ()) m1 =>
      if tag = 7#32 then
        lkCps lkCtorGetSpec (t, 1#32, ()) (fun (dom, ()) =>
        lkCps S_hasOcc (st, dom, ()) (fun (ho, ()) m2 =>
          if ho = 2#32 then Q (false, false, 1#32, ()) m2
          else if ho ≠ 0#32 then Q (true, true, 0#32, ()) m2
          else lkCps lkCtorGetSpec (t, 2#32, ()) (fun (bd, ()) m3 =>
            lkIsRecPiLoop S_hasOcc st fuel bd m3 Q Knext) m2)) m1
      else Knext m1) m

/-- Ctor-list loop CPS contract for `lean::add_inductive_fn::is_rec`. -/
@[expose] def lkIsRecCtorLoop (S_hasOcc : Spec [i64, i64] [i32]) (st : BitVec 64) :
    Nat → BitVec 64 → Mem 64 → Post [.bool, .bool, i32] → (Mem 64 → Prop) → Prop
  | 0, cs, m, _, Knext => (cs = 0#64 ∨ isTaggedScalar cs = true) ∧ Knext m
  | n + 1, cs, m, Q, Knext =>
    cs ≠ 0#64 ∧ isTaggedScalar cs = false ∧
    lkCps lkListHeadSpec (cs, ()) (fun (cd, ()) =>
    lkCps (lkFieldGetSpec 1) (cd, ()) (fun (cty, ()) m1 =>
      ∃ fuel : Nat, lkIsRecPiLoop S_hasOcc st fuel cty m1 Q fun m2 =>
        lkCps lkListTailSpec (cs, ()) (fun (nxt, ()) m3 =>
          lkIsRecCtorLoop S_hasOcc st n nxt m3 Q Knext) m2)) m

/-- Outer `ind_types` loop CPS contract for `lean::add_inductive_fn::is_rec`. -/
@[expose] def lkIsRecOuterLoop (S_hasOcc : Spec [i64, i64] [i32]) (st : BitVec 64)
    (Keep : Mem 64 → Prop) : List (BitVec 64) → Mem 64 → Post [.bool, .bool, i32] → Prop
  | [], m, Q => Keep m ∧ Q (true, false, 0#32, ()) m
  | it :: rest, m, Q =>
    Keep m ∧
    lkCps (lkFieldGetSpec 2) (it, ()) (fun (cs, ()) m1 =>
      ∃ n : Nat, lkIsRecCtorLoop S_hasOcc st n cs m1 Q fun m2 =>
        lkIsRecOuterLoop S_hasOcc st Keep rest m2 Q) m

/-- Exact WP contract for `lean::add_inductive_fn::is_rec`. -/
@[expose] def lkAddIndIsRecSpec (S_hasOcc : Spec [i64, i64] [i32]) :
    Spec [i64, i64] [.bool, .bool, i32] :=
  fun (_rt, st, ()) m Q _ =>
    ∃ (indData indSz : BitVec 64) (its : List (BitVec 64)),
      its.length = indSz.toNat ∧ indSz.toNat * 8 < 2 ^ 64 ∧
      lkIsRecOuterLoop S_hasOcc st
        (fun m' => ∃ R, (cell64 (st + 168#64) indData ⋆ cell64 (st + 176#64) indSz ⋆
          lkU64Array indData its ⋆ R) m')
        its m Q

private theorem lkListHeadSpec_mono4 : SpecMono lkListHeadSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem lkListTailSpec_mono4 : SpecMono lkListTailSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem lkScalarU8GetSpec_mono4 (off : Nat) : SpecMono (lkScalarU8GetSpec off) :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem lkExprDataSpec_mono4 : SpecMono lkExprDataSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hns, hdr, R, hm, hq⟩ hi; exact ⟨hns, hdr, R, hm, hi _ _ hq⟩
private theorem lkExprHasLooseBVarsSpec_mono4 : SpecMono lkExprHasLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExprHasLooseBVarsSpec] at h ⊢
  exact lkExprDataSpec_mono4 (e, ()) m _ _ _ _ h fun ⟨d, ⟨⟩⟩ m' hq => hi _ _ hq
private theorem lkIndCheckNoMVarFVarSpec_mono4 : SpecMono lkIndCheckNoMVarFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkIndCheckNoMVarFVarSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true; · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32; · rw [ite_eq_left ht2] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right ht2] at hbr ⊢
  by_cases ht1 : hdr.tag.setWidth 32 = 1#32; · rw [ite_eq_left ht1] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right ht1] at hbr ⊢
  by_cases hgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left hgt] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hgt] at hbr ⊢
  by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩; exact ⟨d, Rd, hmD, hi _ _ hq⟩
private theorem lkIsScalarSpec_mono4 : SpecMono lkIsScalarSpec := fun _ _ _ _ _ _ h hi => hi _ _ h
private theorem bv64_and1_ne_of_scalar {x : BitVec 64} (h : isTaggedScalar x = true) :
    x &&& 1#64 ≠ 0#64 := fun he => by simp [isTaggedScalar, he] at h
private theorem bv64_and1_eq_of_not_scalar {x : BitVec 64} (h : isTaggedScalar x = false) :
    x &&& 1#64 = 0#64 := Classical.byContradiction fun hne => by simp [isTaggedScalar, hne] at h

theorem lean__add_inductive_fn__is_rec_wp (Γ : Env)
    (S_hasOcc : Spec [i64, i64] [i32]) (hOccM : SpecMono S_hasOcc)
    (hCtors : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hCtorTy : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOcc : Γ.Has "lk_ind_has_ind_occ" S_hasOcc)
    (hTail : Γ.Has "lk_list_tail" lkListTailSpec) :
    ∀ xs m Q X, lkAddIndIsRecSpec S_hasOcc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__is_rec.body xs m Q X := by
  dsimp [lean__add_inductive_fn__is_rec]
  rintro ⟨rt, st, ⟨⟩⟩ m Q X ⟨indD, indSz, its, hlen, hfit, h0⟩
  unfold Func.wp lean__add_inductive_fn__is_rec_body
  let Keep : Mem 64 → Prop := fun m' =>
    ∃ R, (cell64 (st + 168#64) indD ⋆ cell64 (st + 176#64) indSz ⋆ lkU64Array indD its ⋆ R) m'
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => indSz.toNat - i.toNat) (fun i => i.toNat ≤ indSz.toNat)
    (fun i m1 => lkIsRecOuterLoop S_hasOcc st Keep (its.drop i.toNat) m1 Q)
    emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp, Keep] using h0))
    fun _L i m1 hile hInv ih => ?_
  rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
  by_cases hilt : i.toNat < indSz.toNat
  · have hult : i.ult indSz = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_lt4 hilt
    have hdp : its.drop i.toNat = (its[i.toNat]'(by omega)) :: its.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdp] at hInv; unfold lkIsRecOuterLoop at hInv; rcases hInv with ⟨⟨Rk, hmK⟩, hCtS⟩
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_ofNat i (by omega)
    have hsp := lkU64Array_split indD its i.toNat (by omega)
    have hmEl : (cell64 (st + 168#64) indD ⋆ cell64 (st + 176#64) indSz ⋆
        cell64 (indD + i * 8#64) (its[i.toNat]'(by omega)) ⋆
        (lkU64Array indD (its.take i.toNat) ⋆
         lkU64Array (indD + BitVec.ofNat 64 ((i.toNat + 1) * 8)) (its.drop (i.toNat + 1)) ⋆
         Rk)) m1 := by rw [hm8]; rw [hsp] at hmK; framecalc using hmK
    clear hmK
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hCtors (lkFieldGetSpec_mono 2) hCtS ?_; rintro ⟨cs0, ⟨⟩⟩ m2 ⟨n0, hCtor0⟩
      refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
        (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
        (fun s m3 => lkIsRecCtorLoop S_hasOcc st s.1 s.2 m3 Q fun m4 =>
          lkIsRecOuterLoop S_hasOcc st Keep (its.drop (i.toNat + 1)) m4 Q)
        emp (fun _LC hLC => hLC (n0, cs0) m2 trivial (by simpa [sep_emp] using hCtor0))
        fun _LC ⟨n, cs⟩ m3 _ hInvC ihC => ?_
      rw [sep_emp] at hInvC; dsimp only [Blocks.get] at hInvC ⊢
      cases n with
      | zero =>
        rcases hInvC with ⟨hNil, hAfterC⟩; clear ihC
        have hgo := ih (i + 1#64) m3 (by rw [hi1]; omega) (by rw [hi1]; omega)
          (by rw [sep_emp, hi1]; exact hAfterC)
        clear ih
        rcases hNil with rfl | hsc
        · sym => fsteps
        · have hand := bv64_and1_ne_of_scalar hsc
          by_cases hcs0 : cs = 0#64
          · subst hcs0; sym => fsteps
          · sym => fsteps
      | succ k =>
        rcases hInvC with ⟨hcsNe, hcsNs, hHdS⟩
        have hand0 := bv64_and1_eq_of_not_scalar hcsNs
        sym => fsteps; ftactic =>
          refine wp_call_m hHead lkListHeadSpec_mono4 hHdS ?_; rintro ⟨cd, ⟨⟩⟩ _ hTyS
          dsimp only at hTyS
          refine wp_call_m hCtorTy (lkFieldGetSpec_mono 1) hTyS ?_
          rintro ⟨cty, ⟨⟩⟩ m4 ⟨fuel0, hPi0⟩
          refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
            (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
            (fun s m5 => lkIsRecPiLoop S_hasOcc st s.1 s.2 m5 Q fun m6 =>
              lkCps lkListTailSpec (cs, ()) (fun (nxt, ()) m7 =>
                lkIsRecCtorLoop S_hasOcc st k nxt m7 Q fun m8 =>
                  lkIsRecOuterLoop S_hasOcc st Keep (its.drop (i.toNat + 1)) m8 Q) m6)
            emp (fun _LP hLP => hLP (fuel0, cty) m4 trivial (by simpa [sep_emp] using hPi0))
            fun _LP ⟨fl, t⟩ m5 _ hInvP ihP => ?_
          rw [sep_emp] at hInvP; dsimp only [Blocks.get] at hInvP ⊢
          cases fl with
          | zero => exact False.elim hInvP
          | succ f' =>
            refine wp_call_m hTag lkObjTagSpec_mono hInvP ?_; rintro ⟨tag, ⟨⟩⟩ m6 h6
            dsimp only at h6
            by_cases ht7 : tag = 7#32
            · rw [ite_eq_left ht7] at h6; subst ht7; sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hGet lkCtorGetSpec_mono h6 ?_; rintro ⟨dom, ⟨⟩⟩ _ hOccS
                dsimp only at hOccS; sym => fsteps; ftactic =>
                  refine wp_call_m hOcc hOccM hOccS ?_; rintro ⟨ho, ⟨⟩⟩ m7 h7; dsimp only at h7
                  by_cases h2e : ho = 2#32
                  · rw [ite_eq_left h2e] at h7; subst h2e; clear ih ihC ihP; sym => fsteps
                  rw [ite_eq_right h2e] at h7
                  by_cases h0e : ho ≠ 0#32
                  · rw [ite_eq_left h0e] at h7; clear ih ihC ihP; sym => fsteps
                  rw [ite_eq_right h0e] at h7
                  have hho0 : ho = 0#32 := Decidable.of_not_not h0e; subst hho0
                  sym => fsteps; ftactic =>
                    refine wp_call_m hGet lkCtorGetSpec_mono h7 ?_; rintro ⟨bd, ⟨⟩⟩ m8 hNextP
                    exact ihP (f', bd) m8 (Nat.lt_succ_self f') trivial
                      (by rw [sep_emp]; exact hNextP)
            · rw [ite_eq_right ht7] at h6; clear ihP; sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hTail lkListTailSpec_mono4 h6 ?_; rintro ⟨nxt, ⟨⟩⟩ m7 hNextC
                exact ihC (k, nxt) m7 (Nat.lt_succ_self k) trivial (by rw [sep_emp]; exact hNextC)
  · have hult : i.ult indSz = false := by simp [BitVec.ult, hilt]
    have hdnil : its.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdnil] at hInv; unfold lkIsRecOuterLoop at hInv
    rcases hInv with ⟨⟨Rk, hmK⟩, hQ0⟩; clear ih; sym => fsteps

/-- Pure per-inductive projection/eta specification mirroring `add_inductive_fn::init_projs_eta`. -/
@[expose] def lkProjsEtaStepOk (hasProj hasEta : BitVec 8) (nct nind : BitVec 64)
    (isImpred : BitVec 32) (isRec : Bool) : Bool :=
  if hasProj = 0#8 then decide (hasEta = 0#8)
  else decide (nct = 1#64 ∧ nind = 0#64 ∧ isImpred = 0#32 ∧ (hasEta = 0#8 ∨ isRec = false))

/-- Per-element CPS chain for `lean::add_inductive_fn::init_projs_eta`. -/
@[expose] def lkInitProjsEtaChain (S_isRec : Spec [i64, i64] [.bool, .bool, i32])
    (rt st indD indSz nindP projP etaP : BitVec 64) (isImpred : BitVec 32) :
    Nat → List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8) → Mem 64 →
    Post [.bool, i32] → Prop
  | _, [], m, Q =>
    (∃ Rk, (cell64 (st + 176#64) indSz ⋆ Rk) m) ∧ Q (true, 0#32, ()) m
  | idx, (it, nind, oldP, oldE) :: rest, m, Q =>
    let idxBv := BitVec.ofNat 64 idx
    (∃ R0, (cell64 (st + 168#64) indD ⋆ cell64 (st + 176#64) indSz ⋆
      cell64 (indD + BitVec.ofNat 64 (idx * 8)) it ⋆ R0) m) ∧
    lkCps (lkScalarU8GetSpec 26) (it, ()) (fun (hp, ()) m1 =>
      if hp = 0#32 then
        lkCps (lkScalarU8GetSpec 27) (it, ()) (fun (he, ()) m2 =>
          if he ≠ 0#32 then Q (false, 18#32, ()) m2
          else
            ∃ Rw, (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
              cell (t := i8) (projP + idxBv) oldP ⋆ cell (t := i8) (etaP + idxBv) oldE ⋆ Rw) m2 ∧
            ∀ m3, (cell64 (st + 272#64) projP ⋆ cell64 (st + 280#64) etaP ⋆
              cell (t := i8) (projP + idxBv) 0#8 ⋆ cell (t := i8) (etaP + idxBv) 0#8 ⋆ Rw) m3 →
              lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred
                (idx + 1) rest m3 Q) m1
      else
        lkCps (lkFieldGetSpec 2) (it, ()) (fun (cs, ()) =>
        lkCps lkListLenSpec (cs, ()) (fun (nct, ()) m2 =>
          if nct ≠ 1#64 then Q (false, 18#32, ()) m2
          else
            ∃ Rn, (cell64 (st + 144#64) nindP ⋆
              cell64 (nindP + BitVec.ofNat 64 (idx * 8)) nind ⋆
              cell (t := i32) (st + 264#64) isImpred ⋆ Rn) m2 ∧
            if nind ≠ 0#64 then Q (false, 18#32, ()) m2
            else if isImpred ≠ 0#32 then Q (false, 18#32, ()) m2
            else
              ∃ Rp, (cell64 (st + 272#64) projP ⋆ cell (t := i8) (projP + idxBv) oldP ⋆ Rp) m2 ∧
              ∀ m3, (cell64 (st + 272#64) projP ⋆ cell (t := i8) (projP + idxBv) 1#8 ⋆ Rp) m3 →
                lkCps (lkScalarU8GetSpec 27) (it, ()) (fun (he, ()) m4 =>
                  if he ≠ 0#32 then
                    lkCps S_isRec (rt, st, ()) (fun (ok, isRec, err, ()) m5 =>
                      if ok = false then Q (false, err, ()) m5
                      else if isRec then Q (false, 18#32, ()) m5
                      else
                        ∃ Re, (cell64 (st + 280#64) etaP ⋆ cell (t := i8) (etaP + idxBv) oldE ⋆
                          Re) m5 ∧
                        ∀ m6, (cell64 (st + 280#64) etaP ⋆ cell (t := i8) (etaP + idxBv) 1#8 ⋆
                          Re) m6 →
                          lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred
                            (idx + 1) rest m6 Q) m4
                  else
                    ∃ Re, (cell64 (st + 280#64) etaP ⋆ cell (t := i8) (etaP + idxBv) oldE ⋆
                      Re) m4 ∧
                    ∀ m5, (cell64 (st + 280#64) etaP ⋆ cell (t := i8) (etaP + idxBv) 0#8 ⋆
                      Re) m5 →
                      lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred
                        (idx + 1) rest m5 Q) m3)) m1) m

/-- Exact WP contract for `lean::add_inductive_fn::init_projs_eta` (Lean 4.38.0). -/
@[expose] def lkAddIndInitProjsEtaSpec (S_isRec : Spec [i64, i64] [.bool, .bool, i32]) :
    Spec [i64, i64] [.bool, i32] :=
  fun (rt, st, ()) m Q _ =>
    ∃ (indD indSz nindP projP etaP : BitVec 64) (isImpred : BitVec 32)
      (rows : List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8)),
      rows.length = indSz.toNat ∧ indSz.toNat * 8 < 2 ^ 64 ∧
      lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred 0 rows m Q

theorem lean__add_inductive_fn__init_projs_eta_wp (Γ : Env)
    (S_isRec : Spec [i64, i64] [.bool, .bool, i32]) (hRecM : SpecMono S_isRec)
    (hHasP : Γ.Has "lk_indtype_has_projections" (lkScalarU8GetSpec 26))
    (hCtors : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hLen : Γ.Has "lk_list_len" lkListLenSpec)
    (hHasE : Γ.Has "lk_indtype_has_eta" (lkScalarU8GetSpec 27))
    (hIsRec : Γ.Has "lean__add_inductive_fn__is_rec" S_isRec) :
    ∀ xs m Q X, lkAddIndInitProjsEtaSpec S_isRec xs m Q X →
      Func.wp Γ lean__add_inductive_fn__init_projs_eta.body xs m Q X := by
  dsimp [lean__add_inductive_fn__init_projs_eta]; rintro ⟨rt, st, ⟨⟩⟩ m Q X
    ⟨indD, indSz, nindP, projP, etaP, isImpred, rows, hlen, hfit, hCh0⟩
  unfold Func.wp lean__add_inductive_fn__init_projs_eta_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => indSz.toNat - i.toNat) (fun i => i.toNat ≤ indSz.toNat)
    (fun i m1 => lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred
      i.toNat (rows.drop i.toNat) m1 Q)
    emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hCh0))
    fun _L i m1 hile hInv ih => ?_
  rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
  by_cases hilt : i.toNat < indSz.toNat
  · have hult : i.ult indSz = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_lt4 hilt
    have hiBv : BitVec.ofNat 64 i.toNat = i := by apply BitVec.eq_of_toNat_eq; simp
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_ofNat i (by omega)
    have hdp : rows.drop i.toNat = (rows[i.toNat]'(by omega)) :: rows.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rcases hrow : rows[i.toNat]'(by omega) with ⟨it, nind, oldP, oldE⟩
    rw [hdp, hrow] at hInv; unfold lkInitProjsEtaChain at hInv
    rcases hInv with ⟨⟨R0, hm0⟩, hHasPS⟩
    rw [← hm8] at hm0
    sym => fsteps; ftactic =>
      clear hm0
      refine wp_call_m hHasP (lkScalarU8GetSpec_mono4 26) hHasPS ?_
      rintro ⟨hp, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hhp0 : hp = 0#32
      · rw [ite_eq_left hhp0] at h2; subst hhp0; sym => fsteps; ftactic =>
          refine wp_call_m hHasE (lkScalarU8GetSpec_mono4 27) h2 ?_
          rintro ⟨he, ⟨⟩⟩ m3 h3; dsimp only at h3
          by_cases hhe : he ≠ 0#32
          · rw [ite_eq_left hhe] at h3; clear ih; sym => fsteps
          rw [ite_eq_right hhe] at h3; have hhe0 : he = 0#32 := Decidable.of_not_not hhe; subst hhe0
          rcases h3 with ⟨Rw, hmW, hAfterW⟩; rw [hiBv] at hmW hAfterW
          sym =>
            fsteps
            tactic => rw [show (1 : BitVec 64) = 1#64 from rfl, hi1]; omega
            tactic => rw [show (1 : BitVec 64) = 1#64 from rfl, hi1]; omega
            tactic =>
              rename_i m4 hm4
              rw [sep_emp, show (1 : BitVec 64) = 1#64 from rfl, hi1]
              exact hAfterW m4 (by framecalc using hm4)
      rw [ite_eq_right hhp0] at h2; sym => fsteps; ftactic =>
        refine wp_call_m hCtors (lkFieldGetSpec_mono 2) h2 ?_; rintro ⟨cs, ⟨⟩⟩ _ hLenS
        dsimp only at hLenS
        refine wp_call_m hLen lkListLenSpec_mono hLenS ?_; rintro ⟨nct, ⟨⟩⟩ m3 h3; dsimp only at h3
        by_cases hnc : nct ≠ 1#64
        · rw [ite_eq_left hnc] at h3; clear ih; sym => fsteps
        rw [ite_eq_right hnc] at h3; have hnc1 : nct = 1#64 := Decidable.of_not_not hnc; subst hnc1
        rcases h3 with ⟨Rn, hmN, hBrN⟩; rw [← hm8] at hmN
        by_cases hni : nind ≠ 0#64
        · rw [ite_eq_left hni] at hBrN; clear ih; sym => fsteps
        rw [ite_eq_right hni] at hBrN
        have hni0 : nind = 0#64 := Decidable.of_not_not hni; subst hni0
        by_cases himp : isImpred ≠ 0#32
        · rw [ite_eq_left himp] at hBrN; clear ih; sym => fsteps
        rw [ite_eq_right himp] at hBrN
        have himp0 : isImpred = 0#32 := Decidable.of_not_not himp; subst himp0
        rcases hBrN with ⟨Rp, hmP, hAfterP⟩; rw [hiBv] at hmP hAfterP
        sym => fsteps; ftactic =>
          clear hmN
          sym => fsteps; ftactic =>
            rename_i m4 hm4
            have hHasES := hAfterP m4 (by framecalc using hm4)
            refine wp_call_m hHasE (lkScalarU8GetSpec_mono4 27) hHasES ?_
            rintro ⟨he, ⟨⟩⟩ m5 h5; dsimp only at h5
            by_cases hhe : he ≠ 0#32
            · rw [ite_eq_left hhe] at h5; sym => fsteps; ftactic =>
                refine wp_call_m hIsRec hRecM h5 ?_
                rintro ⟨ok, isRec, err, ⟨⟩⟩ m6 h6; dsimp only at h6
                cases ok
                · simp only [↓reduceIte] at h6; clear ih; sym => fsteps
                simp only [Bool.true_eq_false, ↓reduceIte] at h6
                cases isRec
                · simp only [Bool.false_eq_true, ↓reduceIte] at h6
                  rcases h6 with ⟨Re, hmE, hAfterE⟩
                  sym =>
                    fsteps
                    tactic => rw [show (1 : BitVec 64) = 1#64 from rfl, hi1]; omega
                    tactic => rw [show (1 : BitVec 64) = 1#64 from rfl, hi1]; omega
                    tactic =>
                      rename_i m7 hm7
                      rw [sep_emp, show (1 : BitVec 64) = 1#64 from rfl, hi1]
                      exact hAfterE m7 (by framecalc using hm7)
                · simp only [↓reduceIte] at h6; clear ih; sym => fsteps
            · rw [ite_eq_right hhe] at h5; have hhe0 : he = 0#32 := Decidable.of_not_not hhe
              subst hhe0; rcases h5 with ⟨Re, hmE, hAfterE⟩
              sym =>
                fsteps
                tactic => rw [show (1 : BitVec 64) = 1#64 from rfl, hi1]; omega
                tactic => rw [show (1 : BitVec 64) = 1#64 from rfl, hi1]; omega
                tactic =>
                  rename_i m6 hm6
                  rw [sep_emp, show (1 : BitVec 64) = 1#64 from rfl, hi1]
                  exact hAfterE m6 (by framecalc using hm6)
  · have hult : i.ult indSz = false := by simp [BitVec.ult, hilt]
    have hdnil : rows.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdnil] at hInv; unfold lkInitProjsEtaChain at hInv
    rcases hInv with ⟨⟨Rk, hmK⟩, hQ0⟩; clear ih; sym => fsteps

/-- Pure soundness characterization of Lean 4.38.0 `init_projs_eta` (`inductive.cpp:580`). -/
theorem lkProjsEtaStepOk_sound {hp he : BitVec 8} {nct nind : BitVec 64}
    {isImpred : BitVec 32} {isRec : Bool}
    (h : lkProjsEtaStepOk hp he nct nind isImpred isRec = true) :
    (he ≠ 0#8 → hp ≠ 0#8 ∧ isRec = false) ∧
    (hp ≠ 0#8 → nct = 1#64 ∧ nind = 0#64 ∧ isImpred = 0#32) := by
  unfold lkProjsEtaStepOk at h
  by_cases h0 : hp = 0#8
  · rw [ite_eq_left h0] at h; simp only [decide_eq_true_eq] at h
    exact ⟨fun hne => absurd h hne, fun hne => absurd h0 hne⟩
  · rw [ite_eq_right h0] at h; simp only [decide_eq_true_eq] at h
    rcases h with ⟨h1, h2, h3, h4⟩
    refine ⟨fun hne => ⟨h0, ?_⟩, fun _ => ⟨h1, h2, h3⟩⟩
    rcases h4 with h4a | h4b
    · exact absurd h4a hne
    · exact h4b

/-- Per-row soundness witness derived by `lean__add_inductive_fn__init_projs_eta_wp_sound`:
connects exact `BitVec 8` bytes read at `it + 34`/`it + 35` and written at `projP + k`/`etaP + k`
directly to `lkProjsEtaStepOk` and `lkProjsEtaStepOk_sound`. -/
@[expose] def lkProjsEtaRowValid (projP etaP it nind : BitVec 64) (isImpred : BitVec 32)
    (k : Nat) (hp he wP wE : BitVec 8) (nct : BitVec 64) (isRec : Bool) : Prop :=
  (∃ mHp R, (cell (t := i8) (it + 34#64) hp ⋆ R) mHp) ∧
  (∃ mHe R, (cell (t := i8) (it + 35#64) he ⋆ R) mHe) ∧
  (∃ mP R, (cell (t := i8) (projP + BitVec.ofNat 64 k) wP ⋆ R) mP) ∧
  (∃ mE R, (cell (t := i8) (etaP + BitVec.ofNat 64 k) wE ⋆ R) mE) ∧
  lkProjsEtaStepOk hp he nct nind isImpred isRec = true ∧
  (he ≠ 0#8 → hp ≠ 0#8 ∧ isRec = false) ∧
  (hp ≠ 0#8 → nct = 1#64 ∧ nind = 0#64 ∧ isImpred = 0#32) ∧
  wP = (if hp = 0#8 then 0#8 else 1#8) ∧ wE = (if he = 0#8 then 0#8 else 1#8)

/-- Statement of the `Func.wp` soundness bridge for `lean::add_inductive_fn::init_projs_eta`. -/
abbrev InitProjsEtaWpSoundProp : Prop :=
  ∀ (Γ : Env) (S_isRec : Spec [i64, i64] [.bool, .bool, i32]), SpecMono S_isRec →
    Γ.Has "lk_indtype_has_projections" (lkScalarU8GetSpec 26) →
    Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2) → Γ.Has "lk_list_len" lkListLenSpec →
    Γ.Has "lk_indtype_has_eta" (lkScalarU8GetSpec 27) →
    Γ.Has "lean__add_inductive_fn__is_rec" S_isRec →
    ∀ {rt st indD indSz nindP projP etaP : BitVec 64} {isImpred : BitVec 32}
      {rows : List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8)}
      {m : Mem 64} {Q : Post [.bool, i32]},
      rows.length = indSz.toNat → indSz.toNat * 8 < 2 ^ 64 →
      lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred 0 rows m Q →
      Func.wp Γ lean__add_inductive_fn__init_projs_eta.body (rt, st, ()) m
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = true → err = 0#32 ∧
            ∃ (ws : List (BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 64 × Bool))
              (hwl : ws.length = rows.length), ∀ k (hk : k < rows.length),
                let (it, nind, _, _) := rows[k]'hk
                let (hp, he, wP, wE, nct, isRec) := ws[k]'(hwl.symm ▸ hk)
                lkProjsEtaRowValid projP etaP it nind isImpred k hp he wP wE nct isRec))
        (fun _ _ _ _ => False)

/-- **Honest `Func.wp` Soundness Bridge (`init_projs_eta` → `lkProjsEtaStepOk_sound`)**:
Composes `lean__add_inductive_fn__init_projs_eta_wp` directly with `lkProjsEtaStepOk_sound`,
aligning `lkScalarU8GetSpec 26`/`27`'s `BitVec 8 → BitVec 32` zero-extension and proving that on
`ok = true`, `err = 0#32` and every row `k` validates `lkProjsEtaStepOk` and writes exact bytes! -/
theorem lean__add_inductive_fn__init_projs_eta_wp_sound : InitProjsEtaWpSoundProp := by
  intro Γ S_isRec hRecM hHasP hCtors hLen hHasE hIsRec
    rt st indD indSz nindP projP etaP isImpred rows m Q hLenR hFitR hChain
  have hSw0 : ∀ v : BitVec 8, v.setWidth 32 = 0#32 ↔ v = 0#8 := fun v => bv8_sw32_eq_iff v 0#8
  have hStep : ∀ (idx : Nat) (rs : List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8))
      (m0 : Mem 64) (Q1 Q2 : Post [.bool, i32]),
      lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred idx rs m0 Q1 →
      (∀ ok err m', Q1 (ok, err, ()) m' →
        (ok = true → err = 0#32 ∧
          ∃ (ws : List (BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 64 × Bool))
            (hwl : ws.length = rs.length), ∀ k (hk : k < rs.length),
              let (it, nind, _, _) := rs[k]'hk
              let (hp, he, wP, wE, nct, isRec) := ws[k]'(hwl.symm ▸ hk)
              lkProjsEtaRowValid projP etaP it nind isImpred (idx + k) hp he wP wE nct isRec) →
        Q2 (ok, err, ()) m') →
      lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred idx rs m0 Q2 := by
    intro idx rs; induction rs generalizing idx with
    | nil =>
      intro m0 Q1 Q2 ⟨hk, hq⟩ hi
      exact ⟨hk, hi true 0#32 m0 hq fun _ => ⟨rfl, [], rfl, fun _ h => by simp at h⟩⟩
    | cons row rest ih =>
      rcases row with ⟨it, nind, oldP, oldE⟩
      intro m0 Q1 Q2 ⟨hR0, hp8, Rhp, hmHp, hHpBr⟩ hi
      have hTail : ∀ (hp he wP wE : BitVec 8) (nct : BitVec 64) (isRec : Bool),
          lkProjsEtaRowValid projP etaP it nind isImpred idx hp he wP wE nct isRec →
          ∀ mT, lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred
            (idx + 1) rest mT Q1 →
          lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred
            (idx + 1) rest mT Q2 := fun hp he wP wE nct isRec hV mT hN =>
        ih (idx + 1) mT Q1 Q2 hN fun ok err m' hq hok => hi ok err m' hq fun ht => by
          rcases hok ht with ⟨rfl, ws, hwl, hwv⟩
          refine ⟨rfl, (hp, he, wP, wE, nct, isRec) :: ws, by simp [hwl], fun k hk => ?_⟩
          cases k with
          | zero => simpa using hV
          | succ k' =>
            have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
            simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hwv k' hk'
      refine ⟨hR0, hp8, Rhp, hmHp, ?_⟩; dsimp only at hHpBr ⊢
      by_cases hhp : hp8.setWidth 32 = 0#32
      · rw [ite_eq_left hhp] at hHpBr ⊢; have hp0 : hp8 = 0#8 := (hSw0 hp8).mp hhp
        rcases hHpBr with ⟨he8, Rhe, hmHe, hHeBr⟩; refine ⟨he8, Rhe, hmHe, ?_⟩
        dsimp only at hHeBr ⊢
        by_cases hhe : he8.setWidth 32 ≠ 0#32
        · rw [ite_eq_left hhe] at hHeBr ⊢; exact hi false 18#32 m0 hHeBr (fun h => by cases h)
        rw [ite_eq_right hhe] at hHeBr ⊢
        have he0 : he8 = 0#8 := (hSw0 he8).mp (Decidable.of_not_not hhe)
        rcases hHeBr with ⟨Rw, hmW, hNext⟩; refine ⟨Rw, hmW, fun m3 hm3 => ?_⟩
        have hOk : lkProjsEtaStepOk hp8 he8 0#64 nind isImpred false = true := by
          simp [lkProjsEtaStepOk, hp0, he0]
        have hSnd := lkProjsEtaStepOk_sound hOk
        exact hTail hp8 he8 0#8 0#8 0#64 false
          ⟨⟨m0, Rhp, hmHp⟩, ⟨m0, Rhe, hmHe⟩, ⟨m3, _, by framecalc using hm3⟩,
           ⟨m3, _, by framecalc using hm3⟩, hOk, hSnd.1, hSnd.2, by simp [hp0], by simp [he0]⟩
          m3 (hNext m3 hm3)
      · rw [ite_eq_right hhp] at hHpBr ⊢; have hpNe : hp8 ≠ 0#8 := fun h => hhp ((hSw0 hp8).mpr h)
        refine lkCps_mono (lkFieldGetSpec_mono 2) hHpBr fun ⟨cs, ⟨⟩⟩ _ hLenS =>
          lkCps_mono lkListLenSpec_mono hLenS fun ⟨nct, ⟨⟩⟩ m2 h2 => ?_
        dsimp only at h2 ⊢
        by_cases hnc : nct ≠ 1#64
        · rw [ite_eq_left hnc] at h2 ⊢; exact hi false 18#32 m2 h2 (fun h => by cases h)
        rw [ite_eq_right hnc] at h2 ⊢; have hnc1 : nct = 1#64 := Decidable.of_not_not hnc
        rcases h2 with ⟨Rn, hmN, hBrN⟩; refine ⟨Rn, hmN, ?_⟩
        by_cases hni : nind ≠ 0#64
        · rw [ite_eq_left hni] at hBrN ⊢; exact hi false 18#32 m2 hBrN (fun h => by cases h)
        rw [ite_eq_right hni] at hBrN ⊢; have hni0 : nind = 0#64 := Decidable.of_not_not hni
        by_cases himp : isImpred ≠ 0#32
        · rw [ite_eq_left himp] at hBrN ⊢; exact hi false 18#32 m2 hBrN (fun h => by cases h)
        rw [ite_eq_right himp] at hBrN ⊢; have himp0 : isImpred = 0#32 := Decidable.of_not_not himp
        rcases hBrN with ⟨Rp, hmP, hAfterP⟩; refine ⟨Rp, hmP, fun m3 hm3 => ?_⟩
        rcases hAfterP m3 hm3 with ⟨he8, Rhe, hmHe, hHeBr⟩; refine ⟨he8, Rhe, hmHe, ?_⟩
        dsimp only at hHeBr ⊢
        by_cases hhe : he8.setWidth 32 ≠ 0#32
        · rw [ite_eq_left hhe] at hHeBr ⊢
          have heNe : he8 ≠ 0#8 := fun h => hhe ((hSw0 he8).mpr h)
          refine lkCps_mono hRecM hHeBr fun ⟨okR, isRec, errR, ⟨⟩⟩ m5 h5 => ?_
          dsimp only at h5 ⊢
          cases okR
          · simp only [↓reduceIte] at h5 ⊢; exact hi false errR m5 h5 (fun h => by cases h)
          simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
          cases isRec
          · simp only [Bool.false_eq_true, ↓reduceIte] at h5 ⊢
            rcases h5 with ⟨Re, hmE, hAfterE⟩; refine ⟨Re, hmE, fun m6 hm6 => ?_⟩
            have hOk : lkProjsEtaStepOk hp8 he8 nct nind isImpred false = true := by
              simp [lkProjsEtaStepOk, hpNe, hnc1, hni0, himp0]
            have hSnd := lkProjsEtaStepOk_sound hOk
            exact hTail hp8 he8 1#8 1#8 nct false
              ⟨⟨m0, Rhp, hmHp⟩, ⟨m3, Rhe, hmHe⟩, ⟨m3, _, by framecalc using hm3⟩,
               ⟨m6, _, by framecalc using hm6⟩, hOk, hSnd.1, hSnd.2, by simp [hpNe], by simp [heNe]⟩
              m6 (hAfterE m6 hm6)
          · simp only [↓reduceIte] at h5 ⊢; exact hi false 18#32 m5 h5 (fun h => by cases h)
        · rw [ite_eq_right hhe] at hHeBr ⊢
          have he0 : he8 = 0#8 := (hSw0 he8).mp (Decidable.of_not_not hhe)
          rcases hHeBr with ⟨Re, hmE, hAfterE⟩; refine ⟨Re, hmE, fun m5 hm5 => ?_⟩
          have hOk : lkProjsEtaStepOk hp8 he8 nct nind isImpred false = true := by
            simp [lkProjsEtaStepOk, hpNe, hnc1, hni0, himp0, he0]
          have hSnd := lkProjsEtaStepOk_sound hOk
          exact hTail hp8 he8 1#8 0#8 nct false
            ⟨⟨m0, Rhp, hmHp⟩, ⟨m3, Rhe, hmHe⟩, ⟨m3, _, by framecalc using hm3⟩,
             ⟨m5, _, by framecalc using hm5⟩, hOk, hSnd.1, hSnd.2, by simp [hpNe], by simp [he0]⟩
            m5 (hAfterE m5 hm5)
  apply lean__add_inductive_fn__init_projs_eta_wp Γ S_isRec hRecM hHasP hCtors hLen hHasE hIsRec
  exact ⟨indD, indSz, nindP, projP, etaP, isImpred, rows, hLenR, hFitR,
    hStep 0 rows m Q _ hChain fun ok err m' hq hok => ⟨hq, by simpa using hok⟩⟩

@[expose] def lkIndMapStructRc (r : BitVec 32) : BitVec 32 :=
  if r = 15#32 then 1#32 else if r = 4#32 then 5#32 else if r = 5#32 then 20#32 else 2#32

@[expose] def lkPrecheckCtorLoop (S_st : Spec [i64, i64] [i32])
    (S_noNest : Spec [i64, i64, i64] [i32])
    (rt pool : BitVec 64) : Nat → BitVec 64 → Mem 64 → Post [.bool, i32] → (Mem 64 → Prop) → Prop
  | 0, cs, m, _, Knext => (cs = 0#64 ∨ isTaggedScalar cs = true) ∧ Knext m
  | n + 1, cs, m, Q, Knext =>
    cs ≠ 0#64 ∧ isTaggedScalar cs = false ∧
    lkCps lkListHeadSpec (cs, ()) (fun (cd, ()) =>
    lkCps (lkFieldGetSpec 1) (cd, ()) (fun (cty, ()) =>
    lkCps S_st (rt, cty, ()) (fun (rs, ()) m1s =>
      if rs ≠ 0#32 then Q (false, lkIndMapStructRc rs, ()) m1s
      else lkCps lkIndCheckNoMVarFVarSpec (cty, ()) (fun (rc1, ()) m1 =>
        if rc1 ≠ 0#32 then Q (false, rc1, ()) m1
        else lkCps lkExprHasLooseBVarsSpec (cty, ()) (fun (lb, ()) m2 =>
          if lb ≠ 0#32 then Q (false, 19#32, ()) m2
          else lkCps S_noNest (rt, pool, cty, ()) (fun (rc2, ()) m3 =>
            if rc2 ≠ 0#32 then Q (false, rc2, ()) m3
            else lkCps lkListTailSpec (cs, ()) (fun (nxt, ()) m4 =>
              lkPrecheckCtorLoop S_st S_noNest rt pool n nxt m4 Q Knext) m3) m2) m1) m1s))) m

@[expose] def lkPrecheckTypesLoop (S_st : Spec [i64, i64] [i32])
    (S_noNest : Spec [i64, i64, i64] [i32])
    (rt pool : BitVec 64) : Nat → BitVec 64 → Mem 64 → Post [.bool, i32] → (Mem 64 → Prop) → Prop
  | 0, ts, m, _, Knext => (ts = 0#64 ∨ isTaggedScalar ts = true) ∧ Knext m
  | n + 1, ts, m, Q, Knext =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    lkCps lkListHeadSpec (ts, ()) (fun (it, ()) =>
    lkCps (lkFieldGetSpec 1) (it, ()) (fun (ity, ()) =>
    lkCps S_st (rt, ity, ()) (fun (rs, ()) m1s =>
      if rs ≠ 0#32 then Q (false, lkIndMapStructRc rs, ()) m1s
      else lkCps lkIndCheckNoMVarFVarSpec (ity, ()) (fun (rc1, ()) m1 =>
        if rc1 ≠ 0#32 then Q (false, rc1, ()) m1
        else lkCps lkExprHasLooseBVarsSpec (ity, ()) (fun (lb, ()) m2 =>
          if lb ≠ 0#32 then Q (false, 19#32, ()) m2
          else lkCps S_noNest (rt, pool, ity, ()) (fun (rc2, ()) m3 =>
            if rc2 ≠ 0#32 then Q (false, rc2, ()) m3
            else lkCps (lkFieldGetSpec 2) (it, ()) (fun (cs, ()) m4 =>
              ∃ nc : Nat, lkPrecheckCtorLoop S_st S_noNest rt pool nc cs m4 Q fun m5 =>
                lkCps lkListTailSpec (ts, ()) (fun (nxt, ()) m6 =>
                  lkPrecheckTypesLoop S_st S_noNest rt pool n nxt m6 Q Knext) m5) m3) m2) m1)
        m1s))) m

@[expose] def lkPrecheckDeclSpec (S_st : Spec [i64, i64] [i32])
    (S_noNest : Spec [i64, i64, i64] [i32])
    (S_unif : Spec [i64, i64, i64] [.bool, i32]) : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, decl, ()) m Q _ =>
    lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
      if k ≠ 6#32 then Q (false, 2#32, ()) m1
      else lkCps (lkFieldGetSpec 2) (decl, ()) (fun (ts, ()) m2 =>
        ∃ nt : Nat, lkPrecheckTypesLoop S_st S_noNest rt pool nt ts m2 Q fun m3 =>
          lkCps S_unif (rt, pool, decl, ()) Q m3) m1) m

theorem lean__precheck_decl_wp (Γ : Env)
    (S_st : Spec [i64, i64] [i32]) (hStM : SpecMono S_st)
    (S_noNest : Spec [i64, i64, i64] [i32]) (hNestM : SpecMono S_noNest)
    (S_unif : Spec [i64, i64, i64] [.bool, i32]) (hUnifM : SpecMono S_unif)
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hTypes : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hItTy : Γ.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hNoMv : Γ.Has "lk_ind_check_no_mvar_fvar" lkIndCheckNoMVarFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" S_st)
    (hLoose : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
    (hNoNest : Γ.Has "lk_ind_check_no_nested_aux" S_noNest)
    (hCtors : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hCtorTy : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hUnif : Γ.Has "lean__check_uniform_ind_occs" S_unif) :
    ∀ xs m Q X, lkPrecheckDeclSpec S_st S_noNest S_unif xs m Q X →
      Func.wp Γ lean__precheck_decl.body xs m Q X := by
  dsimp [lean__precheck_decl]; rintro ⟨rt, pool, decl, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lean__precheck_decl_body; dsimp only [lkPrecheckDeclSpec] at hspec
  refine wp_call_m hKind lkObjTagSpec_mono hspec ?_; rintro ⟨k, ⟨⟩⟩ m1 h1; dsimp only at h1
  by_cases hk : k ≠ 6#32
  · rw [ite_eq_left hk] at h1; sym => fsteps
  rw [ite_eq_right hk] at h1; have hk6 : k = 6#32 := Decidable.of_not_not hk; subst hk6
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hTypes (lkFieldGetSpec_mono 2) h1 ?_; rintro ⟨ts0, ⟨⟩⟩ m2 ⟨nt0, hLoop0⟩
    refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
      (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
      (fun s m3 => lkPrecheckTypesLoop S_st S_noNest rt pool s.1 s.2 m3 Q fun m4 =>
        @lkCps [i64, i64, i64] [.bool, i32] S_unif (rt, pool, decl, ()) Q m4)
      emp (fun _LT hLT => hLT (nt0, ts0) m2 trivial (by simpa [sep_emp] using hLoop0))
      fun _LT ⟨nt, ts⟩ m3 _ hInvT ihT => ?_
    rw [sep_emp] at hInvT; dsimp only [Blocks.get] at hInvT ⊢
    cases nt with
    | zero =>
      rcases hInvT with ⟨hNil, hUnifS⟩; clear ihT
      rcases hNil with rfl | hsc
      · sym => fsteps; ftactic => exact wp_call_m hUnif hUnifM hUnifS fun _ _ hq => hq
      · have hand := bv64_and1_ne_of_scalar hsc
        sym => fsteps; ftactic =>
          exact wp_call_m hUnif hUnifM hUnifS fun _ _ hq => hq
    | succ kt =>
      rcases hInvT with ⟨htsNe, htsNs, hHdS⟩
      have hand0 := bv64_and1_eq_of_not_scalar htsNs
      sym => fsteps; ftactic =>
        refine wp_call_m hHead lkListHeadSpec_mono4 hHdS ?_; rintro ⟨it, ⟨⟩⟩ _ hTyS
        dsimp only at hTyS
        refine wp_call_m hItTy (lkFieldGetSpec_mono 1) hTyS ?_; rintro ⟨ity, ⟨⟩⟩ _ hStS
        dsimp only at hStS; sym => fsteps; ftactic =>
        refine wp_call_m hStruct hStM hStS ?_; rintro ⟨rs1, ⟨⟩⟩ m4s h4s; dsimp only at h4s
        by_cases hrs1 : rs1 ≠ 0#32
        · rw [ite_eq_left hrs1] at h4s; clear ihT; unfold lkIndMapStructRc at h4s
          by_cases h15 : rs1 = 15#32; · rw [ite_eq_left h15] at h4s; subst h15; sym => fsteps
          rw [ite_eq_right h15] at h4s
          by_cases h4 : rs1 = 4#32; · rw [ite_eq_left h4] at h4s; subst h4; sym => fsteps
          rw [ite_eq_right h4] at h4s
          by_cases h5 : rs1 = 5#32; · rw [ite_eq_left h5] at h4s; subst h5; sym => fsteps
          rw [ite_eq_right h5] at h4s; sym => fsteps
        rw [ite_eq_right hrs1] at h4s; have hrs1z : rs1 = 0#32 := Decidable.of_not_not hrs1
        subst hrs1z; sym => fsteps; ftactic =>
          refine wp_call_m hNoMv lkIndCheckNoMVarFVarSpec_mono4 h4s ?_; rintro ⟨rc1, ⟨⟩⟩ m4 h4
          dsimp only at h4
          by_cases hrc1 : rc1 ≠ 0#32; · rw [ite_eq_left hrc1] at h4; clear ihT; sym => fsteps
          rw [ite_eq_right hrc1] at h4; have h1z : rc1 = 0#32 := Decidable.of_not_not hrc1
          subst h1z; sym => fsteps; ftactic =>
            refine wp_call_m hLoose lkExprHasLooseBVarsSpec_mono4 h4 ?_; rintro ⟨lb, ⟨⟩⟩ m5 h5
            dsimp only at h5; by_cases hlb : lb ≠ 0#32
            · rw [ite_eq_left hlb] at h5; clear ihT; sym => fsteps
            rw [ite_eq_right hlb] at h5; have hlb0 : lb = 0#32 := Decidable.of_not_not hlb
            subst hlb0; sym => fsteps; ftactic =>
              refine wp_call_m hNoNest hNestM h5 ?_; rintro ⟨rc2, ⟨⟩⟩ m6 h6; dsimp only at h6
              by_cases hrc2 : rc2 ≠ 0#32; · rw [ite_eq_left hrc2] at h6; clear ihT; sym => fsteps
              rw [ite_eq_right hrc2] at h6; have h2z : rc2 = 0#32 := Decidable.of_not_not hrc2
              subst h2z; sym => fsteps; ftactic =>
                refine wp_call_m hCtors (lkFieldGetSpec_mono 2) h6 ?_
                rintro ⟨cs0, ⟨⟩⟩ m7 ⟨nc0, hCtor0⟩
                refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
                  (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
                  (fun s m8 => lkPrecheckCtorLoop S_st S_noNest rt pool s.1 s.2 m8 Q fun m9 =>
                    lkCps lkListTailSpec (ts, ()) (fun (nxt, ()) m10 =>
                      lkPrecheckTypesLoop S_st S_noNest rt pool kt nxt m10 Q fun m11 =>
                        @lkCps [i64, i64, i64] [.bool, i32] S_unif (rt, pool, decl, ()) Q m11) m9)
                  emp (fun _LC hLC => hLC (nc0, cs0) m7 trivial (by simpa [sep_emp] using hCtor0))
                  fun _LC ⟨nc, cs⟩ m8 _ hInvC ihC => ?_
                rw [sep_emp] at hInvC; dsimp only [Blocks.get] at hInvC ⊢
                cases nc with
                | zero =>
                  rcases hInvC with ⟨hNilC, hTailS⟩; clear ihC; rcases hNilC with rfl | hscC
                  · sym => fsteps; ftactic =>
                      refine wp_call_m hTail lkListTailSpec_mono4 hTailS ?_
                      rintro ⟨nxt, ⟨⟩⟩ m9 hNT
                      exact ihT (kt, nxt) m9 (Nat.lt_succ_self kt) trivial
                        (by rw [sep_emp]; exact hNT)
                  · have handC := bv64_and1_ne_of_scalar hscC; sym => fsteps; ftactic =>
                      refine wp_call_m hTail lkListTailSpec_mono4 hTailS ?_
                      rintro ⟨nxt, ⟨⟩⟩ m9 hNT
                      exact ihT (kt, nxt) m9 (Nat.lt_succ_self kt) trivial
                        (by rw [sep_emp]; exact hNT)
                | succ kc =>
                  rcases hInvC with ⟨hcsNe, hcsNs, hHdC⟩
                  have handC0 := bv64_and1_eq_of_not_scalar hcsNs
                  sym => fsteps; ftactic =>
                    refine wp_call_m hHead lkListHeadSpec_mono4 hHdC ?_; rintro ⟨cd, ⟨⟩⟩ _ hCTyS
                    dsimp only at hCTyS
                    refine wp_call_m hCtorTy (lkFieldGetSpec_mono 1) hCTyS ?_
                    rintro ⟨cty, ⟨⟩⟩ _ hCSt; dsimp only at hCSt; sym => fsteps; ftactic =>
                    refine wp_call_m hStruct hStM hCSt ?_; rintro ⟨rs3, ⟨⟩⟩ m9s h9s
                    dsimp only at h9s
                    by_cases hrs3 : rs3 ≠ 0#32
                    · rw [ite_eq_left hrs3] at h9s; clear ihT ihC; unfold lkIndMapStructRc at h9s
                      by_cases h15 : rs3 = 15#32
                      · rw [ite_eq_left h15] at h9s; subst h15; sym => fsteps
                      rw [ite_eq_right h15] at h9s
                      by_cases h4 : rs3 = 4#32
                      · rw [ite_eq_left h4] at h9s; subst h4; sym => fsteps
                      rw [ite_eq_right h4] at h9s
                      by_cases h5 : rs3 = 5#32
                      · rw [ite_eq_left h5] at h9s; subst h5; sym => fsteps
                      rw [ite_eq_right h5] at h9s; sym => fsteps
                    rw [ite_eq_right hrs3] at h9s
                    have hrs3z : rs3 = 0#32 := Decidable.of_not_not hrs3
                    subst hrs3z; sym => fsteps; ftactic =>
                      refine wp_call_m hNoMv lkIndCheckNoMVarFVarSpec_mono4 h9s ?_
                      rintro ⟨rc3, ⟨⟩⟩ m9 h9; dsimp only at h9
                      by_cases hrc3 : rc3 ≠ 0#32
                      · rw [ite_eq_left hrc3] at h9; clear ihT ihC; sym => fsteps
                      rw [ite_eq_right hrc3] at h9
                      have h3z : rc3 = 0#32 := Decidable.of_not_not hrc3
                      subst h3z; sym => fsteps; ftactic =>
                        refine wp_call_m hLoose lkExprHasLooseBVarsSpec_mono4 h9 ?_
                        rintro ⟨lbc, ⟨⟩⟩ m10 h10; dsimp only at h10
                        by_cases hlbc : lbc ≠ 0#32
                        · rw [ite_eq_left hlbc] at h10; clear ihT ihC; sym => fsteps
                        rw [ite_eq_right hlbc] at h10
                        have hlbc0 : lbc = 0#32 := Decidable.of_not_not hlbc; subst hlbc0
                        sym => fsteps; ftactic =>
                          refine wp_call_m hNoNest hNestM h10 ?_; rintro ⟨rc4, ⟨⟩⟩ m11 h11
                          dsimp only at h11
                          by_cases hrc4 : rc4 ≠ 0#32
                          · rw [ite_eq_left hrc4] at h11; clear ihT ihC; sym => fsteps
                          rw [ite_eq_right hrc4] at h11
                          have h4z : rc4 = 0#32 := Decidable.of_not_not hrc4; subst h4z
                          sym => fsteps; ftactic =>
                            refine wp_call_m hTail lkListTailSpec_mono4 h11 ?_
                            rintro ⟨nxtC, ⟨⟩⟩ m12 hNextC
                            exact ihC (kc, nxtC) m12 (Nat.lt_succ_self kc) trivial
                              (by rw [sep_emp]; exact hNextC)

/-- Exact WP contract for `lean::add_inductive_core` (guards + `IndStateBox` RAII). -/
@[expose] def lkAddInductiveCoreSpec
    (S_new : Spec [i64, i64, i64, i64, i64, i64] [i64])
    (S_run : Spec [i64, i64] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, nnested, ops, ()) m Q _ =>
    if env = 0#64 ∨ ops = 0#64 ∨ decl = 0#64 then Q (false, 2#32, ()) m
    else
      lkCps lkIsScalarSpec (decl, ()) (fun (dsc, ()) m0 =>
        if dsc ≠ 0#32 then Q (false, 2#32, ()) m0
        else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
          if k ≠ 6#32 then Q (false, 2#32, ()) m1
          else lkCps (lkFieldGetSpec 1) (decl, ()) (fun (np, ()) =>
            lkCps lkIsScalarSpec (np, ()) (fun (sc, ()) m2 =>
              if sc = 0#32 then Q (false, 2#32, ()) m2
              else lkCps S_new (rt, pool, env, decl, nnested, ops, ()) (fun (st, ()) m3 =>
                if st = 0#64 then Q (false, 1#32, ()) m3
                else lkCps S_run (rt, st, ()) (fun (ok, err, ()) m4 =>
                  lkCps lkIndStateDestroySpec (st, 0#32, ())
                    (fun () m5 => Q (if ok then (true, 0#32, ()) else (false, err, ())) m5) m4) m3)
                m2)) m1) m0) m

private theorem lkIndStateDestroySpec_mono4 : SpecMono lkIndStateDestroySpec := by
  have hErCh : ∀ rt pool env K xs m (Q1 Q2 : Mem 64 → Prop),
      lkIndRollbackEraseChain rt pool env K xs m Q1 → (∀ m', Q1 m' → Q2 m') →
      lkIndRollbackEraseChain rt pool env K xs m Q2 := by
    intro rt pool env K xs; induction xs with
    | nil => intro m Q1 Q2 ⟨hk, hq⟩ hi; exact ⟨hk, hi _ hq⟩
    | cons _ _ ih =>
      intro m Q1 Q2 ⟨hk, hs⟩ hi
      exact ⟨hk, lkCps_mono lkEnvEraseCoreSpec_mono hs fun _ m1 h1 => ih m1 Q1 Q2 h1 hi⟩
  have hNindM : ∀ rt st (Qa Qb : Post []) m3, (∀ m', Qa () m' → Qb () m') →
      lkIndStateAfterNind rt st Qa m3 → lkIndStateAfterNind rt st Qb m3 :=
    fun _ _ _ _ _ himp h =>
      lkCps_mono lkIndObjVecDestroySpec_mono4 h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_mono4 h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_mono4 h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_mono4 h fun () _ ⟨mL, R4, hm4, h4⟩ =>
      ⟨mL, R4, hm4, lkCps_mono lkDecCoreSpec_mono h4 fun _ _ ⟨mR, R5, hm5, h5⟩ =>
      ⟨mR, R5, hm5, lkCps_mono lkDecCoreSpec_mono h5 fun _ _ ⟨mE, R6, hm6, h6⟩ =>
      ⟨mE, R6, hm6, lkCps_mono lkDecCoreSpec_mono h6 fun _ _ h7 =>
      lkCps_mono lkLctxDestroySpec_mono4 h7 fun () _ h8 =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨p, i, R, hm, hk⟩ hi =>
        ⟨p, i, R, hm, fun m1 hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ _ => hi _ _⟩)
        h8 fun () _ h9 => lkCps_mono c0MheapFreeSpec_mono h9 fun () mE => himp mE⟩⟩⟩
  have hRecM : ∀ rt st rp rl idx xs m0 (A B : Mem 64 → Prop),
      lkIndRecInfosDestroyChain rt st rp rl idx xs m0 A → (∀ m', A m' → B m') →
      lkIndRecInfosDestroyChain rt st rp rl idx xs m0 B := by
    intro rt st rp rl idx xs; induction xs generalizing idx with
    | nil => intro _ _ _ ⟨hk, hq⟩ hi; exact ⟨hk, hi _ hq⟩
    | cons _ _ ih =>
      intro _ _ _ ⟨h0, h1⟩ hi
      refine ⟨h0, lkCps_mono lkDecCoreSpec_mono h1 fun _ _ ⟨h2, h3⟩ =>
        ⟨h2, lkCps_mono lkDecCoreSpec_mono h3 fun _ _ ⟨h4, h5⟩ =>
          ⟨h4, lkCps_mono lkIndObjVecDestroySpec_mono4 h5 fun () _ ⟨h6, h7⟩ =>
            ⟨h6, lkCps_mono lkIndObjVecDestroySpec_mono4 h7 fun () m4 h8 =>
              ih (idx + 1) m4 _ _ h8 hi⟩⟩⟩⟩
  have hOptM : ∀ rt addr (A B : Mem 64 → Prop) m0,
      (∀ m', A m' → B m') → lkIndFreeOptPtr rt addr A m0 → lkIndFreeOptPtr rt addr B m0 := by
    intro rt addr A B m0 hi ⟨p, Rp, hmp, hbp⟩; refine ⟨p, Rp, hmp, ?_⟩
    by_cases hp0 : p = 0#64
    · rw [ite_eq_left hp0] at hbp ⊢; exact hi m0 hbp
    · rw [ite_eq_right hp0] at hbp ⊢; exact lkCps_mono c0MheapFreeSpec_mono hbp fun () m' => hi m'
  have hAfterM : ∀ rt st (Qa Qb : Post []) m1, (∀ m', Qa () m' → Qb () m') →
      lkIndStateAfterRollback rt st Qa m1 → lkIndStateAfterRollback rt st Qb m1 := by
    intro rt st Qa Qb m1 himp ⟨rp, rl, R1, hm1, hb1⟩; refine ⟨rp, rl, R1, hm1, ?_⟩
    have hAR : ∀ m2, lkIndStateAfterRecInfos rt st Qa m2 → lkIndStateAfterRecInfos rt st Qb m2 :=
      fun m2 => hOptM rt (st + 280#64) _ _ m2 fun m3 => hOptM rt (st + 272#64) _ _ m3 fun m4 =>
        hOptM rt (st + 144#64) _ _ m4 fun m5 => hNindM rt st Qa Qb m5 himp
    by_cases hr0 : rp = 0#64
    · rw [ite_eq_left hr0] at hb1 ⊢; exact hAR m1 hb1
    · rw [ite_eq_right hr0] at hb1 ⊢; rcases hb1 with ⟨infos, h1, h2, hch⟩
      refine ⟨infos, h1, h2, hRecM rt st rp rl 0 infos m1 _ _ hch fun m2 hf =>
        lkCps_mono c0MheapFreeSpec_mono hf fun () m3 => hAR m3⟩
  rintro ⟨st, doRb, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIndStateDestroySpec] at h ⊢
  by_cases hs : st = 0#64; · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hs] at h ⊢; rcases h with ⟨rt, pool, env, hRt, hB⟩
  refine ⟨rt, pool, env, hRt, ?_⟩
  by_cases hrb : doRb = 0#32
  · rw [ite_eq_left hrb] at hB ⊢; exact hAfterM rt st Q1 Q2 m (fun m' => himp () m') hB
  · rw [ite_eq_right hrb] at hB ⊢; rcases hB with ⟨aD, aS, aC, add, h1, h2, hch⟩
    exact ⟨aD, aS, aC, add, h1, h2, hErCh _ _ _ _ _ _ _ _ hch fun m1 =>
      hAfterM rt st Q1 Q2 m1 (fun m' => himp () m')⟩

theorem lean__add_inductive_core_wp (Γ : Env)
    (S_new : Spec [i64, i64, i64, i64, i64, i64] [i64]) (hNewM : SpecMono S_new)
    (S_run : Spec [i64, i64] [.bool, i32]) (hRunM : SpecMono S_run)
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hNparams : Γ.Has "lk_decl_induct_nparams" (lkFieldGetSpec 1))
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hNew : Γ.Has "lk_ind_state_new" S_new)
    (hRun : Γ.Has "lean__add_inductive_fn__run" S_run)
    (hDest : Γ.Has "lk_ind_state_destroy" lkIndStateDestroySpec) :
    ∀ xs m Q X, lkAddInductiveCoreSpec S_new S_run xs m Q X →
      Func.wp Γ lean__add_inductive_core.body xs m Q X := by
  dsimp [lean__add_inductive_core]; rintro ⟨rt, pool, env, decl, nnested, ops, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lean__add_inductive_core_body; dsimp only [lkAddInductiveCoreSpec] at hspec
  by_cases hb : env = 0#64 ∨ ops = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl | rfl
    · sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      by_cases ho : ops = 0#64; · subst ho; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at hspec
  have henv : env ≠ 0#64 := fun h => hb (Or.inl h)
  have hops : ops ≠ 0#64 := fun h => hb (Or.inr (Or.inl h))
  have hdecl : decl ≠ 0#64 := fun h => hb (Or.inr (Or.inr h))
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hIsSc lkIsScalarSpec_mono4 hspec ?_; rintro ⟨dsc, ⟨⟩⟩ m0 h0; dsimp only at h0
    by_cases hdsc : dsc ≠ 0#32; · rw [ite_eq_left hdsc] at h0; sym => fsteps
    rw [ite_eq_right hdsc] at h0; have hdsc0 : dsc = 0#32 := Decidable.of_not_not hdsc; subst hdsc0
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hKind lkObjTagSpec_mono h0 ?_; rintro ⟨k, ⟨⟩⟩ m1 h1; dsimp only at h1
      by_cases hk : k ≠ 6#32
      · rw [ite_eq_left hk] at h1; sym => fsteps
      rw [ite_eq_right hk] at h1; have hk6 : k = 6#32 := Decidable.of_not_not hk; subst hk6
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hNparams (lkFieldGetSpec_mono 1) h1 ?_; rintro ⟨np, ⟨⟩⟩ _ hScS
        dsimp only at hScS
        refine wp_call_m hIsSc lkIsScalarSpec_mono4 hScS ?_; rintro ⟨sc, ⟨⟩⟩ m2 h2; dsimp only at h2
        by_cases hsc0 : sc = 0#32
        · rw [ite_eq_left hsc0] at h2; subst hsc0; sym => fsteps
        rw [ite_eq_right hsc0] at h2; sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hNew hNewM h2 ?_; rintro ⟨st, ⟨⟩⟩ m3 h3; dsimp only at h3
          by_cases hst0 : st = 0#64
          · rw [ite_eq_left hst0] at h3; subst hst0; sym => fsteps
          rw [ite_eq_right hst0] at h3; sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hRun hRunM h3 ?_; rintro ⟨ok, err, ⟨⟩⟩ m4 h4; dsimp only at h4
            cases ok
            · simp only [Bool.false_eq_true, ↓reduceIte] at h4; sym => fsteps_nogrp; ftactic =>
                exact wp_call_m hDest lkIndStateDestroySpec_mono4 h4 fun () _ _ => by sym => fsteps
            · simp only [↓reduceIte] at h4; sym => fsteps_nogrp; ftactic =>
                exact wp_call_m hDest lkIndStateDestroySpec_mono4 h4 fun () _ _ => by sym => fsteps

/-- Exact WP contract for top-level Phase 1 C ABI entrypoint `lk_ind_add_core`. -/
@[expose] def lkIndAddCoreSpec (S_core : Spec [i64, i64, i64, i64, i64, i64] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, decl, nnested, ops, ()) m Q _ =>
    if rt = 0#64 then Q (2#32, ()) m
    else lkCps S_core (rt, pool, env, decl, nnested, ops, ())
      (fun (ok, err, ()) m1 => Q (if ok then 0#32 else err, ()) m1) m

theorem lk_ind_add_core_wp (Γ : Env)
    (S_core : Spec [i64, i64, i64, i64, i64, i64] [.bool, i32]) (hCoreM : SpecMono S_core)
    (hCore : Γ.Has "lean__add_inductive_core" S_core) :
    ∀ xs m Q X, lkIndAddCoreSpec S_core xs m Q X →
      Func.wp Γ lk_ind_add_core.body xs m Q X := by
  dsimp [lk_ind_add_core]; rintro ⟨rt, pool, env, decl, nnested, ops, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_add_core_body; dsimp only [lkIndAddCoreSpec] at hspec
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hspec; subst hrt; sym => fsteps
  rw [ite_eq_right hrt] at hspec; sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hCore hCoreM hspec ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h1; cases ok <;> sym => fsteps

end

/-! ## 6. Concrete Finite `Mem 64` Non-Vacuity Witnesses & Unified `LkIndWp4Cert` -/

private theorem lkIndWp4CertEnv_sat : lkIndWp4CertEnv.Sat lkIndWp4CertSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkIndWp4CertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkIndWp4CertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))

private theorem moduleOk4_fn_wp {fn : Fn} (hmem : fn ∈ lkIndWp4CertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkIndWp4CertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkIndWp4CertEnv fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  exact (lkIndWp4CertMod_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X hspec

private theorem lkIndWp4CertEnv_has_mheap {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ mheapSpecs) : lkIndWp4CertEnv.Has nm S :=
  has_mem4 (sat_split4 (sat_split4 (sat_split4 (sat_split4 lkIndWp4CertEnv_sat).1).1).1).1 (by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (by dsimp only [multiHeapSpecs]; exact List.mem_append_right _ hm)))))

private theorem lkIndWp4CertEnv_has_indcore {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndCoreOwnSpecs) : lkIndWp4CertEnv.Has nm S :=
  has_mem4 (sat_split4 (sat_split4 (sat_split4 (sat_split4 lkIndWp4CertEnv_sat).1).1).1).2 hm

private theorem lkIndWp4CertEnv_has_dep3 {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndWpDepsSpecs) : lkIndWp4CertEnv.Has nm S :=
  has_mem4 (sat_split4 (sat_split4 (sat_split4 lkIndWp4CertEnv_sat).1).1).2 hm

private theorem lkIndWp4CertEnv_has_own4 {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndWp4OwnSpecs) : lkIndWp4CertEnv.Has nm S :=
  has_mem4 (sat_split4 lkIndWp4CertEnv_sat).2 hm

private theorem c0_mheap_fn_in_mod4 {fn : Fn} (hm : fn ∈ c0_mheap_fns) :
    fn ∈ lkIndWp4CertMod.fns := by
  dsimp only [lkIndWp4CertMod, lkIndWpCertMod, lkIndCoreCertMod, lkCoreCertMod]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
        (by dsimp only [c0MultiHeapMod]; exact List.mem_append_right _ hm))))))))

private theorem indcore_fn_in_mod4 {fn : Fn} (hm : fn ∈ lkIndCoreOwn_fns) :
    fn ∈ lkIndWp4CertMod.fns := by
  dsimp only [lkIndWp4CertMod, lkIndWpCertMod, lkIndCoreCertMod]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hm)))

private theorem fwp_mono4 {Γ : Env} {as bs : List Ty} {body : Func as bs} {xs : Tup Val as}
    {m : Mem 64} {Q1 Q2 : Post bs} {X : XPost}
    (hWP : Func.wp Γ body xs m Q1 X) (hQ : ∀ r m', Q1 r m' → Q2 r m') :
    Func.wp Γ body xs m Q2 X :=
  wp_mono hQ (fun _ _ _ _ h => h) _ m hWP

private theorem sep_write_u64s4 (a : BitVec 64) (ws : List (BitVec 64))
    (hfit : ws.length * 8 ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region a (ws.length * 8) ⋆ F) m) :
    ∃ m' : Mem 64, (lkU64Array a ws ⋆ F) m' := by
  induction ws generalizing a F m with
  | nil => simp only [List.length_nil, Nat.zero_mul, region_zero] at h; exact ⟨m, h⟩
  | cons w rest ih =>
    simp only [List.length_cons] at hfit h
    rw [show (rest.length + 1) * 8 = 8 + rest.length * 8 by omega,
      region_split (a := a) (n1 := 8) (n2 := rest.length * 8) (by omega)] at h
    obtain ⟨v0, hv0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
      (show (region a 8 ⋆ (region (a + 8#64) (rest.length * 8) ⋆ F)) m by framecalc using h))
    have h1 := (store_cell64 w hv0).2
    obtain ⟨m2, hm2⟩ := ih (a + 8#64) (by omega)
      (show (region (a + 8#64) (rest.length * 8) ⋆ (cell64 a w ⋆ F)) (storeMem m i64 a w) by
        framecalc using h1)
    exact ⟨m2, by unfold lkU64Array; framecalc using hm2⟩

private theorem sep_replace_u64_exact4 {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (region a n ⋆ F) m) (ws : List (BitVec 64))
    (hws : ws.length * 8 = n) (hfit : n ≤ 2 ^ 64) :
    ∃ m' : Mem 64, (lkU64Array a ws ⋆ F) m' :=
  sep_write_u64s4 a ws (by omega) (by rw [hws]; exact h)

private theorem region_to_mheapSlot4 (mh : BitVec 64) {m : Mem 64} (hm : region mh 1552 m) :
    mheapSlot mh m := by
  have h1 : region mh 1552 = (region mh 8 ⋆ region (mh + 8#64) 1544) :=
    region_split (n1 := 8) (n2 := 1544) (by decide)
  have h2 : region (mh + 8#64) 1544 = (region (mh + 8#64) 8 ⋆ region (mh + 16#64) 1536) := by
    have := region_split (a := mh + 8#64) (n1 := 8) (n2 := 1536) (by decide)
    rwa [show mh + 8#64 + BitVec.ofNat 64 8 = mh + 16#64 by rw [BitVec.add_assoc]; rfl] at this
  have h3 : region (mh + 16#64) 1536 = (region (mh + 16#64) 512 ⋆ region (mh + 528#64) 1024) := by
    have := region_split (a := mh + 16#64) (n1 := 512) (n2 := 1024) (by decide)
    rwa [show mh + 16#64 + BitVec.ofNat 64 512 = mh + 528#64 by rw [BitVec.add_assoc]; rfl] at this
  have h4 : region (mh + 528#64) 1024 =
      (region (mh + 528#64) 512 ⋆ region (mh + 1040#64) 512) := by
    have := region_split (a := mh + 528#64) (n1 := 512) (n2 := 512) (by decide)
    rwa [show mh + 528#64 + BitVec.ofNat 64 512 = mh + 1040#64 by
      rw [BitVec.add_assoc]; rfl] at this
  rw [h1, h2, h3, h4] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := LeanQbe.T.region_to_array64 64 (by decide) hm3
  obtain ⟨bs, hbs, hmb⟩ := LeanQbe.T.region_to_array64 64 (by decide) hm4
  obtain ⟨es, hes, hme⟩ := LeanQbe.T.region_to_array64 64 (by decide) hm5
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr,
      sep_iff.mpr ⟨m2, m345, hu2, hd2, hact,
        sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

private theorem cell64_zero_split_i32_4 (p : BitVec 64) {f : Mem 64} (hf : cell64 p 0#64 f) :
    (cell (t := i32) p 0#32 ⋆ cell (t := i32) (p + 4#64) 0#32) f := by
  have hb : Int.toBytes 8 (0#64 : BitVec 64).toInt =
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt := by decide
  have h0 : Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At p) f := hf
  rw [hb, eq_append_At p _ _ (by decide), Int.toBytes_length] at h0; exact h0

private theorem lkU64Array_8_env4 (p es cap len tombs ver upEnv upGen : BitVec 64) {m : Mem 64}
    (h : lkU64Array p [es, cap, len, tombs, 0#64, ver, upEnv, upGen] m) :
    lkEnvFullMem p es cap len tombs 0#32 0#32 ver upEnv upGen m := by
  simp only [lkU64Array, sep_emp, BitVec.add_assoc] at h
  unfold lkEnvFullMem lkEnvStructMem
  have h1 := sep_mono (P := cell64 (p + 32#64) 0#64)
    (P' := cell (t := i32) (p + 32#64) 0#32 ⋆ cell (t := i32) (p + 36#64) 0#32)
    (fun _ hx => by
      have hx' := cell64_zero_split_i32_4 (p + 32#64) hx
      rwa [show p + 32#64 + 4#64 = p + 36#64 by rw [BitVec.add_assoc]; rfl] at hx')
    (show (cell64 (p + 32#64) 0#64 ⋆ (cell64 p es ⋆ cell64 (p + 8#64) cap ⋆
      cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆
      cell64 (p + 40#64) ver ⋆ cell64 (p + 48#64) upEnv ⋆ cell64 (p + 56#64) upGen)) m by
      framecalc using h)
  framecalc using h1

private theorem lkU64Array_8_slots2_4 (p a0 b0 c0 d0 a1 b1 c1 d1 : BitVec 64) :
    lkU64Array p [a0, b0, c0, d0, a1, b1, c1, d1] =
      lkEnvSlots p [⟨a0, b0, c0, d0⟩, ⟨a1, b1, c1, d1⟩] := by
  simp only [lkU64Array, lkEnvSlots, LkEnvSlot.atPtr, sep_emp, BitVec.add_assoc]; ac_rfl

private theorem dec_scalar_one4 (rt : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hQ : Q (0#32, ()) m) : lkDecCoreSpec (rt, 1#64, ()) m Q X := by
  right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]; exact hQ

private theorem allocMap_erase_insert_self4 (L : AllocMap) (p : BitVec 64) (c : Nat)
    (hN : L p = none) : (L.insert p c).erase p = L := by
  funext q; by_cases h : q = p <;> simp [AllocMap.erase, AllocMap.insert, h, hN]

private theorem region_merge_tail4 (p : BitVec 64) (a n : Nat) (ha : a ≤ n) (hn : n ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region p a ⋆ region (p + BitVec.ofNat 64 a) (n - a) ⋆ F) m) :
    (region p n ⋆ F) m := by
  have hsp : region p n = (region p a ⋆ region (p + BitVec.ofNat 64 a) (n - a)) := by
    have := region_split (a := p) (n1 := a) (n2 := n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
  rw [hsp]; framecalc using h

private theorem lkU64Array_merge_region4 (p : BitVec 64) (ws : List (BitVec 64)) (n : Nat)
    (hws : ws.length * 8 ≤ n) (hn : n ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (h : (lkU64Array p ws ⋆
      region (p + BitVec.ofNat 64 (ws.length * 8)) (n - ws.length * 8) ⋆ F) m) :
    (region p n ⋆ F) m := by
  have h1 := sep_mono (P := lkU64Array p ws) (P' := region p (ws.length * 8))
    (fun _ hx => lkU64Array_to_region p ws (by omega) hx)
    (show (lkU64Array p ws ⋆
      (region (p + BitVec.ofNat 64 (ws.length * 8)) (n - ws.length * 8) ⋆ F)) m by
      framecalc using h)
  exact region_merge_tail4 p (ws.length * 8) n hws hn (by fperm h1)

private theorem nv4_mheap_init_wp {rt : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (region rt 1552 ⋆ R) m)
    (hQ : ∀ m1, (MultiHeapInv rt [] AllocMap.empty ⋆ R) m1 → Q () m1) :
    Func.wp lkIndWp4CertEnv c0_mheap_init.body (rt, ()) m Q (fun _ _ _ _ => False) := by
  have hIn : c0_mheap_init ∈ lkIndWp4CertMod.fns := c0_mheap_fn_in_mod4 (by simp [c0_mheap_fns])
  have hHas := lkIndWp4CertEnv_has_mheap (by imem4 mheapSpecs : e_c0_mheap_init ∈ mheapSpecs)
  apply moduleOk4_fn_wp hIn; apply hHas
  exact ⟨R, sep_mono (fun _ hx => region_to_mheapSlot4 rt hx) hm, hQ⟩

public section

abbrev NvEraseVecRollbackProp : Prop :=
  ∃ (m0 : Mem 64) (kns : Nat → Option LkName) (cinfoAt : Nat → Option LkConstInfo),
    Func.wp lkIndWp4CertEnv lk_env_erase_vec.body (0x0800#64, 0#64, 0x4000#64, 0x3000#64, ()) m0
      (fun () mEnd => ∃ slotsF R',
        (lkEnvSlots 0x4100#64 slotsF ⋆ R') mEnd ∧
        LkEnvSlotsRefines slotsF kns cinfoAt 2#64 lkEmptyEnv ∧
        ∀ nm : LkName, lkEnvSlotsLookup slotsF kns cinfoAt 2#64 nm = lkEmptyEnv.find? nm)
      (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 1 (`lk_env_erase_vec_rollback_sound` under CLOSED
`lkIndWp4CertEnv`)**: On concrete finite `Mem 64`, builds a live 2-slot `LkEnv` hash table
refining `lkEnvAddAll lkEmptyEnv [lkCiAnonW]` and a 1-element `LkIndObjVec` (`[1#64]`), executes
`lk_env_erase_vec` under CLOSED `lkIndWp4CertEnv`, and restores `lkEmptyEnv` for every `LkName`! -/
theorem nv_lk_env_erase_vec_rollback : NvEraseVecRollbackProp := by
  have hBase : region 0#64 0x5000 ((List.replicate 0x5000 0).At 0#64) :=
    ⟨List.replicate 0x5000 0, List.length_replicate, rfl⟩
  rw [show (0x5000 : Nat) = 0x3000 + (24 + (0x00E8 + (8 + (0x0EF8 +
      (64 + (0x00C0 + (64 + 0x0EC0))))))) from rfl] at hBase
  repeat rw [region_split (by decide)] at hBase
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x3000 = 0x3000#64 := by decide
  have ha1 : 0x3000#64 + BitVec.ofNat 64 24 + BitVec.ofNat 64 0x00E8 = 0x3100#64 := by decide
  have ha2 : 0x3100#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 0x0EF8 = 0x4000#64 := by decide
  have ha3 : 0x4000#64 + BitVec.ofNat 64 64 + BitVec.ofNat 64 0x00C0 = 0x4100#64 := by decide
  rw [ha0, ha1, ha2, ha3] at hBase
  obtain ⟨mA, hmA⟩ := sep_replace_u64_exact4
    (show (region 0x3000#64 24 ⋆ _) ((List.replicate 0x5000 0).At 0#64) by framecalc using hBase)
    [0x3100#64, 1#64, 1#64] (by decide) (by decide)
  obtain ⟨mB, hmB⟩ := sep_replace_u64_exact4
    (show (region 0x3100#64 8 ⋆ _) mA by framecalc using hmA) [1#64] (by decide) (by decide)
  obtain ⟨mC, hmC⟩ := sep_replace_u64_exact4
    (show (region 0x4000#64 64 ⋆ _) mB by framecalc using hmB)
    [0x4100#64, 2#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by decide) (by decide)
  obtain ⟨m0, hm0⟩ := sep_replace_u64_exact4
    (show (region 0x4100#64 64 ⋆ _) mC by framecalc using hmC)
    [0#64, 0#64, 0#64, 0#64, 1#64, 1723#64, 1#64, 1#64] (by decide) (by decide)
  let kns : Nat → Option LkName := fun i => if i = 1 then some .anonymous else none
  let cinfoAt : Nat → Option LkConstInfo := fun i => if i = 1 then some lkCiAnonW else none
  let slots0 : List LkEnvSlot := [⟨0#64, 0#64, 0#64, 0#64⟩, ⟨1#64, 1723#64, 1#64, 1#64⟩]
  have hmEnv : (lkEnvFullMem 0x4000#64 0x4100#64 2#64 1#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆ _) m0 :=
    sep_mono (P := lkU64Array 0x4000#64 [0x4100#64, 2#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64])
      (P' := lkEnvFullMem 0x4000#64 0x4100#64 2#64 1#64 0#64 0#32 0#32 0#64 0#64 0#64)
      (fun _ hx => lkU64Array_8_env4 0x4000#64 0x4100#64 2#64 1#64 0#64 0#64 0#64 0#64 hx)
      (show (lkU64Array 0x4000#64 _ ⋆ _) m0 by framecalc using hm0)
  rw [lkU64Array_8_slots2_4] at hmEnv
  have hVecEq : lkU64Array 0x3000#64 [0x3100#64, 1#64, 1#64] =
      lkIndObjVecMem 0x3000#64 0x3100#64 1#64 1#64 := by
    simp [lkU64Array, lkIndObjVecMem, sep_emp]; ac_rfl
  rw [hVecEq] at hmEnv
  have hFind1 : lkEnvFindSlot slots0 kns LkName.anonymous.hash .anonymous (2#64 - 1#64)
      (LkName.anonymous.hash &&& (2#64 - 1#64)) (2#64).toNat = some 1 := by
    rw [show LkName.anonymous.hash = 1723#64 from rfl, show (2#64).toNat = 2 from rfl]
    unfold lkEnvFindSlot
    rw [show (1723#64 &&& (2#64 - 1#64) : BitVec 64).toNat = 1 from by decide]
    simp [slots0, kns]
  have hCiName : lkCiAnonW.name = .anonymous := rfl
  have hRef0 : LkEnvSlotsRefines slots0 kns cinfoAt 2#64 (lkEnvAddAll lkEmptyEnv [lkCiAnonW]) := by
    refine ⟨fun a b ha hb hsa hsb _ => ?_, fun nm => ?_⟩
    · have ha1 : a = 1 := by
        cases a with | zero => simp [slots0] at hsa | succ a' =>
          cases a' with | zero => rfl | succ _ => simp [slots0] at ha; omega
      have hb1 : b = 1 := by
        cases b with | zero => simp [slots0] at hsb | succ b' =>
          cases b' with | zero => rfl | succ _ => simp [slots0] at hb; omega
      omega
    · by_cases hnm : nm = .anonymous
      · subst hnm; unfold lkEnvSlotsLookup; rw [hFind1]
        simp [cinfoAt, lkEnvAddAll, LkEnv.setConst, LkEnv.find?, lkEmptyEnv, hCiName]
      · have hbeq : (LkName.anonymous == nm) = false := beq_false_of_ne (Ne.symm hnm)
        simp only [lkEnvSlotsLookup, lkEnvAddAll, LkEnv.setConst, LkEnv.find?, lkEmptyEnv,
          hCiName, List.filter_nil, List.find?_cons, hbeq, List.find?_nil, Option.map_none]
        rw [show (2#64 - 1#64 : BitVec 64) = 1#64 from rfl, show (2#64).toNat = 2 from rfl]
        have hbit : (nm.hash &&& 1#64).toNat = 0 ∨ (nm.hash &&& 1#64).toNat = 1 := by
          have : (nm.hash &&& 1#64).toNat < 2 := by
            rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
          omega
        rcases hbit with hb0 | hb1
        · unfold lkEnvFindSlot; rw [hb0]; simp [slots0]
        · unfold lkEnvFindSlot; rw [hb1]
          simp only [slots0, kns, List.getElem?_cons_succ, List.getElem?_cons_zero]
          rw [ite_eq_right (by decide : (1#64 &&& 3#64 : BitVec 64) ≠ 0#64),
            ite_eq_right (fun h => hnm (Option.some.inj h.2.2).symm)]
          have hnxt : (((nm.hash &&& 1#64) + 1#64) &&& 1#64).toNat = 0 := by
            rw [BitVec.toNat_and, BitVec.toNat_add, hb1,
              show (1#64 : BitVec 64).toNat = 1 from rfl]; decide
          unfold lkEnvFindSlot; rw [hnxt]; simp
  refine ⟨m0, kns, cinfoAt, ?_⟩
  have hWP := lk_env_erase_vec_rollback_sound lkIndWp4CertEnv
    (lkIndWp4CertEnv_has_dep3 (by imem4 lkIndWpDepsSpecs))
    (rt := 0x0800#64) (pool := 0#64) (env := 0x4000#64) (names := 0x3000#64)
    (es := 0x4100#64) (cap := 2#64) (len := 1#64) (tombs := 0#64) (ver := 0#64)
    (upEnv := 0#64) (upGen := 0#64) (addData := 0x3100#64) (addSz := 1#64) (addCap := 1#64)
    (qi := 0#32) (tl := 0#32) (NatAt := fun _ _ => False) (kns := kns) (cinfoAt := cinfoAt)
    (slots0 := slots0) (added := [1#64]) (env0 := lkEmptyEnv) (addedCIs := [lkCiAnonW])
    (m := m0) (Q := fun slF mEnd => ∃ R', (lkEnvSlots 0x4100#64 slF ⋆ R') mEnd)
    (by decide) (by decide) (by decide)
    (fun ci hci => by simp at hci; subst hci; rfl) rfl (by decide) rfl ?_
  · exact fwp_mono4 hWP fun () mEnd ⟨slF, ⟨R', hm⟩, hRef, hLk⟩ => ⟨slF, R', hm, hRef, hLk⟩
  · dsimp only [List.map, List.zip, List.reverse]; rw [hCiName]
    refine ⟨⟨_, by framecalc using hmEnv⟩,
      by decide, by decide, by decide, by decide, by decide, by decide, rfl, hRef0,
      ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩,
      lkNameMemDet_of_nat_det (fun _ _ _ h => False.elim h),
      rfl, fun i hi hst => ?_, _, by framecalc using hmEnv, ?_⟩
    · have hi1 : i = 1 := by
        cases i with | zero => simp [slots0] at hst | succ i' =>
          cases i' with | zero => rfl | succ _ => simp [slots0] at hi; omega
      subst hi1; exact ⟨.anonymous, rfl, by simp [slots0], rfl⟩
    · rw [hFind1]; intro m1 hm1
      refine dec_scalar_one4 0x0800#64 m1 _ _ (dec_scalar_one4 0x0800#64 m1 _ _ ?_)
      exact ⟨⟨_, by framecalc using hm1⟩, lkEnvSlotsRefines_erase_some hRef0 hFind1,
        ⟨_, by dsimp only [slots0]; framecalc using hm1⟩⟩

abbrev NvCollectCsDeleteProp : Prop :=
  ∃ m0 : Mem 64,
    Func.wp lkIndWp4CertEnv c0_mheap_init.body (0x0800#64, ()) m0
      (fun () m1 =>
        Func.wp lkIndWp4CertEnv c0_mheap_add_region.body (0x0800#64, 0x10000#64, 33500#64, ()) m1
          (fun (ok1, ()) m2 => ok1 = 1#64 ∧
            Func.wp lkIndWp4CertEnv lk_ind_objvec_new.body (0x0800#64, ()) m2
              (fun (cs, ()) m3 => cs ≠ 0#64 ∧
                Func.wp lkIndWp4CertEnv c0_mheap_add_region.body
                  (0x0800#64, 0x20000#64, 33500#64, ()) m3
                  (fun (ok2, ()) m4 => ok2 = 1#64 ∧
                    Func.wp lkIndWp4CertEnv lean__add_inductive_fn__collect_Cs.body
                      (0x0800#64, 0x3000#64, cs, ()) m4
                      (fun (ok, err, ()) m5 => ok = true ∧ err = 0#32 ∧
                        Func.wp lkIndWp4CertEnv lk_ind_objvec_delete.body (0x0800#64, cs, ()) m5
                          (fun () mEnd => ∃ regsF R',
                            (MultiHeapInv 0x0800#64 regsF AllocMap.empty ⋆ R') mEnd)
                          (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 2 (`collect_Cs` + `objvec_delete` under CLOSED
`lkIndWp4CertEnv`)**: Initializes a real `C0MultiHeap`, allocates `Cs` via `lk_ind_objvec_new`,
runs `lean__add_inductive_fn__collect_Cs` on a concrete 1-entry `rec_infos` (`m_C = 1#64`), and
tears down `Cs` via `lk_ind_objvec_delete` cleanly back to `AllocMap.empty`! -/
theorem nv_lk_ind_collect_Cs_and_delete : NvCollectCsDeleteProp := by
  have hBase : region 0#64 0x30000 ((List.replicate 0x30000 0).At 0#64) :=
    ⟨List.replicate 0x30000 0, List.length_replicate, rfl⟩
  rw [show (0x30000 : Nat) = 0x0800 + (1552 + (0x21F0 + (288 + (0x0EE0 + (64 + (0xBFC0 +
      (33500 + (32036 + (33500 + 32036))))))))) from rfl] at hBase
  repeat rw [region_split (by decide)] at hBase
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x0800 = 0x0800#64 := by decide
  have ha1 : 0x0800#64 + BitVec.ofNat 64 1552 + BitVec.ofNat 64 0x21F0 = 0x3000#64 := by decide
  have ha2 : 0x3000#64 + BitVec.ofNat 64 288 + BitVec.ofNat 64 0x0EE0 = 0x4000#64 := by decide
  have ha3 : 0x4000#64 + BitVec.ofNat 64 64 + BitVec.ofNat 64 0xBFC0 = 0x10000#64 := by decide
  have ha4 : 0x10000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x20000#64 := by decide
  rw [ha0, ha1, ha2, ha3, ha4] at hBase
  obtain ⟨mA, hmA⟩ := sep_replace_u64_exact4
    (show (region 0x3000#64 288 ⋆ _) ((List.replicate 0x30000 0).At 0#64) by framecalc using hBase)
    [0x0800#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0x4000#64, 1#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
    (by decide) (by decide)
  obtain ⟨m0, hm0⟩ := sep_replace_u64_exact4
    (show (region 0x4000#64 64 ⋆ _) mA by framecalc using hmA)
    [1#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by decide) (by decide)
  let r0 : LkIndRecInfoVal := ⟨1#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hRecEq : lkU64Array 0x4000#64 [1#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] =
      lkIndRecInfoArray 0x4000#64 [r0] := by
    simp [lkU64Array, lkIndRecInfoArray, LkIndRecInfoVal.atPtr, lkIndObjVecMem, r0, sep_emp]; ac_rfl
  rw [hRecEq] at hm0
  have hStSplit : lkU64Array 0x3000#64
      [0x0800#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0x4000#64, 1#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] =
      (cell64 (0x3000#64 + 152#64) 0x4000#64 ⋆ cell64 (0x3000#64 + 160#64) 1#64 ⋆
       (lkU64Array 0x3000#64 [0x0800#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
         0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
        lkU64Array (0x3000#64 + 168#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
         0#64, 0#64, 0#64, 0#64, 0#64, 0#64])) := by
    simp [lkU64Array, sep_emp]; ac_rfl
  rw [hStSplit] at hm0
  refine ⟨m0, nv4_mheap_init_wp (show (region 0x0800#64 1552 ⋆ _) m0 by framecalc using hm0)
    fun m1 hm1 => ?_⟩
  have hAddIn : c0_mheap_add_region ∈ lkIndWp4CertMod.fns :=
    c0_mheap_fn_in_mod4 (by simp [c0_mheap_fns])
  have hAddHas := lkIndWp4CertEnv_has_mheap
    (by imem4 mheapSpecs : e_c0_mheap_add_region ∈ mheapSpecs)
  have hNewIn : lk_ind_objvec_new ∈ lkIndWp4CertMod.fns :=
    indcore_fn_in_mod4 (by simp [lkIndCoreOwn_fns])
  have hNewHas : lkIndWp4CertEnv.Has "lk_ind_objvec_new" lkIndObjVecNewSpec :=
    lkIndWp4CertEnv_has_indcore (by imem4 lkIndCoreOwnSpecs)
  have hColIn : lean__add_inductive_fn__collect_Cs ∈ lkIndWp4CertMod.fns :=
    List.mem_append_right _ (by simp [lkIndWp4Own_fns])
  have hColHas : lkIndWp4CertEnv.Has "lean__add_inductive_fn__collect_Cs" lkAddIndCollectCsSpec :=
    lkIndWp4CertEnv_has_own4 (by imem4 lkIndWp4OwnSpecs)
  have hDelIn : lk_ind_objvec_delete ∈ lkIndWp4CertMod.fns :=
    List.mem_append_right _ (by simp [lkIndWp4Own_fns])
  have hDelHas : lkIndWp4CertEnv.Has "lk_ind_objvec_delete" lkIndObjVecDeleteSpec :=
    lkIndWp4CertEnv_has_own4 (by imem4 lkIndWp4OwnSpecs)
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  apply moduleOk4_fn_wp hAddIn; apply hAddHas
  refine ⟨[], AllocMap.empty, _, by rw [hcap33500]; framecalc using hm1, fun ok1 m2 hres1 => ?_⟩
  rcases hres1 with ⟨_, hbad, _⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
  · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, _⟩
    · simp [mheapMaxRegions] at h1
    · exact absurd h2 (by decide)
    · rw [hcap33500] at h3; simp at h3
    · rw [hcap33500, show initPad 0x10000#64 = 0 by decide] at h4; unfold heapBytes pageStride at h4
      omega
    · cases hr
  rw [hcap33500, show initPad 0x10000#64 = 0 by decide,
    show 0x10000#64 + BitVec.ofNat 64 0 = 0x10000#64 by simp] at hm2
  let r1 : RegionEntry :=
    { h := 0x10000#64, base := 0x10000#64, cap := 33500, live := AllocMap.empty }
  refine ⟨rfl, ?_⟩
  apply moduleOk4_fn_wp hNewIn; apply hNewHas; dsimp only [lkIndObjVecNewSpec, c0MheapMallocSpec]
  refine ⟨[r1], AllocMap.empty, _, by framecalc using hm2, fun cs m3 hres2 => ?_⟩
  rcases hres2 with ⟨_, hoom, _⟩ | ⟨regs1, cCs, hg1, hcsNe, _, hcCsL, _, _, _, hcCsF, _, hm3⟩
  · exfalso; exact not_mayOom_small_empty (by decide : (24#64 : BitVec 64).toNat ≤ 2048)
      (hoom r1 List.mem_cons_self)
  rw [ite_eq_right hcsNe]; dsimp only [lkIndObjVecInitSpec]
  have hcCs24 : 24 ≤ cCs := by simpa using hcCsL
  have hspCs : region cs cCs = (region cs 24 ⋆ region (cs + 24#64) (cCs - 24)) := by
    have := region_split (a := cs) (n1 := 24) (n2 := cCs - 24) (by omega)
    rwa [show 24 + (cCs - 24) = cCs by omega] at this
  rw [hspCs] at hm3
  refine ⟨_, by framecalc using hm3, fun m3b hm3b => ⟨hcsNe, ?_⟩⟩
  have hD2 : ∀ r ∈ regs1, DisjointInterval 0x20000#64 33500 r.base r.cap := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < 1 := by simpa [hg1.1] using hi
    have hiE : i = 0 := by omega
    subst i
    rw [(hg1.2 0 (by decide) hi).2.1, (hg1.2 0 (by decide) hi).2.2]; right; decide
  apply moduleOk4_fn_wp hAddIn; apply hAddHas
  refine ⟨regs1, AllocMap.empty.insert cs cCs, _, by rw [hcap33500]; framecalc using hm3b,
    fun ok2 m4 hres3 => ?_⟩
  rcases hres3 with ⟨_, hbad, _⟩ | ⟨rfl, _, _, _, _, _, hm4⟩
  · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
    · rw [hg1.1] at h1; simp [mheapMaxRegions] at h1
    · exact absurd h2 (by decide)
    · rw [hcap33500] at h3; simp at h3
    · rw [hcap33500, show initPad 0x20000#64 = 0 by decide] at h4; unfold heapBytes pageStride at h4
      omega
    · rw [hcap33500] at hnd; exact hnd (hD2 r hr)
  rw [hcap33500, show initPad 0x20000#64 = 0 by decide,
    show 0x20000#64 + BitVec.ofNat 64 0 = 0x20000#64 by simp] at hm4
  let r2 : RegionEntry :=
    { h := 0x20000#64, base := 0x20000#64, cap := 33500, live := AllocMap.empty }
  refine ⟨rfl, ?_⟩
  let Qdel : Mem 64 → Prop := fun m5 =>
    Func.wp lkIndWp4CertEnv lk_ind_objvec_delete.body (0x0800#64, cs, ()) m5
      (fun () mEnd => ∃ regsF R', (MultiHeapInv 0x0800#64 regsF AllocMap.empty ⋆ R') mEnd)
      (fun _ _ _ _ => False)
  change Func.wp lkIndWp4CertEnv lean__add_inductive_fn__collect_Cs.body
    (0x0800#64, 0x3000#64, cs, ()) m4 (fun (ok, err, ()) m5 => ok = true ∧ err = 0#32 ∧ Qdel m5)
    (fun _ _ _ _ => False)
  apply moduleOk4_fn_wp hColIn; apply hColHas; dsimp only [lkAddIndCollectCsSpec]
  refine ⟨0x4000#64, 1#64, [r0], rfl, by decide, ?_⟩
  dsimp only [List.map, lkIndPushExpVoidList, r0]
  refine ⟨⟨_, by framecalc using hm4⟩, ?_⟩
  dsimp only [lkCps, lkIndObjVecPushBorrowedSpec, lkIncSpec]
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
  dsimp only [lkIndObjVecPushOwnedSpec]
  refine ⟨0#64, 0#64, 0#64, _, by framecalc using hm4, ?_⟩
  rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
  dsimp only [lkCps, c0MheapMallocSpec]
  refine ⟨regs1 ++ [r2], AllocMap.empty.insert cs cCs, _, by framecalc using hm4,
    fun raw m4b hres4 => ?_⟩
  rcases hres4 with ⟨_, hoom, _⟩ | ⟨regs2, cRaw, hg2, hrawNe, _, hcRawL, _, _, _, hcRawF, hrawFr,
      hm4b⟩
  · exfalso
    exact not_mayOom_small_empty (by decide : ((8#64 : BitVec 64) <<< (3 : BitVec 64)).toNat ≤ 2048)
      (hoom r2 (List.mem_append_right _ List.mem_cons_self))
  rw [ite_eq_right hrawNe]
  have hcRaw64 : 64 ≤ cRaw := by
    simp only [↓reduceIte] at hcRawL
    have h64 : ((8#64 : BitVec 64) <<< (3 : BitVec 64)).toNat = 64 := by decide
    omega
  have hspRaw : region raw cRaw = (region raw 8 ⋆ region (raw + 8#64) (cRaw - 8)) := by
    have := region_split (a := raw) (n1 := 8) (n2 := cRaw - 8) (by omega)
    rwa [show 8 + (cRaw - 8) = cRaw by omega] at this
  rw [hspRaw] at hm4b
  obtain ⟨oldW, hOldW⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (show (region raw 8 ⋆ _) m4b by framecalc using hm4b))
  change (cell64 raw oldW ⋆ _) m4b at hOldW
  have hraw0 : raw + 0#64 * 8#64 = raw := by simp
  refine ⟨oldW, _, by rw [hraw0]; framecalc using hOldW, fun m5 hm5 => ?_⟩
  simp only [↓reduceIte, BitVec.zero_add] at hm5
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨⟨_, by framecalc using hm5⟩, rfl, rfl, ?_⟩
  dsimp only [Qdel]; apply moduleOk4_fn_wp hDelIn; apply hDelHas; dsimp only [lkIndObjVecDeleteSpec]
  rw [ite_eq_right hcsNe]; dsimp only [lkCps, lkIndObjVecDestroySpec]; rw [ite_eq_right hcsNe]
  refine ⟨raw, 1#64, 8#64, ?_⟩; rw [ite_eq_right hrawNe]
  have hArr1 : cell64 raw 1#64 = lkU64Array raw [1#64] := by simp [lkU64Array, sep_emp]
  rw [hraw0, hArr1] at hm5
  refine ⟨[1#64], cRaw, rfl, by simp; omega, by omega,
    ⟨_, by framecalc using hm5⟩, dec_scalar_one4 0x0800#64 m5 _ _ ⟨⟨_, by framecalc using hm5⟩,
    regs2, (AllocMap.empty.insert cs cCs).insert raw cRaw, _, by simp [AllocMap.insert],
    by framecalc using hm5, fun regs3 m6 _ hm6 => ?_⟩⟩
  rw [allocMap_erase_insert_self4 _ _ _ hrawFr] at hm6
  have hVecU64 : lkIndObjVecMem cs 0#64 0#64 0#64 = lkU64Array cs [0#64, 0#64, 0#64] := by
    simp [lkIndObjVecMem, lkU64Array, sep_emp]; ac_rfl
  rw [hVecU64] at hm6
  obtain ⟨Frest, hFrest⟩ : ∃ F, (lkU64Array cs [0#64, 0#64, 0#64] ⋆
      region (cs + 24#64) (cCs - 24) ⋆
      (MultiHeapInv 0x0800#64 regs3 (AllocMap.empty.insert cs cCs) ⋆ F)) m6 :=
    ⟨_, by framecalc using hm6⟩
  have hCsMerged := lkU64Array_merge_region4 cs [0#64, 0#64, 0#64] cCs hcCs24 (by omega) hFrest
  dsimp only [c0MheapFreeSpec]
  refine ⟨regs3, AllocMap.empty.insert cs cCs, Frest, ?_⟩; rw [ite_eq_right hcsNe]
  refine ⟨cCs, by simp [AllocMap.insert], by framecalc using hCsMerged,
    fun regs4 mEnd _ hmEnd => ?_⟩
  rw [allocMap_erase_insert_self4 _ _ _ rfl] at hmEnd
  exact ⟨regs4, _, hmEnd⟩

abbrev NvWhnfWpRoIndProp : Prop :=
  let Ψ : CodeSpecEnv := fun fn as bs _xs m Q _ =>
    fn = 0x9000#64 ∧ as = [i64, i64, i64, i32, i64] ∧
    ∃ (heq : [i64] = bs), Q (heq ▸ (0xABC0#64, ())) m
  ∃ m0 : Mem 64,
    Func.wpRoInd RoState.empty lkIndWp4CertEnv Ψ lean__add_inductive_fn__whnf.body
      (0x0800#64, 0x3000#64, 1#64, ()) m0
      (fun (ok, res, err, ()) m' => ok = true ∧ res = 0xABC0#64 ∧ err = 0#32 ∧ m' = m0)
      (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 3 (`lean__add_inductive_fn__whnf` `Func.wpRoInd`)**:
Constructs a concrete finite `Mem 64` containing `LkIndState` (`0x3000`) and a full `56`-byte
`LkIndTcOps` (`0x4000`, `whnf_fn = 0x9000`, `tc_ctx = 0x7000`), and executes
`lean__add_inductive_fn__whnf` via `Func.wpRoInd` returning `(true, 0xABC0#64, 0#32)`! -/
theorem nv_lean__add_inductive_fn__whnf_wpRoInd : NvWhnfWpRoIndProp := by
  dsimp only [NvWhnfWpRoIndProp]
  have hBase : region 0#64 0x5000 ((List.replicate 0x5000 0).At 0#64) :=
    ⟨List.replicate 0x5000 0, List.length_replicate, rfl⟩
  rw [show (0x5000 : Nat) = 0x3000 + (288 + (0x0EE0 + (56 + 0x0FC8))) from rfl] at hBase
  repeat rw [region_split (by decide)] at hBase
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x3000 = 0x3000#64 := by decide
  have ha1 : 0x3000#64 + BitVec.ofNat 64 288 + BitVec.ofNat 64 0x0EE0 = 0x4000#64 := by decide
  rw [ha0, ha1] at hBase
  obtain ⟨mA, hmA⟩ := sep_replace_u64_exact4
    (show (region 0x3000#64 288 ⋆ _) ((List.replicate 0x5000 0).At 0#64) by framecalc using hBase)
    [0x0800#64, 0#64, 0x5000#64, 0x4000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by decide) (by decide)
  obtain ⟨m0, hm0⟩ := sep_replace_u64_exact4
    (show (region 0x4000#64 56 ⋆ _) mA by framecalc using hmA)
    [0x9000#64, 0x9008#64, 0x9010#64, 0x9018#64, 0x9020#64, 0x9028#64, 0x7000#64]
    (by decide) (by decide)
  have hOpsEq : lkU64Array 0x4000#64
      [0x9000#64, 0x9008#64, 0x9010#64, 0x9018#64, 0x9020#64, 0x9028#64, 0x7000#64] =
      lkIndTcOpsMem 0x4000#64 0x9000#64 0x9008#64 0x9010#64 0x9018#64 0x9020#64 0x9028#64
        0x7000#64 := by
    simp [lkU64Array, lkIndTcOpsMem, sep_emp]; ac_rfl
  rw [hOpsEq] at hm0; unfold lkIndTcOpsMem at hm0
  have hStSplit : lkU64Array 0x3000#64
      [0x0800#64, 0#64, 0x5000#64, 0x4000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] =
      (cell64 (0x3000#64 + 16#64) 0x5000#64 ⋆ cell64 (0x3000#64 + 24#64) 0x4000#64 ⋆
       cell64 (0x3000#64 + 88#64) 0#64 ⋆
       (cell64 0x3000#64 0x0800#64 ⋆ cell64 (0x3000#64 + 8#64) 0#64 ⋆
        lkU64Array (0x3000#64 + 32#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
        lkU64Array (0x3000#64 + 96#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64])) := by
    simp [lkU64Array, sep_emp]; ac_rfl
  rw [hStSplit] at hm0
  have hm0' := sep_mono (P := cell64 (0x3000#64 + 88#64) 0#64)
    (P' := cell (t := i32) (0x3000#64 + 88#64) 0#32 ⋆ cell (t := i32) (0x3000#64 + 92#64) 0#32)
    (fun _ hx => by
      have hx' := cell64_zero_split_i32_4 (0x3000#64 + 88#64) hx
      rwa [show 0x3000#64 + 88#64 + 4#64 = 0x3000#64 + 92#64 by decide] at hx')
    (show (cell64 (0x3000#64 + 88#64) 0#64 ⋆ _) m0 by framecalc using hm0)
  refine ⟨m0, lean__add_inductive_fn__whnf_wp RoState.empty lkIndWp4CertEnv _ _ _ _ _ ?_⟩
  refine ⟨0x4000#64, 0x9000#64, 0x7000#64, 0x5000#64, 0#32, _,
    by rw [BitVec.add_zero]; framecalc using hm0', rfl, rfl, rfl, ?_⟩
  simp

/-- Unified Wave 4b Phase-1 `c0++1` certificate (`204`-fn closed `ModuleOk`, all `6/6` `wpRoInd`
indirect-call TC bridges, `lk_env_erase_vec` rollback bridge, `9` additional `c0++1` WPs, and
`3` concrete finite `Mem 64` non-vacuity witnesses). -/
structure LkIndWp4Cert : Prop where
  acyclic         : lkIndWp4CertMod.checkAcyclicTrie = true
  fnCount         : lkIndWp4CertMod.fns.length = 204
  moduleOk        : ModuleOk lkIndWp4CertEnv lkIndWp4CertMod
  whnfWpRoInd     : ∀ ro Γ Ψ xs m Q X, lkIndTcExpr5Spec Ψ 0#64 14#32 xs m Q X →
    Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__whnf.body xs m Q X
  inferWpRoInd    : ∀ ro Γ Ψ xs m Q X, lkIndTcExpr5Spec Ψ 8#64 14#32 xs m Q X →
    Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__infer_type.body xs m Q X
  tcCheckWpRoInd  : ∀ ro Γ Ψ xs m Q X, lkIndTcCheckSpec Ψ xs m Q X →
    Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__tc_check.body xs m Q X
  ensSortWpRoInd  : ∀ ro Γ Ψ xs m Q X, lkIndTcExpr5Spec Ψ 24#64 9#32 xs m Q X →
    Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__ensure_sort.body xs m Q X
  ensTypeWpRoInd  : ∀ ro Γ Ψ xs m Q X, lkIndTcExpr5Spec Ψ 32#64 9#32 xs m Q X →
    Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__ensure_type.body xs m Q X
  isDefEqWpRoInd  : ∀ ro Γ Ψ xs m Q X, lkIndTcIsDefEqSpec Ψ xs m Q X →
    Func.wpRoInd ro Γ Ψ lean__add_inductive_fn__is_def_eq.body xs m Q X
  initProjsSound  : InitProjsEtaWpSoundProp
  nvEraseVec      : NvEraseVecRollbackProp
  nvCollectDelete : NvCollectCsDeleteProp
  nvWhnfWpRoInd   : NvWhnfWpRoIndProp

theorem lkIndWp4Cert : LkIndWp4Cert :=
  ⟨lkIndWp4CertMod_checkAcyclicTrie, lkIndWp4CertMod_fns_length, lkIndWp4CertMod_moduleOk,
   lean__add_inductive_fn__whnf_wp, lean__add_inductive_fn__infer_type_wp,
   lean__add_inductive_fn__tc_check_wp, lean__add_inductive_fn__ensure_sort_wp,
   lean__add_inductive_fn__ensure_type_wp, lean__add_inductive_fn__is_def_eq_wp,
   lean__add_inductive_fn__init_projs_eta_wp_sound,
   nv_lk_env_erase_vec_rollback, nv_lk_ind_collect_Cs_and_delete,
   nv_lean__add_inductive_fn__whnf_wpRoInd⟩

end

private theorem lkIndWp4_std3_bundle : True := by
  let _ := @lkIndWp4CertMod_fns_length; let _ := @lkIndWp4CertMod_checkAcyclicTrie
  let _ := @lkIndWp4CertMod_moduleOk; let _ := @lkIndWp4CertUnit; let _ := @lkIndWp4Cert
  let _ := @wpRoInd_call_m4; let _ := @lkIndObjVecDeleteSpec_mono
  let _ := @lk_env_erase_vec_rollback_sound; let _ := @lk_ind_check_positivity_wpRoInd
  let _ := @lean__add_inductive_fn__add_const_tracked_wp; let _ := @lk_ind_is_valid_ind_app_i_wp
  let _ := @lk_ind_check_uniform_ind_occs_wp; let _ := @lk_ind_precheck_decl_wp
  let _ := @lean__add_inductive_fn__is_rec_wp; let _ := @lean__add_inductive_fn__init_projs_eta_wp
  let _ := @lkProjsEtaStepOk_sound; let _ := @lean__add_inductive_fn__init_projs_eta_wp_sound
  let _ := @lean__precheck_decl_wp; let _ := @lean__add_inductive_core_wp
  let _ := @lk_ind_add_core_wp; let _ := @nv_lk_env_erase_vec_rollback
  let _ := @nv_lk_ind_collect_Cs_and_delete
  let _ := @nv_lean__add_inductive_fn__whnf_wpRoInd; trivial

#assert_std3 lkIndWp4_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4

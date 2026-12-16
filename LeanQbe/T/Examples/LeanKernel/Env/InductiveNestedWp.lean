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
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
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
# Wave 4b First-Ever Phase 2 `Env/InductiveNested` FrameCalc V2.10 WPs (`Env/InductiveNestedWp`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) FrameCalc V2.10 WP & soundness proofs directly over `Env/InductiveNested.lean`'s compiled
`c0++1` functions (`13/25` functions certified):
1. **Closed `ModuleOk` Phase 2 Functions (`5` fns)**: `lk_nested_state_destroy` (+ live-hash-table
   rollback bridge `lk_nested_state_destroy_rollback_sound`), `lk_nested_env_delete`,
   `lean__elim_nested_inductive_result__find_aux_idx`,
   `lean__elim_nested_inductive_result__find_aux_rec_idx`, `lean__orig_all_names_list`,
2. **Closed `212`-Function `ModuleOk` Certificate** (`lkIndNestedWpCertMod_moduleOk`,
   `lkIndNestedWpCertUnit` extending `204`-fn `lkIndWp4CertMod`),
3. **Genuine `Func.wpRoInd` Indirect-Call Bridge**:
   `lean__elim_nested_inductive_result__check_aux2nested_params` (`P0-B14` check through
   `m_s.ops->check_fn`),
4. **Additional Substantive `InductiveNested` `c0++1` Methods (`7` fns)**:
   `lk_env_clone_for_nested` (`P1-16` post-replay upstream copy),
   `lean__elim_nested_inductive_fn__replace_params`,
   `lean__elim_nested_inductive_fn__instantiate_pi_params`,
   `lean__elim_nested_inductive_fn__mk_unique_name`,
   `lean__elim_nested_inductive_result__add_const_tracked`,
   `lean__elim_nested_inductive_result__restore_constructor_name`,
   `lk_env_add_inductive`,
5. **Concrete Finite `Mem 64` Non-Vacuity Witnesses (`3` Witnesses)** + unified
   `LkIndNestedWpCert` + `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Spec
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
    throwError "Env.InductiveNestedWp leaked forbidden imports: {bad.toList}"

/-! ## 1. Closed-`ModuleOk` Phase 2 `InductiveNested` Functions (`5` Functions + Soundness) -/

private theorem lkIndObjVecDestroySpec_monoN : SpecMono lkIndObjVecDestroySpec := by
  have hDecCh : ∀ rt K xs m (Q1 Q2 : Mem 64 → Prop),
      lkIndDecListKeep rt K xs m Q1 → (∀ m', Q1 m' → Q2 m') →
      lkIndDecListKeep rt K xs m Q2 := by
    intro rt K xs; induction xs with
    | nil => intro m Q1 Q2 ⟨hk, hq⟩ hi; exact ⟨hk, hi _ hq⟩
    | cons _ _ ih =>
      intro m Q1 Q2 ⟨hk, hs⟩ hi
      exact ⟨hk, lkCps_mono lkDecCoreSpec_mono hs fun _ m1 h1 => ih m1 Q1 Q2 h1 hi⟩
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIndObjVecDestroySpec] at h ⊢
  by_cases hv : v = 0#64; · rw [ite_eq_left hv] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hv] at h ⊢; rcases h with ⟨data, sz, cap, hbr⟩; refine ⟨data, sz, cap, ?_⟩
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hbr ⊢; rcases hbr with ⟨R, hm, hk⟩
    exact ⟨R, hm, fun m1 hm1 => himp _ _ (hk m1 hm1)⟩
  · rw [ite_eq_right hd] at hbr ⊢; rcases hbr with ⟨xs, ac, h1, h2, h3, hch⟩
    refine ⟨xs, ac, h1, h2, h3, hDecCh _ _ _ _ _ _ hch fun m1 ⟨regs, live, R1, hl, hm1, hk⟩ =>
      ⟨regs, live, R1, hl, hm1, fun r' m2 hg hm2 => himp _ _ (hk r' m2 hg hm2)⟩⟩

private theorem lkLctxDestroySpec_monoN : SpecMono lkLctxDestroySpec :=
  fun _ _ _ _ _ _ ⟨h, n, p, R, hm, hk⟩ hi =>
    ⟨h, n, p, R, hm, fun m1 hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ _ => hi _ _⟩

private theorem lkNgenDestroySpec_monoN : SpecMono lkNgenDestroySpec :=
  fun _ _ _ _ _ _ ⟨p, i, R, hm, hk⟩ hi =>
    ⟨p, i, R, hm, fun m1 hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ _ => hi _ _⟩

private theorem lkEnvEraseVecSpec_monoN : SpecMono lkEnvEraseVecSpec := by
  have hErCh : ∀ rt pool env K xs m (Q1 Q2 : Mem 64 → Prop),
      lkIndRollbackEraseChain rt pool env K xs m Q1 → (∀ m', Q1 m' → Q2 m') →
      lkIndRollbackEraseChain rt pool env K xs m Q2 := by
    intro rt pool env K xs; induction xs with
    | nil => intro m Q1 Q2 ⟨hk, hq⟩ hi; exact ⟨hk, hi _ hq⟩
    | cons _ _ ih =>
      intro m Q1 Q2 ⟨hk, hs⟩ hi
      exact ⟨hk, lkCps_mono lkEnvEraseCoreSpec_mono hs fun _ m1 h1 => ih m1 Q1 Q2 h1 hi⟩
  rintro ⟨rt, pool, env, names, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkEnvEraseVecSpec] at h ⊢
  by_cases h0 : env = 0#64 ∨ names = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨data, sz, cap, hbr⟩; refine ⟨data, sz, cap, ?_⟩
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩
  · rw [ite_eq_right hd] at hbr ⊢; rcases hbr with ⟨xs, hlen, hfit, hch⟩
    exact ⟨xs, hlen, hfit, hErCh _ _ _ _ _ _ _ _ hch fun m1 => himp () m1⟩

private theorem lkEnvDestroySpec_monoN : SpecMono lkEnvDestroySpec := by
  have hSl : ∀ rt K ss m (A B : Mem 64 → Prop),
      lkEnvDestroySlotsSpec rt K ss m A → (∀ m', A m' → B m') →
      lkEnvDestroySlotsSpec rt K ss m B := by
    intro rt K ss; induction ss with
    | nil => intro m A B ⟨hk, ha⟩ hi; exact ⟨hk, hi _ ha⟩
    | cons s rest ih =>
      intro m A B ⟨hk, hbr⟩ hi; refine ⟨hk, ?_⟩
      by_cases hs : (s.state &&& 3#64) = 1#64
      · rw [ite_eq_left hs] at hbr ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ hbr fun _ m1 ⟨hk1, h2⟩ =>
          ⟨hk1, lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m2 h3 => ih m2 A B h3 hi⟩
      · rw [ite_eq_right hs] at hbr ⊢; exact ih m A B hbr hi
  rintro ⟨rt, env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, tombs, qi, tl, ver, upE, upG, R, hbr⟩ himp
  refine ⟨es, cap, len, tombs, qi, tl, ver, upE, upG, R, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hes] at hbr ⊢; rcases hbr with ⟨slots, asz, h1, h2, h3, hch⟩
    refine ⟨slots, asz, h1, h2, h3, hSl _ _ _ _ _ _ hch fun m1 ⟨regs, live, R1, hl, hm1, hk⟩ =>
      ⟨regs, live, R1, hl, hm1, fun r' m2 hg hm2 => himp _ _ (hk r' m2 hg hm2)⟩⟩

private theorem lkIndObjVecNewSpec_monoN : SpecMono lkIndObjVecNewSpec := by
  rintro ⟨rt, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIndObjVecNewSpec] at h ⊢
  refine c0MheapMallocSpec_mono _ _ _ _ _ _ h fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hr : raw = 0#64
  · rw [ite_eq_left hr] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right hr] at h1 ⊢; rcases h1 with ⟨R, hm, hk⟩
    exact ⟨R, hm, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩

private theorem lkIndObjVecPushOwnedSpec_monoN : SpecMono lkIndObjVecPushOwnedSpec := by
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
        intro raw m1 h1; by_cases hr : raw = 0#64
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

private theorem lkIndObjVecPushBorrowedSpec_monoN : SpecMono lkIndObjVecPushBorrowedSpec :=
  fun _ _ _ _ _ _ h hi =>
    lkCps_mono lkIncSpec_mono h fun () _ h1 =>
      lkCps_mono lkIndObjVecPushOwnedSpec_monoN h1 fun r m' hr => hi r m' hr

private theorem lkIndVecToListSpec_monoN : SpecMono lkIndVecToListSpec := by
  have hCh : ∀ rt K xs acc m (Q1 Q2 : Post [i64]),
      lkIndVecToListChain rt K xs acc m Q1 → (∀ r m', Q1 r m' → Q2 r m') →
      lkIndVecToListChain rt K xs acc m Q2 := by
    intro rt K xs; induction xs with
    | nil => intro acc m Q1 Q2 hq hi; exact hi _ _ hq
    | cons _ _ ih =>
      intro acc m Q1 Q2 ⟨hk, h1⟩ hi
      refine ⟨hk, lkCps_mono lkIncSpec_mono h1 fun () _ h2 =>
        lkCps_mono lkListConsSpec_mono' h2 fun ⟨node, ⟨⟩⟩ m1 h3 => ?_⟩
      dsimp only at h3 ⊢; by_cases hn : node = 0#64
      · rw [ite_eq_left hn] at h3 ⊢; exact hi _ _ h3
      · rw [ite_eq_right hn] at h3 ⊢; exact ih node m1 Q1 Q2 h3 hi
  rintro ⟨rt, items, len, ⟨⟩⟩ m Q1 Q2 _ _ ⟨xs, h1, h2, hch⟩ hi
  exact ⟨xs, h1, h2, hCh rt _ xs.reverse 1#64 m Q1 Q2 hch hi⟩

private theorem lkListHeadSpec_monoN : SpecMono lkListHeadSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem lkListTailSpec_monoN : SpecMono lkListTailSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem bv64_add1_ltN {i hi : BitVec 64} (hlt : i.toNat < hi.toNat) :
    (i + 1#64).toNat = i.toNat + 1 := by
  have := hi.isLt
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_and1_ne_of_scalarN {x : BitVec 64} (h : isTaggedScalar x = true) :
    x &&& 1#64 ≠ 0#64 := by
  intro he; simp [isTaggedScalar, he] at h

private theorem bv64_and1_eq_of_not_scalarN {x : BitVec 64} (h : isTaggedScalar x = false) :
    x &&& 1#64 = 0#64 :=
  Classical.byContradiction fun hne => by simp [isTaggedScalar, hne] at h

public section

/-- Post-rollback teardown chain of `lk_nested_state_destroy` (all 8 `LkIndObjVec`s, `g_nested`,
`lvls`, `params_lctx`, `ngen`, and `c0_mheap_free(rt, st)`). -/
@[expose] def lkNestedStateAfterRollback (rt st : BitVec 64) (Q : Post []) (m1 : Mem 64) : Prop :=
  lkCps lkIndObjVecDestroySpec (rt, st + 296#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 272#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 248#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 224#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 200#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 176#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 152#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 128#64, ()) (fun () m2 =>
    ∃ (gn : BitVec 64) (R2 : Mem 64 → Prop), (cell64 (st + 104#64) gn ⋆ R2) m2 ∧
    lkCps lkDecCoreSpec (rt, gn, ()) (fun _ m3 =>
      ∃ (lvls : BitVec 64) (R3 : Mem 64 → Prop), (cell64 (st + 96#64) lvls ⋆ R3) m3 ∧
      lkCps lkDecCoreSpec (rt, lvls, ()) (fun _ =>
        lkCps lkLctxDestroySpec (rt, st + 48#64, ()) (fun () =>
          lkCps lkNgenDestroySpec (rt, st + 32#64, ()) (fun () =>
            lkCps c0MheapFreeSpec (rt, st, ()) Q))) m3) m2)))))))) m1

/-- Exact WP contract for `lk_nested_state_destroy(st, do_rollback)` (`InductiveNested:307`). -/
@[expose] def lkNestedStateDestroySpec : Spec [i64, i32] [] :=
  fun (st, doRb, ()) m Q _ =>
    if st = 0#64 then Q () m
    else
      ∃ (rt : BitVec 64) (R0 : Mem 64 → Prop), (cell64 st rt ⋆ R0) m ∧
        if doRb = 0#32 then lkNestedStateAfterRollback rt st Q m
        else
          ∃ (pool env : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆ R1) m ∧
            lkCps lkEnvEraseVecSpec (rt, pool, env, st + 296#64, ())
              (fun () m1 => lkNestedStateAfterRollback rt st Q m1) m

theorem lk_nested_state_destroy_wp (Γ : Env)
    (hEraseVec : Γ.Has "lk_env_erase_vec" lkEnvEraseVecSpec)
    (hOvDest : Γ.Has "lk_ind_objvec_destroy" lkIndObjVecDestroySpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hLctxDest : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec)
    (hNgenDest : Γ.Has "lk_ngen_destroy" lkNgenDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkNestedStateDestroySpec xs m Q X →
      Func.wp Γ lk_nested_state_destroy.body xs m Q X := by
  dsimp [lk_nested_state_destroy]; rintro ⟨st, doRb, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_nested_state_destroy_body; dsimp only [lkNestedStateDestroySpec] at hspec
  by_cases hst0 : st = 0#64
  · rw [ite_eq_left hst0] at hspec; subst hst0; sym => fsteps
  rw [ite_eq_right hst0] at hspec; rcases hspec with ⟨rt, R0, hm0, hBody⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state0 (α := Unit) (fun _ m1 => lkNestedStateAfterRollback rt st Q m1)
      (fun _J1 _ m1 h1 => ?_) (fun J1 hJ1 => ?_)
    · sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hOvDest lkIndObjVecDestroySpec_monoN h1 fun () _ h => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hOvDest lkIndObjVecDestroySpec_monoN h fun () _ h => ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hOvDest lkIndObjVecDestroySpec_monoN h fun () _ h => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hOvDest lkIndObjVecDestroySpec_monoN h fun () _ h => ?_
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hOvDest lkIndObjVecDestroySpec_monoN h fun () _ h => ?_
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hOvDest lkIndObjVecDestroySpec_monoN h fun () _ h => ?_
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hOvDest lkIndObjVecDestroySpec_monoN h fun () _ h => ?_
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hOvDest lkIndObjVecDestroySpec_monoN h
                        fun () _ ⟨gn, R2, hm2, h2⟩ => ?_
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_m hDec lkDecCoreSpec_mono h2
                          fun _ _ ⟨lvls, R3, hm3, h3⟩ => ?_
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_call_m hDec lkDecCoreSpec_mono h3 fun _ _ h4 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hLctxDest lkLctxDestroySpec_monoN h4 fun () _ h5 => ?_
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_call_m hNgenDest lkNgenDestroySpec_monoN h5
                                fun () _ h6 => ?_
                              exact wp_call_m hFree c0MheapFreeSpec_mono h6 fun () _ hq => hq
    · by_cases hrb0 : doRb = 0#32
      · rw [ite_eq_left hrb0] at hBody; subst hrb0
        have hJ1' : J1 () m := hJ1 () m hBody; clear hJ1; sym => fsteps
      · rw [ite_eq_right hrb0] at hBody; rcases hBody with ⟨pool, env, R1, hm1, hEv⟩
        clear hm0
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hEraseVec lkEnvEraseVecSpec_monoN hEv fun () m1 h1 => hJ1 () m1 h1

/-- **Live-Hash-Table Rollback Soundness Bridge (`lk_nested_state_destroy` →
`lkEnvRollbackPure_restores`)**: Calling `lk_nested_state_destroy(st, 1)` on a live `LkEnv` hash
table refining `lkEnvAddAll env0 addedCIs` erases every entry in `st->restored_names` via
`lk_env_erase_vec`, restores `LkEnvSlotsRefines slotsF kns cinfoAt cap env0`
(`∀ nm, lkEnvSlotsLookup ... nm = env0.find? nm`), and frees `st`! -/
theorem lk_nested_state_destroy_rollback_sound (Γ : Env)
    (hEraseVec : Γ.Has "lk_env_erase_vec" lkEnvEraseVecSpec)
    (hOvDest : Γ.Has "lk_ind_objvec_destroy" lkIndObjVecDestroySpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hLctxDest : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec)
    (hNgenDest : Γ.Has "lk_ngen_destroy" lkNgenDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    {st rt pool env es cap len tombs ver upEnv upGen addData addSz addCap : BitVec 64}
    {qi tl : BitVec 32} {NatAt : BitVec 64 → Nat → Prop}
    {kns : Nat → Option LkName} {cinfoAt : Nat → Option LkConstInfo}
    {slots0 : List LkEnvSlot} {added : List (BitVec 64)}
    {env0 : LkEnv} {addedCIs : List LkConstInfo}
    {m : Mem 64} {Q : List LkEnvSlot → Mem 64 → Prop}
    (hst0 : st ≠ 0#64) (henv0 : env ≠ 0#64) (h296Ne : st + 296#64 ≠ 0#64) (hdata0 : addData ≠ 0#64)
    (hRt : ∃ R0, (cell64 st rt ⋆ R0) m)
    (hPoolEnv : ∃ R1, (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆ R1) m)
    (hfresh : ∀ ci ∈ addedCIs, env0.find? ci.name = none)
    (hLenA : added.length = addSz.toNat) (hFitA : addSz.toNat * 8 < 2 ^ 64)
    (hPairsLen : added.length = addedCIs.length)
    (hChain : lkIndLiveRollbackChain rt pool env es cap qi tl upEnv upGen NatAt kns cinfoAt
      (fun m' => ∃ Rk, (lkIndObjVecMem (st + 296#64) addData addSz addCap ⋆
        lkU64Array addData added ⋆ Rk) m')
      (added.zip (addedCIs.map LkConstInfo.name)).reverse
      len tombs ver slots0 (lkEnvAddAll env0 addedCIs) m
      (fun slotsF _ m1 => lkNestedStateAfterRollback rt st (fun () mEnd => Q slotsF mEnd) m1)) :
    Func.wp Γ lk_nested_state_destroy.body (st, 1#32, ()) m
      (fun () mEnd => ∃ slotsF : List LkEnvSlot, Q slotsF mEnd ∧
        LkEnvSlotsRefines slotsF kns cinfoAt cap env0 ∧
        ∀ nm : LkName, lkEnvSlotsLookup slotsF kns cinfoAt cap nm = env0.find? nm)
      (fun _ _ _ _ => False) := by
  let KeepA : Mem 64 → Prop := fun m' =>
    ∃ Rk, (lkIndObjVecMem (st + 296#64) addData addSz addCap ⋆ lkU64Array addData added ⋆ Rk) m'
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
  have hAfterM : ∀ (Qa Qb : Post []) m1, (∀ m', Qa () m' → Qb () m') →
      lkNestedStateAfterRollback rt st Qa m1 → lkNestedStateAfterRollback rt st Qb m1 :=
    fun _ _ _ hi h =>
      lkCps_mono lkIndObjVecDestroySpec_monoN h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_monoN h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_monoN h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_monoN h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_monoN h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_monoN h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_monoN h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_monoN h fun () _ ⟨gn, R2, hm2, h2⟩ =>
      ⟨gn, R2, hm2, lkCps_mono lkDecCoreSpec_mono h2 fun _ _ ⟨lv, R3, hm3, h3⟩ =>
      ⟨lv, R3, hm3, lkCps_mono lkDecCoreSpec_mono h3 fun _ _ h4 =>
      lkCps_mono lkLctxDestroySpec_monoN h4 fun () _ h5 =>
      lkCps_mono lkNgenDestroySpec_monoN h5 fun () _ h6 =>
      lkCps_mono c0MheapFreeSpec_mono h6 fun () mE => hi mE⟩⟩
  have hMapFst : ((added.zip (addedCIs.map LkConstInfo.name)).reverse).map Prod.fst =
      added.reverse := by rw [List.map_reverse, List.map_fst_zip (by simp [hPairsLen])]
  have hMapSnd : ((added.zip (addedCIs.map LkConstInfo.name)).reverse).map Prod.snd =
      (addedCIs.map LkConstInfo.name).reverse := by
    rw [List.map_reverse, List.map_snd_zip (by simp [hPairsLen])]
  apply lk_nested_state_destroy_wp Γ hEraseVec hOvDest hDec hLctxDest hNgenDest hFree
  dsimp only [lkNestedStateDestroySpec]; rw [ite_eq_right hst0]
  obtain ⟨R0, hm0⟩ := hRt; obtain ⟨R1, hm1⟩ := hPoolEnv
  refine ⟨rt, R0, hm0, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨pool, env, R1, hm1, ?_⟩
  dsimp only [lkCps, lkEnvEraseVecSpec]; rw [ite_eq_right (not_or.mpr ⟨henv0, h296Ne⟩)]
  refine ⟨addData, addSz, addCap, ?_⟩; rw [ite_eq_right hdata0]
  refine ⟨added, hLenA, hFitA, ?_⟩; rw [← hMapFst]
  refine hStep _ qi len tombs ver slots0 (lkEnvAddAll env0 addedCIs) m _ _ hChain ?_
  intro slotsF m1 hAR hRefF
  rw [hMapSnd] at hRefF
  have hRef0 : LkEnvSlotsRefines slotsF kns cinfoAt cap env0 :=
    ⟨hRefF.1, fun nm => (hRefF.2 nm).trans (lkEnvRollbackPure_restores env0 addedCIs hfresh nm)⟩
  exact hAfterM _ _ m1 (fun mEnd hq => ⟨slotsF, hq, hRef0, hRef0.2⟩) hAR

/-- Exact WP contract for `lk_nested_env_delete(rt, env)` (`EnvBox` destructor). -/
@[expose] def lkNestedEnvDeleteSpec : Spec [i64, i64] [] :=
  fun (rt, env, ()) m Q _ =>
    if env = 0#64 then Q () m
    else lkCps lkEnvDestroySpec (rt, env, ()) (fun () => lkCps c0MheapFreeSpec (rt, env, ()) Q) m

theorem lk_nested_env_delete_wp (Γ : Env)
    (hDest : Γ.Has "lk_env_destroy" lkEnvDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkNestedEnvDeleteSpec xs m Q X →
      Func.wp Γ lk_nested_env_delete.body xs m Q X := by
  dsimp [lk_nested_env_delete]; rintro ⟨rt, env, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_nested_env_delete_body; dsimp only [lkNestedEnvDeleteSpec] at hspec
  by_cases he : env = 0#64
  · rw [ite_eq_left he] at hspec; subst he; sym => fsteps
  rw [ite_eq_right he] at hspec; sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hDest lkEnvDestroySpec_monoN hspec fun () _ h1 => ?_
    exact wp_call_m hFree c0MheapFreeSpec_mono h1 fun () _ hq => hq

/-- Pure first-match index lookup mirroring `find_aux_idx` / `find_aux_rec_idx`. -/
@[expose] def lkNestedFindIdxPure (nms : List LkName) (tgt : LkName) : Option Nat :=
  nms.findIdx? (· == tgt)

theorem lkNestedFindIdxPure_some_iff {nms : List LkName} {tgt : LkName} {i : Nat} :
    lkNestedFindIdxPure nms tgt = some i ↔
      ∃ hi : i < nms.length, nms[i]'hi = tgt ∧ ∀ j (hj : j < i), nms[j]'(by omega) ≠ tgt := by
  unfold lkNestedFindIdxPure
  induction nms generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.findIdx?_cons]
    by_cases hxt : (x == tgt) = true
    · rw [ite_eq_left hxt]; have hEq : x = tgt := eq_of_beq hxt
      cases i with
      | zero => exact ⟨fun _ => ⟨Nat.zero_lt_succ _, hEq, fun _ hj => by omega⟩, fun _ => rfl⟩
      | succ k =>
        constructor
        · intro h; simp at h
        · rintro ⟨_, _, hpre⟩; exact absurd hEq (hpre 0 (Nat.zero_lt_succ k))
    · rw [ite_eq_right hxt]
      have hNe : x ≠ tgt := fun h => hxt (by subst h; simp)
      cases i with
      | zero =>
        constructor
        · intro h; cases hf : xs.findIdx? (· == tgt) <;> simp [hf] at h
        · rintro ⟨_, h0, _⟩; exact absurd h0 hNe
      | succ k =>
        simp only [Option.map_eq_some_iff, Nat.succ.injEq, exists_eq_right]
        rw [ih]; constructor
        · rintro ⟨hk, hki, hpre⟩
          refine ⟨Nat.succ_lt_succ hk, hki, fun j hj => ?_⟩
          cases j with | zero => exact hNe | succ j' => exact hpre j' (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨hk, hki, hpre⟩
          exact ⟨Nat.lt_of_succ_lt_succ hk, hki, fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj)⟩

theorem lkNestedFindIdxPure_none_iff {nms : List LkName} {tgt : LkName} :
    lkNestedFindIdxPure nms tgt = none ↔ tgt ∉ nms := by
  unfold lkNestedFindIdxPure
  rw [List.findIdx?_eq_none_iff]
  constructor
  · intro h hmem; have := h tgt hmem; simp at this
  · intro h x hx; exact beq_false_of_ne (fun heq => h (heq ▸ hx))

/-- Shared exact WP contract for `elim_nested_inductive_result::{find_aux_idx,find_aux_rec_idx}`
at `LkNestedState` vector offset `vecOff` (`176` for `nested_aux_names`, `224` for
`aux_rec_old_names`). -/
@[expose] def lkNestedFindVecIdxSpec (vecOff : BitVec 64) : Spec [i64, i64, i64] [.bool, i64] :=
  fun (_rt, st, tgtPtr, ()) m Q _ =>
    ∃ (pool data sz : BitVec 64) (NatAt : BitVec 64 → Nat → Prop)
      (ptrs : List (BitVec 64)) (nms : List LkName) (tgt : LkName) (R : Mem 64 → Prop),
      ptrs.length = sz.toNat ∧ nms.length = sz.toNat ∧ sz.toNat * 8 < 2 ^ 64 ∧
      (cell64 (st + 8#64) pool ⋆ cell64 (st + vecOff) data ⋆
       cell64 (st + (vecOff + 8#64)) sz ⋆ lkU64Array data ptrs ⋆ R) m ∧
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkNameMemAt NatAt m tgt tgtPtr ∧
      (∀ i, i < sz.toNat → lkNameMemAt NatAt m (nms.getD i .anonymous) (ptrs.getD i 0#64)) ∧
      match lkNestedFindIdxPure nms tgt with
      | some idx => Q (true, BitVec.ofNat 64 idx, ()) m
      | none => Q (false, 0#64, ()) m

private theorem findIdx?_drop_step {α : Type} (p : α → Bool) (xs : List α) (i : Nat)
    (hi : i < xs.length) :
    (xs.drop i).findIdx? p =
      if p (xs[i]'hi) then some 0 else ((xs.drop (i + 1)).findIdx? p).map (· + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.findIdx?_cons]

private theorem findIdx?_drop_eq_none_of_ge {α : Type} (p : α → Bool) (xs : List α) (i : Nat)
    (hi : xs.length ≤ i) : (xs.drop i).findIdx? p = none := by
  rw [List.drop_eq_nil_of_le hi, List.findIdx?_nil]

theorem lean__elim_nested_inductive_result__find_aux_idx_wp (Γ : Env)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkNestedFindVecIdxSpec 176#64 xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_result__find_aux_idx.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__find_aux_idx]; rintro ⟨rt, st, tgtPtr, ⟨⟩⟩ m Q X
    ⟨pool, data, sz, NatAt, ptrs, nms, tgt, R, hlp, hln, hfit, hm, hC, hD, hTgt, hEl, hQ0⟩
  unfold Func.wp lean__elim_nested_inductive_result__find_aux_idx_body
  have h184 : (176#64 : BitVec 64) + 8#64 = 184#64 := rfl
  rw [h184] at hm
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => sz.toNat - i.toNat)
    (fun i => i.toNat ≤ sz.toNat ∧
      match (nms.drop i.toNat).findIdx? (· == tgt) with
      | some d => Q (true, BitVec.ofNat 64 (i.toNat + d), ()) m
      | none => Q (false, 0#64, ()) m)
    (fun _ => Eq m) emp
    (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, by
      simpa [lkNestedFindIdxPure] using hQ0⟩ (by rw [sep_emp]))
    fun _L i m1 ⟨hile, hQi⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hile hQi ⊢
  by_cases hilt : i.toNat < sz.toNat
  · have hult : i.ult sz = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_ltN hilt
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_ofNat i (by omega)
    have hsp := lkU64Array_split data ptrs i.toNat (by omega)
    have hmEl : (cell64 (st + 8#64) pool ⋆ cell64 (st + 176#64) data ⋆
        cell64 (st + 184#64) sz ⋆ cell64 (data + i * 8#64) (ptrs[i.toNat]'(by omega)) ⋆
        (lkU64Array data (ptrs.take i.toNat) ⋆
         lkU64Array (data + BitVec.ofNat 64 ((i.toNat + 1) * 8)) (ptrs.drop (i.toNat + 1)) ⋆
         R)) m := by rw [hm8]; rw [hsp] at hm; framecalc using hm
    have hNmI : lkNameMemAt NatAt m (nms[i.toNat]'(by omega)) (ptrs[i.toNat]'(by omega)) := by
      have h := hEl i.toNat hilt
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i.toNat < nms.length),
        List.getElem?_eq_getElem (by omega : i.toNat < ptrs.length)] using h
    rw [findIdx?_drop_step (· == tgt) nms i.toNat (by omega)] at hQi
    clear hm
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hNEq; dsimp only [vals, Arg.val, lkNameEqSpec]
      refine ⟨NatAt, nms[i.toNat]'(by omega), tgt, hC, hD, hNmI, hTgt, ?_⟩
      by_cases hmeq : (nms[i.toNat]'(by omega) == tgt) = true
      · rw [ite_eq_left hmeq]; rw [ite_eq_left hmeq] at hQi; dsimp only at hQi
        have hiBv : BitVec.ofNat 64 i.toNat = i := by apply BitVec.eq_of_toNat_eq; simp
        simp only [Nat.add_zero, hiBv] at hQi; clear ih; sym => fsteps
      · rw [ite_eq_right hmeq]; rw [ite_eq_right hmeq] at hQi
        have hNextQ : match (nms.drop (i + 1#64).toNat).findIdx? (· == tgt) with
            | some d => Q (true, BitVec.ofNat 64 ((i + 1#64).toNat + d), ()) m
            | none => Q (false, 0#64, ()) m := by
          rw [hi1]; cases hf : (nms.drop (i.toNat + 1)).findIdx? (· == tgt) with
          | none => rw [hf] at hQi; exact hQi
          | some d =>
            rw [hf] at hQi; dsimp only [Option.map] at hQi ⊢
            rwa [show i.toNat + 1 + d = i.toNat + (d + 1) by omega]
        have hgo := ih (i + 1#64) m (by rw [hi1]; omega) ⟨by rw [hi1]; omega, hNextQ⟩
          (by rw [sep_emp])
        clear ih; sym => fsteps
  · have hult : i.ult sz = false := by simp [BitVec.ult, hilt]
    rw [findIdx?_drop_eq_none_of_ge (· == tgt) nms i.toNat (by omega)] at hQi
    dsimp only at hQi; clear ih; sym => fsteps

theorem lean__elim_nested_inductive_result__find_aux_rec_idx_wp (Γ : Env)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkNestedFindVecIdxSpec 224#64 xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_result__find_aux_rec_idx.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__find_aux_rec_idx]; rintro ⟨rt, st, tgtPtr, ⟨⟩⟩ m Q X
    ⟨pool, data, sz, NatAt, ptrs, nms, tgt, R, hlp, hln, hfit, hm, hC, hD, hTgt, hEl, hQ0⟩
  unfold Func.wp lean__elim_nested_inductive_result__find_aux_rec_idx_body
  have h232 : (224#64 : BitVec 64) + 8#64 = 232#64 := rfl
  rw [h232] at hm
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => sz.toNat - i.toNat)
    (fun i => i.toNat ≤ sz.toNat ∧
      match (nms.drop i.toNat).findIdx? (· == tgt) with
      | some d => Q (true, BitVec.ofNat 64 (i.toNat + d), ()) m
      | none => Q (false, 0#64, ()) m)
    (fun _ => Eq m) emp
    (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, by
      simpa [lkNestedFindIdxPure] using hQ0⟩ (by rw [sep_emp]))
    fun _L i m1 ⟨hile, hQi⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hile hQi ⊢
  by_cases hilt : i.toNat < sz.toNat
  · have hult : i.ult sz = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_ltN hilt
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_ofNat i (by omega)
    have hsp := lkU64Array_split data ptrs i.toNat (by omega)
    have hmEl : (cell64 (st + 8#64) pool ⋆ cell64 (st + 224#64) data ⋆
        cell64 (st + 232#64) sz ⋆ cell64 (data + i * 8#64) (ptrs[i.toNat]'(by omega)) ⋆
        (lkU64Array data (ptrs.take i.toNat) ⋆
         lkU64Array (data + BitVec.ofNat 64 ((i.toNat + 1) * 8)) (ptrs.drop (i.toNat + 1)) ⋆
         R)) m := by rw [hm8]; rw [hsp] at hm; framecalc using hm
    have hNmI : lkNameMemAt NatAt m (nms[i.toNat]'(by omega)) (ptrs[i.toNat]'(by omega)) := by
      have h := hEl i.toNat hilt
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i.toNat < nms.length),
        List.getElem?_eq_getElem (by omega : i.toNat < ptrs.length)] using h
    rw [findIdx?_drop_step (· == tgt) nms i.toNat (by omega)] at hQi
    clear hm
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hNEq; dsimp only [vals, Arg.val, lkNameEqSpec]
      refine ⟨NatAt, nms[i.toNat]'(by omega), tgt, hC, hD, hNmI, hTgt, ?_⟩
      by_cases hmeq : (nms[i.toNat]'(by omega) == tgt) = true
      · rw [ite_eq_left hmeq]; rw [ite_eq_left hmeq] at hQi; dsimp only at hQi
        have hiBv : BitVec.ofNat 64 i.toNat = i := by apply BitVec.eq_of_toNat_eq; simp
        simp only [Nat.add_zero, hiBv] at hQi; clear ih; sym => fsteps
      · rw [ite_eq_right hmeq]; rw [ite_eq_right hmeq] at hQi
        have hNextQ : match (nms.drop (i + 1#64).toNat).findIdx? (· == tgt) with
            | some d => Q (true, BitVec.ofNat 64 ((i + 1#64).toNat + d), ()) m
            | none => Q (false, 0#64, ()) m := by
          rw [hi1]; cases hf : (nms.drop (i.toNat + 1)).findIdx? (· == tgt) with
          | none => rw [hf] at hQi; exact hQi
          | some d =>
            rw [hf] at hQi; dsimp only [Option.map] at hQi ⊢
            rwa [show i.toNat + 1 + d = i.toNat + (d + 1) by omega]
        have hgo := ih (i + 1#64) m (by rw [hi1]; omega) ⟨by rw [hi1]; omega, hNextQ⟩
          (by rw [sep_emp])
        clear ih; sym => fsteps
  · have hult : i.ult sz = false := by simp [BitVec.ult, hilt]
    rw [findIdx?_drop_eq_none_of_ge (· == tgt) nms i.toNat (by omega)] at hQi
    dsimp only at hQi; clear ih; sym => fsteps

/-- Traversal loop CPS contract for `lean::orig_all_names_list`. -/
@[expose] def lkOrigAllNamesLoop (rt v : BitVec 64) :
    Nat → BitVec 64 → Mem 64 → Post [.bool, i64, i32] → (Mem 64 → Prop) → Prop
  | 0, ts, m, _, Knext => (ts = 0#64 ∨ isTaggedScalar ts = true) ∧ Knext m
  | n + 1, ts, m, Q, Knext =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    lkCps lkListHeadSpec (ts, ()) (fun (it, ()) =>
    lkCps (lkFieldGetSpec 0) (it, ()) (fun (nm, ()) =>
    lkCps lkIndObjVecPushBorrowedSpec (rt, v, nm, ()) (fun (ok, ()) m1 =>
      if ok = 0#32 then
        lkCps lkIndObjVecDeleteSpec (rt, v, ()) (fun () m2 => Q (false, 0#64, 1#32, ()) m2) m1
      else
        lkCps lkListTailSpec (ts, ()) (fun (nxt, ()) m2 =>
          lkOrigAllNamesLoop rt v n nxt m2 Q Knext) m1))) m

/-- Exact WP contract for `lean::orig_all_names_list` (`InductiveNested.lean:1149`, with full
`IndVecBox` RAII cleanup on OOM and success paths). -/
@[expose] def lkOrigAllNamesListSpec : Spec [i64, i64] [.bool, i64, i32] :=
  fun (rt, origDecl, ()) m Q _ =>
    lkCps lkIndObjVecNewSpec (rt, ()) (fun (v, ()) m1 =>
      if v = 0#64 then Q (false, 0#64, 1#32, ()) m1
      else
        lkCps (lkFieldGetSpec 2) (origDecl, ()) (fun (ts, ()) m2 =>
          ∃ n : Nat, lkOrigAllNamesLoop rt v n ts m2 Q fun m3 =>
            ∃ (data sz : BitVec 64) (R : Mem 64 → Prop),
              (cell64 v data ⋆ cell64 (v + 8#64) sz ⋆ R) m3 ∧
              lkCps lkIndVecToListSpec (rt, data, sz, ()) (fun (lst, ()) m4 =>
                lkCps lkIndObjVecDeleteSpec (rt, v, ()) (fun () m5 =>
                  if lst = 0#64 then Q (false, 0#64, 1#32, ()) m5
                  else Q (true, lst, 0#32, ()) m5) m4) m3) m1) m

theorem lean__orig_all_names_list_wp (Γ : Env)
    (hNew : Γ.Has "lk_ind_objvec_new" lkIndObjVecNewSpec)
    (hTypes : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hPush : Γ.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec)
    (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hDel : Γ.Has "lk_ind_objvec_delete" lkIndObjVecDeleteSpec)
    (hToList : Γ.Has "lk_ind_vec_to_list" lkIndVecToListSpec) :
    ∀ xs m Q X, lkOrigAllNamesListSpec xs m Q X →
      Func.wp Γ lean__orig_all_names_list.body xs m Q X := by
  dsimp [lean__orig_all_names_list]; rintro ⟨rt, origDecl, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lean__orig_all_names_list_body; dsimp only [lkOrigAllNamesListSpec] at hspec
  sym => fsteps; ftactic =>
    refine wp_call_m hNew lkIndObjVecNewSpec_monoN hspec ?_; rintro ⟨v, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases hv : v = 0#64
    · rw [ite_eq_left hv] at h1; subst hv; sym => fsteps
    rw [ite_eq_right hv] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hTypes (lkFieldGetSpec_mono 2) h1 ?_; rintro ⟨ts0, ⟨⟩⟩ m2 ⟨n0, hLoop0⟩
      refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
        (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
        (fun s m3 => lkOrigAllNamesLoop rt v s.1 s.2 m3 Q fun m4 =>
          ∃ data sz R, (cell64 v data ⋆ cell64 (v + 8#64) sz ⋆ R) m4 ∧
            lkCps lkIndVecToListSpec (rt, data, sz, ()) (fun (lst, ()) m5 =>
              lkCps lkIndObjVecDeleteSpec (rt, v, ()) (fun () m6 =>
                if lst = 0#64 then Q (false, 0#64, 1#32, ()) m6
                else Q (true, lst, 0#32, ()) m6) m5) m4)
        emp (fun _L hL => hL (n0, ts0) m2 trivial (by simpa [sep_emp] using hLoop0))
        fun _L ⟨n, ts⟩ m3 _ hInv ih => ?_
      rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
      cases n with
      | zero =>
        rcases hInv with ⟨hNil, ⟨data, sz, R, hmV, hToL⟩⟩; clear ih
        rcases hNil with rfl | hsc
        · sym => fsteps; ftactic =>
            refine wp_call_m hToList lkIndVecToListSpec_monoN hToL ?_
            rintro ⟨lst, ⟨⟩⟩ m4 hDelS; dsimp only at hDelS
            by_cases hl0 : lst = 0#64
            · subst hl0; simp only [↓reduceIte] at hDelS; sym => fsteps; ftactic =>
                exact wp_call_m hDel lkIndObjVecDeleteSpec_mono hDelS fun () _ _ => by sym => fsteps
            · simp only [hl0, ↓reduceIte] at hDelS; sym => fsteps; ftactic =>
                exact wp_call_m hDel lkIndObjVecDeleteSpec_mono hDelS fun () _ _ => by sym => fsteps
        · have hand := bv64_and1_ne_of_scalarN hsc
          sym => fsteps; ftactic =>
            refine wp_call_m hToList lkIndVecToListSpec_monoN hToL ?_
            rintro ⟨lst, ⟨⟩⟩ m4 hDelS; dsimp only at hDelS
            by_cases hl0 : lst = 0#64
            · subst hl0; simp only [↓reduceIte] at hDelS; sym => fsteps; ftactic =>
                exact wp_call_m hDel lkIndObjVecDeleteSpec_mono hDelS fun () _ _ => by sym => fsteps
            · simp only [hl0, ↓reduceIte] at hDelS; sym => fsteps; ftactic =>
                exact wp_call_m hDel lkIndObjVecDeleteSpec_mono hDelS fun () _ _ => by sym => fsteps
      | succ k =>
        rcases hInv with ⟨htsNe, htsNs, hHdS⟩
        have hand0 := bv64_and1_eq_of_not_scalarN htsNs
        sym => fsteps; ftactic =>
          refine wp_call_m hHead lkListHeadSpec_monoN hHdS ?_; rintro ⟨it, ⟨⟩⟩ _ hNmS
          dsimp only at hNmS
          refine wp_call_m hItNm (lkFieldGetSpec_mono 0) hNmS ?_; rintro ⟨nm, ⟨⟩⟩ _ hPushS
          dsimp only at hPushS; sym => fsteps; ftactic =>
            refine wp_call_m hPush lkIndObjVecPushBorrowedSpec_monoN hPushS ?_
            rintro ⟨ok, ⟨⟩⟩ m4 h4; dsimp only at h4
            by_cases hok0 : ok = 0#32
            · rw [ite_eq_left hok0] at h4; subst hok0; clear ih; sym => fsteps; ftactic =>
                exact wp_call_m hDel lkIndObjVecDeleteSpec_mono h4 fun () _ _ => by sym => fsteps
            rw [ite_eq_right hok0] at h4; sym => fsteps; ftactic =>
              refine wp_call_m hTail lkListTailSpec_monoN h4 ?_; rintro ⟨nxt, ⟨⟩⟩ m5 hNext
              exact ih (k, nxt) m5 (Nat.lt_succ_self k) trivial (by rw [sep_emp]; exact hNext)

/-! ## 2. Closed `212`-Function `ModuleOk` Certificate (`lkIndNestedWpCertMod_moduleOk`) -/

@[expose] def lkIndNestedDeps_fns : List Fn :=
  [ lk_env_destroy, lk_decl_induct_lparams, lk_decl_induct_types ]

@[expose] def lkIndNestedDepsSpecs : List SpecEntry :=
  [ ⟨"lk_env_destroy", [i64, i64], [], lkEnvDestroySpec, false⟩
  , ⟨"lk_decl_induct_lparams", [i64], [i64], lkFieldGetSpec 0, false⟩
  , ⟨"lk_decl_induct_types", [i64], [i64], lkFieldGetSpec 2, false⟩ ]

@[expose] def lkIndNestedOwn_fns : List Fn :=
  [ lk_nested_state_destroy, lk_nested_env_delete
  , lean__elim_nested_inductive_result__find_aux_idx
  , lean__elim_nested_inductive_result__find_aux_rec_idx
  , lean__orig_all_names_list ]

@[expose] def lkIndNestedOwnSpecs : List SpecEntry :=
  [ ⟨"lk_nested_state_destroy", [i64, i32], [], lkNestedStateDestroySpec, false⟩
  , ⟨"lk_nested_env_delete", [i64, i64], [], lkNestedEnvDeleteSpec, false⟩
  , ⟨"lean__elim_nested_inductive_result__find_aux_idx", [i64, i64, i64], [.bool, i64],
      lkNestedFindVecIdxSpec 176#64, false⟩
  , ⟨"lean__elim_nested_inductive_result__find_aux_rec_idx", [i64, i64, i64], [.bool, i64],
      lkNestedFindVecIdxSpec 224#64, false⟩
  , ⟨"lean__orig_all_names_list", [i64, i64], [.bool, i64, i32],
      lkOrigAllNamesListSpec, false⟩ ]

@[expose] def lkIndNestedWpCertSpecs : List SpecEntry :=
  lkIndWp4CertSpecs ++ lkIndNestedDepsSpecs ++ lkIndNestedOwnSpecs

/-- Closed acyclic `212`-fn module (`204` `lkIndWp4CertMod` + `3` deps + `5` `InductiveNested`). -/
@[expose] def lkIndNestedWpCertMod : LeanQbe.T.Module :=
  { fns := lkIndWp4CertMod.fns ++ lkIndNestedDeps_fns ++ lkIndNestedOwn_fns
    externs := []
    exits := [] }

abbrev lkIndNestedWpCertEnv : Env :=
  Env.ofTable lkIndNestedWpCertSpecs

end

private theorem sat_splitN {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_memN {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs} (hm : ⟨nm, as, bs, S, false⟩ ∈ tbl) :
    Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hm rfl

private theorem tableImpl_appN {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length) (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil => cases ss1 with | nil => exact h2 | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with | nil => simp at hlen | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_appN {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with | nil => exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

local macro "imemN" tbl:ident : tactic =>
  `(tactic| dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

theorem lkIndNestedWpCertMod_checkAcyclicTrie :
    lkIndNestedWpCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkIndNestedWpCertSpecs_sigs :
    lkIndNestedWpCertSpecs.map SpecEntry.sig = lkIndNestedWpCertMod.fns.map Fn.sig := by
  simp only [lkIndNestedWpCertSpecs, lkIndNestedWpCertMod, List.map_append]
  rw [lkIndWp4CertSpecs_sigs]; rfl

theorem lkIndNestedWpSegCert : SegCert [] lkIndNestedWpCertMod.fns lkIndNestedWpCertSpecs := by
  intro Γ _ hAll
  obtain ⟨hND, hNOwn⟩ := sat_splitN hAll
  obtain ⟨hWp4, hNDeps⟩ := sat_splitN hND
  obtain ⟨hWp3, hOwn4⟩ := sat_splitN hWp4
  obtain ⟨hCD, hOwn3⟩ := sat_splitN hWp3
  obtain ⟨hIndC, hDeps3⟩ := sat_splitN hCD
  obtain ⟨hCore, hIC⟩ := sat_splitN hIndC
  have hMh : Γ.Sat multiHeapSpecs := fun e he => hCore e (by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ he))))
  have hObj : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs → Γ.Has nm S := fun hm =>
    has_memN hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hm))))
  have hNL : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreNameLevelSpecs → Γ.Has nm S := fun hm =>
    has_memN hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  have hSU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreStrUpdatersSpecs → Γ.Has nm S := fun hm =>
    has_memN hCore (by dsimp only [lkCoreCertSpecs]; exact List.mem_append_right _ hm)
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
    has_memN hMh (by
      dsimp only [multiHeapSpecs]; exact List.mem_append_right _ (by imemN mheapSpecs))
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec := hObj (by imemN lkCoreLeanObjSpecs)
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hObj (by imemN lkCoreLeanObjSpecs)
  have hHead : Γ.Has "lk_list_head" lkListHeadSpec := hNL (by imemN lkCoreNameLevelSpecs)
  have hTail : Γ.Has "lk_list_tail" lkListTailSpec := hNL (by imemN lkCoreNameLevelSpecs)
  have hNEq : Γ.Has "lk_name_eq" lkNameEqSpec := hSU (by imemN lkCoreStrUpdatersSpecs)
  have hOvNew : Γ.Has "lk_ind_objvec_new" lkIndObjVecNewSpec :=
    has_memN hIC (by imemN lkIndCoreOwnSpecs)
  have hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0) :=
    has_memN hDeps3 (by imemN lkIndWpDepsSpecs)
  have hLctxDest : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec :=
    has_memN hDeps3 (by imemN lkIndWpDepsSpecs)
  have hNgenDest : Γ.Has "lk_ngen_destroy" lkNgenDestroySpec :=
    has_memN hDeps3 (by imemN lkIndWpDepsSpecs)
  have hOvDest : Γ.Has "lk_ind_objvec_destroy" lkIndObjVecDestroySpec :=
    has_memN hOwn3 (by imemN lkIndWpOwnSpecs)
  have hPushB : Γ.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec :=
    has_memN hOwn3 (by imemN lkIndWpOwnSpecs)
  have hToList : Γ.Has "lk_ind_vec_to_list" lkIndVecToListSpec :=
    has_memN hOwn3 (by imemN lkIndWpOwnSpecs)
  have hEraseVec : Γ.Has "lk_env_erase_vec" lkEnvEraseVecSpec :=
    has_memN hOwn4 (by imemN lkIndWp4OwnSpecs)
  have hOvDel : Γ.Has "lk_ind_objvec_delete" lkIndObjVecDeleteSpec :=
    has_memN hOwn4 (by imemN lkIndWp4OwnSpecs)
  have hEnvDest : Γ.Has "lk_env_destroy" lkEnvDestroySpec :=
    has_memN hNDeps (by imemN lkIndNestedDepsSpecs)
  have hDeclTypes : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2) :=
    has_memN hNDeps (by imemN lkIndNestedDepsSpecs)
  have hDepsImpl : TableImpl Γ lkIndNestedDeps_fns lkIndNestedDepsSpecs := by
    simp only [TableImpl, lkIndNestedDeps_fns, lkIndNestedDepsSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_env_destroy_wp Γ hDec hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_decl_induct_lparams_wp Γ hGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_decl_induct_types_wp Γ hGet⟩, trivial⟩
  have hOwnImpl : TableImpl Γ lkIndNestedOwn_fns lkIndNestedOwnSpecs := by
    simp only [TableImpl, lkIndNestedOwn_fns, lkIndNestedOwnSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_nested_state_destroy_wp Γ hEraseVec hOvDest hDec hLctxDest
        hNgenDest hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_nested_env_delete_wp Γ hEnvDest hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lean__elim_nested_inductive_result__find_aux_idx_wp Γ hNEq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lean__elim_nested_inductive_result__find_aux_rec_idx_wp Γ hNEq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lean__orig_all_names_list_wp Γ hOvNew hDeclTypes hHead hItNm hPushB
        hTail hOvDel hToList⟩, trivial⟩
  have hlen4 : lkIndWp4CertMod.fns.length = lkIndWp4CertSpecs.length := by
    have h := congrArg List.length lkIndWp4CertSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  exact tableImpl_appN (by simp [hlen4, lkIndNestedDeps_fns, lkIndNestedDepsSpecs])
    (tableImpl_appN hlen4 (lkIndWp4SegCert Γ (Env.Sat.nil Γ) hWp4) hDepsImpl) hOwnImpl

theorem lkIndNestedWpCertMod_allFns_wf : AllFns Fn.Wf lkIndNestedWpCertMod.fns := by
  have hDepWf : AllFns Fn.Wf lkIndNestedDeps_fns := by
    simp only [AllFns, lkIndNestedDeps_fns]
    exact ⟨lk_env_destroy_wf, lk_decl_induct_lparams_wf, lk_decl_induct_types_wf, trivial⟩
  have hOwnWf : AllFns Fn.Wf lkIndNestedOwn_fns := by
    simp only [AllFns, lkIndNestedOwn_fns]
    exact ⟨lk_nested_state_destroy_wf, lk_nested_env_delete_wf,
      lean__elim_nested_inductive_result__find_aux_idx_wf,
      lean__elim_nested_inductive_result__find_aux_rec_idx_wf,
      lean__orig_all_names_list_wf, trivial⟩
  exact allFns_appN (allFns_appN lkIndWp4CertMod_allFns_wf hDepWf) hOwnWf

/-- **Closed `212`-fn whole-module `ModuleOk` proof for `lkIndNestedWpCertMod` (`<= std3`)!** -/
theorem lkIndNestedWpCertMod_moduleOk : ModuleOk lkIndNestedWpCertEnv lkIndNestedWpCertMod :=
  ModuleOk.ofCanonicalTrie lkIndNestedWpCertMod_checkAcyclicTrie lkIndNestedWpCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkIndNestedWpCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkIndNestedWpSegCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for `lkIndNestedWpCertMod` (`212` acyclic functions). -/
@[expose] def lkIndNestedWpCertUnit : QbeUnit :=
  ⟨lkIndNestedWpCertMod, lkIndNestedWpCertEnv, lkIndNestedWpCertMod_moduleOk⟩

theorem lkIndNestedWpCertMod_fns_length : lkIndNestedWpCertMod.fns.length = 212 := by
  simp only [lkIndNestedWpCertMod, lkIndNestedDeps_fns, lkIndNestedOwn_fns, List.length_append,
    lkIndWp4CertMod_fns_length, List.length_cons, List.length_nil]

/-! ## 3. `Func.wpRoInd` Indirect-Call TC Bridge (`check_aux2nested_params`, `P0-B14`) -/

/-- `wpRoInd` record-state loop combinator (strong induction on `μ : α → Nat`). -/
theorem wpRoInd_while_record_memN {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ st ml, Inv st ml → J (proj st) ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64), Inv st ml →
      (∀ st' ml', μ st' < μ st → Inv st' ml' → J (proj st') ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  cases hcons : bodies (J, ()) with
  | cons b bs =>
    have hc' : ∀ xs ml, wpRoInd ro Γ Ψ Q X (b xs) ml → J xs ml := by rw [hcons] at hc; exact hc.1
    have hP : ∀ n st ml, μ st = n → Inv st ml → J (proj st) ml := by
      intro n; induction n using Nat.strongRecOn with
      | _ n ih =>
        intro st ml hμ hi; refine hc' (proj st) ml ?_
        have hb := hbody J st ml hi fun st' ml' hlt hi' => ih (μ st') (hμ ▸ hlt) st' ml' rfl hi'
        simpa only [hcons, Blocks.get] using hb
    exact hentry J fun st ml hi => hP (μ st) st ml rfl hi

/-- Per-element `wpRoInd` indirect-call check chain for `check_aux2nested_params` (`P0-B14`). -/
@[expose] def lkCheckAux2NestedChain (Ψ : CodeSpecEnv)
    (rt st ops chkFn tcCtx env lps neData neSz : BitVec 64) (safety : BitVec 32)
    (Keep : Mem 64 → Prop) : List (BitVec 64) → Mem 64 → Post [.bool, i32] → Prop
  | [], m, Q => Keep m ∧ Q (true, 0#32, ()) m
  | e :: rest, m, Q =>
    Keep m ∧
    Ψ chkFn [i64, i64, i64, i32, i64, i64] [i64]
      (tcCtx, env, st + 48#64, safety, e, lps, ()) m
      (fun (chk, ()) m1 =>
        if chk = 0#64 then Q (false, 14#32, ()) m1
        else lkCps lkDecCoreSpec (rt, chk, ())
          (fun _ m2 => lkCheckAux2NestedChain Ψ rt st ops chkFn tcCtx env lps neData neSz
            safety Keep rest m2 Q) m1)
      (fun _ _ _ _ => False)

/-- Exact `Func.wpRoInd` contract for `elim_nested_inductive_result::check_aux2nested_params`
(`inductive.cpp:1308-1313`, `P0-B14`). -/
@[expose] def lkCheckAux2NestedParamsSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, st, origDecl, ()) m Q _ =>
    lkCps (lkFieldGetSpec 0) (origDecl, ()) (fun (lps, ()) m1 =>
      ∃ (ops chkFn tcCtx env neData neSz : BitVec 64) (safety : BitVec 32)
        (exprs : List (BitVec 64)),
        exprs.length = neSz.toNat ∧ neSz.toNat * 8 < 2 ^ 64 ∧
        lkCheckAux2NestedChain Ψ rt st ops chkFn tcCtx env lps neData neSz safety
          (fun m' => ∃ R, (cell64 (st + 16#64) env ⋆ cell64 (st + 24#64) ops ⋆
            cell64 (ops + 16#64) chkFn ⋆ cell64 (ops + 48#64) tcCtx ⋆
            cell (t := i32) (st + 92#64) safety ⋆ cell64 (st + 152#64) neData ⋆
            cell64 (st + 160#64) neSz ⋆ lkU64Array neData exprs ⋆ R) m')
          exprs m1 Q) m

theorem lean__elim_nested_inductive_result__check_aux2nested_params_wp (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv)
    (hLps : Γ.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0))
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkCheckAux2NestedParamsSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__elim_nested_inductive_result__check_aux2nested_params.body
        xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__check_aux2nested_params]
  rintro ⟨rt, st, origDecl, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd lean__elim_nested_inductive_result__check_aux2nested_params_body
  dsimp only [lkCheckAux2NestedParamsSpec] at hspec
  refine wpRoInd_call_m4 hLps (lkFieldGetSpec_mono 0) hspec ?_
  rintro ⟨lps, ⟨⟩⟩ m1 ⟨ops, chkFn, tcCtx, env, neData, neSz, safety, exprs, hlen, hfit, hCh0⟩
  let Keep : Mem 64 → Prop := fun m' =>
    ∃ R, (cell64 (st + 16#64) env ⋆ cell64 (st + 24#64) ops ⋆
      cell64 (ops + 16#64) chkFn ⋆ cell64 (ops + 48#64) tcCtx ⋆
      cell (t := i32) (st + 92#64) safety ⋆ cell64 (st + 152#64) neData ⋆
      cell64 (st + 160#64) neSz ⋆ lkU64Array neData exprs ⋆ R) m'
  refine wpRoInd_while_record_memN (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => neSz.toNat - i.toNat)
    (fun i m2 => i.toNat ≤ neSz.toNat ∧
      lkCheckAux2NestedChain Ψ rt st ops chkFn tcCtx env lps neData neSz safety Keep
        (exprs.drop i.toNat) m2 Q)
    (fun _L hL => hL 0#64 m1 ⟨Nat.zero_le _, by simpa [Keep] using hCh0⟩)
    fun _L i m2 ⟨hile, hInv⟩ ih => ?_
  dsimp only [Blocks.get] at hile hInv ⊢
  by_cases hilt : i.toNat < neSz.toNat
  · have hult : i.ult neSz = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_ltN hilt
    have hdp : exprs.drop i.toNat = (exprs[i.toNat]'(by omega)) :: exprs.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdp] at hInv; unfold lkCheckAux2NestedChain at hInv
    rcases hInv with ⟨⟨Rk, hmK⟩, hIndCall⟩
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_ofNat i (by omega)
    have hsp := lkU64Array_split neData exprs i.toNat (by omega)
    have hmEl : (cell64 (st + 16#64) env ⋆ cell64 (st + 24#64) ops ⋆
        cell64 (ops + 16#64) chkFn ⋆ cell64 (ops + 48#64) tcCtx ⋆
        cell (t := i32) (st + 92#64) safety ⋆ cell64 (st + 152#64) neData ⋆
        cell64 (st + 160#64) neSz ⋆ cell64 (neData + i * 8#64) (exprs[i.toNat]'(by omega)) ⋆
        (lkU64Array neData (exprs.take i.toNat) ⋆
         lkU64Array (neData + BitVec.ofNat 64 ((i.toNat + 1) * 8)) (exprs.drop (i.toNat + 1)) ⋆
         Rk)) m2 := by rw [hm8]; rw [hsp] at hmK; framecalc using hmK
    clear hmK
    sym => fsteps; ftactic =>
      refine wpRoInd_callInd4 hIndCall ?_; rintro ⟨chk, ⟨⟩⟩ m3 h3; dsimp only at h3
      by_cases hc0 : chk = 0#64
      · rw [ite_eq_left hc0] at h3; subst hc0; clear ih; sym => fsteps
      rw [ite_eq_right hc0] at h3; sym => fsteps; ftactic =>
        refine wpRoInd_call_m4 hDec lkDecCoreSpec_mono h3 fun _ m4 hNext => ?_
        have hgo := ih (i + 1#64) m4 (by rw [hi1]; omega)
          ⟨by rw [hi1]; omega, by rw [hi1]; exact hNext⟩
        clear ih; sym => fsteps
  · have hult : i.ult neSz = false := by simp [BitVec.ult, hilt]
    have hdnil : exprs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdnil] at hInv; unfold lkCheckAux2NestedChain at hInv
    rcases hInv with ⟨⟨Rk, hmK⟩, hQ0⟩; clear ih; sym => fsteps

/-! ## 4. Additional Substantive `InductiveNested` `c0++1` Methods (`7` Functions) -/

private theorem bv64_mul32_ofNatN (i : BitVec 64) (hi : i.toNat * 32 < 2 ^ 64) :
    i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

private theorem lkEnvSlots_splitN (base : BitVec 64) (xs : List LkEnvSlot) (i : Nat)
    (hi : i < xs.length) :
    lkEnvSlots base xs =
      ((xs[i]'hi).atPtr (base + BitVec.ofNat 64 (i * 32)) ⋆
       lkEnvSlots base (xs.take i) ⋆
       lkEnvSlots (base + BitVec.ofNat 64 ((i + 1) * 32)) (xs.drop (i + 1))) := by
  have happ : ∀ (b : BitVec 64) (a c : List LkEnvSlot),
      lkEnvSlots b (a ++ c) =
        (lkEnvSlots b a ⋆ lkEnvSlots (b + BitVec.ofNat 64 (a.length * 32)) c) := by
    intro b a; induction a generalizing b with
    | nil => intro c; simp [lkEnvSlots, emp_sep]
    | cons x xs' ih =>
      intro c; simp only [List.cons_append, lkEnvSlots, List.length_cons]
      rw [ih (b + 32#64) c, BitVec.add_assoc,
        show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, show 32 + xs'.length * 32 = (xs'.length + 1) * 32 by omega]; ac_rfl
  have heq : xs = xs.take i ++ ((xs[i]'hi) :: xs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi] at h1; exact h1
  conv => lhs; rw [heq]
  rw [happ, List.length_take_of_le (by omega)]; simp only [lkEnvSlots]
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
    ← BitVec.ofNat_add, show i * 32 + 32 = (i + 1) * 32 by omega]; ac_rfl

private theorem lkEnvInitSpec_monoN : SpecMono lkEnvInitSpec :=
  fun _ _ _ _ _ _ ⟨v0, u0, g0, R, hm, hq⟩ hi =>
    ⟨v0, u0, g0, R, hm, fun m' hm' => hi _ _ (hq m' hm')⟩

private theorem lkNestedFindVecIdxSpec_monoN (off : BitVec 64) :
    SpecMono (lkNestedFindVecIdxSpec off) := by
  rintro ⟨rt, st, tgtPtr, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨pool, data, sz, NatAt, ptrs, nms, tgt, R, h1, h2, h3, hm, hC, hD, hT, hE, hq⟩ hi
  refine ⟨pool, data, sz, NatAt, ptrs, nms, tgt, R, h1, h2, h3, hm, hC, hD, hT, hE, ?_⟩
  cases h : lkNestedFindIdxPure nms tgt <;> rw [h] at hq <;> exact hi _ _ hq

private theorem lkCinfoIsKindSpec_monoN (k : BitVec 32) : SpecMono (lkCinfoIsKindSpec k) := by
  rintro ⟨ci, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at h ⊢
  exact lkObjTagSpec_mono (ci, ()) m _ _ _ _ h fun ⟨t, ⟨⟩⟩ m' hq => hi _ _ hq

/-- Slot-replay loop CPS contract for `lk_env_clone_for_nested` (`P1-16`). -/
@[expose] def lkEnvCloneReplayChain (S_add : Spec [i64, i64, i64, i64] [i32])
    (rt pool dst : BitVec 64) (Keep : Mem 64 → Prop) :
    List LkEnvSlot → Mem 64 → Post [i64] → (Mem 64 → Prop) → Prop
  | [], m, _, K => Keep m ∧ K m
  | s :: rest, m, Q, K =>
    Keep m ∧
    if (s.state &&& 3#64) = 1#64 then
      lkCps S_add (rt, pool, dst, s.cinfo, ()) (fun (rc, ()) m1 =>
        if rc ≠ 0#32 then
          lkCps lkEnvDestroySpec (rt, dst, ())
            (fun () => lkCps c0MheapFreeSpec (rt, dst, ()) (fun () m2 => Q (0#64, ()) m2)) m1
        else lkEnvCloneReplayChain S_add rt pool dst Keep rest m1 Q K) m
    else lkEnvCloneReplayChain S_add rt pool dst Keep rest m Q K

/-- Exact WP contract for `lk_env_clone_for_nested(rt, pool, src)` (`InductiveNested.lean:403`,
verifying `P1-16`: `upstream_env`/`upstream_gen` copied AFTER slot replay). -/
@[expose] def lkEnvCloneForNestedSpec (S_add : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64] [i64] :=
  fun (rt, pool, src, ()) m Q _ =>
    lkCps c0MheapMallocSpec (rt, 64#64, ()) (fun (dst, ()) m1 =>
      if dst = 0#64 then Q (0#64, ()) m1
      else
        ∃ (srcTl srcQi : BitVec 32) (R1 : Mem 64 → Prop),
          (cell (t := i32) (src + 36#64) srcTl ⋆ R1) m1 ∧
          lkCps lkEnvInitSpec (dst, srcTl, ()) (fun () m2 =>
            ∃ (oldQi : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (src + 32#64) srcQi ⋆ cell (t := i32) (dst + 32#64) oldQi ⋆ R2) m2 ∧
              ∀ m3,
                (cell (t := i32) (src + 32#64) srcQi ⋆
                 cell (t := i32) (dst + 32#64) (srcQi &&& 1#32) ⋆ R2) m3 →
                let afterReplay (m4 : Mem 64) : Prop :=
                  ∃ (upEnv upGen oldUpE oldUpG : BitVec 64) (R4 : Mem 64 → Prop),
                    (cell64 (src + 48#64) upEnv ⋆ cell64 (src + 56#64) upGen ⋆
                     cell64 (dst + 48#64) oldUpE ⋆ cell64 (dst + 56#64) oldUpG ⋆ R4) m4 ∧
                    ∀ m5,
                      (cell64 (src + 48#64) upEnv ⋆ cell64 (src + 56#64) upGen ⋆
                       cell64 (dst + 48#64) upEnv ⋆ cell64 (dst + 56#64) upGen ⋆ R4) m5 →
                      Q (dst, ()) m5
                ∃ (es cap : BitVec 64),
                  if cap = 0#64 ∨ es = 0#64 then
                    (∃ R3, (cell64 src es ⋆ cell64 (src + 8#64) cap ⋆ R3) m3) ∧ afterReplay m3
                  else
                    ∃ (slots : List LkEnvSlot),
                      slots.length = cap.toNat ∧ cap.toNat * 32 < 2 ^ 64 ∧
                      lkEnvCloneReplayChain S_add rt pool dst
                        (fun m' => ∃ Rk, (cell64 src es ⋆ cell64 (src + 8#64) cap ⋆
                          lkEnvSlots es slots ⋆ Rk) m')
                        slots m3 Q afterReplay) m1) m

theorem lk_env_clone_for_nested_wp (Γ : Env)
    (S_add : Spec [i64, i64, i64, i64] [i32]) (hAddM : SpecMono S_add)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hInit : Γ.Has "lk_env_init" lkEnvInitSpec)
    (hAdd : Γ.Has "lk_env_add_const" S_add)
    (hDest : Γ.Has "lk_env_destroy" lkEnvDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkEnvCloneForNestedSpec S_add xs m Q X →
      Func.wp Γ lk_env_clone_for_nested.body xs m Q X := by
  dsimp [lk_env_clone_for_nested]; rintro ⟨rt, pool, src, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_clone_for_nested_body; dsimp only [lkEnvCloneForNestedSpec] at hspec
  refine wp_call_m hMalloc c0MheapMallocSpec_mono hspec ?_; rintro ⟨dst, ⟨⟩⟩ m1 h1; dsimp only at h1
  by_cases hd0 : dst = 0#64
  · rw [ite_eq_left hd0] at h1; subst hd0; sym => fsteps
  rw [ite_eq_right hd0] at h1; rcases h1 with ⟨srcTl, srcQi, R1, hm1, hInitS⟩
  sym => fsteps_nogrp; ftactic =>
    clear hm1
    refine wp_call_m hInit lkEnvInitSpec_monoN hInitS fun () m2 ⟨oldQi, R2, hm2, hAfterQi⟩ => ?_
    sym => fsteps_nogrp; ftactic =>
      rename_i m3 hm3
      rcases hAfterQi m3 (by framecalc using hm3) with ⟨es, cap, hBr⟩
      let afterReplay (m4 : Mem 64) : Prop :=
        ∃ upEnv upGen oldUpE oldUpG R4,
          (cell64 (src + 48#64) upEnv ⋆ cell64 (src + 56#64) upGen ⋆
           cell64 (dst + 48#64) oldUpE ⋆ cell64 (dst + 56#64) oldUpG ⋆ R4) m4 ∧
          ∀ m5,
            (cell64 (src + 48#64) upEnv ⋆ cell64 (src + 56#64) upGen ⋆
             cell64 (dst + 48#64) upEnv ⋆ cell64 (dst + 56#64) upGen ⋆ R4) m5 → Q (dst, ()) m5
      refine wp_join_state0 (α := Unit) (fun _ m4 => afterReplay m4)
        (fun _J _ m4 ⟨upE, upG, oldE, oldG, R4, hm4, hQ4⟩ => by
          sym => fsteps; tactic => rename_i hm5; framecalc using hm5)
        (fun J hJ => ?_)
      by_cases hcz : cap = 0#64 ∨ es = 0#64
      · rw [ite_eq_left hcz] at hBr; rcases hBr with ⟨⟨R3, hm3'⟩, hAR⟩
        have hJ' : J () m3 := hJ () m3 hAR; clear hJ hm3
        rcases hcz with rfl | rfl
        · sym => fsteps
        · by_cases hc : cap = 0#64; · subst hc; sym => fsteps
          sym => fsteps
      rw [ite_eq_right hcz] at hBr
      have hcapNe : cap ≠ 0#64 := fun h => hcz (Or.inl h)
      have hesNe : es ≠ 0#64 := fun h => hcz (Or.inr h)
      rcases hBr with ⟨slots, hslen, hsfit, hRep0⟩
      let Keep : Mem 64 → Prop := fun m' =>
        ∃ Rk, (cell64 src es ⋆ cell64 (src + 8#64) cap ⋆ lkEnvSlots es slots ⋆ Rk) m'
      have hK0 : Keep m3 := by cases slots <;> exact hRep0.1
      rcases hK0 with ⟨RK0, hmK0⟩; clear hm3
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => cap.toNat - i.toNat) (fun i => i.toNat ≤ cap.toNat)
          (fun i m4 => lkEnvCloneReplayChain S_add rt pool dst Keep (slots.drop i.toNat) m4 Q
            afterReplay)
          emp (fun _L hL => hL 0#64 m3 (Nat.zero_le _) (by simpa [sep_emp, Keep] using hRep0))
          fun _L i m4 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 := bv64_add1_ltN hilt
          have hdp : slots.drop i.toNat = (slots[i.toNat]'(by omega)) :: slots.drop (i.toNat + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hdp] at hInv; unfold lkEnvCloneReplayChain at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := bv64_mul32_ofNatN i (by omega)
          have hsp := lkEnvSlots_splitN es slots i.toNat (by omega)
          let sl := slots[i.toNat]'(by omega)
          have hmSl : (cell64 src es ⋆ cell64 (src + 8#64) cap ⋆
              cell64 (es + i * 32#64 + 16#64) sl.cinfo ⋆
              cell64 (es + i * 32#64 + 24#64) sl.state ⋆
              (cell64 (es + BitVec.ofNat 64 (i.toNat * 32)) sl.name ⋆
               cell64 (es + BitVec.ofNat 64 (i.toNat * 32) + 8#64) sl.hash ⋆
               lkEnvSlots es (slots.take i.toNat) ⋆
               lkEnvSlots (es + BitVec.ofNat 64 ((i.toNat + 1) * 32)) (slots.drop (i.toNat + 1)) ⋆
               Rk)) m4 := by
            rw [hm32]; rw [hsp] at hmK; unfold LkEnvSlot.atPtr at hmK; framecalc using hmK
          clear hmK hmK0
          by_cases hst1 : (sl.state &&& 3#64) = 1#64
          · rw [ite_eq_left hst1] at hStep; sym => fsteps; ftactic =>
              refine wp_call_m hAdd hAddM hStep ?_; rintro ⟨rc, ⟨⟩⟩ m5 h5; dsimp only at h5
              by_cases hrc : rc ≠ 0#32
              · rw [ite_eq_left hrc] at h5; clear ih hJ; sym => fsteps; ftactic =>
                  refine wp_call_m hDest lkEnvDestroySpec_monoN h5 fun () _ hF => ?_
                  exact wp_call_m hFree c0MheapFreeSpec_mono hF fun () _ _ => by sym => fsteps
              rw [ite_eq_right hrc] at h5; have hrc0 : rc = 0#32 := Decidable.of_not_not hrc
              subst hrc0
              have hgo := ih (i + 1#64) m5 (by rw [hi1]; omega) (by rw [hi1]; omega)
                (by rw [sep_emp, hi1]; exact h5)
              clear ih; sym => fsteps
          · rw [ite_eq_right hst1] at hStep
            have hgo := ih (i + 1#64) m4 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hStep)
            clear ih hJ; sym => fsteps
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          have hdnil : slots.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdnil] at hInv; unfold lkEnvCloneReplayChain at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hAR⟩
          have hJ' : J () m4 := hJ () m4 hAR; clear ih hJ hmK0; sym => fsteps

/-- Exact WP contract for `elim_nested_inductive_fn::replace_params`
(`InductiveNested.lean:460`, with full `expr abs` RAII `lk_dec` cleanup). -/
@[expose] def lkNestedReplaceParamsSpec
    (S_abs : Spec [i64, i64, i64, i64, i64] [i64])
    (S_inst : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64] [.bool, i64, i32] :=
  fun (rt, st, e, asVec, ()) m Q _ =>
    ∃ (pool asData asSz : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (st + 8#64) pool ⋆ cell64 asVec asData ⋆ cell64 (asVec + 8#64) asSz ⋆ R0) m ∧
      lkCps S_abs (rt, pool, e, asSz, asData, ()) (fun (abs, ()) m1 =>
        if abs = 0#64 then Q (false, 0#64, 1#32, ()) m1
        else
          ∃ (pData pSz : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (st + 128#64) pData ⋆ cell64 (st + 136#64) pSz ⋆ R1) m1 ∧
            lkCps S_inst (rt, abs, pSz, pData, ()) (fun (res, ()) m2 =>
              lkCps lkDecCoreSpec (rt, abs, ()) (fun _ m3 =>
                if res = 0#64 then Q (false, 0#64, 1#32, ()) m3
                else Q (true, res, 0#32, ()) m3) m2) m1) m

theorem lean__elim_nested_inductive_fn__replace_params_wp (Γ : Env)
    (S_abs : Spec [i64, i64, i64, i64, i64] [i64]) (hAbsM : SpecMono S_abs)
    (S_inst : Spec [i64, i64, i64, i64] [i64]) (hInstM : SpecMono S_inst)
    (hAbs : Γ.Has "lk_expr_abstract" S_abs)
    (hInst : Γ.Has "lk_expr_instantiate_rev" S_inst)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkNestedReplaceParamsSpec S_abs S_inst xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_fn__replace_params.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_fn__replace_params]; rintro ⟨rt, st, e, asVec, ⟨⟩⟩ m Q X
    ⟨pool, asD, asSz, R0, hm0, hAbsS⟩
  unfold Func.wp lean__elim_nested_inductive_fn__replace_params_body
  sym => fsteps; ftactic =>
    clear hm0
    refine wp_call_m hAbs hAbsM hAbsS ?_; rintro ⟨abs, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases ha0 : abs = 0#64
    · rw [ite_eq_left ha0] at h1; subst ha0; sym => fsteps
    rw [ite_eq_right ha0] at h1; rcases h1 with ⟨pD, pSz, R1, hm1, hInstS⟩
    sym => fsteps; ftactic =>
      clear hm1
      refine wp_call_m hInst hInstM hInstS ?_; rintro ⟨res, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hr0 : res = 0#64
      · subst hr0; simp only [↓reduceIte] at h2; sym => fsteps; ftactic =>
          exact wp_call_m hDec lkDecCoreSpec_mono h2 fun _ _ _ => by sym => fsteps
      · simp only [hr0, ↓reduceIte] at h2; sym => fsteps; ftactic =>
          exact wp_call_m hDec lkDecCoreSpec_mono h2 fun _ _ _ => by sym => fsteps

/-- Pi-peeling loop CPS contract for `elim_nested_inductive_fn::instantiate_pi_params`. -/
@[expose] def lkInstPiParamsLoop (S_inst : Spec [i64, i64, i64, i64] [i64])
    (rt nparams args : BitVec 64) : Nat → BitVec 64 → Mem 64 → Post [.bool, i64, i32] → Prop
  | 0, cur, m, Q =>
    lkCps S_inst (rt, cur, nparams, args, ()) (fun (res, ()) m1 =>
      if res = 0#64 then Q (false, 0#64, 1#32, ()) m1 else Q (true, res, 0#32, ()) m1) m
  | rem + 1, cur, m, Q =>
    lkCps lkObjTagSpec (cur, ()) (fun (tag, ()) m1 =>
      if tag ≠ 7#32 then Q (false, 0#64, 2#32, ()) m1
      else lkCps lkCtorGetSpec (cur, 2#32, ()) (fun (bd, ()) m2 =>
        lkInstPiParamsLoop S_inst rt nparams args rem bd m2 Q) m1) m

/-- Exact WP contract for `elim_nested_inductive_fn::instantiate_pi_params`
(`InductiveNested.lean:533`). -/
@[expose] def lkNestedInstPiParamsSpec (S_inst : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64, i64] [.bool, i64, i32] :=
  fun (rt, _st, e, nparams, args, ()) m Q _ =>
    lkInstPiParamsLoop S_inst rt nparams args nparams.toNat e m Q

theorem lean__elim_nested_inductive_fn__instantiate_pi_params_wp (Γ : Env)
    (S_inst : Spec [i64, i64, i64, i64] [i64]) (hInstM : SpecMono S_inst)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : Γ.Has "lk_expr_instantiate_rev" S_inst) :
    ∀ xs m Q X, lkNestedInstPiParamsSpec S_inst xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_fn__instantiate_pi_params.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_fn__instantiate_pi_params]
  rintro ⟨rt, st, e, nparams, args, ⟨⟩⟩ m Q X h0
  unfold Func.wp lean__elim_nested_inductive_fn__instantiate_pi_params_body
  dsimp only [lkNestedInstPiParamsSpec] at h0
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun s => (s.1, s.2, ())) (fun s => nparams.toNat - s.2.toNat)
    (fun s => s.2.toNat ≤ nparams.toNat)
    (fun s m1 => lkInstPiParamsLoop S_inst rt nparams args (nparams.toNat - s.2.toNat) s.1 m1 Q)
    emp (fun _L hL => hL (e, 0#64) m (Nat.zero_le _) (by simpa [sep_emp] using h0))
    fun _L ⟨cur, i⟩ m1 hile hInv ih => ?_
  rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
  by_cases hilt : i.toNat < nparams.toNat
  · have hult : i.ult nparams = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_ltN hilt
    have hrem : nparams.toNat - i.toNat = (nparams.toNat - (i.toNat + 1)) + 1 := by omega
    rw [hrem] at hInv; unfold lkInstPiParamsLoop at hInv
    sym => fsteps; ftactic =>
      refine wp_call_m hTag lkObjTagSpec_mono hInv ?_; rintro ⟨tag, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases ht : tag ≠ 7#32
      · rw [ite_eq_left ht] at h2; clear ih; sym => fsteps
      rw [ite_eq_right ht] at h2; have ht7 : tag = 7#32 := Decidable.of_not_not ht; subst ht7
      sym => fsteps; ftactic =>
        refine wp_call_m hGet lkCtorGetSpec_mono h2 ?_; rintro ⟨bd, ⟨⟩⟩ m3 hNext
        have hgo := ih (bd, i + 1#64) m3 (by dsimp only; rw [hi1]; omega)
          (by dsimp only; rw [hi1]; omega) (by dsimp only; rw [sep_emp, hi1]; exact hNext)
        clear ih; sym => fsteps
  · have hult : i.ult nparams = false := by simp [BitVec.ult, hilt]
    have hz : nparams.toNat - i.toNat = 0 := by omega
    rw [hz] at hInv; unfold lkInstPiParamsLoop at hInv; clear ih
    sym => fsteps; ftactic =>
      refine wp_call_m hInst hInstM hInv ?_; rintro ⟨res, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hr0 : res = 0#64
      · rw [ite_eq_left hr0] at h2; subst hr0; sym => fsteps
      · rw [ite_eq_right hr0] at h2; sym => fsteps

/-- Bounded fresh-name loop CPS contract for `elim_nested_inductive_fn::mk_unique_name`. -/
@[expose] def lkMkUniqueNameLoop (S_app : Spec [i64, i64, i64] [i64])
    (S_cont : Spec [i64, i64, i64] [i32]) (rt st n : BitVec 64) :
    Nat → Mem 64 → Post [.bool, i64, i32] → Prop
  | 0, _, _ => False
  | fuel + 1, m, Q =>
    ∃ (idx : BitVec 64) (R0 : Mem 64 → Prop), (cell64 (st + 112#64) idx ⋆ R0) m ∧
      ∀ m1, (cell64 (st + 112#64) (idx + 1#64) ⋆ R0) m1 →
        lkCps S_app (rt, n, idx, ()) (fun (r, ()) m2 =>
          if r = 0#64 then Q (false, 0#64, 1#32, ()) m2
          else
            ∃ (pool env : BitVec 64) (R2 : Mem 64 → Prop),
              (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆ R2) m2 ∧
              lkCps S_cont (pool, env, r, ()) (fun (c, ()) m3 =>
                if c = 0#32 then Q (true, r, 0#32, ()) m3
                else
                  lkCps lkDecCoreSpec (rt, r, ()) (fun _ m4 =>
                    lkMkUniqueNameLoop S_app S_cont rt st n fuel m4 Q) m3) m2) m1

/-- Exact WP contract for `elim_nested_inductive_fn::mk_unique_name`
(`InductiveNested.lean:447`). -/
@[expose] def lkNestedMkUniqueNameSpec (S_app : Spec [i64, i64, i64] [i64])
    (S_cont : Spec [i64, i64, i64] [i32]) : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun (rt, st, n, ()) m Q _ =>
    ∃ fuel : Nat, lkMkUniqueNameLoop S_app S_cont rt st n fuel m Q

theorem lean__elim_nested_inductive_fn__mk_unique_name_wp (Γ : Env)
    (S_app : Spec [i64, i64, i64] [i64]) (hAppM : SpecMono S_app)
    (S_cont : Spec [i64, i64, i64] [i32]) (hContM : SpecMono S_cont)
    (hApp : Γ.Has "lk_name_append_index_after" S_app)
    (hCont : Γ.Has "lk_env_contains" S_cont)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkNestedMkUniqueNameSpec S_app S_cont xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_fn__mk_unique_name.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_fn__mk_unique_name]; rintro ⟨rt, st, n, ⟨⟩⟩ m Q X ⟨fuel0, h0⟩
  unfold Func.wp lean__elim_nested_inductive_fn__mk_unique_name_body
  refine wp_while_record (ts := []) (α := Nat) (fun _ => ()) (fun f => f) (fun _ => True)
    (fun f m1 => lkMkUniqueNameLoop S_app S_cont rt st n f m1 Q) emp
    (fun _L hL => hL fuel0 m trivial (by simpa [sep_emp] using h0))
    fun _L f m1 _ hInv ih => ?_
  rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
  cases f with
  | zero => exact False.elim hInv
  | succ f' =>
    rcases hInv with ⟨idx, R0, hm0, hAfterIdx⟩
    sym => fsteps; ftactic =>
      rename_i m2 hm2
      have hAppS := hAfterIdx m2 (by framecalc using hm2)
      refine wp_call_m hApp hAppM hAppS ?_; rintro ⟨r, ⟨⟩⟩ m3 h3; dsimp only at h3
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0] at h3; subst hr0; clear ih; sym => fsteps
      rw [ite_eq_right hr0] at h3; rcases h3 with ⟨pool, env, R2, hm3, hContS⟩
      sym => fsteps; ftactic =>
        clear hm3
        refine wp_call_m hCont hContM hContS ?_; rintro ⟨c, ⟨⟩⟩ m4 h4; dsimp only at h4
        by_cases hc0 : c = 0#32
        · rw [ite_eq_left hc0] at h4; subst hc0; clear ih; sym => fsteps
        · rw [ite_eq_right hc0] at h4; sym => fsteps; ftactic =>
            refine wp_call_m hDec lkDecCoreSpec_mono h4 fun _ m5 hNext => ?_
            exact ih f' m5 (Nat.lt_succ_self f') trivial (by rw [sep_emp]; exact hNext)

/-- Exact WP contract for `elim_nested_inductive_result::add_const_tracked`
(`InductiveNested.lean:817`, with rollback-on-push-OOM). -/
@[expose] def lkNestedAddConstTrackedSpec (S_add : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, st, ci, nm, ()) m Q _ =>
    ∃ (pool env : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆ R0) m ∧
      lkCps S_add (rt, pool, env, ci, ()) (fun (rc, ()) m1 =>
        if rc = 2#32 then Q (false, 4#32, ()) m1
        else if rc ≠ 0#32 then Q (false, 1#32, ()) m1
        else
          lkCps lkIndObjVecPushBorrowedSpec (rt, st + 296#64, nm, ()) (fun (ok, ()) m2 =>
            if ok = 0#32 then
              ∃ (pool2 env2 : BitVec 64) (R2 : Mem 64 → Prop),
                (cell64 (st + 8#64) pool2 ⋆ cell64 (st + 16#64) env2 ⋆ R2) m2 ∧
                lkCps lkEnvEraseCoreSpec (rt, pool2, env2, nm, ())
                  (fun _ m3 => Q (false, 1#32, ()) m3) m2
            else Q (true, 0#32, ()) m2) m1) m

theorem lean__elim_nested_inductive_result__add_const_tracked_wp (Γ : Env)
    (S_add : Spec [i64, i64, i64, i64] [i32]) (hAddM : SpecMono S_add)
    (hAdd : Γ.Has "lk_env_add_const" S_add)
    (hPush : Γ.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseCoreSpec) :
    ∀ xs m Q X, lkNestedAddConstTrackedSpec S_add xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_result__add_const_tracked.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__add_const_tracked]
  rintro ⟨rt, st, ci, nm, ⟨⟩⟩ m Q X ⟨pool, env, R0, hm0, hAddS⟩
  unfold Func.wp lean__elim_nested_inductive_result__add_const_tracked_body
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
      refine wp_call_m hPush lkIndObjVecPushBorrowedSpec_monoN h1 ?_
      rintro ⟨ok, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hok0 : ok = 0#32
      · rw [ite_eq_left hok0] at h2; subst hok0; rcases h2 with ⟨pool2, env2, R2, hm2, hEr⟩
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hErase lkEnvEraseCoreSpec_mono hEr fun _ _ _ => by sym => fsteps
      rw [ite_eq_right hok0] at h2; sym => fsteps

/-- Exact WP contract for `elim_nested_inductive_result::restore_constructor_name`
(`InductiveNested.lean:830`, `inductive.cpp:910-919`). -/
@[expose] def lkNestedRestoreCtorNameSpec
    (S_find : Spec [i64, i64, i64, i64] [i64])
    (S_appFn : Spec [i64] [i64])
    (S_repPfx : Spec [i64, i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64] [.bool, i64, i32] :=
  fun (rt, st, auxEnv, cnstrNm, ()) m Q _ =>
    ∃ (pool : BitVec 64) (R0 : Mem 64 → Prop), (cell64 (st + 8#64) pool ⋆ R0) m ∧
      lkCps S_find (rt, pool, auxEnv, cnstrNm, ()) (fun (ci, ()) m1 =>
        if ci = 0#64 then Q (false, 0#64, 17#32, ()) m1
        else
          lkCps (lkCinfoIsKindSpec 6#32) (ci, ()) (fun (isC, ()) m2 =>
            if isC = 0#32 then Q (false, 0#64, 17#32, ()) m2
            else
              lkCps (lkFieldGetSpec 0) (ci, ()) (fun (cv, ()) =>
              lkCps (lkFieldGetSpec 1) (cv, ()) (fun (auxI, ()) =>
              lkCps (lkNestedFindVecIdxSpec 176#64) (rt, st, auxI, ()) (fun (hasK, k, ()) m3 =>
                if hasK = false then Q (false, 0#64, 17#32, ()) m3
                else
                  ∃ (neData iExpr : BitVec 64) (R3 : Mem 64 → Prop),
                    (cell64 (st + 152#64) neData ⋆ cell64 (neData + k * 8#64) iExpr ⋆ R3) m3 ∧
                    lkCps S_appFn (iExpr, ()) (fun (iFn, ()) =>
                    lkCps lkObjTagSpec (iFn, ()) (fun (tag, ()) m4 =>
                      if tag ≠ 4#32 then Q (false, 0#64, 17#32, ()) m4
                      else
                        ∃ (pool4 : BitVec 64) (R4 : Mem 64 → Prop),
                          (cell64 (st + 8#64) pool4 ⋆ R4) m4 ∧
                          lkCps lkCtorGetSpec (iFn, 0#32, ()) (fun (iNm, ()) =>
                          lkCps S_repPfx (rt, pool4, cnstrNm, auxI, iNm, ()) (fun (res, ()) m5 =>
                            if res = 0#64 then Q (false, 0#64, 1#32, ()) m5
                            else Q (true, res, 0#32, ()) m5)) m4)) m3))) m2) m1) m

theorem lean__elim_nested_inductive_result__restore_constructor_name_wp (Γ : Env)
    (S_find : Spec [i64, i64, i64, i64] [i64]) (hFindM : SpecMono S_find)
    (S_appFn : Spec [i64] [i64]) (hAppFnM : SpecMono S_appFn)
    (S_repPfx : Spec [i64, i64, i64, i64, i64] [i64]) (hRepM : SpecMono S_repPfx)
    (hFind : Γ.Has "lk_env_find_rt" S_find)
    (hIsCtor : Γ.Has "lk_cinfo_is_ctor" (lkCinfoIsKindSpec 6#32))
    (hVal : Γ.Has "lk_cinfo_val" (lkFieldGetSpec 0))
    (hInd : Γ.Has "lk_ctor_val_induct" (lkFieldGetSpec 1))
    (hFindAux : Γ.Has "lean__elim_nested_inductive_result__find_aux_idx"
      (lkNestedFindVecIdxSpec 176#64))
    (hAppFn : Γ.Has "lk_expr_get_app_fn" S_appFn)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hRepPfx : Γ.Has "lk_name_replace_prefix" S_repPfx) :
    ∀ xs m Q X, lkNestedRestoreCtorNameSpec S_find S_appFn S_repPfx xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_result__restore_constructor_name.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__restore_constructor_name]
  rintro ⟨rt, st, auxEnv, cnstrNm, ⟨⟩⟩ m Q X ⟨pool, R0, hm0, hFindS⟩
  unfold Func.wp lean__elim_nested_inductive_result__restore_constructor_name_body
  sym => fsteps; ftactic =>
    clear hm0
    refine wp_call_m hFind hFindM hFindS ?_; rintro ⟨ci, ⟨⟩⟩ m1 h1; dsimp only at h1
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0] at h1; subst hci0; sym => fsteps
    rw [ite_eq_right hci0] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hIsCtor (lkCinfoIsKindSpec_monoN 6#32) h1 ?_; rintro ⟨isC, ⟨⟩⟩ m2 h2
      dsimp only at h2
      by_cases hic0 : isC = 0#32
      · rw [ite_eq_left hic0] at h2; subst hic0; sym => fsteps
      rw [ite_eq_right hic0] at h2; sym => fsteps; ftactic =>
        refine wp_call_m hVal (lkFieldGetSpec_mono 0) h2 ?_; rintro ⟨cv, ⟨⟩⟩ _ hIndS
        dsimp only at hIndS
        refine wp_call_m hInd (lkFieldGetSpec_mono 1) hIndS ?_; rintro ⟨auxI, ⟨⟩⟩ _ hAuxS
        dsimp only at hAuxS
        refine wp_call_m hFindAux (lkNestedFindVecIdxSpec_monoN 176#64) hAuxS ?_
        rintro ⟨hasK, k, ⟨⟩⟩ m3 h3; dsimp only at h3
        cases hasK
        · simp only [↓reduceIte] at h3; sym => fsteps
        simp only [Bool.true_eq_false, ↓reduceIte] at h3
        rcases h3 with ⟨neD, iExpr, R3, hm3, hAppS⟩
        sym => fsteps; ftactic =>
          clear hm3
          refine wp_call_m hAppFn hAppFnM hAppS ?_; rintro ⟨iFn, ⟨⟩⟩ _ hTagS; dsimp only at hTagS
          refine wp_call_m hTag lkObjTagSpec_mono hTagS ?_; rintro ⟨tag, ⟨⟩⟩ m4 h4; dsimp only at h4
          by_cases ht : tag ≠ 4#32
          · rw [ite_eq_left ht] at h4; sym => fsteps
          rw [ite_eq_right ht] at h4; have ht4 : tag = 4#32 := Decidable.of_not_not ht; subst ht4
          rcases h4 with ⟨pool4, R4, hm4, hGetS⟩
          sym => fsteps; ftactic =>
            clear hm4
            refine wp_call_m hGet lkCtorGetSpec_mono hGetS ?_; rintro ⟨iNm, ⟨⟩⟩ _ hRepS
            dsimp only at hRepS
            refine wp_call_m hRepPfx hRepM hRepS ?_; rintro ⟨res, ⟨⟩⟩ m5 h5; dsimp only at h5
            by_cases hr0 : res = 0#64
            · rw [ite_eq_left hr0] at h5; subst hr0; sym => fsteps
            · rw [ite_eq_right hr0] at h5; sym => fsteps

/-- Exact WP contract for top-level Phase 2 C ABI entrypoint `lk_env_add_inductive`. -/
@[expose] def lkEnvAddInductiveSpec (S_lean : Spec [i64, i64, i64, i64, i64] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, decl, ops, ()) m Q _ =>
    if rt = 0#64 then Q (2#32, ()) m
    else lkCps S_lean (rt, pool, env, decl, ops, ())
      (fun (ok, err, ()) m1 => Q (if ok then 0#32 else err, ()) m1) m

theorem lk_env_add_inductive_wp (Γ : Env)
    (S_lean : Spec [i64, i64, i64, i64, i64] [.bool, i32]) (hM : SpecMono S_lean)
    (hLean : Γ.Has "lean__env_add_inductive" S_lean) :
    ∀ xs m Q X, lkEnvAddInductiveSpec S_lean xs m Q X →
      Func.wp Γ lk_env_add_inductive.body xs m Q X := by
  dsimp [lk_env_add_inductive]; rintro ⟨rt, pool, env, decl, ops, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_add_inductive_body; dsimp only [lkEnvAddInductiveSpec] at hspec
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hspec; subst hrt; sym => fsteps
  rw [ite_eq_right hrt] at hspec; sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hLean hM hspec ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h1; cases ok <;> sym => fsteps

end

/-! ## 5. Concrete Finite `Mem 64` Non-Vacuity Witnesses & Unified `LkIndNestedWpCert` -/

private theorem lkIndNestedWpCertEnv_sat : lkIndNestedWpCertEnv.Sat lkIndNestedWpCertSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkIndNestedWpCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkIndNestedWpCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))

private theorem moduleOkN_fn_wp {fn : Fn} (hmem : fn ∈ lkIndNestedWpCertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkIndNestedWpCertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkIndNestedWpCertEnv fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  exact (lkIndNestedWpCertMod_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X hspec

private theorem lkIndNestedWpCertEnv_has_mheap {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ mheapSpecs) : lkIndNestedWpCertEnv.Has nm S := by
  obtain ⟨hND, _⟩ := sat_splitN lkIndNestedWpCertEnv_sat
  obtain ⟨hWp4, _⟩ := sat_splitN hND; obtain ⟨hWp3, _⟩ := sat_splitN hWp4
  obtain ⟨hCD, _⟩ := sat_splitN hWp3; obtain ⟨hIndC, _⟩ := sat_splitN hCD
  obtain ⟨hCore, _⟩ := sat_splitN hIndC
  exact has_memN hCore (by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (by dsimp only [multiHeapSpecs]; exact List.mem_append_right _ hm)))))

private theorem lkIndNestedWpCertEnv_has_obj {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs) : lkIndNestedWpCertEnv.Has nm S := by
  obtain ⟨hND, _⟩ := sat_splitN lkIndNestedWpCertEnv_sat
  obtain ⟨hWp4, _⟩ := sat_splitN hND; obtain ⟨hWp3, _⟩ := sat_splitN hWp4
  obtain ⟨hCD, _⟩ := sat_splitN hWp3; obtain ⟨hIndC, _⟩ := sat_splitN hCD
  obtain ⟨hCore, _⟩ := sat_splitN hIndC
  exact has_memN hCore (by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hm))))

private theorem lkIndNestedWpCertEnv_has_dep3 {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndWpDepsSpecs) : lkIndNestedWpCertEnv.Has nm S := by
  obtain ⟨hND, _⟩ := sat_splitN lkIndNestedWpCertEnv_sat
  obtain ⟨hWp4, _⟩ := sat_splitN hND; obtain ⟨hWp3, _⟩ := sat_splitN hWp4
  obtain ⟨hCD, _⟩ := sat_splitN hWp3; obtain ⟨_, hD3⟩ := sat_splitN hCD
  exact has_memN hD3 hm

private theorem lkIndNestedWpCertEnv_has_own3 {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndWpOwnSpecs) : lkIndNestedWpCertEnv.Has nm S := by
  obtain ⟨hND, _⟩ := sat_splitN lkIndNestedWpCertEnv_sat
  obtain ⟨hWp4, _⟩ := sat_splitN hND; obtain ⟨hWp3, _⟩ := sat_splitN hWp4
  obtain ⟨_, hO3⟩ := sat_splitN hWp3; exact has_memN hO3 hm

private theorem lkIndNestedWpCertEnv_has_own4 {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndWp4OwnSpecs) : lkIndNestedWpCertEnv.Has nm S := by
  obtain ⟨hND, _⟩ := sat_splitN lkIndNestedWpCertEnv_sat
  obtain ⟨hWp4, _⟩ := sat_splitN hND; obtain ⟨_, hO4⟩ := sat_splitN hWp4
  exact has_memN hO4 hm

private theorem lkIndNestedWpCertEnv_has_depN {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndNestedDepsSpecs) : lkIndNestedWpCertEnv.Has nm S := by
  obtain ⟨hND, _⟩ := sat_splitN lkIndNestedWpCertEnv_sat
  obtain ⟨_, hDN⟩ := sat_splitN hND; exact has_memN hDN hm

private theorem lkIndNestedWpCertEnv_has_ownN {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndNestedOwnSpecs) : lkIndNestedWpCertEnv.Has nm S := by
  obtain ⟨_, hON⟩ := sat_splitN lkIndNestedWpCertEnv_sat; exact has_memN hON hm

private theorem c0_mheap_fn_in_modN {fn : Fn} (hm : fn ∈ c0_mheap_fns) :
    fn ∈ lkIndNestedWpCertMod.fns := by
  dsimp only [lkIndNestedWpCertMod]
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  dsimp only [lkIndWp4CertMod]
  refine List.mem_append_left _ ?_
  dsimp only [lkIndWpCertMod]
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  dsimp only [lkIndCoreCertMod]
  refine List.mem_append_left _ ?_
  dsimp only [lkCoreCertMod]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by dsimp only [c0MultiHeapMod]; exact List.mem_append_right _ hm))))

private theorem fwp_monoN {Γ : Env} {as bs : List Ty} {body : Func as bs} {xs : Tup Val as}
    {m : Mem 64} {Q1 Q2 : Post bs} {X : XPost}
    (hWP : Func.wp Γ body xs m Q1 X) (hQ : ∀ r m', Q1 r m' → Q2 r m') :
    Func.wp Γ body xs m Q2 X :=
  wp_mono hQ (fun _ _ _ _ h => h) _ m hWP

private theorem sep_write_u64sN (a : BitVec 64) (ws : List (BitVec 64))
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

private theorem sep_replace_u64_exactN {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (region a n ⋆ F) m) (ws : List (BitVec 64))
    (hws : ws.length * 8 = n) (hfit : n ≤ 2 ^ 64) :
    ∃ m' : Mem 64, (lkU64Array a ws ⋆ F) m' :=
  sep_write_u64sN a ws (by omega) (by rw [hws]; exact h)

private theorem sep_replace_u64_regionN {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (region a n ⋆ F) m) (ws : List (BitVec 64)) (k : Nat)
    (hk : ws.length * 8 = k) (hkn : k ≤ n) (hfit : n ≤ 2 ^ 64) :
    ∃ m' : Mem 64, (lkU64Array a ws ⋆
      region (a + BitVec.ofNat 64 k) (n - k) ⋆ F) m' := by
  subst hk
  have hsp : region a n = (region a (ws.length * 8) ⋆
      region (a + BitVec.ofNat 64 (ws.length * 8)) (n - ws.length * 8)) := by
    have := region_split (a := a) (n1 := ws.length * 8) (n2 := n - ws.length * 8) (by omega)
    rwa [show ws.length * 8 + (n - ws.length * 8) = n by omega] at this
  rw [hsp] at h
  obtain ⟨m', hm'⟩ := sep_write_u64sN a ws (by omega)
    (show (region a (ws.length * 8) ⋆
      (region (a + BitVec.ofNat 64 (ws.length * 8)) (n - ws.length * 8) ⋆ F)) m by
      framecalc using h)
  exact ⟨m', by framecalc using hm'⟩

private theorem region_to_mheapSlotN (mh : BitVec 64) {m : Mem 64} (hm : region mh 1552 m) :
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

private theorem cell64_zero_split_i32_N (p : BitVec 64) {f : Mem 64} (hf : cell64 p 0#64 f) :
    (cell (t := i32) p 0#32 ⋆ cell (t := i32) (p + 4#64) 0#32) f := by
  have hb : Int.toBytes 8 (0#64 : BitVec 64).toInt =
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt := by decide
  have h0 : Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At p) f := hf
  rw [hb, eq_append_At p _ _ (by decide), Int.toBytes_length] at h0; exact h0

private theorem lkU64Array_8_envN (p es cap len tombs ver upEnv upGen : BitVec 64) {m : Mem 64}
    (h : lkU64Array p [es, cap, len, tombs, 0#64, ver, upEnv, upGen] m) :
    lkEnvFullMem p es cap len tombs 0#32 0#32 ver upEnv upGen m := by
  simp only [lkU64Array, sep_emp, BitVec.add_assoc] at h
  unfold lkEnvFullMem lkEnvStructMem
  have h1 := sep_mono (P := cell64 (p + 32#64) 0#64)
    (P' := cell (t := i32) (p + 32#64) 0#32 ⋆ cell (t := i32) (p + 36#64) 0#32)
    (fun _ hx => by
      have hx' := cell64_zero_split_i32_N (p + 32#64) hx
      rwa [show p + 32#64 + 4#64 = p + 36#64 by rw [BitVec.add_assoc]; rfl] at hx')
    (show (cell64 (p + 32#64) 0#64 ⋆ (cell64 p es ⋆ cell64 (p + 8#64) cap ⋆
      cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆
      cell64 (p + 40#64) ver ⋆ cell64 (p + 48#64) upEnv ⋆ cell64 (p + 56#64) upGen)) m by
      framecalc using h)
  framecalc using h1

private theorem lkU64Array_8_slots2_N (p a0 b0 c0 d0 a1 b1 c1 d1 : BitVec 64) :
    lkU64Array p [a0, b0, c0, d0, a1, b1, c1, d1] =
      lkEnvSlots p [⟨a0, b0, c0, d0⟩, ⟨a1, b1, c1, d1⟩] := by
  simp only [lkU64Array, lkEnvSlots, LkEnvSlot.atPtr, sep_emp, BitVec.add_assoc]; ac_rfl

private theorem lkU64Array_40_nested (st rt pool env addD addSz addCap : BitVec 64) :
    lkU64Array st
      [rt, pool, env, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64,
       1#64, 1#64, 1#64, 0#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, addD, addSz, addCap] =
    (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
     cell64 (st + 24#64) 0#64 ⋆
     cell64 (st + 32#64) 1#64 ⋆ cell64 (st + 40#64) 0#64 ⋆
     cell64 (st + 48#64) 1#64 ⋆ cell64 (st + 56#64) 0#64 ⋆ cell64 (st + 64#64) 0#64 ⋆
     cell64 (st + 72#64) 1#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 88#64) 0#64 ⋆
     cell64 (st + 96#64) 1#64 ⋆ cell64 (st + 104#64) 1#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
     cell64 (st + 120#64) 0#64 ⋆
     lkIndObjVecMem (st + 128#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (st + 152#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (st + 176#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (st + 200#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (st + 224#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (st + 248#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (st + 272#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (st + 296#64) addD addSz addCap) := by
  simp [lkU64Array, lkIndObjVecMem, sep_emp, BitVec.add_assoc]; ac_rfl

private theorem dec_scalar_oneN (rt : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hQ : Q (0#32, ()) m) : lkDecCoreSpec (rt, 1#64, ()) m Q X := by
  right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]; exact hQ

private theorem allocMap_erase_insert_selfN (L : AllocMap) (p : BitVec 64) (c : Nat)
    (hN : L p = none) : (L.insert p c).erase p = L := by
  funext q; by_cases h : q = p <;> simp [AllocMap.erase, AllocMap.insert, h, hN]

private theorem bv64_add_no_wrap_ne0N {p : BitVec 64} {off cap : Nat}
    (hpNe : p ≠ 0#64) (hoff : off < cap) (hfit : p.toNat + cap < 2 ^ 64) :
    p + BitVec.ofNat 64 off ≠ 0#64 := by
  intro hz
  have h0 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h0
  have hpPos : 0 < p.toNat := by
    cases Nat.eq_zero_or_pos p.toNat with
    | inl h => exact absurd (BitVec.eq_of_toNat_eq h) hpNe
    | inr h => exact h
  simp at h0; omega

private theorem region_merge_tailN (p : BitVec 64) (a n : Nat) (ha : a ≤ n) (hn : n ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region p a ⋆ region (p + BitVec.ofNat 64 a) (n - a) ⋆ F) m) :
    (region p n ⋆ F) m := by
  have hsp : region p n = (region p a ⋆ region (p + BitVec.ofNat 64 a) (n - a)) := by
    have := region_split (a := p) (n1 := a) (n2 := n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
  rw [hsp]; framecalc using h

private theorem lkU64Array_merge_regionN (p : BitVec 64) (ws : List (BitVec 64)) (n : Nat)
    (hws : ws.length * 8 ≤ n) (hn : n ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (h : (lkU64Array p ws ⋆
      region (p + BitVec.ofNat 64 (ws.length * 8)) (n - ws.length * 8) ⋆ F) m) :
    (region p n ⋆ F) m := by
  have h1 := sep_mono (P := lkU64Array p ws) (P' := region p (ws.length * 8))
    (fun _ hx => lkU64Array_to_region p ws (by omega) hx)
    (show (lkU64Array p ws ⋆
      (region (p + BitVec.ofNat 64 (ws.length * 8)) (n - ws.length * 8) ⋆ F)) m by
      framecalc using h)
  exact region_merge_tailN p (ws.length * 8) n hws hn (by fperm h1)

private theorem nvN_mheap_init_wp {rt : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (region rt 1552 ⋆ R) m)
    (hQ : ∀ m1, (MultiHeapInv rt [] AllocMap.empty ⋆ R) m1 → Q () m1) :
    Func.wp lkIndNestedWpCertEnv c0_mheap_init.body (rt, ()) m Q (fun _ _ _ _ => False) := by
  have hIn : c0_mheap_init ∈ lkIndNestedWpCertMod.fns :=
    c0_mheap_fn_in_modN (by simp [c0_mheap_fns])
  have hHas := lkIndNestedWpCertEnv_has_mheap (by imemN mheapSpecs : e_c0_mheap_init ∈ mheapSpecs)
  apply moduleOkN_fn_wp hIn; apply hHas
  exact ⟨R, sep_mono (fun _ hx => region_to_mheapSlotN rt hx) hm, hQ⟩

private theorem nvN_mheap_step {rt base : BitVec 64} {sz : Nat}
    {regs : List RegionEntry} {live : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    {P1 P2 : Post [i64]}
    (hLen : regs.length < mheapMaxRegions)
    (hPad : initPad base = 0) (hFit : base.toNat + 33500 < 2 ^ 64)
    (hDisj : ∀ r ∈ regs, DisjointInterval base 33500 r.base r.cap)
    (hSzPos : 0 < sz) (hSzSmall : sz ≤ 2048)
    (hm : (MultiHeapInv rt regs live ⋆ region base 33500 ⋆ R) m)
    (hP1 : ∀ m1, Func.wp lkIndNestedWpCertEnv c0_mheap_malloc.body (rt, BitVec.ofNat 64 sz, ()) m1
        P2 (fun _ _ _ _ => False) → P1 (1#64, ()) m1)
    (hQ : ∀ p capP regs' m2,
      SameRegionsGeom (regs ++ [{ h := base, base := base, cap := 33500, live := AllocMap.empty }])
        regs' →
      p ≠ 0#64 → live p = none → sz ≤ capP → p.toNat + capP < 2 ^ 64 →
      (MultiHeapInv rt regs' (live.insert p capP) ⋆ region p capP ⋆ R) m2 →
      P2 (p, ()) m2) :
    Func.wp lkIndNestedWpCertEnv c0_mheap_add_region.body (rt, base, 33500#64, ()) m P1
      (fun _ _ _ _ => False) := by
  have hAddIn : c0_mheap_add_region ∈ lkIndNestedWpCertMod.fns :=
    c0_mheap_fn_in_modN (by simp [c0_mheap_fns])
  have hMalIn : c0_mheap_malloc ∈ lkIndNestedWpCertMod.fns :=
    c0_mheap_fn_in_modN (by simp [c0_mheap_fns])
  have hAddHas := lkIndNestedWpCertEnv_has_mheap
    (by imemN mheapSpecs : e_c0_mheap_add_region ∈ mheapSpecs)
  have hMalHas := lkIndNestedWpCertEnv_has_mheap
    (by imemN mheapSpecs : e_c0_mheap_malloc ∈ mheapSpecs)
  apply moduleOkN_fn_wp hAddIn; apply hAddHas
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  refine ⟨regs, live, R, by rw [hcap33500]; exact hm, fun ok m1 hres => ?_⟩
  rcases hres with ⟨_, hbad, _⟩ | ⟨rfl, _, _, _, _, _, hm1⟩
  · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
    · omega
    · exact absurd h2 (by decide)
    · rw [hcap33500] at h3; omega
    · rw [hcap33500, hPad] at h4; unfold heapBytes pageStride at h4; omega
    · rw [hcap33500] at hnd; exact hnd (hDisj r hr)
  rw [hcap33500, hPad, show base + BitVec.ofNat 64 0 = base by simp] at hm1
  let rNew : RegionEntry := { h := base, base := base, cap := 33500, live := AllocMap.empty }
  refine hP1 m1 ?_
  apply moduleOkN_fn_wp hMalIn; apply hMalHas
  refine ⟨regs ++ [rNew], live, R, hm1, fun p m2 hres2 => ?_⟩
  have hszN : (BitVec.ofNat 64 sz).toNat = sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hres2 with ⟨_, hoom, _⟩ | ⟨regs', capP, hgeom, hpNe, _, hSzLe, _, _, _, hpFit, hLiveN, hm2⟩
  · exfalso; rw [hszN] at hoom
    exact not_mayOom_small_empty hSzSmall
      (hoom rNew (List.mem_append_right _ List.mem_cons_self))
  rw [hszN] at hSzLe
  exact hQ p capP regs' m2 hgeom hpNe hLiveN hSzLe hpFit hm2

public section

abbrev NvFindAuxRecIdxProp : Prop :=
  ∃ m0 : Mem 64,
    Func.wp lkIndNestedWpCertEnv lean__elim_nested_inductive_result__find_aux_rec_idx.body
      (0x0800#64, 0x3000#64, 1#64, ()) m0
      (fun (found, idx, ()) m' =>
        found = true ∧ idx = 0#64 ∧ m' = m0 ∧
        lkNestedFindIdxPure [.anonymous] .anonymous = some 0)
      (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 1 (`find_aux_rec_idx` under CLOSED
`lkIndNestedWpCertEnv`)**: Constructs a concrete `LkNestedState` (`0x3000`) with
`aux_rec_old_names = [1#64]` (`[.anonymous]`) and executes
`lean__elim_nested_inductive_result__find_aux_rec_idx`, returning `(true, 0#64)`! -/
theorem nv_lk_nested_find_aux_rec_idx : NvFindAuxRecIdxProp := by
  have hBase : region 0#64 0x5000 ((List.replicate 0x5000 0).At 0#64) :=
    ⟨List.replicate 0x5000 0, List.length_replicate, rfl⟩
  rw [show (0x5000 : Nat) = 0x3000 + (320 + (0x0EC0 + (8 + 0x0FF8))) from rfl] at hBase
  repeat rw [region_split (by decide)] at hBase
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x3000 = 0x3000#64 := by decide
  have ha1 : 0x3000#64 + BitVec.ofNat 64 320 + BitVec.ofNat 64 0x0EC0 = 0x4000#64 := by decide
  rw [ha0, ha1] at hBase
  obtain ⟨mA, hmA⟩ := sep_replace_u64_exactN
    (show (region 0x3000#64 320 ⋆ _) ((List.replicate 0x5000 0).At 0#64) by framecalc using hBase)
    [0x0800#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0x4000#64, 1#64, 1#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by decide) (by decide)
  obtain ⟨m0, hm0⟩ := sep_replace_u64_exactN
    (show (region 0x4000#64 8 ⋆ _) mA by framecalc using hmA) [1#64] (by decide) (by decide)
  have hStSplit : lkU64Array 0x3000#64
      [0x0800#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
       0#64, 0#64, 0#64, 0#64, 0x4000#64, 1#64, 1#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] =
      (cell64 (0x3000#64 + 8#64) 0#64 ⋆ cell64 (0x3000#64 + 224#64) 0x4000#64 ⋆
       cell64 (0x3000#64 + 232#64) 1#64 ⋆
       (cell64 0x3000#64 0x0800#64 ⋆
        lkU64Array (0x3000#64 + 16#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64, 0#64] ⋆
        lkU64Array (0x3000#64 + 240#64) [1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64])) := by
    simp [lkU64Array, sep_emp]; ac_rfl
  rw [hStSplit] at hm0
  have hIn : lean__elim_nested_inductive_result__find_aux_rec_idx ∈ lkIndNestedWpCertMod.fns :=
    List.mem_append_right _ (by simp [lkIndNestedOwn_fns])
  have hHas : lkIndNestedWpCertEnv.Has "lean__elim_nested_inductive_result__find_aux_rec_idx"
      (lkNestedFindVecIdxSpec 224#64) :=
    lkIndNestedWpCertEnv_has_ownN (by imemN lkIndNestedOwnSpecs)
  refine ⟨m0, ?_⟩
  apply moduleOkN_fn_wp hIn; apply hHas
  refine ⟨0#64, 0x4000#64, 1#64, fun _ _ => False, [1#64], [.anonymous], .anonymous, _,
    rfl, rfl, by decide, by rw [show (224#64 : BitVec 64) + 8#64 = 232#64 from rfl]
                            framecalc using hm0,
    ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩,
    lkNameMemDet_of_nat_det (fun _ _ _ h => False.elim h), rfl,
    fun i hi => by
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at hi
      have hi0 : i = 0 := by omega
      subst hi0; rfl, ?_⟩
  rw [show lkNestedFindIdxPure [.anonymous] .anonymous = some 0 by simp [lkNestedFindIdxPure]]
  exact ⟨rfl, rfl, rfl, rfl⟩

abbrev NvNestedRollbackProp : Prop :=
  ∃ m0 : Mem 64,
    Func.wp lkIndNestedWpCertEnv c0_mheap_init.body (0x0800#64, ()) m0
      (fun () m1 =>
        Func.wp lkIndNestedWpCertEnv c0_mheap_add_region.body
          (0x0800#64, 0x10000#64, 33500#64, ()) m1
          (fun (ok1, ()) m2 => ok1 = 1#64 ∧
            Func.wp lkIndNestedWpCertEnv c0_mheap_malloc.body (0x0800#64, 320#64, ()) m2
              (fun (st, ()) m3 => st ≠ 0#64 ∧
                Func.wp lkIndNestedWpCertEnv c0_mheap_add_region.body
                  (0x0800#64, 0x20000#64, 33500#64, ()) m3
                  (fun (ok2, ()) m4 => ok2 = 1#64 ∧
                    Func.wp lkIndNestedWpCertEnv c0_mheap_malloc.body (0x0800#64, 8#64, ()) m4
                      (fun (addData, ()) _ => addData ≠ 0#64 ∧
                        ∃ (mInit : Mem 64) (kns : Nat → Option LkName)
                          (cinfoAt : Nat → Option LkConstInfo),
                          Func.wp lkIndNestedWpCertEnv lk_nested_state_destroy.body
                            (st, 1#32, ()) mInit
                            (fun () mEnd => ∃ slotsF regsF R',
                              (MultiHeapInv 0x0800#64 regsF AllocMap.empty ⋆
                               lkEnvSlots 0x4100#64 slotsF ⋆ R') mEnd ∧
                              LkEnvSlotsRefines slotsF kns cinfoAt 2#64 lkEmptyEnv ∧
                              ∀ nm : LkName,
                                lkEnvSlotsLookup slotsF kns cinfoAt 2#64 nm = lkEmptyEnv.find? nm)
                            (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 2 (`lk_nested_state_destroy_rollback_sound` under CLOSED
`lkIndNestedWpCertEnv`)**: Initializes a real `C0MultiHeap`, allocates `LkNestedState` (`320` B)
and `restored_names.data` (`[1#64]`), constructs a live 2-slot `LkEnv` hash table refining
`lkEnvAddAll lkEmptyEnv [lkCiAnonW]`, runs `lk_nested_state_destroy(st, 1)` (invoking
`lk_env_erase_vec`), and proves BOTH `AllocMap.empty` AND `lkEmptyEnv.find? nm = none`! -/
theorem nv_lk_nested_state_destroy_rollback : NvNestedRollbackProp := by
  have hBase : region 0#64 0x30000 ((List.replicate 0x30000 0).At 0#64) :=
    ⟨List.replicate 0x30000 0, List.length_replicate, rfl⟩
  rw [show (0x30000 : Nat) = 0x0800 + (1552 + (0x31F0 + (64 + (0x00C0 + (64 + (0xBEC0 +
      (33500 + (32036 + (33500 + 32036))))))))) from rfl] at hBase
  repeat rw [region_split (by decide)] at hBase
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x0800 = 0x0800#64 := by decide
  have ha1 : 0x0800#64 + BitVec.ofNat 64 1552 + BitVec.ofNat 64 0x31F0 = 0x4000#64 := by decide
  have ha2 : 0x4000#64 + BitVec.ofNat 64 64 + BitVec.ofNat 64 0x00C0 = 0x4100#64 := by decide
  have ha3 : 0x4100#64 + BitVec.ofNat 64 64 + BitVec.ofNat 64 0xBEC0 = 0x10000#64 := by decide
  have ha4 : 0x10000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x20000#64 := by decide
  rw [ha0, ha1, ha2, ha3, ha4] at hBase
  refine ⟨(List.replicate 0x30000 0).At 0#64, nvN_mheap_init_wp (by framecalc using hBase)
    fun m1 hm1 => ?_⟩
  have hD1 : ∀ r ∈ ([] : List RegionEntry), DisjointInterval 0x10000#64 33500 r.base r.cap :=
    fun _ h => by cases h
  refine nvN_mheap_step (sz := 320) (by decide) (by decide) (by decide) hD1
      (by decide) (by decide)
      (show (MultiHeapInv 0x0800#64 [] AllocMap.empty ⋆ region 0x10000#64 33500 ⋆ _) m1 by
        framecalc using hm1) (fun _ h => ⟨rfl, h⟩)
      fun st cSt regs1 m3 hg1 hstNe _ hcStL hcStF hm3 => ⟨hstNe, ?_⟩
  have hD2 : ∀ r ∈ regs1, DisjointInterval 0x20000#64 33500 r.base r.cap := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < 1 := by simpa [hg1.1] using hi
    have hiE : i = 0 := by omega
    subst i; rw [(hg1.2 0 (by decide) hi).2.1, (hg1.2 0 (by decide) hi).2.2]; right; decide
  refine nvN_mheap_step (sz := 8) (by rw [hg1.1]; decide) (by decide) (by decide) hD2
      (by decide) (by decide)
      (show (MultiHeapInv 0x0800#64 regs1 _ ⋆ region 0x20000#64 33500 ⋆ _) m3 by
        framecalc using hm3) (fun _ h => ⟨rfl, h⟩)
      fun addData cAdd regs2 m5 _ haddNe haddFr hcAddL hcAddF hm5 => ⟨haddNe, ?_⟩
  have haddNeSt : addData ≠ st := fun h => by subst h; simp [AllocMap.insert] at haddFr
  obtain ⟨mA, hmA⟩ := sep_replace_u64_regionN (show (region st cSt ⋆ _) m5 by framecalc using hm5)
    [0x0800#64, 0#64, 0x4000#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64,
     1#64, 1#64, 1#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, addData, 1#64, 1#64] 320
    (by simp only [List.length_cons, List.length_nil]) hcStL (by omega)
  obtain ⟨mB, hmB⟩ := sep_replace_u64_regionN
    (show (region addData cAdd ⋆ _) mA by framecalc using hmA) [1#64] 8
    (by simp only [List.length_cons, List.length_nil]) hcAddL (by omega)
  obtain ⟨mC, hmC⟩ := sep_replace_u64_exactN
    (show (region 0x4000#64 64 ⋆ _) mB by framecalc using hmB)
    [0x4100#64, 2#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by decide) (by decide)
  obtain ⟨mInit, hmInit⟩ := sep_replace_u64_exactN
    (show (region 0x4100#64 64 ⋆ _) mC by framecalc using hmC)
    [0#64, 0#64, 0#64, 0#64, 1#64, 1723#64, 1#64, 1#64] (by decide) (by decide)
  let kns : Nat → Option LkName := fun i => if i = 1 then some .anonymous else none
  let cinfoAt : Nat → Option LkConstInfo := fun i => if i = 1 then some lkCiAnonW else none
  let slots0 : List LkEnvSlot := [⟨0#64, 0#64, 0#64, 0#64⟩, ⟨1#64, 1723#64, 1#64, 1#64⟩]
  have hmEnv : (lkEnvFullMem 0x4000#64 0x4100#64 2#64 1#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆ _)
      mInit :=
    sep_mono (P := lkU64Array 0x4000#64 [0x4100#64, 2#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64])
      (P' := lkEnvFullMem 0x4000#64 0x4100#64 2#64 1#64 0#64 0#32 0#32 0#64 0#64 0#64)
      (fun _ hx => lkU64Array_8_envN 0x4000#64 0x4100#64 2#64 1#64 0#64 0#64 0#64 0#64 hx)
      (show (lkU64Array 0x4000#64 _ ⋆ _) mInit by framecalc using hmInit)
  rw [lkU64Array_8_slots2_N] at hmEnv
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
  have hmEnvUnf := hmEnv; rw [lkU64Array_40_nested] at hmEnvUnf
  have h296Ne : st + 296#64 ≠ 0#64 := bv64_add_no_wrap_ne0N hstNe (by omega) hcStF
  refine ⟨mInit, kns, cinfoAt, ?_⟩
  have hWP := lk_nested_state_destroy_rollback_sound lkIndNestedWpCertEnv
    (lkIndNestedWpCertEnv_has_own4 (by imemN lkIndWp4OwnSpecs))
    (lkIndNestedWpCertEnv_has_own3 (by imemN lkIndWpOwnSpecs))
    (lkIndNestedWpCertEnv_has_obj (by imemN lkCoreLeanObjSpecs))
    (lkIndNestedWpCertEnv_has_dep3 (by imemN lkIndWpDepsSpecs))
    (lkIndNestedWpCertEnv_has_dep3 (by imemN lkIndWpDepsSpecs))
    (lkIndNestedWpCertEnv_has_mheap (by imemN mheapSpecs))
    (st := st) (rt := 0x0800#64) (pool := 0#64) (env := 0x4000#64) (es := 0x4100#64)
    (cap := 2#64) (len := 1#64) (tombs := 0#64) (ver := 0#64) (upEnv := 0#64) (upGen := 0#64)
    (addData := addData) (addSz := 1#64) (addCap := 1#64) (qi := 0#32) (tl := 0#32)
    (NatAt := fun _ _ => False) (kns := kns) (cinfoAt := cinfoAt)
    (slots0 := slots0) (added := [1#64]) (env0 := lkEmptyEnv) (addedCIs := [lkCiAnonW])
    (m := mInit)
    (Q := fun slF mEnd => ∃ regsF R',
      (MultiHeapInv 0x0800#64 regsF AllocMap.empty ⋆ lkEnvSlots 0x4100#64 slF ⋆ R') mEnd)
    hstNe (by decide) h296Ne haddNe ⟨_, by framecalc using hmEnvUnf⟩
    ⟨_, by framecalc using hmEnvUnf⟩ (fun ci hci => by simp at hci; subst hci; rfl)
    rfl (by decide) rfl ?_
  · exact fwp_monoN hWP fun () mEnd ⟨slF, ⟨regsF, R', hm⟩, hRef, hLk⟩ =>
      ⟨slF, regsF, R', hm, hRef, hLk⟩
  · dsimp only [List.map, List.zip, List.reverse]; rw [hCiName]
    refine ⟨⟨_, by framecalc using hmEnvUnf⟩,
      by decide, by decide, by decide, by decide, by decide, by decide, rfl, hRef0,
      ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩,
      lkNameMemDet_of_nat_det (fun _ _ _ h => False.elim h),
      rfl, fun i hi hst => ?_, _, by framecalc using hmEnv, ?_⟩
    · have hi1 : i = 1 := by
        cases i with | zero => simp [slots0] at hst | succ i' =>
          cases i' with | zero => rfl | succ _ => simp [slots0] at hi; omega
      subst hi1; exact ⟨.anonymous, rfl, by simp [slots0], rfl⟩
    · rw [hFind1]; intro m1 hm1
      refine dec_scalar_oneN 0x0800#64 m1 _ _ (dec_scalar_oneN 0x0800#64 m1 _ _ ?_)
      refine ⟨⟨_, by rw [lkU64Array_40_nested] at hm1; framecalc using hm1⟩,
        lkEnvSlotsRefines_erase_some hRef0 hFind1, ?_⟩
      unfold lkNestedStateAfterRollback
      let Qrest : Post [] := fun () m2 =>
        lkCps lkIndObjVecDestroySpec (0x0800#64, st + 272#64, ()) (fun () =>
        lkCps lkIndObjVecDestroySpec (0x0800#64, st + 248#64, ()) (fun () =>
        lkCps lkIndObjVecDestroySpec (0x0800#64, st + 224#64, ()) (fun () =>
        lkCps lkIndObjVecDestroySpec (0x0800#64, st + 200#64, ()) (fun () =>
        lkCps lkIndObjVecDestroySpec (0x0800#64, st + 176#64, ()) (fun () =>
        lkCps lkIndObjVecDestroySpec (0x0800#64, st + 152#64, ()) (fun () =>
        lkCps lkIndObjVecDestroySpec (0x0800#64, st + 128#64, ()) (fun () mA =>
          ∃ gn R2, (cell64 (st + 104#64) gn ⋆ R2) mA ∧
          lkCps lkDecCoreSpec (0x0800#64, gn, ()) (fun _ mB =>
            ∃ lvls R3, (cell64 (st + 96#64) lvls ⋆ R3) mB ∧
            lkCps lkDecCoreSpec (0x0800#64, lvls, ()) (fun _ =>
              lkCps lkLctxDestroySpec (0x0800#64, st + 48#64, ()) (fun () =>
                lkCps lkNgenDestroySpec (0x0800#64, st + 32#64, ()) (fun () =>
                  lkCps c0MheapFreeSpec (0x0800#64, st, ()) (fun () mEnd =>
                    ∃ regsF R', (MultiHeapInv 0x0800#64 regsF AllocMap.empty ⋆
                      lkEnvSlots 0x4100#64 (slots0.set 1 LkEnvSlot.tomb) ⋆ R') mEnd))))
              mB) mA))))))) m2
      change lkCps lkIndObjVecDestroySpec (0x0800#64, st + 296#64, ()) Qrest m1
      dsimp only [lkCps, lkIndObjVecDestroySpec]; rw [ite_eq_right h296Ne]
      refine ⟨addData, 1#64, 1#64, ?_⟩; rw [ite_eq_right haddNe]
      rw [lkU64Array_40_nested] at hm1
      refine ⟨[1#64], cAdd, rfl, by simp; omega, by omega,
        ⟨_, by framecalc using hm1⟩, dec_scalar_oneN 0x0800#64 m1 _ _ ⟨⟨_, by framecalc using hm1⟩,
        regs2, (AllocMap.empty.insert st cSt).insert addData cAdd, _, by simp [AllocMap.insert],
        by framecalc using hm1, fun regs3 m2 _ hm2 => ?_⟩⟩
      dsimp only [Qrest]
      rw [allocMap_erase_insert_selfN _ _ _
        (by simp [AllocMap.insert, AllocMap.empty, haddNeSt])] at hm2
      have hV0 : ∀ (off : BitVec 64) (F : Mem 64 → Prop) (m' : Mem 64) (Q' : Post []),
          (lkIndObjVecMem (st + off) 0#64 0#64 0#64 ⋆ F) m' →
          (∀ m'', (lkIndObjVecMem (st + off) 0#64 0#64 0#64 ⋆ F) m'' → Q' () m'') →
          lkIndObjVecDestroySpec (0x0800#64, st + off, ()) m' Q' (fun _ _ _ _ => False) := by
        intro off F m' Q' hm' hq'; dsimp only [lkIndObjVecDestroySpec]
        by_cases hv : st + off = 0#64
        · rw [ite_eq_left hv]; exact hq' m' hm'
        · rw [ite_eq_right hv]; refine ⟨0#64, 0#64, 0#64, ?_⟩
          rw [ite_eq_left rfl]; exact ⟨F, hm', hq'⟩
      refine hV0 272#64 _ m2 _ (by framecalc using hm2) fun m3 hm3 => ?_
      refine hV0 248#64 _ m3 _ (by framecalc using hm3) fun m4 hm4 => ?_
      refine hV0 224#64 _ m4 _ (by framecalc using hm4) fun m5 hm5 => ?_
      refine hV0 200#64 _ m5 _ (by framecalc using hm5) fun m6 hm6 => ?_
      refine hV0 176#64 _ m6 _ (by framecalc using hm6) fun m7 hm7 => ?_
      refine hV0 152#64 _ m7 _ (by framecalc using hm7) fun m8 hm8 => ?_
      refine hV0 128#64 _ m8 _ (by framecalc using hm8) fun m9 hm9 => ?_
      refine ⟨1#64, _, by framecalc using hm9, dec_scalar_oneN 0x0800#64 m9 _ _ ?_⟩
      refine ⟨1#64, _, by framecalc using hm9, dec_scalar_oneN 0x0800#64 m9 _ _ ?_⟩
      have h48_56 : st + 48#64 + 8#64 = st + 56#64 := by rw [BitVec.add_assoc]; rfl
      have h48_64 : st + 48#64 + 16#64 = st + 64#64 := by rw [BitVec.add_assoc]; rfl
      have h32_40 : st + 32#64 + 8#64 = st + 40#64 := by rw [BitVec.add_assoc]; rfl
      refine ⟨1#64, 0#64, 0#64, _,
        by unfold lkLocalCtxMem; rw [h48_56, h48_64]; framecalc using hm9,
        fun m10 hm10 => dec_scalar_oneN 0x0800#64 m10 _ _ ?_⟩
      unfold lkLocalCtxMem at hm10; rw [h48_56, h48_64] at hm10
      refine ⟨1#64, 0#64, _,
        by unfold lkNameGenMem; rw [h32_40]; framecalc using hm10,
        fun m11 hm11 => dec_scalar_oneN 0x0800#64 m11 _ _ ?_⟩
      unfold lkNameGenMem at hm11; rw [h32_40] at hm11
      let wsSt : List (BitVec 64) :=
        [0x0800#64, 0#64, 0x4000#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64,
         1#64, 1#64, 1#64, 0#64,
         0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
         0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
      obtain ⟨Frest, hFrest⟩ : ∃ F, (lkU64Array st wsSt ⋆ region (st + 320#64) (cSt - 320) ⋆
          (MultiHeapInv 0x0800#64 regs3 (AllocMap.empty.insert st cSt) ⋆
           lkEnvSlots 0x4100#64 (slots0.set 1 LkEnvSlot.tomb) ⋆ F)) m11 :=
        ⟨_, by dsimp only [wsSt]; rw [lkU64Array_40_nested]; framecalc using hm11⟩
      have hStReg := lkU64Array_merge_regionN st wsSt cSt hcStL (by omega) hFrest
      dsimp only [c0MheapFreeSpec]
      refine ⟨regs3, AllocMap.empty.insert st cSt,
        lkEnvSlots 0x4100#64 (slots0.set 1 LkEnvSlot.tomb) ⋆ Frest, ?_⟩
      rw [ite_eq_right hstNe]
      refine ⟨cSt, by simp [AllocMap.insert], by framecalc using hStReg,
        fun regsF mEnd _ hmEnd => ?_⟩
      rw [allocMap_erase_insert_selfN _ _ _ rfl] at hmEnd
      exact ⟨regsF, Frest, by framecalc using hmEnd⟩

abbrev NvCheckAux2NestedWpRoIndProp : Prop :=
  let Ψ : CodeSpecEnv := fun fn as bs _xs m Q _ =>
    fn = 0xA000#64 ∧ as = [i64, i64, i64, i32, i64, i64] ∧
    ∃ (heq : [i64] = bs), Q (heq ▸ (1#64, ())) m
  ∃ m0 : Mem 64,
    Func.wpRoInd RoState.empty lkIndNestedWpCertEnv Ψ
      lean__elim_nested_inductive_result__check_aux2nested_params.body
      (0x0800#64, 0x3000#64, 0x4200#64, ()) m0
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = m0)
      (fun _ _ _ _ => False)

/-- **Concrete Finite `Mem 64` Witness 3 (`check_aux2nested_params` `Func.wpRoInd`)**:
Constructs concrete finite `Mem 64` containing `LkNestedState` (`0x3000`), `LkIndTcOps` (`0x4000`,
`check_fn = 0xA000`), `nested_exprs = [0x5000]` (`0x4100`), and `orig_decl` (`0x4200`), and
executes `lean__elim_nested_inductive_result__check_aux2nested_params` via `Func.wpRoInd`
returning `(true, 0#32)`! -/
theorem nv_lk_nested_check_aux2nested_params_wpRoInd : NvCheckAux2NestedWpRoIndProp := by
  dsimp only [NvCheckAux2NestedWpRoIndProp]
  have hBase : region 0#64 0x5000 ((List.replicate 0x5000 0).At 0#64) :=
    ⟨List.replicate 0x5000 0, List.length_replicate, rfl⟩
  rw [show (0x5000 : Nat) = 0x3000 + (320 + (0x0EC0 + (56 + (0x00C8 + (8 + (0x00F8 +
      (16 + 0x0DF0))))))) from rfl] at hBase
  repeat rw [region_split (by decide)] at hBase
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x3000 = 0x3000#64 := by decide
  have ha1 : 0x3000#64 + BitVec.ofNat 64 320 + BitVec.ofNat 64 0x0EC0 = 0x4000#64 := by decide
  have ha2 : 0x4000#64 + BitVec.ofNat 64 56 + BitVec.ofNat 64 0x00C8 = 0x4100#64 := by decide
  have ha3 : 0x4100#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 0x00F8 = 0x4200#64 := by decide
  rw [ha0, ha1, ha2, ha3] at hBase
  obtain ⟨mA, hmA⟩ := sep_replace_u64_exactN
    (show (region 0x3000#64 320 ⋆ _) ((List.replicate 0x5000 0).At 0#64) by framecalc using hBase)
    [0x0800#64, 0#64, 0x5000#64, 0x4000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0x4100#64, 1#64, 1#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64] (by decide) (by decide)
  obtain ⟨mB, hmB⟩ := sep_replace_u64_exactN
    (show (region 0x4000#64 56 ⋆ _) mA by framecalc using hmA)
    [0x9000#64, 0x9008#64, 0xA000#64, 0x9018#64, 0x9020#64, 0x9028#64, 0x7000#64]
    (by decide) (by decide)
  obtain ⟨mC, hmC⟩ := sep_replace_u64_exactN
    (show (region 0x4100#64 8 ⋆ _) mB by framecalc using hmB) [0x5000#64] (by decide) (by decide)
  obtain ⟨m0, hm0⟩ := sep_replace_u64_exactN
    (show (region 0x4200#64 16 ⋆ _) mC by framecalc using hmC) [0#64, 1#64] (by decide) (by decide)
  have hOpsEq : lkU64Array 0x4000#64
      [0x9000#64, 0x9008#64, 0xA000#64, 0x9018#64, 0x9020#64, 0x9028#64, 0x7000#64] =
      lkIndTcOpsMem 0x4000#64 0x9000#64 0x9008#64 0xA000#64 0x9018#64 0x9020#64 0x9028#64
        0x7000#64 := by
    simp [lkU64Array, lkIndTcOpsMem, sep_emp]; ac_rfl
  rw [hOpsEq] at hm0; unfold lkIndTcOpsMem at hm0
  have hDeclEq : lkU64Array 0x4200#64 [0#64, 1#64] =
      (cell64 0x4200#64 0#64 ⋆ cell64 (0x4200#64 + 8#64) 1#64) := by
    simp [lkU64Array, sep_emp]
  rw [hDeclEq] at hm0
  have hStSplit : lkU64Array 0x3000#64
      [0x0800#64, 0#64, 0x5000#64, 0x4000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0x4100#64, 1#64, 1#64,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
       0#64, 0#64, 0#64] =
      (cell64 (0x3000#64 + 16#64) 0x5000#64 ⋆ cell64 (0x3000#64 + 24#64) 0x4000#64 ⋆
       cell64 (0x3000#64 + 88#64) 0#64 ⋆ cell64 (0x3000#64 + 152#64) 0x4100#64 ⋆
       cell64 (0x3000#64 + 160#64) 1#64 ⋆
       (cell64 0x3000#64 0x0800#64 ⋆ cell64 (0x3000#64 + 8#64) 0#64 ⋆
        lkU64Array (0x3000#64 + 32#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
        lkU64Array (0x3000#64 + 96#64) [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
        lkU64Array (0x3000#64 + 168#64) [1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64])) := by
    simp [lkU64Array, sep_emp]; ac_rfl
  rw [hStSplit] at hm0
  have hm0' := sep_mono (P := cell64 (0x3000#64 + 88#64) 0#64)
    (P' := cell (t := i32) (0x3000#64 + 88#64) 0#32 ⋆ cell (t := i32) (0x3000#64 + 92#64) 0#32)
    (fun _ hx => by
      have hx' := cell64_zero_split_i32_N (0x3000#64 + 88#64) hx
      rwa [show 0x3000#64 + 88#64 + 4#64 = 0x3000#64 + 92#64 by decide] at hx')
    (show (cell64 (0x3000#64 + 88#64) 0#64 ⋆ _) m0 by framecalc using hm0)
  have hDec : lkIndNestedWpCertEnv.Has "lk_dec" lkDecCoreSpec :=
    lkIndNestedWpCertEnv_has_obj (by imemN lkCoreLeanObjSpecs)
  have hLps : lkIndNestedWpCertEnv.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0) :=
    lkIndNestedWpCertEnv_has_depN (by imemN lkIndNestedDepsSpecs)
  refine ⟨m0, lean__elim_nested_inductive_result__check_aux2nested_params_wp RoState.empty
    lkIndNestedWpCertEnv _ hLps hDec _ _ _ _ ?_⟩
  refine ⟨1#64, _, by framecalc using hm0',
    0x4000#64, 0xA000#64, 0x7000#64, 0x5000#64, 0x4100#64, 1#64, 0#32, [0x5000#64],
    rfl, by decide, ⟨_, by framecalc using hm0'⟩, rfl, rfl, rfl, ?_⟩
  simp only [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
  refine dec_scalar_oneN 0x0800#64 m0 _ _ ⟨⟨_, by framecalc using hm0'⟩, rfl, rfl, rfl⟩

/-- Unified Wave 4b Phase-2 `Env/InductiveNested` certificate (`212`-fn closed `ModuleOk`,
`check_aux2nested_params` `Func.wpRoInd`, `lk_nested_state_destroy_rollback_sound`, `7` additional
`InductiveNested` WPs, and `3` concrete finite `Mem 64` non-vacuity witnesses). -/
structure LkIndNestedWpCert : Prop where
  acyclic               : lkIndNestedWpCertMod.checkAcyclicTrie = true
  fnCount               : lkIndNestedWpCertMod.fns.length = 212
  moduleOk              : ModuleOk lkIndNestedWpCertEnv lkIndNestedWpCertMod
  checkAux2NestedWpRo   : ∀ ro Γ Ψ, Γ.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0) →
    Γ.Has "lk_dec" lkDecCoreSpec → ∀ xs m Q X, lkCheckAux2NestedParamsSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__elim_nested_inductive_result__check_aux2nested_params.body xs m Q X
  nvFindAuxRecIdx       : NvFindAuxRecIdxProp
  nvNestedRollback      : NvNestedRollbackProp
  nvCheckAux2NestedWpRo : NvCheckAux2NestedWpRoIndProp

theorem lkIndNestedWpCert : LkIndNestedWpCert :=
  ⟨lkIndNestedWpCertMod_checkAcyclicTrie, lkIndNestedWpCertMod_fns_length,
   lkIndNestedWpCertMod_moduleOk, lean__elim_nested_inductive_result__check_aux2nested_params_wp,
   nv_lk_nested_find_aux_rec_idx, nv_lk_nested_state_destroy_rollback,
   nv_lk_nested_check_aux2nested_params_wpRoInd⟩

end

private theorem lkIndNestedWp_std3_bundle : True := by
  let _ := @lkIndNestedWpCertMod_fns_length
  let _ := @lkIndNestedWpCertMod_checkAcyclicTrie
  let _ := @lkIndNestedWpCertMod_moduleOk
  let _ := @lkIndNestedWpCertUnit
  let _ := @lkIndNestedWpCert
  let _ := @lk_nested_state_destroy_rollback_sound
  let _ := @lkNestedFindIdxPure_some_iff
  let _ := @lkNestedFindIdxPure_none_iff
  let _ := @lk_env_clone_for_nested_wp
  let _ := @lean__elim_nested_inductive_fn__replace_params_wp
  let _ := @lean__elim_nested_inductive_fn__instantiate_pi_params_wp
  let _ := @lean__elim_nested_inductive_fn__mk_unique_name_wp
  let _ := @lean__elim_nested_inductive_result__add_const_tracked_wp
  let _ := @lean__elim_nested_inductive_result__restore_constructor_name_wp
  let _ := @lk_env_add_inductive_wp
  let _ := @nv_lk_nested_find_aux_rec_idx
  let _ := @nv_lk_nested_state_destroy_rollback
  let _ := @nv_lk_nested_check_aux2nested_params_wpRoInd
  trivial

#assert_std3 lkIndNestedWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp

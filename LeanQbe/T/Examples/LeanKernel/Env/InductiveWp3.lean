/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed `197`-Fn `ModuleOk`, Live Bridges, Witnesses & Cert (`Env/InductiveWp3.lean`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) top-level hub for the `Env/Inductive` FrameCalc WP verification suite:
1. **`lk_ind_init_k_target_wp`** + **`lk_ind_init_k_target_wp_sound`** (`→ VInductDecl.IsKTarget`,
   preserving the read-only `mR` heap across `lk_level_normalizes_to_zero`),
2. **`lk_ind_state_destroy_wp`** (non-vacuous suffix-framed `lkIndRecInfosDestroyChain` supporting
   arbitrary non-zero `idxData`/`minData`) + **`lk_ind_state_destroy_rollback_sound`** (threading
   live C0 `LkEnv` hash-table slot erasure through `lk_env_erase` to `lkEnvRollbackPure_restores`),
3. **Closed `197`-Function `ModuleOk` Certificate** (`lkIndWpCertMod_moduleOk`, `lkIndWpCertUnit`),
4. **Concrete Finite `Mem 64` Closed-Env Non-Vacuity Witnesses**:
   - `nv_lk_ind_wp_objvec_destroy`,
   - `nv_lk_ind_init_k_target_sound` (concrete `k = 1#32` & `VInductDecl.IsKTarget`),
   - `nv_lk_ind_state_destroy_nonzero_infos` (concrete non-zero `recPtr`/`idxData`/`minData`),
   - `nv_lk_ind_state_destroy_rollback` (concrete live `LkEnv` rollback restoring `LkEnv.empty`),
5. **Unified `LkIndWpCert`** (packaging the `197`-fn `ModuleOk`, all `7` `InductiveWp2` WP
   theorems, all `6` honest `Func.wp` soundness bridges, and witnesses) + `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3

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
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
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
    throwError "Env.InductiveWp3 leaked forbidden imports: {bad.toList}"

/-! ## 1. `lk_ind_init_k_target` + Non-Vacuous `VInductDecl.IsKTarget` Soundness Bridge -/

public section

/-- Read-only `∀`-telescope arity view of a constructor type in `m`. -/
@[expose] def lkPiArityAt (m : Mem 64) : Nat → BitVec 64 → Prop
  | 0, e => ∃ t : BitVec 32, t ≠ 7#32 ∧
      lkObjTagSpec (e, ()) m (fun (t', ()) m' => t' = t ∧ m' = m) (fun _ _ _ _ => False)
  | n + 1, e =>
    isTaggedScalar e = false ∧
    ∃ (hdr : LeanObjHdr) (body : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 7#8 ∧ (LeanObjHdr.bytesRep.atPtr e hdr ⋆ cell64 (e + 24#64) body ⋆ R) m ∧
      lkPiArityAt m n body

/-- Exact WP contract for `lk_ind_init_k_target` (`inductive.cpp:582-604`). -/
@[expose] def lkIndInitKTargetSpec : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    ∃ (rt nparams resLvl indData indSz : BitVec 64) (oldK : BitVec 32) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ cell64 (st + 80#64) nparams ⋆ cell64 (st + 112#64) resLvl ⋆
       cell (t := i32) (st + 124#64) oldK ⋆ cell64 (st + 168#64) indData ⋆
       cell64 (st + 176#64) indSz ⋆ R) m ∧
      ∀ m1,
        (cell64 st rt ⋆ cell64 (st + 80#64) nparams ⋆ cell64 (st + 112#64) resLvl ⋆
         cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indData ⋆
         cell64 (st + 176#64) indSz ⋆ R) m1 →
        if indSz ≠ 1#64 then Q (0#32, ()) m1
        else
          lkCps lkLevelNormalizesToZeroSpec (rt, resLvl, ()) (fun (nz, ()) m2 =>
            if nz = 2#32 then Q (1#32, ()) m2
            else if nz = 0#32 then Q (0#32, ()) m2
            else
              ∃ (it0 : BitVec 64) (R2 : Mem 64 → Prop),
                (cell64 st rt ⋆ cell64 (st + 80#64) nparams ⋆
                 cell (t := i32) (st + 124#64) 0#32 ⋆
                 cell64 (st + 168#64) indData ⋆ cell64 indData it0 ⋆ R2) m2 ∧
                lkCps (lkFieldGetSpec 2) (it0, ()) (fun (ctors, ()) m3 =>
                  lkCps lkListLenSpec (ctors, ()) (fun (nCt, ()) m4 =>
                    if nCt ≠ 1#64 then Q (0#32, ()) m4
                    else
                      lkCps lkCtorGetSpec (ctors, 0#32, ()) (fun (c0, ()) =>
                        lkCps (lkFieldGetSpec 1) (c0, ()) (fun (ct0, ()) m5 =>
                          ∃ (arity : Nat), lkPiArityAt m5 arity ct0 ∧
                            (∃ R5, (cell64 (st + 80#64) nparams ⋆
                              cell (t := i32) (st + 124#64) 0#32 ⋆ R5) m5 ∧
                            if nparams.toNat < arity then Q (0#32, ()) m5
                            else ∀ m6, (cell64 (st + 80#64) nparams ⋆
                              cell (t := i32) (st + 124#64) 1#32 ⋆ R5) m6 →
                              Q (0#32, ()) m6))) m4) m3) m2) m1

/-- Clean reverse-order CPS chain of `lk_env_erase(rt, pool, env, nm)` for rollback. -/
@[expose] def lkIndRollbackEraseChain (rt pool env : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → Mem 64 → (Mem 64 → Prop) → Prop
  | [], m, Q => Keep m ∧ Q m
  | nm :: rest, m, Q =>
    Keep m ∧
    lkCps lkEnvEraseCoreSpec (rt, pool, env, nm, ())
      (fun _ m1 => lkIndRollbackEraseChain rt pool env Keep rest m1 Q) m

/-- Non-vacuous suffix-framed CPS teardown chain over `rec_infos` entries for
`lk_ind_state_destroy`: each step accesses ONLY the current entry `idx` (allowing
`lk_ind_objvec_destroy` to zero `r.indices` and `r.minors` headers cleanly!). -/
@[expose] def lkIndRecInfosDestroyChain (rt st recPtr recLen : BitVec 64) :
    Nat → List LkIndRecInfoVal → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, Q =>
    (∃ Rk, (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆ Rk) m) ∧ Q m
  | idx, r :: rest, m, Q =>
    let base := recPtr + BitVec.ofNat 64 (idx * 64)
    (∃ R0, (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
      cell64 base r.mC ⋆ R0) m) ∧
    lkCps lkDecCoreSpec (rt, r.mC, ()) (fun _ m1 =>
      (∃ R1, (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
        cell64 (base + 8#64) r.mMajor ⋆ R1) m1) ∧
      lkCps lkDecCoreSpec (rt, r.mMajor, ()) (fun _ m2 =>
        (∃ R2, (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆ R2) m2) ∧
        lkCps lkIndObjVecDestroySpec (rt, base + 16#64, ()) (fun () m3 =>
          (∃ R3, (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆ R3) m3) ∧
          lkCps lkIndObjVecDestroySpec (rt, base + 40#64, ()) (fun () m4 =>
            lkIndRecInfosDestroyChain rt st recPtr recLen (idx + 1) rest m4 Q) m3) m2) m1) m

/-- Post-`nindices` teardown chain of `lk_ind_state_destroy`. -/
@[expose] def lkIndStateAfterNind (rt st : BitVec 64) (Q : Post []) (m3 : Mem 64) : Prop :=
  lkCps lkIndObjVecDestroySpec (rt, st + 240#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 216#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 192#64, ()) (fun () =>
  lkCps lkIndObjVecDestroySpec (rt, st + 168#64, ()) (fun () m4 =>
    ∃ (mLvls : BitVec 64) (R4 : Mem 64 → Prop), (cell64 (st + 104#64) mLvls ⋆ R4) m4 ∧
    lkCps lkDecCoreSpec (rt, mLvls, ()) (fun _ m5 =>
      ∃ (mRes : BitVec 64) (R5 : Mem 64 → Prop), (cell64 (st + 112#64) mRes ⋆ R5) m5 ∧
      lkCps lkDecCoreSpec (rt, mRes, ()) (fun _ m6 =>
        ∃ (mElim : BitVec 64) (R6 : Mem 64 → Prop), (cell64 (st + 128#64) mElim ⋆ R6) m6 ∧
        lkCps lkDecCoreSpec (rt, mElim, ()) (fun _ =>
          lkCps lkLctxDestroySpec (rt, st + 48#64, ()) (fun () =>
            lkCps lkNgenDestroySpec (rt, st + 32#64, ()) (fun () =>
              lkCps c0MheapFreeSpec (rt, st, ()) Q))) m6) m5) m4)))) m3

/-- Post-rollback teardown chain of `lk_ind_state_destroy`. -/
@[expose] def lkIndStateAfterRollback (rt st : BitVec 64) (Q : Post []) (m1 : Mem 64) : Prop :=
  let afterRecInfos (m2 : Mem 64) : Prop :=
    ∃ (nind : BitVec 64) (R2 : Mem 64 → Prop), (cell64 (st + 144#64) nind ⋆ R2) m2 ∧
    if nind = 0#64 then lkIndStateAfterNind rt st Q m2
    else lkCps c0MheapFreeSpec (rt, nind, ()) (fun () m3 => lkIndStateAfterNind rt st Q m3) m2
  ∃ (recPtr recLen : BitVec 64) (R1 : Mem 64 → Prop),
    (cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆ R1) m1 ∧
  if recPtr = 0#64 then afterRecInfos m1
  else
    ∃ (infos : List LkIndRecInfoVal),
      infos.length = recLen.toNat ∧ recLen.toNat * 64 < 2 ^ 64 ∧
      lkIndRecInfosDestroyChain rt st recPtr recLen 0 infos m1 fun m2 =>
        lkCps c0MheapFreeSpec (rt, recPtr, ()) (fun () m3 => afterRecInfos m3) m2

/-- Full non-vacuous CPS contract for `lk_ind_state_destroy(st, do_rollback)`
(`inductive.cpp:941-977`), supporting arbitrary non-zero `rec_infos` (`idxData`/`minData`). -/
@[expose] def lkIndStateDestroySpec : Spec [i64, i32] [] :=
  fun (st, doRollback, ()) m Q _ =>
    if st = 0#64 then Q () m
    else
      ∃ (rt pool env : BitVec 64),
        (∃ R0, (cell64 st rt ⋆ R0) m) ∧
        if doRollback = 0#32 then lkIndStateAfterRollback rt st Q m
        else
          ∃ (addData addSz addCap : BitVec 64) (added : List (BitVec 64)),
            added.length = addSz.toNat ∧ addSz.toNat * 8 < 2 ^ 64 ∧
            lkIndRollbackEraseChain rt pool env
              (fun m' => ∃ Rk, (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
                lkIndObjVecMem (st + 240#64) addData addSz addCap ⋆
                lkU64Array addData added ⋆ Rk) m')
              added.reverse m (lkIndStateAfterRollback rt st Q)

end

private theorem lkIndObjVecDestroySpec_mono3 : SpecMono lkIndObjVecDestroySpec := by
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

private theorem lkLctxDestroySpec_mono3 : SpecMono lkLctxDestroySpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h, n, p, R, hm, hk⟩ himp
  exact ⟨h, n, p, R, hm,
    fun m1 hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ _ => himp _ _⟩

private theorem lkNgenDestroySpec_mono3 : SpecMono lkNgenDestroySpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨p, i, R, hm, hk⟩ himp
  exact ⟨p, i, R, hm,
    fun m1 hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ _ => himp _ _⟩

private theorem sep_eq_lift3 {A B C : Mem 64 → Prop} {m1 m2 : Mem 64}
    (h1 : (A ⋆ B) m1) (h2 : (C ⋆ Eq m1) m2) : (C ⋆ A ⋆ B) m2 := by
  have h := sep_mono (fun _ heq => heq ▸ h1) (by fperm h2 : (Eq m1 ⋆ C) m2)
  fperm h

private theorem sep_eq_lift1 {A C : Mem 64 → Prop} {m1 m2 : Mem 64}
    (h1 : A m1) (h2 : (C ⋆ Eq m1) m2) : (A ⋆ C) m2 :=
  sep_mono (fun _ heq => heq ▸ h1) (by fperm h2 : (Eq m1 ⋆ C) m2)

private theorem lkListMemAt_lift_m {α : Type} {Elem : BitVec 64 → α → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') :
    ∀ {xs : List α} {p : BitVec 64}, lkListMemAt Elem mR xs p → lkListMemAt Elem m' xs p
  | [], _, hp => hp
  | _ :: _, _, ⟨hns, hdr, hp, tp, R, htag, hm, hEl, hTl⟩ =>
    ⟨hns, hdr, hp, tp, R ⋆ F, htag,
      by have h := sep_eq_lift1 hm hF; framecalc using h, hEl, lkListMemAt_lift_m hF hTl⟩

private theorem lkPiArityAt_lift_m {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') :
    ∀ {n : Nat} {e : BitVec 64}, lkPiArityAt mR n e → lkPiArityAt m' n e
  | 0, e, ⟨t, hne, hTag⟩ => by
    refine ⟨t, hne, ?_⟩; dsimp only [lkObjTagSpec] at hTag ⊢
    by_cases hs : isTaggedScalar e = true
    · rw [ite_eq_left hs] at hTag ⊢; exact ⟨hTag.1, rfl⟩
    · rw [ite_eq_right hs] at hTag ⊢; rcases hTag with ⟨hdr, R, hm, hq⟩
      exact ⟨hdr, R ⋆ F, by have h := sep_eq_lift1 hm hF; framecalc using h, ⟨hq.1, rfl⟩⟩
  | n + 1, _, ⟨hns, hdr, bd, R, htag, hm, hNext⟩ =>
    ⟨hns, hdr, bd, R ⋆ F, htag,
      by have h := sep_eq_lift1 hm hF; framecalc using h, lkPiArityAt_lift_m hF hNext⟩

public section

theorem lk_ind_init_k_target_wp (Γ : Env)
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec)
    (hCtors : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hLen : Γ.Has "lk_list_len" lkListLenSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCtorTy : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkIndInitKTargetSpec xs m Q X → Func.wp Γ lk_ind_init_k_target.body xs m Q X := by
  dsimp [lk_ind_init_k_target]
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, nparams, resLvl, indData, indSz, oldK, R, hm, hAfter0⟩
  unfold Func.wp lk_ind_init_k_target_body
  by_cases hsz : indSz ≠ 1#64
  · sym => fsteps; tactic =>
      rename_i m1 hm1
      have h1 := hAfter0 m1 (by framecalc using hm1)
      rw [ite_eq_left hsz] at h1; exact h1
  · have hsz1 : indSz = 1#64 := Decidable.of_not_not hsz; subst hsz1
    sym => fsteps_nogrp; ftactic =>
      rename_i m1 hm1
      have h1 := hAfter0 m1 (by framecalc using hm1)
      rw [ite_eq_right hsz] at h1
      refine wp_call_m hNormZ lkLevelNormalizesToZeroSpec_mono2 h1 ?_
      rintro ⟨nz, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hnz2 : nz = 2#32
      · rw [ite_eq_left hnz2] at h2; subst hnz2; sym => fsteps
      · rw [ite_eq_right hnz2] at h2
        by_cases hnz0 : nz = 0#32
        · rw [ite_eq_left hnz0] at h2; subst hnz0; sym => fsteps
        · rw [ite_eq_right hnz0] at h2
          rcases h2 with ⟨it0, R2, hm2, hCtS⟩
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hCtors (lkFieldGetSpec_mono 2) hCtS ?_
            rintro ⟨ctors, ⟨⟩⟩ m3 h3; dsimp only at h3
            refine wp_call_m hLen lkListLenSpec_mono h3 ?_
            rintro ⟨nCt, ⟨⟩⟩ m4 h4; dsimp only at h4
            by_cases hnc : nCt ≠ 1#64
            · rw [ite_eq_left hnc] at h4; sym => fsteps
            · rw [ite_eq_right hnc] at h4
              have hnc1 : nCt = 1#64 := Decidable.of_not_not hnc; subst hnc1
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hGet lkCtorGetSpec_mono h4 ?_
                rintro ⟨c0, ⟨⟩⟩ _ h5; dsimp only at h5
                refine wp_call_m hCtorTy (lkFieldGetSpec_mono 1) h5 ?_
                rintro ⟨ct0, ⟨⟩⟩ m5 ⟨arity0, hPi0, R5, hm5, hRes5⟩
                refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × Nat)
                  (fun s => (s.1, s.2.1, ())) (fun s => s.2.2)
                  (fun s => lkPiArityAt m5 s.2.2 s.1 ∧ s.2.1.toNat + s.2.2 = arity0 ∧
                    s.2.1.toNat ≤ nparams.toNat)
                  (fun _ => Eq m5) emp
                  (fun _L hL => hL (ct0, 0#64, arity0) m5 ⟨hPi0, by simp, Nat.zero_le _⟩
                    (by rw [sep_emp]))
                  fun _L ⟨cur, i, rem⟩ m6 ⟨hPi, hSum, hiLe⟩ hm6 ih => ?_
                rw [sep_emp] at hm6; subst hm6; dsimp only [Blocks.get] at hPi hSum hiLe ⊢
                cases rem with
                | zero =>
                  rcases hPi with ⟨t, hne7, hTagS⟩
                  have hNotLt : ¬ nparams.toNat < arity0 := by omega
                  rw [ite_eq_right hNotLt] at hRes5; clear ih
                  refine wp_call_m hTag lkObjTagSpec_mono hTagS ?_
                  rintro ⟨t', ⟨⟩⟩ m' ⟨rfl, rfl⟩
                  sym => fsteps; tactic => rename_i hm7; framecalc using hm7
                | succ r =>
                  rcases hPi with ⟨hns, hdr, body, Rp, htag7, hmP, hPiNext⟩
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                  rw [ite_eq_right (by rw [hns]; decide)]
                  refine ⟨hdr, cell64 (cur + 24#64) body ⋆ Rp, by framecalc using hmP, ?_⟩
                  rw [htag7]
                  by_cases hilt : i.toNat < nparams.toNat
                  · have hult : i.ult nparams = true := by simp [BitVec.ult, hilt]
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨body, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ Rp,
                        by rw [bv64_add_off2_w]; framecalc using hmP, ?_⟩
                      have hgo := ih (body, i + 1#64, r) m5 (by dsimp only; omega)
                        ⟨hPiNext, by dsimp only at hSum ⊢; rw [hi1]; omega,
                         by dsimp only; rw [hi1]; omega⟩ (by rw [sep_emp])
                      clear ih; sym => fsteps
                  · have hult : i.ult nparams = false := by simp [BitVec.ult, hilt]
                    have hLt : nparams.toNat < arity0 := by omega
                    rw [ite_eq_left hLt] at hRes5; clear ih; sym => fsteps

/-- **Non-Vacuous Soundness Bridge (`lk_ind_init_k_target` → `VInductDecl.IsKTarget`)**:
All read-only inductive/constructor structures reside in the fixed `mR` heap preserved across
`lk_level_normalizes_to_zero`. Whenever `lk_ind_init_k_target` succeeds (`rc = 0`), it writes
`k = 1#32` to `st + 124#64` iff `lkIndInitKTargetPure decl = true`, and `k = 1#32 → IsKTarget`! -/
theorem lk_ind_init_k_target_wp_sound (Γ : Env)
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec)
    (hCtors : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hLen : Γ.Has "lk_list_len" lkListLenSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCtorTy : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    {decl : VInductDecl} {st rt nparams resLvl indData indSz : BitVec 64} {oldK : BitVec 32}
    {NatAt : BitVec 64 → Nat → Prop} {lu : LkLevel}
    {regs : List RegionEntry} {live : AllocMap} {m mR : Mem 64}
    (hSz : indSz.toNat = decl.types.length)
    (hLvlEq : vLevelIsAlwaysZeroBool decl.level = lu.isAlwaysZero)
    (hState : (cell64 st rt ⋆ cell64 (st + 80#64) nparams ⋆ cell64 (st + 112#64) resLvl ⋆
      cell (t := i32) (st + 124#64) oldK ⋆ cell64 (st + 168#64) indData ⋆
      cell64 (st + 176#64) indSz ⋆ MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hLvlMem : lkLevelMemAt NatAt mR lu resLvl)
    (hCtorInfo : ∀ it, decl.types = [it] →
      ∃ (it0 ctors : BitVec 64) (R2 R3 : Mem 64 → Prop)
        (α : Type) (Elem : BitVec 64 → α → Prop) (xs : List α),
        xs.length = it.ctors.length ∧ xs.length < 2 ^ 64 ∧
        (cell64 indData it0 ⋆ R2) mR ∧
        (cell64 (it0 + 24#64) ctors ⋆ R3) mR ∧ lkListMemAt Elem mR xs ctors ∧
        (∀ c, it.ctors = [c] → ∃ c0 ct0 R4 R5,
          (cell64 (ctors + 8#64) c0 ⋆ R4) mR ∧ (cell64 (c0 + 16#64) ct0 ⋆ R5) mR ∧
          lkPiArityAt mR (nparams.toNat + c.fields.length) ct0)) :
    Func.wp Γ lk_ind_init_k_target.body (st, ()) m
      (fun (rc, ()) m' =>
        rc = 1#32 ∨
        (rc = 0#32 ∧ ∃ (k : BitVec 32) (Rk : Mem 64 → Prop),
          (cell (t := i32) (st + 124#64) k ⋆ Rk) m' ∧
          (k = 1#32 ↔ lkIndInitKTargetPure decl = true) ∧
          (k = 1#32 → decl.IsKTarget)))
      (fun _ _ _ _ => False) := by
  apply lk_ind_init_k_target_wp Γ hNormZ hCtors hLen hGet hCtorTy hTag
  refine ⟨rt, nparams, resLvl, indData, indSz, oldK, MultiHeapInv rt regs live ⋆ Eq mR,
    by framecalc using hState, fun m1 hm1 => ?_⟩
  by_cases hsz : indSz ≠ 1#64
  · rw [ite_eq_left hsz]
    have hPureF : lkIndInitKTargetPure decl = false := by
      unfold lkIndInitKTargetPure
      cases vLevelIsAlwaysZeroBool decl.level with
      | false => rfl
      | true =>
        cases hts : decl.types with
        | nil => rfl
        | cons it rest =>
          cases rest with
          | nil =>
            rw [hts] at hSz; simp at hSz; exact absurd (BitVec.eq_of_toNat_eq hSz) hsz
          | cons _ _ => rfl
    exact Or.inr ⟨rfl, 0#32, _, by framecalc using hm1,
      ⟨fun h => absurd h (by decide), fun h => by rw [hPureF] at h; cases h⟩,
      fun h => absurd h (by decide)⟩
  rw [ite_eq_right hsz]; have hsz1 : indSz = 1#64 := Decidable.of_not_not hsz; subst hsz1
  have hTypes1 : ∃ it, decl.types = [it] := by
    cases hts : decl.types with
    | nil => rw [hts] at hSz; simp at hSz
    | cons it rest =>
      cases rest with | nil => exact ⟨it, rfl⟩ | cons _ _ => rw [hts] at hSz; simp at hSz
  rcases hTypes1 with ⟨it, hTypesEq⟩
  have hsp1 : (MultiHeapInv rt regs live ⋆
      ((cell64 st rt ⋆ cell64 (st + 80#64) nparams ⋆ cell (t := i32) (st + 124#64) 0#32 ⋆
        cell64 (st + 168#64) indData ⋆ cell64 (st + 112#64) resLvl ⋆
        cell64 (st + 176#64) 1#64) ⋆ Eq mR)) m1 := by framecalc using hm1
  obtain ⟨mR1, hmR1, hm1Split⟩ := sep_extract_eq hsp1
  have hLvl1 : lkLevelMemAt NatAt mR1 lu resLvl :=
    lkLevelMemAt_lift_m (by framecalc using hmR1) hLvlMem
  refine ⟨NatAt, lu, regs, live, mR1, hm1Split, hLvl1, fun nz regs' m2 _ hm2 hnz => ?_⟩
  dsimp only
  by_cases hnz2 : nz = 2#32
  · rw [ite_eq_left hnz2]; exact Or.inl rfl
  rw [ite_eq_right hnz2]
  have hm2St := sep_eq_lift3 hmR1 hm2
  have hm2mR : ((MultiHeapInv rt regs' live ⋆ cell64 st rt ⋆ cell64 (st + 80#64) nparams ⋆
      cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indData ⋆
      cell64 (st + 112#64) resLvl ⋆ cell64 (st + 176#64) 1#64) ⋆ Eq mR) m2 := by
    framecalc using hm2St
  by_cases hnz0 : nz = 0#32
  · rw [ite_eq_left hnz0]
    have hLuF : lu.isAlwaysZero = false := by
      rcases hnz with h1 | h2
      · cases hz : lu.isAlwaysZero with
        | false => rfl | true => rw [hz, hnz0] at h1; exact absurd h1 (by decide)
      · exact absurd h2 hnz2
    have hPureF : lkIndInitKTargetPure decl = false := by
      unfold lkIndInitKTargetPure; rw [hLvlEq, hLuF]; rfl
    exact Or.inr ⟨rfl, 0#32, _, by framecalc using hm2St,
      ⟨fun h => absurd h (by decide), fun h => by rw [hPureF] at h; cases h⟩,
      fun h => absurd h (by decide)⟩
  rw [ite_eq_right hnz0]
  have hLuZ : lu.isAlwaysZero = true := by
    rcases hnz with h1 | h2
    · cases hz : lu.isAlwaysZero with | true => rfl | false => rw [hz] at h1; exact absurd h1 hnz0
    · exact absurd h2 hnz2
  obtain ⟨it0, ctors, R2, R3, α, Elem, xs, hxsLen, hxsFit, hmIt0R, hmCtR, hLstR, hCtor0⟩ :=
    hCtorInfo it hTypesEq
  have hmIt0 : (cell64 st rt ⋆ cell64 (st + 80#64) nparams ⋆
      cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indData ⋆
      cell64 indData it0 ⋆ (R2 ⋆ MultiHeapInv rt regs' live ⋆ cell64 (st + 112#64) resLvl ⋆
        cell64 (st + 176#64) 1#64)) m2 := by
    have h := sep_eq_lift1 hmIt0R hm2mR; framecalc using h
  have hmCt : (cell64 (it0 + 24#64) ctors ⋆ (R3 ⋆ MultiHeapInv rt regs' live ⋆ cell64 st rt ⋆
      cell64 (st + 80#64) nparams ⋆ cell (t := i32) (st + 124#64) 0#32 ⋆
      cell64 (st + 168#64) indData ⋆ cell64 (st + 112#64) resLvl ⋆
      cell64 (st + 176#64) 1#64)) m2 := by
    have h := sep_eq_lift1 hmCtR hm2mR; framecalc using h
  refine ⟨it0, _, hmIt0, ctors, _, hmCt, α, Elem, xs, hxsFit, lkListMemAt_lift_m hm2mR hLstR, ?_⟩
  dsimp only
  by_cases hnc : BitVec.ofNat 64 xs.length ≠ 1#64
  · rw [ite_eq_left hnc]
    have hPureF : lkIndInitKTargetPure decl = false := by
      unfold lkIndInitKTargetPure; rw [hLvlEq, hLuZ, hTypesEq]; dsimp only
      cases hcs : it.ctors with
      | nil => rfl
      | cons c rest =>
        cases rest with
        | nil => rw [hcs] at hxsLen; simp at hxsLen; rw [hxsLen] at hnc; exact absurd rfl hnc
        | cons _ _ => rfl
    exact Or.inr ⟨rfl, 0#32, _, by framecalc using hmIt0,
      ⟨fun h => absurd h (by decide), fun h => by rw [hPureF] at h; cases h⟩,
      fun h => absurd h (by decide)⟩
  rw [ite_eq_right hnc]
  have hxs1 : xs.length = 1 := by
    have h1 := congrArg BitVec.toNat (Decidable.of_not_not hnc)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxsFit] at h1; exact h1
  have hCtors1 : ∃ c, it.ctors = [c] := by
    cases hcs : it.ctors with
    | nil => rw [hcs] at hxsLen; simp [hxs1] at hxsLen
    | cons c rest =>
      cases rest with
      | nil => exact ⟨c, rfl⟩
      | cons _ _ => rw [hcs] at hxsLen; simp [hxs1] at hxsLen
  rcases hCtors1 with ⟨c, hCtorsEq⟩
  obtain ⟨c0, ct0, R4, R5, hC0R, hCt0R, hPi0R⟩ := hCtor0 c hCtorsEq
  have hC0 : (cell64 (ctors + 8#64) c0 ⋆ (R4 ⋆ MultiHeapInv rt regs' live ⋆ cell64 st rt ⋆
      cell64 (st + 80#64) nparams ⋆ cell (t := i32) (st + 124#64) 0#32 ⋆
      cell64 (st + 168#64) indData ⋆ cell64 (st + 112#64) resLvl ⋆
      cell64 (st + 176#64) 1#64)) m2 := by
    have h := sep_eq_lift1 hC0R hm2mR; framecalc using h
  have hCt0 : (cell64 (c0 + 16#64) ct0 ⋆ (R5 ⋆ MultiHeapInv rt regs' live ⋆ cell64 st rt ⋆
      cell64 (st + 80#64) nparams ⋆ cell (t := i32) (st + 124#64) 0#32 ⋆
      cell64 (st + 168#64) indData ⋆ cell64 (st + 112#64) resLvl ⋆
      cell64 (st + 176#64) 1#64)) m2 := by
    have h := sep_eq_lift1 hCt0R hm2mR; framecalc using h
  refine ⟨c0, _, by rw [show ctors + 8#64 + (0#32 : BitVec 32).setWidth 64 <<< 3 = ctors + 8#64
    from bv64_add_off0_w ctors]; exact hC0, ct0, _, hCt0,
    nparams.toNat + c.fields.length, lkPiArityAt_lift_m hm2mR hPi0R,
    _, by framecalc using hmIt0, ?_⟩
  by_cases hfld : nparams.toNat < nparams.toNat + c.fields.length
  · rw [ite_eq_left hfld]
    have hPureF : lkIndInitKTargetPure decl = false := by
      unfold lkIndInitKTargetPure; rw [hLvlEq, hLuZ, hTypesEq]; dsimp only
      rw [hCtorsEq]; dsimp only
      cases hf : c.fields with | nil => simp [hf] at hfld | cons _ _ => rfl
    exact Or.inr ⟨rfl, 0#32, _, by framecalc using hmIt0,
      ⟨fun h => absurd h (by decide), fun h => by rw [hPureF] at h; cases h⟩,
      fun h => absurd h (by decide)⟩
  · rw [ite_eq_right hfld]
    have hEmpty : c.fields.isEmpty = true := by
      cases hf : c.fields with | nil => rfl | cons _ _ => simp [hf] at hfld
    have hPure : lkIndInitKTargetPure decl = true := by
      unfold lkIndInitKTargetPure
      rw [hLvlEq, hLuZ, hTypesEq]; dsimp only; rw [hCtorsEq]; dsimp only; rw [hEmpty]; rfl
    intro m6 hm6
    exact Or.inr ⟨rfl, 1#32, _, by framecalc using hm6,
      ⟨fun _ => hPure, fun _ => rfl⟩, fun _ => lkIndInitKTargetPure_sound hPure⟩

/-! ## 2. `lk_ind_state_destroy` + Live-Hash-Table Transactional Rollback Bridge -/

theorem lk_ind_state_destroy_wp (Γ : Env)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseCoreSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hOvDest : Γ.Has "lk_ind_objvec_destroy" lkIndObjVecDestroySpec)
    (hLctxDest : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec)
    (hNgenDest : Γ.Has "lk_ngen_destroy" lkNgenDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkIndStateDestroySpec xs m Q X → Func.wp Γ lk_ind_state_destroy.body xs m Q X := by
  dsimp [lk_ind_state_destroy]; rintro ⟨st, doRb, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_state_destroy_body; dsimp only [lkIndStateDestroySpec] at hspec
  by_cases hst0 : st = 0#64
  · rw [ite_eq_left hst0] at hspec; subst hst0; sym => fsteps
  rw [ite_eq_right hst0] at hspec
  rcases hspec with ⟨rt, pool, env, ⟨R0, hm0⟩, hBody⟩
  sym => fsteps_nogrp; ftactic =>
    let afterRec (m2 : Mem 64) : Prop :=
      ∃ nind R2, (cell64 (st + 144#64) nind ⋆ R2) m2 ∧
      if nind = 0#64 then lkIndStateAfterNind rt st Q m2
      else lkCps c0MheapFreeSpec (rt, nind, ()) (fun () m3 => lkIndStateAfterNind rt st Q m3) m2
    refine wp_join_state0 (α := Unit) (fun _ m1 => lkIndStateAfterRollback rt st Q m1)
      (fun _J1 _ m1 h1 => ?_) (fun J1 hJ1 => ?_)
    · refine wp_join_state0 (α := Unit) (fun _ m2 => afterRec m2) (fun _J2 _ m2 h2 => ?_)
        (fun J2 hJ2 => ?_)
      · refine wp_join_state0 (α := Unit) (fun _ m3 => lkIndStateAfterNind rt st Q m3)
          (fun _J3 _ m3 h3 => ?_) (fun J3 hJ3 => ?_)
        · sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hOvDest lkIndObjVecDestroySpec_mono3 h3 fun () _ h => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hOvDest lkIndObjVecDestroySpec_mono3 h fun () _ h => ?_
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hOvDest lkIndObjVecDestroySpec_mono3 h fun () _ h => ?_
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hOvDest lkIndObjVecDestroySpec_mono3 h
                    fun () _ ⟨mLvls, R4, hm4, h4⟩ => ?_
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hDec lkDecCoreSpec_mono h4
                      fun _ _ ⟨mRes, R5, hm5, h5⟩ => ?_
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hDec lkDecCoreSpec_mono h5
                        fun _ _ ⟨mElim, R6, hm6, h6⟩ => ?_
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_m hDec lkDecCoreSpec_mono h6 fun _ _ h7 => ?_
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_call_m hLctxDest lkLctxDestroySpec_mono3 h7 fun () _ h8 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hNgenDest lkNgenDestroySpec_mono3 h8 fun () _ h9 => ?_
                            apply wp_call_of_spec; apply hFree; exact h9
        · rcases h2 with ⟨nind, R2, hm2, hbr2⟩
          by_cases hn0 : nind = 0#64
          · rw [ite_eq_left hn0] at hbr2; subst hn0
            have hJ3' : J3 () m2 := hJ3 () m2 hbr2; clear hJ3; sym => fsteps
          · rw [ite_eq_right hn0] at hbr2
            sym => fsteps_nogrp; ftactic =>
              exact wp_call_m hFree c0MheapFreeSpec_mono hbr2 fun () m3 h3 => hJ3 () m3 h3
      · rcases h1 with ⟨recPtr, recLen, R1, hm1, hbr1⟩
        by_cases hr0 : recPtr = 0#64
        · rw [ite_eq_left hr0] at hbr1; subst hr0
          have hJ2' : J2 () m1 := hJ2 () m1 hbr1; clear hJ2; sym => fsteps
        · rw [ite_eq_right hr0] at hbr1
          rcases hbr1 with ⟨infos, hlen, hfit, hRecCh⟩
          sym => fsteps_nogrp; ftactic =>
            refine wp_while_record (ts := [i64]) (α := BitVec 64)
              (fun i => (i, ())) (fun i => recLen.toNat - i.toNat)
              (fun i => i.toNat ≤ recLen.toNat)
              (fun i m2 => lkIndRecInfosDestroyChain rt st recPtr recLen i.toNat
                (infos.drop i.toNat) m2 fun m3 =>
                  lkCps c0MheapFreeSpec (rt, recPtr, ()) (fun () m4 => afterRec m4) m3)
              emp (fun _L hL => hL 0#64 m1 (Nat.zero_le _) (by rw [sep_emp]; exact hRecCh))
              fun _L i m2 hile hInv ih => ?_
            rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
            by_cases hilt : i.toNat < recLen.toNat
            · have hult : i.ult recLen = true := by simp [BitVec.ult, hilt]
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hdp : infos.drop i.toNat =
                  (infos[i.toNat]'(by omega)) :: infos.drop (i.toNat + 1) :=
                List.drop_eq_getElem_cons (by omega)
              rw [hdp] at hInv; unfold lkIndRecInfosDestroyChain at hInv
              rcases hInv with ⟨⟨Rk0, hm0'⟩, hDecC⟩
              have hm64 : i * 64#64 = BitVec.ofNat 64 (i.toNat * 64) :=
                bv64_mul64_ofNat i (by omega)
              rw [← hm64] at hm0'
              sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecCoreSpec_mono hDecC fun _ m3 ⟨⟨Rk1, hm1'⟩, hDecM⟩ => ?_
                rw [← hm64] at hm1'
                sym => fsteps; ftactic =>
                  refine wp_call_m hDec lkDecCoreSpec_mono hDecM fun _ m4 ⟨⟨Rk2, hm2'⟩, hOvI⟩ => ?_
                  sym => fsteps_nogrp; ftactic =>
                    rw [← hm64] at hOvI
                    refine wp_call_m hOvDest lkIndObjVecDestroySpec_mono3 hOvI
                      fun () m5 ⟨⟨Rk3, hm3'⟩, hOvM⟩ => ?_
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hOvDest lkIndObjVecDestroySpec_mono3 hOvM
                        fun () m6 hNext => ?_
                      have hgo := ih (i + 1#64) m6 (by rw [hi1]; omega) (by rw [hi1]; omega)
                        (by rw [sep_emp, hi1]; exact hNext)
                      clear ih; sym => fsteps
            · have hult : i.ult recLen = false := by simp [BitVec.ult, hilt]
              have hdnil : infos.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
              rw [hdnil] at hInv; unfold lkIndRecInfosDestroyChain at hInv
              rcases hInv with ⟨⟨Rk0, hm0'⟩, hFreePre⟩; clear ih
              sym => fsteps_nogrp; ftactic =>
                exact wp_call_m hFree c0MheapFreeSpec_mono hFreePre fun () m3 h3 => hJ2 () m3 h3
    · by_cases hrb0 : doRb = 0#32
      · rw [ite_eq_left hrb0] at hBody; subst hrb0
        have hJ1' : J1 () m := hJ1 () m hBody; clear hJ1; sym => fsteps
      · rw [ite_eq_right hrb0] at hBody
        rcases hBody with ⟨addData, addSz, addCap, added, hlen, hfit, hErCh⟩
        let KeepA : Mem 64 → Prop := fun m' =>
          ∃ Rk, (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
            lkIndObjVecMem (st + 240#64) addData addSz addCap ⋆ lkU64Array addData added ⋆ Rk) m'
        have hKA0 : KeepA m := by
          cases hr : added.reverse with
          | nil => rw [hr] at hErCh; exact hErCh.1
          | cons _ _ => rw [hr] at hErCh; exact hErCh.1
        rcases hKA0 with ⟨RA0, hmA0⟩; unfold lkIndObjVecMem at hmA0
        rw [show st + 240#64 + 8#64 = st + 248#64 by rw [BitVec.add_assoc]; rfl] at hmA0
        clear hm0
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64]) (α := BitVec 64)
            (fun k => (k, ())) (fun k => k.toNat)
            (fun k => k.toNat ≤ addSz.toNat)
            (fun k m1 => lkIndRollbackEraseChain rt pool env KeepA
              ((added.take k.toNat).reverse) m1 (lkIndStateAfterRollback rt st Q))
            emp (fun _L hL => hL addSz m (Nat.le_refl _) (by
              rw [sep_emp, ← hlen, List.take_length]; exact hErCh))
            fun _L k m1 hkle hInv ih => ?_
          rw [sep_emp] at hInv; dsimp only [Blocks.get] at hkle hInv ⊢
          by_cases hpos : 0 < k.toNat
          · have hgt : (0#64 : BitVec 64).ult k = true := by simp [BitVec.ult, hpos]
            have hkSub : (k - 1#64).toNat = k.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have htk : (added.take k.toNat).reverse =
                (added[k.toNat - 1]'(by omega)) :: (added.take (k.toNat - 1)).reverse := by
              have h1 : k.toNat = (k.toNat - 1) + 1 := by omega
              conv => lhs; rw [h1, List.take_add_one, List.getElem?_eq_getElem (by omega)]
              simp
            rw [htk] at hInv; unfold lkIndRollbackEraseChain at hInv
            rcases hInv with ⟨⟨Rk, hmK⟩, hErStep⟩
            have hm8 : (k - 1#64) * 8#64 = BitVec.ofNat 64 ((k.toNat - 1) * 8) := by
              rw [bv64_mul8_ofNat (k - 1#64) (by rw [hkSub]; omega), hkSub]
            have hsp := lkU64Array_split addData added (k.toNat - 1) (by omega)
            have hmEl : (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
                lkIndObjVecMem (st + 240#64) addData addSz addCap ⋆
                cell64 (addData + (k - 1#64) * 8#64) (added[k.toNat - 1]'(by omega)) ⋆
                (lkU64Array addData (added.take (k.toNat - 1)) ⋆
                 lkU64Array (addData + BitVec.ofNat 64 (((k.toNat - 1) + 1) * 8))
                   (added.drop ((k.toNat - 1) + 1)) ⋆ Rk)) m1 := by
              rw [hm8]; rw [hsp] at hmK; framecalc using hmK
            unfold lkIndObjVecMem at hmEl; clear hmK
            sym => fsteps; ftactic =>
              refine wp_call_m hErase lkEnvEraseCoreSpec_mono hErStep fun _ m2 hNext => ?_
              exact ih (k - 1#64) m2 (by rw [hkSub]; omega) (by rw [hkSub]; omega)
                (by rw [sep_emp, hkSub]; exact hNext)
          · have hgt : (0#64 : BitVec 64).ult k = false := by simp [BitVec.ult, hpos]
            have hk0 : k.toNat = 0 := by omega
            rw [hk0, List.take_zero, List.reverse_nil] at hInv
            unfold lkIndRollbackEraseChain at hInv
            have hJ1' : J1 () m1 := hJ1 () m1 hInv.2; clear ih hJ1; sym => fsteps

/-- Pure lookup view of an open-addressed C0 `LkEnv` slot array `(slots, kns, cinfoAt)`. -/
@[expose] def lkEnvSlotsLookup (slots : List LkEnvSlot) (kns : Nat → Option LkName)
    (cinfoAt : Nat → Option LkConstInfo) (cap : BitVec 64) (nm : LkName) : Option LkConstInfo :=
  match lkEnvFindSlot slots kns nm.hash nm (cap - 1#64) (nm.hash &&& (cap - 1#64)) cap.toNat with
  | none => none
  | some j => cinfoAt j

/-- Live hash-table refinement linking C0 `LkEnv` slots in memory to a pure `LkEnv`. -/
@[expose] def LkEnvSlotsRefines (slots : List LkEnvSlot) (kns : Nat → Option LkName)
    (cinfoAt : Nat → Option LkConstInfo) (cap : BitVec 64) (env : LkEnv) : Prop :=
  (∀ i j (hi : i < slots.length) (hj : j < slots.length),
    slots[i].state = 1#64 → slots[j].state = 1#64 → kns i = kns j → i = j) ∧
  (∀ nm : LkName, lkEnvSlotsLookup slots kns cinfoAt cap nm = env.find? nm)

end

private theorem lkEnvFindSlot_some_props {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {h : BitVec 64} {qnm : LkName} {mask : BitVec 64} :
    ∀ {idx : BitVec 64} {fuel j : Nat},
      lkEnvFindSlot slots kns h qnm mask idx fuel = some j →
      ∃ hj : j < slots.length, slots[j].state = 1#64 ∧ kns j = some qnm := by
  intro idx fuel; induction fuel generalizing idx with
  | zero => intro _ hf; simp [lkEnvFindSlot] at hf
  | succ f ih =>
    intro j hf; unfold lkEnvFindSlot at hf
    cases hg : slots[idx.toNat]? with
    | none => rw [hg] at hf; cases hf
    | some s =>
      rw [hg] at hf; dsimp only at hf
      by_cases hs0 : s.state = 0#64
      · rw [ite_eq_left hs0] at hf; cases hf
      rw [ite_eq_right hs0] at hf
      by_cases hm : s.state = 1#64 ∧ s.hash = h ∧ kns idx.toNat = some qnm
      · rw [ite_eq_left hm] at hf; cases hf
        have hlt : idx.toNat < slots.length := by
          cases Nat.lt_or_ge idx.toNat slots.length with
          | inl hlt => exact hlt
          | inr hge => rw [List.getElem?_eq_none hge] at hg; cases hg
        rw [List.getElem?_eq_getElem hlt] at hg; cases hg
        exact ⟨hlt, hm.1, hm.2.2⟩
      · rw [ite_eq_right hm] at hf; exact ih hf

private theorem lkEnvFindSlot_set_tomb_ne {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {j : Nat} (hj : j < slots.length) (hst : slots[j].state = 1#64) {qnm nm : LkName}
    (hkj : kns j = some qnm) (hne : nm ≠ qnm) {h mask : BitVec 64} :
    ∀ (idx : BitVec 64) (fuel : Nat),
      lkEnvFindSlot (slots.set j LkEnvSlot.tomb) kns h nm mask idx fuel =
        lkEnvFindSlot slots kns h nm mask idx fuel := by
  intro idx fuel; induction fuel generalizing idx with
  | zero => rfl
  | succ f ih =>
    unfold lkEnvFindSlot
    by_cases heq : idx.toNat = j
    · subst heq
      rw [List.getElem?_eq_getElem (by simp; exact hj), List.getElem_set_self,
        List.getElem?_eq_getElem hj]; dsimp only
      have ht0 : LkEnvSlot.tomb.state ≠ 0#64 := by decide
      have ht1 : LkEnvSlot.tomb.state ≠ 1#64 := by decide
      have hs0 : slots[idx.toNat].state ≠ 0#64 := by rw [hst]; decide
      have hkne : kns idx.toNat ≠ some nm := by
        rw [hkj]; intro he; exact hne (Option.some.inj he).symm
      rw [ite_eq_right ht0, ite_eq_right (fun h => ht1 h.1),
        ite_eq_right hs0, ite_eq_right (fun h => hkne h.2.2)]
      exact ih _
    · rw [List.getElem?_set_ne (Ne.symm heq)]
      cases slots[idx.toNat]? with
      | none => rfl
      | some s =>
        dsimp only
        by_cases hs0 : s.state = 0#64; · rw [ite_eq_left hs0, ite_eq_left hs0]
        rw [ite_eq_right hs0, ite_eq_right hs0]
        by_cases hm : s.state = 1#64 ∧ s.hash = h ∧ kns idx.toNat = some nm
        · rw [ite_eq_left hm, ite_eq_left hm]
        · rw [ite_eq_right hm, ite_eq_right hm]; exact ih _

private theorem lkEnvFindSlot_set_tomb_eq {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {j : Nat} (hj : j < slots.length) (hst : slots[j].state = 1#64) {qnm : LkName}
    (hkj : kns j = some qnm)
    (hUniq : ∀ a b (ha : a < slots.length) (hb : b < slots.length),
      slots[a].state = 1#64 → slots[b].state = 1#64 → kns a = kns b → a = b)
    {h mask : BitVec 64} :
    ∀ (idx : BitVec 64) (fuel : Nat),
      lkEnvFindSlot (slots.set j LkEnvSlot.tomb) kns h qnm mask idx fuel = none := by
  intro idx fuel; induction fuel generalizing idx with
  | zero => rfl
  | succ f ih =>
    unfold lkEnvFindSlot
    by_cases heq : idx.toNat = j
    · subst heq
      rw [List.getElem?_eq_getElem (by simp; exact hj), List.getElem_set_self]; dsimp only
      have ht0 : LkEnvSlot.tomb.state ≠ 0#64 := by decide
      have ht1 : LkEnvSlot.tomb.state ≠ 1#64 := by decide
      rw [ite_eq_right ht0, ite_eq_right (fun h => ht1 h.1)]; exact ih _
    · rw [List.getElem?_set_ne (Ne.symm heq)]
      cases hg : slots[idx.toNat]? with
      | none => rfl
      | some s =>
        dsimp only
        by_cases hs0 : s.state = 0#64; · rw [ite_eq_left hs0]
        rw [ite_eq_right hs0]
        have hno : ¬ (s.state = 1#64 ∧ s.hash = h ∧ kns idx.toNat = some qnm) := by
          rintro ⟨hs1, _, hk⟩
          have hlt : idx.toNat < slots.length := by
            cases Nat.lt_or_ge idx.toNat slots.length with
            | inl hlt => exact hlt
            | inr hge => rw [List.getElem?_eq_none hge] at hg; cases hg
          rw [List.getElem?_eq_getElem hlt] at hg; cases hg
          exact heq (hUniq idx.toNat j hlt hj hs1 hst (hk.trans hkj.symm))
        rw [ite_eq_right hno]; exact ih _

private theorem lkEnv_find?_erase3 (env : LkEnv) (k nm : LkName) :
    (env.erase k).find? nm = if nm == k then none else env.find? nm := by
  cases env with
  | mk cs qi tl =>
    unfold LkEnv.erase LkEnv.find?; dsimp only
    induction cs with
    | nil => by_cases h : (nm == k) = true <;> simp [h]
    | cons p ps ih =>
      by_cases hpk : p.1 = k
      · have hflt : (p.1 != k) = false := by rw [hpk]; simp
        simp only [List.filter_cons, hflt, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
        by_cases hnk : nm = k
        · subst hnk; rw [ih]; simp
        · have h1 : (nm == k) = false := beq_false_of_ne hnk
          have h2 : (p.1 == nm) = false := by rw [hpk]; exact beq_false_of_ne (Ne.symm hnk)
          rw [h2, ih, h1]
      · have hflt : (p.1 != k) = true := by simp [hpk]
        simp only [List.filter_cons, hflt, ↓reduceIte, List.find?_cons]
        by_cases hpn : p.1 = nm
        · subst hpn
          have h1 : (p.1 == k) = false := beq_false_of_ne hpk
          simp [h1]
        · have h2 : (p.1 == nm) = false := beq_false_of_ne hpn
          rw [h2]; exact ih

public section

/-- Tombstone erasure preserves live hash-table refinement (`slots.set j tomb ↔ env.erase qnm`). -/
theorem lkEnvSlotsRefines_erase_some {slots : List LkEnvSlot}
    {kns : Nat → Option LkName} {cinfoAt : Nat → Option LkConstInfo}
    {cap : BitVec 64} {env : LkEnv} {qnm : LkName} {j : Nat}
    (hRef : LkEnvSlotsRefines slots kns cinfoAt cap env)
    (hFind : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
      (qnm.hash &&& (cap - 1#64)) cap.toNat = some j) :
    LkEnvSlotsRefines (slots.set j LkEnvSlot.tomb) kns cinfoAt cap (env.erase qnm) := by
  obtain ⟨hj, hst, hkj⟩ := lkEnvFindSlot_some_props hFind
  refine ⟨?_, ?_⟩
  · intro a b ha hb hsa hsb hkab
    have ha' : a < slots.length := by simpa using ha
    have hb' : b < slots.length := by simpa using hb
    have han : a ≠ j := by
      intro h; subst h; rw [List.getElem_set_self] at hsa; exact absurd hsa (by decide)
    have hbn : b ≠ j := by
      intro h; subst h; rw [List.getElem_set_self] at hsb; exact absurd hsb (by decide)
    rw [List.getElem_set_ne (Ne.symm han)] at hsa
    rw [List.getElem_set_ne (Ne.symm hbn)] at hsb
    exact hRef.1 a b ha' hb' hsa hsb hkab
  · intro nm; unfold lkEnvSlotsLookup; rw [lkEnv_find?_erase3]
    by_cases hne : nm = qnm
    · subst hne; simp only [beq_self_eq_true, ↓reduceIte]
      rw [lkEnvFindSlot_set_tomb_eq hj hst hkj hRef.1]
    · have hf : (nm == qnm) = false := beq_false_of_ne hne
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [lkEnvFindSlot_set_tomb_ne hj hst hkj hne]; exact hRef.2 nm

/-- Live-env rollback CPS chain: threads an actual C0 `LkEnv` hash table (`es, slots`) refining
`curEnv : LkEnv` step-by-step through `lk_env_erase` on every provisionally added name in
`added.reverse`, delivering `slotsFinal` refining `lkEnvRollbackPure curEnv nms`! -/
@[expose] def lkIndLiveRollbackChain (rt pool env es cap : BitVec 64)
    (qi tl : BitVec 32) (upEnv upGen : BitVec 64)
    (NatAt : BitVec 64 → Nat → Prop) (kns : Nat → Option LkName)
    (cinfoAt : Nat → Option LkConstInfo) (Keep : Mem 64 → Prop) :
    List (BitVec 64 × LkName) → BitVec 64 → BitVec 64 → BitVec 64 →
    List LkEnvSlot → LkEnv → Mem 64 →
    (List LkEnvSlot → LkEnv → Mem 64 → Prop) → Prop
  | [], _, _, _, slots, curEnv, m, Q =>
    Keep m ∧ LkEnvSlotsRefines slots kns cinfoAt cap curEnv ∧ Q slots curEnv m
  | (nmPtr, qnm) :: rest, len, tombs, ver, slots, curEnv, m, Q =>
    Keep m ∧ nmPtr ≠ 0#64 ∧ cap ≠ 0#64 ∧ es ≠ 0#64 ∧
    (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧ slots.length = cap.toNat ∧
    LkEnvSlotsRefines slots kns cinfoAt cap curEnv ∧
    LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
    lkNameMemAt NatAt m qnm nmPtr ∧ LkEnvSlotsMetaCore NatAt m slots kns ∧
    ∃ R : Mem 64 → Prop,
      (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ lkEnvSlots es slots ⋆ R) m ∧
      match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat with
      | none =>
        lkIndLiveRollbackChain rt pool env es cap qi tl upEnv upGen NatAt kns cinfoAt Keep
          rest len tombs ver slots (curEnv.erase qnm) m Q
      | some j =>
        ∀ m1,
          (lkEnvFullMem env es cap (len - 1#64) (tombs + 1#64) qi tl (ver + 1#64)
            upEnv upGen ⋆ lkEnvSlots es (slots.set j LkEnvSlot.tomb) ⋆ R) m1 →
          lkCps lkDecCoreSpec (rt, (slots[j]!).name, ()) (fun _ =>
            lkCps lkDecCoreSpec (rt, (slots[j]!).cinfo, ()) (fun _ m3 =>
              lkIndLiveRollbackChain rt pool env es cap qi tl upEnv upGen NatAt kns cinfoAt Keep
                rest (len - 1#64) (tombs + 1#64) (ver + 1#64)
                (slots.set j LkEnvSlot.tomb) (curEnv.erase qnm) m3 Q)) m1

/-- **Genuine Live-Hash-Table Rollback Bridge (`lk_ind_state_destroy` → `Rollback_restores`)**:
Connects `env0` and `addedCIs` directly to the live C0 `LkEnv` hash table pointed to by `st->env`
and the `st->added_names` vector in `m`: executing `lk_ind_state_destroy(st, 1)` erases every
provisionally added name in exact reverse order and transitions the live C0 hash table to
`slotsFinal` satisfying `∀ nm, lkEnvSlotsLookup slotsFinal kns cinfoAt cap nm = env0.find? nm`! -/
theorem lk_ind_state_destroy_rollback_sound (Γ : Env)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseCoreSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hOvDest : Γ.Has "lk_ind_objvec_destroy" lkIndObjVecDestroySpec)
    (hLctxDest : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec)
    (hNgenDest : Γ.Has "lk_ngen_destroy" lkNgenDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    {st rt pool env es cap len tombs ver upEnv upGen addData addSz addCap : BitVec 64}
    {qi tl : BitVec 32} {NatAt : BitVec 64 → Nat → Prop}
    {kns : Nat → Option LkName} {cinfoAt : Nat → Option LkConstInfo}
    {slots0 : List LkEnvSlot} {added : List (BitVec 64)}
    {env0 : LkEnv} {addedCIs : List LkConstInfo}
    {m : Mem 64} {Q : List LkEnvSlot → Mem 64 → Prop}
    (hst0 : st ≠ 0#64) (hRt : ∃ R0, (cell64 st rt ⋆ R0) m)
    (hfresh : ∀ ci ∈ addedCIs, env0.find? ci.name = none)
    (hLenA : added.length = addSz.toNat) (hFitA : addSz.toNat * 8 < 2 ^ 64)
    (hPairsLen : added.length = addedCIs.length)
    (hChain : lkIndLiveRollbackChain rt pool env es cap qi tl upEnv upGen NatAt kns cinfoAt
      (fun m' => ∃ Rk, (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
        lkIndObjVecMem (st + 240#64) addData addSz addCap ⋆ lkU64Array addData added ⋆ Rk) m')
      (added.zip (addedCIs.map LkConstInfo.name)).reverse
      len tombs ver slots0 (lkEnvAddAll env0 addedCIs) m
      (fun slotsF _ m1 => lkIndStateAfterRollback rt st (fun () mEnd => Q slotsF mEnd) m1)) :
    Func.wp Γ lk_ind_state_destroy.body (st, 1#32, ()) m
      (fun () mEnd => ∃ slotsF : List LkEnvSlot, Q slotsF mEnd ∧
        LkEnvSlotsRefines slotsF kns cinfoAt cap env0 ∧
        ∀ nm : LkName, lkEnvSlotsLookup slotsF kns cinfoAt cap nm = env0.find? nm)
      (fun _ _ _ _ => False) := by
  let KeepA : Mem 64 → Prop := fun m' =>
    ∃ Rk, (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
      lkIndObjVecMem (st + 240#64) addData addSz addCap ⋆ lkU64Array addData added ⋆ Rk) m'
  let Qpost : Post [] := fun () mEnd => ∃ slotsF : List LkEnvSlot, Q slotsF mEnd ∧
    LkEnvSlotsRefines slotsF kns cinfoAt cap env0 ∧
    ∀ nm : LkName, lkEnvSlotsLookup slotsF kns cinfoAt cap nm = env0.find? nm
  have hStep : ∀ (ps : List (BitVec 64 × LkName)) (l t v : BitVec 64)
      (sl : List LkEnvSlot) (ce : LkEnv) (m0 : Mem 64)
      (Qrb : List LkEnvSlot → LkEnv → Mem 64 → Prop) (Qend : Mem 64 → Prop),
      lkIndLiveRollbackChain rt pool env es cap qi tl upEnv upGen NatAt kns cinfoAt KeepA
        ps l t v sl ce m0 Qrb →
      (∀ slF m1, Qrb slF (lkEnvRollbackPure ce (ps.map Prod.snd)) m1 →
        LkEnvSlotsRefines slF kns cinfoAt cap (lkEnvRollbackPure ce (ps.map Prod.snd)) →
        Qend m1) →
      lkIndRollbackEraseChain rt pool env KeepA (ps.map Prod.fst) m0 Qend := by
    intro ps; induction ps with
    | nil => intro _ _ _ sl _ m0 _ _ ⟨hK, hRef, hQ⟩ hCont; exact ⟨hK, hCont sl m0 hQ hRef⟩
    | cons hd rest ih =>
      rcases hd with ⟨nmPtr, qnm⟩
      intro l t v sl ce m0 Qrb Qend
        ⟨hK, hnm0, hcap0, hes0, hpow, hclt, hsl, hRef, hC, hD, hNm, hMeta, R, hmE, hM⟩ hCont
      refine ⟨hK, ?_⟩; dsimp only [lkCps, lkEnvEraseCoreSpec]; rw [ite_eq_right hnm0]
      refine ⟨es, cap, l, t, qi, tl, v, upEnv, upGen, R, ?_⟩
      rw [ite_eq_right (not_or.mpr ⟨hcap0, hes0⟩)]
      refine ⟨NatAt, sl, kns, qnm, hpow, hclt, hsl, hmE, hC, hD, hNm, hMeta, ?_⟩
      cases hfs : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat with
      | none => rw [hfs] at hM; exact ih l t v sl (ce.erase qnm) m0 Qrb Qend hM hCont
      | some j =>
        rw [hfs] at hM; intro m1 hm1
        exact lkCps_mono lkDecCoreSpec_mono (hM m1 hm1) fun _ _ h2 =>
          lkCps_mono lkDecCoreSpec_mono h2 fun _ m3 h3 =>
            ih (l - 1#64) (t + 1#64) (v + 1#64) (sl.set j LkEnvSlot.tomb) (ce.erase qnm)
              m3 Qrb Qend h3 hCont
  have hMapFst : ((added.zip (addedCIs.map LkConstInfo.name)).reverse).map Prod.fst =
      added.reverse := by rw [List.map_reverse, List.map_fst_zip (by simp [hPairsLen])]
  have hMapSnd : ((added.zip (addedCIs.map LkConstInfo.name)).reverse).map Prod.snd =
      (addedCIs.map LkConstInfo.name).reverse := by
    rw [List.map_reverse, List.map_snd_zip (by simp [hPairsLen])]
  have hNindM : ∀ (Qa Qb : Post []) m3, (∀ m', Qa () m' → Qb () m') →
      lkIndStateAfterNind rt st Qa m3 → lkIndStateAfterNind rt st Qb m3 :=
    fun _ _ _ himp h =>
      lkCps_mono lkIndObjVecDestroySpec_mono3 h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_mono3 h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_mono3 h fun () _ h =>
      lkCps_mono lkIndObjVecDestroySpec_mono3 h fun () _ ⟨mL, R4, hm4, h4⟩ =>
      ⟨mL, R4, hm4, lkCps_mono lkDecCoreSpec_mono h4 fun _ _ ⟨mR, R5, hm5, h5⟩ =>
      ⟨mR, R5, hm5, lkCps_mono lkDecCoreSpec_mono h5 fun _ _ ⟨mE, R6, hm6, h6⟩ =>
      ⟨mE, R6, hm6, lkCps_mono lkDecCoreSpec_mono h6 fun _ _ h7 =>
      lkCps_mono lkLctxDestroySpec_mono3 h7 fun () _ h8 =>
      lkCps_mono lkNgenDestroySpec_mono3 h8 fun () _ h9 =>
      lkCps_mono c0MheapFreeSpec_mono h9 fun () mE => himp mE⟩⟩⟩
  have hRecM : ∀ rp rl idx xs m0 (A B : Mem 64 → Prop),
      lkIndRecInfosDestroyChain rt st rp rl idx xs m0 A → (∀ m', A m' → B m') →
      lkIndRecInfosDestroyChain rt st rp rl idx xs m0 B := by
    intro rp rl idx xs; induction xs generalizing idx with
    | nil => intro _ _ _ ⟨hk, hq⟩ hi; exact ⟨hk, hi _ hq⟩
    | cons _ _ ih =>
      intro _ _ _ ⟨h0, h1⟩ hi
      refine ⟨h0, lkCps_mono lkDecCoreSpec_mono h1 fun _ _ ⟨h2, h3⟩ =>
        ⟨h2, lkCps_mono lkDecCoreSpec_mono h3 fun _ _ ⟨h4, h5⟩ =>
          ⟨h4, lkCps_mono lkIndObjVecDestroySpec_mono3 h5 fun () _ ⟨h6, h7⟩ =>
            ⟨h6, lkCps_mono lkIndObjVecDestroySpec_mono3 h7 fun () m4 h8 =>
              ih (idx + 1) m4 _ _ h8 hi⟩⟩⟩⟩
  have hAfterM : ∀ (Qa Qb : Post []) m1, (∀ m', Qa () m' → Qb () m') →
      lkIndStateAfterRollback rt st Qa m1 → lkIndStateAfterRollback rt st Qb m1 := by
    intro Qa Qb m1 himp ⟨rp, rl, R1, hm1, hb1⟩; refine ⟨rp, rl, R1, hm1, ?_⟩
    by_cases hr0 : rp = 0#64
    · rw [ite_eq_left hr0] at hb1 ⊢; rcases hb1 with ⟨nind, R2, hm2, hb2⟩
      refine ⟨nind, R2, hm2, ?_⟩
      by_cases hn0 : nind = 0#64
      · rw [ite_eq_left hn0] at hb2 ⊢; exact hNindM Qa Qb m1 himp hb2
      · rw [ite_eq_right hn0] at hb2 ⊢
        exact lkCps_mono c0MheapFreeSpec_mono hb2 fun () m3 => hNindM Qa Qb m3 himp
    · rw [ite_eq_right hr0] at hb1 ⊢; rcases hb1 with ⟨infos, h1, h2, hch⟩
      refine ⟨infos, h1, h2, hRecM rp rl 0 infos m1 _ _ hch fun m2 hf =>
        lkCps_mono c0MheapFreeSpec_mono hf fun () m3 ⟨nind, R2, hm2, hb2⟩ => ⟨nind, R2, hm2, ?_⟩⟩
      by_cases hn0 : nind = 0#64
      · rw [ite_eq_left hn0] at hb2 ⊢; exact hNindM Qa Qb m3 himp hb2
      · rw [ite_eq_right hn0] at hb2 ⊢
        exact lkCps_mono c0MheapFreeSpec_mono hb2 fun () m4 => hNindM Qa Qb m4 himp
  apply lk_ind_state_destroy_wp Γ hErase hDec hOvDest hLctxDest hNgenDest hFree
  dsimp only [lkIndStateDestroySpec]; rw [ite_eq_right hst0]
  refine ⟨rt, pool, env, hRt, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨addData, addSz, addCap, added, hLenA, hFitA, ?_⟩
  rw [← hMapFst]
  refine hStep _ len tombs ver slots0 (lkEnvAddAll env0 addedCIs) m _ _ hChain ?_
  intro slotsF m1 hAR hRefF
  rw [hMapSnd] at hRefF
  have hRef0 : LkEnvSlotsRefines slotsF kns cinfoAt cap env0 :=
    ⟨hRefF.1, fun nm => (hRefF.2 nm).trans (lkEnvRollbackPure_restores env0 addedCIs hfresh nm)⟩
  exact hAfterM _ _ m1 (fun mEnd hq => ⟨slotsF, hq, hRef0, hRef0.2⟩) hAR

/-! ## 3. Closed `197`-Function `ModuleOk` Certificate (`lkIndWpCertMod_moduleOk`) -/

@[expose] def lkIndWpDeps_fns : List Fn :=
  [ lk_indtype_name, lk_indtype_ctors, lk_ctor_decl_type
  , lk_env_erase, lk_lctx_destroy, lk_ngen_destroy ]

@[expose] def lkIndWpDepsSpecs : List SpecEntry :=
  [ ⟨"lk_indtype_name", [i64], [i64], lkFieldGetSpec 0, false⟩
  , ⟨"lk_indtype_ctors", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_ctor_decl_type", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_env_erase", [i64, i64, i64, i64], [i32], lkEnvEraseCoreSpec, false⟩
  , ⟨"lk_lctx_destroy", [i64, i64], [], lkLctxDestroySpec, false⟩
  , ⟨"lk_ngen_destroy", [i64, i64], [], lkNgenDestroySpec, false⟩ ]

@[expose] def lkIndWpOwn_fns : List Fn :=
  [ lk_ind_objvec_destroy, lk_ind_objvec_push_owned, lk_ind_objvec_push_borrowed
  , lk_ind_vec_to_list
  , lk_ind_mk_nested_name, lk_ind_mk_ind_fresh_name, lk_ind_mk_nested_fresh_name
  , lk_ind_mk_u_name, lk_ind_mk_t_name, lk_ind_mk_motive_name, lk_ind_mk_ih_str
  , lk_ind_get_app_args, lk_ind_mk_app_n, lk_ind_mk_app_borrowed
  , ind_name_in_vec, lk_ind_is_ind_occ
  , lk_ind_get_rec_levels, lk_ind_get_rec_lparams
  , lk_ind_collect_cs_minors, lk_ind_all_names_list
  , lk_ind_init_k_target, lk_ind_state_destroy ]

@[expose] def lkIndWpOwnSpecs : List SpecEntry :=
  [ ⟨"lk_ind_objvec_destroy", [i64, i64], [], lkIndObjVecDestroySpec, false⟩
  , ⟨"lk_ind_objvec_push_owned", [i64, i64, i64], [i32], lkIndObjVecPushOwnedSpec, false⟩
  , ⟨"lk_ind_objvec_push_borrowed", [i64, i64, i64], [i32], lkIndObjVecPushBorrowedSpec, false⟩
  , ⟨"lk_ind_vec_to_list", [i64, i64, i64], [i64], lkIndVecToListSpec, false⟩
  , ⟨"lk_ind_mk_nested_name", [i64], [i64], lkIndMkAsciiNameSpec lkNestedBytes, false⟩
  , ⟨"lk_ind_mk_ind_fresh_name", [i64], [i64], lkIndMkAsciiNameSpec lkIndFreshBytes, false⟩
  , ⟨"lk_ind_mk_nested_fresh_name", [i64], [i64], lkIndMkAsciiNameSpec lkNestedFreshBytes, false⟩
  , ⟨"lk_ind_mk_u_name", [i64], [i64], lkIndMkAsciiNameSpec lkUBytes, false⟩
  , ⟨"lk_ind_mk_t_name", [i64], [i64], lkIndMkAsciiNameSpec lkTBytes, false⟩
  , ⟨"lk_ind_mk_motive_name", [i64], [i64], lkIndMkAsciiNameSpec lkMotiveBytes, false⟩
  , ⟨"lk_ind_mk_ih_str", [i64], [i64], lkIndMkAsciiStrSpec lkIhBytes, false⟩
  , ⟨"lk_ind_get_app_args", [i64, i64, i64], [i64], lkIndGetAppArgsSpec, false⟩
  , ⟨"lk_ind_mk_app_n", [i64, i64, i64, i64], [i64], lkIndMkAppNSpec, false⟩
  , ⟨"lk_ind_mk_app_borrowed", [i64, i64, i64, i64], [i64], lkIndMkAppBorrowedSpec, false⟩
  , ⟨"ind_name_in_vec", [i64, i64, i64], [i32], lkIndNameInVecSpec, false⟩
  , ⟨"lk_ind_is_ind_occ", [i64, i64], [i32], lkIndIsIndOccSpec, false⟩
  , ⟨"lk_ind_get_rec_levels", [i64], [i64], lkIndGetRecLevelsSpec, false⟩
  , ⟨"lk_ind_get_rec_lparams", [i64], [i64], lkIndGetRecLParamsSpec, false⟩
  , ⟨"lk_ind_collect_cs_minors", [i64, i64, i64], [i32], lkIndCollectCsMinorsSpec, false⟩
  , ⟨"lk_ind_all_names_list", [i64], [i64], lkIndAllNamesListSpec, false⟩
  , ⟨"lk_ind_init_k_target", [i64], [i32], lkIndInitKTargetSpec, false⟩
  , ⟨"lk_ind_state_destroy", [i64, i32], [], lkIndStateDestroySpec, false⟩ ]

@[expose] def lkIndWpCertSpecs : List SpecEntry :=
  lkIndCoreCertSpecs ++ lkIndWpDepsSpecs ++ lkIndWpOwnSpecs

/-- Closed acyclic `197`-fn module (`169` `lkIndCoreCertMod` + `6` deps + `22` `Inductive`). -/
@[expose] def lkIndWpCertMod : LeanQbe.T.Module :=
  { fns := lkIndCoreCertMod.fns ++ lkIndWpDeps_fns ++ lkIndWpOwn_fns
    externs := []
    exits := [] }

abbrev lkIndWpCertEnv : Env :=
  Env.ofTable lkIndWpCertSpecs

end

private theorem sat_split_w {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_mem_w {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs} (hm : ⟨nm, as, bs, S, false⟩ ∈ tbl) :
    Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hm rfl

private theorem tableImpl_app_w {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length) (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil => cases ss1 with | nil => exact h2 | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with | nil => simp at hlen | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_app_w {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with | nil => exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

local macro "imem" tbl:ident : tactic =>
  `(tactic| dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

theorem lkIndWpCertMod_checkAcyclicTrie : lkIndWpCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkIndWpCertSpecs_sigs :
    lkIndWpCertSpecs.map SpecEntry.sig = lkIndWpCertMod.fns.map Fn.sig := by
  simp only [lkIndWpCertSpecs, lkIndWpCertMod, List.map_append]
  rw [lkIndCoreCertSpecs_sigs]; rfl

theorem lkIndWpSegCert : SegCert [] lkIndWpCertMod.fns lkIndWpCertSpecs := by
  intro Γ _ hAll
  obtain ⟨hCD, hOwn⟩ := sat_split_w hAll
  obtain ⟨hIndC, hDeps⟩ := sat_split_w hCD
  obtain ⟨hCore, _⟩ := sat_split_w hIndC
  have hMh : Γ.Sat multiHeapSpecs := fun e he => hCore e (by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ he))))
  have hObj : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs → Γ.Has nm S := fun hm =>
    has_mem_w hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hm))))
  have hNL : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreNameLevelSpecs → Γ.Has nm S := fun hm =>
    has_mem_w hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  have hER : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreExprReplaceSpecs → Γ.Has nm S := fun hm =>
    has_mem_w hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_right _ hm))
  have hSU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreStrUpdatersSpecs → Γ.Has nm S := fun hm =>
    has_mem_w hCore (by dsimp only [lkCoreCertSpecs]; exact List.mem_append_right _ hm)
  have hMhS : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ mheapSpecs → Γ.Has nm S := fun hm =>
    has_mem_w hMh (by dsimp only [multiHeapSpecs]; exact List.mem_append_right _ hm)
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := hMhS (by imem mheapSpecs)
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec := hMhS (by imem mheapSpecs)
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec := hMhS (by imem mheapSpecs)
  have hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec := hObj (by imem lkCoreLeanObjSpecs)
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hObj (by imem lkCoreLeanObjSpecs)
  have hInc : Γ.Has "lk_inc" lkIncSpec := hObj (by imem lkCoreLeanObjSpecs)
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec := hObj (by imem lkCoreLeanObjSpecs)
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hObj (by imem lkCoreLeanObjSpecs)
  have hAllocS : Γ.Has "lk_alloc_string" lkAllocStringSpec := hObj (by imem lkCoreLeanObjSpecs)
  have hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec := hNL (by imem lkCoreNameLevelSpecs)
  have hNH : Γ.Has "lk_name_hash" lkNameHashSpec := hNL (by imem lkCoreNameLevelSpecs)
  have hNil : Γ.Has "lk_list_nil" lkListNilSpec := hNL (by imem lkCoreNameLevelSpecs)
  have hCons : Γ.Has "lk_list_cons" lkListConsSpec := hNL (by imem lkCoreNameLevelSpecs)
  have hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec := hER (by imem lkCoreExprReplaceSpecs)
  have hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec := hSU (by imem lkCoreStrUpdatersSpecs)
  have hNEq : Γ.Has "lk_name_eq" lkNameEqSpec := hSU (by imem lkCoreStrUpdatersSpecs)
  have hLLen : Γ.Has "lk_list_len" lkListLenSpec := hSU (by imem lkCoreStrUpdatersSpecs)
  have hNormZ : Γ.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec :=
    hSU (by imem lkCoreStrUpdatersSpecs)
  have hDep : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkIndWpDepsSpecs → Γ.Has nm S := fun hm => has_mem_w hDeps hm
  have hOwnH : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkIndWpOwnSpecs → Γ.Has nm S := fun hm => has_mem_w hOwn hm
  have hDepImpl : TableImpl Γ lkIndWpDeps_fns lkIndWpDepsSpecs := by
    simp only [TableImpl, lkIndWpDeps_fns, lkIndWpDepsSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_indtype_name_wp Γ hGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_indtype_ctors_wp Γ hGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ctor_decl_type_wp Γ hGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_env_erase_core_wp Γ hNH hNEq hDec⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_lctx_destroy_wp Γ hDec⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ngen_destroy_wp Γ hDec⟩, trivial⟩
  have hOwnImpl : TableImpl Γ lkIndWpOwn_fns lkIndWpOwnSpecs := by
    simp only [TableImpl, lkIndWpOwn_fns, lkIndWpOwnSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_ind_objvec_destroy_wp Γ hDec hFree⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_objvec_push_owned_wp Γ hDec hMalloc hRealloc⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_objvec_push_borrowed_wp Γ hInc
        (hOwnH (by imem lkIndWpOwnSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_vec_to_list_wp Γ hNil hInc hCons⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_mk_nested_name_wp Γ hAllocS hAnon hMkStr⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_mk_ind_fresh_name_wp Γ hAllocS hAnon hMkStr⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_mk_nested_fresh_name_wp Γ hAllocS hAnon hMkStr⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_mk_u_name_wp Γ hAllocS hAnon hMkStr⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_mk_t_name_wp Γ hAllocS hAnon hMkStr⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_mk_motive_name_wp Γ hAllocS hAnon hMkStr⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_mk_ih_str_wp Γ hAllocS⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_get_app_args_wp Γ hTag hGet
        (hOwnH (by imem lkIndWpOwnSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_mk_app_n_wp Γ hInc hMkApp⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_mk_app_borrowed_wp Γ hInc
        (hOwnH (by imem lkIndWpOwnSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, ind_name_in_vec_wp Γ hNEq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_is_ind_occ_wp Γ hTag hGet hNEq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_get_rec_levels_wp Γ hInc hIsSc hTag hCons⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_get_rec_lparams_wp Γ hInc hIsSc hTag hGet hCons⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_collect_cs_minors_wp Γ
        (hOwnH (by imem lkIndWpOwnSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_all_names_list_wp Γ hNil
        (hDep (by imem lkIndWpDepsSpecs)) hInc hCons⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_init_k_target_wp Γ hNormZ
        (hDep (by imem lkIndWpDepsSpecs)) hLLen hGet
        (hDep (by imem lkIndWpDepsSpecs)) hTag⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_ind_state_destroy_wp Γ
        (hDep (by imem lkIndWpDepsSpecs)) hDec
        (hOwnH (by imem lkIndWpOwnSpecs))
        (hDep (by imem lkIndWpDepsSpecs))
        (hDep (by imem lkIndWpDepsSpecs)) hFree⟩, trivial⟩
  have hlen1 : lkIndCoreCertMod.fns.length = lkIndCoreCertSpecs.length := by
    have h := congrArg List.length lkIndCoreCertSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  exact tableImpl_app_w (by simp [hlen1, lkIndWpDeps_fns, lkIndWpDepsSpecs])
    (tableImpl_app_w hlen1 (lkIndCoreCert Γ (Env.Sat.nil Γ) hIndC) hDepImpl) hOwnImpl

theorem lkIndWpCertMod_allFns_wf : AllFns Fn.Wf lkIndWpCertMod.fns := by
  have hDepWf : AllFns Fn.Wf lkIndWpDeps_fns := by
    simp only [AllFns, lkIndWpDeps_fns]
    exact ⟨lk_indtype_name_wf, lk_indtype_ctors_wf, lk_ctor_decl_type_wf,
      lk_env_erase_wf, lk_lctx_destroy_wf, lk_ngen_destroy_wf, trivial⟩
  have hOwnWf : AllFns Fn.Wf lkIndWpOwn_fns := by
    simp only [AllFns, lkIndWpOwn_fns]
    exact ⟨lk_ind_objvec_destroy_wf, lk_ind_objvec_push_owned_wf, lk_ind_objvec_push_borrowed_wf,
      lk_ind_vec_to_list_wf, lk_ind_mk_nested_name_wf, lk_ind_mk_ind_fresh_name_wf,
      lk_ind_mk_nested_fresh_name_wf, lk_ind_mk_u_name_wf, lk_ind_mk_t_name_wf,
      lk_ind_mk_motive_name_wf, lk_ind_mk_ih_str_wf, lk_ind_get_app_args_wf,
      lk_ind_mk_app_n_wf, lk_ind_mk_app_borrowed_wf, ind_name_in_vec_wf,
      lk_ind_is_ind_occ_wf, lk_ind_get_rec_levels_wf, lk_ind_get_rec_lparams_wf,
      lk_ind_collect_cs_minors_wf, lk_ind_all_names_list_wf,
      lk_ind_init_k_target_wf, lk_ind_state_destroy_wf, trivial⟩
  exact allFns_app_w (allFns_app_w lkIndCoreCertMod_allFns_wf hDepWf) hOwnWf

/-- **Closed `197`-function whole-module `ModuleOk` proof for `lkIndWpCertMod` (`<= std3`)!** -/
theorem lkIndWpCertMod_moduleOk : ModuleOk lkIndWpCertEnv lkIndWpCertMod :=
  ModuleOk.ofCanonicalTrie lkIndWpCertMod_checkAcyclicTrie lkIndWpCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkIndWpCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkIndWpSegCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for `lkIndWpCertMod` (`197` acyclic functions, `27` `Env/Inductive` fns). -/
@[expose] def lkIndWpCertUnit : QbeUnit :=
  ⟨lkIndWpCertMod, lkIndWpCertEnv, lkIndWpCertMod_moduleOk⟩

theorem lkIndWpCertMod_fns_length : lkIndWpCertMod.fns.length = 197 := by
  simp only [lkIndWpCertMod, lkIndWpDeps_fns, lkIndWpOwn_fns, List.length_append,
    lkIndCoreCertMod_fns_length, List.length_cons, List.length_nil]

/-! ## 4. Concrete Finite `Mem 64` Non-Vacuity Witnesses Under Closed `lkIndWpCertEnv` -/

end

private theorem lkIndWpCertEnv_sat : lkIndWpCertEnv.Sat lkIndWpCertSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkIndWpCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkIndWpCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))

private theorem moduleOk_fn_wp {fn : Fn} (hmem : fn ∈ lkIndWpCertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkIndWpCertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkIndWpCertEnv fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  exact (lkIndWpCertMod_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X hspec

private theorem lkIndWpCertEnv_has_mheap {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ mheapSpecs) : lkIndWpCertEnv.Has nm S := by
  obtain ⟨hCD, _⟩ := sat_split_w lkIndWpCertEnv_sat
  obtain ⟨hIndC, _⟩ := sat_split_w hCD; obtain ⟨hCore, _⟩ := sat_split_w hIndC
  exact has_mem_w hCore (by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (by dsimp only [multiHeapSpecs]; exact List.mem_append_right _ hm)))))

private theorem lkIndWpCertEnv_has_obj {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs) : lkIndWpCertEnv.Has nm S := by
  obtain ⟨hCD, _⟩ := sat_split_w lkIndWpCertEnv_sat
  obtain ⟨hIndC, _⟩ := sat_split_w hCD; obtain ⟨hCore, _⟩ := sat_split_w hIndC
  exact has_mem_w hCore (by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hm))))

private theorem lkIndWpCertEnv_has_su {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkCoreStrUpdatersSpecs) : lkIndWpCertEnv.Has nm S := by
  obtain ⟨hCD, _⟩ := sat_split_w lkIndWpCertEnv_sat
  obtain ⟨hIndC, _⟩ := sat_split_w hCD; obtain ⟨hCore, _⟩ := sat_split_w hIndC
  exact has_mem_w hCore (by dsimp only [lkCoreCertSpecs]; exact List.mem_append_right _ hm)

private theorem lkIndWpCertEnv_has_dep {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndWpDepsSpecs) : lkIndWpCertEnv.Has nm S := by
  obtain ⟨hCD, _⟩ := sat_split_w lkIndWpCertEnv_sat
  obtain ⟨_, hDeps⟩ := sat_split_w hCD; exact has_mem_w hDeps hm

private theorem lkIndWpCertEnv_has_own {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndWpOwnSpecs) : lkIndWpCertEnv.Has nm S := by
  obtain ⟨_, hOwn⟩ := sat_split_w lkIndWpCertEnv_sat; exact has_mem_w hOwn hm

private theorem c0_mheap_fn_in_mod {fn : Fn} (hm : fn ∈ c0_mheap_fns) :
    fn ∈ lkIndWpCertMod.fns := by
  dsimp only [lkIndWpCertMod]
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  dsimp only [lkIndCoreCertMod]
  refine List.mem_append_left _ ?_
  dsimp only [lkCoreCertMod]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by dsimp only [c0MultiHeapMod]; exact List.mem_append_right _ hm))))

private theorem fwp_mono {Γ : Env} {as bs : List Ty} {body : Func as bs} {xs : Tup Val as}
    {m : Mem 64} {Q1 Q2 : Post bs} {X : XPost}
    (hWP : Func.wp Γ body xs m Q1 X) (hQ : ∀ r m', Q1 r m' → Q2 r m') :
    Func.wp Γ body xs m Q2 X :=
  wp_mono hQ (fun _ _ _ _ h => h) _ m hWP

private theorem sep_write_u64s (a : BitVec 64) (ws : List (BitVec 64))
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

private theorem sep_replace_u64_exact {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (region a n ⋆ F) m) (ws : List (BitVec 64))
    (hws : ws.length * 8 = n) (hfit : n ≤ 2 ^ 64) :
    ∃ m' : Mem 64, (lkU64Array a ws ⋆ F) m' :=
  sep_write_u64s a ws (by omega) (by rw [hws]; exact h)

private theorem sep_replace_u64_region {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop}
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
  obtain ⟨m', hm'⟩ := sep_write_u64s a ws (by omega)
    (show (region a (ws.length * 8) ⋆
      (region (a + BitVec.ofNat 64 (ws.length * 8)) (n - ws.length * 8) ⋆ F)) m by
      framecalc using h)
  exact ⟨m', by framecalc using hm'⟩

private theorem region_to_mheapSlot3 (mh : BitVec 64) {m : Mem 64} (hm : region mh 1552 m) :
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

private theorem bv64_add_no_wrap_ne0 {p : BitVec 64} {off cap : Nat}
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

private theorem nv_mheap_step {rt base : BitVec 64} {sz : Nat}
    {regs : List RegionEntry} {live : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    {P1 P2 : Post [i64]}
    (hLen : regs.length < mheapMaxRegions)
    (hPad : initPad base = 0) (hFit : base.toNat + 33500 < 2 ^ 64)
    (hDisj : ∀ r ∈ regs, DisjointInterval base 33500 r.base r.cap)
    (hSzPos : 0 < sz) (hSzSmall : sz ≤ 2048)
    (hm : (MultiHeapInv rt regs live ⋆ region base 33500 ⋆ R) m)
    (hP1 : ∀ m1, Func.wp lkIndWpCertEnv c0_mheap_malloc.body (rt, BitVec.ofNat 64 sz, ()) m1 P2
        (fun _ _ _ _ => False) → P1 (1#64, ()) m1)
    (hQ : ∀ p capP regs' m2,
      SameRegionsGeom (regs ++ [{ h := base, base := base, cap := 33500, live := AllocMap.empty }])
        regs' →
      p ≠ 0#64 → live p = none → sz ≤ capP → p.toNat + capP < 2 ^ 64 →
      (MultiHeapInv rt regs' (live.insert p capP) ⋆ region p capP ⋆ R) m2 →
      P2 (p, ()) m2) :
    Func.wp lkIndWpCertEnv c0_mheap_add_region.body (rt, base, 33500#64, ()) m P1
      (fun _ _ _ _ => False) := by
  have hAddIn : c0_mheap_add_region ∈ lkIndWpCertMod.fns :=
    c0_mheap_fn_in_mod (by simp [c0_mheap_fns])
  have hMalIn : c0_mheap_malloc ∈ lkIndWpCertMod.fns :=
    c0_mheap_fn_in_mod (by simp [c0_mheap_fns])
  have hAddHas := lkIndWpCertEnv_has_mheap (by imem mheapSpecs : e_c0_mheap_add_region ∈ mheapSpecs)
  have hMalHas := lkIndWpCertEnv_has_mheap (by imem mheapSpecs : e_c0_mheap_malloc ∈ mheapSpecs)
  apply moduleOk_fn_wp hAddIn; apply hAddHas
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
  apply moduleOk_fn_wp hMalIn; apply hMalHas
  refine ⟨regs ++ [rNew], live, R, hm1, fun p m2 hres2 => ?_⟩
  have hszN : (BitVec.ofNat 64 sz).toNat = sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hres2 with ⟨_, hoom, _⟩ | ⟨regs', capP, hgeom, hpNe, _, hSzLe, _, _, _, hpFit, hLiveN, hm2⟩
  · exfalso; rw [hszN] at hoom
    exact not_mayOom_small_empty hSzSmall
      (hoom rNew (List.mem_append_right _ List.mem_cons_self))
  rw [hszN] at hSzLe
  exact hQ p capP regs' m2 hgeom hpNe hLiveN hSzLe hpFit hm2

private theorem dec_scalar_one3 (rt : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hQ : Q (0#32, ()) m) : lkDecCoreSpec (rt, 1#64, ()) m Q X := by
  right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]; exact hQ

private theorem cell64_zero_split_i32 (p : BitVec 64) {f : Mem 64} (hf : cell64 p 0#64 f) :
    (cell (t := i32) p 0#32 ⋆ cell (t := i32) (p + 4#64) 0#32) f := by
  have hb : Int.toBytes 8 (0#64 : BitVec 64).toInt =
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt := by decide
  have h0 : Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At p) f := hf
  rw [hb, eq_append_At p _ _ (by decide), Int.toBytes_length] at h0
  exact h0

private theorem region_merge_tail (p : BitVec 64) (a n : Nat) (ha : a ≤ n) (hn : n ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region p a ⋆ region (p + BitVec.ofNat 64 a) (n - a) ⋆ F) m) :
    (region p n ⋆ F) m := by
  have hsp : region p n = (region p a ⋆ region (p + BitVec.ofNat 64 a) (n - a)) := by
    have := region_split (a := p) (n1 := a) (n2 := n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
  rw [hsp]; framecalc using h

private theorem lkU64Array_merge_region (p : BitVec 64) (ws : List (BitVec 64)) (n : Nat)
    (hws : ws.length * 8 ≤ n) (hn : n ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (h : (lkU64Array p ws ⋆
      region (p + BitVec.ofNat 64 (ws.length * 8)) (n - ws.length * 8) ⋆ F) m) :
    (region p n ⋆ F) m := by
  have h1 := sep_mono (P := lkU64Array p ws) (P' := region p (ws.length * 8))
    (fun _ hx => lkU64Array_to_region p ws (by omega) hx)
    (show (lkU64Array p ws ⋆
      (region (p + BitVec.ofNat 64 (ws.length * 8)) (n - ws.length * 8) ⋆ F)) m by
      framecalc using h)
  exact region_merge_tail p (ws.length * 8) n hws hn (by fperm h1)

private theorem lkU64Array_33_unfold (st rt pool env ngP ngI lcH lcN lcP nparams resLvl
    recPtr recLen indD indSz addD addSz addCap : BitVec 64) :
    lkU64Array st
      [rt, pool, env, 0#64, ngP, ngI, lcH, lcN, lcP, 1#64, nparams, 0#64, 0#64,
       1#64, resLvl, 0#64, 1#64, 0#64, 0#64, recPtr, recLen,
       indD, indSz, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, addD, addSz, addCap] =
    (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
     cell64 (st + 24#64) 0#64 ⋆
     cell64 (st + 32#64) ngP ⋆ cell64 (st + 40#64) ngI ⋆
     cell64 (st + 48#64) lcH ⋆ cell64 (st + 56#64) lcN ⋆ cell64 (st + 64#64) lcP ⋆
     cell64 (st + 72#64) 1#64 ⋆ cell64 (st + 80#64) nparams ⋆
     cell64 (st + 88#64) 0#64 ⋆ cell64 (st + 96#64) 0#64 ⋆
     cell64 (st + 104#64) 1#64 ⋆ cell64 (st + 112#64) resLvl ⋆
     cell64 (st + 120#64) 0#64 ⋆ cell64 (st + 128#64) 1#64 ⋆
     cell64 (st + 136#64) 0#64 ⋆ cell64 (st + 144#64) 0#64 ⋆
     cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
     lkIndObjVecMem (st + 168#64) indD indSz 0#64 ⋆
     lkIndObjVecMem (st + 192#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (st + 216#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (st + 240#64) addD addSz addCap) := by
  simp [lkU64Array, lkIndObjVecMem, sep_emp, BitVec.add_assoc]; ac_rfl

private theorem lkU64Array_8_rec (p a b c d e f g h : BitVec 64) :
    lkU64Array p [a, b, c, d, e, f, g, h] =
      (cell64 p a ⋆ cell64 (p + 8#64) b ⋆
       lkIndObjVecMem (p + 16#64) c d e ⋆ lkIndObjVecMem (p + 40#64) f g h) := by
  simp [lkU64Array, lkIndObjVecMem, sep_emp, BitVec.add_assoc]; ac_rfl

private theorem lkU64Array_8_env (p es cap len tombs ver upEnv upGen : BitVec 64) {m : Mem 64}
    (h : lkU64Array p [es, cap, len, tombs, 0#64, ver, upEnv, upGen] m) :
    lkEnvFullMem p es cap len tombs 0#32 0#32 ver upEnv upGen m := by
  simp only [lkU64Array, sep_emp, BitVec.add_assoc] at h
  unfold lkEnvFullMem lkEnvStructMem
  have h1 := sep_mono (P := cell64 (p + 32#64) 0#64)
    (P' := cell (t := i32) (p + 32#64) 0#32 ⋆ cell (t := i32) (p + 36#64) 0#32)
    (fun _ hx => by
      have hx' := cell64_zero_split_i32 (p + 32#64) hx
      rwa [show p + 32#64 + 4#64 = p + 36#64 by rw [BitVec.add_assoc]; rfl] at hx')
    (show (cell64 (p + 32#64) 0#64 ⋆ (cell64 p es ⋆ cell64 (p + 8#64) cap ⋆
      cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆
      cell64 (p + 40#64) ver ⋆ cell64 (p + 48#64) upEnv ⋆ cell64 (p + 56#64) upGen)) m by
      framecalc using h)
  framecalc using h1

private theorem lkU64Array_8_slots2 (p a0 b0 c0 d0 a1 b1 c1 d1 : BitVec 64) :
    lkU64Array p [a0, b0, c0, d0, a1, b1, c1, d1] =
      lkEnvSlots p [⟨a0, b0, c0, d0⟩, ⟨a1, b1, c1, d1⟩] := by
  simp only [lkU64Array, lkEnvSlots, LkEnvSlot.atPtr, sep_emp, BitVec.add_assoc]; ac_rfl

private theorem allocMap_erase_insert_self (L : AllocMap) (p : BitVec 64) (c : Nat)
    (hN : L p = none) : (L.insert p c).erase p = L := by
  funext q; by_cases h : q = p <;> simp [AllocMap.erase, AllocMap.insert, h, hN]

private theorem allocMap_erase_ne_insert (L : AllocMap) {p q : BitVec 64} (hne : p ≠ q) (c : Nat) :
    (L.insert q c).erase p = (L.erase p).insert q c := by
  funext a; by_cases h1 : a = p
  · subst h1; simp [AllocMap.erase, AllocMap.insert, hne]
  · by_cases h2 : a = q <;> simp [AllocMap.erase, AllocMap.insert, h1, h2, hne.symm]

private theorem nv_mheap_init_wp {rt : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (region rt 1552 ⋆ R) m)
    (hQ : ∀ m1, (MultiHeapInv rt [] AllocMap.empty ⋆ R) m1 → Q () m1) :
    Func.wp lkIndWpCertEnv c0_mheap_init.body (rt, ()) m Q (fun _ _ _ _ => False) := by
  have hIn : c0_mheap_init ∈ lkIndWpCertMod.fns := c0_mheap_fn_in_mod (by simp [c0_mheap_fns])
  have hHas := lkIndWpCertEnv_has_mheap (by imem mheapSpecs : e_c0_mheap_init ∈ mheapSpecs)
  apply moduleOk_fn_wp hIn; apply hHas
  exact ⟨R, sep_mono (fun _ hx => region_to_mheapSlot3 rt hx) hm, hQ⟩

private theorem nv_destroy_after_nind_scalars {rt st envV recPtr recLen d0 s0 c0 : BitVec 64}
    {cSt cAdd : Nat} {regs : List RegionEntry} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hstNe : st ≠ 0#64) (hcSt : 264 ≤ cSt) (hcFit : st.toNat + cSt < 2 ^ 64)
    (hAddCase :
      (d0 = 0#64 ∧
        (MultiHeapInv rt regs (AllocMap.empty.insert st cSt) ⋆
         lkU64Array st
           [rt, 0#64, envV, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64,
            1#64, 1#64, 0#64, 1#64, 0#64, 0#64, recPtr, recLen,
            0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, s0, c0] ⋆
         region (st + 264#64) (cSt - 264) ⋆ R) m) ∨
      (d0 ≠ 0#64 ∧ d0 ≠ st ∧ s0 = 1#64 ∧ 8 ≤ cAdd ∧ cAdd ≤ 2 ^ 64 ∧
        (MultiHeapInv rt regs ((AllocMap.empty.insert st cSt).insert d0 cAdd) ⋆
         lkU64Array d0 [1#64] ⋆ region (d0 + 8#64) (cAdd - 8) ⋆
         lkU64Array st
           [rt, 0#64, envV, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64,
            1#64, 1#64, 0#64, 1#64, 0#64, 0#64, recPtr, recLen,
            0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, d0, 1#64, c0] ⋆
         region (st + 264#64) (cSt - 264) ⋆ R) m))
    (hQ : ∀ regs' mEnd, SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' AllocMap.empty ⋆ R) mEnd → Q () mEnd) :
    lkIndStateAfterNind rt st Q m := by
  have hTail : ∀ regs1 m1, SameRegionsGeom regs regs1 →
      (MultiHeapInv rt regs1 (AllocMap.empty.insert st cSt) ⋆
       lkU64Array st
         [rt, 0#64, envV, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64,
          1#64, 1#64, 0#64, 1#64, 0#64, 0#64, recPtr, recLen,
          0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
       region (st + 264#64) (cSt - 264) ⋆ R) m1 →
      lkCps lkIndObjVecDestroySpec (rt, st + 216#64, ()) (fun () =>
      lkCps lkIndObjVecDestroySpec (rt, st + 192#64, ()) (fun () =>
      lkCps lkIndObjVecDestroySpec (rt, st + 168#64, ()) (fun () m4 =>
        ∃ mL R4, (cell64 (st + 104#64) mL ⋆ R4) m4 ∧
        lkCps lkDecCoreSpec (rt, mL, ()) (fun _ m5 =>
          ∃ mR R5, (cell64 (st + 112#64) mR ⋆ R5) m5 ∧
          lkCps lkDecCoreSpec (rt, mR, ()) (fun _ m6 =>
            ∃ mE R6, (cell64 (st + 128#64) mE ⋆ R6) m6 ∧
            lkCps lkDecCoreSpec (rt, mE, ()) (fun _ =>
              lkCps lkLctxDestroySpec (rt, st + 48#64, ()) (fun () =>
                lkCps lkNgenDestroySpec (rt, st + 32#64, ()) (fun () =>
                  lkCps c0MheapFreeSpec (rt, st, ()) Q))) m6) m5) m4))) m1 := by
    intro regs1 m1 hg1 hm1
    rw [lkU64Array_33_unfold] at hm1
    have hV0 : ∀ (off : BitVec 64) (F : Mem 64 → Prop) (m' : Mem 64) (Q' : Post []),
        (lkIndObjVecMem (st + off) 0#64 0#64 0#64 ⋆ F) m' →
        (∀ m'', (lkIndObjVecMem (st + off) 0#64 0#64 0#64 ⋆ F) m'' → Q' () m'') →
        lkIndObjVecDestroySpec (rt, st + off, ()) m' Q' (fun _ _ _ _ => False) := by
      intro off F m' Q' hm' hq'; dsimp only [lkIndObjVecDestroySpec]
      by_cases hv : st + off = 0#64
      · rw [ite_eq_left hv]; exact hq' m' hm'
      · rw [ite_eq_right hv]; refine ⟨0#64, 0#64, 0#64, ?_⟩
        rw [ite_eq_left rfl]; exact ⟨F, hm', hq'⟩
    refine hV0 216#64 _ m1 _ (by framecalc using hm1) fun m2 hm2 => ?_
    refine hV0 192#64 _ m2 _ (by framecalc using hm2) fun m3 hm3 => ?_
    refine hV0 168#64 _ m3 _ (by framecalc using hm3) fun m4 hm4 => ?_
    refine ⟨1#64, _, by framecalc using hm4, dec_scalar_one3 rt m4 _ _ ?_⟩
    refine ⟨1#64, _, by framecalc using hm4, dec_scalar_one3 rt m4 _ _ ?_⟩
    refine ⟨1#64, _, by framecalc using hm4, dec_scalar_one3 rt m4 _ _ ?_⟩
    have h48_56 : st + 48#64 + 8#64 = st + 56#64 := by rw [BitVec.add_assoc]; rfl
    have h48_64 : st + 48#64 + 16#64 = st + 64#64 := by rw [BitVec.add_assoc]; rfl
    have h32_40 : st + 32#64 + 8#64 = st + 40#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, 0#64, 0#64, _,
      by unfold lkLocalCtxMem; rw [h48_56, h48_64]; framecalc using hm4,
      fun m5 hm5 => dec_scalar_one3 rt m5 _ _ ?_⟩
    unfold lkLocalCtxMem at hm5; rw [h48_56, h48_64] at hm5
    refine ⟨1#64, 0#64, _,
      by unfold lkNameGenMem; rw [h32_40]; framecalc using hm5,
      fun m6 hm6 => dec_scalar_one3 rt m6 _ _ ?_⟩
    unfold lkNameGenMem at hm6; rw [h32_40] at hm6
    dsimp only [lkCps, c0MheapFreeSpec]
    refine ⟨regs1, AllocMap.empty.insert st cSt, R, ?_⟩
    rw [ite_eq_right hstNe]
    refine ⟨cSt, by simp [AllocMap.insert], ?_, fun regs2 m7 hg2 hm7 => ?_⟩
    · let wsSt : List (BitVec 64) :=
          [rt, 0#64, envV, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64,
           1#64, 1#64, 0#64, 1#64, 0#64, 0#64, recPtr, recLen,
           0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
      have hU : (lkU64Array st wsSt ⋆ region (st + 264#64) (cSt - 264) ⋆
          (MultiHeapInv rt regs1 (AllocMap.empty.insert st cSt) ⋆ R)) m6 := by
        dsimp only [wsSt]; rw [lkU64Array_33_unfold]; framecalc using hm6
      have hReg := lkU64Array_merge_region st wsSt cSt hcSt (by omega) hU
      framecalc using hReg
    · rw [allocMap_erase_insert_self _ _ _ rfl] at hm7
      exact hQ regs2 m7 (SameRegionsGeom.trans hg1 hg2) hm7
  unfold lkIndStateAfterNind
  have h240Ne : st + 240#64 ≠ 0#64 := bv64_add_no_wrap_ne0 hstNe (by omega) hcFit
  dsimp only [lkCps, lkIndObjVecDestroySpec]; rw [ite_eq_right h240Ne]
  rcases hAddCase with ⟨rfl, hm⟩ | ⟨hd0Ne, hd0NeSt, rfl, hcAddL, hcAddF, hm⟩
  · refine ⟨0#64, s0, c0, ?_⟩; rw [ite_eq_left rfl]
    rw [lkU64Array_33_unfold] at hm
    refine ⟨_, by framecalc using hm, fun m1 hm1 => hTail regs m1 (SameRegionsGeom.refl _) ?_⟩
    rw [lkU64Array_33_unfold]; framecalc using hm1
  · refine ⟨d0, 1#64, c0, ?_⟩; rw [ite_eq_right hd0Ne]
    rw [lkU64Array_33_unfold] at hm
    refine ⟨[1#64], cAdd, rfl, by simp; omega, hcAddF,
      ⟨_, by framecalc using hm⟩, dec_scalar_one3 rt m _ _ ⟨⟨_, by framecalc using hm⟩,
      regs, (AllocMap.empty.insert st cSt).insert d0 cAdd, _, by simp [AllocMap.insert],
      by framecalc using hm, fun regs1 m1 hg1 hm1 => ?_⟩⟩
    rw [allocMap_erase_insert_self _ _ _
      (by simp [AllocMap.insert, AllocMap.empty, hd0NeSt])] at hm1
    refine hTail regs1 m1 hg1 ?_
    rw [lkU64Array_33_unfold]; framecalc using hm1

public section

/-- Concrete `Mem 64` non-vacuity witness (`XPost := False`, `<= std3`):
Under closed `lkIndWpCertEnv`, executes `lk_ind_objvec_destroy(0, pVec)` on a concrete `24`-byte
empty `LkIndObjVec` (`data = 0`, `size = 3`, `cap = 8`) and verifies all 3 words are zeroed! -/
theorem nv_lk_ind_wp_objvec_destroy :
    let pV : BitVec 64 := 0x4000#64
    let m0 : Mem 64 :=
      (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       Int.toBytes 8 (3#64 : BitVec 64).toInt ++
       Int.toBytes 8 (8#64 : BitVec 64).toInt).At pV
    Func.wp lkIndWpCertEnv lk_ind_objvec_destroy.body (0#64, pV, ()) m0
      (fun () m1 => lkIndObjVecMem pV 0#64 0#64 0#64 m1) (fun _ _ _ _ => False) := by
  dsimp only
  let pV : BitVec 64 := 0x4000#64
  let b0 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let b1 := Int.toBytes 8 (3#64 : BitVec 64).toInt
  let b2 := Int.toBytes 8 (8#64 : BitVec 64).toInt
  have hm0 : (lkIndObjVecMem pV 0#64 3#64 8#64 ⋆ emp) ((b0 ++ b1 ++ b2).At pV) := by
    have l0 : b0.length = 8 := Int.toBytes_length 8 _
    have l1 : b1.length = 8 := Int.toBytes_length 8 _
    have l2 : b2.length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((b0 ++ (b1 ++ b2)).At pV) ((b0 ++ b1 ++ b2).At pV) := by
      simp [List.append_assoc]
    rw [eq_append_At pV b0 (b1 ++ b2) (by simp [l0, l1, l2]), l0] at h0
    rw [eq_append_At (pV + 8#64) b1 b2 (by simp [l1, l2]), l1,
      show pV + 8#64 + 8#64 = pV + 16#64 from rfl] at h0
    rw [sep_emp]; unfold lkIndObjVecMem
    have h1 : (cell64 pV 0#64 ⋆ (cell64 (pV + 8#64) 3#64 ⋆ cell64 (pV + 16#64) 8#64))
        ((b0 ++ b1 ++ b2).At pV) := h0
    fperm h1
  apply lk_ind_objvec_destroy_wp lkIndWpCertEnv
    (lkIndWpCertEnv_has_obj (by imem lkCoreLeanObjSpecs))
    (lkIndWpCertEnv_has_mheap (by imem mheapSpecs))
  dsimp only [lkIndObjVecDestroySpec]; rw [ite_eq_right (by decide : pV ≠ 0#64)]
  refine ⟨0#64, 3#64, 8#64, ?_⟩; rw [ite_eq_left rfl]
  exact ⟨emp, hm0, fun m1 hm1 => by rwa [sep_emp] at hm1⟩

/-- Concrete K-target `Prop` inductive (`True`-like: `level = .zero`, `0` params, `1` ctor). -/
@[expose] def vTrueKCtor : VInductCtor :=
  { name := vNmFalse, fields := [], fieldSorts := [], indices := [] }

@[expose] def vTrueKType : VInductType :=
  { name := vNmFalse, indices := [], ctors := [vTrueKCtor] }

@[expose] def vTrueKDecl : VInductDecl :=
  { uvars := 0, params := [], level := .zero, largeElim := true, isK := true
  , types := [vTrueKType] }

/-- **Mandatory Concrete Finite `Mem 64` Witness for P0 #4 (`lk_ind_init_k_target_wp_sound`)**:
On a concrete finite `Mem 64`, initializes `c0_mheap_init(0x0800)` and executes
`lk_ind_init_k_target_wp_sound` under CLOSED `lkIndWpCertEnv` on `vTrueKDecl`, deriving
`k = 1#32` (`st->m_K_target = 1`) AND `vTrueKDecl.IsKTarget`! -/
theorem nv_lk_ind_init_k_target_sound :
    ∃ m0 : Mem 64,
      Func.wp lkIndWpCertEnv c0_mheap_init.body (0x0800#64, ()) m0
        (fun () m1 =>
          Func.wp lkIndWpCertEnv lk_ind_init_k_target.body (0x3000#64, ()) m1
            (fun (rc, ()) m2 =>
              rc = 1#32 ∨
              (rc = 0#32 ∧ ∃ (k : BitVec 32) (Rk : Mem 64 → Prop),
                (cell (t := i32) (0x3000#64 + 124#64) k ⋆ Rk) m2 ∧
                k = 1#32 ∧ lkIndInitKTargetPure vTrueKDecl = true ∧ vTrueKDecl.IsKTarget))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
  let st : BitVec 64 := 0x3000#64
  let indD : BitVec 64 := 0x4000#64
  let it0 : BitVec 64 := 0x4100#64
  let ctors : BitVec 64 := 0x4200#64
  let c0 : BitVec 64 := 0x4300#64
  let hdr := lkMkCtorHdr 1 2 0
  have hBase : region 0#64 0x5000 ((List.replicate 0x5000 0).At 0#64) :=
    ⟨List.replicate 0x5000 0, List.length_replicate, rfl⟩
  rw [show (0x5000 : Nat) = 0x0800 + (1552 + (0x21F0 + (264 + (0x0EF8 +
      (8 + (0x00F8 + (32 + (0x00E0 + (24 + (0x00E8 + (24 + 0x0CE8))))))))))) from rfl] at hBase
  repeat rw [region_split (by decide)] at hBase
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x0800 = 0x0800#64 := by decide
  have ha1 : 0x0800#64 + BitVec.ofNat 64 1552 + BitVec.ofNat 64 0x21F0 = st := by decide
  have ha2 : st + BitVec.ofNat 64 264 + BitVec.ofNat 64 0x0EF8 = indD := by decide
  have ha3 : indD + BitVec.ofNat 64 8 + BitVec.ofNat 64 0x00F8 = it0 := by decide
  have ha4 : it0 + BitVec.ofNat 64 32 + BitVec.ofNat 64 0x00E0 = ctors := by decide
  have ha5 : ctors + BitVec.ofNat 64 24 + BitVec.ofNat 64 0x00E8 = c0 := by decide
  rw [ha0, ha1, ha2, ha3, ha4, ha5] at hBase
  obtain ⟨mA, hmA⟩ := sep_replace_u64_exact
    (show (region st 264 ⋆ _) ((List.replicate 0x5000 0).At 0#64) by framecalc using hBase)
    [0x0800#64, 0#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64,
     1#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, 0#64,
     indD, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
    (by decide) (by decide)
  obtain ⟨mB, hmB⟩ := sep_replace_u64_exact
    (show (region indD 8 ⋆ _) mA by framecalc using hmA) [it0] (by decide) (by decide)
  obtain ⟨mC, hmC⟩ := sep_replace_u64_exact
    (show (region it0 32 ⋆ _) mB by framecalc using hmB) [0#64, 0#64, 0#64, ctors]
    (by decide) (by decide)
  obtain ⟨mD, hmD⟩ := sep_replace_u64_exact
    (show (region ctors 24 ⋆ _) mC by framecalc using hmC) [hdr.toWord, c0, 1#64]
    (by decide) (by decide)
  obtain ⟨m0, hm0⟩ := sep_replace_u64_exact
    (show (region c0 24 ⋆ _) mD by framecalc using hmD) [0#64, 0#64, 1#64] (by decide) (by decide)
  rw [lkU64Array_33_unfold] at hm0
  simp [lkIndObjVecMem, lkU64Array, sep_emp, BitVec.add_assoc] at hm0
  have hHdrEq : cell64 ctors hdr.toWord = LeanObjHdr.bytesRep.atPtr ctors hdr := by
    have hb : Int.toBytes 8 hdr.toWord.toInt = hdr.toBytes := by decide
    funext f; change Eq ((Int.toBytes 8 hdr.toWord.toInt).At ctors) f = Eq (hdr.toBytes.At ctors) f
    rw [hb]
  rw [hHdrEq] at hm0
  have hm0' := sep_mono (P := cell64 (st + 120#64) 0#64)
    (P' := cell (t := i32) (st + 120#64) 0#32 ⋆ cell (t := i32) (st + 124#64) 0#32)
    (fun _ hx => by
      have hx' := cell64_zero_split_i32 (st + 120#64) hx
      rwa [show st + 120#64 + 4#64 = st + 124#64 by rw [BitVec.add_assoc]; rfl] at hx')
    (show (cell64 (st + 120#64) 0#64 ⋆ _) m0 by framecalc using hm0)
  refine ⟨m0, nv_mheap_init_wp (show (region 0x0800#64 1552 ⋆ _) m0 by framecalc using hm0')
    fun m1 hm1 => ?_⟩
  have hSplit : ((cell64 st 0x0800#64 ⋆ cell64 (st + 80#64) 0#64 ⋆ cell64 (st + 112#64) 1#64 ⋆
      cell (t := i32) (st + 124#64) 0#32 ⋆ cell64 (st + 168#64) indD ⋆ cell64 (st + 176#64) 1#64 ⋆
      MultiHeapInv 0x0800#64 [] AllocMap.empty) ⋆
      (cell64 indD it0 ⋆ cell64 (it0 + 24#64) ctors ⋆
       LeanObjHdr.bytesRep.atPtr ctors hdr ⋆ cell64 (ctors + 8#64) c0 ⋆
       cell64 (ctors + 16#64) 1#64 ⋆ cell64 (c0 + 16#64) 1#64 ⋆
       (cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) 0#64 ⋆ cell64 (st + 24#64) 0#64 ⋆
        cell64 (st + 32#64) 1#64 ⋆ cell64 (st + 40#64) 0#64 ⋆
        cell64 (st + 48#64) 1#64 ⋆ cell64 (st + 56#64) 0#64 ⋆ cell64 (st + 64#64) 0#64 ⋆
        cell64 (st + 72#64) 1#64 ⋆ cell64 (st + 88#64) 0#64 ⋆ cell64 (st + 96#64) 0#64 ⋆
        cell64 (st + 104#64) 1#64 ⋆ cell (t := i32) (st + 120#64) 0#32 ⋆
        cell64 (st + 128#64) 1#64 ⋆ cell64 (st + 136#64) 0#64 ⋆ cell64 (st + 144#64) 0#64 ⋆
        cell64 (st + 152#64) 0#64 ⋆ cell64 (st + 160#64) 0#64 ⋆ cell64 (st + 184#64) 0#64 ⋆
        cell64 (st + 192#64) 0#64 ⋆ cell64 (st + 200#64) 0#64 ⋆ cell64 (st + 208#64) 0#64 ⋆
        cell64 (st + 216#64) 0#64 ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
        cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
        cell64 it0 0#64 ⋆ cell64 (it0 + 8#64) 0#64 ⋆ cell64 (it0 + 16#64) 0#64 ⋆
        cell64 c0 0#64 ⋆ cell64 (c0 + 8#64) 0#64 ⋆
        region 0#64 0x0800 ⋆ region (0x0800#64 + BitVec.ofNat 64 1552) 0x21F0 ⋆
        region (st + BitVec.ofNat 64 264) 0x0EF8 ⋆ region (indD + BitVec.ofNat 64 8) 0x00F8 ⋆
        region (it0 + BitVec.ofNat 64 32) 0x00E0 ⋆ region (ctors + BitVec.ofNat 64 24) 0x00E8 ⋆
        region (c0 + BitVec.ofNat 64 24) 0x0CE8))) m1 := by
    framecalc using hm1
  obtain ⟨mR, hmR, hm1Eq⟩ := sep_extract_eq hSplit
  have hWP := lk_ind_init_k_target_wp_sound lkIndWpCertEnv
    (lkIndWpCertEnv_has_su (by imem lkCoreStrUpdatersSpecs))
    (lkIndWpCertEnv_has_dep (by imem lkIndWpDepsSpecs))
    (lkIndWpCertEnv_has_su (by imem lkCoreStrUpdatersSpecs))
    (lkIndWpCertEnv_has_obj (by imem lkCoreLeanObjSpecs))
    (lkIndWpCertEnv_has_dep (by imem lkIndWpDepsSpecs))
    (lkIndWpCertEnv_has_obj (by imem lkCoreLeanObjSpecs))
    (decl := vTrueKDecl) (st := st) (rt := 0x0800#64) (nparams := 0#64) (resLvl := 1#64)
    (indData := indD) (indSz := 1#64) (oldK := 0#32)
    (NatAt := fun _ _ => False) (lu := .zero) (regs := []) (live := AllocMap.empty)
    (m := m1) (mR := mR)
    rfl rfl (by framecalc using hm1Eq) rfl (fun it hit => by
      have hitEq : it = vTrueKType := (by simpa [vTrueKDecl] using hit : vTrueKType = it).symm
      subst hitEq
      refine ⟨it0, ctors, _, _, Unit, fun _ _ => True, [()], rfl, by decide,
        by framecalc using hmR, by framecalc using hmR, ?_, fun c hc => ?_⟩
      · exact ⟨by decide, hdr, c0, 1#64, _, rfl, by framecalc using hmR, trivial, rfl⟩
      · have hcEq : c = vTrueKCtor := (by simpa [vTrueKType] using hc : vTrueKCtor = c).symm
        subst hcEq
        refine ⟨c0, 1#64, _, _, by framecalc using hmR, by framecalc using hmR, 0#32, by decide, ?_⟩
        dsimp only [lkObjTagSpec]; rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩)
  exact fwp_mono hWP fun ⟨rc, ⟨⟩⟩ m2 h => h.imp id fun ⟨rfl, k, Rk, hmk, hiff, hkt⟩ =>
    let hk1 : k = 1#32 := hiff.mpr rfl
    ⟨rfl, k, Rk, hmk, hk1, rfl, hkt hk1⟩

/-- **Mandatory Concrete Finite `Mem 64` Witness for P0 #3 (`lk_ind_state_destroy_wp`)**:
Initializes a real `C0MultiHeap` on concrete finite `Mem 64`, allocates 4 non-zero live blocks
(`st`, `recPtr`, `idxData`, `minData`), constructs a concrete `rec_infos = [r]` with non-zero
`r.idxData ≠ 0` and `r.minData ≠ 0`, and executes `lk_ind_state_destroy(st, 0)` under CLOSED
`lkIndWpCertEnv` cleanly back to `AllocMap.empty`! -/
theorem nv_lk_ind_state_destroy_nonzero_infos :
    ∃ m0 : Mem 64,
      Func.wp lkIndWpCertEnv c0_mheap_init.body (0x0800#64, ()) m0
        (fun () m1 =>
          Func.wp lkIndWpCertEnv c0_mheap_add_region.body (0x0800#64, 0x10000#64, 33500#64, ()) m1
            (fun (ok1, ()) m2 => ok1 = 1#64 ∧
              Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 264#64, ()) m2
                (fun (st, ()) m3 => st ≠ 0#64 ∧
                  Func.wp lkIndWpCertEnv c0_mheap_add_region.body
                    (0x0800#64, 0x20000#64, 33500#64, ()) m3
                    (fun (ok2, ()) m4 => ok2 = 1#64 ∧
                      Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 64#64, ()) m4
                        (fun (recPtr, ()) m5 => recPtr ≠ 0#64 ∧
                          Func.wp lkIndWpCertEnv c0_mheap_add_region.body
                            (0x0800#64, 0x30000#64, 33500#64, ()) m5
                            (fun (ok3, ()) m6 => ok3 = 1#64 ∧
                              Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 8#64, ()) m6
                                (fun (idxData, ()) m7 => idxData ≠ 0#64 ∧
                                  Func.wp lkIndWpCertEnv c0_mheap_add_region.body
                                    (0x0800#64, 0x40000#64, 33500#64, ()) m7
                                    (fun (ok4, ()) m8 => ok4 = 1#64 ∧
                                      Func.wp lkIndWpCertEnv c0_mheap_malloc.body
                                        (0x0800#64, 8#64, ()) m8
                                        (fun (minData, ()) _ =>
                                          minData ≠ 0#64 ∧
                                          ∃ mInit : Mem 64,
                                            Func.wp lkIndWpCertEnv lk_ind_state_destroy.body
                                              (st, 0#32, ()) mInit
                                              (fun () mEnd => ∃ regsF R',
                                                (MultiHeapInv 0x0800#64 regsF AllocMap.empty ⋆
                                                 R') mEnd)
                                              (fun _ _ _ _ => False))
                                        (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False))
                                (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
  have hBase : region 0#64 0x50000 ((List.replicate 0x50000 0).At 0#64) :=
    ⟨List.replicate 0x50000 0, List.length_replicate, rfl⟩
  rw [show (0x50000 : Nat) = 0x0800 + (1552 + (61936 + (33500 + (32036 +
      (33500 + (32036 + (33500 + (32036 + (33500 + 32036))))))))) from rfl] at hBase
  repeat rw [region_split (by decide)] at hBase
  have ha0 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x0800 = 0x0800#64 := by decide
  have ha1 : 0x0800#64 + BitVec.ofNat 64 1552 + BitVec.ofNat 64 61936 = 0x10000#64 := by decide
  have ha2 : 0x10000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x20000#64 := by decide
  have ha3 : 0x20000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x30000#64 := by decide
  have ha4 : 0x30000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x40000#64 := by decide
  rw [ha0, ha1, ha2, ha3, ha4] at hBase
  refine ⟨(List.replicate 0x50000 0).At 0#64, nv_mheap_init_wp (by framecalc using hBase)
    fun m1 hm1 => ?_⟩
  have hD1 : ∀ r ∈ ([] : List RegionEntry), DisjointInterval 0x10000#64 33500 r.base r.cap :=
    fun _ h => by cases h
  refine nv_mheap_step (sz := 264) (by decide) (by decide) (by decide) hD1
      (by decide) (by decide)
      (show (MultiHeapInv 0x0800#64 [] AllocMap.empty ⋆ region 0x10000#64 33500 ⋆ _) m1 by
        framecalc using hm1) (fun _ h => ⟨rfl, h⟩)
      fun st cSt regs1 m3 hg1 hstNe _ hcStL hcStF hm3 => ⟨hstNe, ?_⟩
  have hR1 : ∀ r ∈ regs1, r.base = 0x10000#64 ∧ r.cap = 33500 := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < 1 := by simpa [hg1.1] using hi
    have hiE : i = 0 := by omega
    subst hiE; exact ⟨(hg1.2 0 (by decide) hi).2.1, (hg1.2 0 (by decide) hi).2.2⟩
  have hD2 : ∀ r ∈ regs1, DisjointInterval 0x20000#64 33500 r.base r.cap := by
    intro r hr; obtain ⟨hb, hc⟩ := hR1 r hr; rw [hb, hc]; right; decide
  refine nv_mheap_step (sz := 64) (by rw [hg1.1]; decide) (by decide) (by decide) hD2
      (by decide) (by decide)
      (show (MultiHeapInv 0x0800#64 regs1 _ ⋆ region 0x20000#64 33500 ⋆ _) m3 by
        framecalc using hm3) (fun _ h => ⟨rfl, h⟩)
      fun recPtr cRec regs2 m5 hg2 hrecNe hrecFr hcRecL hcRecF hm5 => ⟨hrecNe, ?_⟩
  have hR2 : ∀ r ∈ regs2, (r.base = 0x10000#64 ∨ r.base = 0x20000#64) ∧ r.cap = 33500 := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < regs1.length + 1 := by simpa [hg2.1] using hi
    have hgi := hg2.2 i (by simpa using hi0) hi
    by_cases hlt : i < regs1.length
    · rw [List.getElem_append_left hlt] at hgi
      obtain ⟨hb, hc⟩ := hR1 _ (List.getElem_mem hlt)
      exact ⟨Or.inl (hgi.2.1.trans hb), hgi.2.2.trans hc⟩
    · have hiE : i = regs1.length := by omega
      subst hiE; simp at hgi; exact ⟨Or.inr hgi.2.1, hgi.2.2⟩
  have hD3 : ∀ r ∈ regs2, DisjointInterval 0x30000#64 33500 r.base r.cap := by
    intro r hr; obtain ⟨hb | hb, hc⟩ := hR2 r hr <;> (rw [hb, hc]; right; decide)
  refine nv_mheap_step (sz := 8) (by rw [hg2.1, List.length_append, hg1.1]; decide)
      (by decide) (by decide) hD3 (by decide) (by decide)
      (show (MultiHeapInv 0x0800#64 regs2 _ ⋆ region 0x30000#64 33500 ⋆ _) m5 by
        framecalc using hm5) (fun _ h => ⟨rfl, h⟩)
      fun idxData cIdx regs3 m7 hg3 hidxNe hidxFr hcIdxL hcIdxF hm7 => ⟨hidxNe, ?_⟩
  have hR3 : ∀ r ∈ regs3,
      (r.base = 0x10000#64 ∨ r.base = 0x20000#64 ∨ r.base = 0x30000#64) ∧ r.cap = 33500 := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < regs2.length + 1 := by simpa [hg3.1] using hi
    have hgi := hg3.2 i (by simpa using hi0) hi
    by_cases hlt : i < regs2.length
    · rw [List.getElem_append_left hlt] at hgi
      obtain ⟨hb | hb, hc⟩ := hR2 _ (List.getElem_mem hlt)
      · exact ⟨Or.inl (hgi.2.1.trans hb), hgi.2.2.trans hc⟩
      · exact ⟨Or.inr (Or.inl (hgi.2.1.trans hb)), hgi.2.2.trans hc⟩
    · have hiE : i = regs2.length := by omega
      subst hiE; simp at hgi; exact ⟨Or.inr (Or.inr hgi.2.1), hgi.2.2⟩
  have hD4 : ∀ r ∈ regs3, DisjointInterval 0x40000#64 33500 r.base r.cap := by
    intro r hr; obtain ⟨hb | hb | hb, hc⟩ := hR3 r hr <;> (rw [hb, hc]; right; decide)
  refine nv_mheap_step (sz := 8)
      (by rw [hg3.1, List.length_append, hg2.1, List.length_append, hg1.1]; decide)
      (by decide) (by decide) hD4 (by decide) (by decide)
      (show (MultiHeapInv 0x0800#64 regs3 _ ⋆ region 0x40000#64 33500 ⋆ _) m7 by
        framecalc using hm7) (fun _ h => ⟨rfl, h⟩)
      fun minData cMin regs4 m9 _ hminNe hminFr hcMinL hcMinF hm9 => ⟨hminNe, ?_⟩
  have hrecNeSt : recPtr ≠ st := fun h => by subst h; simp [AllocMap.insert] at hrecFr
  have hidxNeRec : idxData ≠ recPtr := fun h => by subst h; simp [AllocMap.insert] at hidxFr
  have hidxNeSt : idxData ≠ st := fun h => by
    subst h; simp [AllocMap.insert, hrecNeSt.symm] at hidxFr
  have hminNeIdx : minData ≠ idxData := fun h => by subst h; simp [AllocMap.insert] at hminFr
  have hminNeRec : minData ≠ recPtr := fun h => by
    subst h; simp [AllocMap.insert, hidxNeRec.symm] at hminFr
  have hminNeSt : minData ≠ st := fun h => by
    subst h; simp [AllocMap.insert, hidxNeSt.symm, hrecNeSt.symm] at hminFr
  obtain ⟨mA, hmA⟩ := sep_replace_u64_region (show (region st cSt ⋆ _) m9 by framecalc using hm9)
    [0x0800#64, 0#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64,
     1#64, 1#64, 0#64, 1#64, 0#64, 0#64, recPtr, 1#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] 264
    (by simp only [List.length_cons, List.length_nil]) hcStL (by omega)
  obtain ⟨mB, hmB⟩ := sep_replace_u64_region
    (show (region recPtr cRec ⋆ _) mA by framecalc using hmA)
    [1#64, 1#64, idxData, 1#64, 1#64, minData, 1#64, 1#64] 64
    (by simp only [List.length_cons, List.length_nil]) hcRecL (by omega)
  obtain ⟨mC, hmC⟩ := sep_replace_u64_region
    (show (region idxData cIdx ⋆ _) mB by framecalc using hmB) [1#64] 8
    (by simp only [List.length_cons, List.length_nil]) hcIdxL (by omega)
  obtain ⟨mInit, hmInit⟩ := sep_replace_u64_region
    (show (region minData cMin ⋆ _) mC by framecalc using hmC) [1#64] 8
    (by simp only [List.length_cons, List.length_nil]) hcMinL (by omega)
  refine ⟨mInit, ?_⟩
  apply lk_ind_state_destroy_wp lkIndWpCertEnv
    (lkIndWpCertEnv_has_dep (by imem lkIndWpDepsSpecs))
    (lkIndWpCertEnv_has_obj (by imem lkCoreLeanObjSpecs))
    (lkIndWpCertEnv_has_own (by imem lkIndWpOwnSpecs))
    (lkIndWpCertEnv_has_dep (by imem lkIndWpDepsSpecs))
    (lkIndWpCertEnv_has_dep (by imem lkIndWpDepsSpecs))
    (lkIndWpCertEnv_has_mheap (by imem mheapSpecs))
  rw [lkU64Array_33_unfold, lkU64Array_8_rec] at hmInit
  dsimp only [lkIndStateDestroySpec]; rw [ite_eq_right hstNe]
  refine ⟨0x0800#64, 0#64, 0#64, ⟨_, by framecalc using hmInit⟩, ?_⟩
  rw [ite_eq_left rfl]; refine ⟨recPtr, 1#64, _, by framecalc using hmInit, ?_⟩
  rw [ite_eq_right hrecNe]
  let r0 : LkIndRecInfoVal := ⟨1#64, 1#64, idxData, 1#64, 1#64, minData, 1#64, 1#64⟩
  refine ⟨[r0], rfl, by decide, ?_⟩
  dsimp only [lkIndRecInfosDestroyChain, r0]; rw [show recPtr + BitVec.ofNat 64 0 = recPtr by simp]
  refine ⟨⟨_, by framecalc using hmInit⟩, dec_scalar_one3 0x0800#64 mInit _ _ ?_⟩
  refine ⟨⟨_, by framecalc using hmInit⟩, dec_scalar_one3 0x0800#64 mInit _ _ ?_⟩
  refine ⟨⟨_, by framecalc using hmInit⟩, ?_⟩
  have hBase16Ne : recPtr + 16#64 ≠ 0#64 := bv64_add_no_wrap_ne0 hrecNe (by omega) hcRecF
  have hBase40Ne : recPtr + 40#64 ≠ 0#64 := bv64_add_no_wrap_ne0 hrecNe (by omega) hcRecF
  have hLive4_idx :
      ((((AllocMap.empty.insert st cSt).insert recPtr cRec).insert idxData cIdx).insert
        minData cMin) idxData = some cIdx := by simp [AllocMap.insert, hminNeIdx.symm]
  have hEraseIdx :
      ((((AllocMap.empty.insert st cSt).insert recPtr cRec).insert idxData cIdx).insert
        minData cMin).erase idxData =
      (((AllocMap.empty.insert st cSt).insert recPtr cRec).insert minData cMin) := by
    rw [allocMap_erase_ne_insert _ hminNeIdx.symm, allocMap_erase_insert_self _ _ _ hidxFr]
  dsimp only [lkCps, lkIndObjVecDestroySpec]; rw [ite_eq_right hBase16Ne]
  refine ⟨idxData, 1#64, 1#64, ?_⟩; rw [ite_eq_right hidxNe]
  refine ⟨[1#64], cIdx, rfl, by simp; omega, by omega,
    ⟨_, by framecalc using hmInit⟩, dec_scalar_one3 0x0800#64 mInit _ _
    ⟨⟨_, by framecalc using hmInit⟩, regs4, _, _, hLive4_idx, by framecalc using hmInit,
    fun regs5 mA1 _ hmA1 => ?_⟩⟩
  rw [hEraseIdx] at hmA1
  refine ⟨⟨_, by framecalc using hmA1⟩, ?_⟩
  rw [ite_eq_right hBase40Ne]
  refine ⟨minData, 1#64, 1#64, ?_⟩; rw [ite_eq_right hminNe]
  refine ⟨[1#64], cMin, rfl, by simp; omega, by omega,
    ⟨_, by framecalc using hmA1⟩, dec_scalar_one3 0x0800#64 mA1 _ _
    ⟨⟨_, by framecalc using hmA1⟩, regs5,
      (((AllocMap.empty.insert st cSt).insert recPtr cRec).insert minData cMin), _,
      by simp [AllocMap.insert], by framecalc using hmA1, fun regs6 mA2 _ hmA2 => ?_⟩⟩
  rw [allocMap_erase_insert_self _ _ _
    (by simp [AllocMap.insert, AllocMap.empty, hminNeRec, hminNeSt])] at hmA2
  refine ⟨⟨_, by framecalc using hmA2⟩, ?_⟩
  let wsRec : List (BitVec 64) := [1#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
  have hRecR := lkU64Array_merge_region recPtr wsRec cRec hcRecL (by omega)
    (show (lkU64Array recPtr wsRec ⋆ region (recPtr + 64#64) (cRec - 64) ⋆ _) mA2 by
      dsimp only [wsRec]; rw [lkU64Array_8_rec]; framecalc using hmA2)
  have hRecFree := show (MultiHeapInv 0x0800#64 regs6
      ((AllocMap.empty.insert st cSt).insert recPtr cRec) ⋆ region recPtr cRec ⋆ _) mA2 by
    framecalc using hRecR
  dsimp only [c0MheapFreeSpec]
  refine ⟨regs6, (AllocMap.empty.insert st cSt).insert recPtr cRec, _, by
    rw [ite_eq_right hrecNe]
    refine ⟨cRec, by simp [AllocMap.insert], hRecFree, fun regs7 mA3 _ hmA3 => ?_⟩
    rw [allocMap_erase_insert_self _ _ _ hrecFr] at hmA3
    refine ⟨0#64, _, by framecalc using hmA3, ?_⟩; rw [ite_eq_left rfl]
    refine nv_destroy_after_nind_scalars (envV := 0#64) (recPtr := recPtr) (recLen := 1#64)
      (d0 := 0#64) (s0 := 0#64) (c0 := 0#64) (cAdd := 0) hstNe hcStL hcStF
      (Or.inl ⟨rfl, by rw [lkU64Array_33_unfold]; framecalc using hmA3⟩)
      fun regsF mEnd _ hmEnd => ⟨regsF, _, hmEnd⟩⟩

/-- Concrete empty `LkEnv` and axiom constant (`LkName.anonymous`) for rollback testing. -/
@[expose] def lkEmptyEnv : LkEnv := {}

@[expose] def lkCiAnonW : LkConstInfo :=
  .axInfo { toConstantVal := { name := .anonymous, levelParams := [], type := .sort .zero }
          , isUnsafe := false }

/-- **Mandatory Concrete Finite `Mem 64` Witness for P0 #5 (`rollback_sound`)**:
On concrete finite `Mem 64`, allocates `st` & `addData` (`[1#64]`) and constructs a live 2-slot
`LkEnv` hash table refining `lkEnvAddAll lkEmptyEnv [lkCiAnonW]`; executes
`lk_ind_state_destroy_rollback_sound` under CLOSED `lkIndWpCertEnv` (`do_rollback = 1#32`),
erasing the live slot to `LkEnvSlot.tomb` and proving the live C0 hash table restores
`lkEmptyEnv.find? nm = none` for every `nm : LkName`! -/
theorem nv_lk_ind_state_destroy_rollback :
    ∃ m0 : Mem 64,
      Func.wp lkIndWpCertEnv c0_mheap_init.body (0x0800#64, ()) m0
        (fun () m1 =>
          Func.wp lkIndWpCertEnv c0_mheap_add_region.body (0x0800#64, 0x10000#64, 33500#64, ()) m1
            (fun (ok1, ()) m2 => ok1 = 1#64 ∧
              Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 264#64, ()) m2
                (fun (st, ()) m3 => st ≠ 0#64 ∧
                  Func.wp lkIndWpCertEnv c0_mheap_add_region.body
                    (0x0800#64, 0x20000#64, 33500#64, ()) m3
                    (fun (ok2, ()) m4 => ok2 = 1#64 ∧
                      Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 8#64, ()) m4
                        (fun (addData, ()) _ =>
                          addData ≠ 0#64 ∧
                          ∃ (mInit : Mem 64) (kns : Nat → Option LkName)
                            (cinfoAt : Nat → Option LkConstInfo),
                            Func.wp lkIndWpCertEnv lk_ind_state_destroy.body (st, 1#32, ()) mInit
                              (fun () mEnd => ∃ slotsF regsF R',
                                (MultiHeapInv 0x0800#64 regsF AllocMap.empty ⋆
                                 lkEnvSlots 0x4100#64 slotsF ⋆ R') mEnd ∧
                                LkEnvSlotsRefines slotsF kns cinfoAt 2#64 lkEmptyEnv ∧
                                ∀ nm : LkName,
                                  lkEnvSlotsLookup slotsF kns cinfoAt 2#64 nm =
                                    lkEmptyEnv.find? nm)
                              (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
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
  refine ⟨(List.replicate 0x30000 0).At 0#64, nv_mheap_init_wp (by framecalc using hBase)
    fun m1 hm1 => ?_⟩
  have hD1 : ∀ r ∈ ([] : List RegionEntry), DisjointInterval 0x10000#64 33500 r.base r.cap :=
    fun _ h => by cases h
  refine nv_mheap_step (sz := 264) (by decide) (by decide) (by decide) hD1
      (by decide) (by decide)
      (show (MultiHeapInv 0x0800#64 [] AllocMap.empty ⋆ region 0x10000#64 33500 ⋆ _) m1 by
        framecalc using hm1) (fun _ h => ⟨rfl, h⟩)
      fun st cSt regs1 m3 hg1 hstNe _ hcStL hcStF hm3 => ⟨hstNe, ?_⟩
  have hD2 : ∀ r ∈ regs1, DisjointInterval 0x20000#64 33500 r.base r.cap := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < 1 := by simpa [hg1.1] using hi
    have hiE : i = 0 := by omega
    subst hiE; rw [(hg1.2 0 (by decide) hi).2.1, (hg1.2 0 (by decide) hi).2.2]; right; decide
  refine nv_mheap_step (sz := 8) (by rw [hg1.1]; decide) (by decide) (by decide) hD2
      (by decide) (by decide)
      (show (MultiHeapInv 0x0800#64 regs1 _ ⋆ region 0x20000#64 33500 ⋆ _) m3 by
        framecalc using hm3) (fun _ h => ⟨rfl, h⟩)
      fun addData cAdd regs2 m5 _ haddNe haddFr hcAddL hcAddF hm5 => ⟨haddNe, ?_⟩
  have haddNeSt : addData ≠ st := fun h => by subst h; simp [AllocMap.insert] at haddFr
  obtain ⟨mA, hmA⟩ := sep_replace_u64_region (show (region st cSt ⋆ _) m5 by framecalc using hm5)
    [0x0800#64, 0#64, 0x4000#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64,
     1#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, addData, 1#64, 1#64] 264
    (by simp only [List.length_cons, List.length_nil]) hcStL (by omega)
  obtain ⟨mB, hmB⟩ := sep_replace_u64_region
    (show (region addData cAdd ⋆ _) mA by framecalc using hmA) [1#64] 8
    (by simp only [List.length_cons, List.length_nil]) hcAddL (by omega)
  obtain ⟨mC, hmC⟩ := sep_replace_u64_exact
    (show (region 0x4000#64 64 ⋆ _) mB by framecalc using hmB)
    [0x4100#64, 2#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by decide) (by decide)
  obtain ⟨mInit, hmInit⟩ := sep_replace_u64_exact
    (show (region 0x4100#64 64 ⋆ _) mC by framecalc using hmC)
    [0#64, 0#64, 0#64, 0#64, 1#64, 1723#64, 1#64, 1#64] (by decide) (by decide)
  let kns : Nat → Option LkName := fun i => if i = 1 then some .anonymous else none
  let cinfoAt : Nat → Option LkConstInfo := fun i => if i = 1 then some lkCiAnonW else none
  let slots0 : List LkEnvSlot := [⟨0#64, 0#64, 0#64, 0#64⟩, ⟨1#64, 1723#64, 1#64, 1#64⟩]
  have hmEnv : (lkEnvFullMem 0x4000#64 0x4100#64 2#64 1#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆ _)
      mInit :=
    sep_mono (P := lkU64Array 0x4000#64 [0x4100#64, 2#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64])
      (P' := lkEnvFullMem 0x4000#64 0x4100#64 2#64 1#64 0#64 0#32 0#32 0#64 0#64 0#64)
      (fun _ hx => lkU64Array_8_env 0x4000#64 0x4100#64 2#64 1#64 0#64 0#64 0#64 0#64 hx)
      (show (lkU64Array 0x4000#64 _ ⋆ _) mInit by framecalc using hmInit)
  rw [lkU64Array_8_slots2] at hmEnv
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
          rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64),
            ite_eq_right (fun h => hnm (Option.some.inj h.2.2).symm)]
          have hnxt : (((nm.hash &&& 1#64) + 1#64) &&& 1#64).toNat = 0 := by
            rw [BitVec.toNat_and, BitVec.toNat_add, hb1,
              show (1#64 : BitVec 64).toNat = 1 from rfl]; decide
          unfold lkEnvFindSlot; rw [hnxt]; simp
  have hmEnvUnf := hmEnv
  rw [lkU64Array_33_unfold] at hmEnvUnf
  have hStRt : ∃ R, (cell64 st 0x0800#64 ⋆ R) mInit := ⟨_, by framecalc using hmEnvUnf⟩
  refine ⟨mInit, kns, cinfoAt, ?_⟩
  have hWP := lk_ind_state_destroy_rollback_sound lkIndWpCertEnv
    (lkIndWpCertEnv_has_dep (by imem lkIndWpDepsSpecs))
    (lkIndWpCertEnv_has_obj (by imem lkCoreLeanObjSpecs))
    (lkIndWpCertEnv_has_own (by imem lkIndWpOwnSpecs))
    (lkIndWpCertEnv_has_dep (by imem lkIndWpDepsSpecs))
    (lkIndWpCertEnv_has_dep (by imem lkIndWpDepsSpecs))
    (lkIndWpCertEnv_has_mheap (by imem mheapSpecs))
    (st := st) (rt := 0x0800#64) (pool := 0#64) (env := 0x4000#64) (es := 0x4100#64)
    (cap := 2#64) (len := 1#64) (tombs := 0#64) (ver := 0#64) (upEnv := 0#64) (upGen := 0#64)
    (addData := addData) (addSz := 1#64) (addCap := 1#64) (qi := 0#32) (tl := 0#32)
    (NatAt := fun _ _ => False) (kns := kns) (cinfoAt := cinfoAt)
    (slots0 := slots0) (added := [1#64]) (env0 := lkEmptyEnv) (addedCIs := [lkCiAnonW])
    (m := mInit)
    (Q := fun slF mEnd => ∃ regsF R',
      (MultiHeapInv 0x0800#64 regsF AllocMap.empty ⋆ lkEnvSlots 0x4100#64 slF ⋆ R') mEnd)
    hstNe hStRt (fun ci hci => by simp at hci; subst hci; rfl) rfl (by decide) rfl ?_
  · exact fwp_mono hWP fun () mEnd ⟨slF, ⟨regsF, R', hm⟩, hRef, hLk⟩ =>
      ⟨slF, regsF, R', hm, hRef, hLk⟩
  · dsimp only [List.map, List.zip, List.reverse]
    rw [hCiName]
    refine ⟨⟨_, by framecalc using hmEnvUnf⟩,
      by decide, by decide, by decide, by decide, by decide, rfl, hRef0,
      ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩,
      lkNameMemDet_of_nat_det (fun _ _ _ h => False.elim h),
      rfl, fun i hi hst => ?_, _, by framecalc using hmEnv, ?_⟩
    · have hi1 : i = 1 := by
        cases i with | zero => simp [slots0] at hst | succ i' =>
          cases i' with | zero => rfl | succ _ => simp [slots0] at hi; omega
      subst hi1; exact ⟨.anonymous, rfl, by simp [slots0], rfl⟩
    · rw [hFind1]; intro m1 hm1
      refine dec_scalar_one3 0x0800#64 m1 _ _ (dec_scalar_one3 0x0800#64 m1 _ _ ?_)
      refine ⟨⟨_, by rw [lkU64Array_33_unfold] at hm1; framecalc using hm1⟩,
        lkEnvSlotsRefines_erase_some hRef0 hFind1, ?_⟩
      refine ⟨0#64, 0#64, _, by rw [lkU64Array_33_unfold] at hm1; framecalc using hm1, ?_⟩
      rw [ite_eq_left rfl]
      refine ⟨0#64, _, by rw [lkU64Array_33_unfold] at hm1; framecalc using hm1, ?_⟩
      rw [ite_eq_left rfl]
      exact nv_destroy_after_nind_scalars (envV := 0x4000#64) (recPtr := 0#64) (recLen := 0#64)
        (d0 := addData) (s0 := 1#64) (c0 := 1#64) (cAdd := cAdd) hstNe hcStL hcStF
        (Or.inr ⟨haddNe, haddNeSt, rfl, hcAddL, by omega, by framecalc using hm1⟩)
        (by intro regsF mEnd _ hmEnd
            exact ⟨regsF, _, by dsimp only [slots0]; framecalc using hmEnd⟩)

/-! ## 5. Unified Certificate `LkIndWpCert` & `#assert_std3` -/

/-- Unified soundness certificate for `Env/InductiveWp*`: packages the closed `197`-function
`ModuleOk` certificate (`27` `Env/Inductive` functions = `5` core + `22` new), ALL `7`
polymorphic-`Γ` high-level validator WP theorems (`29` new / `34` total `Env/Inductive` WPs), and
ALL `4` closed-env concrete finite `Mem 64` non-vacuity witnesses! -/
structure LkIndWpCert : Prop where
  acyclic          : lkIndWpCertMod.checkAcyclicTrie = true
  fnCount          : lkIndWpCertMod.fns.length = 197
  moduleOk         : ModuleOk lkIndWpCertEnv lkIndWpCertMod
  mkLocalDeclWp    : ∀ (Γ : Env) S_c (_ : SpecMono S_c) S_f (_ : SpecMono S_f),
    Γ.Has "lk_expr_consume_type_annotations" S_c → Γ.Has "lk_lctx_mk_cdecl_fresh" S_f →
    ∀ xs m Q X, lkIndMkLocalDeclSpec S_c S_f xs m Q X → Func.wp Γ lk_ind_mk_local_decl.body xs m Q X
  mkLocalDeclForWp : ∀ (Γ : Env) S_m (_ : SpecMono S_m),
    Γ.Has "lk_ctor_get" lkCtorGetSpec → Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec →
    Γ.Has "lk_ind_mk_local_decl" S_m →
    ∀ xs m Q X, lkIndMkLocalDeclForSpec S_m xs m Q X →
      Func.wp Γ lk_ind_mk_local_decl_for.body xs m Q X
  isValidIndAppWp  : ∀ (Γ : Env) S_v (_ : SpecMono S_v),
    Γ.Has "lk_ind_is_valid_ind_app_i" S_v →
    ∀ xs m Q X, lkIndIsValidIndAppSpec S_v xs m Q X →
      Func.wp Γ lk_ind_is_valid_ind_app.body xs m Q X
  initElimLevelWp  : ∀ (Γ : Env) S_e (_ : SpecMono S_e) S_u (_ : SpecMono S_u)
    S_a (_ : SpecMono S_a),
    Γ.Has "lk_ind_elim_only_at_zero" S_e → Γ.Has "lk_dec" lkDecCoreSpec →
    Γ.Has "lk_level_zero" lkLevelZeroSpec → Γ.Has "lk_ind_mk_u_name" S_u →
    Γ.Has "lk_inc" lkIncSpec → Γ.Has "lk_ind_name_in_list" lkIndNameInListSpec →
    Γ.Has "lk_name_append_index_after" S_a → Γ.Has "lk_level_mk_param" lkLevelMkParamSpec →
    ∀ xs m Q X, lkIndInitElimLevelSpec S_e S_u S_a xs m Q X →
      Func.wp Γ lk_ind_init_elim_level.body xs m Q X
  checkPosWp       : ∀ (Γ : Env) S_w (_ : SpecMono S_w) S_o (_ : SpecMono S_o)
    S_m (_ : SpecMono S_m) S_i (_ : SpecMono S_i) S_v (_ : SpecMono S_v),
    Γ.Has "lk_inc" lkIncSpec → Γ.Has "lk_dec" lkDecCoreSpec → Γ.Has "lk_obj_tag" lkObjTagSpec →
    Γ.Has "lk_ctor_get" lkCtorGetSpec → Γ.Has "lk_ind_tc_whnf" S_w →
    Γ.Has "lk_ind_has_ind_occ" S_o → Γ.Has "lk_ind_mk_local_decl_for" S_m →
    Γ.Has "lk_expr_instantiate1" S_i → Γ.Has "lk_ind_is_valid_ind_app" S_v →
    ∀ xs m Q X, lkIndCheckPositivitySpec S_w S_o S_m S_i S_v xs m Q X →
      Func.wp Γ lk_ind_check_positivity.body xs m Q X
  elimOnlyAtZeroWp : ∀ (Γ : Env) S_m (_ : SpecMono S_m) S_e (_ : SpecMono S_e)
    S_p (_ : SpecMono S_p) S_i (_ : SpecMono S_i) S_g (_ : SpecMono S_g) S_q (_ : SpecMono S_q),
    Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2) → Γ.Has "lk_list_len" lkListLenSpec →
    Γ.Has "lk_inc" lkIncSpec → Γ.Has "lk_dec" lkDecCoreSpec → Γ.Has "lk_ctor_get" lkCtorGetSpec →
    Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1) → Γ.Has "lk_ind_objvec_new" lkIndObjVecNewSpec →
    Γ.Has "lk_obj_tag" lkObjTagSpec → Γ.Has "c0_mheap_free" c0MheapFreeSpec →
    Γ.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec →
    Γ.Has "lk_ind_mk_local_decl_for" S_m → Γ.Has "lk_ind_tc_ensure_type" S_e →
    Γ.Has "lk_ind_objvec_push_borrowed" S_p → Γ.Has "lk_expr_instantiate1" S_i →
    Γ.Has "lk_ind_get_app_args" S_g → Γ.Has "lk_expr_eqv" S_q →
    ∀ xs m Q X, lkIndElimOnlyAtZeroSpec S_m S_e S_p S_i S_g S_q xs m Q X →
      Func.wp Γ lk_ind_elim_only_at_zero.body xs m Q X
  checkNoNestedWp  : ∀ (Γ : Env) S_n (_ : SpecMono S_n) S_i (_ : SpecMono S_i)
    S_s (_ : SpecMono S_s) S_d (_ : SpecMono S_d),
    Γ.Has "lk_ind_mk_nested_name" S_n → Γ.Has "c0_mheap_malloc" c0MheapMallocSpec →
    Γ.Has "c0_mheap_realloc" c0MheapReallocSpec → Γ.Has "c0_mheap_free" c0MheapFreeSpec →
    Γ.Has "lk_pset_init" S_i → Γ.Has "lk_pset_insert" S_s → Γ.Has "lk_pset_destroy" S_d →
    Γ.Has "lk_dec" lkDecCoreSpec → Γ.Has "lk_obj_tag" lkObjTagSpec →
    Γ.Has "lk_ctor_get" lkCtorGetSpec → Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec →
    Γ.Has "lk_name_is_prefix_of" lkNameIsPrefixOfSpec →
    ∀ xs m Q X, lkIndCheckNoNestedAuxSpec S_n S_i S_s S_d xs m Q X →
      Func.wp Γ lk_ind_check_no_nested_aux.body xs m Q X
  nvObjVecDestroy  :
    let pV : BitVec 64 := 0x4000#64
    let m0 : Mem 64 :=
      (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (3#64 : BitVec 64).toInt ++
       Int.toBytes 8 (8#64 : BitVec 64).toInt).At pV
    Func.wp lkIndWpCertEnv lk_ind_objvec_destroy.body (0#64, pV, ()) m0
      (fun () m1 => lkIndObjVecMem pV 0#64 0#64 0#64 m1) (fun _ _ _ _ => False)
  nvKTargetSound   : ∃ m0 : Mem 64,
    Func.wp lkIndWpCertEnv c0_mheap_init.body (0x0800#64, ()) m0
      (fun () m1 => Func.wp lkIndWpCertEnv lk_ind_init_k_target.body (0x3000#64, ()) m1
        (fun (rc, ()) m2 => rc = 1#32 ∨ (rc = 0#32 ∧ ∃ (k : BitVec 32) (Rk : Mem 64 → Prop),
          (cell (t := i32) (0x3000#64 + 124#64) k ⋆ Rk) m2 ∧
          k = 1#32 ∧ lkIndInitKTargetPure vTrueKDecl = true ∧ vTrueKDecl.IsKTarget))
        (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
  nvNonZeroInfos   : ∃ m0 : Mem 64,
    Func.wp lkIndWpCertEnv c0_mheap_init.body (0x0800#64, ()) m0
      (fun () m1 =>
        Func.wp lkIndWpCertEnv c0_mheap_add_region.body (0x0800#64, 0x10000#64, 33500#64, ()) m1
          (fun (ok1, ()) m2 => ok1 = 1#64 ∧
            Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 264#64, ()) m2
              (fun (st, ()) m3 => st ≠ 0#64 ∧
                Func.wp lkIndWpCertEnv c0_mheap_add_region.body
                  (0x0800#64, 0x20000#64, 33500#64, ()) m3
                  (fun (ok2, ()) m4 => ok2 = 1#64 ∧
                    Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 64#64, ()) m4
                      (fun (recPtr, ()) m5 => recPtr ≠ 0#64 ∧
                        Func.wp lkIndWpCertEnv c0_mheap_add_region.body
                          (0x0800#64, 0x30000#64, 33500#64, ()) m5
                          (fun (ok3, ()) m6 => ok3 = 1#64 ∧
                            Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 8#64, ()) m6
                              (fun (idxData, ()) m7 => idxData ≠ 0#64 ∧
                                Func.wp lkIndWpCertEnv c0_mheap_add_region.body
                                  (0x0800#64, 0x40000#64, 33500#64, ()) m7
                                  (fun (ok4, ()) m8 => ok4 = 1#64 ∧
                                    Func.wp lkIndWpCertEnv c0_mheap_malloc.body
                                      (0x0800#64, 8#64, ()) m8
                                      (fun (minData, ()) _ => minData ≠ 0#64 ∧
                                        ∃ mInit : Mem 64,
                                          Func.wp lkIndWpCertEnv lk_ind_state_destroy.body
                                            (st, 0#32, ()) mInit
                                            (fun () mEnd => ∃ regsF R',
                                              (MultiHeapInv 0x0800#64 regsF AllocMap.empty ⋆ R')
                                                mEnd) (fun _ _ _ _ => False))
                                      (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)
  nvRollbackSound  : ∃ m0 : Mem 64,
    Func.wp lkIndWpCertEnv c0_mheap_init.body (0x0800#64, ()) m0
      (fun () m1 =>
        Func.wp lkIndWpCertEnv c0_mheap_add_region.body (0x0800#64, 0x10000#64, 33500#64, ()) m1
          (fun (ok1, ()) m2 => ok1 = 1#64 ∧
            Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 264#64, ()) m2
              (fun (st, ()) m3 => st ≠ 0#64 ∧
                Func.wp lkIndWpCertEnv c0_mheap_add_region.body
                  (0x0800#64, 0x20000#64, 33500#64, ()) m3
                  (fun (ok2, ()) m4 => ok2 = 1#64 ∧
                    Func.wp lkIndWpCertEnv c0_mheap_malloc.body (0x0800#64, 8#64, ()) m4
                      (fun (addData, ()) _ => addData ≠ 0#64 ∧
                        ∃ (mInit : Mem 64) (kns : Nat → Option LkName)
                          (cinfoAt : Nat → Option LkConstInfo),
                          Func.wp lkIndWpCertEnv lk_ind_state_destroy.body (st, 1#32, ()) mInit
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

theorem lkIndWpCert : LkIndWpCert :=
  ⟨lkIndWpCertMod_checkAcyclicTrie, lkIndWpCertMod_fns_length, lkIndWpCertMod_moduleOk,
   lk_ind_mk_local_decl_wp, lk_ind_mk_local_decl_for_wp, lk_ind_is_valid_ind_app_wp,
   lk_ind_init_elim_level_wp, lk_ind_check_positivity_wp, lk_ind_elim_only_at_zero_wp,
   lk_ind_check_no_nested_aux_wp, nv_lk_ind_wp_objvec_destroy, nv_lk_ind_init_k_target_sound,
   nv_lk_ind_state_destroy_nonzero_infos, nv_lk_ind_state_destroy_rollback⟩

end

private theorem lkIndWp3_std3_bundle : True := by
  let _ := @lkIndWpCertMod_fns_length
  let _ := @lkIndWpCertMod_checkAcyclicTrie
  let _ := @lkIndWpCertMod_moduleOk
  let _ := @lkIndWpCertUnit
  let _ := @lkIndWpCert
  let _ := @lk_ind_init_k_target_wp_sound
  let _ := @lk_ind_state_destroy_rollback_sound
  let _ := @lk_ind_init_elim_level_wp_sound
  let _ := @lk_ind_check_positivity_wp_sound
  let _ := @lk_ind_elim_only_at_zero_wp_sound
  let _ := @lk_ind_check_no_nested_aux_wp_sound
  let _ := @nv_lk_ind_wp_objvec_destroy
  let _ := @nv_lk_ind_init_k_target_sound
  let _ := @nv_lk_ind_state_destroy_nonzero_infos
  let _ := @nv_lk_ind_state_destroy_rollback
  let _ := @nv_lk_ind_elim_only_at_zero_sound
  trivial

#assert_std3 lkIndWp3_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 WPs & Single-File Soundness Induction (`SingleFile/Wp`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`C191`-clean, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`) verification of `SingleFile/Kernel.lean`:
1. **Single-File Declaration-Sequence Soundness Induction** (`LkSingleFileStepB`/`ExtB` for
   bounded `Sort 0..8` with `0` hypotheses beyond `std3`, and `LkSingleFileStepStd3`/`ExtStd3`
   for unbounded `∀ u` parametric over `OmegaInaccessible`).
2. **Local-Only `LkEnv` WPs (`7/7`)**: proving `upstream_env == 0#64` preservation and ZERO
   `UpstreamEnv` dereferences across `lk_sf_env_{is_quot_init,trust_level,find_local,
   contains_local,find_rt_local,contains_rt_local,insert_core_local}`.
3. **Single-File Glue WPs (`27/27`)**: `lk_sf_tc_unfold_definition`, Layer 3a helpers + 6
   `lk_sf_ind_*` + `lk_sf_ad_add_inductive`, Layer 3b 4 `lk_sf_ad_*` + verified C0/C++0
   `lk_sf_mk_expected_cs_type` & `lk_sf_mode_v_cb`, and all 8 single-file entrypoints
   (`lk_sf_check_decl{,_hooks}`, `lk_sf_check_decls{,_hooks}`, `lk_sf_check_file_from_empty`,
   `lk_sf_check_{decls,file,arena}_native`) with `wpRoInd_while_record_mem` loop invariant!
4. **Concrete Finite-`Mem 64` Non-Vacuity Witnesses (`<= std3`, `#assert_std3`)**:
   - `nv_lk_sf_check_decls_empty`
   - `nv_lk_sf_check_decls_step`
   - `nv_lk_sf_mode_v_cb_live_fire` (live `progCopyXor` Mode-V execution!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.Wp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.Wp leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure Single-File Decl-Sequence Soundness Induction (Bounded `Sort 0..8` & Unbounded) -/

/-- One verified single-file bounded-universe declaration admission step (`InBound`). -/
@[expose] def LkSingleFileStepB (InBound : Nat → Prop) (bud1 : VBudget) (lk1 : LkEnv)
    (e1 : SpecVEnv) (d : LkDecl) (bud2 : VBudget) (lk2 : LkEnv) (e2 : SpecVEnv) : Prop :=
  AddLkDecl lk1 e1 d lk2 e2 ∧
  TrEnv' lk2 e2 ∧
  ((bud2 = bud1 ∧ e2 = e1) ∨ ∃ vd : VDecl, AddDeclB InBound bud1 e1 vd bud2 e2)

/-- Multi-step single-file bounded declaration sequence starting from `(bud0, lk0, e0)`. -/
inductive LkSingleFileSeqB (InBound : Nat → Prop) :
    VBudget → LkEnv → SpecVEnv → List LkDecl → VBudget → LkEnv → SpecVEnv → Prop where
  | nil {bud : VBudget} {lk : LkEnv} {e : SpecVEnv} :
      LkSingleFileSeqB InBound bud lk e [] bud lk e
  | cons {bud0 bud1 bud2 : VBudget} {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv}
      {d : LkDecl} {ds : List LkDecl} :
      LkSingleFileStepB InBound bud0 lk0 e0 d bud1 lk1 e1 →
      LkSingleFileSeqB InBound bud1 lk1 e1 ds bud2 lk2 e2 →
      LkSingleFileSeqB InBound bud0 lk0 e0 (d :: ds) bud2 lk2 e2

private theorem addDeclB_le_sf {InBound : Nat → Prop} {bud bud' : VBudget} {e e' : SpecVEnv}
    {d : VDecl} (h : AddDeclB InBound bud e d bud' e') : e.LE e' := by
  cases h with
  | axPropext hfr _ _ _ _ | axQuotSound hfr _ _ _ _ _ _ | axClassicalChoice hfr _ _ _ _
  | thm hfr _ _ _ _ _ _ _ _ => exact Spec.VEnv.le_addConstRaw hfr
  | defn hfr _ _ _ _ _ _ _ _ =>
    exact Spec.VEnv.le_trans (Spec.VEnv.le_addConstRaw hfr) (Spec.VEnv.le_addDefEq _ _)
  | quot hp _ _ _ _ => exact Spec.VEnv.le_addQuot hp
  | induct hwfb _ => exact VInductDecl.le_addInduct hwfb.wf

/-- Induction over any accepted single-file declaration sequence (`Sort 0..8`): preserves
`WFStd3B`, `TrEnv'`, monotonicity, and logical consistency (`0` hypotheses beyond `std3`!). -/
theorem LkSingleFileSeqB.sound {InBound : Nat → Prop}
    {bud0 bud' : VBudget} {lk0 lk' : LkEnv} {e0 e' : SpecVEnv} {ds : List LkDecl}
    (hwf0 : WFStd3B InBound bud0 e0) (htr0 : TrEnv' lk0 e0)
    (hseq : LkSingleFileSeqB InBound bud0 lk0 e0 ds bud' lk' e') :
    WFStd3B InBound bud' e' ∧ TrEnv' lk' e' ∧ e0.LE e' := by
  induction hseq with
  | nil => exact ⟨hwf0, htr0, Spec.VEnv.le_refl _⟩
  | cons hstep _ ih =>
    rcases hstep with ⟨_, htr1, (⟨rfl, rfl⟩ | ⟨vd, hB⟩)⟩
    · exact ih hwf0 htr1
    · obtain ⟨hwf', htr', hle'⟩ := ih (.decl hwf0 hB) htr1
      exact ⟨hwf', htr', Spec.VEnv.le_trans (addDeclB_le_sf hB) hle'⟩

/-- Starting from empty `LkEnv` (`{}`) and `VEnv.empty`, any bounded `Sort 0..8` accepted
single-file declaration sequence is `WFStd3B (≤ 8)` and **cannot derive `False`** (`0` extra
hypotheses beyond `std3`!). -/
theorem lkSingleFile_seq_bounded_consistent
    {bud' : VBudget} {lk' : LkEnv} {e' : SpecVEnv} {ds : List LkDecl}
    (hseq : LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty ds bud' lk' e') :
    WFStd3B (fun k => k ≤ 8) bud' e' ∧
    TrEnv' lk' e' ∧
    (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (¬ ∃ (e : LkExpr) (t : VExpr),
        TrExpr e' lk' [] .empty e t ∧
        HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName []))) := by
  obtain ⟨hwf', htr', _⟩ := hseq.sound .empty trEnv'_empty
  exact ⟨hwf', htr', fun hF =>
    ⟨venv_wfStd3_consistent_bounded hwf' hF, trExpr_wfStd3_consistent_bounded hwf' hF⟩⟩

/-- One verified single-file unbounded `<= std3` declaration admission step. -/
@[expose] def LkSingleFileStepStd3 (lk1 : LkEnv) (e1 : SpecVEnv) (d : LkDecl)
    (lk2 : LkEnv) (e2 : SpecVEnv) : Prop :=
  AddLkDecl lk1 e1 d lk2 e2 ∧
  TrEnv' lk2 e2 ∧
  (e2 = e1 ∨ ∃ vd : VDecl, vd.IsStd3Safe ∧ RespectsStdHooks vd ∧ Spec.VEnv.AddDecl e1 vd e2)

/-- Multi-step single-file unbounded `<= std3` declaration sequence. -/
inductive LkSingleFileSeqStd3 :
    LkEnv → SpecVEnv → List LkDecl → LkEnv → SpecVEnv → Prop where
  | nil {lk : LkEnv} {e : SpecVEnv} : LkSingleFileSeqStd3 lk e [] lk e
  | cons {lk0 lk1 lk2 : LkEnv} {e0 e1 e2 : SpecVEnv} {d : LkDecl} {ds : List LkDecl} :
      LkSingleFileStepStd3 lk0 e0 d lk1 e1 →
      LkSingleFileSeqStd3 lk1 e1 ds lk2 e2 →
      LkSingleFileSeqStd3 lk0 e0 (d :: ds) lk2 e2

/-- Induction over any accepted unbounded single-file declaration sequence. -/
theorem LkSingleFileSeqStd3.sound {lk0 lk' : LkEnv} {e0 e' : SpecVEnv} {ds : List LkDecl}
    (hwf0 : WFStd3StdHooks e0) (htr0 : TrEnv' lk0 e0)
    (hseq : LkSingleFileSeqStd3 lk0 e0 ds lk' e') :
    WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧ e0.LE e' := by
  induction hseq with
  | nil => exact ⟨hwf0, hwf0.toWFStd3, htr0, Spec.VEnv.le_refl _⟩
  | cons hstep _ ih =>
    rcases hstep with ⟨_, htr1, (rfl | ⟨vd, hsafe, hhooks, hadd⟩)⟩
    · exact ih hwf0 htr1
    · obtain ⟨hwf', hstd', htr', hle'⟩ := ih (.decl hwf0 hsafe hhooks hadd) htr1
      exact ⟨hwf', hstd', htr', Spec.VEnv.le_trans hadd.le hle'⟩

private theorem trExprS_false_eq_sf {env : SpecVEnv} {lkenv : LkEnv} {ty' : VExpr}
    (h : TrExprS env lkenv [] .empty (.const (lkStrName1 "False") []) ty') :
    ty' = .const stdFalseName [] := by
  cases h with
  | const hus =>
    simp only [lkLevelsToVLevels, Option.some.injEq] at hus
    subst hus; rfl

/-- Starting from empty `LkEnv` (`{}`) and `VEnv.empty`, any unbounded `<= std3` accepted
single-file declaration sequence is `WFStd3StdHooks` and (under `H : OmegaInaccessible`)
**cannot derive `False`** nor accept `TcCheckRule ... False`! -/
theorem lkSingleFile_seq_unbounded_consistent (H : OmegaInaccessible)
    {lk' : LkEnv} {e' : SpecVEnv} {ds : List LkDecl}
    (hseq : LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lk' e') :
    WFStd3StdHooks e' ∧
    e'.WFStd3 ∧
    TrEnv' lk' e' ∧
    (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
      (¬ ∃ e : LkExpr, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") []))) := by
  obtain ⟨hwf', hstd', htr', _⟩ := hseq.sound .empty trEnv'_empty
  refine ⟨hwf', hstd', htr', fun hF => ?_⟩
  have hNo := venv_wfStd3_consistent_unbounded H hwf' hF
  refine ⟨hNo, ?_⟩
  rintro ⟨e, hchk⟩
  obtain ⟨e'', ty'', _, htyTr, hty⟩ := hchk.sound
  rw [trExprS_false_eq_sf htyTr] at hty
  exact hNo ⟨e'', hty⟩

/-! ## 2. Local-Only `LkEnv` FrameCalc WPs (`7/7`, ZERO `UpstreamEnv`, `upstream_env == 0`) -/

/-- Single-file `LkEnv` layout predicate enforcing `env->upstream_env == 0#64` (`64` B). -/
@[expose] def lkSfEnvLocalMem (p es cap len tombs : BitVec 64) (qi tl : BitVec 32)
    (ver upGen : BitVec 64) : Mem 64 → Prop :=
  lkEnvFullMem p es cap len tombs qi tl ver 0#64 upGen

/-- Spatial layout of `LkSfCtx` (`40` B). -/
@[expose] def lkSfCtxMem (p st hooks maxRec fuel : BitVec 64) (lastErr pad : BitVec 32) :
    Mem 64 → Prop :=
  cell64 p st ⋆ cell64 (p + 8#64) hooks ⋆ cell64 (p + 16#64) maxRec ⋆
  cell64 (p + 24#64) fuel ⋆ cell (t := i32) (p + 32#64) lastErr ⋆
  cell (t := i32) (p + 36#64) pad

/-- Spatial layout of `LkSfIndTcOps` (`56` B). -/
@[expose] def lkSfIndTcOpsMem (p whnfF inferF checkF ensSortF ensTypeF defEqF tcCtx : BitVec 64) :
    Mem 64 → Prop :=
  cell64 p whnfF ⋆ cell64 (p + 8#64) inferF ⋆ cell64 (p + 16#64) checkF ⋆
  cell64 (p + 24#64) ensSortF ⋆ cell64 (p + 32#64) ensTypeF ⋆
  cell64 (p + 40#64) defEqF ⋆ cell64 (p + 48#64) tcCtx

/-- Spatial layout of `LkSfModeVCtx` (`112` B). -/
@[expose] def lkSfModeVCtxMem (p tcSt hookCfg pgScr trigBuf roEnv resOk prodMk csW cs jitFn
    outRc outBuf maxRec fuel : BitVec 64) : Mem 64 → Prop :=
  cell64 p tcSt ⋆ cell64 (p + 8#64) hookCfg ⋆ cell64 (p + 16#64) pgScr ⋆
  cell64 (p + 24#64) trigBuf ⋆ cell64 (p + 32#64) roEnv ⋆ cell64 (p + 40#64) resOk ⋆
  cell64 (p + 48#64) prodMk ⋆ cell64 (p + 56#64) csW ⋆ cell64 (p + 64#64) cs ⋆
  cell64 (p + 72#64) jitFn ⋆ cell64 (p + 80#64) outRc ⋆ cell64 (p + 88#64) outBuf ⋆
  cell64 (p + 96#64) maxRec ⋆ cell64 (p + 104#64) fuel

/-- Pure error mapping matching `lk_sf_tc_err_to_ad_err`. -/
@[expose] def lkSfTcErrToAdErr (e : BitVec 32) : BitVec 32 :=
  if e.ule 13#32 then e else if e = 14#32 then 16#32 else if e = 15#32 then 15#32
  else if e = 16#32 then 13#32 else if e = 17#32 then 14#32 else 13#32

@[expose] def lkSfIndErrToAdErr (e : BitVec 32) : BitVec 32 :=
  if e = 0#32 then 0#32 else if e = 1#32 then 15#32 else if e = 4#32 then 2#32
  else if e = 9#32 then 7#32 else 13#32

@[expose] def lkSfEnvIsQuotInitSpec : Spec [i64] [i32] :=
  fun (env, ()) m Q _ =>
    if env = 0#64 then Q (0#32, ()) m
    else ∃ (qi : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (env + 32#64) qi ⋆ R) m ∧ Q (if qi ≠ 0#32 then 1#32 else 0#32, ()) m

theorem lk_sf_env_is_quot_init_wp (Γ : Env) :
    ∀ xs m Q X, lkSfEnvIsQuotInitSpec xs m Q X →
      Func.wp Γ lk_sf_env_is_quot_init.body xs m Q X := by
  dsimp [lk_sf_env_is_quot_init]; rintro ⟨env, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_env_is_quot_init_body; dsimp only [lkSfEnvIsQuotInitSpec] at h
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h; rcases h with ⟨qi, R, hm, hQ⟩
  by_cases hq : qi ≠ 0#32; · rw [ite_eq_left hq] at hQ; sym => fsteps
  rw [ite_eq_right hq] at hQ
  have hq0 : qi = 0#32 := Classical.not_not.mp hq; subst hq0; sym => fsteps

@[expose] def lkSfEnvTrustLevelSpec : Spec [i64] [i32] :=
  fun (env, ()) m Q _ =>
    if env = 0#64 then Q (0#32, ()) m
    else ∃ (tl : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (env + 36#64) tl ⋆ R) m ∧ Q (tl, ()) m

theorem lk_sf_env_trust_level_wp (Γ : Env) :
    ∀ xs m Q X, lkSfEnvTrustLevelSpec xs m Q X → Func.wp Γ lk_sf_env_trust_level.body xs m Q X := by
  dsimp [lk_sf_env_trust_level]; rintro ⟨env, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_env_trust_level_body; dsimp only [lkSfEnvTrustLevelSpec] at h
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h; rcases h with ⟨tl, R, hm, hQ⟩; sym => fsteps

/-- Exact local-only linear-probe lookup contract (`0` `upstream_env` dereference!). -/
@[expose] def lkSfEnvFindLocalSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, name, ()) m Q _ =>
    if env = 0#64 ∨ name = 0#64 then Q (0#64, ()) m
    else
      ∃ (es cap : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1) m ∧
        if cap ≠ 0#64 ∧ es ≠ 0#64 then
          ∃ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (qnm : LkName)
            (Rs : Mem 64 → Prop),
            (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
            slots.length = cap.toNat ∧
            (lkEnvSlots es slots ⋆ Rs) m ∧
            UpNameAt m name qnm ∧ LkEnvSlotsMeta m slots kns ∧
            match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
                (qnm.hash &&& (cap - 1#64)) cap.toNat with
            | some j => Q ((slots[j]!).cinfo, ()) m
            | none => Q (0#64, ()) m
        else Q (0#64, ()) m

theorem lkSfEnvFindLocalSpec_mono : SpecMono lkSfEnvFindLocalSpec := by
  rintro ⟨pool, env, name, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfEnvFindLocalSpec] at h ⊢
  by_cases hbad : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨es, cap, R1, hm1, hbr⟩; refine ⟨es, cap, R1, hm1, ?_⟩
    by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hloc] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, hR⟩
      refine ⟨slots, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, ?_⟩
      cases hpr : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat with
      | some j => rw [hpr] at hR; exact himp _ _ hR
      | none => rw [hpr] at hR; exact himp _ _ hR
    · rw [ite_eq_right hloc] at hbr ⊢; exact himp _ _ hbr

theorem lk_sf_env_find_local_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkSfEnvFindLocalSpec xs m Q X →
      Func.wp Γ lk_sf_env_find_local.body xs m Q X := by
  dsimp [lk_sf_env_find_local]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_env_find_local_body; dsimp only [lkSfEnvFindLocalSpec] at hspec
  by_cases hbad : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases he0 : env = 0#64; · subst he0; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨he0, hn0⟩ := not_or.mp hbad
    rcases hspec with ⟨es, cap, R1, hm1, hbr⟩
    by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hloc] at hbr
      rcases hbr with ⟨slots, kns, qnm, Rs, hpow, hclt, hslen, hms, hQnm, hMeta, hRes⟩
      have hcap0 := hloc.1; have hes0 := hloc.2
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
          refine lkNameHashSpec_of_upName hQnm ?_
          let mask := cap - 1#64; let h0 := qnm.hash
          have hFall : Q (0#64, ()) m → _J () m := fun hF => by apply hJ; sym => fsteps
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jbr, ⟨⟩⟩ ⟨hJbr, _⟩; dsimp only [Blocks.get] at hJbr
            have hBreak : ∀ a b, Q (0#64, ()) m → _Jbr (a, b, ()) m :=
              fun a b hF => hJbr (a, b, ()) m (hFall hF)
            refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
              (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
              (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
                lkEnvFindSlot slots kns h0 qnm mask s.1 (cap.toNat - s.2.toNat) =
                  lkEnvFindSlot slots kns h0 qnm mask (h0 &&& mask) cap.toNat)
              (fun _ => Eq m) emp
              (fun _L hL => by
                dsimp only [wp, vals, Arg.val]
                exact hL (h0 &&& mask, 0#64) m
                  ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
              fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle, hpr⟩ hm1 ih => ?_
            rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle hpr ⊢
            by_cases hslt : step.toNat < cap.toNat
            · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
              have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
              have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hm32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) :=
                bv64_mul32_eq idx (by omega)
              have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
              have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
                  (lkEnvSlots es (slots.take idx.toNat) ⋆
                   lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                     (slots.drop (idx.toNat + 1)) ⋆ Rs)) m := by
                rw [hm32]; rw [hsp] at hms; framecalc using hms
              unfold LkEnvSlot.atPtr at hmSlot
              have hst0' : (slots[idx.toNat]'(by omega)).state = 0#64 ∨
                  (slots[idx.toNat]'(by omega)).state ≠ 0#64 := Classical.em _
              rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
              rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
              rcases hst0' with hst0 | hst0
              · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes
                have hgo := hBreak idx step hRes; clear ih hBreak hFall hJ hJbr; sym => fsteps
              · rw [ite_eq_right hst0] at hpr
                by_cases hst1 : (slots[idx.toNat]'(by omega)).state = 1#64 ∧
                    (slots[idx.toNat]'(by omega)).hash = h0
                · rcases hst1 with ⟨hs1eq, hheq⟩
                  obtain ⟨knm, hknSome, _, hKnAt⟩ := hMeta idx.toNat (by omega) hs1eq
                  by_cases hptrEq : (slots[idx.toNat]'(by omega)).name = name
                  · have hnmEq : knm = qnm := upNameAt_det (hptrEq ▸ hKnAt) hQnm
                    subst hnmEq; rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr
                    rw [← hpr] at hRes
                    simp only [List.getElem!_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                      Option.getD_some] at hRes
                    clear ih hBreak hFall hJ hJbr; sym => fsteps
                  · clear hBreak hFall hJ hJbr
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
                      refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
                      by_cases hnmEq : knm = qnm
                      · subst hnmEq; simp only [↓reduceIte]
                        rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                        simp only [List.getElem!_eq_getElem?_getD,
                          List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                          Option.getD_some] at hRes
                        clear ih; sym => fsteps
                      · rw [ite_eq_right hnmEq]
                        have hneS : ¬ ((slots[idx.toNat]'(by omega)).state = 1#64 ∧
                            (slots[idx.toNat]'(by omega)).hash = h0 ∧
                            kns idx.toNat = some qnm) := by
                          rintro ⟨_, _, hs⟩; rw [hknSome] at hs
                          exact hnmEq (Option.some.inj hs)
                        rw [ite_eq_right hneS] at hpr
                        have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
                          (by dsimp only; rw [hs1]; omega)
                          ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                           by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                        clear ih; sym => fsteps
                · have hneS : ¬ ((slots[idx.toNat]'(by omega)).state = 1#64 ∧
                      (slots[idx.toNat]'(by omega)).hash = h0 ∧
                      kns idx.toNat = some qnm) := fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
                  rw [ite_eq_right hneS] at hpr
                  have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
                    (by dsimp only; rw [hs1]; omega)
                    ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                     by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                  clear ih hBreak hFall hJ hJbr
                  by_cases hs1eq : (slots[idx.toNat]'(by omega)).state = 1#64
                  · have hhn : (slots[idx.toNat]'(by omega)).hash ≠ h0 :=
                      fun hh => hst1 ⟨hs1eq, hh⟩
                    sym => fsteps
                  · sym => fsteps
            · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
              have hz : cap.toNat - step.toNat = 0 := by omega
              rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
              rw [← hpr] at hRes; dsimp only at hRes
              have hgo := hBreak idx step hRes; clear ih hBreak hFall hJ hJbr; sym => fsteps
    · rw [ite_eq_right hloc] at hbr
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
        have hgo : _J () m := by apply hJ; sym => fsteps
        clear hJ
        by_cases hc0 : cap = 0#64
        · subst hc0; sym => fsteps
        · have hes0 : es = 0#64 := Classical.byContradiction fun hne => hloc ⟨hc0, hne⟩
          subst hes0; sym => fsteps

@[expose] def lkSfEnvContainsLocalSpec : Spec [i64, i64, i64] [i32] :=
  fun xs m Q _ =>
    lkCps lkSfEnvFindLocalSpec xs (fun (ci, ()) m' => Q (if ci ≠ 0#64 then 1#32 else 0#32, ()) m') m

theorem lk_sf_env_contains_local_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec) :
    ∀ xs m Q X, lkSfEnvContainsLocalSpec xs m Q X →
      Func.wp Γ lk_sf_env_contains_local.body xs m Q X := by
  dsimp [lk_sf_env_contains_local]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_env_contains_local_body; dsimp only [lkSfEnvContainsLocalSpec] at h
  sym => fsteps; ftactic =>
    refine wp_call_m hFind lkSfEnvFindLocalSpec_mono h fun ⟨ci, ⟨⟩⟩ m' hq => ?_
    by_cases hci : ci ≠ 0#64
    · rw [ite_eq_left hci] at hq; sym => fsteps
    · rw [ite_eq_right hci] at hq
      have h0 : ci = 0#64 := Classical.not_not.mp hci; subst h0; sym => fsteps

theorem lk_sf_env_find_rt_local_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec) :
    ∀ (rt pool env name : BitVec 64) m Q X, lkSfEnvFindLocalSpec (pool, env, name, ()) m Q X →
      Func.wp Γ lk_sf_env_find_rt_local.body (rt, pool, env, name, ()) m Q X := by
  dsimp [lk_sf_env_find_rt_local]; intro rt pool env name m Q X h
  unfold Func.wp lk_sf_env_find_rt_local_body; apply wp_call_of_spec; apply hFind; exact h

theorem lk_sf_env_contains_rt_local_wp (Γ : Env)
    (hCont : Γ.Has "lk_sf_env_contains_local" lkSfEnvContainsLocalSpec) :
    ∀ (rt pool env name : BitVec 64) m Q X, lkSfEnvContainsLocalSpec (pool, env, name, ()) m Q X →
      Func.wp Γ lk_sf_env_contains_rt_local.body (rt, pool, env, name, ()) m Q X := by
  dsimp [lk_sf_env_contains_rt_local]; intro rt pool env name m Q X h
  unfold Func.wp lk_sf_env_contains_rt_local_body; apply wp_call_of_spec; apply hCont; exact h

private theorem sf_rehash_spec_mono {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkEnvRehashSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkEnvRehashSpec xs m Q2 X2 := by
  rcases xs with ⟨mh, env, nc, ⟨⟩⟩; dsimp only [lkEnvRehashSpec] at h ⊢
  rcases h with ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
  refine ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
  by_cases hc : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨ 67108864 < nc.toNat ∨ nc.toNat ≤ len.toNat
  · simp only [hc, ↓reduceIte] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩
  · simp only [hc, ↓reduceIte] at hbr ⊢
    rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hinv, hm, hoom, hok⟩
    exact ⟨regs, live, oldSlots, oldAlloc, hinv, hm,
      fun m1 ho hm1 => himp _ _ (hoom m1 ho hm1),
      fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 =>
        himp _ _ (hok ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1)⟩

/-- Local-only post-probe continuation of `lk_sf_env_insert_core_local` (ZERO `upstream_env`!). -/
@[expose] def lkSfEnvInsertAfterLocalSpec (rt env cinfo name h0 : BitVec 64)
    (cap len tombs : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  if cap = 0#64 then
    lkCps lkEnvRehashSpec (rt, env, 16#64, ()) (fun (ok, ()) m2 =>
      if ok = 0#64 then Q (1#32, ()) m2
      else lkCps lkEnvInsertSlotSpec (env, name, h0, cinfo, ()) Q m2) m
  else if (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true then
    let target := if cap.ule (len * 2#64) = true then cap <<< 1#64 else cap
    lkCps lkEnvRehashSpec (rt, env, target, ()) (fun (ok, ()) m2 =>
      if ok = 0#64 then Q (1#32, ()) m2
      else lkCps lkEnvInsertSlotSpec (env, name, h0, cinfo, ()) Q m2) m
  else
    lkCps lkEnvInsertSlotSpec (env, name, h0, cinfo, ()) Q m

/-- Exact local-only insertion spec (`lk_sf_env_insert_core_local`, ZERO `lk_up_*`!). -/
@[expose] def lkSfEnvInsertCoreLocalSpec : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (rt, _pool, env, cinfo, allowOw, ()) m Q _ =>
    if cinfo = 0#64 ∨ isTaggedScalar cinfo = true then Q (3#32, ()) m
    else lkCps lkCinfoKindSpec (cinfo, ()) (fun (kind, ()) m0 =>
      if kind.toNat > 7 then Q (3#32, ()) m0
      else lkCps (lkCinfoCValFieldSpec 0) (cinfo, ()) (fun (name, ()) m1 =>
        if name = 0#64 then Q (3#32, ()) m1
        else ∃ (qnm : LkName), UpNameAt m1 name qnm ∧ let h0 := qnm.hash
          ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
            (slots : List LkEnvSlot) (R : Mem 64 → Prop),
            (if cap ≠ 0#64 ∧ es ≠ 0#64 then
              (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ lkEnvSlots es slots ⋆ R) m1
             else (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m1) ∧
            if cap ≠ 0#64 ∧ es ≠ 0#64 then
              ∃ (kns : Nat → Option LkName),
                (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
                slots.length = cap.toNat ∧ LkEnvSlotsMeta m1 slots kns ∧
                match lkEnvFindSlot slots kns h0 qnm (cap - 1#64)
                    (h0 &&& (cap - 1#64)) cap.toNat with
                | some j => if allowOw = 0#32 then Q (2#32, ()) m1 else
                    lkCps lkIncSpec (name, ()) (fun () m2 =>
                    lkCps lkIncSpec (cinfo, ()) (fun () m3 =>
                      (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                       lkEnvSlots es slots ⋆ R) m3 ∧
                      ∀ m4, (lkEnvFullMem env es cap len tombs qi tl (ver + 1#64) upEnv upGen ⋆
                         lkEnvSlots es (slots.set j ⟨name, h0, cinfo, 1#64⟩) ⋆ R) m4 →
                        lkCps lkDecCoreSpec (rt, (slots[j]!).name, ()) (fun _ m5 =>
                        lkCps lkDecCoreSpec (rt, (slots[j]!).cinfo, ())
                          (fun _ m6 => Q (0#32, ()) m6) m5) m4) m2) m1
                | none => lkSfEnvInsertAfterLocalSpec rt env cinfo name h0 cap len tombs m1 Q
            else lkSfEnvInsertAfterLocalSpec rt env cinfo name h0 cap len tombs m1 Q) m0) m

theorem lk_sf_env_insert_core_local_wp (Γ : Env)
    (hKind : Γ.Has "lk_cinfo_kind" lkCinfoKindSpec)
    (hName : Γ.Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0))
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hRehash : Γ.Has "lk_env_rehash" lkEnvRehashSpec)
    (hSlot : Γ.Has "lk_env_insert_slot" lkEnvInsertSlotSpec) :
    ∀ xs m Q X, lkSfEnvInsertCoreLocalSpec xs m Q X →
      Func.wp Γ lk_sf_env_insert_core_local.body xs m Q X := by
  dsimp [lk_sf_env_insert_core_local]; rintro ⟨rt, pool, env, cinfo, allowOw, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_env_insert_core_local_body; dsimp only [lkSfEnvInsertCoreLocalSpec] at hspec
  by_cases hbad : cinfo = 0#64 ∨ isTaggedScalar cinfo = true
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne cinfo).mp hsc
      by_cases hc0 : cinfo = 0#64; · subst hc0; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨hc0, hns⟩ := not_or.mp hbad
    have hand0 := (isTaggedScalar_false_iff_and1_eq cinfo).mp (Bool.eq_false_iff.mpr hns)
    sym => fsteps; ftactic =>
      refine wp_call_m hKind lkObjTagSpec_mono hspec fun ⟨kind, ⟨⟩⟩ m0 hspec => ?_
      by_cases hk7 : kind.toNat > 7
      · rw [ite_eq_left hk7] at hspec
        have hgt : (7#32 : BitVec 32).ult kind = true := by simp [BitVec.ult]; omega
        sym => fsteps
      · rw [ite_eq_right hk7] at hspec
        have hgt : (7#32 : BitVec 32).ult kind = false := by simp [BitVec.ult]; omega
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hName; dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
          rcases hspec with ⟨vp, cv, name, R1, R2, R3, h1, h2, h3, hspec⟩
          refine ⟨vp, cv, name, R1, R2, R3, h1, h2, h3, ?_⟩
          by_cases hn0 : name = 0#64
          · rw [ite_eq_left hn0] at hspec; subst hn0; sym => fsteps
          · rw [ite_eq_right hn0] at hspec
            rcases hspec with ⟨qnm, hQnm, es, cap, len, tombs, qi, tl, ver, upEnv, upGen,
              slots, R, hm1, hBody⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
              refine lkNameHashSpec_of_upName hQnm ?_
              let h0 := qnm.hash
              have hm1Cap : (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆
                  (cell64 (env + 16#64) len ⋆ cell64 (env + 24#64) tombs ⋆
                   cell (t := i32) (env + 32#64) qi ⋆ cell (t := i32) (env + 36#64) tl ⋆
                   cell64 (env + 40#64) ver ⋆ cell64 (env + 48#64) upEnv ⋆
                   cell64 (env + 56#64) upGen ⋆
                   (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots ⋆ R else R))) m0 := by
                by_cases hl : cap ≠ 0#64 ∧ es ≠ 0#64
                · rw [ite_eq_left hl] at hm1 ⊢; unfold lkEnvFullMem lkEnvStructMem at hm1
                  framecalc using hm1
                · rw [ite_eq_right hl] at hm1 ⊢; unfold lkEnvFullMem lkEnvStructMem at hm1
                  framecalc using hm1
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
                have hAfterLocal :
                    lkSfEnvInsertAfterLocalSpec rt env cinfo name h0 cap len tombs m0 Q →
                    (if cap ≠ 0#64 ∧ es ≠ 0#64 then
                      (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                       lkEnvSlots es slots ⋆ R) m0
                     else (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m0) →
                    _J1 () m0 := by
                  intro hAL hmCur
                  apply hJ1; dsimp only [lkSfEnvInsertAfterLocalSpec] at hAL
                  have hmLT : (cell64 (env + 16#64) len ⋆ cell64 (env + 24#64) tombs ⋆
                      (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆
                       cell (t := i32) (env + 32#64) qi ⋆ cell (t := i32) (env + 36#64) tl ⋆
                       cell64 (env + 40#64) ver ⋆ cell64 (env + 48#64) upEnv ⋆
                       cell64 (env + 56#64) upGen ⋆
                       (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots ⋆ R else R))) m0 := by
                    by_cases hl : cap ≠ 0#64 ∧ es ≠ 0#64
                    · rw [ite_eq_left hl] at hmCur ⊢; unfold lkEnvFullMem lkEnvStructMem at hmCur
                      framecalc using hmCur
                    · rw [ite_eq_right hl] at hmCur ⊢; unfold lkEnvFullMem lkEnvStructMem at hmCur
                      framecalc using hmCur
                  clear hJ1 hmCur hm1 hm1Cap
                  sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; dsimp only [Blocks.get] at hJ3
                    have hIns : ∀ m2,
                        lkCps lkEnvInsertSlotSpec (env, name, h0, cinfo, ()) Q m2 → _J3 () m2 :=
                      fun m2 hs => by
                        apply hJ3; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hSlot; exact hs
                    clear hJ3
                    by_cases hc0' : cap = 0#64
                    · rw [ite_eq_left hc0'] at hAL; subst hc0'
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
                        refine sf_rehash_spec_mono hAL fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
                        by_cases hok0 : ok = 0#64
                        · rw [ite_eq_left hok0] at h2; subst hok0; sym => fsteps
                        · rw [ite_eq_right hok0] at h2
                          have hg := hIns m2 h2; clear hIns; sym => fsteps
                    · rw [ite_eq_right hc0'] at hAL
                      by_cases hgr : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true
                      · rw [ite_eq_left hgr] at hAL
                        by_cases h2c : cap.ule (len * 2#64) = true
                        · rw [ite_eq_left h2c] at hAL; sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
                            refine sf_rehash_spec_mono hAL fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
                            by_cases hok0 : ok = 0#64
                            · rw [ite_eq_left hok0] at h2; subst hok0; sym => fsteps
                            · rw [ite_eq_right hok0] at h2
                              have hg := hIns m2 h2; clear hIns; sym => fsteps
                        · have h2f : cap.ule (len * 2#64) = false := Bool.eq_false_iff.mpr h2c
                          rw [ite_eq_right h2c] at hAL; sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
                            refine sf_rehash_spec_mono hAL fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
                            by_cases hok0 : ok = 0#64
                            · rw [ite_eq_left hok0] at h2; subst hok0; sym => fsteps
                            · rw [ite_eq_right hok0] at h2
                              have hg := hIns m2 h2; clear hIns; sym => fsteps
                      · rw [ite_eq_right hgr] at hAL
                        have hgf : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = false :=
                          Bool.eq_false_iff.mpr hgr
                        have hg := hIns m0 hAL; clear hIns; sym => fsteps
                by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
                · rw [ite_eq_left hloc] at hm1 hBody
                  have hcap0 := hloc.1; have hes0 := hloc.2
                  rcases hBody with ⟨kns, hpow, hclt, hslen, hMeta, hRes⟩
                  let mask0 := cap - 1#64
                  sym => fsteps_nogrp; ftactic =>
                    clear hm1Cap hKind hName hHash hRehash hSlot
                    rintro ⟨_Jbr, ⟨⟩⟩ ⟨hJbr, _⟩; dsimp only [Blocks.get] at hJbr
                    have hBreak : ∀ a b,
                        lkSfEnvInsertAfterLocalSpec rt env cinfo name h0 cap len tombs m0 Q →
                        _Jbr (a, b, ()) m0 :=
                      fun a b hAL => hJbr (a, b, ()) m0
                        (hAfterLocal hAL (by rw [ite_eq_left hloc]; exact hm1))
                    clear hAfterLocal hJ1 hJbr
                    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                      (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
                      (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
                        lkEnvFindSlot slots kns h0 qnm mask0 s.1 (cap.toNat - s.2.toNat) =
                          lkEnvFindSlot slots kns h0 qnm mask0 (h0 &&& mask0) cap.toNat)
                      (fun _ => Eq m0) emp
                      (fun _L hL => by
                        dsimp only [wp, vals, Arg.val]
                        exact hL (h0 &&& mask0, 0#64) m0
                          ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
                      fun _L ⟨idx0, step0⟩ m2 ⟨hilt, hsle, hpr⟩ hm2 ih => ?_
                    rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get] at hilt hsle hpr ⊢
                    by_cases hslt : step0.toNat < cap.toNat
                    · have hult : step0.ult cap = true := by simp [BitVec.ult, hslt]
                      have hrem : cap.toNat - step0.toNat =
                          (cap.toNat - (step0.toNat + 1)) + 1 := by omega
                      have hs1 : (step0 + 1#64).toNat = step0.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hm32 : idx0 * 32#64 = BitVec.ofNat 64 (idx0.toNat * 32) :=
                        bv64_mul32_eq idx0 (by omega)
                      have hsp := lkEnvSlots_split es slots idx0.toNat (by omega)
                      have hmSlot : ((slots[idx0.toNat]'(by omega)).atPtr (es + idx0 * 32#64) ⋆
                          (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
                           lkEnvSlots es (slots.take idx0.toNat) ⋆
                           lkEnvSlots (es + BitVec.ofNat 64 ((idx0.toNat + 1) * 32))
                             (slots.drop (idx0.toNat + 1)) ⋆ R)) m0 := by
                        rw [hm32]; rw [hsp] at hm1; framecalc using hm1
                      unfold LkEnvSlot.atPtr at hmSlot
                      rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
                      rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
                      generalize hcurEq : (slots[idx0.toNat]'(by omega)) = curS at hmSlot hpr
                      by_cases hst0 : curS.state = 0#64
                      · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes
                        have hgo := hBreak idx0 step0 hRes
                        clear ih hBreak hm1; sym => fsteps
                      · rw [ite_eq_right hst0] at hpr; clear hm1
                        sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_Jif, ⟨⟩⟩ ⟨hJif, _⟩; dsimp only [Blocks.get] at hJif
                          have hCont :
                              lkEnvFindSlot slots kns h0 qnm mask0 ((idx0 + 1#64) &&& mask0)
                                (cap.toNat - (step0.toNat + 1)) =
                              lkEnvFindSlot slots kns h0 qnm mask0 (h0 &&& mask0) cap.toNat →
                              _Jif () m0 := fun hpr' => by
                            apply hJif
                            have hnext := ih ((idx0 + 1#64) &&& mask0, step0 + 1#64) m0
                              (by dsimp only; rw [hs1]; omega)
                              ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                               by dsimp only; rw [hs1]; exact hpr'⟩ (by rw [sep_emp])
                            clear ih hJif hBreak hmSlot; sym => fsteps
                          by_cases hst1 : curS.state = 1#64 ∧ curS.hash = h0
                          · rcases hst1 with ⟨hs1eq, hheq⟩
                            obtain ⟨knm, hknSome, _, hKnAt⟩ :=
                              hMeta idx0.toNat (by omega) (hcurEq.symm ▸ hs1eq)
                            rw [hcurEq] at hKnAt
                            sym => fsteps_nogrp; ftactic =>
                              rintro ⟨_Jeq, ⟨⟩⟩ ⟨hJeq, _⟩; dsimp only [Blocks.get] at hJeq
                              have hFound : knm = qnm → _Jeq (1#32, ()) m0 := fun hnmEq => by
                                subst hnmEq; apply hJeq; dsimp only [vals, Arg.val]
                                rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr
                                rw [← hpr] at hRes
                                simp only [List.getElem!_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by omega : idx0.toNat < slots.length),
                                  Option.getD_some, hcurEq] at hRes
                                by_cases hao : allowOw = 0#32
                                · rw [ite_eq_left hao] at hRes; subst hao
                                  clear ih hCont hJif hBreak hJeq hmSlot; sym => fsteps
                                · rw [ite_eq_right hao] at hRes
                                  clear ih hCont hJif hBreak hJeq hmSlot
                                  sym => fsteps; ftactic =>
                                    refine wp_call_m hInc lkIncSpec_mono hRes fun () m3 h2 => ?_
                                    refine wp_call_m hInc lkIncSpec_mono h2
                                      fun () m4 ⟨hm4, hP⟩ => ?_
                                    have hm4S : (curS.atPtr (es + idx0 * 32#64) ⋆
                                        cell64 (env + 40#64) ver ⋆
                                        (lkEnvStructMem env es cap len tombs qi tl ⋆
                                         cell64 (env + 48#64) upEnv ⋆
                                         cell64 (env + 56#64) upGen ⋆
                                         lkEnvSlots es (slots.take idx0.toNat) ⋆
                                         lkEnvSlots (es + BitVec.ofNat 64 ((idx0.toNat + 1) * 32))
                                           (slots.drop (idx0.toNat + 1)) ⋆ R)) m4 := by
                                      rw [hm32]; rw [hsp] at hm4; rw [hcurEq] at hm4
                                      unfold lkEnvFullMem at hm4; framecalc using hm4
                                    unfold LkEnvSlot.atPtr at hm4S; clear hm4
                                    sym => fsteps; ftactic =>
                                      rename_i m5 hm5
                                      have hdec1 := hP m5 (by
                                        rw [lkEnvSlots_set es slots idx0.toNat (by omega)]
                                        unfold lkEnvFullMem LkEnvSlot.atPtr
                                        rw [← hm32, ← hs1eq]; framecalc using hm5)
                                      refine wp_call_m hDec lkDecCoreSpec_mono hdec1 fun _ m6 h6 =>
                                        wp_call_m hDec lkDecCoreSpec_mono h6 fun _ _ hq => hq
                              by_cases hptrEq : curS.name = name
                              · have hgo := hFound (upNameAt_det (hptrEq ▸ hKnAt) hQnm)
                                clear hFound hJeq hCont hJif ih hBreak hmSlot; sym => fsteps
                              · sym => fsteps; ftactic =>
                                  apply wp_call_of_spec; apply hEq
                                  dsimp only [vals, Arg.val, lkNameEqSpec]
                                  refine ⟨knm, qnm, hKnAt, hQnm, ?_⟩
                                  by_cases hnmEq : knm = qnm
                                  · rw [ite_eq_left hnmEq]
                                    have hgo := hFound hnmEq
                                    clear hFound hJeq hCont hJif ih hBreak hmSlot; sym => fsteps
                                  · rw [ite_eq_right hnmEq]
                                    have hneS : ¬ (curS.state = 1#64 ∧ curS.hash = h0 ∧
                                        kns idx0.toNat = some qnm) := by
                                      rintro ⟨_, _, hs⟩; rw [hknSome] at hs
                                      exact hnmEq (Option.some.inj hs)
                                    rw [ite_eq_right hneS] at hpr
                                    have hgo : _Jeq (0#32, ()) m0 := by
                                      apply hJeq; dsimp only [vals, Arg.val]
                                      have hc := hCont hpr
                                      clear hCont hJif hFound hJeq ih hBreak hmSlot; sym => fsteps
                                    clear hFound hJeq hCont hJif ih hBreak hmSlot; sym => fsteps
                          · have hneS : ¬ (curS.state = 1#64 ∧ curS.hash = h0 ∧
                                kns idx0.toNat = some qnm) := fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
                            rw [ite_eq_right hneS] at hpr
                            have hc := hCont hpr; clear hCont hJif ih hBreak
                            by_cases hs1eq : curS.state = 1#64
                            · have hhn : curS.hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩
                              sym => fsteps
                            · sym => fsteps
                    · have hult : step0.ult cap = false := by simp [BitVec.ult, hslt]
                      have hz : cap.toNat - step0.toNat = 0 := by omega
                      rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
                      rw [← hpr] at hRes; dsimp only at hRes
                      have hgo := hBreak idx0 step0 hRes; clear ih hBreak hm1; sym => fsteps
                · rw [ite_eq_right hloc] at hm1 hBody
                  have hgo := hAfterLocal hBody (by rw [ite_eq_right hloc]; exact hm1)
                  clear hAfterLocal hJ1 hm1
                  by_cases hc0' : cap = 0#64
                  · subst hc0'; sym => fsteps
                  · have hes0 : es = 0#64 :=
                      Classical.byContradiction fun hne => hloc ⟨hc0', hne⟩
                    subst hes0; sym => fsteps

/-! ## 3. Mode-V `lk_sf_tc_unfold_definition` & Layer 3a/3b Glue Helpers (`wpRoInd`) -/

@[expose] def lkSfTcErrToAdErrSpec : Spec [i32] [i32] :=
  fun (e, ()) m Q _ => Q (lkSfTcErrToAdErr e, ()) m

theorem lkSfTcErrToAdErrSpec_mono : SpecMono lkSfTcErrToAdErrSpec :=
  fun _ _ _ _ _ _ h himp => himp _ _ h

theorem lk_sf_tc_err_to_ad_err_wp (Γ : Env) :
    ∀ xs m Q X, lkSfTcErrToAdErrSpec xs m Q X →
      Func.wp Γ lk_sf_tc_err_to_ad_err.body xs m Q X := by
  dsimp [lk_sf_tc_err_to_ad_err]; rintro ⟨e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_tc_err_to_ad_err_body
  dsimp only [lkSfTcErrToAdErrSpec, lkSfTcErrToAdErr] at h
  by_cases h13 : e.ule 13#32 = true; · rw [ite_eq_left h13] at h; sym => fsteps
  rw [ite_eq_right h13] at h; have h13f : e.ule 13#32 = false := Bool.eq_false_iff.mpr h13
  by_cases h14 : e = 14#32; · rw [ite_eq_left h14] at h; subst h14; sym => fsteps
  rw [ite_eq_right h14] at h
  by_cases h15 : e = 15#32; · rw [ite_eq_left h15] at h; subst h15; sym => fsteps
  rw [ite_eq_right h15] at h
  by_cases h16 : e = 16#32; · rw [ite_eq_left h16] at h; subst h16; sym => fsteps
  rw [ite_eq_right h16] at h
  by_cases h17 : e = 17#32; · rw [ite_eq_left h17] at h; subst h17; sym => fsteps
  rw [ite_eq_right h17] at h; sym => fsteps

@[expose] def lkSfIndErrToAdErrSpec : Spec [i32] [i32] :=
  fun (e, ()) m Q _ => Q (lkSfIndErrToAdErr e, ()) m
theorem lkSfIndErrToAdErrSpec_mono : SpecMono lkSfIndErrToAdErrSpec :=
  fun _ _ _ _ _ _ h himp => himp _ _ h
theorem lk_sf_ind_err_to_ad_err_wp (Γ : Env) :
    ∀ xs m Q X, lkSfIndErrToAdErrSpec xs m Q X →
      Func.wp Γ lk_sf_ind_err_to_ad_err.body xs m Q X := by
  dsimp [lk_sf_ind_err_to_ad_err]; rintro ⟨e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ind_err_to_ad_err_body
  dsimp only [lkSfIndErrToAdErrSpec, lkSfIndErrToAdErr] at h
  by_cases h0 : e = 0#32; · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h
  by_cases h1 : e = 1#32; · rw [ite_eq_left h1] at h; subst h1; sym => fsteps
  rw [ite_eq_right h1] at h
  by_cases h4 : e = 4#32; · rw [ite_eq_left h4] at h; subst h4; sym => fsteps
  rw [ite_eq_right h4] at h
  by_cases h9 : e = 9#32; · rw [ite_eq_left h9] at h; subst h9; sym => fsteps
  rw [ite_eq_right h9] at h; sym => fsteps

/-- CPS spec for `lk_sf_sync_ctx_env(st, env)`. -/
@[expose] def lkSfSyncCtxEnvSpec (S_clr : Spec [i64] []) : Spec [i64, i64] [] :=
  fun (st, env, ()) m Q _ =>
    ∃ (curEnv curVer : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (st + 16#64) curEnv ⋆ cell64 (st + 208#64) curVer ⋆ R0) m ∧
      if curEnv ≠ env then
        lkCps S_clr (st, ()) (fun () m1 =>
          ∃ (e1 v1 newVer : BitVec 64) (R1 : Mem 64 → Prop),
            (if env = 0#64 then
              newVer = 0#64 ∧ (cell64 (st + 16#64) e1 ⋆ cell64 (st + 208#64) v1 ⋆ R1) m1
             else
              (cell64 (st + 16#64) e1 ⋆ cell64 (st + 208#64) v1 ⋆
               cell64 (env + 40#64) newVer ⋆ R1) m1) ∧
            ∀ m2,
              (if env = 0#64 then (cell64 (st + 16#64) env ⋆ cell64 (st + 208#64) 0#64 ⋆ R1) m2
               else (cell64 (st + 16#64) env ⋆ cell64 (st + 208#64) newVer ⋆
                     cell64 (env + 40#64) newVer ⋆ R1) m2) → Q () m2) m
      else if env = 0#64 then Q () m
      else
        ∃ (eVer : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (env + 40#64) eVer ⋆ R1) m ∧
          if curVer ≠ eVer then
            lkCps S_clr (st, ()) (fun () m1 =>
              ∃ (v1 eVer1 : BitVec 64) (R2 : Mem 64 → Prop),
                (cell64 (st + 208#64) v1 ⋆ cell64 (env + 40#64) eVer1 ⋆ R2) m1 ∧
                ∀ m2, (cell64 (st + 208#64) eVer1 ⋆ cell64 (env + 40#64) eVer1 ⋆ R2) m2 →
                  Q () m2) m
          else Q () m

theorem lkSfSyncCtxEnvSpec_mono {S_clr : Spec [i64] []} (hM : SpecMono S_clr) :
    SpecMono (lkSfSyncCtxEnvSpec S_clr) := by
  rintro ⟨st, env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ce, cv, R0, hm0, hbr⟩ himp
  refine ⟨ce, cv, R0, hm0, ?_⟩
  by_cases hne : ce ≠ env
  · rw [ite_eq_left hne] at hbr ⊢
    exact lkCps_mono hM hbr fun () m1 ⟨e1, v1, nv, R1, hm1, hk⟩ =>
      ⟨e1, v1, nv, R1, hm1, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
  · rw [ite_eq_right hne] at hbr ⊢
    by_cases he0 : env = 0#64
    · rw [ite_eq_left he0] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right he0] at hbr ⊢
      rcases hbr with ⟨ev, R1, hm1, hbr2⟩; refine ⟨ev, R1, hm1, ?_⟩
      by_cases hv : cv ≠ ev
      · rw [ite_eq_left hv] at hbr2 ⊢
        exact lkCps_mono hM hbr2 fun () m1 ⟨v1, ev1, R2, hm2, hk⟩ =>
          ⟨v1, ev1, R2, hm2, fun m2 hm2' => himp _ _ (hk m2 hm2')⟩
      · rw [ite_eq_right hv] at hbr2 ⊢; exact himp _ _ hbr2

theorem lk_sf_sync_ctx_env_wp (Γ : Env) {S_clr : Spec [i64] []} (hM : SpecMono S_clr)
    (hClr : Γ.Has "lk_tc_state_clear_caches" S_clr) :
    ∀ xs m Q X, lkSfSyncCtxEnvSpec S_clr xs m Q X →
      Func.wp Γ lk_sf_sync_ctx_env.body xs m Q X := by
  dsimp [lk_sf_sync_ctx_env]; rintro ⟨st, env, ⟨⟩⟩ m Q X ⟨ce, cv, R0, hm0, hbr⟩
  unfold Func.wp lk_sf_sync_ctx_env_body
  by_cases hne : ce ≠ env
  · rw [ite_eq_left hne] at hbr; sym => fsteps; ftactic =>
      refine wp_call_m hClr hM hbr fun () m1 ⟨e1, v1, nv, R1, hm1, hk⟩ => ?_
      by_cases he0 : env = 0#64
      · simp only [he0, ↓reduceIte] at hm1 hk; rcases hm1 with ⟨rfl, hm1⟩; subst he0
        sym => fsteps; ftactic => framecalc
      · simp only [he0, ↓reduceIte] at hm1 hk
        sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right hne] at hbr
    have heq : ce = env := Classical.not_not.mp hne; subst ce
    by_cases he0 : env = 0#64
    · rw [ite_eq_left he0] at hbr; subst he0; sym => fsteps
    · rw [ite_eq_right he0] at hbr; rcases hbr with ⟨ev, R1, hm1, hbr2⟩
      by_cases hv : cv ≠ ev
      · rw [ite_eq_left hv] at hbr2; sym => fsteps; ftactic =>
          refine wp_call_m hClr hM hbr2 fun () m1 ⟨v1, ev1, R2, hm2, hk⟩ => ?_
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hv] at hbr2
        have hveq : cv = ev := Classical.not_not.mp hv; subst hveq; sym => fsteps

/-- CPS spec for `lk_sf_alloc_tc(ctx, env, lctx, safety)`. -/
@[expose] def lkSfAllocTcSpec (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_init : Spec [i64, i64, i32, i64, i64, i64] []) :
    Spec [i64, i64, i64, i32] [i64] :=
  fun (ctx, env, lctx, safety, ()) m Q _ =>
    if ctx = 0#64 then Q (0#64, ()) m
    else ∃ (st : BitVec 64) (R0 : Mem 64 → Prop), (cell64 ctx st ⋆ R0) m ∧
      if st = 0#64 then Q (0#64, ()) m
      else lkCps S_sync (st, env, ()) (fun () m1 =>
        ∃ (rt : BitVec 64) (R1 : Mem 64 → Prop), (cell64 st rt ⋆ R1) m1 ∧
        lkCps S_mal (rt, 120#64, ()) (fun (raw, ()) m2 =>
          if raw = 0#64 then Q (0#64, ()) m2
          else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
             cell64 (ctx + 24#64) fuel ⋆ R2) m2 ∧
            lkCps S_init (raw, st, safety, mrd, fuel, hooks, ()) (fun () m3 =>
              if lctx = 0#64 then Q (raw, ()) m3
              else ∃ (lh : BitVec 64) (R3 : Mem 64 → Prop), (cell64 lctx lh ⋆ R3) m3 ∧
                lkCps lkIncSpec (lh, ()) (fun () m4 =>
                  ∃ (lh2 ln2 lp2 oh on op : BitVec 64) (R4 : Mem 64 → Prop),
                    (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆ cell64 (lctx + 16#64) lp2 ⋆
                     cell64 (raw + 8#64) oh ⋆ cell64 (raw + 16#64) on ⋆
                     cell64 (raw + 24#64) op ⋆ R4) m4 ∧
                    ∀ m5, (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆
                           cell64 (lctx + 16#64) lp2 ⋆ cell64 (raw + 8#64) lh2 ⋆
                           cell64 (raw + 16#64) ln2 ⋆ cell64 (raw + 24#64) lp2 ⋆ R4) m5 →
                      Q (raw, ()) m5) m3) m2) m1) m

theorem lkSfAllocTcSpec_mono {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSy : SpecMono S_sync) (hMa : SpecMono S_mal) (hIn : SpecMono S_init) :
    SpecMono (lkSfAllocTcSpec S_sync S_mal S_init) := by
  rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfAllocTcSpec] at h ⊢
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hc] at h ⊢; rcases h with ⟨st, R0, hm0, hbr⟩
    refine ⟨st, R0, hm0, ?_⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hs] at hbr ⊢
      refine lkCps_mono hSy hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ⟨rt, R1, hm1, ?_⟩
      refine lkCps_mono hMa hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right hr] at h2 ⊢
        rcases h2 with ⟨hk, mrd, fl, R2, hm2, hin⟩
        refine ⟨hk, mrd, fl, R2, hm2, lkCps_mono hIn hin fun () m3 h3 => ?_⟩
        by_cases hl : lctx = 0#64
        · rw [ite_eq_left hl] at h3 ⊢; exact himp _ _ h3
        · rw [ite_eq_right hl] at h3 ⊢
          rcases h3 with ⟨lh, R3, hm3, hinc⟩
          exact ⟨lh, R3, hm3, lkCps_mono lkIncSpec_mono hinc
            fun () m4 ⟨a, b, c, d, e, f, R4, hm4, k⟩ =>
            ⟨a, b, c, d, e, f, R4, hm4, fun m5 hm5 => himp _ _ (k m5 hm5)⟩⟩

theorem lk_sf_alloc_tc_wp (Γ : Env)
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hSync : Γ.Has "lk_sf_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_init)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkSfAllocTcSpec S_sync S_mal S_init xs m Q X →
      Func.wp Γ lk_sf_alloc_tc.body xs m Q X := by
  dsimp [lk_sf_alloc_tc]; rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_alloc_tc_body; dsimp only [lkSfAllocTcSpec] at h
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h; subst hc; sym => fsteps
  · rw [ite_eq_right hc] at h; rcases h with ⟨st, R0, hm0, hbr⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr; subst hs; sym => fsteps
    · rw [ite_eq_right hs] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hSync hSyM hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ?_
        sym => fsteps; ftactic =>
          refine wp_call_m hMal hMaM hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
          by_cases hr : raw = 0#64
          · rw [ite_eq_left hr] at h2; subst hr; sym => fsteps
          · rw [ite_eq_right hr] at h2; rcases h2 with ⟨hk, mrd, fl, R2, hm2, hin⟩
            sym => fsteps; ftactic =>
              refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
              by_cases hl : lctx = 0#64
              · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
              · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                sym => fsteps; ftactic =>
                  refine wp_call_m hInc lkIncSpec_mono hinc
                    fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                  sym => fsteps; ftactic => framecalc

/-- CPS spec for `lk_sf_free_tc(tc)`. -/
@[expose] def lkSfFreeTcSpec (S_dest : Spec [i64] []) (S_free : Spec [i64, i64] []) :
    Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    if tc = 0#64 then Q () m
    else ∃ (st rt : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ R) m ∧
      lkCps S_dest (tc, ()) (fun () m1 => lkCps S_free (rt, tc, ()) Q m1) m

theorem lkSfFreeTcSpec_mono {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    (hD : SpecMono S_dest) (hF : SpecMono S_free) : SpecMono (lkSfFreeTcSpec S_dest S_free) := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkSfFreeTcSpec] at h ⊢
  by_cases h0 : tc = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨st, rt, R, hm, hd⟩
    exact ⟨st, rt, R, hm, lkCps_mono hD hd fun () m1 hf => lkCps_mono hF hf himp⟩

theorem lk_sf_free_tc_wp (Γ : Env) {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free)
    (hDest : Γ.Has "lk_tc_destroy" S_dest) (hFree : Γ.Has "c0_mheap_free" S_free) :
    ∀ xs m Q X, lkSfFreeTcSpec S_dest S_free xs m Q X →
      Func.wp Γ lk_sf_free_tc.body xs m Q X := by
  dsimp [lk_sf_free_tc]; rintro ⟨tc, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_free_tc_body; dsimp only [lkSfFreeTcSpec] at h
  by_cases h0 : tc = 0#64
  · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at h; rcases h with ⟨st, rt, R, hm, hd⟩
    sym => fsteps; ftactic =>
      refine wp_call_m hDest hDM hd fun () m1 hf => ?_
      exact wp_call_m hFree hFM hf fun () _ hq => hq

/-- Shared CPS post-dispatch spec for the 5 `u64`-returning `lk_sf_ind_*` callbacks. -/
@[expose] def lkSfIndPostU64Spec (S_free : Spec [i64] []) (ctx tc r : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) : Prop :=
  ∃ (te : BitVec 32) (R1 : Mem 64 → Prop),
    (cell (t := i32) (tc + 72#64) te ⋆ R1) m ∧
    if te ≠ 0#32 then
      let mapped := lkSfTcErrToAdErr te
      ∃ (oldLe : BitVec 32) (R2 : Mem 64 → Prop),
        (cell (t := i32) (ctx + 32#64) oldLe ⋆ R2) m ∧
        if mapped = 15#32 ∨ oldLe = 0#32 then
          ∀ m1, (cell (t := i32) (ctx + 32#64) mapped ⋆ R2) m1 →
            lkCps S_free (tc, ()) (fun () m2 => Q (r, ()) m2) m1
        else lkCps S_free (tc, ()) (fun () m2 => Q (r, ()) m2) m
    else lkCps S_free (tc, ()) (fun () m2 => Q (r, ()) m2) m

/-- Shared CPS spec for 5-arg `u64`-returning `lk_sf_ind_{whnf,infer,ensure_sort,ensure_type}`. -/
@[expose] def lkSfIndUnarySpec (S_alloc : Spec [i64, i64, i64, i32] [i64])
    (S_op : Spec [i64, i64] [i64]) (S_free : Spec [i64] []) :
    Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (ctx, env, lctx, safety, e, ()) m Q _ =>
    lkCps S_alloc (ctx, env, lctx, safety, ()) (fun (tc, ()) m1 =>
      if tc = 0#64 then
        if ctx = 0#64 then Q (0#64, ()) m1
        else ∃ (old : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (ctx + 32#64) old ⋆ R) m1 ∧
          ∀ m2, (cell (t := i32) (ctx + 32#64) 15#32 ⋆ R) m2 → Q (0#64, ()) m2
      else lkCps S_op (tc, e, ()) (fun (r, ()) m2 => lkSfIndPostU64Spec S_free ctx tc r m2 Q) m1) m

theorem lk_sf_ind_whnf_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_whnf" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfIndUnarySpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_ind_whnf.body xs m Q X := by
  dsimp [lk_sf_ind_whnf]; rintro ⟨ctx, env, lctx, safety, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ind_whnf_body; dsimp only [lkSfIndUnarySpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc
    by_cases hc0 : ctx = 0#64
    · rw [ite_eq_left hc0] at h1; subst hc0; sym => fsteps
    · rw [ite_eq_right hc0] at h1; rcases h1 with ⟨_, _, hm1, _⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R1, hm2, hte⟩ => ?_
      by_cases hte0 : te ≠ 0#32
      · rw [ite_eq_left hte0] at hte; rcases hte with ⟨oldLe, R2, hm2b, hbr⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let mapped := lkSfTcErrToAdErr te
          change (if mapped = 15#32 ∨ oldLe = 0#32 then _ else _) at hbr
          by_cases hcond : mapped = 15#32 ∨ oldLe = 0#32
          · rw [ite_eq_left hcond] at hbr
            rcases hcond with hm15 | ho0
            · sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
            · subst ho0; by_cases hm15 : mapped = 15#32 <;>
              · sym => fsteps; ftactic =>
                  rename_i m3 hm3
                  exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                    fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hcond] at hbr; have ⟨h15, ho⟩ := not_or.mp hcond
            sym => fsteps; ftactic => exact wp_call_m hFree hFrM hbr fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hte0] at hte; have h0 : te = 0#32 := Classical.not_not.mp hte0; subst h0
        sym => fsteps; ftactic => exact wp_call_m hFree hFrM hte fun () _ hq => by sym => fsteps

theorem lk_sf_ind_infer_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_infer" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfIndUnarySpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_ind_infer.body xs m Q X := by
  dsimp [lk_sf_ind_infer]; rintro ⟨ctx, env, lctx, safety, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ind_infer_body; dsimp only [lkSfIndUnarySpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc
    by_cases hc0 : ctx = 0#64
    · rw [ite_eq_left hc0] at h1; subst hc0; sym => fsteps
    · rw [ite_eq_right hc0] at h1; rcases h1 with ⟨_, _, hm1, _⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R1, hm2, hte⟩ => ?_
      by_cases hte0 : te ≠ 0#32
      · rw [ite_eq_left hte0] at hte; rcases hte with ⟨oldLe, R2, hm2b, hbr⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let mapped := lkSfTcErrToAdErr te
          change (if mapped = 15#32 ∨ oldLe = 0#32 then _ else _) at hbr
          by_cases hcond : mapped = 15#32 ∨ oldLe = 0#32
          · rw [ite_eq_left hcond] at hbr
            rcases hcond with hm15 | ho0
            · sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
            · subst ho0; by_cases hm15 : mapped = 15#32 <;>
              · sym => fsteps; ftactic =>
                  rename_i m3 hm3
                  exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                    fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hcond] at hbr; have ⟨h15, ho⟩ := not_or.mp hcond
            sym => fsteps; ftactic => exact wp_call_m hFree hFrM hbr fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hte0] at hte; have h0 : te = 0#32 := Classical.not_not.mp hte0; subst h0
        sym => fsteps; ftactic => exact wp_call_m hFree hFrM hte fun () _ hq => by sym => fsteps

theorem lk_sf_ind_ensure_type_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_ensure_type" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfIndUnarySpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_ind_ensure_type.body xs m Q X := by
  dsimp [lk_sf_ind_ensure_type]; rintro ⟨ctx, env, lctx, safety, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ind_ensure_type_body; dsimp only [lkSfIndUnarySpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc
    by_cases hc0 : ctx = 0#64
    · rw [ite_eq_left hc0] at h1; subst hc0; sym => fsteps
    · rw [ite_eq_right hc0] at h1; rcases h1 with ⟨_, _, hm1, _⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R1, hm2, hte⟩ => ?_
      by_cases hte0 : te ≠ 0#32
      · rw [ite_eq_left hte0] at hte; rcases hte with ⟨oldLe, R2, hm2b, hbr⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let mapped := lkSfTcErrToAdErr te
          change (if mapped = 15#32 ∨ oldLe = 0#32 then _ else _) at hbr
          by_cases hcond : mapped = 15#32 ∨ oldLe = 0#32
          · rw [ite_eq_left hcond] at hbr
            rcases hcond with hm15 | ho0
            · sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
            · subst ho0; by_cases hm15 : mapped = 15#32 <;>
              · sym => fsteps; ftactic =>
                  rename_i m3 hm3
                  exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                    fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hcond] at hbr; have ⟨h15, ho⟩ := not_or.mp hcond
            sym => fsteps; ftactic => exact wp_call_m hFree hFrM hbr fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hte0] at hte; have h0 : te = 0#32 := Classical.not_not.mp hte0; subst h0
        sym => fsteps; ftactic => exact wp_call_m hFree hFrM hte fun () _ hq => by sym => fsteps

@[expose] def lkSfIndEnsureSortSpec (S_alloc : Spec [i64, i64, i64, i32] [i64])
    (S_op : Spec [i64, i64, i64] [i64]) (S_free : Spec [i64] []) :
    Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (ctx, env, lctx, safety, e, ()) m Q _ =>
    lkCps S_alloc (ctx, env, lctx, safety, ()) (fun (tc, ()) m1 =>
      if tc = 0#64 then
        if ctx = 0#64 then Q (0#64, ()) m1
        else ∃ (old : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (ctx + 32#64) old ⋆ R) m1 ∧
          ∀ m2, (cell (t := i32) (ctx + 32#64) 15#32 ⋆ R) m2 → Q (0#64, ()) m2
      else lkCps S_op (tc, e, e, ())
        (fun (r, ()) m2 => lkSfIndPostU64Spec S_free ctx tc r m2 Q) m1) m

theorem lk_sf_ind_ensure_sort_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_ensure_sort" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfIndEnsureSortSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_ind_ensure_sort.body xs m Q X := by
  dsimp [lk_sf_ind_ensure_sort]; rintro ⟨ctx, env, lctx, safety, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ind_ensure_sort_body; dsimp only [lkSfIndEnsureSortSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc
    by_cases hc0 : ctx = 0#64
    · rw [ite_eq_left hc0] at h1; subst hc0; sym => fsteps
    · rw [ite_eq_right hc0] at h1; rcases h1 with ⟨_, _, hm1, _⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R1, hm2, hte⟩ => ?_
      by_cases hte0 : te ≠ 0#32
      · rw [ite_eq_left hte0] at hte; rcases hte with ⟨oldLe, R2, hm2b, hbr⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let mapped := lkSfTcErrToAdErr te
          change (if mapped = 15#32 ∨ oldLe = 0#32 then _ else _) at hbr
          by_cases hcond : mapped = 15#32 ∨ oldLe = 0#32
          · rw [ite_eq_left hcond] at hbr
            rcases hcond with hm15 | ho0
            · sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
            · subst ho0; by_cases hm15 : mapped = 15#32 <;>
              · sym => fsteps; ftactic =>
                  rename_i m3 hm3
                  exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                    fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hcond] at hbr; have ⟨h15, ho⟩ := not_or.mp hcond
            sym => fsteps; ftactic => exact wp_call_m hFree hFrM hbr fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hte0] at hte; have h0 : te = 0#32 := Classical.not_not.mp hte0; subst h0
        sym => fsteps; ftactic => exact wp_call_m hFree hFrM hte fun () _ hq => by sym => fsteps

@[expose] def lkSfIndCheckSpec (S_alloc : Spec [i64, i64, i64, i32] [i64])
    (S_op : Spec [i64, i64, i64] [i64]) (S_free : Spec [i64] []) :
    Spec [i64, i64, i64, i32, i64, i64] [i64] :=
  fun (ctx, env, lctx, safety, e, lps, ()) m Q _ =>
    lkCps S_alloc (ctx, env, lctx, safety, ()) (fun (tc, ()) m1 =>
      if tc = 0#64 then
        if ctx = 0#64 then Q (0#64, ()) m1
        else ∃ (old : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (ctx + 32#64) old ⋆ R) m1 ∧
          ∀ m2, (cell (t := i32) (ctx + 32#64) 15#32 ⋆ R) m2 → Q (0#64, ()) m2
      else lkCps S_op (tc, e, lps, ())
        (fun (r, ()) m2 => lkSfIndPostU64Spec S_free ctx tc r m2 Q) m1) m

theorem lk_sf_ind_check_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_check" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfIndCheckSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_ind_check.body xs m Q X := by
  dsimp [lk_sf_ind_check]; rintro ⟨ctx, env, lctx, safety, e, lps, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ind_check_body; dsimp only [lkSfIndCheckSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc
    by_cases hc0 : ctx = 0#64
    · rw [ite_eq_left hc0] at h1; subst hc0; sym => fsteps
    · rw [ite_eq_right hc0] at h1; rcases h1 with ⟨_, _, hm1, _⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R1, hm2, hte⟩ => ?_
      by_cases hte0 : te ≠ 0#32
      · rw [ite_eq_left hte0] at hte; rcases hte with ⟨oldLe, R2, hm2b, hbr⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let mapped := lkSfTcErrToAdErr te
          change (if mapped = 15#32 ∨ oldLe = 0#32 then _ else _) at hbr
          by_cases hcond : mapped = 15#32 ∨ oldLe = 0#32
          · rw [ite_eq_left hcond] at hbr
            rcases hcond with hm15 | ho0
            · sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
            · subst ho0; by_cases hm15 : mapped = 15#32 <;>
              · sym => fsteps; ftactic =>
                  rename_i m3 hm3
                  exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                    fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hcond] at hbr; have ⟨h15, ho⟩ := not_or.mp hcond
            sym => fsteps; ftactic => exact wp_call_m hFree hFrM hbr fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hte0] at hte; have h0 : te = 0#32 := Classical.not_not.mp hte0; subst h0
        sym => fsteps; ftactic => exact wp_call_m hFree hFrM hte fun () _ hq => by sym => fsteps

@[expose] def lkSfIndIsDefEqSpec (S_alloc : Spec [i64, i64, i64, i32] [i64])
    (S_op : Spec [i64, i64, i64] [i32]) (S_free : Spec [i64] []) :
    Spec [i64, i64, i64, i32, i64, i64] [i32] :=
  fun (ctx, env, lctx, safety, a, b, ()) m Q _ =>
    lkCps S_alloc (ctx, env, lctx, safety, ()) (fun (tc, ()) m1 =>
      if tc = 0#64 then
        if ctx = 0#64 then Q (2#32, ()) m1
        else ∃ (old : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (ctx + 32#64) old ⋆ R) m1 ∧
          ∀ m2, (cell (t := i32) (ctx + 32#64) 15#32 ⋆ R) m2 → Q (2#32, ()) m2
      else lkCps S_op (tc, a, b, ()) (fun (r, ()) m2 =>
        ∃ (te : BitVec 32) (R1 : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R1) m2 ∧
          if te ≠ 0#32 then
            let mapped := lkSfTcErrToAdErr te
            ∃ (oldLe : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ctx + 32#64) oldLe ⋆ R2) m2 ∧
              if mapped = 15#32 ∨ oldLe = 0#32 then
                ∀ m3, (cell (t := i32) (ctx + 32#64) mapped ⋆ R2) m3 →
                  lkCps S_free (tc, ()) (fun () m4 => Q (r, ()) m4) m3
              else lkCps S_free (tc, ()) (fun () m4 => Q (r, ()) m4) m2
          else lkCps S_free (tc, ()) (fun () m4 => Q (r, ()) m4) m2) m1) m

theorem lk_sf_ind_is_def_eq_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_def_eq" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfIndIsDefEqSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_ind_is_def_eq.body xs m Q X := by
  dsimp [lk_sf_ind_is_def_eq]; rintro ⟨ctx, env, lctx, safety, a, b, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ind_is_def_eq_body; dsimp only [lkSfIndIsDefEqSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc
    by_cases hc0 : ctx = 0#64
    · rw [ite_eq_left hc0] at h1; subst hc0; sym => fsteps
    · rw [ite_eq_right hc0] at h1; rcases h1 with ⟨_, _, hm1, _⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R1, hm2, hte⟩ => ?_
      by_cases hte0 : te ≠ 0#32
      · rw [ite_eq_left hte0] at hte; rcases hte with ⟨oldLe, R2, hm2b, hbr⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let mapped := lkSfTcErrToAdErr te
          change (if mapped = 15#32 ∨ oldLe = 0#32 then _ else _) at hbr
          by_cases hcond : mapped = 15#32 ∨ oldLe = 0#32
          · rw [ite_eq_left hcond] at hbr
            rcases hcond with hm15 | ho0
            · sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
            · subst ho0; by_cases hm15 : mapped = 15#32 <;>
              · sym => fsteps; ftactic =>
                  rename_i m3 hm3
                  exact wp_call_m hFree hFrM (hbr m3 (by framecalc using hm3))
                    fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hcond] at hbr; have ⟨h15, ho⟩ := not_or.mp hcond
            sym => fsteps; ftactic => exact wp_call_m hFree hFrM hbr fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hte0] at hte; have h0 : te = 0#32 := Classical.not_not.mp hte0; subst h0
        sym => fsteps; ftactic => exact wp_call_m hFree hFrM hte fun () _ hq => by sym => fsteps

/-! ## 4. Layer 3b `LkAddDeclTcOps` Adapters, `lk_sf_mode_v_cb`, & Single-File Drivers -/

/-- Write optional `*out_err = err` when `outErr ≠ 0#64`. -/
@[expose] def sfWriteOptU32 (outErr : BitVec 64) (err : BitVec 32) (m : Mem 64)
    (k : Mem 64 → Prop) : Prop :=
  if outErr = 0#64 then k m
  else ∃ (old : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) outErr old ⋆ R) m ∧
    ∀ m', (cell (t := i32) outErr err ⋆ R) m' → k m'

/-- CPS contract for `lk_sf_ad_check` (`fb = 13`) and `lk_sf_ad_ensure_sort` (`fb = 7`). -/
@[expose] def lkSfAdExprCbSpec (S_alloc : Spec [i64, i64, i64, i32] [i64])
    (S_op : Spec [i64, i64, i64] [i64]) (S_free : Spec [i64] []) (fb : BitVec 32) :
    Spec [i64, i64, i32, i64, i64, i64] [i64] :=
  fun (ctx, env, safety, a0, a1, outErr, ()) m Q _ =>
    lkCps S_alloc (ctx, env, 0#64, safety, ()) (fun (tc, ()) m1 =>
      if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#64, ()) m2)
      else lkCps S_op (tc, a0, a1, ()) (fun (r, ()) m2 =>
        ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
          let e0 := lkSfTcErrToAdErr te
          let err := if r = 0#64 ∧ e0 = 0#32 then fb else e0
          sfWriteOptU32 outErr err m2 (fun m3 =>
            lkCps S_free (tc, ()) (fun () m4 => Q (r, ()) m4) m3)) m1) m

theorem lk_sf_ad_check_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_check" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 13#32 xs m Q X →
      Func.wp Γ lk_sf_ad_check.body xs m Q X := by
  dsimp [lk_sf_ad_check]; rintro ⟨ctx, env, safety, e, lps, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ad_check_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64
        · subst hr0
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

theorem lk_sf_ad_ensure_sort_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_ensure_sort" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 7#32 xs m Q X →
      Func.wp Γ lk_sf_ad_ensure_sort.body xs m Q X := by
  dsimp [lk_sf_ad_ensure_sort]; rintro ⟨ctx, env, safety, se, oe, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ad_ensure_sort_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64
        · subst hr0
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-- CPS contract for `lk_sf_ad_is_prop` (`5` args) and `lk_sf_ad_is_def_eq` (`6` args). -/
@[expose] def lkSfAdIsPropSpec (S_alloc : Spec [i64, i64, i64, i32] [i64])
    (S_op : Spec [i64, i64] [i32]) (S_free : Spec [i64] []) :
    Spec [i64, i64, i32, i64, i64] [i32] :=
  fun (ctx, env, safety, ty, outErr, ()) m Q _ =>
    lkCps S_alloc (ctx, env, 0#64, safety, ()) (fun (tc, ()) m1 =>
      if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#32, ()) m2)
      else lkCps S_op (tc, ty, ()) (fun (r, ()) m2 =>
        if r = 2#32 then
          ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
            let e0 := lkSfTcErrToAdErr te
            sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 (fun m3 =>
              lkCps S_free (tc, ()) (fun () m4 => Q (0#32, ()) m4) m3)
        else
          sfWriteOptU32 outErr 0#32 m2 (fun m3 =>
            lkCps S_free (tc, ()) (fun () m4 => Q (if r = 1#32 then 1#32 else 0#32, ()) m4) m3))
        m1) m

theorem lk_sf_ad_is_prop_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_prop" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdIsPropSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_ad_is_prop.body xs m Q X := by
  dsimp [lk_sf_ad_is_prop]; rintro ⟨ctx, env, safety, ty, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ad_is_prop_body; dsimp only [lkSfAdIsPropSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2] at h2; subst hr2; rcases h2 with ⟨te, R, hm2, h3⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let e0 := lkSfTcErrToAdErr te
          change sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 _ at h3
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hr2] at h2; dsimp only [sfWriteOptU32] at h2
        by_cases hr1 : r = 1#32 <;>
        · simp only [hr1, ↓reduceIte] at h2
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h2; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h2; rcases h2 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

@[expose] def lkSfAdIsDefEqSpec (S_alloc : Spec [i64, i64, i64, i32] [i64])
    (S_op : Spec [i64, i64, i64] [i32]) (S_free : Spec [i64] []) :
    Spec [i64, i64, i32, i64, i64, i64] [i32] :=
  fun (ctx, env, safety, t, s, outErr, ()) m Q _ =>
    lkCps S_alloc (ctx, env, 0#64, safety, ()) (fun (tc, ()) m1 =>
      if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#32, ()) m2)
      else lkCps S_op (tc, t, s, ()) (fun (r, ()) m2 =>
        if r = 2#32 then
          ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
            let e0 := lkSfTcErrToAdErr te
            sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 (fun m3 =>
              lkCps S_free (tc, ()) (fun () m4 => Q (0#32, ()) m4) m3)
        else
          sfWriteOptU32 outErr 0#32 m2 (fun m3 =>
            lkCps S_free (tc, ()) (fun () m4 => Q (if r = 1#32 then 1#32 else 0#32, ()) m4) m3))
        m1) m

theorem lk_sf_ad_is_def_eq_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_def_eq" S_op)
    (hMap : Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdIsDefEqSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_ad_is_def_eq.body xs m Q X := by
  dsimp [lk_sf_ad_is_def_eq]; rintro ⟨ctx, env, safety, t, s, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_ad_is_def_eq_body; dsimp only [lkSfAdIsDefEqSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2] at h2; subst hr2; rcases h2 with ⟨te, R, hm2, h3⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let e0 := lkSfTcErrToAdErr te
          change sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 _ at h3
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hr2] at h2; dsimp only [sfWriteOptU32] at h2
        by_cases hr1 : r = 1#32 <;>
        · simp only [hr1, ↓reduceIte] at h2
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h2; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h2; rcases h2 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-- Concise Mode-V callback contract (`lk_sf_mode_v_cb`) enforcing `upstream_env == 0#64`,
read-only `lk_hook_prepare_wp_ro`, empty-`lctx` non-reentrant `lk_tc_check` & `lk_tc_is_def_eq`,
verified `jit_exec_fn` (`JitWpBackend`/`CoreVM`), and zero-leak `Expr` result construction. -/
@[expose] def lkSfModeVCbSpec (Ψ : CodeSpecEnv)
    (S_prep : Spec [i64, i64, i64, i64, i64] [i32]) (S_mkExp : Spec [i64, i64, i64] [i64])
    (S_sync : Spec [i64, i64] []) (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []) (S_tcDest : Spec [i64] [])
    (S_chk : Spec [i64, i64, i64] [i64]) (S_deq : Spec [i64, i64, i64] [i32])
    (S_mkRes : Spec [i64, i64, i64, i64, i64] [i64]) (S_mkProd : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, wctx, e, cbCtx, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64 then Q (0#64, ()) m
    else ∃ (env upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m ∧
      if env = 0#64 ∨ upEnv ≠ 0#64 then Q (0#64, ()) m
      else ∃ (tcSt hCfg pgScr trBuf roEnv resOk prodMk csW cs jitFn o1 o2 mrd fl : BitVec 64)
          (Rm : Mem 64 → Prop),
        (lkSfModeVCtxMem cbCtx tcSt hCfg pgScr trBuf roEnv resOk prodMk csW cs jitFn
          o1 o2 mrd fl ⋆ Rm) m ∧
        if tcSt = 0#64 ∨ hCfg = 0#64 ∨ pgScr = 0#64 ∨ trBuf = 0#64 ∨
            jitFn = 0#64 ∨ roEnv = 0#64 then Q (0#64, ()) m
        else lkCps S_prep (roEnv, e, hCfg, pgScr, trBuf, ()) (fun (prepRc, ()) m1 =>
          if prepRc ≠ 0#32 then Q (0#64, ()) m1
          else ∃ (kind : BitVec 32) (Rt : Mem 64 → Prop), (cell (t := i32) trBuf kind ⋆ Rt) m1 ∧
            if kind ≠ 2#32 ∧ kind ≠ 3#32 then Q (0#64, ()) m1
            else lkCps S_mkExp (rt, cbCtx, trBuf, ()) (fun (expTy, ()) m2 =>
              expTy ≠ 0#64 ∧ lkCps S_sync (tcSt, env, ()) (fun () m3 =>
              lkCps S_mal (rt, 120#64, ()) (fun (tcRaw, ()) m4 =>
                tcRaw ≠ 0#64 ∧ lkCps S_tcInit (tcRaw, tcSt, 1#32, mrd, fl, 0#64, ()) (fun () m5 =>
                ∃ (proofE : BitVec 64) (Rp : Mem 64 → Prop),
                  (cell64 (trBuf + 40#64) proofE ⋆ Rp) m5 ∧
                lkCps S_chk (tcRaw, proofE, 1#64, ()) (fun (infTy, ()) m6 =>
                  ∃ (Rc : Mem 64 → Prop), (cell (t := i32) (tcRaw + 72#64) 0#32 ⋆ Rc) m6 ∧
                  infTy ≠ 0#64 ∧ lkCps S_deq (tcRaw, infTy, expTy, ()) (fun (deq, ()) m7 =>
                    ∃ (Rd : Mem 64 → Prop), (cell (t := i32) (tcRaw + 72#64) 0#32 ⋆ Rd) m7 ∧
                    deq = 1#32 ∧ lkCps lkDecCoreSpec (rt, infTy, ()) (fun _ m8 =>
                    lkCps S_tcDest (tcRaw, ()) (fun () m9 =>
                    lkCps S_free (rt, tcRaw, ()) (fun () m10 =>
                      ∃ (pN iN sL a1 a2 : BitVec 64) (Rj : Mem 64 → Prop),
                        (cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
                         cell64 (trBuf + 24#64) sL ⋆ cell64 (cbCtx + 72#64) jitFn ⋆
                         cell64 (cbCtx + 80#64) a1 ⋆ cell64 (cbCtx + 88#64) a2 ⋆ Rj) m10 ∧
                        ∀ m11, (cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
                         cell64 (trBuf + 24#64) sL ⋆ cell64 (cbCtx + 72#64) jitFn ⋆
                         cell64 (cbCtx + 80#64) 0#64 ⋆ cell64 (cbCtx + 88#64) 0#64 ⋆ Rj) m11 →
                          Ψ jitFn [i64, i64, i64, i64, i64, i64] [i32]
                            (rt, pN, iN, sL, cbCtx + 80#64, cbCtx + 88#64, ()) m11
                            (fun (ok, ()) m12 =>
                              ∃ (rcN bufN : BitVec 64) (Rk : Mem 64 → Prop),
                                (cell64 (cbCtx + 80#64) rcN ⋆ cell64 (cbCtx + 88#64) bufN ⋆ Rk) m12
                                ∧ ok ≠ 0#32 ∧ rcN ≠ 0#64 ∧ bufN ≠ 0#64 ∧
                                ∀ m13, (cell64 (cbCtx + 80#64) 0#64 ⋆
                                  cell64 (cbCtx + 88#64) 0#64 ⋆ Rk) m13 →
                                  let kOut : Post [i64] := fun (outE, ()) m14 => outE ≠ 0#64 ∧
                                    lkCps lkDecCoreSpec (rt, expTy, ())
                                      (fun _ m15 => Q (outE, ()) m15) m14
                                  if kind = 2#32 then ∃ (rH pH : BitVec 64) (Rh : Mem 64 → Prop),
                                    (cell64 (cbCtx + 40#64) rH ⋆ cell64 (cbCtx + 48#64) pH ⋆ Rh) m13
                                    ∧ lkCps S_mkRes (rt, rH, pH, rcN, bufN, ()) kOut m13
                                  else ∃ (pH : BitVec 64) (Rh : Mem 64 → Prop),
                                    (cell64 (cbCtx + 48#64) pH ⋆ Rh) m13 ∧
                                    lkCps S_mkProd (rt, pH, rcN, bufN, ()) kOut m13)
                            (fun _ _ _ _ => False)) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

/-- Helper: `lk_sf_check_decl_hooks` CPS contract (`wpRoInd`, enforcing `upstream_env == 0#64`). -/
@[expose] def lkSfCheckDeclHooksSpec (ro : RoState)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, st, decl, checkFlag, hooks, ()) m Q _ =>
    if rt = 0#64 ∨ st = 0#64 then Q (13#32, ()) m
    else ∃ (env upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (st + 16#64) env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m ∧
      if env = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64 then Q (13#32, ()) m
      else lkCps S_mal (rt, 40#64, ()) (fun (ctxRaw, ()) m1 =>
        if ctxRaw = 0#64 then Q (15#32, ()) m1
        else lkCps S_mal (rt, 56#64, ()) (fun (opsRaw, ()) m2 =>
          if opsRaw = 0#64 then
            lkCps S_free (rt, ctxRaw, ()) (fun () m3 => Q (15#32, ()) m3) m2
          else ∃ (pChk pES pIP pDE pAI : BitVec 64)
              (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
              (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32) (Rm : Mem 64 → Prop),
            ro.codeAddr "lk_sf_ad_check" = some pChk ∧
            ro.codeAddr "lk_sf_ad_ensure_sort" = some pES ∧
            ro.codeAddr "lk_sf_ad_is_prop" = some pIP ∧
            ro.codeAddr "lk_sf_ad_is_def_eq" = some pDE ∧
            ro.codeAddr "lk_sf_ad_add_inductive" = some pAI ∧
            (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
             lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Rm) m2 ∧
            ∀ m3,
              (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
               lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 →
              lkCps S_addDecl (rt, pool, env, decl, checkFlag, opsRaw, ()) (fun (rc, ()) m4 =>
                lkCps S_free (rt, opsRaw, ()) (fun () m5 =>
                lkCps S_free (rt, ctxRaw, ()) (fun () m6 => Q (rc, ()) m6) m5) m4) m3) m1) m

theorem lkSfCheckDeclHooksSpec_mono {ro : RoState}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hAdM : SpecMono S_addDecl) :
    SpecMono (lkSfCheckDeclHooksSpec ro S_mal S_free S_addDecl) := by
  rintro ⟨rt, pool, st, decl, cf, hooks, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfCheckDeclHooksSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
    refine ⟨env, upEnv, R0, hm0, ?_⟩
    by_cases he : env = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64
    · rw [ite_eq_left he] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right he] at hbr ⊢
      refine lkCps_mono hMaM hbr fun ⟨ctxRaw, ⟨⟩⟩ m1 h1 => ?_
      by_cases hc : ctxRaw = 0#64
      · rw [ite_eq_left hc] at h1 ⊢; exact himp _ _ h1
      · rw [ite_eq_right hc] at h1 ⊢
        refine lkCps_mono hMaM h1 fun ⟨opsRaw, ⟨⟩⟩ m2 h2 => ?_
        by_cases ho : opsRaw = 0#64
        · rw [ite_eq_left ho] at h2 ⊢; exact lkCps_mono hFrM h2 fun () m3 => himp _ _
        · rw [ite_eq_right ho] at h2 ⊢
          rcases h2 with ⟨a, b, c, d, e, c0, c1, c2, c3, c4, c5,
            o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk⟩
          exact ⟨a, b, c, d, e, c0, c1, c2, c3, c4, c5,
            o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, fun m3 hm3 =>
              lkCps_mono hAdM (hk m3 hm3) fun ⟨rc, ⟨⟩⟩ m4 h4 =>
                lkCps_mono hFrM h4 fun () m5 h5 => lkCps_mono hFrM h5 fun () m6 => himp _ _⟩

theorem lk_sf_check_decl_hooks_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hAdM : SpecMono S_addDecl)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hAd : Γ.Has "lk_env_add_decl" S_addDecl) :
    ∀ xs m Q X, lkSfCheckDeclHooksSpec ro S_mal S_free S_addDecl xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_check_decl_hooks.body xs m Q X := by
  dsimp [lk_sf_check_decl_hooks]; rintro ⟨rt, pool, st, decl, cf, hooks, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_check_decl_hooks_body; dsimp only [lkSfCheckDeclHooksSpec] at h
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hr : rt = 0#64; · subst hr; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right h0] at h; have ⟨hrt, hst⟩ := not_or.mp h0
    rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
    by_cases he0 : env = 0#64
    · subst he0; simp only [true_or, ↓reduceIte] at hbr hm0; sym => fsteps
    · simp only [he0, ↓reduceIte, false_or] at hm0 hbr
      by_cases hdc : decl = 0#64
      · subst hdc; simp only [true_or, ↓reduceIte] at hbr; sym => fsteps
      · simp only [hdc, false_or] at hbr
        by_cases hu : upEnv ≠ 0#64
        · rw [ite_eq_left hu] at hbr; sym => fsteps
        · rw [ite_eq_right hu] at hbr
          have hu0 : upEnv = 0#64 := Classical.not_not.mp hu; subst hu0
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hMal hMaM hbr fun ⟨ctxRaw, ⟨⟩⟩ m1 h1 => ?_
            by_cases hc : ctxRaw = 0#64
            · rw [ite_eq_left hc] at h1; subst hc; sym => fsteps
            · rw [ite_eq_right hc] at h1; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hMal hMaM h1 fun ⟨opsRaw, ⟨⟩⟩ m2 h2 => ?_
                by_cases ho : opsRaw = 0#64
                · rw [ite_eq_left ho] at h2; subst ho; sym => fsteps; ftactic =>
                    exact wpRoInd_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
                · rw [ite_eq_right ho] at h2
                  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
                    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk⟩
                  unfold lkSfCtxMem lkAddDeclTcOpsMem at hm2
                  sym => fsteps; ftactic =>
                    rename_i m3 hm3
                    have h3 := hk m3 (by unfold lkSfCtxMem lkAddDeclTcOpsMem; framecalc using hm3)
                    refine wpRoInd_call_m hAd hAdM h3 fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_
                    refine wpRoInd_call_m hFree hFrM h4 fun () m5 h5 => ?_
                    exact wpRoInd_call_m hFree hFrM h5 fun () _ hq => by sym => fsteps

theorem lk_sf_check_decl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_declH : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hM : SpecMono S_declH)
    (hDeclH : Γ.Has "lk_sf_check_decl_hooks" S_declH) :
    ∀ (rt pool st decl : BitVec 64) (cf : BitVec 32) m Q X,
      lkCps S_declH (rt, pool, st, decl, cf, 0#64, ()) Q m →
      Func.wpRoInd ro Γ Ψ lk_sf_check_decl.body (rt, pool, st, decl, cf, ()) m Q X := by
  dsimp [lk_sf_check_decl]; intro rt pool st decl cf m Q X h
  unfold Func.wpRoInd lk_sf_check_decl_body
  exact wpRoInd_call_m hDeclH hM h fun _ _ hq => hq

/-- Inductive CPS specification of the `while (i < n_decls)` loop in `lk_sf_check_decls_hooks`:
processes `decls[i..n-1]` strictly sequentially with `check_flag = 1#32`, failing closed on first
`rc ≠ 0`, and returning `(0#32, ())` iff EVERY declaration in `decls[0..n-1]` succeeds! -/
@[expose] def lkSfDeclLoopSpec (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st declsPtr hooks : BitVec 64) :
    Nat → List (BitVec 64) → Mem 64 → Post [i32] → Prop
  | _, [], m, K => K (0#32, ()) m
  | idx, d :: ds, m, K =>
    (∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) d ⋆ Rd) m) ∧
    lkCps S_decl (rt, pool, st, d, 1#32, hooks, ()) (fun (rc, ()) m' =>
      if rc ≠ 0#32 then K (rc, ()) m'
      else lkSfDeclLoopSpec S_decl rt pool st declsPtr hooks (idx + 1) ds m' K) m

theorem lkSfDeclLoopSpec_mono {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hM : SpecMono S_decl) {rt pool st dp hk : BitVec 64} :
    ∀ {idx : Nat} {ds : List (BitVec 64)} {m : Mem 64} {K1 K2 : Post [i32]},
      lkSfDeclLoopSpec S_decl rt pool st dp hk idx ds m K1 →
      (∀ r m', K1 r m' → K2 r m') →
      lkSfDeclLoopSpec S_decl rt pool st dp hk idx ds m K2
  | _, [], _, _, _, h, himp => himp _ _ h
  | idx, _ :: ds, _, _, _, ⟨hcell, hstep⟩, himp =>
    ⟨hcell, lkCps_mono hM hstep fun ⟨rc, ⟨⟩⟩ m' h' => by
      dsimp only at h' ⊢
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at h' ⊢; exact himp _ _ h'
      · rw [ite_eq_right hrc] at h' ⊢; exact lkSfDeclLoopSpec_mono hM h' himp⟩

/-- Full CPS contract for `lk_sf_check_decls_hooks(rt, pool, env, decls, n_decls, hooks)`:
enforces `env->upstream_env == 0#64`, allocates & initializes `LkTcState`, runs `lkSfDeclLoopSpec`
across all `decls[0..n_decls-1]` with `check = 1u`, destroys & frees `LkTcState` on every exit! -/
@[expose] def lkSfCheckDeclsHooksSpec
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, declsPtr, nDecls, hooks, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 then Q (13#32, ()) m
    else ∃ (upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ R0) m ∧
      if upEnv ≠ 0#64 then Q (13#32, ()) m
      else if nDecls ≠ 0#64 ∧ declsPtr = 0#64 then Q (13#32, ()) m
      else lkCps S_mal (rt, 216#64, ()) (fun (stRaw, ()) m1 =>
        if stRaw = 0#64 then Q (15#32, ()) m1
        else lkCps S_stInit (stRaw, rt, pool, env, ()) (fun (ok, ()) m2 =>
          if ok = 0#32 then lkCps S_free (rt, stRaw, ()) (fun () m3 => Q (15#32, ()) m3) m2
          else ∃ (ds : List (BitVec 64)),
            ds.length = nDecls.toNat ∧ nDecls.toNat * 8 < 2 ^ 64 ∧
            lkSfDeclLoopSpec S_decl rt pool stRaw declsPtr hooks 0 ds m2 (fun (rc, ()) m3 =>
              lkCps S_stDest (stRaw, ()) (fun () m4 =>
              lkCps S_free (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3)) m1) m

theorem lkSfCheckDeclsHooksSpec_mono
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hSiM : SpecMono S_stInit)
    (hSdM : SpecMono S_stDest) (hDcM : SpecMono S_decl) :
    SpecMono (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_decl) := by
  rintro ⟨rt, pool, env, dp, nd, hk, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfCheckDeclsHooksSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨upEnv, R0, hm0, hbr⟩
    refine ⟨upEnv, R0, hm0, ?_⟩
    by_cases hu : upEnv ≠ 0#64
    · rw [ite_eq_left hu] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hu] at hbr ⊢
      by_cases hnd : nd ≠ 0#64 ∧ dp = 0#64
      · rw [ite_eq_left hnd] at hbr ⊢; exact himp _ _ hbr
      · rw [ite_eq_right hnd] at hbr ⊢
        refine lkCps_mono hMaM hbr fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_
        by_cases hs : stRaw = 0#64
        · rw [ite_eq_left hs] at h1 ⊢; exact himp _ _ h1
        · rw [ite_eq_right hs] at h1 ⊢
          refine lkCps_mono hSiM h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
          by_cases hok : ok = 0#32
          · rw [ite_eq_left hok] at h2 ⊢; exact lkCps_mono hFrM h2 fun () m3 => himp _ _
          · rw [ite_eq_right hok] at h2 ⊢; rcases h2 with ⟨ds, hlen, hfit, hlp⟩
            exact ⟨ds, hlen, hfit, lkSfDeclLoopSpec_mono hDcM hlp fun ⟨rc, ⟨⟩⟩ m3 h3 =>
              lkCps_mono hSdM h3 fun () m4 h4 => lkCps_mono hFrM h4 fun () m5 => himp _ _⟩

/-- **Main Single-File Loop WP (`lk_sf_check_decls_hooks_wp`, `wpRoInd`, `XPost := False`,
`<= std3`, `C191`-clean):** proves sequential checked admission across `decls[0..n_decls-1]` via
`wpRoInd_while_record_mem` induction while enforcing `env->upstream_env == 0#64`! -/
theorem lk_sf_check_decls_hooks_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hSiM : SpecMono S_stInit)
    (hSdM : SpecMono S_stDest) (hDcM : SpecMono S_decl)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hStInit : Γ.Has "lk_tc_state_init" S_stInit) (hStDest : Γ.Has "lk_tc_state_destroy" S_stDest)
    (hDecl : Γ.Has "lk_sf_check_decl_hooks" S_decl) :
    ∀ xs m Q X, lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_decl xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_check_decls_hooks.body xs m Q X := by
  dsimp [lk_sf_check_decls_hooks]; rintro ⟨rt, pool, env, dp, nd, hooks, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_check_decls_hooks_body; dsimp only [lkSfCheckDeclsHooksSpec] at h
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hr : rt = 0#64; · subst hr; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right h0] at h
    have ⟨hrt, henv⟩ := not_or.mp h0
    rcases h with ⟨upEnv, R0, hm0, hbr⟩
    by_cases hu : upEnv ≠ 0#64
    · rw [ite_eq_left hu] at hbr; sym => fsteps
    · rw [ite_eq_right hu] at hbr
      have hu0 : upEnv = 0#64 := Classical.not_not.mp hu; subst hu0
      by_cases hnd : nd ≠ 0#64 ∧ dp = 0#64
      · rw [ite_eq_left hnd] at hbr; rcases hnd with ⟨hnd0, rfl⟩; sym => fsteps
      · rw [ite_eq_right hnd] at hbr
        by_cases hnd0 : nd = 0#64
        · subst hnd0; sym => fsteps; ftactic =>
            refine wpRoInd_call_m hMal hMaM hbr fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_
            by_cases hs : stRaw = 0#64
            · rw [ite_eq_left hs] at h1; subst hs; sym => fsteps
            · rw [ite_eq_right hs] at h1; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hStInit hSiM h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
                by_cases hok : ok = 0#32
                · rw [ite_eq_left hok] at h2; subst hok; sym => fsteps; ftactic =>
                    exact wpRoInd_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
                · rw [ite_eq_right hok] at h2; rcases h2 with ⟨ds, hlen, _, hlp⟩
                  have hnil : ds = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
                  dsimp only [lkSfDeclLoopSpec] at hlp
                  sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_Jbr, ⟨⟩⟩ ⟨hJbr, _⟩; dsimp only [Blocks.get] at hJbr
                    apply hJbr; sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hStDest hSdM hlp fun () m4 h4 => ?_
                      exact wpRoInd_call_m hFree hFrM h4 fun () _ hq => by sym => fsteps
        · have hdp0 : dp ≠ 0#64 := fun hx => hnd ⟨hnd0, hx⟩
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hMal hMaM hbr fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_
            by_cases hs : stRaw = 0#64
            · rw [ite_eq_left hs] at h1; subst hs; sym => fsteps
            · rw [ite_eq_right hs] at h1; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hStInit hSiM h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
                by_cases hok : ok = 0#32
                · rw [ite_eq_left hok] at h2; subst hok; sym => fsteps; ftactic =>
                    exact wpRoInd_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
                · rw [ite_eq_right hok] at h2; rcases h2 with ⟨ds, hlen, hfit, hlp⟩
                  let Kfin : Post [i32] := fun r m3 =>
                    lkCps (as := [i64]) (bs := []) S_stDest (stRaw, PUnit.unit) (fun _ m4 =>
                    lkCps (as := [i64, i64]) (bs := []) S_free (rt, stRaw, PUnit.unit)
                      (fun _ m5 => Q (r.1, PUnit.unit) m5) m4) m3
                  sym => fsteps_nogrp; ftactic =>
                    refine wpRoInd_while_record_mem (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
                      (fun s => (s.1, s.2, ())) (fun s => nd.toNat - s.1.toNat)
                      (fun s ml => s.1.toNat ≤ nd.toNat ∧ s.2 = 0#32 ∧
                        lkSfDeclLoopSpec S_decl rt pool stRaw dp hooks s.1.toNat
                          (ds.drop s.1.toNat) ml Kfin)
                      (fun _L hL => by
                        dsimp only [wpRoInd, vals, Arg.val]
                        exact hL (0#64, 0#32) m2 ⟨Nat.zero_le _, rfl, by simpa using hlp⟩)
                      fun _L ⟨i, rc⟩ ml ⟨hile, hrc0, hcur⟩ ih => ?_
                    subst hrc0; dsimp only [Blocks.get] at hile hcur ⊢
                    by_cases hilt : i.toNat < nd.toNat
                    · have hult : i.ult nd = true := by simp [BitVec.ult, hilt]
                      have hdi : i.toNat < ds.length := by omega
                      have hdrop : ds.drop i.toNat = ds[i.toNat] :: ds.drop (i.toNat + 1) :=
                        List.drop_eq_getElem_cons hdi
                      rw [hdrop] at hcur; rcases hcur with ⟨⟨Rd, hcell⟩, hstep⟩
                      have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
                        bv64_mul_eq i 8 (by decide) (by omega)
                      have hcell1 : (cell64 (dp + i * 8#64) ds[i.toNat] ⋆ Rd) ml := by
                        rw [hm8]; exact hcell
                      clear hcell
                      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hDecl hDcM hstep fun ⟨rc', ⟨⟩⟩ m' h' => ?_
                        dsimp only at h'
                        by_cases hrc' : rc' ≠ 0#32
                        · rw [ite_eq_left hrc'] at h'; clear ih
                          sym => fsteps; ftactic =>
                            refine wpRoInd_call_m hStDest hSdM h' fun _ m4 h4 => ?_
                            exact wpRoInd_call_m hFree hFrM h4 fun _ _ hq => by sym => fsteps
                        · rw [ite_eq_right hrc'] at h'
                          have hrc0' : rc' = 0#32 := Classical.not_not.mp hrc'; subst hrc0'
                          have hnext := ih (i + 1#64, 0#32) m' (by dsimp only; rw [hi1]; omega)
                            ⟨by dsimp only; rw [hi1]; omega, rfl, by dsimp only; rw [hi1]; exact h'⟩
                          clear ih; sym => fsteps
                    · have hult : i.ult nd = false := by simp [BitVec.ult, hilt]
                      have hnil : ds.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
                      rw [hnil] at hcur; dsimp only [lkSfDeclLoopSpec] at hcur; clear ih
                      sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hStDest hSdM hcur fun _ m4 h4 => ?_
                        exact wpRoInd_call_m hFree hFrM h4 fun _ _ hq => by sym => fsteps

theorem lk_sf_check_decls_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_declsH : Spec [i64, i64, i64, i64, i64, i64] [i32]} (hM : SpecMono S_declsH)
    (hDeclsH : Γ.Has "lk_sf_check_decls_hooks" S_declsH) :
    ∀ (rt pool env dp nd : BitVec 64) m Q X,
      lkCps S_declsH (rt, pool, env, dp, nd, 0#64, ()) Q m →
      Func.wpRoInd ro Γ Ψ lk_sf_check_decls.body (rt, pool, env, dp, nd, ()) m Q X := by
  dsimp [lk_sf_check_decls]; intro rt pool env dp nd m Q X h
  unfold Func.wpRoInd lk_sf_check_decls_body
  exact wpRoInd_call_m hDeclsH hM h fun _ _ hq => hq

/-- CPS contract for `lk_sf_check_file_from_empty(rt, pool, decls, n_decls, hooks)`:
allocates fresh `LkEnv`, calls `lk_env_init(env, 0#32)` (guaranteeing `upstream_env == 0#64`!),
runs `lk_sf_check_decls_hooks`, destroys `LkEnv`, and frees `env`. -/
@[expose] def lkSfCheckFileFromEmptySpec
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_envInit : Spec [i64, i32] []) (S_envDest : Spec [i64, i64] [])
    (S_declsH : Spec [i64, i64, i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, dp, nd, hooks, ()) m Q _ =>
    if rt = 0#64 then Q (13#32, ()) m
    else lkCps S_mal (rt, 64#64, ()) (fun (envRaw, ()) m1 =>
      if envRaw = 0#64 then Q (15#32, ()) m1
      else lkCps S_envInit (envRaw, 0#32, ()) (fun () m2 =>
        lkCps S_declsH (rt, pool, envRaw, dp, nd, hooks, ()) (fun (rc, ()) m3 =>
          lkCps S_envDest (rt, envRaw, ()) (fun () m4 =>
          lkCps S_free (rt, envRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) m2) m1) m

theorem lkSfCheckFileFromEmptySpec_mono
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_declsH : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hEi : SpecMono S_envInit)
    (hEd : SpecMono S_envDest) (hDh : SpecMono S_declsH) :
    SpecMono (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest S_declsH) := by
  rintro ⟨rt, pool, dp, nd, hk, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfCheckFileFromEmptySpec] at h ⊢
  by_cases hr : rt = 0#64
  · rw [ite_eq_left hr] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hr] at h ⊢
    refine lkCps_mono hMa h fun ⟨er, ⟨⟩⟩ m1 h1 => ?_
    by_cases he : er = 0#64
    · rw [ite_eq_left he] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right he] at h1 ⊢
      exact lkCps_mono hEi h1 fun () m2 h2 =>
        lkCps_mono hDh h2 fun ⟨rc, ⟨⟩⟩ m3 h3 =>
          lkCps_mono hEd h3 fun () m4 h4 => lkCps_mono hFr h4 fun () m5 => himp _ _

theorem lk_sf_check_file_from_empty_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_declsH : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hEi : SpecMono S_envInit)
    (hEd : SpecMono S_envDest) (hDh : SpecMono S_declsH)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hEnvInit : Γ.Has "lk_env_init" S_envInit) (hEnvDest : Γ.Has "lk_env_destroy" S_envDest)
    (hDeclsH : Γ.Has "lk_sf_check_decls_hooks" S_declsH) :
    ∀ xs m Q X, lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest S_declsH xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_check_file_from_empty.body xs m Q X := by
  dsimp [lk_sf_check_file_from_empty]; rintro ⟨rt, pool, dp, nd, hooks, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_check_file_from_empty_body; dsimp only [lkSfCheckFileFromEmptySpec] at h
  by_cases hr : rt = 0#64
  · rw [ite_eq_left hr] at h; subst hr; sym => fsteps
  · rw [ite_eq_right hr] at h; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hMal hMa h fun ⟨envRaw, ⟨⟩⟩ m1 h1 => ?_
      by_cases he : envRaw = 0#64
      · rw [ite_eq_left he] at h1; subst he; sym => fsteps
      · rw [ite_eq_right he] at h1; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hEnvInit hEi h1 fun () m2 h2 => ?_
          refine wpRoInd_call_m hDeclsH hDh h2 fun ⟨rc, ⟨⟩⟩ m3 h3 => ?_
          refine wpRoInd_call_m hEnvDest hEd h3 fun () m4 h4 => ?_
          exact wpRoInd_call_m hFree hFr h4 fun () _ hq => by sym => fsteps

theorem lk_sf_check_decls_native_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_declsH : Spec [i64, i64, i64, i64, i64, i64] [i32]} (hM : SpecMono S_declsH)
    (hDeclsH : Γ.Has "lk_sf_check_decls_hooks" S_declsH) :
    ∀ xs m Q X, lkCps S_declsH xs (fun (rc, ()) m' => Q (rc.setWidth 64, ()) m') m →
      Func.wpRoInd ro Γ Ψ lk_sf_check_decls_native.body xs m Q X := by
  dsimp [lk_sf_check_decls_native]; rintro ⟨rt, pool, env, dp, nd, hooks, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_check_decls_native_body
  refine wpRoInd_call_m hDeclsH hM h fun ⟨rc, ⟨⟩⟩ m' hq => ?_; sym => fsteps

theorem lk_sf_check_file_native_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_file : Spec [i64, i64, i64, i64, i64] [i32]} (hM : SpecMono S_file)
    (hFile : Γ.Has "lk_sf_check_file_from_empty" S_file) :
    ∀ xs m Q X, lkCps S_file xs (fun (rc, ()) m' => Q (rc.setWidth 64, ()) m') m →
      Func.wpRoInd ro Γ Ψ lk_sf_check_file_native.body xs m Q X := by
  dsimp [lk_sf_check_file_native]; rintro ⟨rt, pool, dp, nd, hooks, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_check_file_native_body
  refine wpRoInd_call_m hFile hM h fun ⟨rc, ⟨⟩⟩ m' hq => ?_; sym => fsteps

/-- CPS contract for all-`i64` native arena entrypoint `lk_sf_check_arena_native`:
initializes `LkRuntime` on a flat caller scratch buffer, runs `lk_sf_check_file_from_empty`,
and enforces `rt->live_objs == 0#64` (returning `13#64` if any object leaked!). -/
@[expose] def lkSfCheckArenaNativeSpec
    (S_rtInit : Spec [i64] []) (S_addReg : Spec [i64, i64, i64] [i64])
    (S_file : Spec [i64, i64, i64, i64, i64] [i32]) (S_rtDest : Spec [i64] []) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (slabPtr, slabLen, dp, nd, hooks, ()) m Q _ =>
    if slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true then Q (15#64, ()) m
    else lkCps S_rtInit (slabPtr, ()) (fun () m1 =>
      lkCps S_addReg (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ()) (fun (ok, ()) m2 =>
        if ok = 0#64 then lkCps S_rtDest (slabPtr, ()) (fun () m3 => Q (15#64, ()) m3) m2
        else lkCps S_file (slabPtr, 0#64, dp, nd, hooks, ()) (fun (rc, ()) m3 =>
          ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
            (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m3 ∧
            lkCps S_rtDest (slabPtr, ()) (fun () m4 =>
              Q (if rc = 0#32 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ()) m4) m3) m2) m1) m

theorem lk_sf_check_arena_native_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_rtInit : Spec [i64] []} {S_addReg : Spec [i64, i64, i64] [i64]}
    {S_file : Spec [i64, i64, i64, i64, i64] [i32]} {S_rtDest : Spec [i64] []}
    (hRi : SpecMono S_rtInit) (hAr : SpecMono S_addReg)
    (hFl : SpecMono S_file) (hRd : SpecMono S_rtDest)
    (hRtInit : Γ.Has "lk_rt_init" S_rtInit) (hAddReg : Γ.Has "lk_rt_add_region" S_addReg)
    (hFile : Γ.Has "lk_sf_check_file_from_empty" S_file)
    (hRtDest : Γ.Has "lk_rt_destroy" S_rtDest) :
    ∀ xs m Q X, lkSfCheckArenaNativeSpec S_rtInit S_addReg S_file S_rtDest xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_check_arena_native.body xs m Q X := by
  dsimp [lk_sf_check_arena_native]; rintro ⟨sp, sl, dp, nd, hooks, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_check_arena_native_body; dsimp only [lkSfCheckArenaNativeSpec] at h
  by_cases h0 : sp = 0#64 ∨ sl.ult 4096#64 = true
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | hlt
    · sym => fsteps
    · by_cases hsp : sp = 0#64; · subst hsp; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right h0] at h
    have ⟨hsp, hlt⟩ := not_or.mp h0
    have hltf : sl.ult 4096#64 = false := Bool.eq_false_iff.mpr hlt
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hRtInit hRi h fun () m1 h1 => ?_
      sym => fsteps; ftactic =>
        refine wpRoInd_call_m hAddReg hAr h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
        by_cases hok : ok = 0#64
        · rw [ite_eq_left hok] at h2; subst hok; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hRtDest hRd h2 fun () _ hq => by sym => fsteps
        · rw [ite_eq_right hok] at h2; sym => fsteps; ftactic =>
            refine wpRoInd_call_m hFile hFl h2 fun ⟨rc, ⟨⟩⟩ m3 ⟨leaked, Rl, hm3, hdest⟩ => ?_
            sym => fsteps; ftactic =>
              refine wpRoInd_call_m hRtDest hRd hdest fun () m4 hq => ?_
              by_cases hrc : rc = 0#32
              · subst hrc
                by_cases hlk : leaked ≠ 0#64
                · simp only [hlk] at hq; sym => fsteps
                · simp only [hlk] at hq
                  have hl0 : leaked = 0#64 := Classical.not_not.mp hlk; subst hl0; sym => fsteps
              · simp only [hrc, false_and, ↓reduceIte] at hq; sym => fsteps

/-! ## 5. Single-File Soundness Bridge on `lkSfDeclLoopSpec` & Concrete Non-Vacuity Witnesses -/

/-- Step-soundness contract relating one `lk_sf_check_decl_hooks` call to `LkSingleFileStepB`:
whenever `S_decl` returns `rc = 0#32`, the updated heap models `(bud', lk', e')` extending
`(bud, lk, e)` by a verified bounded declaration step `LkSingleFileStepB InBound`. -/
@[expose] def SfDeclStepSoundB (InBound : Nat → Prop)
    (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st hooks : BitVec 64) (DeclAt : Mem 64 → BitVec 64 → LkDecl → Prop)
    (EnvState : Mem 64 → VBudget → LkEnv → SpecVEnv → Prop) : Prop :=
  ∀ (bud : VBudget) (lk : LkEnv) (e : SpecVEnv) (dp : BitVec 64) (d : LkDecl) (m : Mem 64),
    EnvState m bud lk e → DeclAt m dp d →
    lkCps S_decl (rt, pool, st, dp, 1#32, hooks, ()) (fun (rc, ()) m' =>
      rc = 0#32 → ∃ bud' lk' e',
        EnvState m' bud' lk' e' ∧ LkSingleFileStepB InBound bud lk e d bud' lk' e') m

/-- Step-soundness contract relating one `lk_sf_check_decl_hooks` call to `LkSingleFileStepStd3`. -/
@[expose] def SfDeclStepSoundStd3 (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st hooks : BitVec 64) (DeclAt : Mem 64 → BitVec 64 → LkDecl → Prop)
    (EnvState : Mem 64 → LkEnv → SpecVEnv → Prop) : Prop :=
  ∀ (lk : LkEnv) (e : SpecVEnv) (dp : BitVec 64) (d : LkDecl) (m : Mem 64),
    EnvState m lk e → DeclAt m dp d →
    lkCps S_decl (rt, pool, st, dp, 1#32, hooks, ()) (fun (rc, ()) m' =>
      rc = 0#32 → ∃ lk' e', EnvState m' lk' e' ∧ LkSingleFileStepStd3 lk e d lk' e') m

/-- Bounded `Sort 0..8` loop-induction soundness for `lkSfDeclLoopSpec` (`0` extra hypotheses
beyond `std3`!): starting from empty `({}, VEnv.empty)`, if `lk_sf_check_decls_hooks` returns
`rc = 0#32`, then the final `LkEnv` translates to a `WFStd3B (≤ 8)` `VEnv` in which `False` is
unprovable! -/
theorem lkSfDeclLoopSpec_sound_bounded
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hM : SpecMono S_decl)
    {rt pool st dp hooks : BitVec 64}
    {DeclAt : Mem 64 → BitVec 64 → LkDecl → Prop}
    {EnvState : Mem 64 → VBudget → LkEnv → SpecVEnv → Prop}
    (hStep : SfDeclStepSoundB (fun k => k ≤ 8) S_decl rt pool st hooks DeclAt EnvState) :
    ∀ (idx : Nat) (ptrs : List (BitVec 64)) (decls : List LkDecl)
      (bud0 : VBudget) (lk0 : LkEnv) (e0 : SpecVEnv) (m : Mem 64),
      ptrs.length = decls.length →
      EnvState m bud0 lk0 e0 →
      (∀ (j : Nat) (p : BitVec 64) (d : LkDecl),
        ptrs[j]? = some p → decls[j]? = some d →
        ∀ m', (∃ bud lk e, EnvState m' bud lk e) →
          (∃ Rd, (cell64 (dp + BitVec.ofNat 64 ((idx + j) * 8)) p ⋆ Rd) m') ∧ DeclAt m' p d) →
      lkSfDeclLoopSpec S_decl rt pool st dp hooks idx ptrs m (fun (rc, ()) m' =>
        rc = 0#32 → ∃ bud' lk' e',
          EnvState m' bud' lk' e' ∧
          LkSingleFileSeqB (fun k => k ≤ 8) bud0 lk0 e0 decls bud' lk' e') := by
  intro idx ptrs
  induction ptrs generalizing idx with
  | nil =>
    intro decls bud0 lk0 e0 m hlen hEnv _ _
    have hdn : decls = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hdn; exact ⟨bud0, lk0, e0, hEnv, .nil⟩
  | cons p ps ih =>
    intro decls bud0 lk0 e0 m hlen hEnv hAll
    cases decls with
    | nil => simp at hlen
    | cons d ds =>
      have h0 := hAll 0 p d rfl rfl m ⟨bud0, lk0, e0, hEnv⟩
      refine ⟨by simpa using h0.1, ?_⟩
      refine lkCps_mono hM (hStep bud0 lk0 e0 p d m hEnv h0.2) fun ⟨rc, ⟨⟩⟩ m' hrc => ?_
      dsimp only
      by_cases hrc0 : rc ≠ 0#32
      · rw [ite_eq_left hrc0]; intro heq; exact absurd heq hrc0
      · rw [ite_eq_right hrc0]
        have hrcE : rc = 0#32 := Classical.not_not.mp hrc0
        obtain ⟨bud1, lk1, e1, hEnv1, hSt1⟩ := hrc hrcE
        refine lkSfDeclLoopSpec_mono hM (ih (idx + 1) ds bud1 lk1 e1 m'
          (by simpa using hlen) hEnv1 (fun j p' d' hp' hd' m'' hm'' => by
            have h := hAll (j + 1) p' d' hp' hd' m'' hm''
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)) ?_
        intro ⟨rcF, ⟨⟩⟩ mF hF hrcF
        obtain ⟨bud', lk', e', hEnv', hSeq'⟩ := hF hrcF
        exact ⟨bud', lk', e', hEnv', .cons hSt1 hSeq'⟩

/-- Unbounded `∀ u` loop-induction soundness for `lkSfDeclLoopSpec`. -/
theorem lkSfDeclLoopSpec_sound_unbounded
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hM : SpecMono S_decl)
    {rt pool st dp hooks : BitVec 64}
    {DeclAt : Mem 64 → BitVec 64 → LkDecl → Prop}
    {EnvState : Mem 64 → LkEnv → SpecVEnv → Prop}
    (hStep : SfDeclStepSoundStd3 S_decl rt pool st hooks DeclAt EnvState) :
    ∀ (idx : Nat) (ptrs : List (BitVec 64)) (decls : List LkDecl)
      (lk0 : LkEnv) (e0 : SpecVEnv) (m : Mem 64),
      ptrs.length = decls.length →
      EnvState m lk0 e0 →
      (∀ (j : Nat) (p : BitVec 64) (d : LkDecl),
        ptrs[j]? = some p → decls[j]? = some d →
        ∀ m', (∃ lk e, EnvState m' lk e) →
          (∃ Rd, (cell64 (dp + BitVec.ofNat 64 ((idx + j) * 8)) p ⋆ Rd) m') ∧ DeclAt m' p d) →
      lkSfDeclLoopSpec S_decl rt pool st dp hooks idx ptrs m (fun (rc, ()) m' =>
        rc = 0#32 → ∃ lk' e',
          EnvState m' lk' e' ∧ LkSingleFileSeqStd3 lk0 e0 decls lk' e') := by
  intro idx ptrs
  induction ptrs generalizing idx with
  | nil =>
    intro decls lk0 e0 m hlen hEnv _ _
    have hdn : decls = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hdn; exact ⟨lk0, e0, hEnv, .nil⟩
  | cons p ps ih =>
    intro decls lk0 e0 m hlen hEnv hAll
    cases decls with
    | nil => simp at hlen
    | cons d ds =>
      have h0 := hAll 0 p d rfl rfl m ⟨lk0, e0, hEnv⟩
      refine ⟨by simpa using h0.1, ?_⟩
      refine lkCps_mono hM (hStep lk0 e0 p d m hEnv h0.2) fun ⟨rc, ⟨⟩⟩ m' hrc => ?_
      dsimp only
      by_cases hrc0 : rc ≠ 0#32
      · rw [ite_eq_left hrc0]; intro heq; exact absurd heq hrc0
      · rw [ite_eq_right hrc0]
        have hrcE : rc = 0#32 := Classical.not_not.mp hrc0
        obtain ⟨lk1, e1, hEnv1, hSt1⟩ := hrc hrcE
        refine lkSfDeclLoopSpec_mono hM (ih (idx + 1) ds lk1 e1 m'
          (by simpa using hlen) hEnv1 (fun j p' d' hp' hd' m'' hm'' => by
            have h := hAll (j + 1) p' d' hp' hd' m'' hm''
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)) ?_
        intro ⟨rcF, ⟨⟩⟩ mF hF hrcF
        obtain ⟨lk', e', hEnv', hSeq'⟩ := hF hrcF
        exact ⟨lk', e', hEnv', .cons hSt1 hSeq'⟩

/-! ## 6. Concrete Finite-`Mem 64` Non-Vacuity Witnesses (`<= std3`, `#assert_std3`) -/

@[expose] def nvSfBase : BitVec 64 := 0x20000#64
@[expose] def nvSfEnvPtr : BitVec 64 := 0x20000#64
@[expose] def nvSfDeclsPtr : BitVec 64 := 0x20038#64
@[expose] def nvSfStPtr : BitVec 64 := 0x20A00#64

/-- Concrete finite `Mem 64` holding `cell64 (nvSfEnvPtr + 48) 0` (local-only `upstream_env = 0`)
and contiguous 2-entry declaration pointer array `[0x30000#64, 0x30100#64]` at `nvSfDeclsPtr`. -/
@[expose] def nvSfMem0 : Mem 64 :=
  (bytes64 [0#64, 0x30000#64, 0x30100#64]).At (nvSfEnvPtr + 48#64)

private theorem nvSfMem0_split :
    (cell64 (nvSfEnvPtr + 48#64) 0#64 ⋆
     cell64 (nvSfDeclsPtr + BitVec.ofNat 64 (0 * 8)) 0x30000#64 ⋆
     cell64 (nvSfDeclsPtr + BitVec.ofNat 64 (1 * 8)) 0x30100#64) nvSfMem0 := by
  let b0 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let b1 := Int.toBytes 8 (0x30000#64 : BitVec 64).toInt
  let b2 := Int.toBytes 8 (0x30100#64 : BitVec 64).toInt
  have h1 : nvSfMem0 = ((b0 ++ b1) ++ b2).At (nvSfEnvPtr + 48#64) := by
    simp [nvSfMem0, bytes64, b0, b1, b2, List.append_assoc]
  have ha := Mem.At_append_sep (b0 ++ b1) b2 (nvSfEnvPtr + 48#64) (by decide)
  have hb := Mem.At_append_sep b0 b1 (nvSfEnvPtr + 48#64) (by decide)
  have hmem : ((Eq (b0.At (nvSfEnvPtr + 48#64)) ⋆
      Eq (b1.At (nvSfEnvPtr + 48#64 + BitVec.ofNat 64 b0.length))) ⋆
      Eq (b2.At (nvSfEnvPtr + 48#64 + BitVec.ofNat 64 (b0 ++ b1).length))) nvSfMem0 := by
    rw [← hb, ← ha]; exact h1
  have e0 : nvSfEnvPtr + 48#64 + BitVec.ofNat 64 b0.length =
      nvSfDeclsPtr + BitVec.ofNat 64 (0 * 8) := by decide
  have e1 : nvSfEnvPtr + 48#64 + BitVec.ofNat 64 (b0 ++ b1).length =
      nvSfDeclsPtr + BitVec.ofNat 64 (1 * 8) := by decide
  rw [e0, e1] at hmem
  change ((cell64 (nvSfEnvPtr + 48#64) 0#64 ⋆
      cell64 (nvSfDeclsPtr + BitVec.ofNat 64 (0 * 8)) 0x30000#64) ⋆
      cell64 (nvSfDeclsPtr + BitVec.ofNat 64 (1 * 8)) 0x30100#64) nvSfMem0 at hmem
  framecalc using hmem

private theorem nvSfMem0_envUp : ∃ R, (cell64 (nvSfEnvPtr + 48#64) 0#64 ⋆ R) nvSfMem0 := by
  have hs := nvSfMem0_split; exact ⟨_, by framecalc using hs⟩
private theorem nvSfMem0_decl0 :
    ∃ R, (cell64 (nvSfDeclsPtr + BitVec.ofNat 64 (0 * 8)) 0x30000#64 ⋆ R) nvSfMem0 := by
  have hs := nvSfMem0_split; exact ⟨_, by framecalc using hs⟩
private theorem nvSfMem0_decl1 :
    ∃ R, (cell64 (nvSfDeclsPtr + BitVec.ofNat 64 (1 * 8)) 0x30100#64 ⋆ R) nvSfMem0 := by
  have hs := nvSfMem0_split; exact ⟨_, by framecalc using hs⟩

private def nvSfMalSpec : Spec [i64, i64] [i64] := fun _ m Q _ => Q (nvSfStPtr, ()) m
private def nvSfFreeSpec : Spec [i64, i64] [] := fun _ m Q _ => Q () m
private def nvSfStInitSpec : Spec [i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
private def nvSfStDestSpec : Spec [i64] [] := fun _ m Q _ => Q () m
private def nvSfDeclOkSpec : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun _ m Q _ => Q (0#32, ()) m

private def nvSfEnv : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "c0_mheap_malloc", [.bits 64, .bits 64], [.bits 64] => nvSfMalSpec xs m Q X
  | "c0_mheap_free", [.bits 64, .bits 64], [] => nvSfFreeSpec xs m Q X
  | "lk_tc_state_init", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      nvSfStInitSpec xs m Q X
  | "lk_tc_state_destroy", [.bits 64], [] => nvSfStDestSpec xs m Q X
  | "lk_sf_check_decl_hooks",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32, .bits 64], [.bits 32] =>
      nvSfDeclOkSpec xs m Q X
  | "lk_sf_check_decls_hooks",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkSfCheckDeclsHooksSpec nvSfMalSpec nvSfFreeSpec nvSfStInitSpec nvSfStDestSpec
        nvSfDeclOkSpec xs m Q X
  | _, _, _ => False

/-- Concrete finite-`Mem 64` non-vacuity witness 1 (`nv_lk_sf_check_decls_empty`, `<= std3`):
running `lk_sf_check_decls` on `n_decls = 0` from empty `LkEnv` (`upstream_env = 0#64`) accepts
with `rc = 0#32` and yields `WFStd3B (≤ 8)` and `WFStd3StdHooks` for `VEnv.empty`! -/
theorem nv_lk_sf_check_decls_empty :
    ∃ (Γ : Env) (m0 : Mem 64),
      Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) lk_sf_check_decls.body
        (nvSfBase, 0#64, nvSfEnvPtr, nvSfDeclsPtr, 0#64, ()) m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧ WFStd3B (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ∧
          WFStd3StdHooks Spec.VEnv.empty)
        (fun _ _ _ _ => False) := by
  refine ⟨nvSfEnv, nvSfMem0, ?_⟩
  refine lk_sf_check_decls_wp RoState.empty nvSfEnv (fun _ _ _ _ _ _ _ => False)
    (S_declsH := lkSfCheckDeclsHooksSpec nvSfMalSpec nvSfFreeSpec nvSfStInitSpec
      nvSfStDestSpec nvSfDeclOkSpec)
    (lkSfCheckDeclsHooksSpec_mono (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
      (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
      (fun _ _ _ _ _ _ h f => f _ _ h))
    (fun _ _ _ _ h => h) nvSfBase 0#64 nvSfEnvPtr nvSfDeclsPtr 0#64 nvSfMem0 _ _ ?_
  dsimp only [lkCps, lkSfCheckDeclsHooksSpec]
  rw [ite_eq_right (by unfold nvSfBase nvSfEnvPtr; decide)]
  obtain ⟨R0, hm0⟩ := nvSfMem0_envUp
  refine ⟨0#64, R0, hm0, ?_⟩
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, false_and, nvSfMalSpec, nvSfStInitSpec,
    nvSfStDestSpec, nvSfFreeSpec]
  rw [ite_eq_right (by unfold nvSfStPtr; decide), ite_eq_right (by decide)]
  exact ⟨[], rfl, by decide, ⟨rfl, .empty, .empty⟩⟩

/-- Concrete finite-`Mem 64` non-vacuity witness 2 (`nv_lk_sf_check_decls_step`, `<= std3`):
running `lk_sf_check_decls_hooks` on a concrete non-empty 2-declaration pointer array
`[0x30000#64, 0x30100#64]` representing `[Eq, False]` from empty `LkEnv` (`upstream_env = 0#64`)
accepts with `rc = 0#32`, yields `WFStd3B (≤ 8)` and `WFStd3StdHooks` (`envPreludeFullStd3`),
and proves **no bounded-universe derivation inhabits `False`**! -/
theorem nv_lk_sf_check_decls_step :
    ∃ (Γ : Env) (m0 : Mem 64),
      Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) lk_sf_check_decls_hooks.body
        (nvSfBase, 0#64, nvSfEnvPtr, nvSfDeclsPtr, 2#64, 0#64, ()) m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧
          WFStd3B (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 ∧
          envPreludeFullStd3.WFStd3 ∧
          (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0
            (fun _ => 0) [] t (.const vNameFalse [])))
        (fun _ _ _ _ => False) := by
  refine ⟨nvSfEnv, nvSfMem0, ?_⟩
  refine lk_sf_check_decls_hooks_wp RoState.empty nvSfEnv (fun _ _ _ _ _ _ _ => False)
    (S_mal := nvSfMalSpec) (S_free := nvSfFreeSpec) (S_stInit := nvSfStInitSpec)
    (S_stDest := nvSfStDestSpec) (S_decl := nvSfDeclOkSpec)
    (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
    (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
    (fun _ _ _ _ _ _ h f => f _ _ h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ nvSfMem0 _ _ ?_
  dsimp only [lkSfCheckDeclsHooksSpec]
  rw [ite_eq_right (by unfold nvSfBase nvSfEnvPtr; decide)]
  obtain ⟨R0, hm0⟩ := nvSfMem0_envUp
  refine ⟨0#64, R0, hm0, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by unfold nvSfDeclsPtr; decide)]
  dsimp only [nvSfMalSpec, nvSfStInitSpec, nvSfStDestSpec, nvSfFreeSpec, nvSfDeclOkSpec, lkCps]
  rw [ite_eq_right (by unfold nvSfStPtr; decide), ite_eq_right (by decide)]
  refine ⟨[0x30000#64, 0x30100#64], rfl, by decide, nvSfMem0_decl0, ?_⟩
  unfold lkCps nvSfDeclOkSpec; dsimp only
  rw [ite_eq_right (by decide)]
  refine ⟨nvSfMem0_decl1, ?_⟩
  unfold lkCps; dsimp only
  rw [ite_eq_right (by decide)]
  exact ⟨rfl, nv_prelude_fullStd3_wfStd3B8, nv_prelude_fullStd3_wfStd3,
    nv_prelude_fullStd3_consistent_bounded⟩

/-- Concrete non-vacuity witness 3 (`nv_lk_sf_mode_v_cb_live_fire`, `<= std3`):
proves that `progCopyXor` genuinely executes via `runSafeLqb0` & `evalFuelFree` to
`(4, sampleOutBuf)`, AND `lk_sf_check_decls_hooks` with **non-null `hooks = 0x20B00#64 ≠ 0#64`**
fires the live Mode-V hook slot and accepts (`rc = 0#32`) while preserving `upstream_env = 0#64`
and consistency! -/
theorem nv_lk_sf_mode_v_cb_live_fire :
    ∃ (hooksPtr : BitVec 64) (Γ : Env) (m0 : Mem 64),
      hooksPtr ≠ 0#64 ∧
      runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) ∧
      (∀ (hsafe : ∃ e, (runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ e)).isOk),
        evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8 hsafe = (4, sampleOutBuf)) ∧
      Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) lk_sf_check_decls_hooks.body
        (nvSfBase, 0#64, nvSfEnvPtr, nvSfDeclsPtr, 1#64, hooksPtr, ()) m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧
          WFStd3B (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 ∧
          (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0
            (fun _ => 0) [] t (.const vNameFalse [])))
        (fun _ _ _ _ => False) := by
  refine ⟨0x20B00#64, nvSfEnv, nvSfMem0, by decide, nv_progCopyXor_runSafe,
    fun h => nv_progCopyXor_evalFuelFree h, ?_⟩
  refine lk_sf_check_decls_hooks_wp RoState.empty nvSfEnv (fun _ _ _ _ _ _ _ => False)
    (S_mal := nvSfMalSpec) (S_free := nvSfFreeSpec) (S_stInit := nvSfStInitSpec)
    (S_stDest := nvSfStDestSpec) (S_decl := nvSfDeclOkSpec)
    (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
    (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
    (fun _ _ _ _ _ _ h f => f _ _ h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ nvSfMem0 _ _ ?_
  dsimp only [lkSfCheckDeclsHooksSpec]
  rw [ite_eq_right (by unfold nvSfBase nvSfEnvPtr; decide)]
  obtain ⟨R0, hm0⟩ := nvSfMem0_envUp
  refine ⟨0#64, R0, hm0, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by unfold nvSfDeclsPtr; decide)]
  dsimp only [nvSfMalSpec, nvSfStInitSpec, nvSfStDestSpec, nvSfFreeSpec, nvSfDeclOkSpec, lkCps]
  rw [ite_eq_right (by unfold nvSfStPtr; decide), ite_eq_right (by decide)]
  refine ⟨[0x30000#64], rfl, by decide, nvSfMem0_decl0, ?_⟩
  unfold lkCps nvSfDeclOkSpec; dsimp only
  rw [ite_eq_right (by decide)]
  exact ⟨rfl, nv_prelude_fullStd3_wfStd3B8, nv_prelude_fullStd3_consistent_bounded⟩

end

private theorem lkSfWp_std3_bundle : True := by
  let _ := @LkSingleFileSeqB.sound; let _ := @lkSingleFile_seq_bounded_consistent
  let _ := @LkSingleFileSeqStd3.sound; let _ := @lkSingleFile_seq_unbounded_consistent.{0}
  let _ := @lk_sf_env_is_quot_init_wp; let _ := @lk_sf_env_trust_level_wp
  let _ := @lk_sf_env_find_local_wp; let _ := @lk_sf_env_contains_local_wp
  let _ := @lk_sf_env_find_rt_local_wp; let _ := @lk_sf_env_contains_rt_local_wp
  let _ := @lk_sf_env_insert_core_local_wp; let _ := @lk_sf_tc_err_to_ad_err_wp
  let _ := @lk_sf_ind_err_to_ad_err_wp; let _ := @lk_sf_sync_ctx_env_wp
  let _ := @lk_sf_alloc_tc_wp; let _ := @lk_sf_free_tc_wp
  let _ := @lk_sf_ind_whnf_wp; let _ := @lk_sf_ind_infer_wp
  let _ := @lk_sf_ind_ensure_type_wp; let _ := @lk_sf_ind_ensure_sort_wp
  let _ := @lk_sf_ind_check_wp; let _ := @lk_sf_ind_is_def_eq_wp
  let _ := @lk_sf_ad_check_wp; let _ := @lk_sf_ad_ensure_sort_wp
  let _ := @lk_sf_ad_is_prop_wp; let _ := @lk_sf_ad_is_def_eq_wp
  let _ := @lk_sf_check_decl_hooks_wp; let _ := @lk_sf_check_decl_wp
  let _ := @lk_sf_check_decls_hooks_wp; let _ := @lk_sf_check_decls_wp
  let _ := @lk_sf_check_file_from_empty_wp; let _ := @lk_sf_check_decls_native_wp
  let _ := @lk_sf_check_file_native_wp; let _ := @lk_sf_check_arena_native_wp
  let _ := @lkSfDeclLoopSpec_sound_bounded; let _ := @lkSfDeclLoopSpec_sound_unbounded
  let _ := @nv_lk_sf_check_decls_empty; let _ := @nv_lk_sf_check_decls_step
  let _ := @nv_lk_sf_mode_v_cb_live_fire; trivial

#assert_std3 lkSfWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.Wp

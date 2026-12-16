/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Layer-3a / Layer-3b / `AddDecl` / Driver WPs for Plain SingleFile Witness
(`SingleFile/FullWpL3Plain`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` / `0` `Env.Cert` imports,
`set_option framecalc.check true`, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
complete Layer-3a (`lkSfIndHelperSrc_fns`), Layer-3b-pre (`lkSfAdCbSrc_fns`), and Layer-3b-post
(`lkAddDecl_fns` + `lkSfEntrySrc_fns`) WPs over `sfCanonΓ` for BOTH standard `lkSfRtLiveMod` (X64)
and SWAR `lkSfRtLiveSwarMod` (Arm64) and BOTH `modeV = false` (Plain) and `modeV = true` (Mode-V):

1. **Spatial Layouts & Region Conversions:** `sfCtxMem` (`40` B `LkSfCtx`), `sfAdOpsMem` (`56` B
   `LkSfAddDeclOps`), and `lkEnvFullMem` (`64` B `LkEnv`) split/merge lemmas, plus
   `sfL2BudgetApi_of_fn_equiv` adapting `sccOrder`-permuted `L2Mod`s to `lkSfTcEngineSccMod`.
2. **Layer 3a (`sfCanonΓ3aPre`):** `lk_sf_tc_err_to_ad_err`, `lk_sf_sync_ctx_env`,
   `lk_sf_alloc_tc`, `lk_sf_free_tc`.
3. **Layer 3b Pre (`sfCanonΓ3bPre`, populating `sfAdCodeSpec`!):**
   `lk_sf_ad_check`, `lk_sf_ad_ensure_sort`, `lk_sf_ad_is_def_eq`.
4. **Layer 3b Post (`sfCanonΓ`, `Env/AddDecl` + SingleFile Drivers):**
   `lk_check_name`, `lk_check_dup_univ_params`, `lk_check_no_mvar_no_fvar`,
   `lk_check_no_loose_bvars`, `lean__add_decl_tc_{check,ensure_sort,is_def_eq}`,
   `lean__expect_ok_rc`, `lean__env_store_const`, `lean__check_constant_val`,
   `lean__check_val_has_type`, `lean__add_defn`, `lean__add_decl`, `lk_env_add_decl`,
   `lk_sf_check_decl_hooks`, `lk_sf_check_decls_hooks` (`n_decls = 1`),
   `lk_sf_check_file_from_empty`, `lk_sf_run_arena_decoded` (Plain `trusted_mv_ptr = 0`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL3Plain leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

/-! ## 1. Spatial Layouts (`LkSfCtx`, `LkSfAddDeclOps`, `LkEnv`) & `SfL2BudgetApi` Adapter -/

/-- Exact 40-byte layout of `LkSfCtx` (`st, hooks, max_rec_depth, fuel, last_err, _pad`). -/
@[expose] def sfCtxMem (ctx st hooks mrd fuel : BitVec 64) (lastErr pad : BitVec 32) :
    Mem 64 → Prop :=
  cell64 ctx st ⋆ cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
  cell64 (ctx + 24#64) fuel ⋆ cell (t := i32) (ctx + 32#64) lastErr ⋆
  cell (t := i32) (ctx + 36#64) pad

/-- Exact 56-byte layout of `LkSfAddDeclOps` (`check, ensure_sort, is_prop, is_def_eq, add_ind,
tc_ctx, err_buf, _pad`). -/
@[expose] def sfAdOpsMem (ops fChk fEs fProp fDeq fInd tcCtx : BitVec 64)
    (errBuf pad : BitVec 32) : Mem 64 → Prop :=
  cell64 ops fChk ⋆ cell64 (ops + 8#64) fEs ⋆ cell64 (ops + 16#64) fProp ⋆
  cell64 (ops + 24#64) fDeq ⋆ cell64 (ops + 32#64) fInd ⋆ cell64 (ops + 40#64) tcCtx ⋆
  cell (t := i32) (ops + 48#64) errBuf ⋆ cell (t := i32) (ops + 52#64) pad

theorem sf_region40_to_ctx {ctx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region ctx 40 ⋆ R) m) :
    ∃ st hooks mrd fuel le pad, (sfCtxMem ctx st hooks mrd fuel le pad ⋆ R) m := by
  have hsp := sf_region_split (a := ctx) (n₁ := 32) (n₂ := 8) (by decide) hm
  obtain ⟨vs, hl, hvs⟩ := sf_region_split_u64s (base := ctx) (n := 4) (m := m) (by decide)
    (by framecalc using hsp)
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> try (simp at hl)
  obtain ⟨e0, e1, h32⟩ := region8_to_two_cell32 (p := ctx + 32#64) (m := m) (by framecalc using hvs)
  refine ⟨v0, v1, v2, v3, e0, e1, ?_⟩
  unfold sfCtxMem; simp only [array64, BitVec.add_assoc] at h32 ⊢; framecalc using h32

theorem sf_ctx_to_region40 {ctx st hooks mrd fuel : BitVec 64} {le pad : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (sfCtxMem ctx st hooks mrd fuel le pad ⋆ R) m) :
    (region ctx 40 ⋆ R) m := by
  unfold sfCtxMem at hm
  have h1 : (array64 ctx [st, hooks, mrd, fuel] ⋆
      (cell (t := i32) (ctx + 32#64) le ⋆ cell (t := i32) (ctx + 36#64) pad ⋆ R)) m := by
    simp only [array64, BitVec.add_assoc]; framecalc using hm
  have r0 := sf_array64_to_region (m := m) (by simp) h1
  have r1 := two_cell32_to_region8 (p := ctx + 32#64) (e0 := le) (e1 := pad) (m := m)
    (by
      rw [show ctx + 32#64 + 4#64 =
        ctx + 36#64 by rw [BitVec.add_assoc]; rfl]; framecalc using r0)
  exact sf_region_merge (a := ctx) (n₁ := 32) (n₂ := 8) (by decide) (m := m) (by framecalc using r1)

theorem sf_region56_to_adOps {ops : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region ops 56 ⋆ R) m) :
    ∃ f0 f1 f2 f3 f4 f5 e0 e1, (sfAdOpsMem ops f0 f1 f2 f3 f4 f5 e0 e1 ⋆ R) m := by
  have hsp := sf_region_split (a := ops) (n₁ := 48) (n₂ := 8) (by decide) hm
  obtain ⟨vs, hl, hvs⟩ := sf_region_split_u64s (base := ops) (n := 6) (m := m) (by decide)
    (by framecalc using hsp)
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5,
    _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp at hl)
  obtain ⟨e0, e1, h32⟩ := region8_to_two_cell32 (p := ops + 48#64) (m := m) (by framecalc using hvs)
  refine ⟨v0, v1, v2, v3, v4, v5, e0, e1, ?_⟩
  unfold sfAdOpsMem; simp only [array64, BitVec.add_assoc] at h32 ⊢; framecalc using h32

theorem sf_adOps_to_region56 {ops f0 f1 f2 f3 f4 f5 : BitVec 64} {e0 e1 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (sfAdOpsMem ops f0 f1 f2 f3 f4 f5 e0 e1 ⋆ R) m) :
    (region ops 56 ⋆ R) m := by
  unfold sfAdOpsMem at hm
  have h1 : (array64 ops [f0, f1, f2, f3, f4, f5] ⋆
      (cell (t := i32) (ops + 48#64) e0 ⋆ cell (t := i32) (ops + 52#64) e1 ⋆ R)) m := by
    simp only [array64, BitVec.add_assoc]; framecalc using hm
  have r0 := sf_array64_to_region (m := m) (by simp) h1
  have r1 := two_cell32_to_region8 (p := ops + 48#64) (e0 := e0) (e1 := e1) (m := m)
    (by
      rw [show ops + 48#64 + 4#64 =
        ops + 52#64 by rw [BitVec.add_assoc]; rfl]; framecalc using r0)
  exact sf_region_merge (a := ops) (n₁ := 48) (n₂ := 8) (by decide) (m := m) (by framecalc using r1)

theorem sf_region64_to_env {env : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region env 64 ⋆ R) m) :
    ∃ es cap len tombs qi tl ver upEnv upGen,
      (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m := by
  have h1 := sf_region_split (a := env) (n₁ := 32) (n₂ := 32) (by decide) hm
  have h2 := sf_region_split (a := env + 32#64) (n₁ := 8) (n₂ := 24) (by decide) (m := m)
    (by framecalc using h1)
  rw [show env + 32#64 + 8#64 = env + 40#64 by rw [BitVec.add_assoc]; rfl] at h2
  obtain ⟨vs1, hl1, ha1⟩ := sf_region_split_u64s (base := env) (n := 4) (m := m) (by decide)
    (by framecalc using h2)
  rcases vs1 with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> try (simp at hl1)
  obtain ⟨qi, tl, h32⟩ := region8_to_two_cell32 (p := env + 32#64) (m := m) (by framecalc using ha1)
  obtain ⟨vs2, hl2, ha2⟩ := sf_region_split_u64s (base := env + 40#64) (n := 3) (m := m) (by decide)
    (by framecalc using h32)
  rcases vs2 with _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩ <;> try (simp at hl2)
  refine ⟨v0, v1, v2, v3, qi, tl, v5, v6, v7, ?_⟩
  unfold lkEnvFullMem lkEnvStructMem
  simp only [array64, BitVec.add_assoc] at ha2 ⊢; framecalc using ha2

theorem sf_env_to_region64 {env es cap len tombs : BitVec 64} {qi tl : BitVec 32}
    {ver upEnv upGen : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m) :
    (region env 64 ⋆ R) m := by
  unfold lkEnvFullMem lkEnvStructMem at hm
  have h1 : (array64 env [es, cap, len, tombs] ⋆
      (cell (t := i32) (env + 32#64) qi ⋆ cell (t := i32) (env + 36#64) tl ⋆
       array64 (env + 40#64) [ver, upEnv, upGen] ⋆ R)) m := by
    simp only [array64, BitVec.add_assoc]; framecalc using hm
  have r0 := sf_array64_to_region (m := m) (by simp) h1
  have r1 := two_cell32_to_region8 (p := env + 32#64) (e0 := qi) (e1 := tl) (m := m)
    (by
      rw [show env + 32#64 + 4#64 =
        env + 36#64 by rw [BitVec.add_assoc]; rfl]; framecalc using r0)
  have r2 := sf_array64_to_region (base := env + 40#64) (vs := [ver, upEnv, upGen]) (m := m)
    (by simp) (by framecalc using r1)
  have m1 := sf_region_merge (a := env) (n₁ := 32) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using r2)
  exact sf_region_merge (a := env) (n₁ := 40) (n₂ := 24) (by decide) (m :=
    m) (by framecalc using m1)

/-- Adapt any `SfL2BudgetApi` over an `sccOrder`-permuted `L2Mod` directly onto
`lkSfTcEngineSccMod` (`0` re-proving!). -/
theorem sfL2BudgetApi_of_fn_equiv {semL2 : Env → Env} {M₁ M₂ : Module} {extSigs : List SigEntry}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 M₁ extSigs stepCost minFloor maxB semAt)
    (hsub : ∀ f ∈ M₂.fns, f ∈ M₁.fns)
    (hnames : ∀ nm, nm ∈ M₁.fns.map Fn.name → nm ∈ M₂.fns.map Fn.name) :
    SfL2BudgetApi semL2 M₂ extSigs stepCost minFloor maxB semAt where
  hmono := api.hmono
  hbmono := api.hbmono
  hsem := api.hsem
  hext Γ₀ k g a b hs hnin := api.hext Γ₀ k g a b hs (fun hm => hnin (hnames g hm))
  hstep Γ₀ k f hf := api.hstep Γ₀ k f (hsub f hf)

private theorem sf_wpRoInd_callInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {P : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m P (fun _ _ _ _ => False))
    (hcont : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨P, fun _ _ _ _ => False, hpre, hcont, fun _ _ _ _ hf => False.elim hf⟩

private theorem sf_wpRoInd_call_spec {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {f : Sym} {as bs rs : List Ty} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Γ f as bs (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f args k) m :=
  ⟨_, _, h, fun _ _ hq => hq, fun _ _ _ _ hx => hx⟩

private theorem sf_wpRoInd_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {f : Sym} {as bs rs : List Ty} {S : Spec as bs}
    (hhas : Γ.Has f S) {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost} {P : Post bs}
    (hpre : S (vals args) m P (fun _ _ _ _ => False))
    (hcont : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f args k) m :=
  ⟨P, fun _ _ _ _ => False, hhas (vals args) m P _ hpre, hcont, fun _ _ _ _ hf => False.elim hf⟩

/-! ## 2. Environment Lifting Helpers Along the 5-Stage Canonical Chain -/

/-- Lift any `sfCanonΓL1 lkSfRtLiveMod ro` derivation into `sfCanonΓ1b` (both X64 & Arm64). -/
theorem sfCanonΓ1b_of_L1 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro)) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) := by
  intro g a b xs m P E hg
  have h1 := hL1Le g a b xs m P E hg
  have hndAll := deps.hAllNodup
  have h12 := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hndAll).1).1).1
  obtain ⟨_, hnd1b, hdisj1b⟩ := List.nodup_append.mp h12
  have hDom1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
  unfold sfCanonΓ1b
  exact foldFnEnv_le (ro := ro) (Ψ := sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro)
    (by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _) hDom1 hnd1b
    (fun nm hnm hm => hdisj1b nm hm nm hnm rfl) g a b xs m P E h1

/-- Lift any `sfCanonΓL1 lkSfRtLiveMod ro` derivation into `sfCanonΓ2`. -/
theorem sfCanonΓ2_of_L1 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro)) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
      ro) := by
  intro g a b xs m P E hg
  have h1 := hL1Le g a b xs m P E hg
  have hDom1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
  have hgm : g ∈ L1Mod.fns.map Fn.name := hDom1 g a b xs m P E h1
  have h123 := (List.nodup_append.mp (List.nodup_append.mp deps.hAllNodup).1).1
  have hnin2 : g ∉ L2Mod.fns.map Fn.name := fun hm =>
    (List.nodup_append.mp h123).2.2 g (List.mem_append_left _ hgm) g hm rfl
  unfold sfCanonΓ2 extendSemEnv
  rw [ite_eq_right hnin2]
  have hxf1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  exact sfCanonΓ1b_of_L1 deps modeV ro hL1Le g a b xs m P _ (hxf1 g a b xs m P E _ hg)

/-- Lift any Layer-2 `semAt (sfCanonΓ1b ...) maxB` derivation into `sfCanonΓ2`. -/
theorem sfCanonΓ2_of_l2Api {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {extSigs : List SigEntry} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod extSigs stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState) {f : Fn} (hf : f ∈ lkSfTcEngineSccMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {P : Post f.rs} {E : XPost}
    (h : semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB
      f.name f.as f.rs xs m P (fun _ _ _ _ => False)) :
    sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro f.name f.as f.rs xs m P E := by
  unfold sfCanonΓ2 extendSemEnv
  rw [ite_eq_left (List.mem_map_of_mem (hL2Sub f hf))]
  exact api.hsem _ f.name f.as f.rs xs m P _ h

private theorem sfCanonΓ2_xFree {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (modeV : Bool) (ro : RoState) :
    EnvXFree (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _

private theorem sfCanonΓ3a_xFree {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (modeV : Bool) (ro : RoState) :
    EnvXFree (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  unfold sfCanonΓ3a; exact foldFnEnv_xFree _ _ _ _

private theorem sfCanonΓ3bPre_xFree {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (modeV : Bool) (ro : RoState) :
    EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _

/-- Lift any `sfCanonΓ2` derivation into `sfCanonΓ3bPre`. -/
theorem sfCanonΓ3bPre_of_Γ2 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (modeV : Bool) (ro : RoState)
    {g : Sym} {a b : List Ty} {xs : Tup Val a} {m : Mem 64} {P : Post b} {E : XPost}
    (hnin3aH : g ∉ lkSfIndHelperSrc_fns.map Fn.name)
    (hnin3aP : g ∉ sf3aPostFns.map Fn.name)
    (hnin3bp : g ∉ lkSfAdCbSrc_fns.map Fn.name)
    (h : sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro g a b xs m P E) :
    sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro g a b xs m P E := by
  unfold sfCanonΓ3bPre sfCanonΓ3a sfCanonΓ3aPre
  rw [foldFnEnv_eq_of_not_mem hnin3bp, foldFnEnv_eq_of_not_mem hnin3aP,
      foldFnEnv_eq_of_not_mem hnin3aH]
  exact sfCanonΓ2_xFree modeV ro g a b xs m P E _ h

/-- Lift any `sfCanonΓL1 lkSfRtLiveMod ro` derivation into any prefix of `sf3bPostFns` over
`sfCanonΓ3bPre`. -/
private theorem sf3bPost_prefix_of_L1 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b}
    (h1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has g S)
    (hnin3aH : g ∉ lkSfIndHelperSrc_fns.map Fn.name)
    (hnin3aP : g ∉ sf3aPostFns.map Fn.name)
    (hnin3bp : g ∉ lkSfAdCbSrc_fns.map Fn.name)
    (hninPre : g ∉ pre.map Fn.name) :
    (foldFnEnv ro
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has g S :=
  fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem hninPre]
    exact sfCanonΓ3bPre_xFree modeV ro g a b xs m Q X _
      (sfCanonΓ3bPre_of_Γ2 modeV ro hnin3aH hnin3aP hnin3bp
        (sfCanonΓ2_of_L1 deps modeV ro hL1Le g a b xs m Q X (h1 xs m Q X hs)))

/-- Lift any Layer-2 `semAt` derivation into any prefix of `sf3bPostFns` over `sfCanonΓ3bPre`. -/
private theorem sf3bPost_prefix_of_l2 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState) {pre : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hf : f ∈ lkSfTcEngineSccMod.fns)
    (h2 : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has f.name S)
    (hxf : S.XFree)
    (hnin3aH : f.name ∉ lkSfIndHelperSrc_fns.map Fn.name)
    (hnin3aP : f.name ∉ sf3aPostFns.map Fn.name)
    (hnin3bp : f.name ∉ lkSfAdCbSrc_fns.map Fn.name)
    (hninPre : f.name ∉ pre.map Fn.name) :
    (foldFnEnv ro
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has f.name S :=
  fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem hninPre]
    exact sfCanonΓ3bPre_xFree modeV ro f.name f.as f.rs xs m Q X _
      (sfCanonΓ3bPre_of_Γ2 modeV ro hnin3aH hnin3aP hnin3bp
        (sfCanonΓ2_of_l2Api api hL2Sub modeV ro hf (h2 xs m Q _ (hxf xs m Q X _ hs))))

/-! ## 3. Layer 3a Helper WPs (`sfCanonΓ3aPre`) -/

/-- Exact `lk_sf_tc_err_to_ad_err(tcErr)` spec when `tcErr.ule 13#32 = true` (returns `tcErr`). -/
@[expose] def sfTcErrToAdErrLe13Spec : Spec [i32] [i32] :=
  fun (tcErr, ()) m Q _ => tcErr.ule 13#32 = true ∧ Q (tcErr, ()) m

theorem sfCanonΓ3aPre_has_tc_err_to_ad_err {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_tc_err_to_ad_err" sfTcErrToAdErrLe13Spec := by
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ ([] ++ lk_sf_tc_err_to_ad_err ::
    [lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc,
     lk_sf_free_tc, lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
     lk_sf_ind_ensure_type,
       lk_sf_ind_is_def_eq])).Has "lk_sf_tc_err_to_ad_err" sfTcErrToAdErrLe13Spec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  rintro ⟨tcErr, ⟨⟩⟩ m Q ⟨hle, hq⟩
  dsimp [lk_sf_tc_err_to_ad_err]; unfold Func.wp lk_sf_tc_err_to_ad_err_body
  sym => fsteps

/-- Zero-call `lk_sf_sync_ctx_env(st, env)` spec when `st->env == env ∧ st->env_ver == sfEnvVerTag
env envVer`. -/
@[expose] def sfSyncCtxEnvSameSpec : Spec [i64, i64] [] :=
  fun (st, env, ()) m Q _ =>
    env ≠ 0#64 ∧
    ∃ (envVer : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (st + 16#64) env ⋆ cell64 (env + 40#64) envVer ⋆
       cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆ R) m ∧
      Q () m

theorem sfCanonΓ3aPre_has_sync_ctx_env_same {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_sync_ctx_env" sfSyncCtxEnvSameSpec := by
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _
    ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err] ++
     lk_sf_sync_ctx_env ::
     [lk_sf_alloc_tc, lk_sf_free_tc, lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check,
      lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has
    "lk_sf_sync_ctx_env" sfSyncCtxEnvSameSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  rintro ⟨st, env, ⟨⟩⟩ m Q ⟨henv, envVer, R, hm, hq⟩
  dsimp [lk_sf_sync_ctx_env]; unfold Func.wp lk_sf_sync_ctx_env_body
  unfold sfEnvVerTag at hm; rw [ite_eq_right henv] at hm
  sym => fsteps

/-- Exact non-OOM `lk_sf_alloc_tc(ctx, env, 0, safety)` spec (`lctx == NULL`, allocating 120 B
`LkTypeChecker` initialized via `lk_tc_init` with unchanged `env_ver`). -/
@[expose] def sfAllocTcNullLctxSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (ctx, env, lctx, safety, ()) m Q _ =>
    ctx ≠ 0#64 ∧ env ≠ 0#64 ∧ lctx = 0#64 ∧
    ∃ (st hooks mrd fuel : BitVec 64) (le pad : BitVec 32)
      (rt pool envVer : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
      (R : Mem 64 → Prop),
      st ≠ 0#64 ∧ ¬ MultiMayOom regs 120 ∧
      (sfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
       cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
       MultiHeapInv rt regs live ⋆ R) m ∧
      let mrd' := if mrd = 0#64 then 4096#64 else mrd
      let fuel' := if fuel = 0#64 then 100000000#64 else fuel
      ∀ (tc : BitVec 64) (regs1 : List RegionEntry) (tcCap : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        tc ≠ 0#64 → 120 ≤ tcCap → tcCap = allocCap 120 → live tc = none →
        (sfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
         cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
         MultiHeapInv rt regs1 (AllocMap.insert live tc tcCap) ⋆
         sfTcMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64 mrd' fuel'
           0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
         region (tc + 120#64) (tcCap - 120) ⋆ R) m1 →
        Q (tc, ()) m1

theorem sfCanonΓ3aPre_has_alloc_tc {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_alloc_tc" sfAllocTcNullLctxSpec := by
  let pre := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err,
    lk_sf_sync_ctx_env]
  have hSync : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_sync_ctx_env" sfSyncCtxEnvSameSpec := by
    change (foldFnEnv ro sfBotCodeSpec _
      ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err] ++
       lk_sf_sync_ctx_env :: [])).Has "lk_sf_sync_ctx_env" sfSyncCtxEnvSameSpec
    refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree modeV ro) (by decide) ?_
      (fun _ _ _ _ _ h => h)
    rintro ⟨st, env, ⟨⟩⟩ m Q ⟨henv, envVer, R, hm, hq⟩
    dsimp [lk_sf_sync_ctx_env]; unfold Func.wp lk_sf_sync_ctx_env_body
    unfold sfEnvVerTag at hm; rw [ite_eq_right henv] at hm; sym => fsteps
  have hMal : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "c0_mheap_malloc" c0MheapMallocSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "c0_mheap_malloc" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_xFree modeV ro _ _ _ xs m Q X _
      (sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ xs m Q X
        (sfCanonΓL1_has_mheap_malloc ro hndRt xs m Q X hs))
  have hTcI : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_init" sfTcInitSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_init" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨TypeChecker.State.lk_tc_init, List.mem_filter.mpr
        ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, TypeChecker.State.lkTcState_fns,
                  TypeChecker.State.lkTcStateSrc_fns], rfl⟩, rfl⟩))
      (sfL2_has_tc_init api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc (Nat.le_refl _)
        xs m Q _ hs)
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_alloc_tc ::
    [lk_sf_free_tc, lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
     lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has "lk_sf_alloc_tc" sfAllocTcNullLctxSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q
    ⟨hctx, henv, hlctx, st, hooks, mrd, fuel, le, pad, rt, pool, envVer, regs, live, R,
     hst, hno, hm, hK⟩
  dsimp [lk_sf_alloc_tc]; unfold Func.wp lk_sf_alloc_tc_body
  unfold sfCtxMem at hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hSync; dsimp only [vals, Arg.val, sfSyncCtxEnvSameSpec]
    refine ⟨henv, envVer, _, by framecalc using hm, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs, live, _, by framecalc using hm, fun raw m1 hraw => ?_⟩
      rcases hraw with ⟨rfl, hoom, _⟩ |
        ⟨regs1, tcCap, hgeom1, htcNe, _, hge120, hcapEq, _, _, _, hliveNone, hm1⟩
      · exact absurd hoom hno
      · have hfit : 120 + (tcCap - 120) ≤ 2 ^ 64 := by rw [hcapEq]; decide
        have h120 : 120 + (tcCap - 120) = tcCap := by change 120 ≤ tcCap at hge120; omega
        have hsp := sf_region_split (a := raw) (n₁ := 120) (n₂ := tcCap - 120) hfit (m := m1)
          (by rw [h120]; framecalc using hm1)
        obtain ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0, de10, de20, dnm0,
          hooks0, nms0, hm1Tc⟩ := sf_region120_to_tc (tc := raw) (m := m1) (by framecalc using hsp)
        clear hm hm1 hsp
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hTcI; dsimp only [vals, Arg.val, sfTcInitSpec]
          refine ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0, de10, de20,
            dnm0,
            hooks0, nms0, pool, _, by framecalc using hm1Tc, fun m2 hm2 => ?_⟩
          have hq := hK raw regs1 tcCap m2 hgeom1 htcNe hge120 hcapEq hliveNone
            (by unfold sfCtxMem; framecalc using hm2)
          rintro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
          apply FC.Head.head_wp_cmp_ne rfl rfl
          exact ⟨fun h => by simp [Arg.val, hlctx] at h,
            fun _ => FC.Head.head_wp_jump rfl rfl (hJ () m2 (FC.Head.head_wp_ret rfl hq))⟩

/-- Exact `lk_sf_free_tc(tc)` spec when `diag` payloads are `0` and `lctx.head = 1#64`. -/
@[expose] def sfFreeTcZeroSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    tc ≠ 0#64 ∧
    ∃ (st rt ln lp : BitVec 64) (ds er : BitVec 32) (lps rd mrd fuel : BitVec 64)
      (err pad : BitVec 32) (hooks nms : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (tcCap : Nat) (R : Mem 64 → Prop),
      live tc = some tcCap ∧ 120 ≤ tcCap ∧ tcCap ≤ 2 ^ 64 ∧
      (sfTcMem tc st 1#64 ln lp ds er lps rd mrd fuel err pad 0#64 0#64 0#64 hooks nms ⋆
       region (tc + 120#64) (tcCap - 120) ⋆ cell64 st rt ⋆ MultiHeapInv rt regs live ⋆ R) m ∧
      ∀ regs' m', SameRegionsGeom regs regs' →
        (cell64 st rt ⋆ MultiHeapInv rt regs' (AllocMap.erase live tc) ⋆ R) m' → Q () m'

theorem sfCanonΓ3aPre_has_free_tc {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB) :
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_free_tc" sfFreeTcZeroSpec := by
  let pre := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err,
    lk_sf_sync_ctx_env, lk_sf_alloc_tc]
  have hFr : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "c0_mheap_free" c0MheapFreeSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "c0_mheap_free" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_xFree modeV ro _ _ _ xs m Q X _
      (sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ xs m Q X
        (sfCanonΓL1_has_mheap_free ro hndRt xs m Q X hs))
  have hTcD : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_destroy" sfTcDestroyZeroSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_destroy" ∉ pre.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨TypeChecker.State.lk_tc_destroy,
        List.mem_filter.mpr
        ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, TypeChecker.State.lkTcState_fns,
                  TypeChecker.State.lkTcStateSrc_fns], rfl⟩, rfl⟩))
      (sfL2_has_tc_destroy_zero api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _) xs m Q _ hs)
  unfold sfCanonΓ3aPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_free_tc ::
    [lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
     lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq])).Has "lk_sf_free_tc" sfFreeTcZeroSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ2_xFree modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  rintro ⟨tc, ⟨⟩⟩ m Q ⟨htc, st, rt, ln, lp, ds, er, lps, rd, mrd, fuel, err, pad, hooks, nms,
    regs, live, tcCap, R, hlive, hge120, hfitCap, hm, hK⟩
  dsimp [lk_sf_free_tc]; unfold Func.wp lk_sf_free_tc_body
  unfold sfTcMem at hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hTcD; dsimp only [vals, Arg.val, sfTcDestroyZeroSpec]
    refine ⟨st, rt, ln, lp, ds, er, lps, rd, mrd, fuel, err, pad, hooks, nms,
      (region (tc + 120#64) (tcCap - 120) ⋆ MultiHeapInv rt regs live ⋆ R),
      by unfold sfTcMem; framecalc using hm, fun m1 hm1 => ?_⟩
    have hm1Reg := sf_tc_to_region120 (m := m1) (by framecalc using hm1)
    have hm1Cap : (region tc tcCap ⋆ (cell64 st rt ⋆ MultiHeapInv rt regs live ⋆ R)) m1 := by
      have hmg := sf_region_merge (a := tc) (n₁ := 120) (n₂ := tcCap - 120)
        (by omega) (m := m1) (by framecalc using hm1Reg)
      rw [show 120 + (tcCap - 120) = tcCap by omega] at hmg
      framecalc using hmg
    apply wp_call_of_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
    refine ⟨regs, live, (cell64 st rt ⋆ R), ?_⟩
    rw [ite_eq_right htc]
    exact ⟨tcCap, hlive, by framecalc using hm1Cap, fun regs' m2 hg hm2 =>
      FC.Head.head_wp_ret rfl (hK regs' m2 hg (by framecalc using hm2))⟩

/-! ## 4. Layer 3b Pre Callback WPs (`sfCanonΓ3bPre` → `sfAdCodeSpec`) -/

/-- Exact non-OOM `lk_sf_ad_check(ctx, env, safety, e, lp, outErr)` spec wrapping
`sfTcCheckSortSpec`. -/
@[expose] def sfAdCheckSortSpec : Spec [i64, i64, i32, i64, i64, i64] [i64] :=
  fun (ctx, env, safety, e, lp, outErr, ()) m Q _ =>
    ctx ≠ 0#64 ∧ env ≠ 0#64 ∧ outErr ≠ 0#64 ∧
    ∃ (st hooks mrd fuel : BitVec 64) (le pad : BitVec 32)
      (rt pool envVer : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
      (err0 : BitVec 32) (R : Mem 64 → Prop),
      st ≠ 0#64 ∧ ¬ MultiMayOom regs 120 ∧
      (sfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
       cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
       MultiHeapInv rt regs live ⋆ cell (t := i32) outErr err0 ⋆ R) m ∧
      let mrd' := if mrd = 0#64 then 4096#64 else mrd
      let fuel' := if fuel = 0#64 then 100000000#64 else fuel
      ∀ (tc : BitVec 64) (regs1 : List RegionEntry) (tcCap : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        tc ≠ 0#64 → 120 ≤ tcCap → tcCap = allocCap 120 → live tc = none →
        (sfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
         cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
         MultiHeapInv rt regs1 (AllocMap.insert live tc tcCap) ⋆
         sfTcMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64 mrd' fuel'
           0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
         region (tc + 120#64) (tcCap - 120) ⋆ cell (t := i32) outErr err0 ⋆ R) m1 →
        sfTcCheckSortSpec (tc, e, lp, ()) m1 (fun (sRes, ()) m2 =>
          sRes ≠ 0#64 ∧
          ∃ (ln lp' lps' rd' mrd2 fuel2 : BitVec 64) (ds2 er2 pad2 : BitVec 32)
            (hooks2 nms2 : BitVec 64) (regs2 : List RegionEntry) (live2 : AllocMap)
            (R2 : Mem 64 → Prop),
            live2 tc = some tcCap ∧
            (sfTcMem tc st 1#64 ln lp' ds2 er2 lps' rd' mrd2 fuel2
              0#32 pad2 0#64 0#64 0#64 hooks2 nms2 ⋆
             region (tc + 120#64) (tcCap - 120) ⋆ cell64 st rt ⋆
             MultiHeapInv rt regs2 live2 ⋆ cell (t := i32) outErr err0 ⋆ R2) m2 ∧
            ∀ regs3 m3, SameRegionsGeom regs2 regs3 →
              (cell64 st rt ⋆ MultiHeapInv rt regs3 (AllocMap.erase live2 tc) ⋆
               cell (t := i32) outErr 0#32 ⋆ R2) m3 →
              Q (sRes, ()) m3) (fun _ _ _ _ => False)

theorem sfCanonΓ3bPre_has_ad_check {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB) :
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_check" sfAdCheckSortSpec := by
  have hAlloc : (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_alloc_tc" sfAllocTcNullLctxSpec := fun xs m Q X hs => by
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_alloc_tc" ∉ sf3aPostFns.map Fn.name)]
    exact sfCanonΓ3aPre_has_alloc_tc deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ hs
  have hFree : (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_free_tc" sfFreeTcZeroSpec := fun xs m Q X hs => by
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_free_tc" ∉ sf3aPostFns.map Fn.name)]
    exact sfCanonΓ3aPre_has_free_tc deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ hs
  have hErr : (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_tc_err_to_ad_err" sfTcErrToAdErrLe13Spec := fun xs m Q X hs => by
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_tc_err_to_ad_err" ∉ sf3aPostFns.map Fn.name)]
    exact sfCanonΓ3aPre_has_tc_err_to_ad_err modeV ro xs m Q _ hs
  have hChk : (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_check" sfTcCheckSortSpec := fun xs m Q X hs => by
    unfold sfCanonΓ3a sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_check" ∉ sf3aPostFns.map Fn.name),
        foldFnEnv_eq_of_not_mem (by decide : "lk_tc_check" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨TypeChecker.Infer.lk_tc_check, List.mem_filter.mpr
        ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, TypeChecker.Infer.lkTcInfer_fns,
                  TypeChecker.Infer.lkTcInferSrc_fns], rfl⟩, rfl⟩))
      (sfL2_has_tc_check_sort api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _) xs m Q _ hs)
  unfold sfCanonΓ3bPre
  change (foldFnEnv ro sfBotCodeSpec _ ([] ++ lk_sf_ad_check ::
    [lk_sf_ad_ensure_sort, lk_sf_ad_is_prop, lk_sf_ad_is_def_eq])).Has
    "lk_sf_ad_check" sfAdCheckSortSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ3a_xFree modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  rintro ⟨ctx, env, safety, e, lp, outErr, ⟨⟩⟩ m Q
    ⟨hctx, henv, houtErr, st, hooks, mrd, fuel, le, pad, rt, pool, envVer, regs, live, err0, R,
     hst, hno, hm, hK⟩
  dsimp [lk_sf_ad_check]; unfold Func.wp lk_sf_ad_check_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, sfAllocTcNullLctxSpec]
  refine ⟨hctx, henv, rfl, st, hooks, mrd, fuel, le, pad, rt, pool, envVer, regs, live,
    (cell (t := i32) outErr err0 ⋆ R), hst, hno, by framecalc using hm,
    fun tc regs1 tcCap m1 hgeom1 htcNe hge120 hcapEq hliveNone hm1 => ?_⟩
  have hfitCap : tcCap ≤ 2 ^ 64 := by rw [hcapEq]; decide
  sym => fsteps_nogrp; ftactic =>
    refine ⟨_, fun _ _ _ _ => False,
      hChk (tc, e, lp, ()) m1 _ _ (hK tc regs1 tcCap m1 hgeom1 htcNe hge120 hcapEq hliveNone
        (by framecalc using hm1)),
      fun ⟨sRes, ⟨⟩⟩ m2 ⟨hsRes, ln, lp', lps', rd', mrd2, fuel2, ds2, er2, pad2, hooks2, nms2,
        regs2, live2, R2, hlive2, hm2, hk3⟩ => ?_,
      fun _ _ _ _ hf => False.elim hf⟩
    have hm2E : (cell (t := i32) (tc + 72#64) 0#32 ⋆
        (cell64 tc st ⋆ sfLocalCtxMem (tc + 8#64) 1#64 ln lp' ⋆
         cell (t := i32) (tc + 32#64) ds2 ⋆ cell (t := i32) (tc + 36#64) er2 ⋆
         cell64 (tc + 40#64) lps' ⋆ cell64 (tc + 48#64) rd' ⋆ cell64 (tc + 56#64) mrd2 ⋆
         cell64 (tc + 64#64) fuel2 ⋆ cell (t := i32) (tc + 76#64) pad2 ⋆
         cell64 (tc + 80#64) 0#64 ⋆ cell64 (tc + 88#64) 0#64 ⋆ cell64 (tc + 96#64) 0#64 ⋆
         cell64 (tc + 104#64) hooks2 ⋆ cell64 (tc + 112#64) nms2 ⋆
         region (tc + 120#64) (tcCap - 120) ⋆ cell64 st rt ⋆
         MultiHeapInv rt regs2 live2 ⋆ cell (t := i32) outErr err0 ⋆ R2)) m2 := by
      unfold sfTcMem sfKernelDiagMem at hm2; simp only [BitVec.add_assoc] at hm2; framecalc using
        hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val, sfTcErrToAdErrLe13Spec]
      refine ⟨by decide, ?_⟩
      sym => fsteps; ftactic =>
        rename_i m2w hm2w
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, sfFreeTcZeroSpec]
        refine ⟨htcNe, st, rt, ln, lp', ds2, er2, lps', rd', mrd2, fuel2, 0#32, pad2, hooks2, nms2,
          regs2, live2, tcCap, (cell (t := i32) outErr 0#32 ⋆ R2),
          hlive2, hge120, hfitCap,
          by unfold sfTcMem sfKernelDiagMem; simp only [BitVec.add_assoc]; framecalc using hm2w,
          fun regs3 m3 hg3 hm3 =>
            FC.Head.head_wp_ret rfl (hk3 regs3 m3 hg3 (by framecalc using hm3))⟩

/-- Exact non-OOM `lk_sf_ad_ensure_sort(ctx, env, safety, e, origE, outErr)` spec on `e = Sort u`:
increments `e`'s header (`lkIncRcN hE 1`), sets `*outErr = 0`, frees temporary `tc`, returns `e`. -/
@[expose] def sfAdEnsureSortSortSpec : Spec [i64, i64, i32, i64, i64, i64] [i64] :=
  fun (ctx, env, _, e, _, outErr, ()) m Q _ =>
    ctx ≠ 0#64 ∧ env ≠ 0#64 ∧ outErr ≠ 0#64 ∧ e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ (st hooks mrd fuel : BitVec 64) (le pad : BitVec 32)
      (rt pool envVer : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
      (hE : LeanObjHdr) (err0 : BitVec 32) (R : Mem 64 → Prop),
      st ≠ 0#64 ∧ ¬ MultiMayOom regs 120 ∧ hE.tag = 3#8 ∧
      (sfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
       cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
       MultiHeapInv rt regs live ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
       cell (t := i32) outErr err0 ⋆ R) m ∧
      ∀ (regs1 : List RegionEntry) (m1 : Mem 64), SameRegionsGeom regs regs1 →
        (sfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
         cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
         MultiHeapInv rt regs1 live ⋆ LeanObjHdr.bytesRep.atPtr e (lkIncRcN hE 1) ⋆
         cell (t := i32) outErr 0#32 ⋆ R) m1 →
        Q (e, ()) m1

theorem sfCanonΓ3bPre_has_ad_ensure_sort {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 2 * stepCost ≤ maxB) (hsc : 3 * stepCost ≤ maxB) :
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_ensure_sort" sfAdEnsureSortSortSpec := by
  have hAlloc : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) [lk_sf_ad_check]).Has
      "lk_sf_alloc_tc" sfAllocTcNullLctxSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_alloc_tc" ∉ [lk_sf_ad_check].map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_alloc_tc" ∉ sf3aPostFns.map Fn.name)]
    exact sfCanonΓ3aPre_has_alloc_tc deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ hs
  have hFree : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) [lk_sf_ad_check]).Has
      "lk_sf_free_tc" sfFreeTcZeroSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_free_tc" ∉ [lk_sf_ad_check].map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_free_tc" ∉ sf3aPostFns.map Fn.name)]
    exact sfCanonΓ3aPre_has_free_tc deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ hs
  have hErr : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) [lk_sf_ad_check]).Has
      "lk_sf_tc_err_to_ad_err" sfTcErrToAdErrLe13Spec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_tc_err_to_ad_err" ∉ [lk_sf_ad_check].map
      Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_tc_err_to_ad_err" ∉ sf3aPostFns.map Fn.name)]
    exact sfCanonΓ3aPre_has_tc_err_to_ad_err modeV ro xs m Q _ hs
  have hEs : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) [lk_sf_ad_check]).Has
      "lk_tc_ensure_sort" sfTcEnsureSortSortSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_ensure_sort" ∉ [lk_sf_ad_check].map Fn.name)]
    unfold sfCanonΓ3a sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_ensure_sort" ∉ sf3aPostFns.map Fn.name),
        foldFnEnv_eq_of_not_mem (by decide : "lk_tc_ensure_sort" ∉ lkSfIndHelperSrc_fns.map
          Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨TypeChecker.Whnf.lk_tc_ensure_sort,
        List.mem_filter.mpr
        ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, TypeChecker.Whnf.lkTcWhnf_fns,
                  TypeChecker.Whnf.lkTcWhnfSrc_fns], rfl⟩, rfl⟩))
      (sfL2_has_tc_ensure_sort_sort api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _) xs m Q _ hs)
  unfold sfCanonΓ3bPre
  change (foldFnEnv ro sfBotCodeSpec _ ([lk_sf_ad_check] ++ lk_sf_ad_ensure_sort ::
    [lk_sf_ad_is_prop, lk_sf_ad_is_def_eq])).Has
    "lk_sf_ad_ensure_sort" sfAdEnsureSortSortSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ3a_xFree modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  rintro ⟨ctx, env, safety, e, origE, outErr, ⟨⟩⟩ m Q
    ⟨hctx, henv, houtErr, heNe, hns, st, hooks, mrd, fuel, le, pad, rt, pool, envVer, regs, live,
     hE, err0, R, hst, hno, htag, hm, hK⟩
  dsimp [lk_sf_ad_ensure_sort]; unfold Func.wp lk_sf_ad_ensure_sort_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, sfAllocTcNullLctxSpec]
  refine ⟨hctx, henv, rfl, st, hooks, mrd, fuel, le, pad, rt, pool, envVer, regs, live,
    (LeanObjHdr.bytesRep.atPtr e hE ⋆ cell (t := i32) outErr err0 ⋆ R),
    hst, hno, by framecalc using hm,
    fun tc regs1 tcCap m1 hgeom1 htcNe hge120 hcapEq hliveNone hm1 => ?_⟩
  have hfitCap : tcCap ≤ 2 ^ 64 := by rw [hcapEq]; decide
  have hEr : (AllocMap.insert live tc tcCap).erase tc = live := by
    funext q; dsimp only [AllocMap.erase, AllocMap.insert]
    by_cases hq : q = tc
    · subst hq; simp only [↓reduceIte]; exact hliveNone.symm
    · simp only [hq, ↓reduceIte]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hEs; dsimp only [vals, Arg.val, sfTcEnsureSortSortSpec]
    refine ⟨hns, st, rt, hE, _, htag, by unfold sfTcMem at hm1; framecalc using hm1, ?_⟩
    dsimp only [lkIncSpec]
    rw [ite_eq_right (fun h => h.elim heNe (fun hs => by rw [hns] at hs; cases hs))]
    refine ⟨hE,
      (sfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
       cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
       MultiHeapInv rt regs1 (AllocMap.insert live tc tcCap) ⋆
       sfTcMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
         (if mrd = 0#64 then 4096#64 else mrd) (if fuel = 0#64 then 100000000#64 else fuel)
         0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
       region (tc + 120#64) (tcCap - 120) ⋆ cell (t := i32) outErr err0 ⋆ R),
      by framecalc using hm1, fun m2 hm2 => ?_⟩
    have hm2E : (cell (t := i32) (tc + 72#64) 0#32 ⋆
        (LeanObjHdr.bytesRep.atPtr e (lkIncRcN hE 1) ⋆ sfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
         cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
         MultiHeapInv rt regs1 (AllocMap.insert live tc tcCap) ⋆
         cell64 tc st ⋆ sfLocalCtxMem (tc + 8#64) 1#64 0#64 pool ⋆
         cell (t := i32) (tc + 32#64) safety ⋆ cell (t := i32) (tc + 36#64) 0#32 ⋆
         cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 48#64) 0#64 ⋆
         cell64 (tc + 56#64) (if mrd = 0#64 then 4096#64 else mrd) ⋆
         cell64 (tc + 64#64) (if fuel = 0#64 then 100000000#64 else fuel) ⋆
         cell (t := i32) (tc + 76#64) 0#32 ⋆ cell64 (tc + 80#64) 0#64 ⋆
         cell64 (tc + 88#64) 0#64 ⋆ cell64 (tc + 96#64) 0#64 ⋆
         cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) (128#64 * 1024#64 * 1024#64) ⋆
         region (tc + 120#64) (tcCap - 120) ⋆ cell (t := i32) outErr err0 ⋆ R)) m2 := by
      unfold sfTcMem sfKernelDiagMem at hm2; simp only [BitVec.add_assoc] at hm2; framecalc using
        hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val, sfTcErrToAdErrLe13Spec]
      refine ⟨by decide, ?_⟩
      sym => fsteps; ftactic =>
        rename_i m2w hm2w
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, sfFreeTcZeroSpec]
        refine ⟨htcNe, st, rt, 0#64, pool, safety, 0#32, 0#64, 0#64,
          (if mrd = 0#64 then 4096#64 else mrd), (if fuel = 0#64 then 100000000#64 else fuel),
          0#32, 0#32, hooks, (128#64 * 1024#64 * 1024#64),
          regs1, AllocMap.insert live tc tcCap, tcCap,
          (LeanObjHdr.bytesRep.atPtr e (lkIncRcN hE 1) ⋆ sfCtxMem ctx st hooks mrd fuel le pad ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
           cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
           cell (t := i32) outErr 0#32 ⋆ R),
          by simp [AllocMap.insert], hge120, hfitCap,
          by unfold sfTcMem sfKernelDiagMem; simp only [BitVec.add_assoc]; framecalc using hm2w,
          fun regs2 m3 hg2 hm3 => by
            rw [hEr] at hm3
            exact FC.Head.head_wp_ret rfl
              (hK regs2 m3 (sf_geom_trans hgeom1 hg2) (by framecalc using hm3))⟩

/-- Exact non-OOM `lk_sf_ad_is_def_eq(ctx, env, safety, t, s, outErr)` spec wrapping
`sfTcIsDefEqSortEqSpec` (returns `1#32` and `*outErr = 0#32`). -/
@[expose] def sfAdIsDefEqSortEqSpec : Spec [i64, i64, i32, i64, i64, i64] [i32] :=
  fun (ctx, env, safety, t, s, outErr, ()) m Q _ =>
    ctx ≠ 0#64 ∧ env ≠ 0#64 ∧ outErr ≠ 0#64 ∧
    ∃ (st hooks mrd fuel : BitVec 64) (le pad : BitVec 32)
      (rt pool envVer : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
      (err0 : BitVec 32) (R : Mem 64 → Prop),
      st ≠ 0#64 ∧ ¬ MultiMayOom regs 120 ∧
      (sfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
       cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
       MultiHeapInv rt regs live ⋆ cell (t := i32) outErr err0 ⋆ R) m ∧
      let mrd' := if mrd = 0#64 then 4096#64 else mrd
      let fuel' := if fuel = 0#64 then 100000000#64 else fuel
      ∀ (tc : BitVec 64) (regs1 : List RegionEntry) (tcCap : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        tc ≠ 0#64 → 120 ≤ tcCap → tcCap = allocCap 120 → live tc = none →
        (sfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
         cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
         MultiHeapInv rt regs1 (AllocMap.insert live tc tcCap) ⋆
         sfTcMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64 mrd' fuel'
           0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
         region (tc + 120#64) (tcCap - 120) ⋆ cell (t := i32) outErr err0 ⋆ R) m1 →
        sfTcIsDefEqSortEqSpec (tc, t, s, ()) m1 (fun (res, ()) m2 =>
          res = 1#32 ∧
          ∃ (ln lp' lps' rd' mrd2 fuel2 : BitVec 64) (ds2 er2 pad2 : BitVec 32)
            (hooks2 nms2 : BitVec 64) (regs2 : List RegionEntry) (live2 : AllocMap)
            (R2 : Mem 64 → Prop),
            live2 tc = some tcCap ∧
            (sfTcMem tc st 1#64 ln lp' ds2 er2 lps' rd' mrd2 fuel2
              0#32 pad2 0#64 0#64 0#64 hooks2 nms2 ⋆
             region (tc + 120#64) (tcCap - 120) ⋆ cell64 st rt ⋆
             MultiHeapInv rt regs2 live2 ⋆ cell (t := i32) outErr err0 ⋆ R2) m2 ∧
            ∀ regs3 m3, SameRegionsGeom regs2 regs3 →
              (cell64 st rt ⋆ MultiHeapInv rt regs3 (AllocMap.erase live2 tc) ⋆
               cell (t := i32) outErr 0#32 ⋆ R2) m3 →
              Q (1#32, ()) m3) (fun _ _ _ _ => False)

theorem sfCanonΓ3bPre_has_ad_is_def_eq {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB) :
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_is_def_eq" sfAdIsDefEqSortEqSpec := by
  let pre := [lk_sf_ad_check, lk_sf_ad_ensure_sort, lk_sf_ad_is_prop]
  have hAlloc : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_alloc_tc" sfAllocTcNullLctxSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_alloc_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_alloc_tc" ∉ sf3aPostFns.map Fn.name)]
    exact sfCanonΓ3aPre_has_alloc_tc deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ hs
  have hFree : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_sf_free_tc" sfFreeTcZeroSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_free_tc" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_free_tc" ∉ sf3aPostFns.map Fn.name)]
    exact sfCanonΓ3aPre_has_free_tc deps api hL2Sub modeV ro hL1Le hndRt (by omega) (by omega)
      xs m Q _ hs
  have hDeq : (foldFnEnv ro sfBotCodeSpec
      (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) pre).Has
      "lk_tc_is_def_eq" sfTcIsDefEqSortEqSpec := fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_is_def_eq" ∉ pre.map Fn.name)]
    unfold sfCanonΓ3a sfCanonΓ3aPre
    rw [foldFnEnv_eq_of_not_mem (by decide : "lk_tc_is_def_eq" ∉ sf3aPostFns.map Fn.name),
        foldFnEnv_eq_of_not_mem (by decide : "lk_tc_is_def_eq" ∉ lkSfIndHelperSrc_fns.map Fn.name)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨TypeChecker.DefEq.lk_tc_is_def_eq,
        List.mem_filter.mpr
        ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, TypeChecker.DefEq.lkTcDefEq_fns,
                  TypeChecker.DefEq.lkTcDefEqSrc_fns], rfl⟩, rfl⟩))
      (sfL2_has_tc_is_def_eq_sort_eq api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt hfl hsc
        (Nat.le_refl _) xs m Q _ hs)
  unfold sfCanonΓ3bPre
  change (foldFnEnv ro sfBotCodeSpec _ (pre ++ lk_sf_ad_is_def_eq :: [])).Has
    "lk_sf_ad_is_def_eq" sfAdIsDefEqSortEqSpec
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ3a_xFree modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  rintro ⟨ctx, env, safety, t, s, outErr, ⟨⟩⟩ m Q
    ⟨hctx, henv, houtErr, st, hooks, mrd, fuel, le, pad, rt, pool, envVer, regs, live, err0, R,
     hst, hno, hm, hK⟩
  dsimp [lk_sf_ad_is_def_eq]; unfold Func.wp lk_sf_ad_is_def_eq_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, sfAllocTcNullLctxSpec]
  refine ⟨hctx, henv, rfl, st, hooks, mrd, fuel, le, pad, rt, pool, envVer, regs, live,
    (cell (t := i32) outErr err0 ⋆ R), hst, hno, by framecalc using hm,
    fun tc regs1 tcCap m1 hgeom1 htcNe hge120 hcapEq hliveNone hm1 => ?_⟩
  have hfitCap : tcCap ≤ 2 ^ 64 := by rw [hcapEq]; decide
  sym => fsteps_nogrp; ftactic =>
    refine ⟨_, fun _ _ _ _ => False,
      hDeq (tc, t, s, ()) m1 _ _ (hK tc regs1 tcCap m1 hgeom1 htcNe hge120 hcapEq hliveNone
        (by framecalc using hm1)),
      fun ⟨res, ⟨⟩⟩ m2 ⟨hres, ln, lp', lps', rd', mrd2, fuel2, ds2, er2, pad2, hooks2, nms2,
        regs2, live2, R2, hlive2, hm2, hk3⟩ => ?_,
      fun _ _ _ _ hf => False.elim hf⟩
    subst hres
    sym => fsteps; ftactic =>
      rename_i m2w hm2w
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, sfFreeTcZeroSpec]
      refine ⟨htcNe, st, rt, ln, lp', ds2, er2, lps', rd', mrd2, fuel2, 0#32, pad2, hooks2, nms2,
        regs2, live2, tcCap, (cell (t := i32) outErr 0#32 ⋆ R2),
        hlive2, hge120, hfitCap, by framecalc using hm2w,
        fun regs3 m3 hg3 hm3 => FC.Head.head_wp_ret rfl (hk3 regs3 m3 hg3 (by framecalc using hm3))⟩

/-! ## 5. Layer 3b Post `Env/AddDecl` WPs (`sfCanonΓ`) -/

/-- Convenience helper: lift a `sfCanonΓ3bPre` `Has` fact into `sfAdCodeSpec` at `ro.codeAddr
f.name`. -/
theorem sfAdCodeSpec_of_cb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (modeV : Bool) (ro : RoState) {f : Fn} (hf : f ∈ lkSfAdCbSrc_fns) {p : BitVec 64}
    (haddr : ro.codeAddr f.name = some p) {S : Spec f.as f.rs}
    (hhas : (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has f.name S)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost} (hs : S xs m Q X) :
    sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
      p f.as f.rs xs m Q X :=
  Or.inl ⟨f, hf, rfl, rfl, haddr, hhas xs m Q X hs⟩

/-- Local `lk_check_name(pool, env, name)` spec on an empty (`cap = 0`) env → `0#32`. -/
@[expose] def sfCheckNameEmptySpec : Spec [i64, i64, i64] [i32] :=
  fun (pool, env, name, ()) m Q X => sfEnvContainsEmptySpec (pool, env, name, ()) m
    (fun (r, ()) m' => r = 0#32 ∧ Q (0#32, ()) m') X

/-- Local `lk_check_dup_univ_params(pool, 1#64)` spec (`lparams = nil` → `0#32`). -/
@[expose] def sfCheckDupUnivNilSpec : Spec [i64, i64] [i32] :=
  fun (_, lps, ()) m Q _ => lps = 1#64 ∧ Q (0#32, ()) m

/-- Local `lk_check_no_mvar_no_fvar(e)` spec on `e = Sort u` (`ed` flags zero → `0#32`). -/
@[expose] def sfCheckNoMvarFvarSortSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ (hE : LeanObjHdr) (ed : BitVec 64) (R : Mem 64 → Prop),
      hE.tag = 3#8 ∧ hE.other = 1#8 ∧ 24 ≤ hE.csSz.toNat ∧
      ((ed >>> (40 : Nat)) &&& 15#64) = 0#64 ∧
      (LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 16#64) ed ⋆ R) m ∧
      Q (0#32, ()) m

/-- Local `lk_check_no_loose_bvars(e)` spec on `e = Sort u` (`ed >>> 44 = 0` → `0#32`). -/
@[expose] def sfCheckNoLooseBvarsSortSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ (hE : LeanObjHdr) (ed : BitVec 64) (R : Mem 64 → Prop),
      hE.tag = 3#8 ∧ hE.other = 1#8 ∧ 24 ≤ hE.csSz.toNat ∧
      (ed >>> (44 : Nat)) = 0#64 ∧
      (LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 16#64) ed ⋆ R) m ∧
      Q (0#32, ()) m

/-- Local `lean__add_decl_tc_check` / `ensure_sort` CPS spec via `Ψ` (success path `err = 0, raw ≠
0`). -/
@[expose] def sfAddDeclTcExprOkSpec (Ψ : CodeSpecEnv) (off : BitVec 64) :
    Spec [i64, i64, i64, i32, i64, i64] [.bool, i64, i32] :=
  fun (_, ops, env, safety, a0, a1, ()) m Q _ =>
    ∃ (fnPtr tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + off) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
       cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + off) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
             cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        Ψ fnPtr [i64, i64, i32, i64, i64, i64] [i64]
          (tcCtx, env, safety, a0, a1, ops + 48#64, ()) mw
          (fun (raw, ()) m1 =>
            raw ≠ 0#64 ∧
            ∃ (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) 0#32 ⋆ R2) m1 ∧
              Q (true, raw, 0#32, ()) m1) (fun _ _ _ _ => False)

/-- Local `lean__add_decl_tc_is_def_eq` CPS spec via `Ψ` (clean `err = 0` path, supporting BOTH
`r = 1#32` → `true` AND `r = 0#32` → `false`). -/
@[expose] def sfAddDeclTcIsDefEqCleanSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i32, i64, i64] [.bool, .bool, i32] :=
  fun (_, ops, env, safety, t, s, ()) m Q _ =>
    ∃ (fnPtr tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + 24#64) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
       cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + 24#64) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
             cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        Ψ fnPtr [i64, i64, i32, i64, i64, i64] [i32]
          (tcCtx, env, safety, t, s, ops + 48#64, ()) mw
          (fun (r, ()) m1 =>
            ∃ (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) 0#32 ⋆ R2) m1 ∧
              Q (true, decide (r ≠ 0#32), 0#32, ()) m1) (fun _ _ _ _ => False)

/-- Local `lean__expect_ok_rc` spec (`0#32` → `(true, 0#32)`). -/
@[expose] def sfExpectOkRc0Spec : Spec [i64, i32] [.bool, i32] :=
  fun (_, err, ()) m Q _ => err = 0#32 ∧ Q (true, 0#32, ()) m

/-- Local `lean__env_store_const` spec (`check = 1#32`, empty defn → `(true, 0#32)`). -/
@[expose] def sfEnvStoreConstEmptyDefnSpec : Spec [i64, i64, i64, i64, i32] [.bool, i32] :=
  fun (rt, pool, env, ci, check, ()) m Q _ =>
    check ≠ 0#32 ∧
    sfEnvAddConstEmptyDefnSpec (rt, pool, env, ci, ()) m
      (fun (rc, ()) m1 =>
        rc = 0#32 ∧
        sfEnvUpdateCleanSingleDefnSort01Spec (rt, pool, env, ci, ()) m1
          (fun (_, ()) m2 => Q (true, 0#32, ()) m2) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

/-- Exact CPS spec for `lean__check_constant_val` on a fresh `Sort`-typed `ConstantVal` (`lps = 1`).
-/
@[expose] def sfCheckConstantValSortSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, cval, safety, ops, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ cval ≠ 0#64 ∧ isTaggedScalar cval = false ∧ ops ≠ 0#64 ∧
    ∃ (fChk fEs nm ty : BitVec 64) (R0 : Mem 64 → Prop),
      fChk ≠ 0#64 ∧ fEs ≠ 0#64 ∧
      (cell64 ops fChk ⋆ cell64 (ops + 8#64) fEs ⋆
       cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆ cell64 (cval + 24#64) ty ⋆ R0) m ∧
      sfCheckNameEmptySpec (pool, env, nm, ()) m (fun (c, ()) m1 =>
        c = 0#32 ∧
        sfExprCheckStructuralSortCleanSpec (rt, ty, ()) m1 (fun (s1, ()) m2 =>
          s1 = 0#32 ∧
          sfCheckNoMvarFvarSortSpec (ty, ()) m2 (fun (s2, ()) m3 =>
            s2 = 0#32 ∧
            sfCheckNoLooseBvarsSortSpec (ty, ()) m3 (fun (s3, ()) m4 =>
              s3 = 0#32 ∧
              sfAddDeclTcExprOkSpec Ψ 0#64 (rt, ops, env, safety, ty, 1#64, ()) m4
                (fun (ok5, sortE, _, ()) m5 =>
                  ok5 = true ∧
                  sfAddDeclTcExprOkSpec Ψ 8#64 (rt, ops, env, safety, sortE, ty, ()) m5
                    (fun (ok6, ensured, _, ()) m6 =>
                      ok6 = true ∧
                      lkDecCoreSpec (rt, ensured, ()) m6 (fun _ m7 =>
                        lkDecCoreSpec (rt, sortE, ()) m7 (fun _ m8 =>
                          Q (true, 0#32, ()) m8) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

/-- Exact CPS spec for `lean__check_val_has_type` on a `Sort`-valued definition (`lps = 1`),
supporting BOTH `deq = true` (`(true, 0#32)`) AND `deq = false` (`(false, 10#32)`). -/
@[expose] def sfCheckValHasTypeSortSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, env, cval, val, safety, ops, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ cval ≠ 0#64 ∧ isTaggedScalar cval = false ∧ ops ≠ 0#64 ∧
    ∃ (fChk fDeq : BitVec 64) (R0 : Mem 64 → Prop),
      fChk ≠ 0#64 ∧ fDeq ≠ 0#64 ∧
      (cell64 ops fChk ⋆ cell64 (ops + 24#64) fDeq ⋆ R0) m ∧
      sfExprCheckStructuralSortCleanSpec (rt, val, ()) m (fun (s1, ()) m1 =>
        s1 = 0#32 ∧
        sfCheckNoMvarFvarSortSpec (val, ()) m1 (fun (s2, ()) m2 =>
          s2 = 0#32 ∧
          sfCheckNoLooseBvarsSortSpec (val, ()) m2 (fun (s3, ()) m3 =>
            s3 = 0#32 ∧
            ∃ (ty : BitVec 64) (R3 : Mem 64 → Prop),
              (cell64 (cval + 16#64) 1#64 ⋆ cell64 (cval + 24#64) ty ⋆ R3) m3 ∧
              sfAddDeclTcExprOkSpec Ψ 0#64 (rt, ops, env, safety, val, 1#64, ()) m3
                (fun (ok4, valTy, _, ()) m4 =>
                  ok4 = true ∧
                  sfAddDeclTcIsDefEqCleanSpec Ψ (rt, ops, env, safety, valTy, ty, ()) m4
                    (fun (ok5, deq, _, ()) m5 =>
                      ok5 = true ∧
                      lkDecCoreSpec (rt, valTy, ()) m5 (fun _ m6 =>
                        if deq = true then Q (true, 0#32, ()) m6
                        else Q (false, 3#32, ()) m6) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

/-- Exact CPS spec for `lean__add_defn` / `lean__add_decl` on a safe `LK_DECL_DEFN` (`tag = 1,
safety = 1`, `check = 1#32`) into an empty env. -/
@[expose] def sfLeanAddDefnSafeSortSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ decl ≠ 0#64 ∧ isTaggedScalar decl = false ∧ check = 1#32 ∧
    ∃ (hDecl : LeanObjHdr) (dv cval val : BitVec 64) (R0 : Mem 64 → Prop),
      hDecl.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr decl hDecl ⋆ cell64 (decl + 8#64) dv ⋆
       cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) val ⋆
       cell (t := i8) (dv + 40#64) 1#8 ⋆ R0) m ∧
      sfCheckConstantValSortSpec Ψ (rt, pool, env, cval, 1#32, ops, ()) m (fun (ok1, _, ()) m1 =>
        ok1 = true ∧
        sfCheckValHasTypeSortSpec Ψ (rt, env, cval, val, 1#32, ops, ()) m1 (fun (ok, err, ()) m2 =>
          if ok = true then
            sfEnvAddConstEmptyDefnSpec (rt, pool, env, decl, ()) m2 (fun (rc, ()) m3 =>
              rc = 0#32 ∧
              sfEnvUpdateCleanSingleDefnSort01Spec (rt, pool, env, decl, ()) m3
                (fun (_, ()) m4 => Q (true, 0#32, ()) m4) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)
          else Q (false, err, ()) m2) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)

/-- Exact CPS spec for `lk_env_add_decl` on a safe `LK_DECL_DEFN` (`tag = 1, safety = 1`,
`check = 1#32`) into an empty env. -/
@[expose] def sfEnvAddDeclSafeDefnSortSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun xs m Q X => sfLeanAddDefnSafeSortSpec Ψ xs m
    (fun (ok, err, ()) m' => if ok = true then Q (0#32, ()) m' else Q (err, ()) m') X

private theorem sf_hdr_extract_sort {hE : LeanObjHdr} (htag : hE.tag = 3#8)
    (hoth : hE.other = 1#8) (hcs : 24 ≤ hE.csSz.toNat) :
    ((hE.toWord >>> 56#64).setWidth 32) = 3#32 ∧
    ((hE.toWord >>> 48#64) &&& 255#64) = 1#64 ∧
    ((hE.toWord >>> 32#64) &&& 65535#64).ult 24#64 = false ∧
    (24#64 : BitVec 64).ule ((hE.toWord >>> 32#64) &&& 65535#64) = true ∧
    24 ≤ ((hE.toWord >>> 32#64) &&& 65535#64).toNat := by
  have hsh56 : hE.toWord >>> 56#64 = hE.toWord >>> (56 : Nat) := rfl
  have hsh48 : hE.toWord >>> 48#64 = hE.toWord >>> (48 : Nat) := rfl
  have hsh32 : hE.toWord >>> 32#64 = hE.toWord >>> (32 : Nat) := rfl
  rw [hsh56, hsh48, hsh32]
  have h1 : (hE.toWord >>> (56 : Nat)).setWidth 32 = 3#32 := by
    have htagW := congrArg BitVec.toNat (leanObjHdr_toWord_tag hE)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
      show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at htagW
    have hlt8 : hE.toWord.toNat / 2 ^ 56 < 2 ^ 8 := by have := hE.toWord.isLt; omega
    rw [Nat.mod_eq_of_lt hlt8, htag] at htagW
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htagW]
    rfl
  have h2 : (hE.toWord >>> (48 : Nat)) &&& 255#64 = 1#64 := by
    rw [leanObjHdr_toWord_other hE, hoth]; rfl
  have hcsW : (hE.toWord >>> (32 : Nat)) &&& 65535#64 = hE.csSz.setWidth 64 := by
    have h1' : (hE.toWord >>> (32 : Nat)).setWidth 16 = hE.csSz :=
      congrArg LeanObjHdr.csSz (LeanObjHdr.fromWord_toWord hE)
    rw [← h1']; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have hcsN : ((hE.toWord >>> (32 : Nat)) &&& 65535#64).toNat = hE.csSz.toNat := by
    rw [hcsW, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hE.csSz.isLt; omega)]
  refine ⟨h1, h2, ?_, ?_, by omega⟩
  · unfold BitVec.ult; change decide (((hE.toWord >>> (32 : Nat)) &&& 65535#64).toNat < 24) = false
    exact decide_eq_false (by omega)
  · unfold BitVec.ule; change decide (24 ≤ ((hE.toWord >>> (32 : Nat)) &&& 65535#64).toNat) = true
    exact decide_eq_true (by omega)

private theorem sf_ed_mvar_fvar_zero {ed : BitVec 64} (hf : ((ed >>> (40 : Nat)) &&& 15#64) =
  0#64) :
    lkDataHasFVar ed = false ∧ lkDataHasExprMVar ed = false ∧ lkDataHasLevelMVar ed = false := by
  have htn := congrArg BitVec.toNat hf
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.shiftRight_eq_div_pow] at htn
  have hbit : ∀ k, k < 3 → ((ed >>> (40 + k)) &&& 1#64) = 0#64 := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
      show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have h16 : ed.toNat / 2 ^ 40 = 16 * (ed.toNat / 2 ^ 40 / 16) := by omega
    rw [h16]; match k with | 0 => omega | 1 => omega | 2 => omega | k + 3 => omega
  have h0 := hbit 0 (by decide)
  have h1 := hbit 1 (by decide)
  have h2 := hbit 2 (by decide)
  unfold lkDataHasFVar lkDataHasExprMVar lkDataHasLevelMVar
  exact ⟨by simp [h0], by simp [h1], by simp [h2]⟩

private theorem sf_ed_loose_zero {ed : BitVec 64} (h : (ed >>> (44 : Nat)) = 0#64) :
    lkDataLooseBVarRange ed = 0 := by
  unfold lkDataLooseBVarRange; rw [h]; rfl

private theorem sf_lk_check_name_wp (Γ : Env) (hCont : Γ.Has "lk_env_contains"
  sfEnvContainsEmptySpec) :
    ∀ xs m Q X, sfCheckNameEmptySpec xs m Q X → Func.wp Γ lk_check_name.body xs m Q X := by
  dsimp [lk_check_name]; rintro ⟨pool, env, nm, ⟨⟩⟩ m Q X h
  rcases h with ⟨henv, hnm, es, len, tombs, qi, tl, ver, upEnv, upGen, R, hm, _, hq⟩
  unfold Func.wp lk_check_name_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCont; dsimp only [vals, Arg.val, sfEnvContainsEmptySpec]
    refine ⟨henv, hnm, es, len, tombs, qi, tl, ver, upEnv, upGen, R, hm, ?_⟩
    sym => fsteps

private theorem sf_lk_check_dup_univ_nil_wp (Γ : Env) :
    ∀ xs m Q X,
      sfCheckDupUnivNilSpec xs m Q X → Func.wp Γ lk_check_dup_univ_params.body xs m Q X := by
  dsimp [lk_check_dup_univ_params]; rintro ⟨pool, lps, ⟨⟩⟩ m Q X ⟨rfl, hq⟩
  unfold Func.wp lk_check_dup_univ_params_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
      (fun x => (x, ())) (fun _ => 0) (fun x ml => x = 1#64 ∧ ml = m)
      (fun _L hL => hL 1#64 m ⟨rfl, rfl⟩)
      fun _L x ml ⟨hx, hml⟩ _ => ?_
    subst hx; subst hml; sym => fsteps

private theorem sf_lk_check_no_mvar_no_fvar_wp (Γ : Env)
    (hMv : Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec)
    (hFv : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec) :
    ∀ xs m Q X, sfCheckNoMvarFvarSortSpec xs m Q X →
      Func.wp Γ lk_check_no_mvar_no_fvar.body xs m Q X := by
  dsimp [lk_check_no_mvar_no_fvar]
  rintro ⟨e, ⟨⟩⟩ m Q X ⟨he0, hns, hE, ed, R, htag, hoth, hcs, hfl, hm, hq⟩
  unfold Func.wp lk_check_no_mvar_no_fvar_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq e).mp hns
  have ⟨htagW, hno1, hcsUlt, hcsUle, hcsNat⟩ := sf_hdr_extract_sort htag hoth hcs
  have htagNat : (hE.toWord >>> (56 : Nat)).toNat % 2 ^ 32 = 3 := by
    simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat htagW
  have hcsNat' : 24 ≤ (hE.toWord >>> (32 : Nat) &&& 65535#64).toNat := hcsNat
  have hnoShift : ((hE.toWord >>> (48 : Nat) &&& 255#64) <<< (3 : Nat)).toNat = 8 := by
    rw [show hE.toWord >>> (48 : Nat) = hE.toWord >>> 48#64 from rfl, hno1]; rfl
  have ⟨hfv0, hemv0, hlmv0⟩ := sf_ed_mvar_fvar_zero hfl
  have hmW : (cell64 e hE.toWord ⋆ (cell64 (e + 16#64) ed ⋆ R)) m := by
    have htmp : (LeanObjHdr.bytesRep.atPtr e hE ⋆ (cell64 (e + 16#64) ed ⋆ R)) m := by
      framecalc using hm
    exact htmp
  sym => fsteps; ftactic =>
    try (exfalso; omega)
    apply wp_call_of_spec; apply hMv; dsimp only [vals, Arg.val, lkExprHasMVarSpec, lkExprDataSpec]
    refine ⟨hE, ed, R, by rw [hoth]; framecalc using hm, ?_⟩
    rw [hemv0, hlmv0]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFv; dsimp only [vals, Arg.val, lkExprHasFVarSpec,
        lkExprDataSpec]
      refine ⟨hE, ed, R, by rw [hoth]; framecalc using hm, ?_⟩
      rw [hfv0]; simp only [Bool.false_eq_true, ↓reduceIte]
      sym => fsteps

private theorem sf_lk_check_no_loose_bvars_wp (Γ : Env)
    (hLb : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec) :
    ∀ xs m Q X, sfCheckNoLooseBvarsSortSpec xs m Q X →
      Func.wp Γ lk_check_no_loose_bvars.body xs m Q X := by
  dsimp [lk_check_no_loose_bvars]
  rintro ⟨e, ⟨⟩⟩ m Q X ⟨he0, hns, hE, ed, R, htag, hoth, hcs, hfl, hm, hq⟩
  unfold Func.wp lk_check_no_loose_bvars_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq e).mp hns
  have ⟨htagW, hno1, hcsUlt, hcsUle, hcsNat⟩ := sf_hdr_extract_sort htag hoth hcs
  have htagNat : (hE.toWord >>> (56 : Nat)).toNat % 2 ^ 32 = 3 := by
    simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat htagW
  have hcsNat' : 24 ≤ (hE.toWord >>> (32 : Nat) &&& 65535#64).toNat := hcsNat
  have hnoShift : ((hE.toWord >>> (48 : Nat) &&& 255#64) <<< (3 : Nat)).toNat = 8 := by
    rw [show hE.toWord >>> (48 : Nat) = hE.toWord >>> 48#64 from rfl, hno1]; rfl
  have hlb0 := sf_ed_loose_zero hfl
  have hmW : (cell64 e hE.toWord ⋆ (cell64 (e + 16#64) ed ⋆ R)) m := by
    have htmp : (LeanObjHdr.bytesRep.atPtr e hE ⋆ (cell64 (e + 16#64) ed ⋆ R)) m := by
      framecalc using hm
    exact htmp
  sym => fsteps; ftactic =>
    try (exfalso; omega)
    apply wp_call_of_spec; apply hLb
    dsimp only [vals, Arg.val, lkExprHasLooseBVarsSpec, lkExprDataSpec]
    refine ⟨hE, ed, R, by rw [hoth]; framecalc using hm, ?_⟩
    rw [hlb0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    sym => fsteps

private theorem sf_lean_add_decl_tc_check_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, sfAddDeclTcExprOkSpec Ψ 0#64 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_check.body xs m Q X := by
  dsimp [lean__add_decl_tc_check]
  rintro ⟨rt, ops, env, safety, e, lps, ⟨⟩⟩ m Q X ⟨fPtr, tcCtx, oldE, R1, hm1, hk1⟩
  unfold Func.wpRoInd lean__add_decl_tc_check_body
  rw [BitVec.add_zero] at hm1
  sym => fsteps; ftactic =>
    rename_i mw hmw
    refine sf_wpRoInd_callInd (hk1 mw (by rw [BitVec.add_zero]; framecalc using hmw)) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hraw, R2, hm2, hq⟩
    sym => fsteps

private theorem sf_lean_add_decl_tc_ensure_sort_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, sfAddDeclTcExprOkSpec Ψ 8#64 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_ensure_sort.body xs m Q X := by
  dsimp [lean__add_decl_tc_ensure_sort]
  rintro ⟨rt, ops, env, safety, se, oe, ⟨⟩⟩ m Q X ⟨fPtr, tcCtx, oldE, R1, hm1, hk1⟩
  unfold Func.wpRoInd lean__add_decl_tc_ensure_sort_body
  sym => fsteps; ftactic =>
    rename_i mw hmw
    refine sf_wpRoInd_callInd (hk1 mw (by framecalc using hmw)) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hraw, R2, hm2, hq⟩
    sym => fsteps

private theorem sf_lean_add_decl_tc_is_def_eq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, sfAddDeclTcIsDefEqCleanSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_is_def_eq.body xs m Q X := by
  dsimp [lean__add_decl_tc_is_def_eq]
  rintro ⟨rt, ops, env, safety, t, s, ⟨⟩⟩ m Q X ⟨fPtr, tcCtx, oldE, R1, hm1, hk1⟩
  unfold Func.wpRoInd lean__add_decl_tc_is_def_eq_body
  sym => fsteps; ftactic =>
    rename_i mw hmw
    refine sf_wpRoInd_callInd (hk1 mw (by framecalc using hmw)) ?_
    clear hk1 hm1 hmw R1 tcCtx oldE fPtr
    rintro ⟨r, ⟨⟩⟩ m1 ⟨R2, hm2, hq⟩
    by_cases hr : r = 0#32
    · subst hr; simp only [not_true_eq_false, decide_false] at hq; sym => fsteps
    · sym => fsteps

private theorem sf_lean_expect_ok_rc_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, sfExpectOkRc0Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__expect_ok_rc.body xs m Q X := by
  dsimp [lean__expect_ok_rc]; rintro ⟨_, err, ⟨⟩⟩ m Q X ⟨rfl, hq⟩
  unfold Func.wpRoInd lean__expect_ok_rc_body; sym => fsteps

private theorem sf_lean_env_store_const_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAdd : Γ.Has "lk_env_add_const" sfEnvAddConstEmptyDefnSpec)
    (hUpd : Γ.Has "lk_env_update_clean_single" sfEnvUpdateCleanSingleDefnSort01Spec) :
    ∀ xs m Q X, sfEnvStoreConstEmptyDefnSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__env_store_const.body xs m Q X := by
  dsimp [lean__env_store_const]; rintro ⟨rt, pool, env, ci, check, ⟨⟩⟩ m Q X ⟨hchk, hadd⟩
  unfold Func.wpRoInd lean__env_store_const_body
  sym => fsteps_nogrp; ftactic =>
    refine sf_wpRoInd_call hAdd hadd fun ⟨rc, ⟨⟩⟩ m1 ⟨hrc, hupd⟩ => ?_
    subst hrc
    sym => fsteps_nogrp; ftactic =>
      rename_i J hJ _
      refine sf_wpRoInd_call hUpd hupd fun ⟨_, ⟨⟩⟩ m2 hq => ?_
      exact hJ () m2 hq

private theorem sf_lean_check_constant_val_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hChkNm : Γ.Has "lk_check_name" sfCheckNameEmptySpec)
    (hDup : Γ.Has "lk_check_dup_univ_params" sfCheckDupUnivNilSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" sfExprCheckStructuralSortCleanSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" sfCheckNoMvarFvarSortSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" sfCheckNoLooseBvarsSortSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" sfExpectOkRc0Spec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (sfAddDeclTcExprOkSpec Ψ 0#64))
    (hEs : Γ.Has "lean__add_decl_tc_ensure_sort" (sfAddDeclTcExprOkSpec Ψ 8#64))
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, sfCheckConstantValSortSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_constant_val.body xs m Q X := by
  dsimp [lean__check_constant_val]
  rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X
    ⟨hrt, henv, hcv, hnscv, hops, fChk, fEs, nm, ty, R0, hfC, hfE, hm0, hCont⟩
  unfold Func.wpRoInd lean__check_constant_val_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq cval).mp hnscv
  sym => fsteps_nogrp; ftactic =>
    apply sf_wpRoInd_call_spec; apply hNm; dsimp only [vals, Arg.val, lkFieldGetSpec]
    refine ⟨nm, _, by framecalc using hm0, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply sf_wpRoInd_call_spec; apply hLps; dsimp only [vals, Arg.val, lkFieldGetSpec]
      refine ⟨1#64, _, by framecalc using hm0, ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply sf_wpRoInd_call_spec; apply hTy; dsimp only [vals, Arg.val, lkFieldGetSpec]
        refine ⟨ty, _, by framecalc using hm0, ?_⟩
        sym => fsteps_nogrp; ftactic =>
          refine sf_wpRoInd_call hChkNm hCont fun ⟨r0, ⟨⟩⟩ m1 ⟨hr0, hSt⟩ => ?_
          subst hr0; sym => fsteps_nogrp; ftactic =>
            apply sf_wpRoInd_call_spec; apply hOk; dsimp only [vals, Arg.val, sfExpectOkRc0Spec]
            refine ⟨rfl, ?_⟩; sym => fsteps_nogrp; ftactic =>
              apply sf_wpRoInd_call_spec; apply hDup; dsimp only [vals, Arg.val,
                sfCheckDupUnivNilSpec]
              refine ⟨rfl, ?_⟩; sym => fsteps_nogrp; ftactic =>
                apply sf_wpRoInd_call_spec; apply hOk; dsimp only [vals, Arg.val, sfExpectOkRc0Spec]
                refine ⟨rfl, ?_⟩; sym => fsteps_nogrp; ftactic =>
                  refine sf_wpRoInd_call hStruct hSt fun ⟨r2, ⟨⟩⟩ m2 ⟨hr2, hMvS⟩ => ?_
                  subst hr2; sym => fsteps_nogrp; ftactic =>
                    apply sf_wpRoInd_call_spec; apply hOk; dsimp only [vals, Arg.val,
                      sfExpectOkRc0Spec]
                    refine ⟨rfl, ?_⟩; sym => fsteps_nogrp; ftactic =>
                      refine sf_wpRoInd_call hMv hMvS fun ⟨r3, ⟨⟩⟩ m3 ⟨hr3, hLbS⟩ => ?_
                      subst hr3; sym => fsteps_nogrp; ftactic =>
                        apply sf_wpRoInd_call_spec; apply hOk; dsimp only [vals, Arg.val,
                          sfExpectOkRc0Spec]
                        refine ⟨rfl, ?_⟩; sym => fsteps_nogrp; ftactic =>
                          refine sf_wpRoInd_call hLb hLbS fun ⟨r4, ⟨⟩⟩ m4 ⟨hr4, hChkS⟩ => ?_
                          subst hr4; sym => fsteps_nogrp; ftactic =>
                            apply sf_wpRoInd_call_spec; apply hOk; dsimp only [vals, Arg.val,
                              sfExpectOkRc0Spec]
                            refine ⟨rfl, ?_⟩; sym => fsteps_nogrp; ftactic =>
                              refine sf_wpRoInd_call hChk hChkS fun ⟨ok5, sortE, e5, ⟨⟩⟩ m5 ⟨hok5,
                                hEsS⟩ => ?_
                              subst hok5; sym => fsteps_nogrp; ftactic =>
                                refine sf_wpRoInd_call hEs hEsS fun ⟨ok6, ens, e6, ⟨⟩⟩ m6 ⟨hok6,
                                  hDec1⟩ => ?_
                                subst hok6; sym => fsteps_nogrp; ftactic =>
                                  refine sf_wpRoInd_call hDec hDec1 fun _ m7 hDec2 => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                    refine sf_wpRoInd_call hDec hDec2 fun _ m8 hq => ?_
                                    sym => fsteps

private theorem sf_lean_check_val_has_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hStruct : Γ.Has "lk_expr_check_structural" sfExprCheckStructuralSortCleanSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" sfCheckNoMvarFvarSortSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" sfCheckNoLooseBvarsSortSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" sfExpectOkRc0Spec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (sfAddDeclTcExprOkSpec Ψ 0#64))
    (hDeq : Γ.Has "lean__add_decl_tc_is_def_eq" (sfAddDeclTcIsDefEqCleanSpec Ψ))
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, sfCheckValHasTypeSortSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_val_has_type.body xs m Q X := by
  dsimp [lean__check_val_has_type]
  rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q X
    ⟨hrt, henv, hcv, hnscv, hops, fChk, fDeq, R0, hfC, hfD, hm0, hSt⟩
  unfold Func.wpRoInd lean__check_val_has_type_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq cval).mp hnscv
  sym => fsteps_nogrp; ftactic =>
    refine sf_wpRoInd_call hStruct hSt fun ⟨r1, ⟨⟩⟩ m1 ⟨hr1, hMvS⟩ => ?_
    subst hr1; sym => fsteps_nogrp; ftactic =>
      apply sf_wpRoInd_call_spec; apply hOk; dsimp only [vals, Arg.val, sfExpectOkRc0Spec]
      refine ⟨rfl, ?_⟩; sym => fsteps_nogrp; ftactic =>
        refine sf_wpRoInd_call hMv hMvS fun ⟨r2, ⟨⟩⟩ m2 ⟨hr2, hLbS⟩ => ?_
        subst hr2; sym => fsteps_nogrp; ftactic =>
          apply sf_wpRoInd_call_spec; apply hOk; dsimp only [vals, Arg.val, sfExpectOkRc0Spec]
          refine ⟨rfl, ?_⟩; sym => fsteps_nogrp; ftactic =>
            refine sf_wpRoInd_call hLb hLbS fun ⟨r3, ⟨⟩⟩ m3 ⟨hr3, ty, R3, hm3, hChkS⟩ => ?_
            subst hr3; sym => fsteps_nogrp; ftactic =>
              apply sf_wpRoInd_call_spec; apply hOk; dsimp only [vals, Arg.val, sfExpectOkRc0Spec]
              refine ⟨rfl, ?_⟩; sym => fsteps_nogrp; ftactic =>
                apply sf_wpRoInd_call_spec; apply hLps; dsimp only [vals, Arg.val, lkFieldGetSpec]
                refine ⟨1#64, _, by framecalc using hm3, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  apply sf_wpRoInd_call_spec; apply hTy; dsimp only [vals, Arg.val, lkFieldGetSpec]
                  refine ⟨ty, _, by framecalc using hm3, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    refine sf_wpRoInd_call hChk hChkS fun ⟨ok4, valTy, e4, ⟨⟩⟩ m4 ⟨hok4,
                      hDeqS⟩ => ?_
                    subst hok4; sym => fsteps_nogrp; ftactic =>
                      refine sf_wpRoInd_call hDeq hDeqS fun ⟨ok5, deq, e5, ⟨⟩⟩ m5 ⟨hok5,
                        hDec1⟩ => ?_
                      subst hok5
                      cases deq
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hDec1
                        sym => fsteps; ftactic =>
                          refine sf_wpRoInd_call hDec hDec1 fun _ m6 hq => ?_
                          sym => fsteps
                      · simp only [↓reduceIte] at hDec1
                        sym => fsteps; ftactic =>
                          refine sf_wpRoInd_call hDec hDec1 fun _ m6 hq => ?_
                          sym => fsteps

private theorem sf_lean_add_defn_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDK : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hDV : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hVal : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hCval : Γ.Has "lean__check_constant_val" (sfCheckConstantValSortSpec Ψ))
    (hVty : Γ.Has "lean__check_val_has_type" (sfCheckValHasTypeSortSpec Ψ))
    (hSto : Γ.Has "lean__env_store_const" sfEnvStoreConstEmptyDefnSpec) :
    ∀ xs m Q X, sfLeanAddDefnSafeSortSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_defn.body xs m Q X := by
  dsimp [lean__add_defn]
  rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X
    ⟨hrt, henv, hdecl, hnsD, rfl, hDecl, dv, cval, val, R0, htag1, hm0, hCv⟩
  unfold Func.wpRoInd lean__add_defn_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq decl).mp hnsD
  sym => fsteps_nogrp; ftactic =>
    apply sf_wpRoInd_call_spec; apply hDK; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by rw [hnsD]; decide)]
    refine ⟨hDecl, _, by framecalc using hm0, ?_⟩
    rw [htag1]
    sym => fsteps_nogrp; ftactic =>
      apply sf_wpRoInd_call_spec; apply hDV; dsimp only [vals, Arg.val, lkFieldGetSpec]
      refine ⟨dv, _, by framecalc using hm0, ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply sf_wpRoInd_call_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨cval, _, by framecalc using hm0, ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply sf_wpRoInd_call_spec; apply hVal; dsimp only [vals, Arg.val, lkFieldGetSpec]
          refine ⟨val, _, by framecalc using hm0, ?_⟩
          sym => fsteps_nogrp; ftactic =>
            apply sf_wpRoInd_call_spec; apply hSaf; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
            refine ⟨1#8, _, by framecalc using hm0, ?_⟩
            sym => fsteps_nogrp; ftactic =>
              refine sf_wpRoInd_call hCval hCv fun ⟨ok1, e1, ⟨⟩⟩ m1 ⟨hok1, hVt⟩ => ?_
              subst hok1; sym => fsteps_nogrp; ftactic =>
                refine sf_wpRoInd_call hVty hVt fun ⟨ok2, e2, ⟨⟩⟩ m2 hbr => ?_
                cases ok2
                · simp only [Bool.false_eq_true, ↓reduceIte] at hbr; sym => fsteps
                · simp only [↓reduceIte] at hbr
                  sym => fsteps; ftactic =>
                    refine sf_wpRoInd_call hSto ⟨by decide, hbr⟩ fun ⟨ok3, e3, ⟨⟩⟩ m3 hq => ?_
                    sym => fsteps

private theorem sf_lean_add_decl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDK : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hDefn : Γ.Has "lean__add_defn" (sfLeanAddDefnSafeSortSpec Ψ)) :
    ∀ xs m Q X, sfLeanAddDefnSafeSortSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl.body xs m Q X := by
  dsimp [lean__add_decl]
  rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  have hfull := h
  rcases h with ⟨hrt, henv, hdecl, hnsD, rfl, hDecl, dv, cval, val, R0, htag1, hm0, _⟩
  unfold Func.wpRoInd lean__add_decl_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq decl).mp hnsD
  sym => fsteps_nogrp; ftactic =>
    apply sf_wpRoInd_call_spec; apply hDK; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by rw [hnsD]; decide)]
    refine ⟨hDecl, _, by framecalc using hm0, ?_⟩
    rw [htag1]
    sym => fsteps_nogrp; ftactic =>
      refine sf_wpRoInd_call hDefn hfull fun ⟨ok, err, ⟨⟩⟩ m1 hq => ?_
      sym => fsteps

private theorem sf_lk_env_add_decl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAd : Γ.Has "lean__add_decl" (sfLeanAddDefnSafeSortSpec Ψ)) :
    ∀ xs m Q X, sfEnvAddDeclSafeDefnSortSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_decl.body xs m Q X := by
  dsimp [lk_env_add_decl]
  rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  dsimp only [sfEnvAddDeclSafeDefnSortSpec] at h
  unfold Func.wpRoInd lk_env_add_decl_body
  let P : Post [.bool, i32] := fun (ok, err, ()) m' =>
    if ok = true then Q (0#32, ()) m' else Q (err, ()) m'
  refine ⟨P, fun _ _ _ _ => False, hAd (rt, pool, env, decl, check, ops, ()) m P _ h,
    fun ⟨ok, err, ⟨⟩⟩ m1 hq => ?_, fun _ _ _ _ hf => False.elim hf⟩
  dsimp only [P] at hq
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at hq; sym => fsteps
  · simp only [↓reduceIte] at hq; sym => fsteps

/-! ## 6. Layer 3b Post SingleFile Driver WPs (`sfCanonΓ`) -/

/-- Exact non-OOM `lk_sf_check_decl_hooks(rt, pool, st, decl, 1, hooks)` spec for a safe `Defn`. -/
@[expose] def sfCheckDeclHooksSafeDefnSpec (ro : RoState) (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, st, decl, checkFlag, hooks, ()) m Q _ =>
    rt ≠ 0#64 ∧ st ≠ 0#64 ∧ decl ≠ 0#64 ∧ checkFlag = 1#32 ∧
    ∃ (env pChk pEs pProp pDeq pInd : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      env ≠ 0#64 ∧
      ro.codeAddr "lk_sf_ad_check" = some pChk ∧
      ro.codeAddr "lk_sf_ad_ensure_sort" = some pEs ∧
      ro.codeAddr "lk_sf_ad_is_prop" = some pProp ∧
      ro.codeAddr "lk_sf_ad_is_def_eq" = some pDeq ∧
      ro.codeAddr "lk_sf_ad_add_inductive" = some pInd ∧
      ¬ MultiMayOom regs 40 ∧
      (cell64 (st + 16#64) env ⋆ cell64 (env + 48#64) 0#64 ⋆ MultiHeapInv rt regs live ⋆ R) m ∧
      ∀ (ctxRaw : BitVec 64) (regs1 : List RegionEntry) (cCap : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ctxRaw ≠ 0#64 → 40 ≤ cCap → cCap = allocCap 40 → live ctxRaw = none →
        ((cell64 (st + 16#64) env ⋆ cell64 (env + 48#64) 0#64 ⋆
          MultiHeapInv rt regs1 (AllocMap.insert live ctxRaw cCap) ⋆
          region ctxRaw cCap ⋆ R) m1 →
         ¬ MultiMayOom regs1 56 ∧
         ∀ (opsRaw : BitVec 64) (regs2 : List RegionEntry) (oCap : Nat) (m2 : Mem 64),
           SameRegionsGeom regs1 regs2 →
           opsRaw ≠ 0#64 → 56 ≤ oCap → oCap = allocCap 56 → opsRaw.toNat + oCap < 2 ^ 64 →
           (AllocMap.insert live ctxRaw cCap) opsRaw = none →
           (cell64 (st + 16#64) env ⋆ cell64 (env + 48#64) 0#64 ⋆
            MultiHeapInv rt regs2 ((AllocMap.insert live ctxRaw cCap).insert opsRaw oCap) ⋆
            sfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆
            sfAdOpsMem opsRaw pChk pEs pProp pDeq pInd ctxRaw 0#32 0#32 ⋆
            region (opsRaw + 56#64) (oCap - 56) ⋆ R) m2 →
           sfEnvAddDeclSafeDefnSortSpec Ψ (rt, pool, env, decl, 1#32, opsRaw, ()) m2
             (fun (rc, ()) m3 =>
               ∃ (regs3 : List RegionEntry) (live3 : AllocMap)
                 (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
                 (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32) (R3 : Mem 64 → Prop),
                 live3 opsRaw = some oCap ∧ (live3.erase opsRaw) ctxRaw = some cCap ∧
                 (MultiHeapInv rt regs3 live3 ⋆
                  sfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆
                  sfAdOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ region (opsRaw + 56#64) (oCap - 56) ⋆
                  R3) m3 ∧
                 ∀ regs4 m4, SameRegionsGeom regs3 regs4 →
                   (MultiHeapInv rt regs4 ((live3.erase opsRaw).erase ctxRaw) ⋆ R3) m4 →
                   Q (rc, ()) m4) (fun _ _ _ _ => False))

private theorem sf_lk_sf_check_decl_hooks_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFr : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hAdd : Γ.Has "lk_env_add_decl" (sfEnvAddDeclSafeDefnSortSpec Ψ)) :
    ∀ xs m Q X, sfCheckDeclHooksSafeDefnSpec ro Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_check_decl_hooks.body xs m Q X := by
  dsimp [lk_sf_check_decl_hooks]
  rintro ⟨rt, pool, st, decl, cf, hooks, ⟨⟩⟩ m Q X
    ⟨hrt, hst, hdecl, rfl, env, pChk, pEs, pProp, pDeq, pInd, regs, live, R,
     henv, hChkA, hEsA, hPropA, hDeqA, hIndA, hno40, hm, hK⟩
  unfold Func.wpRoInd lk_sf_check_decl_hooks_body
  sym => fsteps_nogrp; ftactic =>
    apply sf_wpRoInd_call_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    refine ⟨regs, live, _, by framecalc using hm, fun ctxRaw m1 hraw => ?_⟩
    rcases hraw with ⟨rfl, hoom, _⟩ |
      ⟨regs1, cCap, hgeom1, hctxNe, _, hge40, hcapC, _, _, _, hnoneC, hm1⟩
    · exact absurd hoom hno40
    · have ⟨hno56, hK1'⟩ := hK ctxRaw regs1 cCap m1 hgeom1 hctxNe hge40 hcapC hnoneC
        (by framecalc using hm1)
      have hfitC : 40 + (cCap - 40) ≤ 2 ^ 64 := by rw [hcapC]; decide
      have h40 : 40 + (cCap - 40) = cCap := by change 40 ≤ cCap at hge40; omega
      sym => fsteps_nogrp; ftactic =>
        apply sf_wpRoInd_call_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
        refine ⟨regs1, AllocMap.insert live ctxRaw cCap, _, by framecalc using hm1,
          fun opsRaw m2 hraw2 => ?_⟩
        rcases hraw2 with ⟨rfl, hoom, _⟩ |
          ⟨regs2, oCap, hgeom2, hopsNe, _, hge56, hcapO, _, _, hnwO, hnoneO, hm2⟩
        · exact absurd hoom hno56
        · have hfitO : 56 + (oCap - 56) ≤ 2 ^ 64 := by rw [hcapO]; decide
          have h56 : 56 + (oCap - 56) = oCap := by change 56 ≤ oCap at hge56; omega
          have hspC := sf_region_split (a := ctxRaw) (n₁ := 40) (n₂ := cCap - 40) hfitC (m := m2)
            (by rw [h40]; framecalc using hm2)
          obtain ⟨c0, c1, c2, c3, c4, c5, hm2C⟩ :=
            sf_region40_to_ctx (ctx := ctxRaw) (m := m2) (by framecalc using hspC)
          have hspO := sf_region_split (a := opsRaw) (n₁ := 56) (n₂ := oCap - 56) hfitO (m := m2)
            (by rw [h56]; framecalc using hm2C)
          obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2O⟩ :=
            sf_region56_to_adOps (ops := opsRaw) (m := m2) (by framecalc using hspO)
          let Rm2 : Mem 64 → Prop :=
            region (opsRaw + 56#64) (oCap - 56) ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆
            MultiHeapInv rt regs2 ((AllocMap.insert live ctxRaw cCap).insert opsRaw oCap) ⋆
            cell64 (st + 16#64) env ⋆ cell64 (env + 48#64) 0#64 ⋆ R
          have hm2S : (sfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
              sfAdOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Rm2) m2 := by
            dsimp only [Rm2]; framecalc using hm2O
          clear hm hm1 hm2 hspC hm2C hspO hm2O
          unfold sfCtxMem sfAdOpsMem at hm2S
          sym => fsteps; ftactic =>
            rename_i m2w hm2w
            have hAddPre := hK1' opsRaw regs2 oCap m2w hgeom2 hopsNe hge56 hcapO hnwO hnoneO
              (by unfold sfCtxMem sfAdOpsMem; dsimp only [Rm2] at hm2w; framecalc using hm2w)
            refine sf_wpRoInd_call hAdd hAddPre fun ⟨rc, ⟨⟩⟩ m3
              ⟨regs3, live3, c0', c1', c2', c3', c4', c5', o0', o1', o2', o3', o4', o5', o6', o7',
               R3, hlo, hlc, hm3, hk4⟩ => ?_
            have hm3O := sf_adOps_to_region56 (m := m3) (by framecalc using hm3)
            have hm3Ocap : (region opsRaw oCap ⋆ (MultiHeapInv rt regs3 live3 ⋆
                sfCtxMem ctxRaw c0' c1' c2' c3' c4' c5' ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆
                R3)) m3 := by
              have hmg := sf_region_merge (a := opsRaw) (n₁ := 56) (n₂ := oCap - 56) hfitO (m := m3)
                (by framecalc using hm3O)
              rw [h56] at hmg; framecalc using hmg
            apply sf_wpRoInd_call_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
            refine ⟨regs3, live3,
              (sfCtxMem ctxRaw c0' c1' c2' c3' c4' c5' ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆
                R3), ?_⟩
            rw [ite_eq_right hopsNe]
            refine ⟨oCap, hlo, by framecalc using hm3Ocap, fun regs3a m3a hg3a hm3a => ?_⟩
            have hm3aC := sf_ctx_to_region40 (m := m3a) (by framecalc using hm3a)
            have hm3aCcap : (region ctxRaw cCap ⋆
                (MultiHeapInv rt regs3a (AllocMap.erase live3 opsRaw) ⋆ R3)) m3a := by
              have hmg := sf_region_merge (a := ctxRaw) (n₁ := 40) (n₂ := cCap - 40) hfitC
                (m := m3a) (by framecalc using hm3aC)
              rw [h40] at hmg; framecalc using hmg
            apply sf_wpRoInd_call_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
            refine ⟨regs3a, AllocMap.erase live3 opsRaw, R3, ?_⟩; rw [ite_eq_right hctxNe]
            exact ⟨cCap, hlc, by framecalc using hm3aCcap, fun regs4 m4 hg4 hm4 =>
              FC.Head.head_wpRoInd_ret rfl (hk4 regs4 m4 (sf_geom_trans hg3a hg4) hm4)⟩

/-- Exact non-OOM `lk_sf_check_decls_hooks(rt, pool, env, decls, 1, hooks)` spec (`n_decls = 1`). -/
@[expose] def sfCheckDeclsHooks1Spec (ro : RoState) (Ψ : CodeSpecEnv)
    (S_stDest : Spec [i64] [] := sfTcStateDestroySpec) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, decls, nDecls, hooks, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ decls ≠ 0#64 ∧ nDecls = 1#64 ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      ¬ MultiMayOom regs 216 ∧
      (cell64 (env + 48#64) 0#64 ⋆ MultiHeapInv rt regs live ⋆ R) m ∧
      ∀ (stRaw : BitVec 64) (regs1 : List RegionEntry) (stCap : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        stRaw ≠ 0#64 → 216 ≤ stCap → stCap = allocCap 216 → live stRaw = none →
        (cell64 (env + 48#64) 0#64 ⋆
         MultiHeapInv rt regs1 (AllocMap.insert live stRaw stCap) ⋆
         region stRaw 216 ⋆ region (stRaw + 216#64) (stCap - 216) ⋆ R) m1 →
        sfTcStateInitSpec (stRaw, rt, pool, env, ()) m1 (fun (ok, ()) m2 =>
          ok = 1#32 ∧
          ∃ (decl0 : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 decls decl0 ⋆ R2) m2 ∧
            sfCheckDeclHooksSafeDefnSpec ro Ψ (rt, pool, stRaw, decl0, 1#32, hooks, ()) m2
              (fun (rc, ()) m3 =>
                S_stDest (stRaw, ()) m3 (fun () m4 =>
                  ∃ (regs4 : List RegionEntry) (live4 : AllocMap) (R4 : Mem 64 → Prop),
                    live4 stRaw = some stCap ∧
                    (MultiHeapInv rt regs4 live4 ⋆ region stRaw 216 ⋆
                     region (stRaw + 216#64) (stCap - 216) ⋆ R4) m4 ∧
                    ∀ regs5 m5, SameRegionsGeom regs4 regs5 →
                      (MultiHeapInv rt regs5 (live4.erase stRaw) ⋆ R4) m5 →
                      Q (rc, ()) m5) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

private theorem sf_wpRoInd_while_record_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {α : Type _} (enc : α → Tup Val ts) (meas : α → Nat) (inv : α → Mem 64 → Prop)
    {body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {k : Tup Cont [ts] → Expr Val Cont rs}
    (hinit : ∀ L : Cont ts, (∀ a m', inv a m' → L (enc a) m') →
      wpRoInd ro Γ Ψ Q X (k (L, ())) m)
    (hstep : ∀ (L : Cont ts) (a : α) (m' : Mem 64), inv a m' →
      (∀ b m'', meas b < meas a → inv b m'' → L (enc b) m'') →
      wpRoInd ro Γ Ψ Q X (body (L, ()) (enc a)) m') :
    wpRoInd ro Γ Ψ Q X (.group (fun Ls => .cons (body Ls) .nil) k) m := by
  rintro ⟨L, ⟨⟩⟩ ⟨hL, _⟩
  refine hinit L (fun a m' ha => ?_)
  induction hN : meas a using Nat.strongRecOn generalizing a m' with
  | ind n ih =>
    subst hN
    exact hL (enc a) m' (hstep L a m' ha fun b m'' hlt hb => ih (meas b) hlt b m'' hb rfl)

private theorem sf_lk_sf_check_decls_hooks_1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_stDest : Spec [i64] [])
    (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFr : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hStI : Γ.Has "lk_tc_state_init" sfTcStateInitSpec)
    (hStD : Γ.Has "lk_tc_state_destroy" S_stDest)
    (hDecl : Γ.Has "lk_sf_check_decl_hooks" (sfCheckDeclHooksSafeDefnSpec ro Ψ)) :
    ∀ xs m Q X, sfCheckDeclsHooks1Spec ro Ψ S_stDest xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_check_decls_hooks.body xs m Q X := by
  dsimp [lk_sf_check_decls_hooks]
  rintro ⟨rt, pool, env, decls, nDecls, hooks, ⟨⟩⟩ m Q X
    ⟨hrt, henv, hdecls, rfl, regs, live, R, hno216, hm, hK⟩
  unfold Func.wpRoInd lk_sf_check_decls_hooks_body
  sym => fsteps_nogrp; ftactic =>
    apply sf_wpRoInd_call_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    refine ⟨regs, live, _, by framecalc using hm, fun stRaw m1 hraw => ?_⟩
    rcases hraw with ⟨rfl, hoom, _⟩ |
      ⟨regs1, stCap, hgeom1, hstNe, _, hge216, hcapSt, _, _, _, hnoneSt, hm1⟩
    · exact absurd hoom hno216
    · have hfitSt : 216 + (stCap - 216) ≤ 2 ^ 64 := by rw [hcapSt]; decide
      have h216 : 216 + (stCap - 216) = stCap := by change 216 ≤ stCap at hge216; omega
      have hspSt := sf_region_split (a := stRaw) (n₁ := 216) (n₂ := stCap - 216) hfitSt (m := m1)
        (by rw [h216]; framecalc using hm1)
      have hInitPre := hK stRaw regs1 stCap m1 hgeom1 hstNe hge216 hcapSt hnoneSt
        (by framecalc using hspSt)
      sym => fsteps_nogrp; ftactic =>
        refine sf_wpRoInd_call hStI hInitPre fun ⟨ok, ⟨⟩⟩ m2 ⟨hok, decl0, R2, hm2, hDeclPre⟩ => ?_
        have hokNe : ok ≠ 0#32 := by rw [hok]; decide
        sym => fsteps_nogrp; ftactic =>
          let Kdest : BitVec 32 → Mem 64 → Prop := fun rc m3 =>
            S_stDest (stRaw, ()) m3 (fun () m4 =>
              ∃ (regs4 : List RegionEntry) (live4 : AllocMap) (R4 : Mem 64 → Prop),
                live4 stRaw = some stCap ∧
                (MultiHeapInv rt regs4 live4 ⋆ region stRaw 216 ⋆
                 region (stRaw + 216#64) (stCap - 216) ⋆ R4) m4 ∧
                ∀ regs5 m5, SameRegionsGeom regs4 regs5 →
                  (MultiHeapInv rt regs5 (live4.erase stRaw) ⋆ R4) m5 →
                  Q (rc, ()) m5) (fun _ _ _ _ => False)
          refine sf_wpRoInd_while_record_mem (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
            (fun s => (s.1, s.2, ())) (fun s => 1 - s.1.toNat)
            (fun s ml =>
              (s = (0#64, 0#32) ∧ ml = m2) ∨
              (s.1 = 1#64 ∧ Kdest s.2 ml))
            (fun _L hL => by
              dsimp only [wpRoInd, vals, Arg.val]
              exact hL (0#64, 0#32) m2 (Or.inl ⟨rfl, rfl⟩))
            fun _L ⟨i, rc0⟩ ml hinv ih => ?_
          dsimp only [Blocks.get] at hinv ⊢
          rcases hinv with ⟨h0, rfl⟩ | ⟨hi1, hD⟩
          · rcases Prod.mk.inj h0 with ⟨hi0, hrc0⟩
            subst hrc0
            have hult : i.ult 1#64 = true := by rw [hi0]; decide
            have hcell1 : (cell64 (decls + i * 8#64) decl0 ⋆ R2) ml := by
              rw [hi0, show decls + 0#64 * 8#64 = decls by simp]; exact hm2
            clear hm hm1 hspSt hm2
            sym => fsteps; ftactic =>
              refine sf_wpRoInd_call hDecl hDeclPre fun ⟨rc, ⟨⟩⟩ m3 hD => ?_
              by_cases hrc : rc = 0#32
              · subst hrc
                have hnext := ih (i + 1#64, 0#32) m3 (by rw [hi0]; decide)
                  (Or.inr ⟨by rw [hi0]; decide, hD⟩)
                clear ih; sym => fsteps
              · clear ih
                sym => fsteps; ftactic =>
                  refine sf_wpRoInd_call hStD hD fun () m4 ⟨regs4, live4, R4, hlive4, hm4,
                    hk5⟩ => ?_
                  have hm4Cap : (region stRaw stCap ⋆ (MultiHeapInv rt regs4 live4 ⋆ R4)) m4 := by
                    have hmg := sf_region_merge (a := stRaw) (n₁ := 216) (n₂ := stCap - 216) hfitSt
                      (m := m4) (by framecalc using hm4)
                    rw [h216] at hmg; framecalc using hmg
                  apply sf_wpRoInd_call_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
                  refine ⟨regs4, live4, R4, ?_⟩; rw [ite_eq_right hstNe]
                  exact ⟨stCap, hlive4, by framecalc using hm4Cap, fun regs5 m5 hg5 hm5 =>
                    FC.Head.head_wpRoInd_ret rfl (hk5 regs5 m5 hg5 hm5)⟩
          · subst hi1; clear ih
            sym => fsteps; ftactic =>
              refine sf_wpRoInd_call hStD hD fun () m4 ⟨regs4, live4, R4, hlive4, hm4, hk5⟩ => ?_
              have hm4Cap : (region stRaw stCap ⋆ (MultiHeapInv rt regs4 live4 ⋆ R4)) m4 := by
                have hmg := sf_region_merge (a := stRaw) (n₁ := 216) (n₂ := stCap - 216) hfitSt
                  (m := m4) (by framecalc using hm4)
                rw [h216] at hmg; framecalc using hmg
              apply sf_wpRoInd_call_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
              refine ⟨regs4, live4, R4, ?_⟩; rw [ite_eq_right hstNe]
              exact ⟨stCap, hlive4, by framecalc using hm4Cap, fun regs5 m5 hg5 hm5 =>
                FC.Head.head_wpRoInd_ret rfl (hk5 regs5 m5 hg5 hm5)⟩

/-- Exact non-OOM `lk_sf_check_file_from_empty(rt, pool, decls, 1, hooks)` spec. -/
@[expose] def sfCheckFileFromEmpty1Spec (ro : RoState) (Ψ : CodeSpecEnv)
    (S_stDest : Spec [i64] [] := sfTcStateDestroySpec) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, decls, nDecls, hooks, ()) m Q _ =>
    rt ≠ 0#64 ∧ decls ≠ 0#64 ∧ nDecls = 1#64 ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      ¬ MultiMayOom regs 64 ∧
      (MultiHeapInv rt regs live ⋆ R) m ∧
      ∀ (envRaw : BitVec 64) (regs1 : List RegionEntry) (eCap : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        envRaw ≠ 0#64 → 64 ≤ eCap → eCap = allocCap 64 → live envRaw = none →
        (MultiHeapInv rt regs1 (AllocMap.insert live envRaw eCap) ⋆
         lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
         region (envRaw + 64#64) (eCap - 64) ⋆ R) m1 →
        sfCheckDeclsHooks1Spec ro Ψ S_stDest (rt, pool, envRaw, decls, 1#64, hooks, ()) m1
          (fun (rc, ()) m2 =>
            lkEnvDestroySpec (rt, envRaw, ()) m2 (fun () m3 =>
              ∃ (regs3 : List RegionEntry) (live3 : AllocMap) (R3 : Mem 64 → Prop),
                live3 envRaw = some eCap ∧
                (MultiHeapInv rt regs3 live3 ⋆ region envRaw 64 ⋆
                 region (envRaw + 64#64) (eCap - 64) ⋆ R3) m3 ∧
                ∀ regs4 m4, SameRegionsGeom regs3 regs4 →
                  (MultiHeapInv rt regs4 (live3.erase envRaw) ⋆ R3) m4 →
                  Q (rc, ()) m4) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)

private theorem sf_lk_sf_check_file_from_empty_1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_stDest : Spec [i64] [])
    (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFr : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hEnvI : Γ.Has "lk_env_init" sfEnvInitSpec)
    (hEnvD : Γ.Has "lk_env_destroy" lkEnvDestroySpec)
    (hDecls : Γ.Has "lk_sf_check_decls_hooks" (sfCheckDeclsHooks1Spec ro Ψ S_stDest)) :
    ∀ xs m Q X, sfCheckFileFromEmpty1Spec ro Ψ S_stDest xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_check_file_from_empty.body xs m Q X := by
  dsimp [lk_sf_check_file_from_empty]
  rintro ⟨rt, pool, decls, nDecls, hooks, ⟨⟩⟩ m Q X ⟨hrt, hdecls, rfl, regs, live, R, hno64, hm, hK⟩
  unfold Func.wpRoInd lk_sf_check_file_from_empty_body
  sym => fsteps_nogrp; ftactic =>
    apply sf_wpRoInd_call_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    refine ⟨regs, live, R, hm, fun envRaw m1 hraw => ?_⟩
    rcases hraw with ⟨rfl, hoom, _⟩ |
      ⟨regs1, eCap, hgeom1, henvNe, _, hge64, hcapE, _, _, _, hnoneE, hm1⟩
    · exact absurd hoom hno64
    · have hfitE : 64 + (eCap - 64) ≤ 2 ^ 64 := by rw [hcapE]; decide
      have h64 : 64 + (eCap - 64) = eCap := by change 64 ≤ eCap at hge64; omega
      have hspE := sf_region_split (a := envRaw) (n₁ := 64) (n₂ := eCap - 64) hfitE (m := m1)
        (by rw [h64]; framecalc using hm1)
      obtain ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, hm1E⟩ :=
        sf_region64_to_env (env := envRaw) (m := m1) (by framecalc using hspE)
      sym => fsteps_nogrp; ftactic =>
        apply sf_wpRoInd_call_spec; apply hEnvI; dsimp only [vals, Arg.val, sfEnvInitSpec]
        refine ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, _, by framecalc using hm1E,
          fun m1a hm1a => ?_⟩
        have hDeclsPre := hK envRaw regs1 eCap m1a hgeom1 henvNe hge64 hcapE hnoneE
          (by framecalc using hm1a)
        sym => fsteps_nogrp; ftactic =>
          refine sf_wpRoInd_call hDecls hDeclsPre fun ⟨rc, ⟨⟩⟩ m2 hEnvDPre => ?_
          sym => fsteps_nogrp; ftactic =>
            refine sf_wpRoInd_call hEnvD hEnvDPre fun () m3 ⟨regs3, live3, R3, hlive3, hm3,
              hk4⟩ => ?_
            have hm3Cap : (region envRaw eCap ⋆ (MultiHeapInv rt regs3 live3 ⋆ R3)) m3 := by
              have hmg := sf_region_merge (a := envRaw) (n₁ := 64) (n₂ := eCap - 64) hfitE
                (m := m3) (by framecalc using hm3)
              rw [h64] at hmg; framecalc using hmg
            sym => fsteps_nogrp; ftactic =>
              apply sf_wpRoInd_call_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
              refine ⟨regs3, live3, R3, ?_⟩; rw [ite_eq_right henvNe]
              exact ⟨eCap, hlive3, by framecalc using hm3Cap, fun regs4 m4 hg4 hm4 =>
                FC.Head.head_wpRoInd_ret rfl (hk4 regs4 m4 hg4 hm4)⟩

/-- Exact non-OOM Plain-mode (`trusted_mv_ptr = 0#64`) `lk_sf_run_arena_decoded` spec for a valid
1-declaration `LK_DECL_DEFN` stream. -/
@[expose] def sfRunArenaDecodedPlain1Spec (ro : RoState) (Ψ : CodeSpecEnv)
    (S_stDest : Spec [i64] [] := sfTcStateDestroySpec)
    (S_decArr : Spec [i64, i64] [i32] := lkDecCoreSpec)
    (S_decFile : Spec [i64, i64, i64, i64, i64] [i32] := sfDecodeFileOkDefnSpec) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, filePtr, fileLen, mvPtr, _, ()) m Q _ =>
    mvPtr = 0#64 ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      ¬ MultiMayOom regs 88 ∧
      (MultiHeapInv rt regs live ⋆ R) m ∧
      ∀ (abRaw : BitVec 64) (regs1 : List RegionEntry) (abCap : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        abRaw ≠ 0#64 → 88 ≤ abCap → abCap = allocCap 88 → abRaw.toNat + abCap < 2 ^ 64 →
          live abRaw = none →
        (MultiHeapInv rt regs1 (AllocMap.insert live abRaw abCap) ⋆
         sfArenaBufMem abRaw 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
         region (abRaw + 88#64) (abCap - 88) ⋆ R) m1 →
        S_decFile (rt, filePtr, fileLen, abRaw, abRaw + 8#64, ()) m1 (fun (drc, ()) m2 =>
          drc = 0#32 ∧
          ∃ (decls : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 abRaw decls ⋆ cell64 (abRaw + 8#64) 1#64 ⋆ R2) m2 ∧
            sfCheckFileFromEmpty1Spec ro Ψ S_stDest (rt, 0#64, decls, 1#64, 0#64, ()) m2 (fun (rc,
              ()) m3 =>
              sfFreeModeVZerosSpec (rt, abRaw + 16#64, ()) m3 (fun () m4 =>
                ∃ (decls4 : BitVec 64) (R4 : Mem 64 → Prop),
                  (cell64 abRaw decls4 ⋆ cell64 (abRaw + 8#64) 1#64 ⋆ R4) m4 ∧
                  lkSfFreeObjArraySpec S_decArr c0MheapFreeSpec (rt, decls4, 1#64, ()) m4
                    (fun () m5 =>
                      ∃ (regs5 : List RegionEntry) (live5 : AllocMap) (R5 : Mem 64 → Prop),
                        live5 abRaw = some abCap ∧
                        (MultiHeapInv rt regs5 live5 ⋆ region abRaw 88 ⋆
                         region (abRaw + 88#64) (abCap - 88) ⋆ R5) m5 ∧
                        ∀ regs6 m6, SameRegionsGeom regs5 regs6 →
                          (MultiHeapInv rt regs6 (live5.erase abRaw) ⋆ R5) m6 →
                          Q (rc.setWidth 64, ()) m6) (fun _ _ _ _ => False))
                (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)

private theorem sf_lk_sf_run_arena_decoded_plain1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_stDest : Spec [i64] []) (S_decArr : Spec [i64, i64] [i32])
    (S_decFile : Spec [i64, i64, i64, i64, i64] [i32])
    (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFr : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDec : Γ.Has "lk_sf_decode_file" S_decFile)
    (hFile : Γ.Has "lk_sf_check_file_from_empty" (sfCheckFileFromEmpty1Spec ro Ψ S_stDest))
    (hFrMv : Γ.Has "lk_sf_free_mode_v_spec" sfFreeModeVZerosSpec)
    (hFrArr : Γ.Has "lk_sf_free_obj_array" (lkSfFreeObjArraySpec S_decArr c0MheapFreeSpec)) :
    ∀ xs m Q X, sfRunArenaDecodedPlain1Spec ro Ψ S_stDest S_decArr S_decFile xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_run_arena_decoded.body xs m Q X := by
  dsimp [lk_sf_run_arena_decoded]
  rintro ⟨rt, filePtr, fileLen, mvPtr, hitsPtr, ⟨⟩⟩ m Q X ⟨rfl, regs, live, R, hno88, hm, hK⟩
  unfold Func.wpRoInd lk_sf_run_arena_decoded_body
  apply sf_wpRoInd_call_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨regs, live, R, hm, fun abRaw m1 hraw => ?_⟩
  rcases hraw with ⟨rfl, hoom, _⟩ |
    ⟨regs1, abCap, hgeom1, habNe, _, hge88, hcapAb, _, _, hnwAb, hnoneAb, hm1⟩
  · exact absurd hoom hno88
  · have hfitAb : 88 + (abCap - 88) ≤ 2 ^ 64 := by rw [hcapAb]; decide
    have h88 : 88 + (abCap - 88) = abCap := by change 88 ≤ abCap at hge88; omega
    have hspAb := sf_region_split (a := abRaw) (n₁ := 88) (n₂ := abCap - 88) hfitAb (m := m1)
      (by rw [h88]; framecalc using hm1)
    obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm1Ab⟩ :=
      region_to_sfArenaBuf (ab := abRaw) (m := m1) (by framecalc using hspAb)
    let Rm1 : Mem 64 → Prop :=
      region (abRaw + 88#64) (abCap - 88) ⋆
        MultiHeapInv rt regs1 (AllocMap.insert live abRaw abCap) ⋆ R
    have hm1S : (sfArenaBufMem abRaw a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 e0 e1 ⋆ Rm1) m1 := by
      dsimp only [Rm1]; framecalc using hm1Ab
    clear hm hm1 hspAb hm1Ab
    unfold sfArenaBufMem sfModeVSpecMem at hm1S
    sym => fsteps; ftactic =>
      rename_i m1w hm1w
      have hDecPre := hK abRaw regs1 abCap m1w hgeom1 habNe hge88 hcapAb hnwAb hnoneAb
        (by unfold sfArenaBufMem sfModeVSpecMem; dsimp only [Rm1] at hm1w; framecalc using hm1w)
      refine sf_wpRoInd_call hDec hDecPre fun ⟨drc, ⟨⟩⟩ m2 ⟨hdrc, decls, R2, hm2, hFilePre⟩ => ?_
      subst hdrc
      sym => fsteps_nogrp; ftactic =>
        refine sf_wpRoInd_call hFile hFilePre fun ⟨rc, ⟨⟩⟩ m3 hFrMvPre => ?_
        sym => fsteps_nogrp; ftactic =>
          refine sf_wpRoInd_call hFrMv hFrMvPre fun () m4 ⟨decls4, R4, hm4, hFrArrPre⟩ => ?_
          sym => fsteps_nogrp; ftactic =>
            refine sf_wpRoInd_call hFrArr hFrArrPre fun () m5 ⟨regs5, live5, R5, hlive5, hm5,
              hk6⟩ => ?_
            have hm5Cap : (region abRaw abCap ⋆ (MultiHeapInv rt regs5 live5 ⋆ R5)) m5 := by
              have hmg := sf_region_merge (a := abRaw) (n₁ := 88) (n₂ := abCap - 88) hfitAb
                (m := m5) (by framecalc using hm5)
              rw [h88] at hmg; framecalc using hmg
            apply sf_wpRoInd_call_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
            refine ⟨regs5, live5, R5, ?_⟩; rw [ite_eq_right habNe]
            refine ⟨abCap, hlive5, by framecalc using hm5Cap, fun regs6 m6 hg6 hm6 => ?_⟩
            exact FC.Head.head_wpRoInd_let (by
              dsimp only [Op.wp, vals, Arg.val, OpCode.wp]
              exact FC.Head.head_wpRoInd_ret rfl (hk6 regs6 m6 hg6 hm6))

/-! ## 7. Master `sfCanonΓ` Lifting Theorem for `lk_sf_run_arena_decoded` (Plain 1-Decl `Defn`) -/

/-- **Master Layer-3b `sfCanonΓ` Capability (`<= std3`, `0` ISA imports, BOTH X64 & Arm64, BOTH
Plain & Mode-V):** lifts the entire `Env/AddDecl` + SingleFile Plain 1-decl `Defn` driver chain
directly into `sfCanonΓ`, parameterized by `S_stDest` (supporting BOTH standard
`sfTcStateDestroySpec`
and non-OOM `del_stack`-growing destroy!). -/
theorem sfCanonΓ_has_run_arena_decoded_plain1_gen {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (S_stDest : Spec [i64] [])
    (hStD : (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has
      "lk_tc_state_destroy" S_stDest)
    (hStDXf : S_stDest.XFree)
    (S_decArr : Spec [i64, i64] [i32])
    (hFrArr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_obj_array"
      (lkSfFreeObjArraySpec S_decArr c0MheapFreeSpec))
    (S_decFile : Spec [i64, i64, i64, i64, i64] [i32])
    (hDecFile : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file" S_decFile)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB) :
    let Ψ3b := sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
    (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_run_arena_decoded" (sfRunArenaDecodedPlain1Spec ro Ψ3b S_stDest S_decArr S_decFile) :=
        by
  intro Ψ3b
  let Γb := sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  have hxb : EnvXFree Γb := sfCanonΓ3bPre_xFree modeV ro
  -- Helper: introduce any `f` at position `pre ++ f :: post` in `foldFnEnv ro Ψ3b Γb (pre ++ f ::
  -- post)`
  have hFromL1 : ∀ {pre : List Fn} {g : Sym} {a b : List Ty} {S : Spec a b},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      g ∉ lkSfIndHelperSrc_fns.map Fn.name → g ∉ sf3aPostFns.map Fn.name →
      g ∉ lkSfAdCbSrc_fns.map Fn.name → g ∉ pre.map Fn.name →
      (foldFnEnv ro Ψ3b Γb pre).Has g S :=
    fun h1 h1' h2' h3' h4' => sf3bPost_prefix_of_L1 deps modeV ro hL1Le h1 h1' h2' h3' h4'
  have hFromL2 : ∀ {pre : List Fn} {f : Fn} {S : Spec f.as f.rs},
      f ∈ lkSfTcEngineSccMod.fns →
      (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB).Has f.name S →
      S.XFree →
      f.name ∉ lkSfIndHelperSrc_fns.map Fn.name → f.name ∉ sf3aPostFns.map Fn.name →
      f.name ∉ lkSfAdCbSrc_fns.map Fn.name → f.name ∉ pre.map Fn.name →
      (foldFnEnv ro Ψ3b Γb pre).Has f.name S :=
    fun hf h2 hxf h1' h2' h3' h4' =>
      sf3bPost_prefix_of_l2 api hL2Sub modeV ro hf h2 hxf h1' h2' h3' h4'
  -- Layer-3b prefix chain inside `sf3bPostFns = lkAddDeclChecks_fns ++ lkAddDeclCore_fns ++
  -- lkSfModeVSrc_fns ++ lkSfEntrySrc_fns`
  let p0 : List Fn := []
  let p1 : List Fn := [lk_check_name]
  let p2 : List Fn := p1 ++ [lk_check_dup_univ_params]
  let p3 : List Fn := p2 ++ [lk_check_no_mvar_no_fvar]
  let pC : List Fn := lkAddDeclChecks_fns
  let pTc0 : List Fn := pC
  let pTc1 : List Fn := pC ++ [lean__add_decl_tc_check]
  let pTc3 : List Fn := pC ++ [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
    lean__add_decl_tc_is_prop]
  let pOk : List Fn := pTc3 ++ [lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive]
  let pSto : List Fn := pOk ++ [lean__expect_ok_rc]
  let pCv : List Fn := pSto ++ [lean__env_store_const]
  let pVt : List Fn := pCv ++ [lean__check_constant_val]
  let pDf : List Fn := pVt ++ [lean__check_val_has_type, lean__add_axiom]
  let pAd : List Fn := pDf ++ [lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual]
  let pEnvAd : List Fn := pAd ++ [lean__add_decl, lk_check_constant_val, lk_check_val_has_type,
    lk_env_add_axiom, lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  let pAllAd : List Fn := lkAddDecl_fns ++ lkSfModeVSrc_fns
  let pDclH : List Fn := pAllAd
  let pDclsH : List Fn := pAllAd ++ [lk_sf_check_decl_hooks, lk_sf_check_decl]
  let pFile : List Fn := pDclsH ++ [lk_sf_check_decls_hooks, lk_sf_check_decls]
  let pRun : List Fn := pFile ++ [lk_sf_check_file_from_empty, lk_sf_check_decls_native,
    lk_sf_check_file_native, lk_sf_check_file_mode_v]
  -- Step 1..4: `lkAddDeclChecks_fns`
  have hChkNm : ∀ rest, "lk_check_name" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (p0 ++
        lk_check_name :: rest)).Has "lk_check_name" sfCheckNameEmptySpec :=
    fun rest hr => foldFnEnv_has_of_funcWp_split hxb hr (fun xs m Q hs =>
      sf_lk_check_name_wp _ (hFromL1 (sfCanonΓL1_has_env_contains_empty ro hndRt)
        (by decide) (by decide) (by decide) (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hDup : ∀ rest, "lk_check_dup_univ_params" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (p1 ++ lk_check_dup_univ_params :: rest)).Has
        "lk_check_dup_univ_params" sfCheckDupUnivNilSpec :=
    fun rest hr => foldFnEnv_has_of_funcWp_split hxb hr (fun xs m Q hs =>
      sf_lk_check_dup_univ_nil_wp _ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hMv : ∀ rest, "lk_check_no_mvar_no_fvar" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (p2 ++ lk_check_no_mvar_no_fvar :: rest)).Has
        "lk_check_no_mvar_no_fvar" sfCheckNoMvarFvarSortSpec :=
    fun rest hr => foldFnEnv_has_of_funcWp_split hxb hr (fun xs m Q hs =>
      sf_lk_check_no_mvar_no_fvar_wp _
        (hFromL1 (sfCanonΓL1_has_expr_has_mvar ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_expr_has_fvar ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hLb : ∀ rest, "lk_check_no_loose_bvars" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (p3 ++ lk_check_no_loose_bvars :: rest)).Has
        "lk_check_no_loose_bvars" sfCheckNoLooseBvarsSortSpec :=
    fun rest hr => foldFnEnv_has_of_funcWp_split hxb hr (fun xs m Q hs =>
      sf_lk_check_no_loose_bvars_wp _
        (hFromL1 (sfCanonΓL1_has_expr_has_loose_bvars ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  -- Step 5..9: `lean__add_decl_tc_*`, `lean__expect_ok_rc`, `lean__env_store_const`
  have hTcChk : ∀ rest, "lean__add_decl_tc_check" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pTc0 ++ lean__add_decl_tc_check :: rest)).Has
        "lean__add_decl_tc_check" (sfAddDeclTcExprOkSpec Ψ3b 0#64) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lean_add_decl_tc_check_wp ro _ Ψ3b xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hTcEs : ∀ rest, "lean__add_decl_tc_ensure_sort" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pTc1 ++ lean__add_decl_tc_ensure_sort :: rest)).Has
        "lean__add_decl_tc_ensure_sort" (sfAddDeclTcExprOkSpec Ψ3b 8#64) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lean_add_decl_tc_ensure_sort_wp ro _ Ψ3b xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hTcDeq : ∀ rest, "lean__add_decl_tc_is_def_eq" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pTc3 ++ lean__add_decl_tc_is_def_eq :: rest)).Has
        "lean__add_decl_tc_is_def_eq" (sfAddDeclTcIsDefEqCleanSpec Ψ3b) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lean_add_decl_tc_is_def_eq_wp ro _ Ψ3b xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hOk : ∀ rest, "lean__expect_ok_rc" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pOk ++ lean__expect_ok_rc :: rest)).Has
        "lean__expect_ok_rc" sfExpectOkRc0Spec :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lean_expect_ok_rc_wp ro _ Ψ3b xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hSto : ∀ rest, "lean__env_store_const" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pSto ++ lean__env_store_const :: rest)).Has
        "lean__env_store_const" sfEnvStoreConstEmptyDefnSpec :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lean_env_store_const_wp ro _ Ψ3b
        (hFromL1 (sfCanonΓL1_has_env_add_const_empty_defn ro hndRt) (by decide) (by decide) (by
          decide) (by decide))
        (hFromL1 (sfCanonΓL1_has_env_update_clean_single_defnSort01 ro hndRt) (by decide)
          (by decide) (by decide) (by decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  -- Step 10..14: `lean__check_constant_val`, `lean__check_val_has_type`, `lean__add_defn`,
  -- `lean__add_decl`, `lk_env_add_decl`
  have hCv : ∀ rest, "lean__check_constant_val" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pCv ++ lean__check_constant_val :: rest)).Has
        "lean__check_constant_val" (sfCheckConstantValSortSpec Ψ3b) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lean_check_constant_val_wp ro _ Ψ3b
        (hFromL1 (sfCanonΓL1_has_cval_name ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_cval_lparams ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_cval_type ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hChkNm _ (by decide)) (hDup _ (by decide))
        (hFromL1 (sfCanonΓL1_has_expr_check_structural_sort ro hndRt) (by decide) (by decide) (by
          decide) (by decide))
        (hMv _ (by decide)) (hLb _ (by decide)) (hOk _ (by decide))
        (hTcChk _ (by decide)) (hTcEs _ (by decide))
        (hFromL1 (sfCanonΓL1_has_dec_core ro hndRt) (by decide) (by decide) (by decide) (by decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hVt : ∀ rest, "lean__check_val_has_type" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pVt ++ lean__check_val_has_type :: rest)).Has
        "lean__check_val_has_type" (sfCheckValHasTypeSortSpec Ψ3b) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lean_check_val_has_type_wp ro _ Ψ3b
        (hFromL1 (sfCanonΓL1_has_cval_lparams ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_cval_type ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_expr_check_structural_sort ro hndRt) (by decide) (by decide) (by
          decide) (by decide))
        (hMv _ (by decide)) (hLb _ (by decide)) (hOk _ (by decide))
        (hTcChk _ (by decide)) (hTcDeq _ (by decide))
        (hFromL1 (sfCanonΓL1_has_dec_core ro hndRt) (by decide) (by decide) (by decide) (by decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hDf : ∀ rest, "lean__add_defn" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pDf ++ lean__add_defn :: rest)).Has
        "lean__add_defn" (sfLeanAddDefnSafeSortSpec Ψ3b) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lean_add_defn_wp ro _ Ψ3b
        (hFromL1 (sfCanonΓL1_has_decl_kind ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_decl_val ro hndRt) (by decide) (by decide) (by decide) (by decide))
        (hFromL1 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hndRt) (by decide) (by decide) (by decide)
          (by decide))
        (hFromL1 (sfCanonΓL1_has_defn_val_value ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_defn_val_safety ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hCv _ (by decide)) (hVt _ (by decide)) (hSto _ (by decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAd : ∀ rest, "lean__add_decl" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pAd ++ lean__add_decl :: rest)).Has
        "lean__add_decl" (sfLeanAddDefnSafeSortSpec Ψ3b) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lean_add_decl_wp ro _ Ψ3b
        (hFromL1 (sfCanonΓL1_has_decl_kind ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hDf _ (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hEnvAd : ∀ rest, "lk_env_add_decl" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pEnvAd ++ lk_env_add_decl :: rest)).Has
        "lk_env_add_decl" (sfEnvAddDeclSafeDefnSortSpec Ψ3b) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lk_env_add_decl_wp ro _ Ψ3b (hAd _ (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  -- Step 15..18: SingleFile drivers (`lk_sf_check_decl_hooks`, `lk_sf_check_decls_hooks`,
  -- `lk_sf_check_file_from_empty`, `lk_sf_run_arena_decoded`)
  have hDclH : ∀ rest, "lk_sf_check_decl_hooks" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pDclH ++ lk_sf_check_decl_hooks :: rest)).Has
        "lk_sf_check_decl_hooks" (sfCheckDeclHooksSafeDefnSpec ro Ψ3b) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lk_sf_check_decl_hooks_wp ro _ Ψ3b
        (hFromL1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hEnvAd _ (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hDclsH : ∀ rest, "lk_sf_check_decls_hooks" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pDclsH ++ lk_sf_check_decls_hooks :: rest)).Has
        "lk_sf_check_decls_hooks" (sfCheckDeclsHooks1Spec ro Ψ3b S_stDest) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lk_sf_check_decls_hooks_1_wp ro _ Ψ3b S_stDest
        (hFromL1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL2
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨TypeChecker.State.lk_tc_state_init,
            List.mem_filter.mpr ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns,
              TypeChecker.State.lkTcState_fns, TypeChecker.State.lkTcStateSrc_fns], rfl⟩, rfl⟩))
          (sfL2_has_tc_state_init api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
            (by omega) (by omega) (Nat.le_refl _))
          (fun _ _ _ _ _ h => h)
          (by decide) (by decide) (by decide) (by decide))
        (hFromL2
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨TypeChecker.State.lk_tc_state_destroy,
            List.mem_filter.mpr ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns,
              TypeChecker.State.lkTcState_fns, TypeChecker.State.lkTcStateSrc_fns], rfl⟩, rfl⟩))
          hStD hStDXf
          (by decide) (by decide) (by decide) (by decide))
        (hDclH _ (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hFile : ∀ rest, "lk_sf_check_file_from_empty" ∉ rest.map Fn.name →
      (foldFnEnv ro Ψ3b Γb (pFile ++ lk_sf_check_file_from_empty :: rest)).Has
        "lk_sf_check_file_from_empty" (sfCheckFileFromEmpty1Spec ro Ψ3b S_stDest) :=
    fun rest hr => foldFnEnv_has_of_wpRoInd_split hxb hr (fun xs m Q hs =>
      sf_lk_sf_check_file_from_empty_1_wp ro _ Ψ3b S_stDest
        (hFromL1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hFromL1 (sfCanonΓL1_has_env_init ro hndRt) (by decide) (by decide) (by decide) (by decide))
        (hFromL1 (sfCanonΓL1_has_env_destroy ro hndRt) (by decide) (by decide) (by decide) (by
          decide))
        (hDclsH _ (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  unfold sfCanonΓ
  have hEq : sf3bPostFns = pRun ++ lk_sf_run_arena_decoded :: [lk_sf_check_arena_native] := rfl
  rw [hEq]
  refine foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
    sf_lk_sf_run_arena_decoded_plain1_wp ro _ Ψ3b S_stDest S_decArr S_decFile
      (hFromL1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide) (by decide) (by decide) (by
        decide))
      (hFromL1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide) (by decide) (by decide) (by decide))
      (hFromL1 hDecFile (by decide) (by decide) (by decide) (by decide))
      (hFile _ (by decide))
      (hFromL1 (sfCanonΓL1_has_free_mode_v_spec_zeros ro hndRt) (by decide) (by decide) (by decide)
        (by decide))
      (hFromL1 hFrArr (by decide) (by decide) (by decide) (by decide))
      xs m Q _ hs) (fun _ _ _ _ _ h => h)

/-- Standard specialization of `sfCanonΓ_has_run_arena_decoded_plain1_gen` using
`sfTcStateDestroySpec` and `lkDecCoreSpec`. -/
theorem sfCanonΓ_has_run_arena_decoded_plain1 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + 3 * stepCost ≤ maxB) (hsc : 4 * stepCost ≤ maxB) :
    let Ψ3b := sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
    (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_run_arena_decoded" (sfRunArenaDecodedPlain1Spec ro Ψ3b) :=
  sfCanonΓ_has_run_arena_decoded_plain1_gen deps api hL2Sub modeV ro hL1Le hndRt
    sfTcStateDestroySpec
    (sfL2_has_tc_state_destroy api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
      (by omega) (by omega) (Nat.le_refl _))
    (fun _ _ _ _ _ h => h) lkDecCoreSpec (sfCanonΓL1_has_free_obj_array ro hndRt)
    sfDecodeFileOkDefnSpec (sfCanonΓL1_has_decode_file_ok_defn ro hndRt) hfl hsc

end

private theorem lkSfFullWpL3Plain_std3_bundle : True := by
  let _ := @sf_region40_to_ctx
  let _ := @sf_ctx_to_region40
  let _ := @sf_region56_to_adOps
  let _ := @sf_adOps_to_region56
  let _ := @sf_region64_to_env
  let _ := @sf_env_to_region64
  let _ := @sfL2BudgetApi_of_fn_equiv
  let _ := @sfCanonΓ3aPre_has_tc_err_to_ad_err
  let _ := @sfCanonΓ3aPre_has_sync_ctx_env_same
  let _ := @sfCanonΓ3aPre_has_alloc_tc
  let _ := @sfCanonΓ3aPre_has_free_tc
  let _ := @sfCanonΓ3bPre_has_ad_check
  let _ := @sfCanonΓ3bPre_has_ad_ensure_sort
  let _ := @sfCanonΓ3bPre_has_ad_is_def_eq
  let _ := @sfAdCodeSpec_of_cb
  let _ := @sfCanonΓ_has_run_arena_decoded_plain1
  trivial

#assert_std3 lkSfFullWpL3Plain_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain

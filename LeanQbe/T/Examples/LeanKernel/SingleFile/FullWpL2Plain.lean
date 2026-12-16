/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Layer-2 `SfL2BudgetApi` TypeChecker WPs for Plain SingleFile Witness
(`SingleFile/FullWpL2Plain`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` / `0` `Env.Cert` imports,
`set_option framecalc.check true`, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

1. **Exact Spatial Layouts (`216 B` `LkTcState`, `120 B` `LkTypeChecker`, `32 B` `LkKernelDiag`)**
   plus `region` split/merge conversions.
2. **Layer-2 Lifecycle WPs in `SfL2BudgetApi` (`semAt Γ₀ k`):**
   `lk_tc_state_init`, `lk_tc_state_destroy`, `lk_tc_init`, `lk_tc_clear_err` (zero diag),
   `lk_tc_destroy` (zero diag + empty lctx), `lk_tc_sync_env` (unchanged version),
   `lk_tc_check_level` (`Level.zero` / `Level.succ 0`).
3. **Layer-2 Core TypeChecker WPs in `SfL2BudgetApi` (reusing `EngineWpCore` + `EngineWpDefEq3`):**
   - `lk_tc_ensure_sort` on `Sort u` (`3` budget steps → returns `e` with `lk_inc(e)`).
   - `lk_tc_check` on `Sort u` (`3` budget steps → checks level, allocates `Sort (succ u)`,
     inserts into `infer_type_chk` via cap-tracking `sfExprMapInsert0Spec` or
     `sfExprMapInsertFreshSpec`, returns `Sort (succ u)` with `rc = 2`).
   - `lk_tc_is_def_eq` on structurally equal `Sort`s (`4` budget steps → `lk_expr_eqv = 1`,
     inserts into empty `defeq_success` via cap-tracking `sfExprPsetInsert0Spec`, returns `1#32`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain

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
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL2Plain leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Exact Spatial Layouts (`LkKernelDiag`, `LkTcState`, `LkTypeChecker`) -/

/-- Exact 32-byte layout of `LkKernelDiag` (`err`, `pad`, `expr1`, `expr2`, `name`). -/
@[expose] def sfKernelDiagMem (d : BitVec 64) (err pad : BitVec 32)
    (e1 e2 nm : BitVec 64) : Mem 64 → Prop :=
  cell (t := i32) d err ⋆ cell (t := i32) (d + 4#64) pad ⋆
  cell64 (d + 8#64) e1 ⋆ cell64 (d + 16#64) e2 ⋆ cell64 (d + 24#64) nm

/-- Exact 216-byte layout of `LkTcState` (`rt, pool, env, ngen, 5 ExprMap hdrs, 2 ExprPset hdrs,
env_ver`). -/
@[expose] def sfTcStateMem (st rt pool env ngPfx ngNext : BitVec 64)
    (chkE chkC chkL infE infC infL wcE wcC wcL wE wC wL uE uC uL : BitVec 64)
    (dsE dsC dsL dfE dfC dfL envVer : BitVec 64) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
  sfNameGenMem (st + 24#64) ngPfx ngNext ⋆
  lkExprMapHdrMem (st + 40#64) chkE chkC chkL ⋆
  lkExprMapHdrMem (st + 64#64) infE infC infL ⋆
  lkExprMapHdrMem (st + 88#64) wcE wcC wcL ⋆
  lkExprMapHdrMem (st + 112#64) wE wC wL ⋆
  lkExprMapHdrMem (st + 136#64) uE uC uL ⋆
  lkExprPsetHdrMem (st + 160#64) dsE dsC dsL ⋆
  lkExprPsetHdrMem (st + 184#64) dfE dfC dfL ⋆
  cell64 (st + 208#64) envVer

/-- Exact 120-byte layout of `LkTypeChecker`. -/
@[expose] def sfTcMem (tc st lh ln lp : BitVec 64) (ds er : BitVec 32)
    (lps rd mrd fuel : BitVec 64) (err pad : BitVec 32)
    (de1 de2 dnm hooks nms : BitVec 64) : Mem 64 → Prop :=
  cell64 tc st ⋆
  sfLocalCtxMem (tc + 8#64) lh ln lp ⋆
  cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
  cell64 (tc + 40#64) lps ⋆ cell64 (tc + 48#64) rd ⋆
  cell64 (tc + 56#64) mrd ⋆ cell64 (tc + 64#64) fuel ⋆
  sfKernelDiagMem (tc + 72#64) err pad de1 de2 dnm ⋆
  cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) nms

/-- Env version tag matching `State.lean:892-893`. -/
@[expose] def sfEnvVerTag (env ver : BitVec 64) : BitVec 64 :=
  if env = 0#64 then 0#64 else ver ^^^ (env * 0x9E3779B97F4A7C15#64)

private theorem sf_cell64_to_two_i32 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) :
    ∃ v0 v1 : BitVec 32, (cell (t := i32) a v0 ⋆ cell (t := i32) (a + 4#64) v1 ⋆ R) m := by
  have hr8 : (region a 8 ⋆ R) m :=
    sep_mono (P := cell64 a v) (P' := region a 8) (fun _ => cell64_to_region8) hm
  have hsp := sf_region_split (a := a) (n₁ := 4) (n₂ := 4) (m := m) (R := R) (by decide) hr8
  rcases sep_iff.mp (show (region a 4 ⋆ (region (a + 4#64) 4 ⋆ R)) m by framecalc using hsp) with
    ⟨m1, m2, hu, hd, hr1, hm2⟩
  obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 4) hr1
  have h1 : (region (a + 4#64) 4 ⋆ (cell (t := i32) a v0 ⋆ R)) m := by
    have : (cell (t := i32) a v0 ⋆ (region (a + 4#64) 4 ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hv0, hm2⟩
    framecalc using this
  rcases sep_iff.mp h1 with ⟨m3, m4, hu2, hd2, hr2, hm4⟩
  obtain ⟨v1, hv1⟩ := region_to_cell_bits (b := 4) hr2
  have h2 : (cell (t := i32) (a + 4#64) v1 ⋆ (cell (t := i32) a v0 ⋆ R)) m :=
    sep_iff.mpr ⟨m3, m4, hu2, hd2, hv1, hm4⟩
  exact ⟨v0, v1, by framecalc using h2⟩

theorem sf_region216_to_tcState {st : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region st 216 ⋆ R) m) :
    ∃ rt pool env ngPfx ngNext chkE chkC chkL infE infC infL wcE wcC wcL wE wC wL uE uC uL
      dsE dsC dsL dfE dfC dfL envVer,
      (sfTcStateMem st rt pool env ngPfx ngNext chkE chkC chkL infE infC infL wcE wcC wcL
        wE wC wL uE uC uL dsE dsC dsL dfE dfC dfL envVer ⋆ R) m := by
  obtain ⟨vs, hvLen, hvs⟩ := sf_region_split_u64s (base := st) (n := 27) (m := m) (R := R)
    (by decide) hm
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ |
    ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨v11, _ | ⟨v12, _ | ⟨v13, _ | ⟨v14, _ | ⟨v15, _ | ⟨v16, _ |
    ⟨v17, _ | ⟨v18, _ | ⟨v19, _ | ⟨v20, _ | ⟨v21, _ | ⟨v22, _ | ⟨v23, _ | ⟨v24, _ | ⟨v25, _ |
    ⟨v26, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hvLen)
  refine ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17,
    v18, v19, v20, v21, v22, v23, v24, v25, v26, ?_⟩
  unfold sfTcStateMem sfNameGenMem lkExprMapHdrMem lkExprPsetHdrMem
  simp only [array64, BitVec.add_assoc] at hvs ⊢
  framecalc using hvs

theorem sf_tcState_to_region216 {st rt pool env ngPfx ngNext chkE chkC chkL infE infC infL
    wcE wcC wcL wE wC wL uE uC uL dsE dsC dsL dfE dfC dfL envVer : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (sfTcStateMem st rt pool env ngPfx ngNext chkE chkC chkL infE infC infL wcE wcC wcL
      wE wC wL uE uC uL dsE dsC dsL dfE dfC dfL envVer ⋆ R) m) :
    (region st 216 ⋆ R) m := by
  have h27 : (array64 st [rt, pool, env, ngPfx, ngNext, chkE, chkC, chkL, infE, infC, infL,
      wcE, wcC, wcL, wE, wC, wL, uE, uC, uL, dsE, dsC, dsL, dfE, dfC, dfL, envVer] ⋆ R) m := by
    unfold sfTcStateMem sfNameGenMem lkExprMapHdrMem lkExprPsetHdrMem at hm
    simp only [array64, BitVec.add_assoc] at hm ⊢
    framecalc using hm
  exact sf_array64_to_region (by simp) h27

theorem sf_region120_to_tc {tc : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region tc 120 ⋆ R) m) :
    ∃ st lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms,
      (sfTcMem tc st lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆ R) m := by
  obtain ⟨vs, hvLen, hvs⟩ := sf_region_split_u64s (base := tc) (n := 15) (m := m) (R := R)
    (by decide) hm
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ |
    ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨v11, _ | ⟨v12, _ | ⟨v13, _ | ⟨v14, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hvLen)
  simp only [array64, BitVec.add_assoc] at hvs
  obtain ⟨ds, er, h1⟩ := sf_cell64_to_two_i32 (a := tc + 32#64) (v := v4) (m := m)
    (by framecalc using hvs)
  obtain ⟨err, pad, h2⟩ := sf_cell64_to_two_i32 (a := tc + 72#64) (v := v9) (m := m)
    (by framecalc using h1)
  refine ⟨v0, v1, v2, v3, ds, er, v5, v6, v7, v8, err, pad, v10, v11, v12, v13, v14, ?_⟩
  unfold sfTcMem sfLocalCtxMem sfKernelDiagMem
  simp only [BitVec.add_assoc] at h2 ⊢
  framecalc using h2

theorem sf_tc_to_region120 {tc st lh ln lp : BitVec 64} {ds er : BitVec 32}
    {lps rd mrd fuel : BitVec 64} {err pad : BitVec 32}
    {de1 de2 dnm hooks nms : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (sfTcMem tc st lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆ R) m) :
    (region tc 120 ⋆ R) m := by
  unfold sfTcMem sfLocalCtxMem sfKernelDiagMem at hm
  simp only [BitVec.add_assoc] at hm
  have h1 : (array64 tc [st, lh, ln, lp] ⋆
      (cell (t := i32) (tc + 32#64) ds ⋆ cell (t := i32) (tc + 36#64) er ⋆
       array64 (tc + 40#64) [lps, rd, mrd, fuel] ⋆
       cell (t := i32) (tc + 72#64) err ⋆ cell (t := i32) (tc + 76#64) pad ⋆
       array64 (tc + 80#64) [de1, de2, dnm, hooks, nms] ⋆ R)) m := by
    simp only [array64, BitVec.add_assoc]; framecalc using hm
  have r0 := sf_array64_to_region (m := m) (by simp) h1
  have r1 := two_cell32_to_region8 (p := tc + 32#64) (e0 := ds) (e1 := er) (m := m)
    (by rw [show tc + 32#64 + 4#64 = tc + 36#64 by rw [BitVec.add_assoc]; rfl]; framecalc using r0)
  have r2 := sf_array64_to_region (base := tc + 40#64) (vs := [lps, rd, mrd,
    fuel]) (m := m) (by simp)
    (by framecalc using r1)
  have r3 := two_cell32_to_region8 (p := tc + 72#64) (e0 := err) (e1 := pad) (m := m)
    (by rw [show tc + 72#64 + 4#64 = tc + 76#64 by rw [BitVec.add_assoc]; rfl]; framecalc using r2)
  have r4 := sf_array64_to_region (base := tc + 80#64) (vs := [de1, de2, dnm, hooks,
    nms]) (m := m) (by simp)
    (by framecalc using r3)
  have m1 := sf_region_merge (a := tc) (n₁ := 32) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using r4)
  have m2 := sf_region_merge (a := tc) (n₁ := 40) (n₂ := 32) (by decide) (m :=
    m) (by framecalc using m1)
  have m3 := sf_region_merge (a := tc) (n₁ := 72) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m2)
  have m4 := sf_region_merge (a := tc) (n₁ := 80) (n₂ := 40) (by decide) (m :=
    m) (by framecalc using m3)
  exact m4

/-! ## 2. Layer-2 Membership & External Layer-1 Lifting Helpers -/

private theorem mem_lkSfTcEngineSccMod {f : Fn} (hmem : f ∈ lkTcEngineOwn_fns)
    (h1 : (f.name != "lk_tc_set_err") = true) (h2 : (f.name == "lk_tc_unfold_definition") = false) :
    f ∈ lkSfTcEngineSccMod.fns := by
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hmem, h1⟩, ?_⟩)
  simp [h2]

private theorem sfL2_has_l1 {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hsig : (nm, as, bs) ∈ lkSfTcEngineSccMod.externs.map Extern.sig)
    (hnin : nm ∉ lkSfTcEngineSccMod.fns.map Fn.name)
    (hhas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) (k : Nat) :
    (semAt Γ₀ k).Has nm S :=
  api.has_ext hsig hnin fun xs m Q X hs => hL1 nm as bs xs m Q X (hhas xs m Q X hs)

/-! ## 3. Layer-2 Lifecycle WPs (`lk_tc_state_{init,destroy}`,
  `lk_tc_{init,clear_err,destroy,sync_env,check_level}`) -/

/-- Exact non-OOM `lk_tc_state_init(st, rt, pool, env)` spec (`¬ MultiMayOom regs 48`,
allocating `_kernel_fresh` string + name). -/
@[expose] def sfTcStateInitSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (st, rt, pool, env, ()) m Q _ =>
    env ≠ 0#64 ∧
    ∃ (rt0 pool0 env0 ngP0 ngN0 chkE0 chkC0 chkL0 infE0 infC0 infL0 wcE0 wcC0 wcL0 wE0 wC0 wL0
       uE0 uC0 uL0 dsE0 dsC0 dsL0 dfE0 dfC0 dfL0 ev0 : BitVec 64)
      (envVer : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      ¬ MultiMayOom regs 48 ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       cell64 (env + 40#64) envVer ⋆
       sfTcStateMem st rt0 pool0 env0 ngP0 ngN0 chkE0 chkC0 chkL0 infE0 infC0 infL0
         wcE0 wcC0 wcL0 wE0 wC0 wL0 uE0 uC0 uL0 dsE0 dsC0 dsL0 dfE0 dfC0 dfL0 ev0 ⋆ R) m ∧
      ∀ (s : BitVec 64) (regs1 : List RegionEntry) (sCap : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        s ≠ 0#64 → s.toNat % 16 = 0 → isTaggedScalar s = false →
        46 ≤ sCap → sCap = allocCap 46 → s.toNat + sCap ≤ 2 ^ 64 → live s = none →
        (MultiHeapInv rt regs1 (AllocMap.insert live s sCap) ⋆
         lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr s Env.ProofsDeclCtors.lkStrHdr ⋆
         cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
         bytes (s + 32#64) sfKernelFreshBytes ⋆ cell (t := i8) (s + 45#64) 0#8 ⋆
         region (s + 46#64) (sCap - 46) ⋆ cell64 (env + 40#64) envVer ⋆
         sfTcStateMem st rt pool env ngP0 ngN0 0#64 0#64 0#64 0#64 0#64 0#64
           0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
           (sfEnvVerTag env envVer) ⋆ R) m1 →
        sfCps sfNameMkStrSpec (rt, 1#64, s, ()) (fun (nm, ()) m2 =>
          nm ≠ 0#64 ∧
          ∃ (p1 n1 : BitVec 64) (R2 : Mem 64 → Prop),
            (sfNameGenMem (st + 24#64) p1 n1 ⋆ R2) m2 ∧
            ∀ m3, (sfNameGenMem (st + 24#64) nm 0#64 ⋆ R2) m3 → Q (1#32, ()) m3) m1

private theorem sfNgenInitKernelFreshSpec_mono : SfSpecMono sfNgenInitKernelFreshSpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨p0, n0, regs, live, rm, R, hno, hm, hK⟩ imp
  exact ⟨p0, n0, regs, live, rm, R, hno, hm,
    fun s regs1 sCap m1 hgeom1 hs hal hns hle hcap hfit hnone hm1 =>
      sfCps_mono sfNameMkStrSpec_mono
        (hK s regs1 sCap m1 hgeom1 hs hal hns hle hcap hfit hnone hm1)
        fun ⟨nm, ⟨⟩⟩ m2 ⟨hnm, p1, n1, R2, hm2, hk3⟩ =>
          ⟨hnm, p1, n1, R2, hm2, fun m3 hm3 => imp _ _ (hk3 m3 hm3)⟩⟩

theorem sfL2_has_tc_state_init {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_init" sfTcStateInitSpec := by
  have hMapI := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_expr_map_init ro hnd)
    (k - stepCost)
  have hSetI := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_expr_pset_init ro hnd)
    (k - stepCost)
  have hNg := sfL2_has_l1 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_ngen_init_kernel_fresh ro hnd) (k - stepCost)
  have hmem : lk_tc_state_init ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl
  rintro ⟨st, rt, pool, env, ⟨⟩⟩ m Q X ⟨henv, rt0, pool0, env0, ngP0, ngN0, chkE0, chkC0, chkL0,
    infE0, infC0, infL0, wcE0, wcC0, wcL0, wE0, wC0, wL0, uE0, uC0, uL0, dsE0, dsC0, dsL0,
    dfE0, dfC0, dfL0, ev0, envVer, regs, live, rm, R, hno, hm, hK⟩
  refine api.hstep Γ₀ k lk_tc_state_init hmem hfl hsc hmb (st, rt, pool, env, ()) m Q X ?_
  dsimp [lk_tc_state_init]; unfold Func.wp lk_tc_state_init_body
  unfold sfTcStateMem at hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
    refine ⟨chkE0, chkC0, chkL0, _, by framecalc, fun m1 hm1 => ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
      refine ⟨infE0, infC0, infL0, _, by framecalc using hm1, fun m2 hm2 => ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
        refine ⟨wcE0, wcC0, wcL0, _, by framecalc using hm2, fun m3 hm3 => ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
          refine ⟨wE0, wC0, wL0, _, by framecalc using hm3, fun m4 hm4 => ?_⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
            refine ⟨uE0, uC0, uL0, _, by framecalc using hm4, fun m5 hm5 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSetI; dsimp only [vals, Arg.val, lkExprPsetInitSpec]
              refine ⟨dsE0, dsC0, dsL0, _, by framecalc using hm5, fun m6 hm6 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetI; dsimp only [vals, Arg.val, lkExprPsetInitSpec]
                refine ⟨dfE0, dfC0, dfL0, _, by framecalc using hm6, fun m7 hm7 => ?_⟩
                sym => fsteps; ftactic =>
                  rename_i m8 hm8
                  have hNgPre : sfNgenInitKernelFreshSpec (rt, st + 24#64, ()) m8
                      (fun (ok, ()) m11 => ok = 1#32 ∧ Q (1#32,
                        ()) m11) (fun _ _ _ _ => False) := by
                    refine ⟨ngP0, ngN0, regs, live, rm,
                      (cell64 (env + 40#64) envVer ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                       cell64 (st + 16#64) env ⋆ lkExprMapHdrMem (st + 40#64) 0#64 0#64 0#64 ⋆
                       lkExprMapHdrMem (st + 64#64) 0#64 0#64 0#64 ⋆
                       lkExprMapHdrMem (st + 88#64) 0#64 0#64 0#64 ⋆
                       lkExprMapHdrMem (st + 112#64) 0#64 0#64 0#64 ⋆
                       lkExprMapHdrMem (st + 136#64) 0#64 0#64 0#64 ⋆
                       lkExprPsetHdrMem (st + 160#64) 0#64 0#64 0#64 ⋆
                       lkExprPsetHdrMem (st + 184#64) 0#64 0#64 0#64 ⋆
                       cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆ R),
                      hno, by unfold sfEnvVerTag; rw [ite_eq_right henv]; framecalc using hm8,
                      fun s regs1 sCap m9 hgeom1 hs hal hns hle hcap hfit hnone hm9 => ?_⟩
                    have hK1 := hK s regs1 sCap m9 hgeom1 hs hal hns hle hcap hfit hnone
                      (by unfold sfTcStateMem; framecalc using hm9)
                    exact sfCps_mono sfNameMkStrSpec_mono hK1 fun ⟨nm, ⟨⟩⟩ m10 ⟨hnm, p1, n1, R2,
                      hm10, hk3⟩ =>
                      ⟨hnm, p1, n1, R2, hm10, fun m11 hm11 => ⟨rfl, hk3 m11 hm11⟩⟩
                  refine sf_wp_call_m hNg sfNgenInitKernelFreshSpec_mono hNgPre fun ⟨ok,
                    ⟨⟩⟩ m11 ⟨hok, hq⟩ => ?_
                  have hne : ok ≠ 0#32 := by rw [hok]; decide
                  sym => fsteps

/-- `lk_tc_state_destroy(st)` spec when the 4 unused maps + `defeq_failure` are empty (`entries =
0`)
and `ngen`, `infer_type_chk`, and `defeq_success` follow exact chained CPS contracts. -/
@[expose] def sfTcStateDestroySpec : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ (rt : BitVec 64) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ R) m ∧
      sfNgenDestroySpec (rt, st + 24#64, ()) m
        (fun () m1 =>
          lkExprMapDestroySpec (rt, st + 40#64, ()) m1
            (fun () m2 =>
              lkExprMapDestroySpec (rt, st + 64#64, ()) m2
                (fun () m3 =>
                  lkExprMapDestroySpec (rt, st + 88#64, ()) m3
                    (fun () m4 =>
                      lkExprMapDestroySpec (rt, st + 112#64, ()) m4
                        (fun () m5 =>
                          lkExprMapDestroySpec (rt, st + 136#64, ()) m5
                            (fun () m6 =>
                              lkExprPsetDestroySpec (rt, st + 160#64, ()) m6
                                (fun () m7 =>
                                  lkExprPsetDestroySpec (rt, st + 184#64, ()) m7
                                    (fun () m8 =>
                                      ∃ (e0 v0 : BitVec 64) (R8 : Mem 64 → Prop),
                                        (cell64 (st + 16#64) e0 ⋆ cell64 (st + 208#64) v0 ⋆ R8) m8 ∧
                                        ∀ m9, (cell64 (st + 16#64) 0#64 ⋆
                                               cell64 (st + 208#64) 0#64 ⋆ R8) m9 → Q () m9)
                                    (fun _ _ _ _ => False))
                                (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

private theorem sfNgenDestroySpec_mono {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : sfNgenDestroySpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfNgenDestroySpec xs m Q2 X2 := by
  rcases xs with ⟨rt, ng, ⟨⟩⟩
  rcases h with ⟨pfx, n0, R, hm, hk⟩
  exact ⟨pfx, n0, R, hm, fun m1 hm1 =>
    Core.ProofsNameLevel.lkDecCoreSpec_mono (hk m1 hm1) fun _ m2 hq => imp () m2 hq⟩

private theorem sf_c0MheapFreeSpec_mono {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : c0MheapFreeSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    c0MheapFreeSpec xs m Q2 X2 := by
  rcases xs with ⟨mh, p, ⟨⟩⟩
  rcases h with ⟨regs, live, R, hbr⟩
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => imp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hlive, hm, hk⟩
    exact ⟨cap, hlive, hm, fun regs' m' hg hm' => imp _ _ (hk regs' m' hg hm')⟩

private theorem lkExprMapDestroySpec_mono {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkExprMapDestroySpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMapDestroySpec xs m Q2 X2 := by
  rcases xs with ⟨rt, p, ⟨⟩⟩
  rcases h with ⟨es, cap, len, R, hbr⟩
  refine ⟨es, cap, len, R, ?_⟩
  dsimp only at hbr ⊢
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => imp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hlen, hfit, hm, hcl⟩
    refine ⟨slots, hlen, hfit, hm, lkExprMapClearSlotsSpec_mono hcl fun m1 ⟨R1, hm1, hk2⟩ =>
      ⟨R1, hm1, fun m2 hm2 => sf_c0MheapFreeSpec_mono (hk2 m2 hm2) fun () m3 ⟨R2, hm3, hk4⟩ =>
        ⟨R2, hm3, fun m4 hm4 => imp _ _ (hk4 m4 hm4)⟩⟩⟩

private theorem lkExprPsetDestroySpec_mono {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkExprPsetDestroySpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprPsetDestroySpec xs m Q2 X2 := by
  rcases xs with ⟨rt, p, ⟨⟩⟩
  rcases h with ⟨es, cap, len, R, hbr⟩
  refine ⟨es, cap, len, R, ?_⟩
  dsimp only at hbr ⊢
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => imp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hlen, hfit, hm, hcl⟩
    refine ⟨slots, hlen, hfit, hm, lkExprPsetClearSlotsSpec_mono hcl fun m1 ⟨R1, hm1, hk2⟩ =>
      ⟨R1, hm1, fun m2 hm2 => sf_c0MheapFreeSpec_mono (hk2 m2 hm2) fun () m3 ⟨R2, hm3, hk4⟩ =>
        ⟨R2, hm3, fun m4 hm4 => imp _ _ (hk4 m4 hm4)⟩⟩⟩

theorem sfL2_has_tc_state_destroy {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_destroy" sfTcStateDestroySpec := by
  have hNgD := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_ngen_destroy ro hnd)
    (k - stepCost)
  have hMapD := sfL2_has_l1 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_expr_map_destroy ro hnd) (k - stepCost)
  have hSetD := sfL2_has_l1 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_expr_pset_destroy ro hnd) (k - stepCost)
  have hmem : lk_tc_state_destroy ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, R, hm, hk⟩
  refine api.hstep Γ₀ k lk_tc_state_destroy hmem hfl hsc hmb (st, ()) m Q X ?_
  dsimp [lk_tc_state_destroy]; unfold Func.wp lk_tc_state_destroy_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hNgD; dsimp only [vals, Arg.val]
    refine sfNgenDestroySpec_mono hk fun () m1 hk1 => ?_
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
      refine lkExprMapDestroySpec_mono hk1 fun () m2 hk2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
        refine lkExprMapDestroySpec_mono hk2 fun () m3 hk3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
          refine lkExprMapDestroySpec_mono hk3 fun () m4 hk4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
            refine lkExprMapDestroySpec_mono hk4 fun () m5 hk5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
              refine lkExprMapDestroySpec_mono hk5 fun () m6 hk6 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetD; dsimp only [vals, Arg.val]
                refine lkExprPsetDestroySpec_mono hk6 fun () m7 hk7 => ?_
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetD; dsimp only [vals, Arg.val]
                  refine lkExprPsetDestroySpec_mono hk7 fun () m8 ⟨e0, v0, R8, hm8, hk9⟩ => ?_
                  sym => fsteps; tactic => framecalc

/-- `lk_tc_init(tc, st, safety, mrd, fuel, hooks)` spec writing all 120 B of `LkTypeChecker`. -/
@[expose] def sfTcInitSpec : Spec [i64, i64, i32, i64, i64, i64] [] :=
  fun (tc, st, safety, mrd, fuel, hooks, ()) m Q _ =>
    ∃ (st0 lh0 ln0 lp0 : BitVec 64) (ds0 er0 : BitVec 32) (lps0 rd0 mrd0 fuel0 : BitVec 64)
      (err0 pad0 : BitVec 32) (de10 de20 dnm0 hooks0 nms0 pool : BitVec 64)
      (R : Mem 64 → Prop),
      (sfTcMem tc st0 lh0 ln0 lp0 ds0 er0 lps0 rd0 mrd0 fuel0 err0 pad0 de10 de20 dnm0 hooks0 nms0 ⋆
       cell64 (st + 8#64) pool ⋆ R) m ∧
      let mrd' := if mrd = 0#64 then 4096#64 else mrd
      let fuel' := if fuel = 0#64 then 100000000#64 else fuel
      ∀ m', (sfTcMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64 mrd' fuel'
               0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
             cell64 (st + 8#64) pool ⋆ R) m' → Q () m'

theorem sfL2_has_tc_init {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_init" sfTcInitSpec := by
  have hLcI := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_lctx_init ro hnd)
    (k - stepCost)
  have hmem : lk_tc_init ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl
  rintro ⟨tc, st, safety, mrd, fuel, hooks, ⟨⟩⟩ m Q X
    ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0, de10, de20, dnm0,
     hooks0, nms0, pool, R, hm, hQ⟩
  refine api.hstep Γ₀ k lk_tc_init hmem hfl hsc hmb (tc, st, safety, mrd, fuel, hooks, ()) m Q X ?_
  dsimp [lk_tc_init]; unfold Func.wp lk_tc_init_body
  unfold sfTcMem sfKernelDiagMem at hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hLcI; dsimp only [vals, Arg.val, sfLctxInitSpec]
    refine ⟨lh0, ln0, lp0, _, by framecalc, fun m1 hm1 => ?_⟩
    by_cases hmrd : mrd = 0#64 <;> by_cases hfuel : fuel = 0#64 <;> (
      simp only [hmrd, hfuel, ↓reduceIte] at hQ
      try subst hmrd; try subst hfuel
      sym => fsteps; tactic => unfold sfTcMem sfKernelDiagMem; framecalc)

/-- `lk_tc_clear_err(tc)` spec when `diag.expr1 = 0, expr2 = 0, name = 0` (zero `lk_dec` calls). -/
@[expose] def sfTcClearErrZeroSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    ∃ (st rt : BitVec 64) (err pad : BitVec 32) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ sfKernelDiagMem (tc + 72#64) err pad 0#64 0#64 0#64 ⋆ R) m ∧
      ∀ m', (cell64 tc st ⋆ cell64 st rt ⋆
             sfKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆ R) m' → Q () m'

theorem sfL2_has_tc_clear_err_zero {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_clear_err" sfTcClearErrZeroSpec := by
  have hmem : lk_tc_clear_err ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl
  rintro ⟨tc, ⟨⟩⟩ m Q X ⟨st, rt, err, pad, R, hm, hQ⟩
  refine api.hstep Γ₀ k lk_tc_clear_err hmem hfl hsc hmb (tc, ()) m Q X ?_
  dsimp [lk_tc_clear_err]; unfold Func.wp lk_tc_clear_err_body
  unfold sfKernelDiagMem at hm; simp only [BitVec.add_assoc] at hm
  sym => fsteps; tactic => unfold sfKernelDiagMem; simp only [BitVec.add_assoc]; framecalc

/-- `lk_tc_destroy(tc)` spec when `diag` payloads are `0` and `lctx.head = 1#64` (scalar no-op). -/
@[expose] def sfTcDestroyZeroSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    ∃ (st rt ln lp : BitVec 64) (ds er : BitVec 32) (lps rd mrd fuel : BitVec 64)
      (err pad : BitVec 32) (hooks nms : BitVec 64) (R : Mem 64 → Prop),
      (sfTcMem tc st 1#64 ln lp ds er lps rd mrd fuel err pad 0#64 0#64 0#64 hooks nms ⋆
       cell64 st rt ⋆ R) m ∧
      ∀ m', (sfTcMem tc st 1#64 0#64 lp ds er 0#64 rd mrd fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
             cell64 st rt ⋆ R) m' → Q () m'

theorem sfL2_has_tc_destroy_zero {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor + stepCost ≤ k) (hsc : 2 * stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_destroy" sfTcDestroyZeroSpec := by
  have hClr := sfL2_has_tc_clear_err_zero api (Γ₀ := Γ₀) (k := k - stepCost)
    (by omega) (by omega) (by omega)
  have hLcD := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_lctx_destroy ro hnd)
    (k - stepCost)
  have hmem : lk_tc_destroy ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl
  rintro ⟨tc, ⟨⟩⟩ m Q X ⟨st, rt, ln, lp, ds, er, lps, rd, mrd, fuel, err, pad, hooks, nms, R, hm,
    hQ⟩
  refine api.hstep Γ₀ k lk_tc_destroy hmem (by omega) (by omega) hmb (tc, ()) m Q X ?_
  dsimp [lk_tc_destroy]; unfold Func.wp lk_tc_destroy_body
  unfold sfTcMem at hm
  apply wp_call_of_spec; apply hClr; dsimp only [vals, Arg.val, sfTcClearErrZeroSpec]
  refine ⟨st, rt, err, pad, _, by framecalc using hm, fun m1 hm1 => ?_⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hLcD; dsimp only [vals, Arg.val, sfLctxDestroySpec]
    refine ⟨1#64, ln, lp, _, by framecalc, fun m2 hm2 => ?_⟩
    exact Or.inr (by
      dsimp only [lkDecNonFreeSpec]
      rw [ite_eq_left (Or.inr (by simp [isTaggedScalar]))]
      sym => fsteps; tactic => unfold sfTcMem; framecalc)

/-- Zero-call `lk_tc_sync_env(tc)` spec when `st->env_ver == sfEnvVerTag env envVer`. -/
@[expose] def sfTcSyncEnvSameSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    ∃ (st env envVer : BitVec 64) (R : Mem 64 → Prop),
      env ≠ 0#64 ∧
      (cell64 tc st ⋆ cell64 (st + 16#64) env ⋆ cell64 (env + 40#64) envVer ⋆
       cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆ R) m ∧
      Q () m

theorem sfL2_has_tc_sync_env_same {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_sync_env" sfTcSyncEnvSameSpec := by
  have hmem : lk_tc_sync_env ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl
  rintro ⟨tc, ⟨⟩⟩ m Q X ⟨st, env, envVer, R, henv, hm, hQ⟩
  refine api.hstep Γ₀ k lk_tc_sync_env hmem hfl hsc hmb (tc, ()) m Q X ?_
  dsimp [lk_tc_sync_env]; unfold Func.wp lk_tc_sync_env_body
  unfold sfEnvVerTag at hm; rw [ite_eq_right henv] at hm
  sym => fsteps

/-- Exact non-OOM `lk_tc_check_level(tc, l)` spec on `l = 1#64` (`Level.zero`) or `l = succ(0)`. -/
@[expose] def sfTcCheckLevelSimpleSpec : Spec [i64, i64] [i32] :=
  fun (tc, l, ()) m Q _ =>
    ∃ (st rt pool lps : BitVec 64) (R : Mem 64 → Prop),
      lps ≠ 0#64 ∧
      (cell64 tc st ⋆ cell64 (tc + 40#64) lps ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m ∧
      sfLevelCheckStructuralSimpleSpec (rt, pool, l, lps, ()) m
        (fun (r, ()) m' => r = 0#64 ∧ Q (1#32, ()) m') (fun _ _ _ _ => False)

theorem sfL2_has_tc_check_level_simple {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_check_level" sfTcCheckLevelSimpleSpec := by
  have hLv := sfL2_has_l1 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_level_check_structural_simple ro hnd) (k - stepCost)
  have hmem : lk_tc_check_level ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl
  rintro ⟨tc, l, ⟨⟩⟩ m Q X ⟨st, rt, pool, lps, R, hlps, hm, hlv⟩
  refine api.hstep Γ₀ k lk_tc_check_level hmem hfl hsc hmb (tc, l, ()) m Q X ?_
  dsimp [lk_tc_check_level]; unfold Func.wp lk_tc_check_level_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hLv; dsimp only [vals, Arg.val]
    by_cases hl1 : l = 1#64
    · dsimp only [sfLevelCheckStructuralSimpleSpec] at hlv ⊢
      rw [ite_eq_left hl1] at hlv ⊢
      rcases hlv with ⟨_, hq⟩; sym => fsteps
    · dsimp only [sfLevelCheckStructuralSimpleSpec] at hlv ⊢
      rw [ite_eq_right hl1] at hlv ⊢
      rcases hlv with ⟨h1, h2, h3, regs, live, hL, ld, Rl, hbud, ht, ho, hc, hmv, hhp, hml, hk⟩
      exact ⟨h1, h2, h3, regs, live, hL, ld, Rl, hbud, ht, ho, hc, hmv, hhp, hml,
        fun regs' m' hg hm' => by
          rcases hk regs' m' hg hm' with ⟨_, hq⟩; sym => fsteps⟩

/-! ## 4. Layer-2 Core TypeChecker WPs (`ensure_sort`, `check`, `is_def_eq`) via `EngineWpCore` -/

/-- Lift `cCall (semAt Γ₀ k1)` from a `Has` theorem in one line. -/
private theorem sf_cCall_of_has {Γ : Env} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : Γ.Has nm S) {xs : Tup Val as} {m : Mem 64} {k : Post bs}
    (hs : S xs m k (fun _ _ _ _ => False)) : cCall Γ nm as bs xs k m :=
  ⟨k, h xs m k (fun _ _ _ _ => False) hs, fun _ _ hq => hq⟩

/-- Exact `lk_tc_ensure_sort(tc, e, s)` spec on `e = Sort u` (`tag = 3`): increments `e` and returns
`e`. -/
@[expose] def sfTcEnsureSortSortSpec : Spec [i64, i64, i64] [i64] :=
  fun (tc, e, _, ()) m Q _ =>
    isTaggedScalar e = false ∧
    ∃ (st rt : BitVec 64) (hE : LeanObjHdr) (R : Mem 64 → Prop),
      hE.tag = 3#8 ∧
      (cell64 tc st ⋆ cell64 st rt ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆ R) m ∧
      lkIncSpec (e, ()) m (fun () m1 => Q (e, ()) m1) (fun _ _ _ _ => False)

theorem sfL2_has_tc_ensure_sort_sort {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor + 2 * stepCost ≤ k) (hsc : 3 * stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_ensure_sort" sfTcEnsureSortSortSpec := by
  have hSubRefl : ∀ j, EnvSub (semAt Γ₀ j) (semAt Γ₀ j) := fun _ _ _ _ _ _ _ _ h => h
  let j1 := k - stepCost
  let j2 := j1 - stepCost
  let j3 := j2 - stepCost
  have hTag := sfL2_has_l1 api hL1 (by decide) (by decide)
    (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) j3
  have hInc := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_inc ro hnd) j3
  have hDec := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_dec_core ro hnd) j1
  have hmCore : lean__tc_ensure_sort_core ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcWhnf_fns, lkTcWhnfSrc_fns]) rfl rfl
  have hmWrap : lean__tc_ensure_sort ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcWhnf_fns, lkTcWhnfSrc_fns]) rfl rfl
  have hmLk : lk_tc_ensure_sort ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcWhnf_fns, lkTcWhnfSrc_fns]) rfl rfl
  rintro ⟨tc, e, s, ⟨⟩⟩ m Q X ⟨hns, st, rt, hE, R, htag, hm, hinc⟩
  refine api.hstep Γ₀ k lk_tc_ensure_sort hmLk (by omega) (by omega) hmb (tc, e, s, ()) m Q X ?_
  refine lk_tc_ensure_sort_wp _ _ (hSubRefl j1) (tc, e, s, ()) m Q X ?_
  refine ⟨st, _, by framecalc using hm, rt, _, by framecalc using hm, ?_⟩
  refine sf_cCall_of_has
    (fun xs1 m1 Q1 X1 hs1 => api.hstep Γ₀ j1 lean__tc_ensure_sort hmWrap
      (by omega) (by omega) (by omega) xs1 m1 Q1 X1
      (lean__tc_ensure_sort_wp _ _ (hSubRefl j2) xs1 m1 Q1 X1 hs1)) ?_
  dsimp only [leanTcEnsureSortSpec]
  refine sf_cCall_of_has
    (fun xs2 m2 Q2 X2 hs2 => api.hstep Γ₀ j2 lean__tc_ensure_sort_core hmCore
      (by omega) (by omega) (by omega) xs2 m2 Q2 X2
      (lean__tc_ensure_sort_core_wp _ _ (hSubRefl j3) xs2 m2 Q2 X2 hs2)) ?_
  dsimp only [leanTcEnsureSortCoreSpec, cTag, cInc]
  refine sf_cCall_of_has hTag ?_
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hE, cell64 tc st ⋆ cell64 st rt ⋆ R, by framecalc using hm, ?_⟩
  rw [htag]; simp only [show (3#8 : BitVec 8).setWidth 32 = 3#32 from rfl, ↓reduceIte]
  refine sf_cCall_of_has hInc (Core.ProofsNameLevelCtors.lkIncSpec_mono hinc fun () m1 hq1 => ?_)
  dsimp only [cDec]
  exact sf_cCall_of_has hDec (Or.inr (by
    dsimp only [lkDecNonFreeSpec]
    rw [ite_eq_left (Or.inr (by simp [isTaggedScalar]))]; exact hq1))

/-- Exact `lk_tc_check(tc, e, lparams)` spec on `e = Sort u` (`u = 1` or `u = succ 0`,
`lparams = 1#64`, cache miss in `infer_type_chk`): verifies level, allocates `su = succ u` and
`sRes = Sort su`, inserts `(e, sRes)` into `infer_type_chk`, and returns `sRes`! -/
@[expose] def sfTcCheckSortSpec : Spec [i64, i64, i64] [i64] :=
  fun (tc, e, lp, ()) m Q _ =>
    isTaggedScalar e = false ∧ lp ≠ 0#64 ∧
    ∃ (st rt pool env envVer lps0 rd mrd fuel : BitVec 64)
      (hE : LeanObjHdr) (u ed : BitVec 64) (R : Mem 64 → Prop),
      env ≠ 0#64 ∧ hE.tag = 3#8 ∧ hE.other = 1#8 ∧
      (ed >>> (44 : Nat)) = 0#64 ∧ rd.ult mrd = true ∧ fuel ≠ 0#64 ∧
      (cell64 tc st ⋆ cell64 (tc + 40#64) lps0 ⋆ cell64 (tc + 48#64) rd ⋆
       cell64 (tc + 56#64) mrd ⋆ cell64 (tc + 64#64) fuel ⋆ cell (t := i32) (tc + 72#64) 0#32 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
       cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
       LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ R) m ∧
      ∀ m1,
        (cell64 tc st ⋆ cell64 (tc + 40#64) lp ⋆ cell64 (tc + 48#64) (rd + 1#64) ⋆
         cell64 (tc + 56#64) mrd ⋆ cell64 (tc + 64#64) (fuel - 1#64) ⋆
         cell (t := i32) (tc + 72#64) 0#32 ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
         cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆
         LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ R) m1 →
        sfExprMapFindMissSpec (rt, pool, st + 40#64, e, ()) m1 (fun (hit, ()) m2 =>
          hit = 0#64 ∧
          sfLevelCheckStructuralSimpleSpec (rt, pool, u, lp, ()) m2 (fun (lr, ()) m3 =>
            lr = 0#64 ∧
            lkIncSpec (u, ()) m3 (fun () m4 =>
              lkLevelMkSuccSpec (rt, u, ()) m4 (fun (su, ()) m5 =>
                su ≠ 0#64 ∧
                lkExprMkSortSpec (rt, su, ()) m5 (fun (sRes, ()) m6 =>
                  sRes ≠ 0#64 ∧
                  (sfExprMapInsert0Spec (rt, pool, st + 40#64, e, sRes, ()) m6
                    (fun (ins, ()) m7 =>
                      ins ≠ 2#32 ∧
                      ∃ (R7 : Mem 64 → Prop),
                        (cell64 (tc + 40#64) lp ⋆ cell64 (tc + 48#64) (rd + 1#64) ⋆ R7) m7 ∧
                        ∀ m8, (cell64 (tc + 40#64) lps0 ⋆ cell64 (tc + 48#64) rd ⋆ R7) m8 →
                          Q (sRes, ()) m8) (fun _ _ _ _ => False) ∨
                   sfExprMapInsertFreshSpec (rt, pool, st + 40#64, e, sRes, ()) m6
                    (fun (ins, ()) m7 =>
                      ins ≠ 2#32 ∧
                      ∃ (R7 : Mem 64 → Prop),
                        (cell64 (tc + 40#64) lp ⋆ cell64 (tc + 48#64) (rd + 1#64) ⋆ R7) m7 ∧
                        ∀ m8, (cell64 (tc + 40#64) lps0 ⋆ cell64 (tc + 48#64) rd ⋆ R7) m8 →
                          Q (sRes, ()) m8) (fun _ _ _ _ => False)))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

private theorem sfExprMapFindMissSpec_mono {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : sfExprMapFindMissSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfExprMapFindMissSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, pool, p, key, ⟨⟩⟩
  rcases h with ⟨entries, cap, len, R, hm, hbr⟩
  refine ⟨entries, cap, len, R, hm, ?_⟩
  by_cases h0 : cap = 0#64 ∨ entries = 0#64
  · rw [ite_eq_left h0] at hbr ⊢; exact imp _ _ hbr
  · rw [ite_eq_right h0] at hbr ⊢
    rcases hbr with ⟨hdr, d, Fk, es, Rb, hmk, hlen, hlt, hme, hne, hq⟩
    exact ⟨hdr, d, Fk, es, Rb, hmk, hlen, hlt, hme, hne, imp _ _ hq⟩

private theorem sfExprMapFindMissSpec_same {rt pool p key : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : sfExprMapFindMissSpec (rt, pool, p, key, ()) m Q X) :
    sfExprMapFindMissSpec (rt, pool, p, key, ()) m (fun r m' => m' = m ∧ Q r m') X := by
  rcases h with ⟨entries, cap, len, R, hm, hbr⟩
  refine ⟨entries, cap, len, R, hm, ?_⟩
  by_cases h0 : cap = 0#64 ∨ entries = 0#64
  · rw [ite_eq_left h0] at hbr ⊢; exact ⟨rfl, hbr⟩
  · rw [ite_eq_right h0] at hbr ⊢
    rcases hbr with ⟨hdr, d, Fk, es, Rb, hmk, hlen, hlt, hme, hne, hq⟩
    exact ⟨hdr, d, Fk, es, Rb, hmk, hlen, hlt, hme, hne, rfl, hq⟩

private theorem sfLevelCheckStructuralSimpleSpec_mono {xs : Tup Val [i64, i64, i64, i64]}
    {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : sfLevelCheckStructuralSimpleSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfLevelCheckStructuralSimpleSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, pool, l, lp, ⟨⟩⟩
  dsimp only [sfLevelCheckStructuralSimpleSpec] at h ⊢
  by_cases hl1 : l = 1#64
  · rw [ite_eq_left hl1] at h ⊢; exact imp _ _ h
  · rw [ite_eq_right hl1] at h ⊢
    rcases h with ⟨h1, h2, h3, regs, live, hL, ld, R, hb, ht, ho, hc, hmv, hhp, hm, hk⟩
    exact ⟨h1, h2, h3, regs, live, hL, ld, R, hb, ht, ho, hc, hmv, hhp, hm,
      fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩

private theorem lkLevelMkSuccSpec_mono {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLevelMkSuccSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLevelMkSuccSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, u, ⟨⟩⟩
  rcases h with ⟨ud, hud, hbr⟩
  refine ⟨ud, hud, ?_⟩
  by_cases hlt : lkLevelMaxDepth < lkLvlDataDepth ud + 1
  · rw [ite_eq_left hlt] at hbr ⊢
    exact Core.ProofsNameLevel.lkDecCoreSpec_mono hbr fun _ m1 hq => imp _ _ hq
  · rw [ite_eq_right hlt] at hbr ⊢
    rcases hbr with ⟨regs, live, rm, R, hm, hoom, hok⟩
    exact ⟨regs, live, rm, R, hm,
      fun m1 ho hm1 => Core.ProofsNameLevel.lkDecCoreSpec_mono (hoom m1 ho hm1) fun _ m2 hq =>
        imp _ _ hq,
      fun p m' hp => imp _ _ (hok p m' hp)⟩

private theorem lkExprMkSortSpec_mono {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkSortSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkSortSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, u, ⟨⟩⟩
  rcases h with ⟨ud, regs, live, rm, R, hud, hm, hoom, hok⟩
  exact ⟨ud, regs, live, rm, R, hud, hm,
    fun m1 ho hm1 => Core.ProofsNameLevel.lkDecCoreSpec_mono (hoom m1 ho hm1) fun _ m2 hq =>
      imp _ _ hq,
    fun p m' hp => imp _ _ (hok p m' hp)⟩

private theorem sfExprMapInsert0Spec_mono {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : sfExprMapInsert0Spec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfExprMapInsert0Spec xs m Q2 X2 := by
  rcases xs with ⟨rt, pool, p, key, val, ⟨⟩⟩
  rcases h with ⟨regs, live, R, hKey, dKey, Fk, hno, hm, hmk, hK⟩
  exact ⟨regs, live, R, hKey, dKey, Fk, hno, hm, hmk,
    fun ne regs1 nAlloc m1 hg hne hal hle hcap hfit hnone hm1 =>
      let ⟨hmk1, hinc1⟩ := hK ne regs1 nAlloc m1 hg hne hal hle hcap hfit hnone hm1
      ⟨hmk1, Core.ProofsNameLevelCtors.lkIncSpec_mono hinc1 fun () m2 hinc2 =>
        Core.ProofsNameLevelCtors.lkIncSpec_mono hinc2 fun () m3 ⟨R3, hm3, hk4⟩ =>
          ⟨R3, hm3, fun m4 hm4 => imp _ _ (hk4 m4 hm4)⟩⟩⟩

private theorem sfExprMapInsertFreshSpec_mono {xs : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : sfExprMapInsertFreshSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfExprMapInsertFreshSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, pool, p, key, val, ⟨⟩⟩
  rcases h with ⟨regs, live, entries, cap, len, es, oldC, R, hKey, dKey, Fk, hc, hm, hmk, hK⟩
  exact ⟨regs, live, entries, cap, len, es, oldC, R, hKey, dKey, Fk, hc, hm, hmk,
    fun regs1 live1 ne nes nAlloc m1 hg hbr hm1 =>
      let ⟨hmk1, hS⟩ := hK regs1 live1 ne nes nAlloc m1 hg hbr hm1
      ⟨hmk1, fun idx hLt hst =>
        sfCps_mono (S := lkIncSpec) (fun _ _ _ _ _ _ h i =>
          Core.ProofsNameLevelCtors.lkIncSpec_mono h i)
          (hS idx hLt hst) fun () m2 h2 =>
          sfCps_mono (S := lkIncSpec) (fun _ _ _ _ _ _ h i =>
            Core.ProofsNameLevelCtors.lkIncSpec_mono h i)
            h2 fun () m3 ⟨R3, hm3, hk4⟩ => ⟨R3, hm3, fun m4 hm4 => imp _ _ (hk4 m4 hm4)⟩⟩⟩

theorem sfL2_has_tc_check_sort {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor + 3 * stepCost ≤ k) (hsc : 4 * stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_check" sfTcCheckSortSpec := by
  have hSubRefl : ∀ j, EnvSub (semAt Γ₀ j) (semAt Γ₀ j) := fun _ _ _ _ _ _ _ _ h => h
  let j1 := k - stepCost
  let j2 := j1 - stepCost
  let j3 := j2 - stepCost
  have hLoose := sfL2_has_l1 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_expr_has_loose_bvars ro hnd) j3
  have hSync := sfL2_has_tc_sync_env_same api (Γ₀ := Γ₀) (k := j3)
    (by omega) (by omega) (by omega)
  have hFind := sfL2_has_l1 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_expr_map_find_miss ro hnd) j3
  have hTag := sfL2_has_l1 api hL1 (by decide) (by decide)
    (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) j3
  have hGet := sfL2_has_l1 api hL1 (by decide) (by decide)
    (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) j3
  have hChkLv := sfL2_has_tc_check_level_simple api hL1 hnd (k := j3)
    (by omega) (by omega) (by omega)
  have hInc := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_inc ro hnd) j3
  have hSucc := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_level_mk_succ ro hnd) j3
  have hSort := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_expr_mk_sort ro hnd) j3
  have hDec3 := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_dec_core ro hnd) j3
  have hDec1 := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_dec_core ro hnd) j1
  have hIns0 := sfL2_has_l1 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_expr_map_insert0 ro hnd) j3
  have hInsF := sfL2_has_l1 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_expr_map_insert_fresh ro hnd) j3
  have hmCore : lean__tc_infer_type_core ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcInfer_fns, lkTcInferSrc_fns]) rfl rfl
  have hmWrap : lean__tc_check ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcInfer_fns, lkTcInferSrc_fns]) rfl rfl
  have hmLk : lk_tc_check ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcInfer_fns, lkTcInferSrc_fns]) rfl rfl
  rintro ⟨tc, e, lp, ⟨⟩⟩ m Q X
    ⟨hns, hlp, st, rt, pool, env, envVer, lps0, rd, mrd, fuel, hE, u, ed, R,
     henv, htag, hoth, hbvr, hrdLt, hfuel, hm, hK⟩
  refine api.hstep Γ₀ k lk_tc_check hmLk (by omega) (by omega) hmb (tc, e, lp, ()) m Q X ?_
  refine lk_tc_check_wp _ _ (hSubRefl j1) (tc, e, lp, ()) m Q X ?_
  refine ⟨st, _, by framecalc using hm, rt, _, by framecalc using hm, ?_⟩
  refine sf_cCall_of_has
    (fun xs1 m1 Q1 X1 hs1 => api.hstep Γ₀ j1 lean__tc_check hmWrap
      (by omega) (by omega) (by omega) xs1 m1 Q1 X1
      (lean__tc_check_wp _ _ (hSubRefl j2) xs1 m1 Q1 X1 hs1)) ?_
  dsimp only [leanTcCheckSpec, mUpd64]
  refine ⟨lps0, _, by framecalc using hm, fun m1 hm1 => ?_⟩
  refine sf_cCall_of_has
    (fun xs2 m2 Q2 X2 hs2 => api.hstep Γ₀ j2 lean__tc_infer_type_core hmCore
      (by omega) (by omega) (by omega) xs2 m2 Q2 X2
      (lean__tc_infer_type_core_wp _ _ (hSubRefl j3) xs2 m2 Q2 X2 hs2)) ?_
  dsimp only [leanTcInferTypeCoreSpec, cCall1, cCall0]
  refine sf_cCall_of_has hLoose ?_
  dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
  refine ⟨hE, ed, _, by rw [hoth]; framecalc using hm1, ?_⟩
  have hbvr0 : lkDataLooseBVarRange ed = 0 := by
    unfold lkDataLooseBVarRange; rw [hbvr]; rfl
  simp only [hbvr0, ↓reduceIte]
  dsimp only [scopedRecDepthEnter, mRd32]
  refine ⟨0#32, _, by framecalc using hm1, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨rd, mrd, fuel, _, by framecalc using hm1, ?_⟩
  rw [ite_eq_right (by rw [hrdLt]; decide), ite_eq_right hfuel]
  intro m2 hm2
  have hK1 := sfExprMapFindMissSpec_same (hK m2 (by framecalc using hm2))
  refine sf_cCall_of_has hSync ⟨st, env, envVer, _, henv, by framecalc using hm2, ?_⟩
  dsimp only [mTcStPool, mRd64]
  refine ⟨st, _, by framecalc using hm2, pool, _, by framecalc using hm2, ?_⟩
  dsimp only [leanTcInferCoreCache]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine sf_cCall_of_has hFind
    (sfExprMapFindMissSpec_mono hK1 fun ⟨hit, ⟨⟩⟩ m2' ⟨hmeq, hhit, hlv⟩ => ?_)
  subst hmeq; subst hhit
  simp only [show (0#64 : BitVec 64) ≠ 2#64 by decide, ↓reduceIte]
  dsimp only [cTag, cGet, cInc, cDec]
  refine sf_cCall_of_has hTag ?_
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hE, _, by framecalc using hm2, ?_⟩
  rw [htag]
  simp only [show (3#8 : BitVec 8).setWidth 32 = 3#32 from rfl,
    show (3#32 : BitVec 32) ≠ 9#32 by decide, show (3#32 : BitVec 32) ≠ 10#32 by decide,
    show (3#32 : BitVec 32) ≠ 11#32 by decide, show (3#32 : BitVec 32) ≠ 1#32 by decide,
    show (3#32 : BitVec 32) ≠ 2#32 by decide, show (3#32 : BitVec 32) ≠ 0#32 by decide,
    or_self, ↓reduceIte]
  refine sf_cCall_of_has hGet ⟨u, _, by framecalc using hm2, ?_⟩
  refine sf_cCall_of_has hChkLv ⟨st, rt, pool, lp, _, hlp, by framecalc using hm2, ?_⟩
  refine sfLevelCheckStructuralSimpleSpec_mono hlv fun ⟨lr, ⟨⟩⟩ m3 ⟨hlr, hinc⟩ => ⟨hlr, ?_⟩
  simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
  refine sf_cCall_of_has hInc (Core.ProofsNameLevelCtors.lkIncSpec_mono hinc fun () m4 hsucc => ?_)
  refine sf_cCall_of_has hSucc (lkLevelMkSuccSpec_mono hsucc fun ⟨su, ⟨⟩⟩ m5 ⟨hsu, hsort⟩ => ?_)
  dsimp only [mAdoptExpr]; rw [ite_eq_right hsu]
  refine sf_cCall_of_has hSort (lkExprMkSortSpec_mono hsort fun ⟨sRes, ⟨⟩⟩ m6 ⟨hsRes, hins⟩ => ?_)
  dsimp only [mAdoptExpr]; rw [ite_eq_right hsRes]
  refine sf_cCall_of_has hDec3 (Or.inr ?_)
  dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by simp [isTaggedScalar]))]
  refine sf_cCall_of_has hDec3 (Or.inr ?_)
  dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by simp [isTaggedScalar]))]
  have hPost : ∀ (ins : BitVec 32) (m7 : Mem 64),
      (ins ≠ 2#32 ∧ ∃ (R7 : Mem 64 → Prop),
        (cell64 (tc + 40#64) lp ⋆ cell64 (tc + 48#64) (rd + 1#64) ⋆ R7) m7 ∧
        ∀ m8, (cell64 (tc + 40#64) lps0 ⋆ cell64 (tc + 48#64) rd ⋆ R7) m8 → Q (sRes, ()) m8) →
      (if ins = 2#32 then
         mTcFailOom (semAt Γ₀ j3) tc (fun ec =>
           cDec (semAt Γ₀ j3) rt sRes
             (scopedRecDepthExit tc (fun m'' =>
               mWr64 (tc + 40#64) lps0
                 (fun m' =>
                   if false = false then mTcEnsureErr (semAt Γ₀ j1) tc ec (fun m' => Q (0#64,
                     ()) m') m'
                   else cDec (semAt Γ₀ j1) rt 1#64 (fun m' => Q (0#64, ()) m') m') m''))) m7
       else
         scopedRecDepthExit tc (fun m'' =>
           mWr64 (tc + 40#64) lps0
             (fun m' =>
               cDec (semAt Γ₀ j1) rt 1#64 (fun m' => Q (sRes, ()) m') m') m'') m7) := by
    intro ins m7 ⟨hinsNe, R7, hm7, hk8⟩
    rw [ite_eq_right hinsNe]
    dsimp only [scopedRecDepthExit, mUpd64, mWr64]
    refine ⟨rd + 1#64, cell64 (tc + 40#64) lp ⋆ R7, by framecalc using hm7, fun m7a hm7a => ?_⟩
    rw [show rd + 1#64 - 1#64 = rd by exact BitVec.add_sub_cancel rd 1#64] at hm7a
    refine ⟨lp, cell64 (tc + 48#64) rd ⋆ R7, by framecalc using hm7a, fun m8 hm8 => ?_⟩
    exact sf_cCall_of_has hDec1 (Or.inr (by
      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by simp [isTaggedScalar]))]
      exact hk8 m8 (by framecalc using hm8)))
  rcases hins with h0 | hF
  · exact sf_cCall_of_has hIns0 (sfExprMapInsert0Spec_mono h0 fun ⟨ins,
      ⟨⟩⟩ m7 h7 => hPost ins m7 h7)
  · exact sf_cCall_of_has hInsF (sfExprMapInsertFreshSpec_mono hF fun ⟨ins,
      ⟨⟩⟩ m7 h7 => hPost ins m7 h7)

/-- Direct `lean__tc_quick_is_def_eq` WP when `lk_expr_eqv(rt, pool, t, s) == 1#32` (`Sort` equal).
-/
@[expose] def sfTcQuickIsDefEqTrueSpec : Spec t4 tExpU :=
  fun (rt, tc, t, s, ()) m Q _ =>
    ∃ (st pool : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 (st + 8#64) pool ⋆ R) m ∧
      sfExprEqSortSpec (rt, pool, t, s, ()) m
        (fun (eqv, ()) m1 => eqv = 1#32 ∧ Q (true, 1#32, 0#32, ()) m1)
        (fun _ _ _ _ => False)

private theorem sfLevelEqSimpleSpec_same {rt pool u v : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (h : sfLevelEqSimpleSpec (rt, pool, u, v, ()) m Q X) :
    sfLevelEqSimpleSpec (rt, pool, u, v, ()) m (fun r m' => m' = m ∧ Q r m') X := by
  dsimp only [sfLevelEqSimpleSpec] at h ⊢
  rcases h with ⟨h1, hq⟩ | ⟨h1, da, db, hda, hdb, hbr⟩
  · exact Or.inl ⟨h1, rfl, hq⟩
  · refine Or.inr ⟨h1, da, db, hda, hdb, ?_⟩
    rcases hbr with ⟨hd, hq⟩ | ⟨hd, a1, a2, ha, hb, Ra, Rb, t1, t2, m1, m2, hq⟩
    · exact Or.inl ⟨hd, rfl, hq⟩
    · exact Or.inr ⟨hd, a1, a2, ha, hb, Ra, Rb, t1, t2, m1, m2, rfl, hq⟩

private theorem sfLevelEqSimpleSpec_mono' {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : sfLevelEqSimpleSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfLevelEqSimpleSpec xs m Q2 X2 := by
  rcases xs with ⟨_, _, a, b, ⟨⟩⟩
  dsimp only [sfLevelEqSimpleSpec] at h ⊢
  rcases h with ⟨h1, hq⟩ | ⟨h1, da, db, hda, hdb, hbr⟩
  · exact Or.inl ⟨h1, imp _ _ hq⟩
  · refine Or.inr ⟨h1, da, db, hda, hdb, ?_⟩
    rcases hbr with ⟨hd, hq⟩ | ⟨hd, a1, a2, ha, hb, Ra, Rb, t1, t2, m1, m2, hq⟩
    · exact Or.inl ⟨hd, imp _ _ hq⟩
    · exact Or.inr ⟨hd, a1, a2, ha, hb, Ra, Rb, t1, t2, m1, m2, imp _ _ hq⟩

private theorem sfExprEqSortSpec_mono {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : sfExprEqSortSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfExprEqSortSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, pool, a, b, ⟨⟩⟩
  rcases h with ⟨h1, hq⟩ | ⟨h1, h2, h3, ha, hb, da, db, u, v, Ra, Rb, m1, m2, hbr⟩
  · exact Or.inl ⟨h1, imp _ _ hq⟩
  · refine Or.inr ⟨h1, h2, h3, ha, hb, da, db, u, v, Ra, Rb, m1, m2, ?_⟩
    by_cases hhn : da.setWidth 32 ≠ db.setWidth 32
    · rw [ite_eq_left hhn] at hbr ⊢; exact imp _ _ hbr
    · rw [ite_eq_right hhn] at hbr ⊢
      exact ⟨hbr.1, hbr.2.1, sfLevelEqSimpleSpec_mono' hbr.2.2 imp⟩

theorem sfL2_has_tc_quick_is_def_eq_true {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lean__tc_quick_is_def_eq" sfTcQuickIsDefEqTrueSpec := by
  have hEqv := sfL2_has_l1 api hL1 (by decide) (by decide) (sfCanonΓL1_has_expr_eqv_sort ro hnd)
    (k - stepCost)
  have hmem : lean__tc_quick_is_def_eq ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcDefEq_fns, lkTcDefEqSrc_fns]) rfl rfl
  rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X ⟨st, pool, R, hm, heqv⟩
  refine api.hstep Γ₀ k lean__tc_quick_is_def_eq hmem hfl hsc hmb (rt, tc, t, s, ()) m Q X ?_
  dsimp [lean__tc_quick_is_def_eq]; unfold Func.wp lean__tc_quick_is_def_eq_body
  rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
  by_cases hts : t = s
  · subst hts
    rcases heqv with ⟨_, _, hq⟩ | ⟨hne, _⟩
    · sym => fsteps_nogrp
    · exact absurd rfl hne
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hEqv; dsimp only [vals, Arg.val]
      refine sfExprEqSortSpec_mono heqv fun ⟨eqv, ⟨⟩⟩ m1 ⟨heq1, hq1⟩ => ?_
      subst heq1
      sym => fsteps_nogrp

/-- Exact non-OOM `lk_tc_is_def_eq(tc, t, s)` spec for structurally equal `Sort`s (`lk_expr_eqv =
1`)
with an initially empty `defeq_success` (`st + 160#64`), inserting `(t, s)` via cap-tracking
`sfExprPsetInsert0Spec` (`nAlloc = allocCap 512`) and returning `1#32`! -/
@[expose] def sfTcIsDefEqSortEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (tc, t, s, ()) m Q _ =>
    ∃ (st rt pool env envVer rd mrd fuel : BitVec 64) (R : Mem 64 → Prop),
      env ≠ 0#64 ∧ rd.ult mrd = true ∧ fuel ≠ 0#64 ∧
      (cell64 tc st ⋆ cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) mrd ⋆
       cell64 (tc + 64#64) fuel ⋆ cell (t := i32) (tc + 72#64) 0#32 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
       cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆ R) m ∧
      ∀ m1,
        (cell64 tc st ⋆ cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) mrd ⋆
         cell64 (tc + 64#64) (fuel - 1#64) ⋆ cell (t := i32) (tc + 72#64) 0#32 ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
         cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆ R) m1 →
        sfExprEqSortSpec (rt, pool, t, s, ()) m1 (fun (eqv, ()) _ =>
          eqv = 1#32 ∧
          ∀ m3,
            (cell64 tc st ⋆ cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) mrd ⋆
             cell64 (tc + 64#64) (fuel - 1#64) ⋆ cell (t := i32) (tc + 72#64) 0#32 ⋆
             cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
             cell64 (env + 40#64) envVer ⋆ cell64 (st + 208#64) (sfEnvVerTag env envVer) ⋆ R) m3 →
            sfExprPsetInsert0Spec (rt, pool, st + 160#64, t, s, ()) m3
              (fun (ins, ()) m4 => ins ≠ 2#32 ∧ Q (1#32, ()) m4) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

private theorem sfExprPsetInsert0Spec_mono {xs : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : sfExprPsetInsert0Spec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    sfExprPsetInsert0Spec xs m Q2 X2 := by
  rcases xs with ⟨rt, pool, s, t, u, ⟨⟩⟩
  rcases h with ⟨regs, live, R, hT, hU, dT, dU, Ft, Fu, hno, hleH, hm, hmt, hmu, hK⟩
  exact ⟨regs, live, R, hT, hU, dT, dU, Ft, Fu, hno, hleH, hm, hmt, hmu,
    fun ne regs1 nAlloc m1 hg hne hal hle hcap hfit hnone hm1 =>
      let ⟨hmt1, hmu1, hinc1⟩ := hK ne regs1 nAlloc m1 hg hne hal hle hcap hfit hnone hm1
      ⟨hmt1, hmu1, Core.ProofsNameLevelCtors.lkIncSpec_mono hinc1 fun () m2 hinc2 =>
        Core.ProofsNameLevelCtors.lkIncSpec_mono hinc2 fun () m3 ⟨R3, hm3, hk4⟩ =>
          ⟨R3, hm3, fun m4 hm4 => imp _ _ (hk4 m4 hm4)⟩⟩⟩

private theorem sfExprEqSortSpec_same {rt pool t s : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (h : sfExprEqSortSpec (rt, pool, t, s, ()) m Q X) :
    sfExprEqSortSpec (rt, pool, t, s, ()) m (fun r m' => m' = m ∧ Q r m') X := by
  rcases h with ⟨h1, hq⟩ | ⟨h1, h2, h3, ha, hb, da, db, u, v, Ra, Rb, m1, m2, hbr⟩
  · exact Or.inl ⟨h1, rfl, hq⟩
  · refine Or.inr ⟨h1, h2, h3, ha, hb, da, db, u, v, Ra, Rb, m1, m2, ?_⟩
    by_cases hhn : da.setWidth 32 ≠ db.setWidth 32
    · rw [ite_eq_left hhn] at hbr ⊢; exact ⟨rfl, hbr⟩
    · rw [ite_eq_right hhn] at hbr ⊢
      exact ⟨hbr.1, hbr.2.1, sfLevelEqSimpleSpec_same hbr.2.2⟩

theorem sfL2_has_tc_is_def_eq_sort_eq {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor + 3 * stepCost ≤ k) (hsc : 4 * stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_is_def_eq" sfTcIsDefEqSortEqSpec := by
  have hSubRefl : ∀ j, EnvSub (semAt Γ₀ j) (semAt Γ₀ j) := fun _ _ _ _ _ _ _ _ h => h
  let j1 := k - stepCost
  let j2 := j1 - stepCost
  let j3 := j2 - stepCost
  have hSync := sfL2_has_tc_sync_env_same api (Γ₀ := Γ₀) (k := j3)
    (by omega) (by omega) (by omega)
  have hQuick := sfL2_has_tc_quick_is_def_eq_true api hL1 hnd (k := j3)
    (by omega) (by omega) (by omega)
  have hPsetIns := sfL2_has_l1 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_expr_pset_insert0 ro hnd) j2
  have hmCore : lean__tc_is_def_eq_core ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcDefEq_fns, lkTcDefEqSrc_fns]) rfl rfl
  have hmWrap : lean__tc_is_def_eq ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcDefEq_fns, lkTcDefEqSrc_fns]) rfl rfl
  have hmLk : lk_tc_is_def_eq ∈ lkSfTcEngineSccMod.fns :=
    mem_lkSfTcEngineSccMod (by simp [lkTcEngineOwn_fns, lkTcDefEq_fns, lkTcDefEqSrc_fns]) rfl rfl
  rintro ⟨tc, t, s, ⟨⟩⟩ m Q X ⟨st, rt, pool, env, envVer, rd, mrd, fuel, R,
    henv, hrdLt, hfuel, hm, hK⟩
  refine api.hstep Γ₀ k lk_tc_is_def_eq hmLk (by omega) (by omega) hmb (tc, t, s, ()) m Q X ?_
  refine lk_tc_is_def_eq_wp _ _ (hSubRefl j1) (tc, t, s, ()) m Q X ?_
  refine ⟨st, _, by framecalc using hm, rt, _, by framecalc using hm, ?_⟩
  refine sf_cCall_of_has
    (fun xs1 m1 Q1 X1 hs1 => api.hstep Γ₀ j1 lean__tc_is_def_eq hmWrap
      (by omega) (by omega) (by omega) xs1 m1 Q1 X1
      (lean__tc_is_def_eq_wp _ _ (hSubRefl j2) xs1 m1 Q1 X1 hs1)) ?_
  dsimp only [leanTcIsDefEqSpec]
  refine sf_cCall_of_has
    (fun xs2 m2 Q2 X2 hs2 => api.hstep Γ₀ j2 lean__tc_is_def_eq_core hmCore
      (by omega) (by omega) (by omega) xs2 m2 Q2 X2
      (lean__tc_is_def_eq_core_wp _ _ (hSubRefl j3) xs2 m2 Q2 X2 hs2)) ?_
  dsimp only [leanTcIsDefEqCoreSpec, scopedRecDepthEnter, mRd32, cCall0]
  refine ⟨0#32, _, by framecalc using hm, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨rd, mrd, fuel, _, by framecalc using hm, ?_⟩
  rw [ite_eq_right (by rw [hrdLt]; decide), ite_eq_right hfuel]
  intro m1 hm1
  have hK1 := sfExprEqSortSpec_same (hK m1 (by framecalc using hm1))
  refine sf_cCall_of_has hSync ⟨st, env, envVer, _, henv, by framecalc using hm1, ?_⟩
  refine sf_cCall_of_has hQuick ⟨st, pool, _, by framecalc using hm1, ?_⟩
  refine sfExprEqSortSpec_mono hK1 fun ⟨eqv, ⟨⟩⟩ m2 ⟨hmeq, heqv1, hk3⟩ => ⟨heqv1, ?_⟩
  subst hmeq
  simp only [Bool.true_eq_false, ↓reduceIte, decide_true]
  dsimp only [scopedRecDepthExit, mUpd64]
  refine ⟨rd + 1#64, _, by framecalc using hm1, fun m3 hm3 => ?_⟩
  rw [show rd + 1#64 - 1#64 = rd by exact BitVec.add_sub_cancel rd 1#64] at hm3
  dsimp only [mTcStPool, mRd64, cCall1]
  refine ⟨st, _, by framecalc using hm3, pool, _, by framecalc using hm3, ?_⟩
  refine sf_cCall_of_has hPsetIns (sfExprPsetInsert0Spec_mono
    (hk3 m3 (by framecalc using hm3)) fun ⟨ins, ⟨⟩⟩ m4 ⟨hinsNe, hq4⟩ => ?_)
  rw [ite_eq_right hinsNe]; exact hq4

end

private theorem lkSfFullWpL2Plain_std3_bundle : True := by
  let _ := @sf_region216_to_tcState
  let _ := @sf_tcState_to_region216
  let _ := @sf_region120_to_tc
  let _ := @sf_tc_to_region120
  let _ := @sfL2_has_tc_state_init
  let _ := @sfL2_has_tc_state_destroy
  let _ := @sfL2_has_tc_init
  let _ := @sfL2_has_tc_clear_err_zero
  let _ := @sfL2_has_tc_destroy_zero
  let _ := @sfL2_has_tc_sync_env_same
  let _ := @sfL2_has_tc_check_level_simple
  let _ := @sfL2_has_tc_ensure_sort_sort
  let _ := @sfL2_has_tc_check_sort
  let _ := @sfL2_has_tc_quick_is_def_eq_true
  let _ := @sfL2_has_tc_is_def_eq_sort_eq
  trivial

#assert_std3 lkSfFullWpL2Plain_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain

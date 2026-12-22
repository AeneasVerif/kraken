/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpDeclStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.StepSimp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.BvBitsTactics

/-!
# V2 Single-File Driver — Loop, File & Mode-V+JIT WPs + Policy-Free Loop Soundness
(`SingleFile/UnivV2DriverWpLoop`)

`0` ISA imports, `framecalc.check true`, `autoImplicit false`, `XPost := False`, `#assert_std3`,
`0` `sorry`/`axiom`/`unsafe`/`maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev`:
1. Compiled `Func.wpRoInd` WPs for `lk_sf_v2_check_decls_hooks`, `lk_sf_v2_check_decls`,
   `lk_sf_v2_check_decls_native`, `lk_sf_v2_check_file_from_empty`, `lk_sf_v2_check_file_native`,
   `lk_sf_v2_check_file_mode_v_with_jit` (keeping explicit `jit_exec_fn` slot & `.data.rel.ro`
   `lk_sf_native_bin_table` + `sing_heads` loop), and `lk_sf_v2_check_file_mode_v`.
2. Policy-free universal `WFStd3CastB` / `SfDeclLoopInvCastB` soundness (`rc = 0 → WFStd3CastB ∧
   ¬ ∃ t, HasTypeCastB ... False`) for `lk_sf_v2_check_decls_hooks` and
   `lk_sf_v2_check_file_from_empty` on arbitrary decoded `ds : List LkDecl`!
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpLoop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.StepSimp
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.ProofsLeanObj Core.Spec
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs
open Env.QuotProofs
open TypeChecker.Spec
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m
open Spec Spec.Model Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 NativeBinWpCore
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclOwned
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileTcBase
open UnivSingleFileDeclLoop UnivV2DriverWpRo UnivV2DriverWpDeclStep
open scoped LeanQbe.T.FC

set_option framecalc.check true
set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DriverWpLoop leaked arch imports: {arch.toList}"

private theorem bv64_mul8_eq (i : BitVec 64) (h : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public section

/-! ## 1. Compiled QBE WPs (`Func.wpRoInd`) for V2 Loop & File Drivers -/

/-- Compiled QBE WP (`Func.wpRoInd`) for `lk_sf_v2_check_decls_hooks.body` matching V1's exact
`lkSfCheckDeclsHooksSpec`! -/
theorem lk_sf_v2_check_decls_hooks_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hSiM : SpecMono S_stInit)
    (hSdM : SpecMono S_stDest) (hDcM : SpecMono S_decl)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hStInit : Γ.Has "lk_tc_state_init" S_stInit) (hStDest : Γ.Has "lk_tc_state_destroy" S_stDest)
    (hDecl : Γ.Has "lk_sf_v2_check_decl_hooks" S_decl) :
    ∀ xs m Q X, lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_decl xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decls_hooks.body xs m Q X := by
  dsimp [lk_sf_v2_check_decls_hooks]; rintro ⟨rt, pool, env, dp, nd, hooks, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_decls_hooks_body; dsimp only [lkSfCheckDeclsHooksSpec] at h
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hr : rt = 0#64
      · subst hr; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right h0] at h; have ⟨hrt, henv⟩ := not_or.mp h0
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
                  have hnil : ds = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
                  subst hnil; dsimp only [lkSfDeclLoopSpec] at hlp
                  sym => fsteps_nogrp; ftactic =>
                    refine wpRoInd_while_record_mem (ts := [i64, i32]) (α := Unit)
                      (fun _ => (0#64, 0#32, ())) (fun _ => 0)
                      (fun _ ml => lkCps (as := [i64]) (bs := []) S_stDest (stRaw, PUnit.unit)
                        (fun _ m4 => lkCps (as := [i64, i64]) (bs := []) S_free (rt, stRaw, ())
                          (fun _ m5 => Q (0#32, ()) m5) m4) ml)
                      (fun _L hL => by dsimp only [wpRoInd, vals, Arg.val]; exact hL () m2 hlp)
                      fun _L () ml hcur _ => by
                        sym => fsteps; ftactic =>
                          refine wpRoInd_call_m hStDest hSdM hcur fun () m4 h4 => ?_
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
                        exact hL (0#64, 0#32) m2
                          ⟨Nat.zero_le _, rfl,
                            by simpa [Kfin, lkCps, TypeChecker.EngineWpState.lkCps] using hlp⟩)
                      fun _L ⟨i, rc⟩ ml ⟨hile, hrc0, hcur⟩ ih => ?_
                    subst hrc0; dsimp only [Blocks.get] at hile hcur ⊢
                    by_cases hilt : i.toNat < nd.toNat
                    · have hult : i.ult nd = true := by simp [BitVec.ult, hilt]
                      have hdi : i.toNat < ds.length := by omega
                      have hdrop : ds.drop i.toNat = ds[i.toNat] :: ds.drop (i.toNat + 1) :=
                        List.drop_eq_getElem_cons hdi
                      rw [hdrop] at hcur; rcases hcur with ⟨⟨Rd, hcell⟩, hstep⟩
                      have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
                        bv64_mul8_eq i (by omega)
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

theorem lk_sf_v2_check_decls_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_declsH : Spec [i64, i64, i64, i64, i64, i64] [i32]} (hM : SpecMono S_declsH)
    (hDH : Γ.Has "lk_sf_v2_check_decls_hooks" S_declsH) :
    ∀ (rt pool env dp nd : BitVec 64) m Q X,
      lkCps S_declsH (rt, pool, env, dp, nd, 0#64, ()) Q m →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decls.body (rt, pool, env, dp, nd, ()) m Q X := by
  dsimp [lk_sf_v2_check_decls]; intro rt pool env dp nd m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_decls_body
  exact wpRoInd_call_m hDH hM h fun _ _ hq => hq

theorem lk_sf_v2_check_decls_native_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_declsH : Spec [i64, i64, i64, i64, i64, i64] [i32]} (hM : SpecMono S_declsH)
    (hDH : Γ.Has "lk_sf_v2_check_decls_hooks" S_declsH) :
    ∀ (rt pool env dp nd hooks : BitVec 64) m Q X,
      lkCps S_declsH (rt, pool, env, dp, nd, hooks, ()) (fun (rc, ()) m' =>
        Q (rc.setWidth 64, ()) m') m →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decls_native.body (rt, pool, env, dp, nd, hooks, ())
        m Q X := by
  dsimp [lk_sf_v2_check_decls_native]; intro rt pool env dp nd hooks m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_decls_native_body
  sym => fsteps; ftactic =>
    exact wpRoInd_call_m hDH hM h fun ⟨rc, ⟨⟩⟩ m' hq => by sym => fsteps

/-- Compiled QBE WP (`Func.wpRoInd`) for `lk_sf_v2_check_file_from_empty.body` matching V1's exact
`lkSfCheckFileFromEmptySpec`! -/
theorem lk_sf_v2_check_file_from_empty_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_declsH : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hEi : SpecMono S_envInit)
    (hEd : SpecMono S_envDest) (hDh : SpecMono S_declsH)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hEnvInit : Γ.Has "lk_env_init" S_envInit) (hEnvDest : Γ.Has "lk_env_destroy" S_envDest)
    (hDeclsH : Γ.Has "lk_sf_v2_check_decls_hooks" S_declsH) :
    ∀ xs m Q X, lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest S_declsH xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_from_empty.body xs m Q X := by
  dsimp [lk_sf_v2_check_file_from_empty]; rintro ⟨rt, pool, dp, nd, hk, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_file_from_empty_body
  dsimp only [lkSfCheckFileFromEmptySpec] at h
  by_cases hr : rt = 0#64
  · subst hr; simp only [↓reduceIte] at h; sym => fsteps
  · simp only [hr, ↓reduceIte] at h; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hMal hMa h fun ⟨envRaw, ⟨⟩⟩ m1 h1 => ?_
      by_cases he : envRaw = 0#64
      · subst he; simp only [↓reduceIte] at h1; sym => fsteps
      · simp only [he, ↓reduceIte] at h1; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hEnvInit hEi h1 fun () m2 h2 => ?_
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hDeclsH hDh h2 fun ⟨rc, ⟨⟩⟩ m3 h3 => ?_
            sym => fsteps; ftactic =>
              refine wpRoInd_call_m hEnvDest hEd h3 fun () m4 h4 => ?_
              sym => fsteps; ftactic =>
                exact wpRoInd_call_m hFree hFr h4 fun () _ hq => by sym => fsteps

theorem lk_sf_v2_check_file_native_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_file : Spec [i64, i64, i64, i64, i64] [i32]} (hM : SpecMono S_file)
    (hF : Γ.Has "lk_sf_v2_check_file_from_empty" S_file) :
    ∀ (rt pool dp nd hooks : BitVec 64) m Q X,
      lkCps S_file (rt, pool, dp, nd, hooks, ()) (fun (rc, ()) m' =>
        Q (rc.setWidth 64, ()) m') m →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_native.body (rt, pool, dp, nd, hooks, ()) m Q X := by
  dsimp [lk_sf_v2_check_file_native]; intro rt pool dp nd hooks m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_file_native_body
  sym => fsteps; ftactic =>
    exact wpRoInd_call_m hF hM h fun ⟨rc, ⟨⟩⟩ m' hq => by sym => fsteps

/-! ## 2. Exact `lk_sf_v2_check_file_mode_v_with_jit` & `mode_v` Specs & Compiled WPs -/

/-- Exact 16-byte spatial layout of `LkSfV2AccelCtx` (`mctx`, `nb_ctx`). -/
@[expose] def lkSfV2AccelCtxMem (p mctx nbCtx : BitVec 64) : Mem 64 → Prop :=
  cell64 p mctx ⋆ cell64 (p + 8#64) nbCtx

/-- Exact CPS specification of `lk_sf_v2_check_file_mode_v_with_jit` keeping the explicit
`jitExecFn` parameter AND `.data.rel.ro` `lk_sf_native_bin_table` + `sing_heads` initialization! -/
@[expose] def lkSfV2CheckFileModeVWithJitSpec (ro : RoState)
    (S_tblPtr : Spec [] [i64]) (S_tblCnt : Spec [] [i64])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (S_hkInit : Spec [i64, i64, i64, i32] [])
    (S_file : Spec [i64, i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, decls, nDecls, mv, jitExecFn, outHits, ()) m Q _ =>
    if rt = 0#64 ∨ mv = 0#64 then Q (13#32, ()) m
    else ∃ (en : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (mv + 64#64) en ⋆ Re) m ∧
      if en = 0#32 then Q (13#32, ()) m
      else lkCps S_tblPtr () (fun (nbTbl, ()) m0a =>
        lkCps S_tblCnt () (fun (tblCnt, ()) m0b =>
          if (1024#64).ult tblCnt = true then Q (13#32, ()) m0b
          else lkCps S_mal (rt, 624#64 + tblCnt * 8#64, ()) (fun (blk, ()) m1 =>
            if blk = 0#64 then Q (15#32, ()) m1
            else lkCps S_stInit (blk, rt, 0#64, 0#64, ()) (fun (ok, ()) m2 =>
              if ok = 0#32 then lkCps S_free (rt, blk, ()) (fun () m3 => Q (15#32, ()) m3) m2
              else
                ∃ (rslNm evNm resOk prodMk csW cs pins numPins : BitVec 64) (en2 pad2 : BitVec 32)
                  (pCb : BitVec 64)
                  (c0 c1 c2 c3 : BitVec 64) (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 : BitVec 64)
                  (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64)
                  (nt0 nt1 nt2 nt3 nt4 nt5 nt6 : BitVec 64)
                  (nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 : BitVec 64)
                  (a0 a1 : BitVec 64) (shInit : List (BitVec 64)) (Rm : Mem 64 → Prop),
                  ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
                  shInit.length = tblCnt.toNat ∧
                  (lkSfModeVSpecMem mv rslNm evNm resOk prodMk csW cs pins numPins en2 pad2 ⋆
                   lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
                   lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
                   lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
                   lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
                   lkSfNativeBinCtxMem (blk + 504#64)
                     nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
                   lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆
                   array64 (blk + 624#64) shInit ⋆ Rm) m2 ∧
                  ∀ m3,
                    (lkSfModeVSpecMem mv rslNm evNm resOk prodMk csW cs pins numPins en2 pad2 ⋆
                     lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
                     lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
                     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                       resOk prodMk csW cs jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
                     lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
                     lkSfNativeBinCtxMem (blk + 504#64) blk pins numPins nbTbl tblCnt
                       (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
                       resOk prodMk csW 64#64 128#64 0#64 ⋆
                     lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
                     array64 (blk + 624#64) (List.replicate tblCnt.toNat cs) ⋆ Rm) m3 →
                    lkCps S_hkInit (blk + 400#64, pCb, blk + 608#64, 1#32, ()) (fun () m4 =>
                    lkCps S_file (rt, 0#64, decls, nDecls, blk + 400#64, ()) (fun (rc, ()) m5 =>
                      let kDone (m6 : Mem 64) : Prop :=
                        lkCps S_stDest (blk, ()) (fun () m7 =>
                        lkCps S_free (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6
                      if outHits = 0#64 then kDone m5
                      else ∃ (hits oldOut : BitVec 64) (Rh : Mem 64 → Prop),
                        (cell64 (blk + 424#64) hits ⋆ cell64 outHits oldOut ⋆ Rh) m5 ∧
                        ∀ m6, (cell64 (blk + 424#64) hits ⋆ cell64 outHits hits ⋆ Rh) m6 →
                          kDone m6) m4) m3) m1) m0b) m0a) m

theorem lkSfV2CheckFileModeVWithJitSpec_mono {ro : RoState}
    {S_tblPtr : Spec [] [i64]} {S_tblCnt : Spec [] [i64]}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_hkInit : Spec [i64, i64, i64, i32] []}
    {S_file : Spec [i64, i64, i64, i64, i64] [i32]}
    (hTp : SpecMono S_tblPtr) (hTc : SpecMono S_tblCnt)
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSi : SpecMono S_stInit)
    (hSd : SpecMono S_stDest) (hHk : SpecMono S_hkInit) (hFl : SpecMono S_file) :
    SpecMono (lkSfV2CheckFileModeVWithJitSpec ro S_tblPtr S_tblCnt S_mal S_free
      S_stInit S_stDest S_hkInit S_file) := by
  rintro ⟨rt, decls, nDecls, mv, jitFn, outHits, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2CheckFileModeVWithJitSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ mv = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨en, Re, hme, hbr⟩
  refine ⟨en, Re, hme, ?_⟩
  by_cases hen : en = 0#32
  · rw [ite_eq_left hen] at hbr ⊢; exact himp _ _ hbr
  rw [ite_eq_right hen] at hbr ⊢
  refine lkCps_mono hTp hbr fun ⟨nbTbl, ⟨⟩⟩ m0a h0a =>
    lkCps_mono hTc h0a fun ⟨tblCnt, ⟨⟩⟩ m0b h0b => ?_
  by_cases hgt : (1024#64).ult tblCnt = true
  · rw [ite_eq_left hgt] at h0b ⊢; exact himp _ _ h0b
  rw [ite_eq_right hgt] at h0b ⊢
  refine lkCps_mono hMa h0b fun ⟨blk, ⟨⟩⟩ m1 h1 => ?_
  by_cases hblk : blk = 0#64
  · rw [ite_eq_left hblk] at h1 ⊢; exact himp _ _ h1
  rw [ite_eq_right hblk] at h1 ⊢
  refine lkCps_mono hSi h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢; exact lkCps_mono hFr h2 fun () m3 => himp _ _
  rw [ite_eq_right hok] at h2 ⊢
  rcases h2 with ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, shInit, Rm, hCb, hshLen, hm2, hk3⟩
  refine ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, shInit, Rm, hCb, hshLen, hm2, fun m3 hm3 =>
      lkCps_mono hHk (hk3 m3 hm3) fun () m4 h4 =>
      lkCps_mono hFl h4 fun ⟨rc, ⟨⟩⟩ m5 h5 => ?_⟩
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh] at h5 ⊢
    exact lkCps_mono hSd h5 fun () m7 h7 => lkCps_mono hFr h7 fun () m8 => himp _ _
  · rw [ite_eq_right hoh] at h5 ⊢
    rcases h5 with ⟨hits, oldO, Rh, hm5, hk6⟩
    exact ⟨hits, oldO, Rh, hm5, fun m6 hm6 =>
      lkCps_mono hSd (hk6 m6 hm6) fun () m7 h7 => lkCps_mono hFr h7 fun () m8 => himp _ _⟩

private theorem wpRoInd_let_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {bs rs : List Ty}
    {op : Op Val bs} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : op.wp (fun r => wpRoInd ro Γ Ψ Q X (k r) m)) :
    wpRoInd ro Γ Ψ Q X (.let_ op k) m := h

private theorem wpRoInd_jnz_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {c : Arg Val Ty.bool} {t e : Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (he : c.val = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t e) m := ⟨ht, he⟩

private theorem wpRoInd_ret_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {vs : Tup (Arg Val) rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Q (vals vs) m) : wpRoInd ro Γ Ψ Q X (.ret vs) m := h

/-- Compiled QBE WP (`Func.wpRoInd`) for `lk_sf_v2_check_file_mode_v_with_jit.body`! -/
theorem lk_sf_v2_check_file_mode_v_with_jit_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_tblPtr : Spec [] [i64]} {S_tblCnt : Spec [] [i64]}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_hkInit : Spec [i64, i64, i64, i32] []}
    {S_file : Spec [i64, i64, i64, i64, i64] [i32]}
    (hTp : SpecMono S_tblPtr) (hTc : SpecMono S_tblCnt)
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSi : SpecMono S_stInit)
    (hSd : SpecMono S_stDest) (hHk : SpecMono S_hkInit) (hFl : SpecMono S_file)
    (hTblPtr : Γ.Has "lk_sf_v2_native_bin_table_ptr" S_tblPtr)
    (hTblCnt : Γ.Has "lk_sf_v2_native_bin_table_count" S_tblCnt)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hStInit : Γ.Has "lk_tc_state_init" S_stInit) (hStDest : Γ.Has "lk_tc_state_destroy" S_stDest)
    (hHkInit : Γ.Has "lk_cpp0_accel_hooks_init" S_hkInit)
    (hFile : Γ.Has "lk_sf_v2_check_file_from_empty" S_file) :
    ∀ xs m Q X,
      lkSfV2CheckFileModeVWithJitSpec ro S_tblPtr S_tblCnt S_mal S_free S_stInit S_stDest
        S_hkInit S_file xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_mode_v_with_jit.body xs m Q X := by
  dsimp [lk_sf_v2_check_file_mode_v_with_jit]
  rintro ⟨rt, decls, nDecls, mv, jitFn, outHits, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_file_mode_v_with_jit_body
  dsimp only [lkSfV2CheckFileModeVWithJitSpec] at h
  by_cases hrt : rt = 0#64
  · subst hrt; simp only [true_or, ↓reduceIte] at h; sym => fsteps_nogrp
  by_cases hmv : mv = 0#64
  · subst hmv; simp only [or_true, ↓reduceIte] at h; sym => fsteps_nogrp
  rw [ite_eq_right (not_or.mpr ⟨hrt, hmv⟩)] at h
  rcases h with ⟨en, Re, hme, hbr⟩
  by_cases hen : en = 0#32
  · subst hen; simp only [↓reduceIte] at hbr; sym => fsteps
  rw [ite_eq_right hen] at hbr
  sym => fsteps; ftactic =>
    clear hme Re
    refine wpRoInd_call_m hTblPtr hTp hbr fun ⟨nbTbl, ⟨⟩⟩ m0a h0a => ?_
    clear hbr hTblPtr hTp; dsimp only at h0a
    refine wpRoInd_call_m hTblCnt hTc h0a fun ⟨tblCnt, ⟨⟩⟩ m0b h0b => ?_
    clear h0a hTblCnt hTc; dsimp only at h0b
    refine wpRoInd_let_step ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
    refine wpRoInd_jnz_step ?_ ?_
    · intro ht
      have hgt : (1024#64).ult tblCnt = true := by
        simpa [liftCmp, CmpOp.evalBits] using ht
      rw [ite_eq_left hgt] at h0b; exact wpRoInd_ret_step h0b
    intro hf
    have hgt : ¬ (1024#64).ult tblCnt = true := by
      have hf' : (1024#64).ult tblCnt = false := by
        simpa [liftCmp, CmpOp.evalBits] using hf
      simp [hf']
    rw [ite_eq_right hgt] at h0b
    have hle1024 : tblCnt.toNat ≤ 1024 := by
      have hlt : ¬ (1024 : Nat) < tblCnt.toNat := by simpa [BitVec.ult] using hgt
      omega
    refine wpRoInd_let_step ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
    refine wpRoInd_let_step ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
    refine wpRoInd_call_m hMal hMa h0b fun ⟨blk, ⟨⟩⟩ m1 h1 => ?_
    clear h0b hMal hMa; dsimp only at h1
    refine wpRoInd_let_step ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
    refine wpRoInd_jnz_step ?_ ?_
    · intro ht
      have hblk : blk = 0#64 := by
        have : (blk == 0#64) = true := by simpa [liftCmp, CmpOp.evalBits] using ht
        exact beq_iff_eq.mp this
      subst hblk; simp only [↓reduceIte] at h1; exact wpRoInd_ret_step h1
    intro hf
    have hblk : blk ≠ 0#64 := by
      have : (blk == 0#64) = false := by simpa [liftCmp, CmpOp.evalBits] using hf
      exact beq_eq_false_iff_ne.mp this
    rw [ite_eq_right hblk] at h1
    refine wpRoInd_call_m hStInit hSi h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
    clear h1 hStInit hSi; dsimp only at h2
    refine wpRoInd_let_step ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
    refine wpRoInd_jnz_step ?_ ?_
    · intro ht
      have hok : ok = 0#32 := by
        have : (ok == 0#32) = true := by simpa [liftCmp, CmpOp.evalBits] using ht
        exact beq_iff_eq.mp this
      subst hok; simp only [↓reduceIte] at h2
      exact wpRoInd_call_m hFree hFr h2 fun _ _ hq => wpRoInd_ret_step hq
    intro hf
    have hok : ok ≠ 0#32 := by
      have : (ok == 0#32) = false := by simpa [liftCmp, CmpOp.evalBits] using hf
      exact beq_eq_false_iff_ne.mp this
    rw [ite_eq_right hok] at h2
    rcases h2 with ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2,
      pCb, c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
      u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
      nt0, nt1, nt2, nt3, nt4, nt5, nt6,
      nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
      a0, a1, shInit, Rm, hCb, hshLen, hm2, hk3⟩
    unfold lkSfModeVSpecMem lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem
      lkSfNativeBinTrigMem at hm2
    sym =>
      fsteps_nogrp
      · ftactic =>
                have htbl0 : tblCnt ≠ 0#64 := fun h => by subst h; simp at hc
                clear hc; rename_i m2b hm2b
                clearexcept [hm2b, hshLen, htbl0, hle1024, hCb, hk3,
                  hHkInit, hHk, hFile, hFl, hStDest, hSd, hFree, hFr]
                let Rloop : Mem 64 → Prop :=
                  cell64 mv rslNm ⋆ cell64 (mv + 8#64) evNm ⋆
                  cell64 (mv + 16#64) resOk ⋆ cell64 (mv + 24#64) prodMk ⋆
                  cell64 (mv + 32#64) csW ⋆ cell64 (mv + 48#64) pins ⋆
                  cell64 (mv + 56#64) numPins ⋆ cell (t := i32) (mv + 64#64) en2 ⋆
                  cell (t := i32) (mv + 68#64) pad2 ⋆
                  lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
                  lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
                  lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                    resOk prodMk csW cs jitFn 0#64 0#64 64#64 128#64 0#64 ⋆
                  lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
                  lkSfNativeBinCtxMem (blk + 504#64)
                    nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
                  lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ Rm
                have hm2bL : (array64 (blk + 624#64) shInit ⋆
                    cell64 (mv + 40#64) cs ⋆ Rloop) m2b := by
                  dsimp only [Rloop]
                  unfold lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem lkSfNativeBinTrigMem
                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm2b ⊢
                  fperm hm2b
                clear hm2b
                refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
                  (fun si => (si, ())) (fun si => tblCnt.toNat - si.toNat)
                  (fun si ml => si.toNat ≤ tblCnt.toNat ∧
                    (array64 (blk + 624#64)
                      (List.replicate si.toNat cs ++ shInit.drop si.toNat) ⋆
                     cell64 (mv + 40#64) cs ⋆ Rloop) ml)
                  (fun _L hL => by
                    dsimp only [wpRoInd, vals, Arg.val]
                    exact hL 0#64 m2b ⟨Nat.zero_le _, by simpa using hm2bL⟩)
                  fun _L si ml ⟨hsile, hml⟩ ih => ?_
                dsimp only [Blocks.get] at hsile hml ⊢
                by_cases hsilt : si.toNat < tblCnt.toNat
                · have hult : si.ult tblCnt = true := by simp [BitVec.ult, hsilt]
                  have hsiDrop : shInit.drop si.toNat =
                      shInit[si.toNat]'(hshLen ▸ hsilt) :: shInit.drop (si.toNat + 1) :=
                    List.drop_eq_getElem_cons (hshLen ▸ hsilt)
                  rw [hsiDrop, array64_append, List.length_replicate, array64_cons] at hml
                  have hm8 : si * 8#64 = BitVec.ofNat 64 (8 * si.toNat) := by
                    rw [Nat.mul_comm]; exact bv64_mul8_eq si (by omega)
                  have hmlCell : (cell64 (blk + 624#64 + si * 8#64)
                      (shInit[si.toNat]'(hshLen ▸ hsilt)) ⋆ cell64 (mv + 40#64) cs ⋆
                      (array64 (blk + 624#64) (List.replicate si.toNat cs) ⋆
                       array64 (blk + 624#64 + BitVec.ofNat 64 (8 * si.toNat) + 8#64)
                         (shInit.drop (si.toNat + 1)) ⋆ Rloop)) ml := by
                    rw [hm8]; fperm hml
                  have hsi1 : (si + 1).toNat = si.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  clear hml
                  sym =>
                    fsteps
                    · ftactic => rw [hsi1]; omega
                    · ftactic =>
                        refine ⟨by rw [hsi1]; omega, ?_⟩
                        rw [hsi1, List.replicate_succ', List.append_assoc, array64_append,
                          List.length_replicate, List.singleton_append, array64_cons, ← hm8]
                        rename_i ml' hml'
                        have h1 : (cell64 (blk + 624#64 + si * 8#64) cs ⋆
                            cell64 (mv + 40#64) cs ⋆
                            (array64 (blk + 624#64) (List.replicate si.toNat cs) ⋆
                             array64 (blk + 624#64 + BitVec.ofNat 64 (8 * si.toNat) + 8#64)
                               (shInit.drop (si.toNat + 1)) ⋆ Rloop)) ml' := by
                          fperm hml'
                        rw [hm8] at h1 ⊢; fperm h1
                · have hult : si.ult tblCnt = false := by simp [BitVec.ult, hsilt]
                  have hsiEq : si.toNat = tblCnt.toNat := by omega
                  rw [hsiEq, List.drop_eq_nil_of_le (by omega), List.append_nil] at hml
                  clear ih
                  let Rrest1 : Mem 64 → Prop :=
                    array64 (blk + 624#64) (List.replicate tblCnt.toNat cs) ⋆
                    cell64 mv rslNm ⋆ cell64 (mv + 8#64) evNm ⋆ cell64 (mv + 40#64) cs ⋆
                    cell (t := i32) (mv + 64#64) en2 ⋆ cell (t := i32) (mv + 68#64) pad2 ⋆
                    lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
                    lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
                    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                      resOk prodMk csW cs jitFn 0#64 0#64 64#64 128#64 0#64 ⋆
                    lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ Rm
                  have hml1 : (cell64 (mv + 16#64) resOk ⋆ cell64 (mv + 24#64) prodMk ⋆
                      cell64 (mv + 32#64) csW ⋆ cell64 (mv + 48#64) pins ⋆
                      cell64 (mv + 56#64) numPins ⋆
                      lkSfNativeBinCtxMem (blk + 504#64)
                        nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
                      lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ Rrest1) ml := by
                    dsimp only [Rloop] at hml; dsimp only [Rrest1]; fperm hml
                  clear hml
                  unfold lkSfNativeBinCtxMem lkSfV2AccelCtxMem at hml1
                  clearexcept [hml1, hult, htbl0, hCb, hk3,
                    hHkInit, hHk, hFile, hFl, hStDest, hSd, hFree, hFr]
                  sym => fsteps; ftactic =>
                    rename_i m3 hm3
                    have h3 := hk3 m3 (by
                      dsimp only [Rrest1] at hm3
                      unfold lkSfModeVSpecMem lkSfNativeBinCtxMem lkSfV2AccelCtxMem
                      rw [ite_eq_right htbl0]
                      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm3 ⊢
                      fperm hm3)
                    clear hml1 hm3 hk3
                    refine wpRoInd_call_m hHkInit hHk h3 fun _ m4 h4 => ?_
                    clear h3 hHkInit hHk
                    refine wpRoInd_call_m hFile hFl h4 fun ⟨rc, ⟨⟩⟩ m5 h5 => ?_
                    clear h4 hFile hFl; dsimp only at h5
                    intro Js ⟨hJ, _⟩
                    have hFin : ∀ m6, lkCps (as := [i64]) (bs := []) S_stDest (blk, PUnit.unit)
                        (fun _ m7 => lkCps (as := [i64, i64]) (bs := []) S_free
                          (rt, blk, PUnit.unit) (fun _ m8 => Q (rc, PUnit.unit) m8) m7) m6 →
                        Js.1 PUnit.unit m6 := fun m6 h6 =>
                      hJ PUnit.unit m6 (wpRoInd_call_m hStDest hSd h6 fun _ m7 h7 =>
                        wpRoInd_call_m hFree hFr h7 fun _ _ hq => hq)
                    by_cases hoh : outHits = 0#64
                    · rw [ite_eq_left hoh] at h5; subst hoh
                      refine wpRoInd_let_step ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
                      exact wpRoInd_jnz_step
                        (fun h => by cases h) (fun _ => hFin m5 h5)
                    · rw [ite_eq_right hoh] at h5; rcases h5 with ⟨hits, oldO, Rh, hm5, hk6⟩
                      clearexcept [hm5, hk6, hoh, hFin]
                      sym => fsteps; ftactic =>
                        rename_i m6 hm6
                        exact hFin m6 (hk6 m6 (by fperm hm6))
      · ftactic =>
                have htbl0 : tblCnt = 0#64 := BitVec.eq_of_toNat_eq (by
                  have h0 : ¬ 0 < tblCnt.toNat := by
                    simpa [show (0#64 : BitVec 64).toNat = 0 from rfl] using hc
                  have hz : (0#64 : BitVec 64).toNat = 0 := rfl
                  omega)
                clear hc; subst htbl0; rename_i m2b hm2b
                clearexcept [hm2b, hshLen, hCb, hk3,
                  hHkInit, hHk, hFile, hFl, hStDest, hSd, hFree, hFr]
                have hsh0 : shInit = [] := List.eq_nil_of_length_eq_zero (by simpa using hshLen)
                subst hsh0
                let Rrest0 : Mem 64 → Prop :=
                  array64 (blk + 624#64) [] ⋆
                  cell64 mv rslNm ⋆ cell64 (mv + 8#64) evNm ⋆ cell64 (mv + 40#64) cs ⋆
                  cell (t := i32) (mv + 64#64) en2 ⋆ cell (t := i32) (mv + 68#64) pad2 ⋆
                  lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
                  lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
                  lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                    resOk prodMk csW cs jitFn 0#64 0#64 64#64 128#64 0#64 ⋆
                  lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ Rm
                have hm2b0 : (cell64 (mv + 16#64) resOk ⋆ cell64 (mv + 24#64) prodMk ⋆
                    cell64 (mv + 32#64) csW ⋆ cell64 (mv + 48#64) pins ⋆
                    cell64 (mv + 56#64) numPins ⋆
                    lkSfNativeBinCtxMem (blk + 504#64)
                      nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
                    lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ Rrest0) m2b := by
                  dsimp only [Rrest0]
                  unfold lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem lkSfNativeBinTrigMem
                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm2b ⊢
                  fperm hm2b
                clear hm2b
                refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
                  (fun si => (si, ())) (fun _ => 0)
                  (fun si ml => si = 0#64 ∧ ml = m2b)
                  (fun _L hL => by
                    dsimp only [wpRoInd, vals, Arg.val]; exact hL 0#64 m2b ⟨rfl, rfl⟩)
                  fun _L si ml ⟨hsi0, hmlEq⟩ _ => ?_
                subst hsi0; subst hmlEq; dsimp only [Blocks.get]
                unfold lkSfNativeBinCtxMem lkSfV2AccelCtxMem at hm2b0
                sym => fsteps; ftactic =>
                  rename_i m3 hm3
                  have h3 := hk3 m3 (by
                    dsimp only [Rrest0] at hm3
                    unfold lkSfModeVSpecMem lkSfNativeBinCtxMem lkSfV2AccelCtxMem
                    simp only [↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero,
                      BitVec.add_assoc, BitVec.reduceAdd] at hm3 ⊢
                    fperm hm3)
                  clear hm2b0 hm3 hk3
                  refine wpRoInd_call_m hHkInit hHk h3 fun _ m4 h4 => ?_
                  clear h3 hHkInit hHk
                  refine wpRoInd_call_m hFile hFl h4 fun ⟨rc, ⟨⟩⟩ m5 h5 => ?_
                  clear h4 hFile hFl; dsimp only at h5
                  intro Js ⟨hJ, _⟩
                  have hFin : ∀ m6, lkCps (as := [i64]) (bs := []) S_stDest (blk, PUnit.unit)
                      (fun _ m7 => lkCps (as := [i64, i64]) (bs := []) S_free
                        (rt, blk, PUnit.unit) (fun _ m8 => Q (rc, PUnit.unit) m8) m7) m6 →
                      Js.1 PUnit.unit m6 := fun m6 h6 =>
                    hJ PUnit.unit m6 (wpRoInd_call_m hStDest hSd h6 fun _ m7 h7 =>
                      wpRoInd_call_m hFree hFr h7 fun _ _ hq => hq)
                  by_cases hoh : outHits = 0#64
                  · rw [ite_eq_left hoh] at h5; subst hoh
                    refine wpRoInd_let_step ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
                    exact wpRoInd_jnz_step
                      (fun h => by cases h) (fun _ => hFin m5 h5)
                  · rw [ite_eq_right hoh] at h5; rcases h5 with ⟨hits, oldO, Rh, hm5, hk6⟩
                    clearexcept [hm5, hk6, hoh, hFin]
                    sym => fsteps; ftactic =>
                      rename_i m6 hm6
                      exact hFin m6 (hk6 m6 (by fperm hm6))

/-- Specification & compiled WP for `lk_sf_v2_check_file_mode_v` (passing `lk_sf_corevm_exec_cb`
into `lk_sf_v2_check_file_mode_v_with_jit`). -/
@[expose] def lkSfV2CheckFileModeVSpec (ro : RoState)
    (S_jit : Spec [i64, i64, i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, decls, nDecls, mv, outHits, ()) m Q _ =>
    ∃ pExec : BitVec 64,
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
      lkCps S_jit (rt, decls, nDecls, mv, pExec, outHits, ()) Q m

theorem lkSfV2CheckFileModeVSpec_mono {ro : RoState}
    {S_jit : Spec [i64, i64, i64, i64, i64, i64] [i32]} (hJ : SpecMono S_jit) :
    SpecMono (lkSfV2CheckFileModeVSpec ro S_jit) :=
  fun _ _ _ _ _ _ ⟨pExec, hp, h⟩ himp => ⟨pExec, hp, lkCps_mono hJ h himp⟩

theorem lk_sf_v2_check_file_mode_v_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_jit : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hJM : SpecMono S_jit) (hJ : Γ.Has "lk_sf_v2_check_file_mode_v_with_jit" S_jit) :
    ∀ xs m Q X, lkSfV2CheckFileModeVSpec ro S_jit xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_mode_v.body xs m Q X := by
  dsimp [lk_sf_v2_check_file_mode_v]; rintro ⟨rt, decls, nDecls, mv, outHits, ⟨⟩⟩ m Q X ⟨pE, hp, h⟩
  unfold Func.wpRoInd lk_sf_v2_check_file_mode_v_body
  sym => fsteps; ftactic =>
    exact wpRoInd_call_m hJ hJM h fun _ _ hq => by sym => fsteps

/-! ## 3. Policy-Free Universal `WFStd3CastB` Soundness (`decls_hooks` & `file_from_empty`) -/

private theorem lkSfV2DeclLoopSpec_castB_aux
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : lkSfV2LoopStepSoundCastB StInitMem KeepFrame KeepMeta S_declIn S_declOut
      rt pool st envPtr declsPtr hooks) :
    ∀ (idx : Nat) (dsP ptrs : List (BitVec 64)) (ds : List LkDecl)
      (budSub0 bud0 : VBudget) (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv0 : LkEnv) (env0 : Spec.VEnv) (H0 : LkHeapMap)
      (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
      dsP.length = ds.length →
      SfDeclLoopInvCastB rt envPtr budSub0 bud0 oc0 lkenv0 env0 H0 m →
      SfDeclsLiveIn ptrs ds H0 → KeepMeta m →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
       StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr idx ptrs ⋆ KeepFrame ⋆ F_used) m →
      lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks idx dsP m Q →
      lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks idx dsP m (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
            SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            KeepMeta m' ∧ env0.LE env' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F') m')) := by
  intro idx dsP
  induction dsP generalizing idx with
  | nil =>
    intro ptrs ds budSub0 bud0 oc0 lkenv0 env0 H0 F_used m Q hLen hInv hLive hKm hMem hPre
    cases ds with
    | cons _ _ => simp at hLen
    | nil =>
      cases ptrs with
      | cons _ _ => exact absurd hLive.1 (by simp)
      | nil =>
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        exact ⟨hPre, fun _ => ⟨budSub0, bud0, oc0, lkenv0, env0, H0,
          SfDeclsArrayMem declsPtr idx [] ⋆ F_used,
          hInv, hKm, Spec.VEnv.le_refl _, by fperm hMem⟩⟩
  | cons p' ps' ih =>
    intro ptrs ds budSub0 bud0 oc0 lkenv0 env0 H0 F_used m Q hLen hInv hLive hKm hMem hPre
    cases ds with
    | nil => simp at hLen
    | cons d ds' =>
      cases ptrs with
      | nil => exact absurd hLive.1 (by simp)
      | cons p ps =>
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        rcases hPre with ⟨⟨Rd, hCell⟩, hCall⟩
        have hEqP : p' = p := by
          have hArr : (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
              (SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
               SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
               StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by
            have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
                (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
                 StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by fperm hMem
            have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
                SfDeclsArrayMem declsPtr (idx + 1) ps)
              (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
            fperm t2
          have h1 := loadVal_cell64 hCell
          have h2 := loadVal_cell64 hArr
          rw [h1] at h2; exact Option.some.inj h2
        subst p'
        refine ⟨⟨Rd, hCell⟩, ?_⟩
        have hSt := hStep idx p ps d ds' budSub0 bud0 oc0 lkenv0 env0 H0 F_used m _
          hInv hLive hKm hMem hCall
        refine lkCps_mono hOutM hSt fun ⟨rc, ⟨⟩⟩ m1 ⟨h1, hrc⟩ => ?_
        dsimp only at h1 ⊢
        by_cases hrcNe : rc ≠ 0#32
        · rw [ite_eq_left hrcNe] at h1 ⊢; exact ⟨h1, fun h => absurd h hrcNe⟩
        · rw [ite_eq_right hrcNe] at h1 ⊢
          have hrc0 : rc = 0#32 := Classical.not_not.mp hrcNe
          obtain ⟨budSub1, bud1, oc1, lkenv1, env1, H1, F1, hInv1, hKm1, hLe01, hLive1, hMem1⟩ :=
            hrc hrc0
          have hTail := ih (idx + 1) ps ds' budSub1 bud1 oc1 lkenv1 env1 H1 F1 m1 Q
            (by simpa using hLen) hInv1 hLive1 hKm1 hMem1 h1
          refine lkSfDeclLoopSpec_mono hOutM hTail fun ⟨rc2, ⟨⟩⟩ m2 ⟨hq2, hok2⟩ =>
            ⟨hq2, fun h0 => ?_⟩
          obtain ⟨bs2, b2, oc2, lke2, env2, H2, F2, hInv2, hKm2, hLe12, hMem2⟩ := hok2 h0
          exact ⟨bs2, b2, oc2, lke2, env2, H2, F2, hInv2, hKm2,
            Spec.VEnv.le_trans hLe01 hLe12, hMem2⟩

/-- **Policy-Free Universal `lk_sf_v2_check_decls_hooks` Soundness:**
for **ANY** decoded `ds : List LkDecl` (`ds.length < 2 ^ 64`, **ZERO** external `CanonAxOk` /
`SfDeclPolicyOn` assumptions!), `rc = 0#32` implies `WFStd3CastB (fun k => k ≤ 8)` AND
`¬ ∃ t, HasTypeCastB ... False`! -/
theorem lkSfV2CheckDeclsHooksSpec_castB_sound
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDsLt : ds.length < 2 ^ 64)
    (hOutM : SpecMono S_declOut)
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem ScratchOwn)
    (hStep : ∀ stRaw : BitVec 64,
      lkSfV2LoopStepSoundCastB StInitMem (ScratchPad 216#64 stRaw)
        (SfScratchOwned ScratchOwn [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            Spec.VEnv.empty.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName []))))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv),
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
        EnvFreshAligned lkenv' env' ∧
        Spec.VEnv.empty.LE env' ∧
        (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
            (.const stdFalseName [])))
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨upEnv, R0, hm0, hbr⟩
  refine ⟨upEnv, R0, hm0, ?_⟩
  by_cases hu : upEnv ≠ 0#64
  · rw [ite_eq_left hu] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hu] at hbr ⊢
  by_cases hnd : BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hnd] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hnd] at hbr ⊢
  have hmCore0 : (LkLiveHeapInvCore rt H0 ⋆
      (lkEnvLiveMem H0 envPtr {} ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0 := by fperm hEmptyMem
  refine hMh.mal_mono _ _ _ _ _ _
    (hMh.mal_pres (kept := []) (by decide) hmCore0 (fun _ h => nomatch h) hbr)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hst] at h1 ⊢
  obtain ⟨hm1, hOwnSt1, _, _⟩ := hSt1 hst
  have hOwnList1 : SfScratchOwned ScratchOwn [(216#64, stRaw)] m1 := fun bp hbp => by
    rcases List.mem_singleton.mp hbp with rfl; exact hOwnSt1
  have hm1' : (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆
      (lkEnvLiveMem H0 envPtr {} ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
       ScratchPad 216#64 stRaw ⋆ F0)) m1 := by fperm hm1
  refine hTcSt.stInit_mono _ _ _ _ _ _ (hTcSt.stInit_pres hst hm1' hOwnList1 h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢
  obtain ⟨hm2, hOwn2⟩ := hOk2 hok
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hlenP' : dsP.length = ds.length := by
    rw [hlenP, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDsLt]
  have hInv2 : SfDeclLoopInvCastB rt envPtr VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m2 :=
    sfDeclLoopInvCastB_empty (F := StInitMem stRaw rt pool envPtr ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ ScratchPad 216#64 stRaw ⋆ F0) (by fperm hm2)
  have hMem2 : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr {} ⋆
      StInitMem stRaw rt pool envPtr ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      ScratchPad 216#64 stRaw ⋆ F0) m2 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm2
  have hLoop := lkSfV2DeclLoopSpec_castB_aux hOutM (hStep stRaw) 0 dsP ptrs ds
    VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 F0 m2 _
    hlenP' hInv2 hLive0 hOwn2 hMem2 hlp2
  refine ⟨dsP, hlenP, hfitP, lkSfDeclLoopSpec_mono hOutM hLoop fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_⟩
  refine hTcSt.stDest_mono _ _ _ _ _ _ h3 fun () m4 h4 =>
    hMh.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', _, _, hInv', _, _, _⟩ := hRes3 hrc0
  exact ⟨budSub', bud', oc', lkenv', env', hInv'.1, hInv'.2.1, hInv'.2.2.1, hInv'.2.2.2.1,
    fun hF => sfDeclLoopInvCastB_consistent_bounded hInv' hF⟩

/-- **Policy-Free Universal `lk_sf_v2_check_file_from_empty` Soundness:**
for **ANY** decoded `ds : List LkDecl` (`ds.length < 2 ^ 64`), `rc = 0#32` implies
`WFStd3CastB (fun k => k ≤ 8)` AND `¬ ∃ t, HasTypeCastB ... False`! -/
theorem lkSfV2CheckFileFromEmptySpec_castB_sound
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool declsPtr hooks : BitVec 64}
    {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDsLt : ds.length < 2 ^ 64)
    (hOutM : SpecMono S_declOut)
    (hFileHeap : SfCheckFileEmptyHeapOk rt S_mal S_free S_envInit S_envDest ScratchPad ScratchOwn)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem ScratchOwn)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      lkSfV2LoopStepSoundCastB StInitMem (ScratchPad 216#64 stRaw)
        (SfScratchOwned ScratchOwn [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            Spec.VEnv.empty.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName []))))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv),
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
        EnvFreshAligned lkenv' env' ∧
        Spec.VEnv.empty.LE env' ∧
        (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
            (.const stdFalseName [])))
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps] at hPre ⊢
  by_cases hr : rt = 0#64
  · rw [ite_eq_left hr] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right hr] at hPre ⊢
  have hmCore0 : (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0 := by
    fperm hArr0
  refine hFileHeap.mheap.mal_mono _ _ _ _ _ _
    (hFileHeap.mheap.mal_pres (kept := []) (by decide) hmCore0 (fun _ h => nomatch h) hPre)
    fun ⟨envRaw, ⟨⟩⟩ m1 ⟨h1, hEnv1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases he : envRaw = 0#64
  · rw [ite_eq_left he] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right he] at h1 ⊢
  obtain ⟨hm1, _, _, _⟩ := hEnv1 he
  have hm1' : (LkLiveHeapInvCore rt H0 ⋆ region envRaw 64 ⋆
      (SfDeclsArrayMem declsPtr 0 ptrs ⋆ ScratchPad 64#64 envRaw ⋆ F0)) m1 := by fperm hm1
  refine hFileHeap.envInit_mono _ _ _ _ _ _ (hFileHeap.envInit_empty he hm1' h1)
    fun () m2 ⟨h2, hm2⟩ => ?_
  have hDecls := lkSfV2CheckDeclsHooksSpec_castB_sound hDsLt hOutM hFileHeap.mheap hTcSt
    (hStep envRaw) hLive0 (F0 := ScratchPad 64#64 envRaw ⋆ F0) (by fperm hm2) h2
  refine lkSfCheckDeclsHooksSpec_mono hFileHeap.mheap.mal_mono hFileHeap.mheap.free_mono
    hTcSt.stInit_mono hTcSt.stDest_mono hOutM _ _ _ _ _ _ hDecls
    fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ =>
      hFileHeap.envDest_mono _ _ _ _ _ _ h3 fun () m4 h4 =>
      hFileHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, hRes3⟩

end

#assert_std3 lk_sf_v2_check_decls_hooks_wp
#assert_std3 lk_sf_v2_check_decls_wp
#assert_std3 lk_sf_v2_check_decls_native_wp
#assert_std3 lk_sf_v2_check_file_from_empty_wp
#assert_std3 lk_sf_v2_check_file_native_wp
#assert_std3 lkSfV2AccelCtxMem
#assert_std3 lkSfV2CheckFileModeVWithJitSpec
#assert_std3 lkSfV2CheckFileModeVWithJitSpec_mono
#assert_std3 lk_sf_v2_check_file_mode_v_with_jit_wp
#assert_std3 lkSfV2CheckFileModeVSpec
#assert_std3 lkSfV2CheckFileModeVSpec_mono
#assert_std3 lk_sf_v2_check_file_mode_v_wp
#assert_std3 lkSfV2CheckDeclsHooksSpec_castB_sound
#assert_std3 lkSfV2CheckFileFromEmptySpec_castB_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpLoop

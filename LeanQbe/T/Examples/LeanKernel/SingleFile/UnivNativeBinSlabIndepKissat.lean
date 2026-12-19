/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatPhases
public import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
import LeanQbe.T.Det.InlineDet
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.BoundaryKit
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Det.Frame
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Kissat `kissat_solve_bytes` Relocation (`SingleFile/UnivNativeBinSlabIndepKissat`)

100% arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
1. `kissat_solve_bytes_seeded_zs_reloc_canon`: end-to-end relocation of
   `kissat_solve_bytes_seeded` from the canonical anchor `zsKissatCanonPlacement` to ANY valid
   zero-slack 8B-aligned placement (`3456 ≤ wlen`) and ANY two `zsKissatWorkScalEq` workspaces.
2. `kissat_solve_bytes_zs_reloc`: symmetric universal zero-slack 8B-aligned relocation of
   `kissat_solve_bytes` on `kissatModule` (all `wlen ≥ 0`, including `wlen < 3456`).
3. `kissat_solve_bytes_plan_zs_reloc`: lift onto `kissatModule.inlinePlan fullPlan` for direct
   reuse by Bitblast (`bvSolveBufUnit`), `cecUnit`, and `cecFdUnit`.
4. `kissat_init_workspace_plan_zs_reloc_canon`: lift of `kissat_init_workspace_zs_reloc_canon`
   onto `kissatModule.inlinePlan fullPlan` for direct reuse by `cecUnit` / `cecFdUnit`.
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepKissat leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissat

open _root_.Std _root_.Std.ExtHashMap
open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Det
open LeanQbe.T.Native
open LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitExec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitWs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatPhases

public section

/-! ## 1. `fullEnv` / `runEnv` Helpers & Single-Placement Replay -/

private theorem zs_fullEnv_has_solve_bytes_seeded :
    fullEnv.Has "kissat_solve_bytes_seeded" Solver.solveBytesSeededDualSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
      Solver.solveBytesSeededDualSpec, true⟩)
    (zs_fullSpecs_mem_search (by simp [Spec.Search.dualSpecs])) (fun _ _ _ _ _ h => h)

private theorem zs_fullEnv_has_solve_bytes :
    fullEnv.Has "kissat_solve_bytes" Solver.solveBytesDualSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Solver.solveBytesDualSpec, true⟩)
    (zs_fullSpecs_mem_search (by simp [Spec.Search.dualSpecs])) (fun _ _ _ _ _ h => h)

private theorem zs_fullEnv_has_init_workspace :
    fullEnv.Has "kissat_init_workspace" kissatInitWorkspaceFullSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      kissatInitWorkspaceFullSpec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

private theorem zs_fnInitWorkspace_mem_lit :
    (⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩ : Fn) ∈ Internal.fns :=
    List.mem_of_getElem? (i := 11) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_envTerminates_runEnv_k : EnvTerminates kissatModule (runEnv kissatModule) :=
  fun _ _ _ _ _ _ _ ⟨b, f, r, hl, hr, hn, ho⟩ => ⟨b, hl, f, r, hr, hn, ho⟩

private theorem zs_runEnv_of_interpFn {fn : Fn} (hfn : fn ∈ kissatModule.fns)
    {f : Nat} {xs : Tup Val fn.as} {m m' : Mem 64} {r : Tup Val fn.rs}
    (hrun : interpFn kissatModule f fn xs m = .ok r m') :
    runEnv kissatModule fn.name fn.as fn.rs xs m
      (fun rv mv => rv = r ∧ mv = m') (fun _ _ _ _ => False) :=
  ⟨fn.body, f, .ok r m', lookupFn_of_mem full_moduleOk.nodup hfn, hrun,
    (fun h => by cases h), ⟨rfl, rfl⟩⟩

private theorem zs_wp_runEnv_to_interpFn {fn : Fn} (hfn : fn ∈ kissatModule.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hwp : Func.wp (runEnv kissatModule) fn.body xs m Q (fun _ _ _ _ => False)) :
    ∃ f r m', interpFn kissatModule f fn xs m = .ok r m' ∧ Q r m' := by
  have hren := Func.renorm_spec (full_moduleOk.wf_mem hfn) hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  have hna : (reifyFunc fn.body).noStackAlloc = true :=
    ModuleNoStackAlloc.fn_noStackAlloc hfn
  obtain ⟨f, res, hrun, hne, hok⟩ :=
    wp_terminates_flat zs_envTerminates_runEnv_k Q (fun _ _ _ _ => False)
      (reifyFunc fn.body) hna [] [] (pushTup xs []) m .nil hren
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨f, r, m', hrun, hok⟩

private theorem zs_wp_call {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {g : Sym}
    {as bs : List Ty} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (.call g args k) m =
      ∃ (P : Post bs) (E : XPost), Γ g as bs (vals args) m P E ∧
        (∀ r m', P r m' → wp Γ Q X (k r) m') ∧
        (∀ gx cs xs m', E gx cs xs m' → X gx cs xs m') := rfl

private theorem zs_wp_group {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {sig : List (List Ty)} {bs : Tup Cont sig → Blocks Val Cont rs sig}
    {body : Tup Cont sig → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (.group bs body) m =
      ∀ Js : Tup Cont sig, Closed Γ Q X (bs Js) Js → wp Γ Q X (body Js) m := rfl

/-- Single-placement replay of `kissat_solve_bytes_seeded` from verified step witnesses for
`kissat_init_workspace`, `kissat_parse_dimacs_body`, and the post-parse phases. -/
private theorem zs_solve_bytes_seeded_run_one
    {cnfLen wlen : Nat} {fuel seed pb r_out : BitVec 64}
    {ρ : Placement} {m m_iw m_pb m' : Mem 64} {fiw fpb : Nat}
    (hf_f : decide (fuel = (0 : BitVec 64)) = false)
    (hb0 : decide (ρ.base 0 = (0 : BitVec 64)) = false)
    (hb1 : decide (ρ.base 1 = (0 : BitVec 64)) = false)
    (hfi0 : (~~~(0 : BitVec 64) - ρ.base 0).ult (BitVec.ofNat 64 cnfLen) = false)
    (hfi1 : (~~~(0 : BitVec 64) - ρ.base 1).ult (BitVec.ofNat 64 wlen) = false)
    (hpd : (8 - (ρ.base 1 &&& 7) &&& 7) = 0)
    (h34 : (BitVec.ofNat 64 wlen).ult (0 + 3456) = false)
    (hhp_nz : decide (ρ.base 1 + 2304#64 = (0 : BitVec 64)) = false)
    (hiw : interpFn kissatModule fiw
      ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        Src.Internal.kissat_init_workspace_body⟩
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfLen, ρ.base 1,
        BitVec.ofNat 64 wlen, fuel, ()) m = .ok (ρ.base 1 + 2304#64, ()) m_iw)
    (hpb : interpFn kissatModule fpb
      ⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
        Src.Parse.kissat_parse_dimacs_body_body⟩
      (ρ.base 1 + 2304#64, ρ.base 0 + BitVec.ofNat 64 cnfLen, ()) m_iw = .ok (pb, ()) m_pb)
    (hne_p : pb ≠ 1#64 → r_out = pb ∧ m' = m_pb)
    (heq_p : pb = 1#64 →
      ∃ (orig_mv : BitVec 64) (fpp : Nat) (pp : BitVec 64) (m_pp : Mem 64),
        loadVal m_pb i64 (ρ.base 1 + 2304#64) = some orig_mv ∧
        interpFn kissatModule fpp
          ⟨"kissat_preprocess", [i64], [i64], Src.Search.kissat_preprocess_body⟩
          (ρ.base 1 + 2304#64, ()) m_pb = .ok (pp, ()) m_pp ∧
        ((pp = 20#64 ∧ r_out = 20#64 ∧ m' = m_pp) ∨
         (pp ≠ 20#64 ∧
          ∃ (r_sr : BitVec 64) (m_sr : Mem 64),
            ((pp = 10#64 ∧ r_sr = 10#64 ∧ m_sr = m_pp) ∨
             (pp = 0#64 ∧ r_sr = 0#64 ∧ m_sr = m_pp) ∨
             (pp ≠ 10#64 ∧ pp ≠ 0#64 ∧
              storeOk m_pp i64 (ρ.base 1 + 2304#64 + 944#64) ∧
              ∃ fs,
                interpFn kissatModule fs
                  ⟨"kissat_search", [i64], [i64], Src.Search.kissat_search_body⟩
                  (ρ.base 1 + 2304#64, ())
                  (storeMem m_pp i64 (ρ.base 1 + 2304#64 + 944#64) (seed &&& 4294967295#64)) =
                    .ok (r_sr, ()) m_sr)) ∧
            ((r_sr ≠ 10#64 ∧ r_out = r_sr ∧ m' = m_sr) ∨
             (r_sr = 10#64 ∧
              ∃ (fex : Nat) (m_ex : Mem 64) (mx : BitVec 64),
                interpFn kissatModule fex
                  ⟨"kissat_extend", [i64], [], Src.Extend.kissat_extend_body⟩
                  (ρ.base 1 + 2304#64, ()) m_sr = .ok () m_ex ∧
                storeOk m_ex i64 (ρ.base 1 + 2304#64) ∧
                let m_d := storeMem m_ex i64 (ρ.base 1 + 2304#64) orig_mv
                loadVal m_d i64 (ρ.base 1 + 2304#64 + 768#64) = some mx ∧
                storeOk m_d i64 (ρ.base 1 + 2304#64 + 784#64) ∧
                let m_b := storeMem m_d i64 (ρ.base 1 + 2304#64 + 784#64) (mx - orig_mv)
                (((seed >>> ((63#32).signExtend 64)) ≠ 0#64 ∧ r_out = 10#64 ∧ m' = m_b) ∨
                 ((seed >>> ((63#32).signExtend 64)) = 0#64 ∧
                  ∃ (v ok_cm : BitVec 64) (fcm : Nat),
                    loadVal m_b i64 (ρ.base 1 + 2304#64 + 64#64) = some v ∧
                    interpFn kissatModule fcm fnCheckModelLit
                      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfLen,
                        ρ.base 1 + 2304#64, v, orig_mv, ()) m_b = .ok (ok_cm, ()) m' ∧
                    r_out = if ok_cm == 1#64 then 10#64 else 0#64))))))) :
    ∃ f, interpFn kissatModule f
      ⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
        Src.Search.kissat_solve_bytes_seeded_body⟩
      (ρ.base 0, BitVec.ofNat 64 cnfLen, ρ.base 1, BitVec.ofNat 64 wlen, fuel, seed, ()) m =
        .ok (r_out, ()) m' := by
  have hwp : Func.wp (runEnv kissatModule) Src.Search.kissat_solve_bytes_seeded_body
      (ρ.base 0, BitVec.ofNat 64 cnfLen, ρ.base 1, BitVec.ofNat 64 wlen, fuel, seed, ()) m
      (fun rv mv => rv = (r_out, ()) ∧ mv = m') (fun _ _ _ _ => False) := by
    simp only [Func.wp, Src.Search.kissat_solve_bytes_seeded_body, wp_let_cmp_eq,
      wp_let_not_eq, wp_let_sub_eq, wp_let_and_eq, wp_let_add_eq, wp_jnz, wp_ret, vals_nil,
      vals_cons, Arg.val_var, Arg.val_imm, liftCmp, lift1, lift2, cast_eq]
    simp only [CmpOp.evalBits, hf_f, hb0, hb1, hfi0, hfi1, hpd, h34,
      Bool.false_eq_true, false_implies, true_implies, true_and]
    rw [zs_wp_call]
    simp only [vals_cons, vals_nil, Arg.val_var]
    rw [show ρ.base 1 + (0 : BitVec 64) = ρ.base 1 from BitVec.add_zero _,
        show BitVec.ofNat 64 wlen - (0 : BitVec 64) = BitVec.ofNat 64 wlen from BitVec.sub_zero _]
    refine ⟨fun rv mv => rv = (ρ.base 1 + 2304#64, ()) ∧ mv = m_iw, fun _ _ _ _ => False,
      zs_runEnv_of_interpFn zs_fnInitWorkspace_mem_lit hiw, fun _ _ ⟨hrv, hmv⟩ => ?_,
      fun _ _ _ _ h => h⟩
    subst hrv; subst hmv
    simp only [wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
      liftCmp, cast_eq]
    simp only [CmpOp.evalBits, hhp_nz, Bool.false_eq_true, false_implies, true_implies, true_and]
    rw [zs_wp_call]
    simp only [vals_cons, vals_nil, Arg.val_var]
    refine ⟨fun rv mv => rv = (pb, ()) ∧ mv = m_pb, fun _ _ _ _ => False,
      zs_runEnv_of_interpFn zs_fnParseDimacsBody_mem_lit hpb, fun _ _ ⟨hrv, hmv⟩ => ?_,
      fun _ _ _ _ h => h⟩
    subst hrv; subst hmv
    simp only [wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
      liftCmp, cast_eq]
    simp only [CmpOp.evalBits]
    by_cases hpb1 : pb = 1#64
    · have hne_f : decide (pb ≠ (1 : BitVec 64)) = false := by subst hpb1; decide
      simp only [hne_f, Bool.false_eq_true, false_implies, true_implies, true_and]
      obtain ⟨orig_mv, fpp, pp, m_pp, hld_mv, hpp, hpp_cases⟩ := heq_p hpb1
      rw [wp_load]; simp only [Arg.val_var]; refine ⟨orig_mv, hld_mv, ?_⟩
      rw [zs_wp_call]; simp only [vals_cons, vals_nil, Arg.val_var]
      refine ⟨fun rv mv => rv = (pp, ()) ∧ mv = m_pp, fun _ _ _ _ => False,
        zs_runEnv_of_interpFn zs_fnPreprocess_mem_lit hpp, fun _ _ ⟨hrv, hmv⟩ => ?_,
        fun _ _ _ _ h => h⟩
      subst hrv; subst hmv
      simp only [wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
        liftCmp, cast_eq]
      simp only [CmpOp.evalBits]
      rcases hpp_cases with ⟨rfl, rfl, rfl⟩ | ⟨hpp20, r_sr, m_sr, hsr_br, hsr_tail⟩
      · simp
      · have h20_f : decide (pp = (20 : BitVec 64)) = false := decide_eq_false hpp20
        simp only [h20_f, Bool.false_eq_true, false_implies, true_implies, true_and]
        rw [zs_wp_group]; intro Js hJs
        have hJ : Js.1 (r_sr, ()) m_sr := by
          apply hJs.1 (r_sr, ()) m_sr
          simp only [wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var,
            Arg.val_imm, liftCmp, cast_eq]
          simp only [CmpOp.evalBits]
          rcases hsr_tail with ⟨hsr10, rfl, rfl⟩ |
              ⟨rfl, fex, m_ex, mx, hex, hst_ex, hld_mx, hst_b, hseed_br⟩
          · simp [decide_eq_false hsr10]
          · simp only [show decide ((10#64 : BitVec 64) = 10) = true by decide, true_implies,
              Bool.true_eq_false, false_implies, and_true]
            rw [zs_wp_call]; simp only [vals_cons, vals_nil, Arg.val_var]
            refine ⟨fun rv mv => rv = () ∧ mv = m_ex, fun _ _ _ _ => False,
              zs_runEnv_of_interpFn zs_fnExtend_mem_lit hex, fun _ _ ⟨_, hmv⟩ => ?_,
              fun _ _ _ _ h => h⟩
            subst hmv; rw [wp_store]; simp only [Arg.val_var]; refine ⟨hst_ex, ?_⟩
            simp only [wp_let_add_eq, wp_load, wp_let_sub_eq, wp_store, wp_let_sext_eq,
              wp_let_lshr_eq, wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
              Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq]
            simp only [CmpOp.evalBits]
            refine ⟨mx, hld_mx, hst_b, ?_⟩
            have h63 : ((63#32).signExtend 64 : BitVec 64) = (63 : BitVec 64) := by decide
            rcases hseed_br with ⟨hsnz, rfl, rfl⟩ | ⟨hsz, v, ok_cm, fcm, hld_v, hcm, rfl⟩
            · rw [h63] at hsnz
              exact ⟨fun h => absurd (of_decide_eq_true h) hsnz, fun _ => ⟨rfl, rfl⟩⟩
            · rw [h63] at hsz
              refine ⟨fun _ => ?_, fun h =>
                False.elim (of_decide_eq_false h (by simpa using hsz))⟩
              refine ⟨v, hld_v, ?_⟩
              rw [zs_wp_call]; simp only [vals_cons, vals_nil, Arg.val_var]
              refine ⟨fun rv mv => rv = (ok_cm, ()) ∧ mv = m', fun _ _ _ _ => False,
                zs_runEnv_of_interpFn zs_fnCheckModel_mem_lit hcm, fun _ mv ⟨hrv, hmv⟩ => ?_,
                fun _ _ _ _ h => h⟩
              subst hrv; subst hmv; rw [zs_wp_group]; intro Js2 hJs2
              simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm, liftCmp, cast_eq]
              simp only [CmpOp.evalBits]
              by_cases hok1 : ok_cm = 1#64
              · subst hok1
                simpa using hJs2.1 (10#64, ()) mv ⟨rfl, rfl⟩
              · simp only [show decide (ok_cm = (1 : BitVec 64)) = false from decide_eq_false hok1,
                  Bool.false_eq_true, false_implies, true_implies, true_and]
                exact hJs2.1 (0#64, ()) mv ⟨by simp [beq_false_of_ne hok1], rfl⟩
        simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm, liftCmp, cast_eq]
        simp only [CmpOp.evalBits]
        rcases hsr_br with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hpp10, hpp0, hst_rng, fs, hsr⟩
        · simpa using hJ
        · simp only [show decide ((0#64 : BitVec 64) = 10) = false by decide, Bool.false_eq_true,
            false_implies, true_implies, true_and]
          rw [zs_wp_group]; intro Js1 hJs1
          simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm, liftCmp, cast_eq]
          simp only [CmpOp.evalBits]
          simpa using hJs1.1 (0#64, ()) m_sr hJ
        · simp only [show decide (pp = (10 : BitVec 64)) = false from decide_eq_false hpp10,
            Bool.false_eq_true, false_implies, true_implies, true_and]
          rw [zs_wp_group]; intro Js1 hJs1
          simp only [wp_let_cmp_eq, wp_jnz, wp_let_and_eq, wp_let_add_eq, wp_store,
            Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq]
          simp only [CmpOp.evalBits,
            show decide (pp ≠ (0 : BitVec 64)) = true from decide_eq_true hpp0,
            true_implies, Bool.true_eq_false, false_implies, and_true]
          refine ⟨hst_rng, ?_⟩
          rw [zs_wp_call]; simp only [vals_cons, vals_nil, Arg.val_var]
          exact ⟨fun rv mv => rv = (r_sr, ()) ∧ mv = m_sr, fun _ _ _ _ => False,
            zs_runEnv_of_interpFn zs_fnSearch_mem_lit hsr,
            fun _ mv ⟨hrv, hmv⟩ => by subst hrv; subst hmv; exact hJs1.1 (r_sr, ()) mv hJ,
            fun _ _ _ _ h => h⟩
    · have hne_t : decide (pb ≠ (1 : BitVec 64)) = true := decide_eq_true hpb1
      simp only [hne_t, true_implies, Bool.true_eq_false, false_implies, and_true]
      have ⟨hr, hm⟩ := hne_p hpb1
      exact ⟨by simp [hr], hm.symm⟩
  obtain ⟨f, rv, mv, hrun, hrv, hmv⟩ := zs_wp_runEnv_to_interpFn zs_fnSolveBytesSeeded_mem_lit hwp
  subst hrv; subst hmv; exact ⟨f, hrun⟩

/-! ## 2. Universal Zero-Slack `kissat_solve_bytes_seeded` & `kissat_solve_bytes` Relocation -/

/-- Core cross-placement zero-slack relocation of `kissat_solve_bytes_seeded` from the canonical
anchor `ρ₁ = zsKissatCanonPlacement cnfBytes.length wlen` to ANY valid zero-slack 8B-aligned
placement `ρ₂` (`3456 ≤ wlen`), returning EITHER full `ZSMemRel kissatZSCfg` (every run past
`kissat_init_workspace`, including `r = 0#64`!), OR `m' = m` (`fuel = 0`), OR the direct outputs
of `kissat_init_workspace` returning `0#64`. -/
private theorem zs_kissat_sbs_guards {cnfLen wLen : Nat} {fuel : BitVec 64}
    (hfuel0 : fuel ≠ 0#64) (h3456 : 3456 ≤ wLen)
    {ρ : Placement} (hV : ZSValidPlacement kissatZSCfg ρ)
    (hs0 : ρ.size 0 = cnfLen) (hs1 : ρ.size 1 = 3456) (hs2 : ρ.size 2 = wLen - 3456)
    (hcv : ρ.base 2 = ρ.base 1 + 3456#64) :
    decide (fuel = (0 : BitVec 64)) = false ∧ decide (ρ.base 0 = (0 : BitVec 64)) = false ∧
    decide (ρ.base 1 = (0 : BitVec 64)) = false ∧
    (~~~(0 : BitVec 64) - ρ.base 0).ult (BitVec.ofNat 64 cnfLen) = false ∧
    (~~~(0 : BitVec 64) - ρ.base 1).ult (BitVec.ofNat 64 wLen) = false ∧
    (8 - (ρ.base 1 &&& 7) &&& 7) = 0 ∧
    (BitVec.ofNat 64 wLen).ult (0 + 3456) = false := by
  have hf0 := hV.fits 0 (by decide); have hf1 := hV.fits 1 (by decide)
  have hf2 := hV.fits 2 (by decide)
  rw [hs0] at hf0; rw [hs1] at hf1; rw [hs2] at hf2
  have hnn0 := hV.nonnull 0 (by decide); have hnn1 := hV.nonnull 1 (by decide)
  have hal1 := hV.aligned 1 (by decide) rfl
  have hnot0 : ~~~(0 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  have hb2_tn : (ρ.base 2).toNat = (ρ.base 1).toNat + 3456 := by
    rw [hcv, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨decide_eq_false hfuel0, decide_eq_false hnn0, decide_eq_false hnn1, ?_, ?_, ?_, ?_⟩
  · rw [hnot0, BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact decide_eq_false (by omega)
  · rw [hnot0, BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact decide_eq_false (by omega)
  · have hand0 : (ρ.base 1 &&& 7) = 0 := by
      apply BitVec.eq_of_toNat_eq
      have h7 : (7 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
      rw [BitVec.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod]; exact hal1
    rw [hand0]; decide
  · rw [BitVec.ult, BitVec.toNat_ofNat]
    exact decide_eq_false (by change ¬ wLen % 2 ^ 64 < 3456; omega)

private theorem zs_kissat_sbs_disj_m1 {cnfBytes wInit₁ : List UInt8}
    (h3456 : 3456 ≤ wInit₁.length)
    (hV₁ : ZSValidPlacement kissatZSCfg (zsKissatCanonPlacement cnfBytes.length wInit₁.length)) :
    let ρ₁ := zsKissatCanonPlacement cnfBytes.length wInit₁.length
    (cnfBytes.At (ρ₁.base 0)).inter (wInit₁.At (ρ₁.base 1)) = ∅ := by
  intro ρ₁
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
  rw [inter_eq, mem_inter_iff] at hp
  obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp hp.1
  obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp hp.2
  by_cases hj1 : j < 3456
  · exact hV₁.disjoint 0 (by decide) 1 (by decide) (by decide) p ⟨i, hi, hi_eq⟩ ⟨j, hj1, hj_eq⟩
  · exact hV₁.disjoint 0 (by decide) 2 (by decide) (by decide) p ⟨i, hi, hi_eq⟩
      ⟨j - 3456, by change j - 3456 < wInit₁.length - 3456; omega, by
        rw [hj_eq, show ρ₁.base 2 = ρ₁.base 1 + 3456#64 from rfl,
          show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (ρ₁.base 1 + ·) (congrArg (BitVec.ofNat 64) (by omega))⟩

private theorem zs_kissat_sbs_fuel0_wp {cnfLen wLen : Nat} {seed p0 p1 : BitVec 64} {m : Mem 64} :
    Func.wp (runEnv kissatModule) Src.Search.kissat_solve_bytes_seeded_body
      (p0, BitVec.ofNat 64 cnfLen, p1, BitVec.ofNat 64 wLen, 0#64, seed, ())
      m (fun rv mv => rv = (0#64, ()) ∧ mv = m) (fun _ _ _ _ => False) := by
  simp only [Func.wp, Src.Search.kissat_solve_bytes_seeded_body, wp_let_cmp_eq, wp_jnz,
    wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm, CmpOp.evalBits, liftCmp, cast_eq]
  simp

private theorem zs_kissat_sbs_init_fail_wp
    {cnfLen wLen : Nat} {fuel seed : BitVec 64} {ρ : Placement} {m m_iw : Mem 64} {fiw : Nat}
    (hf_f : decide (fuel = (0 : BitVec 64)) = false)
    (hb0 : decide (ρ.base 0 = (0 : BitVec 64)) = false)
    (hb1 : decide (ρ.base 1 = (0 : BitVec 64)) = false)
    (hfi0 : (~~~(0 : BitVec 64) - ρ.base 0).ult (BitVec.ofNat 64 cnfLen) = false)
    (hfi1 : (~~~(0 : BitVec 64) - ρ.base 1).ult (BitVec.ofNat 64 wLen) = false)
    (hpd : (8 - (ρ.base 1 &&& 7) &&& 7) = 0)
    (h34 : (BitVec.ofNat 64 wLen).ult (0 + 3456) = false)
    (hiw : interpFn kissatModule fiw
      ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        Src.Internal.kissat_init_workspace_body⟩
      (ρ.base 0, ρ.base 0 + BitVec.ofNat 64 cnfLen, ρ.base 1,
        BitVec.ofNat 64 wLen, fuel, ()) m = .ok (0#64, ()) m_iw) :
    Func.wp (runEnv kissatModule) Src.Search.kissat_solve_bytes_seeded_body
      (ρ.base 0, BitVec.ofNat 64 cnfLen, ρ.base 1, BitVec.ofNat 64 wLen,
        fuel, seed, ()) m (fun rv mv => rv = (0#64, ()) ∧ mv = m_iw)
      (fun _ _ _ _ => False) := by
  simp only [Func.wp, Src.Search.kissat_solve_bytes_seeded_body, wp_let_cmp_eq,
    wp_let_not_eq, wp_let_sub_eq, wp_let_and_eq, wp_let_add_eq, wp_jnz, wp_ret, vals_nil,
    vals_cons, Arg.val_var, Arg.val_imm, liftCmp, lift1, lift2, cast_eq]
  simp only [CmpOp.evalBits, hf_f, hb0, hb1, hfi0, hfi1, hpd, h34,
    Bool.false_eq_true, false_implies, true_implies, true_and]
  rw [zs_wp_call]
  simp only [vals_cons, vals_nil, Arg.val_var]
  rw [show ρ.base 1 + (0 : BitVec 64) = ρ.base 1 from BitVec.add_zero _,
      show BitVec.ofNat 64 wLen - (0 : BitVec 64) = BitVec.ofNat 64 wLen from BitVec.sub_zero _]
  refine ⟨fun rv mv => rv = (0#64, ()) ∧ mv = m_iw, fun _ _ _ _ => False,
    zs_runEnv_of_interpFn zs_fnInitWorkspace_mem_lit hiw,
    fun _ _ ⟨hrv, hmv⟩ => by
      subst hrv; subst hmv
      simp only [wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var,
        Arg.val_imm, liftCmp, cast_eq]
      simp only [CmpOp.evalBits]; simp,
    fun _ _ _ _ h => h⟩

theorem kissat_solve_bytes_seeded_zs_reloc_canon_core
    {inPtr₂ workPtr₂ : BitVec 64} {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hwlen : wInit₁.length = wInit₂.length) (h3456 : 3456 ≤ wInit₁.length)
    (hbuf₂ : ZSKissatBufsOk inPtr₂ workPtr₂ cnfBytes.length wInit₁.length)
    (heq : zsKissatWorkScalEq wInit₁ wInit₂) (fuel seed : BitVec 64) :
    let ρ₁ := zsKissatCanonPlacement cnfBytes.length wInit₁.length
    let ρ₂ := zsKissatPlacement inPtr₂ workPtr₂ cnfBytes.length wInit₁.length
    let fnSbs : Fn := ⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
      Src.Search.kissat_solve_bytes_seeded_body⟩
    let fnIw : Fn := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩
    let m₁ := (cnfBytes.At (ρ₁.base 0)).union (wInit₁.At (ρ₁.base 1))
    let m₂ := (cnfBytes.At (ρ₂.base 0)).union (wInit₂.At (ρ₂.base 1))
    ∃ f₁ f₂ r m₁' m₂',
      interpFn kissatModule f₁ fnSbs
        (ρ₁.base 0, BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, BitVec.ofNat 64 wInit₁.length,
          fuel, seed, ()) m₁ = .ok (r, ()) m₁' ∧
      interpFn kissatModule f₂ fnSbs
        (ρ₂.base 0, BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1, BitVec.ofNat 64 wInit₁.length,
          fuel, seed, ()) m₂ = .ok (r, ()) m₂' ∧
      ((fuel ≠ 0#64 ∧
        (∃ fi1 m_iw1,
          interpFn kissatModule fi1 fnIw
            (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1,
              BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁ =
            .ok (ρ₁.base 1 + 2304#64, ()) m_iw1) ∧
        ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂') ∨
        (r = 0#64 ∧
          ((fuel = 0#64 ∧ m₁' = m₁ ∧ m₂' = m₂) ∨
            (fuel ≠ 0#64 ∧ ∃ fi1 fi2,
              interpFn kissatModule fi1 fnIw
                (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1,
                  BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁ = .ok (0#64, ()) m₁' ∧
              interpFn kissatModule fi2 fnIw
                (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1,
                  BitVec.ofNat 64 wInit₁.length, fuel, ()) m₂ = .ok (0#64, ()) m₂')))) := by
  intro ρ₁ ρ₂ fnSbs fnIw m₁ m₂
  have hfn := zs_fnSolveBytesSeeded_mem_lit
  have hV₁ : ZSValidPlacement kissatZSCfg ρ₁ := zsValidPlacement_kissatCanon hbuf₂.total_le h3456
  have hV₂ : ZSValidPlacement kissatZSCfg ρ₂ := zsValidPlacement_kissat hbuf₂ h3456
  have hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂ := ⟨hV₁, hV₂, fun r hr => by
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl <;> rfl⟩
  have hgap0_f := zsKissatCanon_gap0_fwd hbuf₂.total_le h3456
  have hgap0_b := zsKissatCanon_gap0_bwd hbuf₂.total_le h3456
  have hgap2 := zsKissatCanon_gap2_fwd hbuf₂.total_le h3456
  have htot := hbuf₂.total_le
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  by_cases hfuel0 : fuel = 0#64
  · subst hfuel0
    obtain ⟨f₁, r1, m₁', hr1, rfl, rfl⟩ :=
      zs_wp_runEnv_to_interpFn hfn (zs_kissat_sbs_fuel0_wp (m := m₁))
    obtain ⟨f₂, r2, m₂', hr2, rfl, rfl⟩ :=
      zs_wp_runEnv_to_interpFn hfn (zs_kissat_sbs_fuel0_wp (m := m₂))
    exact ⟨f₁, f₂, 0#64, m₁, m₂, hr1, hr2, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
  · have ⟨hf_f, h0_1, h1_1, hfit0_1, hfit1_1, hpad1, h34_1⟩ :=
      zs_kissat_sbs_guards (cnfLen := cnfBytes.length) hfuel0 h3456 hV₁ rfl rfl rfl rfl
    have ⟨_, h0_2, h1_2, hfit0_2, hfit1_2, hpad2, h34_2⟩ :=
      zs_kissat_sbs_guards (cnfLen := cnfBytes.length) hfuel0 h3456 hV₂ rfl rfl rfl rfl
    have hw1_eq : wInit₁.length = 3456 + ρ₁.size 2 := by
      change wInit₁.length = 3456 + (wInit₁.length - 3456); omega
    have hw2_eq : wInit₂.length = 3456 + ρ₂.size 2 := by
      change wInit₂.length = 3456 + (wInit₁.length - 3456); omega
    obtain ⟨fiw1, fiw2, ok, m_iw1, m_iw2, hiw1, hiw2, hok_rel⟩ :=
      kissat_init_workspace_zs_reloc_canon hvp rfl rfl rfl hgap2 rfl hw1_eq hw2_eq heq fuel
    have hsz2_add : 3456 + ρ₁.size 2 = wInit₁.length := hw1_eq.symm
    rw [hsz2_add] at hiw1 hiw2
    have hdj_m1 := zs_kissat_sbs_disj_m1 (cnfBytes := cnfBytes) h3456 hV₁
    have hwp1_full : Func.wp (Env.ofModule kissatModule fullEnv) fnSbs.body
        (ρ₁.base 0, BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, BitVec.ofNat 64 wInit₁.length,
          fuel, seed, ()) m₁ (fun _ _ => True) (fun _ _ _ _ => False) := by
      refine full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn),
          ?_⟩
      refine zs_fullEnv_has_solve_bytes_seeded _ _ _ _ ⟨(cnfBytes, wInit₁.length), emp, ?_, ?_, ?_⟩
      · refine ⟨rfl, rfl, hV₁.fits 0 (by decide), ?_⟩
        have hf1 : (ρ₁.base 1).toNat + 3456 < 2 ^ 64 := hV₁.fits 1 (by decide)
        have hf2 : (ρ₁.base 2).toNat + (wInit₁.length - 3456) < 2 ^ 64 := hV₁.fits 2 (by decide)
        have hb2 : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 3456 := by
          change (ρ₁.base 1 + 3456#64).toNat = _; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        change (ρ₁.base 1).toNat + wInit₁.length < 2 ^ 64; omega
      · rw [sep_emp]; exact sep_iff.mpr ⟨_, _, rfl, hdj_m1, rfl, ⟨wInit₁, rfl, rfl⟩⟩
      · intro _ _ _ _ _; trivial
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hiw1 hiw2
      obtain ⟨f₁, r1, m₁', hr1, rfl, rfl⟩ := zs_wp_runEnv_to_interpFn hfn
        (zs_kissat_sbs_init_fail_wp hf_f h0_1 h1_1 hfit0_1 hfit1_1 hpad1 h34_1 hiw1)
      obtain ⟨f₂, r2, m₂', hr2, rfl, rfl⟩ := zs_wp_runEnv_to_interpFn hfn
        (zs_kissat_sbs_init_fail_wp hf_f h0_2 h1_2 hfit0_2 hfit1_2 hpad2 h34_2 hiw2)
      exact ⟨f₁, f₂, 0#64, m₁', m₂', hr1, hr2, Or.inr ⟨rfl, Or.inr ⟨hfuel0, fiw1, fiw2, hiw1,
        hiw2⟩⟩⟩
    | true =>
      simp only [↓reduceIte] at hiw1 hiw2
      have hm_iw : ZSMemRel kissatZSCfg ρ₁ ρ₂ m_iw1 m_iw2 := hok_rel rfl
      simp only [Func.wp, fnSbs, Src.Search.kissat_solve_bytes_seeded_body, wp_let_cmp_eq,
        wp_let_not_eq, wp_let_sub_eq, wp_let_and_eq, wp_let_add_eq, wp_jnz, wp_ret,
        Arg.val_var, Arg.val_imm, liftCmp, lift1, lift2, cast_eq] at hwp1_full
      simp only [CmpOp.evalBits, hf_f, h0_1, h1_1, hfit0_1, hfit1_1, hpad1, h34_1,
        Bool.false_eq_true, false_implies, true_implies, true_and] at hwp1_full
      have hwp_iw := hwp1_full
      rw [zs_wp_call] at hwp_iw
      simp only [vals_cons, vals_nil, Arg.val_var] at hwp_iw
      rw [show ρ₁.base 1 + (0 : BitVec 64) = ρ₁.base 1 from BitVec.add_zero _,
          show BitVec.ofNat 64 wInit₁.length - (0 : BitVec 64) =
            BitVec.ofNat 64 wInit₁.length from BitVec.sub_zero _] at hwp_iw
      obtain ⟨P_iw, E_iw, hΓ_iw, hP_iw, hE_iw⟩ := hwp_iw
      have hΓ0_iw := zs_env_ofModule_zero_exit_i hΓ_iw hE_iw
      have hfnIw := zs_fnInitWorkspace_mem_lit
      have hwp_iw_m := full_moduleOk.ofModule.wp_mem hfnIw
        ⟨List.mem_append_left _ (List.mem_map_of_mem hfnIw), hΓ0_iw.2⟩
      obtain ⟨fiw1', r_iw1, m_iw1', hiw1', hp_iw⟩ :=
        interpFn_terminates_of_wp full_moduleOk rfl hfnIw hwp_iw_m
      have heq_iw : ((ρ₁.base 1 + 2304#64, ()), m_iw1) = (r_iw1, m_iw1') := by
        rw [← detOutcome_eq_of_interpFn hiw1, detOutcome_eq_of_interpFn hiw1']
      rcases Prod.mk.inj heq_iw with ⟨rfl, rfl⟩
      have hwp_after_iw := hP_iw (ρ₁.base 1 + 2304#64, ()) m_iw1 hp_iw
      have hhp1_nz : decide (ρ₁.base 1 + 2304#64 = (0 : BitVec 64)) = false := by
        apply decide_eq_false; intro heq0
        have hf1 := hV₁.fits 1 (by decide)
        have hsz1 : 3456 ≤ ρ₁.size 1 := hV₁.structSize 1 (by decide) fullM6HdrDesc rfl
        have hn := congrArg BitVec.toNat heq0
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
        change _ = 0 at hn; omega
      have hhp2_nz : decide (ρ₂.base 1 + 2304#64 = (0 : BitVec 64)) = false := by
        apply decide_eq_false; intro heq0
        have hf2 := hV₂.fits 1 (by decide)
        have hsz2 : 3456 ≤ ρ₂.size 1 := hV₂.structSize 1 (by decide) fullM6HdrDesc rfl
        have hn := congrArg BitVec.toNat heq0
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
        change _ = 0 at hn; omega
      simp only [wp_let_cmp_eq, wp_jnz, wp_ret, Arg.val_var, Arg.val_imm, liftCmp,
        cast_eq] at hwp_after_iw
      simp only [CmpOp.evalBits, hhp1_nz, Bool.false_eq_true, false_implies,
        true_implies, true_and] at hwp_after_iw
      have hwp_pb := hwp_after_iw
      rw [zs_wp_call] at hwp_pb
      simp only [vals_cons, vals_nil, Arg.val_var] at hwp_pb
      obtain ⟨P_pb, E_pb, hΓ_pb, hP_pb, hE_pb⟩ := hwp_pb
      have hΓ0_pb := zs_env_ofModule_zero_exit_i hΓ_pb hE_pb
      have hce_rel : ZSValRel kissatZSCfg ρ₁ ρ₂ zsKInPtr i64
          (ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length)
          (ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length) :=
        ⟨by decide, cnfBytes.length, Nat.zero_le _, Nat.le_refl _, rfl, rfl⟩
      obtain ⟨fpb, pb, m_pb1, m_pb2, hpb1, hpb2, hp_pb, hm_pb⟩ :=
        zs_step_parse_dimacs_body hvp hgap0_f hgap0_b hgap2 hm_iw hce_rel hΓ0_pb.2
      have hwrap_pb : ∀ (r_out : BitVec 64) (m₁' m₂' : Mem 64),
          (pb ≠ 1#64 → r_out = pb ∧ m₁' = m_pb1 ∧ m₂' = m_pb2) →
          (pb = 1#64 →
            ∃ (orig_mv : BitVec 64) (fpp : Nat) (pp : BitVec 64) (m_pp1 m_pp2 : Mem 64),
              loadVal m_pb1 i64 (ρ₁.base 1 + 2304#64) = some orig_mv ∧
              loadVal m_pb2 i64 (ρ₂.base 1 + 2304#64) = some orig_mv ∧
              interpFn kissatModule fpp
                ⟨"kissat_preprocess", [i64], [i64], Src.Search.kissat_preprocess_body⟩
                (ρ₁.base 1 + 2304#64, ()) m_pb1 = .ok (pp, ()) m_pp1 ∧
              interpFn kissatModule fpp
                ⟨"kissat_preprocess", [i64], [i64], Src.Search.kissat_preprocess_body⟩
                (ρ₂.base 1 + 2304#64, ()) m_pb2 = .ok (pp, ()) m_pp2 ∧
              ((pp = 20#64 ∧ r_out = 20#64 ∧ m₁' = m_pp1 ∧ m₂' = m_pp2) ∨
               (pp ≠ 20#64 ∧
                ∃ (r_sr : BitVec 64) (m_sr1 m_sr2 : Mem 64),
                  ((pp = 10#64 ∧ r_sr = 10#64 ∧ m_sr1 = m_pp1 ∧ m_sr2 = m_pp2) ∨
                   (pp = 0#64 ∧ r_sr = 0#64 ∧ m_sr1 = m_pp1 ∧ m_sr2 = m_pp2) ∨
                   (pp ≠ 10#64 ∧ pp ≠ 0#64 ∧
                    storeOk m_pp1 i64 (ρ₁.base 1 + 2304#64 + 944#64) ∧
                    storeOk m_pp2 i64 (ρ₂.base 1 + 2304#64 + 944#64) ∧
                    ∃ fs,
                      interpFn kissatModule fs
                        ⟨"kissat_search", [i64], [i64], Src.Search.kissat_search_body⟩
                        (ρ₁.base 1 + 2304#64, ())
                        (storeMem m_pp1 i64 (ρ₁.base 1 + 2304#64 +
                          944#64) (seed &&& 4294967295#64)) =
                          .ok (r_sr, ()) m_sr1 ∧
                      interpFn kissatModule fs
                        ⟨"kissat_search", [i64], [i64], Src.Search.kissat_search_body⟩
                        (ρ₂.base 1 + 2304#64, ())
                        (storeMem m_pp2 i64 (ρ₂.base 1 + 2304#64 +
                          944#64) (seed &&& 4294967295#64)) =
                          .ok (r_sr, ()) m_sr2)) ∧
                  ((r_sr ≠ 10#64 ∧ r_out = r_sr ∧ m₁' = m_sr1 ∧ m₂' = m_sr2) ∨
                   (r_sr = 10#64 ∧
                    ∃ (fex : Nat) (m_ex1 m_ex2 : Mem 64) (mx : BitVec 64),
                      interpFn kissatModule fex
                        ⟨"kissat_extend", [i64], [], Src.Extend.kissat_extend_body⟩
                        (ρ₁.base 1 + 2304#64, ()) m_sr1 = .ok () m_ex1 ∧
                      interpFn kissatModule fex
                        ⟨"kissat_extend", [i64], [], Src.Extend.kissat_extend_body⟩
                        (ρ₂.base 1 + 2304#64, ()) m_sr2 = .ok () m_ex2 ∧
                      storeOk m_ex1 i64 (ρ₁.base 1 + 2304#64) ∧
                      storeOk m_ex2 i64 (ρ₂.base 1 + 2304#64) ∧
                      let m_d1 := storeMem m_ex1 i64 (ρ₁.base 1 + 2304#64) orig_mv
                      let m_d2 := storeMem m_ex2 i64 (ρ₂.base 1 + 2304#64) orig_mv
                      loadVal m_d1 i64 (ρ₁.base 1 + 2304#64 + 768#64) = some mx ∧
                      loadVal m_d2 i64 (ρ₂.base 1 + 2304#64 + 768#64) = some mx ∧
                      storeOk m_d1 i64 (ρ₁.base 1 + 2304#64 + 784#64) ∧
                      storeOk m_d2 i64 (ρ₂.base 1 + 2304#64 + 784#64) ∧
                      let m_b1 := storeMem m_d1 i64 (ρ₁.base 1 + 2304#64 + 784#64) (mx - orig_mv)
                      let m_b2 := storeMem m_d2 i64 (ρ₂.base 1 + 2304#64 + 784#64) (mx - orig_mv)
                      (((seed >>> ((63#32).signExtend 64)) ≠ 0#64 ∧ r_out = 10#64 ∧
                        m₁' = m_b1 ∧ m₂' = m_b2) ∨
                       ((seed >>> ((63#32).signExtend 64)) = 0#64 ∧
                        ∃ (v1 v2 ok_cm : BitVec 64) (fcm : Nat),
                          loadVal m_b1 i64 (ρ₁.base 1 + 2304#64 + 64#64) = some v1 ∧
                          loadVal m_b2 i64 (ρ₂.base 1 + 2304#64 + 64#64) = some v2 ∧
                          interpFn kissatModule fcm fnCheckModelLit
                            (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length,
                              ρ₁.base 1 + 2304#64, v1, orig_mv, ()) m_b1 = .ok (ok_cm, ()) m₁' ∧
                          interpFn kissatModule fcm fnCheckModelLit
                            (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length,
                              ρ₂.base 1 + 2304#64, v2, orig_mv, ()) m_b2 = .ok (ok_cm, ()) m₂' ∧
                          r_out = if ok_cm == 1#64 then 10#64 else 0#64))))))) →
          ∃ f₁ f₂,
            interpFn kissatModule f₁ fnSbs
              (ρ₁.base 0, BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, BitVec.ofNat 64 wInit₁.length,
                fuel, seed, ()) m₁ = .ok (r_out, ()) m₁' ∧
            interpFn kissatModule f₂ fnSbs
              (ρ₂.base 0, BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1, BitVec.ofNat 64 wInit₁.length,
                fuel, seed, ()) m₂ = .ok (r_out, ()) m₂' := by
        intro r_out m₁' m₂' hne1 heq1
        obtain ⟨f₁, hrun₁⟩ := zs_solve_bytes_seeded_run_one hf_f h0_1 h1_1 hfit0_1 hfit1_1 hpad1
          h34_1 hhp1_nz hiw1 hpb1 (fun h => ⟨(hne1 h).1, (hne1 h).2.1⟩) (fun h => by
            obtain ⟨orig_mv, fpp, pp, m_pp1, m_pp2, h1, _, hpp1, _, hc⟩ := heq1 h
            refine ⟨orig_mv, fpp, pp, m_pp1, h1, hpp1, ?_⟩
            rcases hc with ⟨h1, h2, h3, _⟩ | ⟨h20, r_sr, m_sr1, m_sr2, hsr, htl⟩
            · exact Or.inl ⟨h1, h2, h3⟩
            · refine Or.inr ⟨h20, r_sr, m_sr1, ?_, ?_⟩
              · rcases hsr with ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩ | ⟨a, b, c, _, fs, hs1, _⟩
                · exact Or.inl ⟨a, b, c⟩
                · exact Or.inr (Or.inl ⟨a, b, c⟩)
                · exact Or.inr (Or.inr ⟨a, b, c, fs, hs1⟩)
              · rcases htl with ⟨a, b, c, _⟩ |
                    ⟨rfl, fex, m_ex1, m_ex2, mx, he1, _, hs1, _, hm1, _, hb1, _, hsb⟩
                · exact Or.inl ⟨a, b, c⟩
                · refine Or.inr ⟨rfl, fex, m_ex1, mx, he1, hs1, hm1, hb1, ?_⟩
                  rcases hsb with ⟨a, b, c, _⟩ | ⟨a, v1, _, ok_cm, fcm, hv1, _, hcm1, _, hr⟩
                  · exact Or.inl ⟨a, b, c⟩
                  · exact Or.inr ⟨a, v1, ok_cm, fcm, hv1, hcm1, hr⟩)
        obtain ⟨f₂, hrun₂⟩ := zs_solve_bytes_seeded_run_one hf_f h0_2 h1_2 hfit0_2 hfit1_2 hpad2
          h34_2 hhp2_nz hiw2 hpb2 (fun h => ⟨(hne1 h).1, (hne1 h).2.2⟩) (fun h => by
            obtain ⟨orig_mv, fpp, pp, m_pp1, m_pp2, _, h2, _, hpp2, hc⟩ := heq1 h
            refine ⟨orig_mv, fpp, pp, m_pp2, h2, hpp2, ?_⟩
            rcases hc with ⟨h1, h2, _, h4⟩ | ⟨h20, r_sr, m_sr1, m_sr2, hsr, htl⟩
            · exact Or.inl ⟨h1, h2, h4⟩
            · refine Or.inr ⟨h20, r_sr, m_sr2, ?_, ?_⟩
              · rcases hsr with ⟨a, b, _, d⟩ | ⟨a, b, _, d⟩ | ⟨a, b, _, d, fs, _, hs2⟩
                · exact Or.inl ⟨a, b, d⟩
                · exact Or.inr (Or.inl ⟨a, b, d⟩)
                · exact Or.inr (Or.inr ⟨a, b, d, fs, hs2⟩)
              · rcases htl with ⟨a, b, _, d⟩ |
                    ⟨rfl, fex, m_ex1, m_ex2, mx, _, he2, _, hs2, _, hm2, _, hb2, hsb⟩
                · exact Or.inl ⟨a, b, d⟩
                · refine Or.inr ⟨rfl, fex, m_ex2, mx, he2, hs2, hm2, hb2, ?_⟩
                  rcases hsb with ⟨a, b, _, d⟩ | ⟨a, _, v2, ok_cm, fcm, _, hv2, _, hcm2, hr⟩
                  · exact Or.inl ⟨a, b, d⟩
                  · exact Or.inr ⟨a, v2, ok_cm, fcm, hv2, hcm2, hr⟩)
        exact ⟨f₁, f₂, hrun₁, hrun₂⟩
      have hwp_after_pb := hP_pb (pb, ()) m_pb1 hp_pb
      simp only [wp_let_cmp_eq, wp_jnz, wp_ret, Arg.val_var, Arg.val_imm, liftCmp,
        cast_eq] at hwp_after_pb
      simp only [CmpOp.evalBits] at hwp_after_pb
      by_cases hpb1 : pb = 1#64
      · subst hpb1
        have hwp_ld : wp (Env.ofModule kissatModule fullEnv) (fun _ _ => True) (fun _ _ _ _ =>
            False)
            _ m_pb1 := hwp_after_pb.2 (by decide)
        rw [wp_load] at hwp_ld; simp only [Arg.val_var] at hwp_ld
        obtain ⟨orig_mv, hld_mv1, hwp_pp⟩ := hwp_ld
        have hld_mv2 : loadVal m_pb2 i64 (ρ₂.base 1 + 2304#64) = some orig_mv := by
          have h := zs_hdr_load_scal_eq hvp hm_pb (off := 0) (by decide)
            (by simpa only [BitVec.add_zero] using hld_mv1)
          simpa only [BitVec.add_zero] using h
        rw [zs_wp_call] at hwp_pp; simp only [vals_cons, vals_nil, Arg.val_var] at hwp_pp
        obtain ⟨P_pp, E_pp, hΓ_pp, hP_pp, hE_pp⟩ := hwp_pp
        have hΓ0_pp := zs_env_ofModule_zero_exit_i hΓ_pp hE_pp
        have hadj1 : (ρ₁.base 1).toNat + ρ₁.size 1 = (ρ₁.base 2).toNat := by
          change (BitVec.ofNat 64 (2 ^ 41)).toNat + 3456 =
            (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat
          decide
        obtain ⟨fpp, pp, m_pp1, m_pp2, hpp1, hpp2, hp_pp, hm_pp⟩ :=
          zs_step_preprocess hvp rfl hadj1 hgap2 hm_pb hΓ0_pp.2
        have hwp_after_pp := hP_pp (pp, ()) m_pp1 hp_pp
        simp only [wp_let_cmp_eq, wp_jnz, wp_ret, Arg.val_var, Arg.val_imm, liftCmp,
          cast_eq] at hwp_after_pp
        simp only [CmpOp.evalBits] at hwp_after_pp
        by_cases hpp20 : pp = 20#64
        · subst hpp20
          obtain ⟨f₁, f₂, hr1, hr2⟩ := hwrap_pb 20#64 m_pp1 m_pp2 (fun h => absurd rfl h)
            (fun _ => ⟨orig_mv, fpp, 20#64, m_pp1, m_pp2, hld_mv1, hld_mv2, hpp1, hpp2,
              Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
          exact ⟨f₁, f₂, 20#64, m_pp1, m_pp2, hr1, hr2, Or.inl ⟨hfuel0, ⟨fiw1, m_iw1, hiw1⟩, hm_pp⟩⟩
        · have hwp_grp := hwp_after_pp.2 (decide_eq_false hpp20)
          rw [zs_wp_group] at hwp_grp
          let J_r : Cont [i64] := fun ⟨r_sr, ⟨⟩⟩ m_sr1 =>
            ∀ m_sr2, ZSMemRel kissatZSCfg ρ₁ ρ₂ m_sr1 m_sr2 →
              ∃ r_out m₁' m₂',
                ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂' ∧
                ((r_sr ≠ 10#64 ∧ r_out = r_sr ∧ m₁' = m_sr1 ∧ m₂' = m_sr2) ∨
                 (r_sr = 10#64 ∧
                  ∃ (fex : Nat) (m_ex1 m_ex2 : Mem 64) (mx : BitVec 64),
                    interpFn kissatModule fex
                      ⟨"kissat_extend", [i64], [], Src.Extend.kissat_extend_body⟩
                      (ρ₁.base 1 + 2304#64, ()) m_sr1 = .ok () m_ex1 ∧
                    interpFn kissatModule fex
                      ⟨"kissat_extend", [i64], [], Src.Extend.kissat_extend_body⟩
                      (ρ₂.base 1 + 2304#64, ()) m_sr2 = .ok () m_ex2 ∧
                    storeOk m_ex1 i64 (ρ₁.base 1 + 2304#64) ∧
                    storeOk m_ex2 i64 (ρ₂.base 1 + 2304#64) ∧
                    let m_d1 := storeMem m_ex1 i64 (ρ₁.base 1 + 2304#64) orig_mv
                    let m_d2 := storeMem m_ex2 i64 (ρ₂.base 1 + 2304#64) orig_mv
                    loadVal m_d1 i64 (ρ₁.base 1 + 2304#64 + 768#64) = some mx ∧
                    loadVal m_d2 i64 (ρ₂.base 1 + 2304#64 + 768#64) = some mx ∧
                    storeOk m_d1 i64 (ρ₁.base 1 + 2304#64 + 784#64) ∧
                    storeOk m_d2 i64 (ρ₂.base 1 + 2304#64 + 784#64) ∧
                    let m_b1 := storeMem m_d1 i64 (ρ₁.base 1 + 2304#64 + 784#64) (mx - orig_mv)
                    let m_b2 := storeMem m_d2 i64 (ρ₂.base 1 + 2304#64 + 784#64) (mx - orig_mv)
                    (((seed >>> ((63#32).signExtend 64)) ≠ 0#64 ∧ r_out = 10#64 ∧
                      m₁' = m_b1 ∧ m₂' = m_b2) ∨
                     ((seed >>> ((63#32).signExtend 64)) = 0#64 ∧
                      ∃ (v1 v2 ok_cm : BitVec 64) (fcm : Nat),
                        loadVal m_b1 i64 (ρ₁.base 1 + 2304#64 + 64#64) = some v1 ∧
                        loadVal m_b2 i64 (ρ₂.base 1 + 2304#64 + 64#64) = some v2 ∧
                        interpFn kissatModule fcm fnCheckModelLit
                          (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length,
                            ρ₁.base 1 + 2304#64, v1, orig_mv, ()) m_b1 = .ok (ok_cm, ()) m₁' ∧
                        interpFn kissatModule fcm fnCheckModelLit
                          (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length,
                            ρ₂.base 1 + 2304#64, v2, orig_mv, ()) m_b2 = .ok (ok_cm, ()) m₂' ∧
                        r_out = if ok_cm == 1#64 then 10#64 else 0#64))))
          have hwp_body := hwp_grp (J_r, ()) (by
            refine ⟨fun ⟨r_sr, ⟨⟩⟩ m_sr1 hwp_b m_sr2 hm_sr => ?_, trivial⟩
            simp only [wp_let_cmp_eq, wp_jnz, wp_ret, Arg.val_var, Arg.val_imm, liftCmp,
              cast_eq] at hwp_b
            simp only [CmpOp.evalBits] at hwp_b
            by_cases h10 : r_sr = 10#64
            · subst h10
              have hwp_ex := hwp_b.1 (by decide)
              rw [zs_wp_call] at hwp_ex; simp only [vals_cons, vals_nil, Arg.val_var] at hwp_ex
              obtain ⟨P_ex, E_ex, hΓ_ex, hP_ex, hE_ex⟩ := hwp_ex
              have hΓ0_ex := zs_env_ofModule_zero_exit_i hΓ_ex hE_ex
              obtain ⟨fex, m_ex1, m_ex2, hex1, hex2, hp_ex, hm_ex⟩ :=
                zs_step_extend hvp hgap2 hm_sr hΓ0_ex.2
              have hwp_st := hP_ex () m_ex1 hp_ex
              rw [wp_store] at hwp_st; simp only [Arg.val_var] at hwp_st
              obtain ⟨hst_ex1, hwp_mx⟩ := hwp_st
              obtain ⟨hst_ex2, hm_d⟩ := zs_hdr_store_scal_rel hvp hm_ex (off :=
                  0) (by decide) orig_mv
                (by simpa only [BitVec.add_zero] using hst_ex1)
              simp only [BitVec.add_zero] at hst_ex2 hm_d
              simp only [wp_let_add_eq, wp_load, wp_let_sub_eq, wp_store, wp_let_sext_eq,
                wp_let_lshr_eq, wp_let_cmp_eq, wp_jnz, wp_ret, Arg.val_var, Arg.val_imm,
                liftCmp, lift2, cast_eq] at hwp_mx
              simp only [CmpOp.evalBits] at hwp_mx
              obtain ⟨mx, hld_mx1, hst_b1, hwp_sd⟩ := hwp_mx
              have hld_mx2 := zs_hdr_load_scal_eq hvp hm_d (off := 768) (by decide) hld_mx1
              obtain ⟨hst_b2, hm_b⟩ := zs_hdr_store_scal_rel hvp hm_d (off := 784) (by decide)
                (mx - orig_mv) hst_b1
              by_cases hsd : (seed >>> ((63#32).signExtend 64)) = 0#64
              · have hwp_cm := hwp_sd.1 (decide_eq_true hsd)
                obtain ⟨v1, hld_v1, hwp_cm2⟩ := hwp_cm
                obtain ⟨v2, hld_v2, hv_rel⟩ := zs_hdr_load_values_ptr hvp hm_b hld_v1
                rw [zs_wp_call] at hwp_cm2; simp only [vals_cons, vals_nil, Arg.val_var] at hwp_cm2
                obtain ⟨P_cm, E_cm, hΓ_cm, _, hE_cm⟩ := hwp_cm2
                have hΓ0_cm := zs_env_ofModule_zero_exit_i hΓ_cm hE_cm
                have hc_rel : ZSValRel kissatZSCfg ρ₁ ρ₂ zsKInPtr i64 (ρ₁.base 0) (ρ₂.base 0) :=
                  ⟨by decide, 0, Nat.zero_le _, Nat.zero_le _, by simp, by simp⟩
                obtain ⟨fcm, ok_cm, m₁', m₂', hcm1, hcm2, _, hm'⟩ :=
                  zs_step_check_model hvp hgap0_f hgap2 hm_b hc_rel hce_rel hv_rel hΓ0_cm.2
                exact ⟨if ok_cm == 1#64 then 10#64 else 0#64, m₁', m₂', hm',
                  Or.inr ⟨rfl, fex, m_ex1, m_ex2, mx, hex1, hex2, hst_ex1, hst_ex2,
                    hld_mx1, hld_mx2, hst_b1, hst_b2,
                    Or.inr ⟨hsd, v1, v2, ok_cm, fcm, hld_v1, hld_v2, hcm1, hcm2, rfl⟩⟩⟩
              · exact ⟨10#64, _, _, hm_b,
                  Or.inr ⟨rfl, fex, m_ex1, m_ex2, mx, hex1, hex2, hst_ex1, hst_ex2,
                    hld_mx1, hld_mx2, hst_b1, hst_b2, Or.inl ⟨hsd, rfl, rfl, rfl⟩⟩⟩
            · exact ⟨r_sr, m_sr1, m_sr2, hm_sr, Or.inl ⟨h10, rfl, rfl, rfl⟩⟩)
          simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm, liftCmp,
            cast_eq] at hwp_body
          simp only [CmpOp.evalBits] at hwp_body
          by_cases hpp10 : pp = 10#64
          · subst hpp10
            obtain ⟨r_out, m₁', m₂', hm', htl⟩ := hwp_body.1 (by decide) m_pp2 hm_pp
            obtain ⟨f₁, f₂, hr1, hr2⟩ := hwrap_pb r_out m₁' m₂' (fun h => absurd rfl h)
              (fun _ => ⟨orig_mv, fpp, 10#64, m_pp1, m_pp2, hld_mv1, hld_mv2, hpp1, hpp2,
                Or.inr ⟨hpp20, 10#64, m_pp1, m_pp2, Or.inl ⟨rfl, rfl, rfl, rfl⟩, htl⟩⟩)
            exact ⟨f₁, f₂, r_out, m₁', m₂', hr1, hr2, Or.inl ⟨hfuel0, ⟨fiw1, m_iw1, hiw1⟩, hm'⟩⟩
          · have hwp_g1 := hwp_body.2 (decide_eq_false hpp10)
            rw [zs_wp_group] at hwp_g1
            have hwp_b1 := hwp_g1 (J_r, ()) ⟨fun _ _ h => h, trivial⟩
            simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm, liftCmp,
              cast_eq] at hwp_b1
            simp only [CmpOp.evalBits] at hwp_b1
            by_cases hpp0 : pp = 0#64
            · subst hpp0
              obtain ⟨r_out, m₁', m₂', hm', htl⟩ := hwp_b1.2 (by decide) m_pp2 hm_pp
              obtain ⟨f₁, f₂, hr1, hr2⟩ := hwrap_pb r_out m₁' m₂' (fun h => absurd rfl h)
                (fun _ => ⟨orig_mv, fpp, 0#64, m_pp1, m_pp2, hld_mv1, hld_mv2, hpp1, hpp2,
                  Or.inr ⟨hpp20, 0#64, m_pp1, m_pp2, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), htl⟩⟩)
              exact ⟨f₁, f₂, r_out, m₁', m₂', hr1, hr2, Or.inl ⟨hfuel0, ⟨fiw1, m_iw1, hiw1⟩, hm'⟩⟩
            · have hwp_sr := hwp_b1.1 (decide_eq_true hpp0)
              simp only [wp_let_and_eq, wp_let_add_eq, wp_store, Arg.val_var, Arg.val_imm,
                lift2] at hwp_sr
              obtain ⟨hst_rng1, hwp_sr2⟩ := hwp_sr
              obtain ⟨hst_rng2, hm_rng⟩ := zs_hdr_store_scal_rel hvp hm_pp (off := 944) (by decide)
                (seed &&& 4294967295#64) hst_rng1
              rw [zs_wp_call] at hwp_sr2; simp only [vals_cons, vals_nil, Arg.val_var] at hwp_sr2
              obtain ⟨P_sr, E_sr, hΓ_sr, hP_sr, hE_sr⟩ := hwp_sr2
              have hΓ0_sr := zs_env_ofModule_zero_exit_i hΓ_sr hE_sr
              obtain ⟨fs, r_sr, m_sr1, m_sr2, hsr1, hsr2, hp_sr, hm_sr⟩ :=
                zs_step_search hvp rfl hadj1 hgap2 hm_rng hΓ0_sr.2
              obtain ⟨r_out, m₁', m₂', hm', htl⟩ := hP_sr (r_sr, ()) m_sr1 hp_sr m_sr2 hm_sr
              obtain ⟨f₁, f₂, hr1, hr2⟩ := hwrap_pb r_out m₁' m₂' (fun h => absurd rfl h)
                (fun _ => ⟨orig_mv, fpp, pp, m_pp1, m_pp2, hld_mv1, hld_mv2, hpp1, hpp2,
                  Or.inr ⟨hpp20, r_sr, m_sr1, m_sr2,
                    Or.inr (Or.inr ⟨hpp10, hpp0, hst_rng1, hst_rng2, fs, hsr1, hsr2⟩), htl⟩⟩)
              exact ⟨f₁, f₂, r_out, m₁', m₂', hr1, hr2, Or.inl ⟨hfuel0, ⟨fiw1, m_iw1, hiw1⟩, hm'⟩⟩
      · obtain ⟨f₁, f₂, hr1, hr2⟩ := hwrap_pb pb m_pb1 m_pb2 (fun _ => ⟨rfl, rfl, rfl⟩)
          (fun h => absurd h hpb1)
        exact ⟨f₁, f₂, pb, m_pb1, m_pb2, hr1, hr2, Or.inl ⟨hfuel0, ⟨fiw1, m_iw1, hiw1⟩, hm_pb⟩⟩

theorem kissat_solve_bytes_seeded_zs_reloc_canon
    {inPtr₂ workPtr₂ : BitVec 64} {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hwlen : wInit₁.length = wInit₂.length) (h3456 : 3456 ≤ wInit₁.length)
    (hbuf₂ : ZSKissatBufsOk inPtr₂ workPtr₂ cnfBytes.length wInit₁.length)
    (heq : zsKissatWorkScalEq wInit₁ wInit₂) (fuel seed : BitVec 64) :
    let ρ₁ := zsKissatCanonPlacement cnfBytes.length wInit₁.length
    let ρ₂ := zsKissatPlacement inPtr₂ workPtr₂ cnfBytes.length wInit₁.length
    let fnSbs : Fn := ⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
      Src.Search.kissat_solve_bytes_seeded_body⟩
    let m₁ := (cnfBytes.At (ρ₁.base 0)).union (wInit₁.At (ρ₁.base 1))
    let m₂ := (cnfBytes.At (ρ₂.base 0)).union (wInit₂.At (ρ₂.base 1))
    ∃ f₁ f₂ r m₁' m₂',
      interpFn kissatModule f₁ fnSbs
        (ρ₁.base 0, BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, BitVec.ofNat 64 wInit₁.length,
          fuel, seed, ()) m₁ = .ok (r, ()) m₁' ∧
      interpFn kissatModule f₂ fnSbs
        (ρ₂.base 0, BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1, BitVec.ofNat 64 wInit₁.length,
          fuel, seed, ()) m₂ = .ok (r, ()) m₂' ∧
      (r ≠ 0#64 → ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂') := by
  obtain ⟨f₁, f₂, r, m₁', m₂', hr1, hr2, hrel⟩ :=
    kissat_solve_bytes_seeded_zs_reloc_canon_core hwlen h3456 hbuf₂ heq fuel seed
  exact ⟨f₁, f₂, r, m₁', m₂', hr1, hr2,
    fun hne => hrel.elim (fun h => h.2.2) (fun h => absurd h.1 hne)⟩

/-- Core cross-placement zero-slack relocation of `kissat_solve_bytes` from canonical anchor `ρ₁`
to any valid zero-slack 8B-aligned placement `ρ₂` (`3456 ≤ wlen`), for direct reuse by CEC. -/
theorem kissat_solve_bytes_zs_reloc_canon_core
    {inPtr₂ workPtr₂ : BitVec 64} {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hwlen : wInit₁.length = wInit₂.length) (h3456 : 3456 ≤ wInit₁.length)
    (hbuf₂ : ZSKissatBufsOk inPtr₂ workPtr₂ cnfBytes.length wInit₁.length)
    (heq : zsKissatWorkScalEq wInit₁ wInit₂) (fuel : BitVec 64) :
    let ρ₁ := zsKissatCanonPlacement cnfBytes.length wInit₁.length
    let ρ₂ := zsKissatPlacement inPtr₂ workPtr₂ cnfBytes.length wInit₁.length
    let fnSb : Fn := ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Src.Search.kissat_solve_bytes_body⟩
    let fnIw : Fn := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩
    let m₁ := (cnfBytes.At (ρ₁.base 0)).union (wInit₁.At (ρ₁.base 1))
    let m₂ := (cnfBytes.At (ρ₂.base 0)).union (wInit₂.At (ρ₂.base 1))
    ∃ f₁ f₂ r m₁' m₂',
      interpFn kissatModule f₁ fnSb
        (ρ₁.base 0, BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, BitVec.ofNat 64 wInit₁.length,
          fuel, ()) m₁ = .ok (r, ()) m₁' ∧
      interpFn kissatModule f₂ fnSb
        (ρ₂.base 0, BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1, BitVec.ofNat 64 wInit₁.length,
          fuel, ()) m₂ = .ok (r, ()) m₂' ∧
      ((fuel ≠ 0#64 ∧
        (∃ fi1 m_iw1,
          interpFn kissatModule fi1 fnIw
            (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1,
              BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁ =
            .ok (ρ₁.base 1 + 2304#64, ()) m_iw1) ∧
        ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂') ∨
        (r = 0#64 ∧
          ((fuel = 0#64 ∧ m₁' = m₁ ∧ m₂' = m₂) ∨
            (fuel ≠ 0#64 ∧ ∃ fi1 fi2,
              interpFn kissatModule fi1 fnIw
                (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1,
                  BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁ = .ok (0#64, ()) m₁' ∧
              interpFn kissatModule fi2 fnIw
                (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1,
                  BitVec.ofNat 64 wInit₁.length, fuel, ()) m₂ = .ok (0#64, ()) m₂')))) := by
  intro ρ₁ ρ₂ fnSb fnIw m₁ m₂
  obtain ⟨fs1, fs2, r, m₁', m₂', hs1, hs2, hrel⟩ :=
    kissat_solve_bytes_seeded_zs_reloc_canon_core hwlen h3456 hbuf₂ heq fuel 0#64
  have hfnSbs := zs_fnSolveBytesSeeded_mem_lit
  have hfnSb := zs_fnSolveBytes_mem_lit
  have hmk : ∀ {p0 p1 : BitVec 64} {m m' : Mem 64} {fs : Nat},
      interpFn kissatModule fs
        ⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
          Src.Search.kissat_solve_bytes_seeded_body⟩
        (p0, BitVec.ofNat 64 cnfBytes.length, p1, BitVec.ofNat 64 wInit₁.length, fuel, 0#64, ()) m =
          .ok (r, ()) m' →
      ∃ f, interpFn kissatModule f fnSb
        (p0, BitVec.ofNat 64 cnfBytes.length, p1, BitVec.ofNat 64 wInit₁.length, fuel, ()) m =
          .ok (r, ()) m' := by
    intro p0 p1 m m' fs hs
    have hwp : Func.wp (runEnv kissatModule) Src.Search.kissat_solve_bytes_body
        (p0, BitVec.ofNat 64 cnfBytes.length, p1, BitVec.ofNat 64 wInit₁.length, fuel, ()) m
        (fun rv mv => rv = (r, ()) ∧ mv = m') (fun _ _ _ _ => False) := by
      dsimp only [Func.wp, Src.Search.kissat_solve_bytes_body, wp, vals, Arg.val]
      exact ⟨fun rv mv => rv = (r, ()) ∧ mv = m', fun _ _ _ _ => False,
        zs_runEnv_of_interpFn hfnSbs hs, fun _ _ h => h, fun _ _ _ _ h => h⟩
    obtain ⟨f, rv, mv, hr, hrv, hmv⟩ := zs_wp_runEnv_to_interpFn hfnSb hwp
    subst hrv; subst hmv; exact ⟨f, hr⟩
  obtain ⟨f₁, hr1⟩ := hmk hs1
  obtain ⟨f₂, hr2⟩ := hmk hs2
  exact ⟨f₁, f₂, r, m₁', m₂', hr1, hr2, hrel⟩

private theorem zs_solve_bytes_of_seeded
    {inPtr workPtr cnfLen workLen fuel r : BitVec 64} {m m' : Mem 64} {f_s : Nat}
    (hs : interpFn kissatModule f_s
      ⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
        Src.Search.kissat_solve_bytes_seeded_body⟩
      (inPtr, cnfLen, workPtr, workLen, fuel, 0#64, ()) m = .ok (r, ()) m') :
    ∃ f, interpFn kissatModule f
      ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Src.Search.kissat_solve_bytes_body⟩
      (inPtr, cnfLen, workPtr, workLen, fuel, ()) m = .ok (r, ()) m' := by
  have hwp : Func.wp (runEnv kissatModule) Src.Search.kissat_solve_bytes_body
      (inPtr, cnfLen, workPtr, workLen, fuel, ()) m
      (fun rv mv => rv = (r, ()) ∧ mv = m') (fun _ _ _ _ => False) := by
    dsimp only [Func.wp, Src.Search.kissat_solve_bytes_body, wp, vals, Arg.val]
    exact ⟨fun rv mv => rv = (r, ()) ∧ mv = m', fun _ _ _ _ => False,
      zs_runEnv_of_interpFn zs_fnSolveBytesSeeded_mem_lit hs,
      fun _ _ ⟨hrv, hmv⟩ => ⟨hrv, hmv⟩, fun _ _ _ _ h => h⟩
  obtain ⟨f, rv, mv, hrun, hrv, hmv⟩ := zs_wp_runEnv_to_interpFn zs_fnSolveBytes_mem_lit hwp
  subst hrv; subst hmv; exact ⟨f, hrun⟩

/-- **Universal Zero-Slack 8B-Aligned `kissat_solve_bytes` Relocation (`kissatModule`)**:
For ANY two valid zero-slack 8B-aligned buffer pairs `(inPtr₁, workPtr₁)` and `(inPtr₂, workPtr₂)`
and ANY two `zsKissatWorkScalEq` workspaces `wInit₁, wInit₂` (including `zeroByteArray`, Bitblast's
`[0..128)` `BVHdr` overlay, and CEC's Kitten-reused `sat_buf`), `kissat_solve_bytes` returns the
**EXACT SAME** return code `r : BitVec 64`! -/
theorem kissat_solve_bytes_zs_reloc
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hwlen : wInit₁.length = wInit₂.length)
    (hbuf₁ : ZSKissatBufsOk inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hbuf₂ : ZSKissatBufsOk inPtr₂ workPtr₂ cnfBytes.length wInit₁.length)
    (heq : zsKissatWorkScalEq wInit₁ wInit₂) (fuel : BitVec 64) :
    let m₁ := (cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂)
    let fnSb : Fn := ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Src.Search.kissat_solve_bytes_body⟩
    let args₁ : Tup Val [i64, i64, i64, i64, i64] :=
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
    let args₂ : Tup Val [i64, i64, i64, i64, i64] :=
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₁.length, fuel, ())
    (detOutcome kissatModule fnSb args₁ m₁).1 = (detOutcome kissatModule fnSb args₂ m₂).1 := by
  intro m₁ m₂ fnSb args₁ args₂
  by_cases h3456 : 3456 ≤ wInit₁.length
  · obtain ⟨fc1, f1, r1, mc1', m1', hrc1, hr1, _⟩ :=
      kissat_solve_bytes_seeded_zs_reloc_canon rfl h3456 hbuf₁ (zsKissatWorkScalEq.refl wInit₁)
        fuel 0#64
    obtain ⟨fc2, f2, r2, mc2', m2', hrc2, hr2, _⟩ :=
      kissat_solve_bytes_seeded_zs_reloc_canon hwlen h3456 hbuf₂ heq fuel 0#64
    obtain ⟨fc1', hsb_c1⟩ := zs_solve_bytes_of_seeded hrc1
    obtain ⟨f1', hsb_1⟩ := zs_solve_bytes_of_seeded hr1
    obtain ⟨fc2', hsb_c2⟩ := zs_solve_bytes_of_seeded hrc2
    obtain ⟨f2', hsb_2⟩ := zs_solve_bytes_of_seeded hr2
    have hrc_eq : ((r1, ()), mc1') = ((r2, ()), mc2') := by
      rw [← detOutcome_eq_of_interpFn hsb_c1, detOutcome_eq_of_interpFn hsb_c2]
    have hr_eq : r1 = r2 := congrArg (fun p => p.1.1) hrc_eq
    change interpFn kissatModule f1' fnSb args₁ m₁ = .ok (r1, ()) m1' at hsb_1
    change interpFn kissatModule f2' fnSb args₂ m₂ = .ok (r2, ()) m2' at hsb_2
    rw [detOutcome_eq_of_interpFn hsb_1, detOutcome_eq_of_interpFn hsb_2, hr_eq]
  · have hlt : wInit₁.length < 3456 := by omega
    have h1 : detOutcome kissatModule fnSb args₁ m₁ = ((0#64, ()), m₁) :=
      kissat_solve_bytes_lt3456_eq (m := m₁) (cnfPtr := inPtr₁) (cnfLen := cnfBytes.length)
        (workPtr := workPtr₁) (wlen := wInit₁.length) (fuel := fuel) hbuf₁.work_al8 hlt
    have h2 : detOutcome kissatModule fnSb args₂ m₂ = ((0#64, ()), m₂) :=
      kissat_solve_bytes_lt3456_eq (m := m₂) (cnfPtr := inPtr₂) (cnfLen := cnfBytes.length)
        (workPtr := workPtr₂) (wlen := wInit₁.length) (fuel := fuel) hbuf₂.work_al8 hlt
    rw [h1, h2]

/-! ## 3. Plan Lifts onto `kissatModule.inlinePlan fullPlan` (Bitblast / CEC / CEC-FD) -/

/-- **Universal Zero-Slack 8B-Aligned `kissat_solve_bytes` Relocation on `kissatModule.inlinePlan
fullPlan`** (directly reusable by Bitblast `bvSolveBufUnit`, `cecUnit`, and `cecFdUnit`!). -/
theorem kissat_solve_bytes_plan_zs_reloc
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hwlen : wInit₁.length = wInit₂.length)
    (hbuf₁ : ZSKissatBufsOk inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hbuf₂ : ZSKissatBufsOk inPtr₂ workPtr₂ cnfBytes.length wInit₁.length)
    (heq : zsKissatWorkScalEq wInit₁ wInit₂) (fuel : BitVec 64)
    {fnPlan : Fn} (hfnPlan : fnPlan ∈ (kissatModule.inlinePlan fullPlan).fns)
    (hnm : fnPlan.name = "kissat_solve_bytes")
    (has : fnPlan.as = [i64, i64, i64, i64, i64]) (hrs : fnPlan.rs = [i64]) :
    let m₁ := (cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂)
    let args₁ : Tup Val [i64, i64, i64, i64, i64] :=
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
    let args₂ : Tup Val [i64, i64, i64, i64, i64] :=
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₁.length, fuel, ())
    ∃ f₁ f₂ r m₁' m₂',
      interpFn (kissatModule.inlinePlan fullPlan) f₁ fnPlan (has ▸ args₁) m₁ =
        .ok (hrs ▸ (r, ())) m₁' ∧
      interpFn (kissatModule.inlinePlan fullPlan) f₂ fnPlan (has ▸ args₂) m₂ =
        .ok (hrs ▸ (r, ())) m₂' := by
  intro m₁ m₂ args₁ args₂
  let fnSb : Fn := ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
    Src.Search.kissat_solve_bytes_body⟩
  have hmk_wp : ∀ {inPtr workPtr : BitVec 64} {wInit : List UInt8},
      wInit.length = wInit₁.length →
      ZSKissatBufsOk inPtr workPtr cnfBytes.length wInit₁.length →
      fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit₁.length, fuel, ())
        ((cnfBytes.At inPtr).union (wInit.At workPtr)) (fun _ _ => True) (fun _ _ _ _ => False) :=
          by
    intro inPtr workPtr wInit hwl hb
    have hdj : (cnfBytes.At inPtr).inter (wInit.At workPtr) = ∅ := by
      rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
      rw [inter_eq, mem_inter_iff] at hp
      obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp hp.1
      obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp hp.2
      exact hb.disj i j hi (hwl ▸ hj) (hi_eq.symm.trans hj_eq)
    refine zs_fullEnv_has_solve_bytes _ _ _ _ ⟨(cnfBytes, wInit₁.length), emp, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, hb.in_fit, hb.work_fit⟩
    · rw [sep_emp]; exact sep_iff.mpr ⟨_, _, rfl, hdj, rfl, ⟨wInit, hwl, rfl⟩⟩
    · intro _ _ _ _ _; trivial
  obtain ⟨f₁, hr1⟩ := interpFn_inlinePlan_eq_detOutcome fullPlan full_moduleOk rfl
    kissatModule_opsDet zs_fnSolveBytes_mem_lit hfnPlan hnm has hrs (hmk_wp rfl hbuf₁)
  obtain ⟨f₂, hr2⟩ := interpFn_inlinePlan_eq_detOutcome fullPlan full_moduleOk rfl
    kissatModule_opsDet zs_fnSolveBytes_mem_lit hfnPlan hnm has hrs (hmk_wp hwlen.symm hbuf₂)
  have heq_r := kissat_solve_bytes_zs_reloc hwlen hbuf₁ hbuf₂ heq fuel
  dsimp only at heq_r
  rcases h1 : (detOutcome kissatModule fnSb args₁ m₁).1 with ⟨r, ⟨⟩⟩
  rw [h1] at heq_r hr1
  rw [← heq_r] at hr2
  exact ⟨f₁, f₂, r, _, _, hr1, hr2⟩

/-- Lift of `kissat_init_workspace_zs_reloc_canon` onto `kissatModule.inlinePlan fullPlan`
(for `cecUnit` / `cecFdUnit`). -/
theorem kissat_init_workspace_plan_zs_reloc_canon
    {inPtr₂ workPtr₂ : BitVec 64} {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hwlen : wInit₁.length = wInit₂.length) (h3456 : 3456 ≤ wInit₁.length)
    (hbuf₂ : ZSKissatBufsOk inPtr₂ workPtr₂ cnfBytes.length wInit₁.length)
    (heq : zsKissatWorkScalEq wInit₁ wInit₂) (fuel : BitVec 64)
    {fnPlan : Fn} (hfnPlan : fnPlan ∈ (kissatModule.inlinePlan fullPlan).fns)
    (hnm : fnPlan.name = "kissat_init_workspace")
    (has : fnPlan.as = [i64, i64, i64, i64, i64]) (hrs : fnPlan.rs = [i64]) :
    let ρ₁ := zsKissatCanonPlacement cnfBytes.length wInit₁.length
    let ρ₂ := zsKissatPlacement inPtr₂ workPtr₂ cnfBytes.length wInit₁.length
    let avail := BitVec.ofNat 64 wInit₁.length
    let m₁ := (cnfBytes.At (ρ₁.base 0)).union (wInit₁.At (ρ₁.base 1))
    let m₂ := (cnfBytes.At (ρ₂.base 0)).union (wInit₂.At (ρ₂.base 1))
    let args₁ : Tup Val [i64, i64, i64, i64, i64] :=
      (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, avail, fuel, ())
    let args₂ : Tup Val [i64, i64, i64, i64, i64] :=
      (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1, avail, fuel, ())
    ∃ f₁ f₂, ∃ ok : Bool, ∃ m₁' m₂',
      interpFn (kissatModule.inlinePlan fullPlan) f₁ fnPlan (has ▸ args₁) m₁ =
        .ok (hrs ▸ (if ok then ρ₁.base 1 + 2304#64 else 0#64, ())) m₁' ∧
      interpFn (kissatModule.inlinePlan fullPlan) f₂ fnPlan (has ▸ args₂) m₂ =
        .ok (hrs ▸ (if ok then ρ₂.base 1 + 2304#64 else 0#64, ())) m₂' ∧
      (ok = true → ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂') := by
  intro ρ₁ ρ₂ avail m₁ m₂ args₁ args₂
  have hV₁ := zsValidPlacement_kissatCanon hbuf₂.total_le h3456
  have hV₂ := zsValidPlacement_kissat hbuf₂ h3456
  have hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂ := ⟨hV₁, hV₂, fun r hr => by
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl <;> rfl⟩
  have hgap2 := zsKissatCanon_gap2_fwd hbuf₂.total_le h3456
  have hw1_eq : wInit₁.length = 3456 + ρ₁.size 2 := by
    change wInit₁.length = 3456 + (wInit₁.length - 3456); omega
  have hw2_eq : wInit₂.length = 3456 + ρ₂.size 2 := by
    change wInit₂.length = 3456 + (wInit₁.length - 3456); omega
  obtain ⟨fiw1, fiw2, ok, m₁', m₂', hiw1, hiw2, hok_rel⟩ :=
    kissat_init_workspace_zs_reloc_canon hvp rfl rfl rfl hgap2 rfl hw1_eq hw2_eq heq fuel
  have hsz2_add : 3456 + ρ₁.size 2 = wInit₁.length := hw1_eq.symm
  rw [hsz2_add] at hiw1 hiw2
  have hmk_wp : ∀ {inPtr workPtr : BitVec 64} {wInit : List UInt8},
      wInit.length = wInit₁.length →
      ZSKissatBufsOk inPtr workPtr cnfBytes.length wInit₁.length →
      fullEnv "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, avail, fuel, ())
        ((cnfBytes.At inPtr).union (wInit.At workPtr)) (fun _ _ => True) (fun _ _ _ _ => False) :=
          by
    intro inPtr workPtr wInit hwl hb
    have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
    have htot := hb.total_le
    have hav : avail.toNat = wInit₁.length := by
      dsimp only [avail]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hdj : (cnfBytes.At inPtr).inter (wInit.At workPtr) = ∅ := by
      rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
      rw [inter_eq, mem_inter_iff] at hp
      obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp hp.1
      obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp hp.2
      exact hb.disj i j hi (hwl ▸ hj) (hi_eq.symm.trans hj_eq)
    refine zs_fullEnv_has_init_workspace _ _ _ _
      ⟨cnfBytes, emp, rfl, hb.in_fit, hav ▸ hb.work_fit, ?_, ?_, ?_⟩
    · rw [sep_emp, hav]; exact sep_iff.mpr ⟨_, _, rfl, hdj, rfl, ⟨wInit, hwl, rfl⟩⟩
    · intro _ _ _; trivial
    · intros; trivial
  have hbuf₁ : ZSKissatBufsOk (ρ₁.base 0) (ρ₁.base 1) cnfBytes.length wInit₁.length :=
    zsKissatCanon_bufsOk hbuf₂.total_le
  obtain ⟨fp1, hr1⟩ := interpFn_inlinePlan_eq_detOutcome fullPlan full_moduleOk rfl
    kissatModule_opsDet zs_fnInitWorkspace_mem_lit hfnPlan hnm has hrs (hmk_wp rfl hbuf₁)
  obtain ⟨fp2, hr2⟩ := interpFn_inlinePlan_eq_detOutcome fullPlan full_moduleOk rfl
    kissatModule_opsDet zs_fnInitWorkspace_mem_lit hfnPlan hnm has hrs (hmk_wp hwlen.symm hbuf₂)
  let fnIw : Fn := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
    Src.Internal.kissat_init_workspace_body⟩
  change interpFn kissatModule fiw1 fnIw args₁ m₁ = _ at hiw1
  change interpFn kissatModule fiw2 fnIw args₂ m₂ = _ at hiw2
  change interpFn (kissatModule.inlinePlan fullPlan) fp1 fnPlan (has ▸ args₁) m₁ =
    .ok (hrs ▸ (detOutcome kissatModule fnIw args₁ m₁).1) (detOutcome kissatModule fnIw args₁
      m₁).2 at hr1
  change interpFn (kissatModule.inlinePlan fullPlan) fp2 fnPlan (has ▸ args₂) m₂ =
    .ok (hrs ▸ (detOutcome kissatModule fnIw args₂ m₂).1) (detOutcome kissatModule fnIw args₂
      m₂).2 at hr2
  rw [detOutcome_eq_of_interpFn hiw1] at hr1
  rw [detOutcome_eq_of_interpFn hiw2] at hr2
  exact ⟨fp1, fp2, ok, m₁', m₂', hr1, hr2, hok_rel⟩

end

private theorem univNativeBinSlabIndepKissat_std3_bundle : True := by
  let _ := @kissat_solve_bytes_seeded_zs_reloc_canon_core
  let _ := @kissat_solve_bytes_seeded_zs_reloc_canon
  let _ := @kissat_solve_bytes_zs_reloc_canon_core
  let _ := @kissat_solve_bytes_zs_reloc
  let _ := @kissat_solve_bytes_plan_zs_reloc
  let _ := @kissat_init_workspace_plan_zs_reloc_canon
  trivial

#assert_std3 univNativeBinSlabIndepKissat_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissat

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblastMem
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Bitblast.DetReloc.Exec
import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_validate
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_solve_bytes
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Det.Frame
import LeanQbe.T.Det.InlineDet
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Zero-Slack 8B-Aligned `NativeBinAlignedSlabIndep` for `bvSolveVerifiedBin`
(`SingleFile/UnivNativeBinSlabIndepBitblast`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`):
- Zero-slack 8B-aligned unary stepping of `bv_solve_bytes` (`zs_bv_solve_bytes_lt128_wp`,
  `zs_bv_solve_bytes_exec_early`, `zs_bv_solve_bytes_exec_post_init`) requiring ONLY
  `workPtr.toNat % 8 = 0` and zero-slack `workPtr.toNat + workLen < 2^64`.
- End-to-end relocation of `bv_solve_bytes` on `bvSolveBufUnit.mod` (`zs_bv_solve_bytes_reloc`),
  wiring `zs_bv_init_workspace_reloc` → `zs_bv_eval_program_reloc` → `zs_bv_upgrade_marksPtr` →
  `zs_bv_coi_mark_reloc` → `zs_bv_dimacs_write_reloc` → `kissat_solve_bytes_plan_zs_reloc`.
- Wrapper lift through `bvSolveBufFn` (`bv_solve_bytes_buf`) yielding Binary #1's universal
  theorem `bvSolve_universal_alignedSlabIndep`.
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
    throwError "UnivNativeBinSlabIndepBitblast leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Det.BoundaryKit
open FC.Head
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
open LeanQbe.T.Examples.Bitblast.DetReloc
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblastCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblastMem

/-! ## 1. Private Zero-Slack 8B-Aligned Stepping Helpers for `bv_solve_bytes` -/

private theorem zs_bv64_pad_zero_of_dvd8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    ((8 - (p &&& 7) &&& 7) : BitVec 64) = 0#64 := by
  have h7 : (p &&& 7) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact h
  rw [h7]; decide

private theorem zs_bv64_delta2_eq_delta1 {ρ₁ ρ₂ : Placement}
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2) :
    ρ₁.delta ρ₂ 2 = ρ₁.delta ρ₂ 1 := by
  rw [Placement.delta, Placement.delta, ← hwb1, ← hwb2, BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.add_comm (-(ρ₁.base 1)) (-128#64), BitVec.add_assoc (ρ₂.base 1) 128#64 _,
    ← BitVec.add_assoc 128#64 (-128#64), BitVec.add_right_neg, BitVec.zero_add]

private theorem zs_envTerminates_runEnv (M : Module) : EnvTerminates M (runEnv M) :=
  fun _ _ _ _ _ _ _ ⟨fnBody, fuel, res, hl, hr, hn, ho⟩ => ⟨fnBody, hl, fuel, res, hr, hn, ho⟩

private theorem zs_bv_solve_bytes_of_wp {M : Module}
    {args : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    (hwp : Func.wp (Env.ofModule M ((runEnv M).orRun M)) Driver.bv_solve_bytes_body args m Q
      (fun _ _ _ _ => False)) :
    ∃ fuel r m', interpFn M fuel bvSolveBytesFn args m = .ok r m' ∧ Q r m' := by
  have hwp_run : Func.wp (runEnv M) Driver.bv_solve_bytes_body args m Q (fun _ _ _ _ => False) :=
    Func.spec_env_mono (fun _ _ _ _ _ _ _ h => by rcases h.2 with h1 | h1 <;> exact h1) hwp
  have hren := Func.renorm_spec Driver.bv_solve_bytes_wf hwp_run
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  obtain ⟨fuel, res, hrun, hne, hok⟩ :=
    wp_terminates_flat (zs_envTerminates_runEnv M) Q (fun _ _ _ _ => False)
      (reifyFunc Driver.bv_solve_bytes_body) (by t_kernel_rfl) [] [] (pushTup args []) m .nil hren
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' =>
    have hfn := bvSolveBytesFn_eq
    have hrun' : interpFn M fuel bvSolveBytesFn args m = .ok r m' := by
      have : ∀ (fn : Fn), fn = ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
          Driver.bv_solve_bytes_body⟩ →
          ∀ (a : Tup Val fn.as) (r0 : Tup Val fn.rs), HEq a args → HEq r0 r →
            interpFn M fuel fn a m = .ok r0 m' := by
        intro fn h; subst h; intro a r0 ha hr; cases ha; cases hr; exact hrun
      exact this bvSolveBytesFn hfn args r HEq.rfl HEq.rfl
    exact ⟨fuel, r, m', hrun', hok⟩

private theorem zs_sep_split_2 {P Q : Mem 64 → Prop} {m : Mem 64} (hm : (P ⋆ Q) m) :
    ∃ m1 m2, (Eq m1 ⋆ Eq m2) m ∧ P m1 ∧ Q m2 := by
  obtain ⟨m1, m2, hu, hd, hp, hq⟩ := sep_iff.mp hm
  exact ⟨m1, m2, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩, hp, hq⟩

private theorem zs_bv_validate_call_wp {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    {progPtr workPtr : BitVec 64} {progBytes workInit : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {hint : InlineHint}
    {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hp_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hm_full : (bytes progPtr progBytes ⋆ (bytes workPtr workInit ⋆ R)) m)
    (hk : ∀ (b_val : Bool),
      (b_val = true ↔ progPtr ≠ 0#64 ∧ progPtr.toNat + progBytes.length < 2 ^ 64 ∧
        ValidBVP1 progBytes) →
      wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False) (k (b_val, ())) m) :
    wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False)
      (.call "bv_validate" (as := [i64, i64]) (bs := [.bool]) (hint := hint)
        (.var progPtr, .var (BitVec.ofNat 64 progBytes.length), ()) k) m := by
  have hVal := env_ofModule_bbCore_has_row
    (e := ⟨"bv_validate", [i64, i64], [.bool], bvValidateSpec, true⟩)
    (by simp [bbCoreSpecTable, Bitblast.Spec.Validate.specs]) (fun _ _ _ _ _ h => h)
  obtain ⟨m_vp, m_vw, hF_val, hm_vp, _⟩ := zs_sep_split_2 hm_full
  have hspec_val : bbCoreAtEnv "bv_validate" [i64, i64] [.bool]
      (progPtr, BitVec.ofNat 64 progBytes.length, ()) m_vp
      (fun r m' => m' = m_vp ∧
        (r.1 = true ↔ progPtr ≠ 0#64 ∧ progPtr.toNat + progBytes.length < 2 ^ 64 ∧
          ValidBVP1 progBytes))
      (fun _ _ _ _ => False) :=
    (hVal (progPtr, BitVec.ofNat 64 progBytes.length, ()) m_vp _ _
      ⟨progBytes, emp, by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : progBytes.length < 2 ^ 64)],
       by fperm hm_vp, fun r hr => ⟨rfl, hr⟩⟩).2
  refine ⟨fun r m' => m' = m ∧
      (r.1 = true ↔ progPtr ≠ 0#64 ∧ progPtr.toNat + progBytes.length < 2 ^ 64 ∧
        ValidBVP1 progBytes),
    fun _ _ _ _ => False,
    env_ofModule_bbCore_wp hnd hCore mem_bbCore_validate hF_val hspec_val
      (fun r _ m' ⟨hm_e, hr_iff⟩ hFm' =>
        ⟨by subst hm_e; exact eq_sep_eq_unique hF_val hFm', hr_iff⟩),
    fun ⟨b_val, ⟨⟩⟩ m_v ⟨hm_v, hvb_iff⟩ => hm_v ▸ hk b_val hvb_iff, fun _ _ _ _ hx => hx⟩

private theorem zs_bv_solve_bytes_lt128 {M : Module} {progPtr workPtr fuel : BitVec 64}
    {progLen workLen : Nat} {m : Mem 64}
    (hal : workPtr.toNat % 8 = 0) (hlt : workLen < 128) :
    ∃ fuel_run m',
      interpFn M fuel_run bvSolveBytesFn
        ⟨progPtr, BitVec.ofNat 64 progLen, workPtr, BitVec.ofNat 64 workLen, fuel, ()⟩ m =
        .ok (0#64, ()) m' := by
  have hwp : Func.wp (Env.ofModule M ((runEnv M).orRun M)) Driver.bv_solve_bytes_body
      (progPtr, BitVec.ofNat 64 progLen, workPtr, BitVec.ofNat 64 workLen, fuel, ()) m
      (fun r _ => r = (0#64, ())) (fun _ _ _ _ => False) := by
    unfold Func.wp Driver.bv_solve_bytes_body
    have hpad := zs_bv64_pad_zero_of_dvd8 hal
    sym =>
      fsteps_nogrp
      all_goals tactic =>
        first
        | exact rfl
        | (rw [show ((8#64 - (workPtr &&& 7#64)) &&& 7#64) = 0#64 from hpad,
             BitVec.zero_add] at hc
           simp only [show (128#64 : BitVec 64).toNat = 128 from rfl,
             Nat.mod_eq_of_lt (by omega : workLen < 2 ^ 64)] at hc
           omega)
  obtain ⟨f, r, m', hr, hreq⟩ := zs_bv_solve_bytes_of_wp hwp
  subst hreq; exact ⟨f, m', hr⟩

private theorem zs_bv_solve_bytes_exec_early {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    {progPtr workPtr fuel : BitVec 64} {progBytes workInit : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp_ne : progPtr ≠ 0#64) (hw_ne : workPtr ≠ 0#64) (hal : workPtr.toNat % 8 = 0)
    (h128 : 128 ≤ workInit.length)
    (hp_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + workInit.length < 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆ R) m)
    (hfail : fuel = 0#64 ∨ ¬ ValidBVP1 progBytes ∨
      (ValidBVP1 progBytes ∧ ¬ bvInitFitsCond progBytes workInit.length)) :
    ∃ fuel_run m',
      interpFn M fuel_run bvSolveBytesFn
        ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
          fuel, ()⟩ m = .ok (0#64, ()) m' := by
  have hwp : Func.wp (Env.ofModule M ((runEnv M).orRun M)) Driver.bv_solve_bytes_body
      (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
        fuel, ()) m (fun r _ => r = (0#64, ())) (fun _ _ _ _ => False) := by
    unfold Func.wp Driver.bv_solve_bytes_body
    have hpad := zs_bv64_pad_zero_of_dvd8 hal
    sym =>
      fsteps_nogrp
      · tactic => exact rfl
      · ftactic =>
          have hfuel : fuel ≠ 0#64 := by assumption
          rw [zs_bv64_pad_zero_of_dvd8 hal, BitVec.add_zero, BitVec.sub_zero]
          dsimp only
          refine zs_bv_validate_call_wp hnd hCore hp_fit (by fperm hm) ?_
          intro b_val hvb_iff
          have hm_re : ((bytes progPtr progBytes ⋆ bytes workPtr workInit) ⋆ R) m := hm
          obtain ⟨m_sub2, m_rest2, hF2, hm_sub2, _⟩ := sep_split_sub hm_re
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hbv : ValidBVP1 progBytes := (hvb_iff.mp hc).2.2
                have hnf : ¬ bvInitFitsCond progBytes workInit.length := by
                  rcases hfail with h0 | hn | ⟨_, hnf⟩
                  · exact absurd h0 hfuel
                  · exact absurd hbv hn
                  · exact hnf
                obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hbv
                obtain ⟨f_init, ret_i, m_init, hr_i, hiff_i, hnf_i, _⟩ :=
                  bv_init_workspace_sub_bytes hp hp_fit hw_fit
                    (rfl : workPtr + 128#64 = workPtr + 128#64) rfl hm_sub2
                have hri_f : ret_i = false := by
                  cases ret_i
                  · rfl
                  · exact absurd (hiff_i.mp rfl) hnf
                subst hri_f
                have hmi_eq : m_init = m_sub2 := hnf_i rfl
                subst hmi_eq
                refine ⟨fun r m' => r = (false, ()) ∧ m' = m, fun _ _ _ _ => False,
                  env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_initWorkspace) hF2
                    (interpFn_bbCore_to_mod hnd hCore hr_i)
                    (fun m' hm' => ⟨rfl, eq_sep_eq_unique hF2 hm'⟩),
                  fun r m' ⟨hr_eq, hm_e⟩ => ?_, fun _ _ _ _ hx => hx⟩
                subst hr_eq; subst hm_e
                sym =>
                  fsteps_nogrp
                  tactic => exact rfl
            · tactic => exact rfl
  obtain ⟨f, r, m', hr, hreq⟩ := zs_bv_solve_bytes_of_wp hwp
  subst hreq; exact ⟨f, m', hr⟩

private theorem zs_bv_blast_store_ok {progPtr workPtr : BitVec 64}
    {progBytes : List UInt8} {m m_sub m_rest : Mem 64}
    {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    (hm_ev : (bytes progPtr progBytes ⋆ bvBlastMemAt workPtr cfg hdr ab so aw ht lp) m_sub)
    (hF : (Eq m_sub ⋆ Eq m_rest) m) : storeOk m i64 workPtr := by
  have hm_f : (bvHdrMem workPtr hdr ⋆
      (bytes progPtr progBytes ⋆
       array (t := i32) (cfg.work_base + 128) ab ⋆
       region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
         (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
       array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
       region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
         (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
       array64 cfg.aig_ptr aw ⋆ array (t := i32) cfg.ht_ptr ht ⋆
       array (t := i32) cfg.lits_ptr lp ⋆
       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
         (cfg.lits_bytes - 4 * cfg.lits_cap))) m_sub := by
    unfold bvBlastMemAt at hm_ev; fperm hm_ev
  obtain ⟨hok, _⟩ := store_hdr_work_base 0#64 hm_f
  exact storeOk_frame hF hok

private theorem zs_env_ofModule_evalProgram_frame {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    {workPtr : BitVec 64} {m_init_sub m1 m_ev_sub : Mem 64} {F : Mem 64 → Prop}
    {f_ev : Nat} {ret_ev : Bool}
    (hF1 : (Eq m_init_sub ⋆ F) m1)
    (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
      .ok (ret_ev, ()) m_ev_sub) :
    Env.ofModule M ((runEnv M).orRun M) "bv_eval_program" [i64] [.bool] (workPtr, ()) m1
      (fun r m' => r = (ret_ev, ()) ∧ (Eq m_ev_sub ⋆ F) m') (fun _ _ _ _ => False) := by
  have h1 : interpFn M f_ev
      ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩ (workPtr, ()) m_init_sub =
      .ok (ret_ev, ()) m_ev_sub := by
    have h1' := interpFn_bbCore_to_mod hnd hCore heval
    change interpFn M f_ev ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩
      (workPtr, ()) m_init_sub = .ok (ret_ev, ()) m_ev_sub at h1'
    exact h1'
  exact env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_evalProgram) hF1 h1
    (fun _ hm' => ⟨rfl, hm'⟩)

private theorem zs_load_slice_off_root {h : BitVec 64} {s : BVHdrState}
    {so : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : s.root_node.toNat < so.length)
    (hm : (bvHdrMem h s ⋆ (array (t := i32) s.slice_off_ptr so ⋆ R)) m) :
    loadVal m i32 (s.slice_off_ptr + s.root_node.setWidth 64 * 4#64) =
      some (so.getD s.root_node.toNat 0#32) := by
  have heq : s.root_node.setWidth 64 * 4#64 = BitVec.ofNat 64 (i32.bytes * s.root_node.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hi := s.root_node.isLt
    change ((s.root_node.setWidth 64).toNat * 4) % 2 ^ 64 = (4 * s.root_node.toNat) % 2 ^ 64
    rw [BitVec.toNat_setWidth]; omega
  rw [heq, ← list_getD_eq_getElem so 0#32 hlt]
  exact loadVal_array (t := i32) (by decide) hlt (R := bvHdrMem h s ⋆ R) (by fperm hm)

private theorem zs_bv_blast_unpack_root {progPtr workPtr : BitVec 64} {progBytes : List UInt8}
    {m2 m_ev_sub m_rest : Mem 64} {cfg : BVWorkspaceCfg} {hdr_ev : BVHdrState}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    (hc_wb : cfg.work_base = workPtr) (hok : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
    (hm_ev : (bytes progPtr progBytes ⋆
      bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
    (hF2 : (Eq m_ev_sub ⋆ Eq m_rest) m2) :
    (bvHdrMem workPtr hdr_ev ⋆ (array (t := i32) hdr_ev.slice_off_ptr so' ⋆
      (bytes progPtr progBytes ⋆
       array (t := i32) (workPtr + 128) ab ⋆
       region (workPtr + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
         (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
       region (workPtr + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
         (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
       array64 cfg.aig_ptr aw' ⋆ array (t := i32) cfg.ht_ptr ht' ⋆
       array (t := i32) cfg.lits_ptr lp' ⋆
       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
         (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ Eq m_rest))) m2 := by
  have hm_f := eq_frame_extract hm_ev hF2
  unfold bvBlastMemAt at hm_f
  rw [hc_wb] at hm_f; rw [hok.hdr_so, hc_wb]; fperm hm_f

/-- Return-code-only branch descriptor for `bv_solve_bytes` after `bv_validate` succeeds. -/
private inductive ZSBvCoiOutcome (M : Module) (workPtr fuel : BitVec 64)
    (m_ev_sub m_rest : Mem 64) (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState)
    (rootLit : BitVec 32) (rOut : BitVec 64) : Prop
  | oom
      (hoom : hdr_ev.work_end.toNat < cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat ∨
        hdr_ev.work_end.toNat - (cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat) <
          hdr_ev.aig_len.toNat)
      (hr : rOut = 0#64)
  | dimacsFail (f_coi f_dim : Nat) (m_coi_sub m_dim_sub : Mem 64)
      (hdr_dim : BVHdrState) (R_dim : Mem 64 → Prop)
      (hbd : cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat + hdr_ev.aig_len.toNat ≤
        hdr_ev.work_end.toNat)
      (hcoi : interpFn bbCoreModule f_coi (Tseitin.fns[0]) ⟨workPtr, rootLit, ()⟩
        (storeMem m_ev_sub i64 (workPtr + 64#64)
          (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev.aig_len.toNat))) = .ok () m_coi_sub)
      (hdim : interpFn bbCoreModule f_dim (Tseitin.fns[7]) ⟨workPtr, rootLit, ()⟩ m_coi_sub =
        .ok (false, ()) m_dim_sub)
      (hm_hdr : (bvHdrMem workPtr hdr_dim ⋆ R_dim) m_dim_sub)
      (hr : rOut = 0#64)
  | kissatCall (f_coi f_dim fuelK : Nat) (m_coi_sub m_dim_sub m_fin : Mem 64)
      (hdr_dim : BVHdrState) (R_dim : Mem 64 → Prop)
      (dbs : List UInt8) (dstart kcap : BitVec 64)
      (hbd : cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat + hdr_ev.aig_len.toNat ≤
        hdr_ev.work_end.toNat)
      (hcoi : interpFn bbCoreModule f_coi (Tseitin.fns[0]) ⟨workPtr, rootLit, ()⟩
        (storeMem m_ev_sub i64 (workPtr + 64#64)
          (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev.aig_len.toNat))) = .ok () m_coi_sub)
      (hdim : interpFn bbCoreModule f_dim (Tseitin.fns[7]) ⟨workPtr, rootLit, ()⟩ m_coi_sub =
        .ok (true, ()) m_dim_sub)
      (hdstart : dstart = hdr_dim.dimacs_start)
      (hkcap : kcap = hdr_dim.dimacs_start - workPtr)
      (hdlen : hdr_dim.dimacs_len.toNat = dbs.length)
      (hm_hdr : (bvHdrMem workPtr hdr_dim ⋆ R_dim) m_dim_sub)
      (hK : ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ M.fns.map Fn.sig)
      (hrunK : ∀ mk, (Eq (storeMem m_dim_sub i64 workPtr 0#64) ⋆ Eq m_rest) mk →
        interpModule M fuelK "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
          ⟨dstart, BitVec.ofNat 64 dbs.length, workPtr, kcap, fuel, ()⟩ mk =
          .ok (rOut, ()) m_fin)

private inductive ZSBvPostInitOutcome (M : Module) (progPtr workPtr fuel : BitVec 64)
    (progBytes workInit : List UInt8) (m_sub m_rest : Mem 64) (rOut : BitVec 64) : Prop
  | evalFail (f_init f_ev : Nat) (m_init_sub m_ev_sub : Mem 64)
      (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState)
      (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32))
      (hinit : interpFn bbCoreModule f_init (Driver.fns[5])
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
        .ok (true, ()) m_init_sub)
      (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
        .ok (false, ()) m_ev_sub)
      (hm_ev : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
      (hr : rOut = 0#64)
  | trivialUnsat (f_init f_ev : Nat) (m_init_sub m_ev_sub : Mem 64)
      (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState)
      (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32))
      (hinit : interpFn bbCoreModule f_init (Driver.fns[5])
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
        .ok (true, ()) m_init_sub)
      (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
        .ok (true, ()) m_ev_sub)
      (hc_wb : cfg.work_base = workPtr)
      (hok_ev : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
      (hso_lt : hdr_ev.root_node.toNat < so'.length)
      (hroot0 : so'.getD hdr_ev.root_node.toNat 0#32 = 0#32)
      (hm_ev : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
      (hr : rOut = 20#64)
  | trivialSat (f_init f_ev : Nat) (m_init_sub m_ev_sub : Mem 64)
      (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState)
      (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32))
      (hinit : interpFn bbCoreModule f_init (Driver.fns[5])
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
        .ok (true, ()) m_init_sub)
      (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
        .ok (true, ()) m_ev_sub)
      (hc_wb : cfg.work_base = workPtr)
      (hok_ev : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
      (hso_lt : hdr_ev.root_node.toNat < so'.length)
      (hroot1 : so'.getD hdr_ev.root_node.toNat 0#32 = 1#32)
      (hm_ev : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
      (hr : rOut = 10#64)
  | coiPhase (f_init f_ev : Nat) (m_init_sub m_ev_sub : Mem 64)
      (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState) (g' : Aig)
      (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32))
      (hinit : interpFn bbCoreModule f_init (Driver.fns[5])
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
        .ok (true, ()) m_init_sub)
      (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
        .ok (true, ()) m_ev_sub)
      (hc_wb : cfg.work_base = workPtr) (hc_av : cfg.avail = workInit.length)
      (hok_ev : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
      (haig : AigInv hdr_ev g' aw' ht')
      (haig_len_eq : hdr_ev.aig_len.toNat = g'.A + 1 + g'.nodes.size)
      (hso_lt : hdr_ev.root_node.toNat < so'.length)
      (hne0 : so'.getD hdr_ev.root_node.toNat 0#32 ≠ 0#32)
      (hne1 : so'.getD hdr_ev.root_node.toNat 0#32 ≠ 1#32)
      (hm_ev : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
      (cbr : ZSBvCoiOutcome M workPtr fuel m_ev_sub m_rest cfg hdr_ev
        (so'.getD hdr_ev.root_node.toNat 0#32) rOut)

private theorem zs_bv_solve_bytes_exec_post_init {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    {progPtr workPtr fuel : BitVec 64} {progBytes workInit : List UInt8}
    {m m_sub m_rest : Mem 64} {rOut : BitVec 64}
    (hfuel : fuel ≠ 0#64) (hp_ne : progPtr ≠ 0#64) (hw_ne : workPtr ≠ 0#64)
    (hal : workPtr.toNat % 8 = 0) (h128 : 128 ≤ workInit.length)
    (hp_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + workInit.length < 2 ^ 64)
    (hval : ValidBVP1 progBytes)
    (hm_sub : (bytes progPtr progBytes ⋆ bytes workPtr workInit) m_sub)
    (hF : (Eq m_sub ⋆ Eq m_rest) m)
    (br : ZSBvPostInitOutcome M progPtr workPtr fuel progBytes workInit m_sub m_rest rOut) :
    ∃ fuel_run m',
      interpFn M fuel_run bvSolveBytesFn
        ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
          fuel, ()⟩ m = .ok (rOut, ()) m' := by
  let Q : Post [i64] := fun r _ => r = (rOut, ())
  have hwp : Func.wp (Env.ofModule M ((runEnv M).orRun M)) Driver.bv_solve_bytes_body
      (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
        fuel, ()) m Q (fun _ _ _ _ => False) := by
    unfold Func.wp Driver.bv_solve_bytes_body
    have hpad := zs_bv64_pad_zero_of_dvd8 hal
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [zs_bv64_pad_zero_of_dvd8 hal, BitVec.add_zero, BitVec.sub_zero]
        dsimp only
        refine zs_bv_validate_call_wp hnd hCore hp_fit (by fperm (eq_frame_extract hm_sub hF)) ?_
        intro b_val hvb_iff
        have hbv_true : b_val = true := hvb_iff.mpr ⟨hp_ne, hp_fit, hval⟩
        subst hbv_true
        sym =>
          fsteps_nogrp
          ftactic =>
            clear hvb_iff
            have hstep_init : ∀ {f_init : Nat} {m_init_sub : Mem 64},
                interpFn bbCoreModule f_init (Driver.fns[5])
                  ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
                  .ok (true, ()) m_init_sub →
                Env.ofModule M ((runEnv M).orRun M) "bv_init_workspace"
                  [i64, i64, i64, i64] [.bool]
                  (workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()) m
                  (fun r m' => r = (true, ()) ∧ (Eq m_init_sub ⋆ Eq m_rest) m')
                  (fun _ _ _ _ => False) := fun hinit =>
              env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_initWorkspace) hF
                (interpFn_bbCore_to_mod hnd hCore hinit) (fun _ hm' => ⟨rfl, hm'⟩)
            have hstep_eval : ∀ {m1 m_init_sub : Mem 64} {f_ev : Nat} {ret_ev : Bool}
                {m_ev_sub : Mem 64},
                (Eq m_init_sub ⋆ Eq m_rest) m1 →
                interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
                  .ok (ret_ev, ()) m_ev_sub →
                Env.ofModule M ((runEnv M).orRun M) "bv_eval_program" [i64] [.bool]
                  (workPtr, ()) m1
                  (fun r m' => r = (ret_ev, ()) ∧ (Eq m_ev_sub ⋆ Eq m_rest) m')
                  (fun _ _ _ _ => False) := fun hF1 heval =>
              zs_env_ofModule_evalProgram_frame hnd hCore hF1 heval
            have hto_root : ∀ {f_init f_ev : Nat} {m_init_sub m_ev_sub : Mem 64}
                {cfg : BVWorkspaceCfg} {hdr_ev : BVHdrState}
                {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
                {k : BitVec 32 → Expr Val Cont [i64]},
                interpFn bbCoreModule f_init (Driver.fns[5])
                  ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
                  .ok (true, ()) m_init_sub →
                interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
                  .ok (true, ()) m_ev_sub →
                cfg.work_base = workPtr →
                BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp' →
                hdr_ev.root_node.toNat < so'.length →
                (bytes progPtr progBytes ⋆
                  bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub →
                (∀ m2, (Eq m_ev_sub ⋆ Eq m_rest) m2 →
                  (loadVal m2 i64 (workPtr + 24#64) = some hdr_ev.aig_ptr →
                   loadVal m2 i32 (workPtr + 100#64) = some hdr_ev.aig_len →
                   wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False)
                     (k (so'.getD hdr_ev.root_node.toNat 0#32)) m2)) →
                wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False)
                  (.call "bv_init_workspace" (as := [i64, i64, i64, i64]) (bs := [.bool])
                    (.var workPtr, .var workPtr, .var (BitVec.ofNat 64 workInit.length),
                      .var progPtr, ())
                    fun p => .jnz (.var p.1)
                      (.call "bv_eval_program" (as := [i64]) (bs := [.bool])
                        (.var workPtr, ()) fun p => .jnz (.var p.1)
                        (.let_ ⟨.add i64, (.var workPtr, .imm 48, ())⟩ fun p =>
                          .load i64 (.var p.1) fun ld =>
                            .let_ ⟨.add i64, (.var workPtr, .imm 92, ())⟩ fun p =>
                              .load i32 (.var p.1) fun ld_1 =>
                                .let_ ⟨.zext 32 64, (.var ld_1, ())⟩ fun p =>
                                  .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
                                    .let_ ⟨.add i64, (.var ld, .var p.1, ())⟩ fun p =>
                                      .load i32 (.var p.1) k)
                        (.store (t := i64) (.imm 0) (.var workPtr) (.ret (.imm 0, ()))))
                      (.store (t := i64) (.imm 0) (.var workPtr) (.ret (.imm 0, ())))) m := by
              intro f_init f_ev m_init_sub m_ev_sub cfg hdr_ev ab so' aw' ht' lp' k
                hinit heval hc_wb hok_ev hso_lt hm_ev hk
              refine ⟨_, _, hstep_init hinit, fun r m1 ⟨hr_i, hF1⟩ => ?_, fun _ _ _ _ hx => hx⟩
              subst hr_i; c0_hsplit
              · clear hc
                refine ⟨_, _, hstep_eval hF1 heval,
                  fun r m2 ⟨hr_e, hF2⟩ => ?_, fun _ _ _ _ hx => hx⟩
                subst hr_e; c0_hsplit
                · clear hc
                  have hm2_load := zs_bv_blast_unpack_root hc_wb hok_ev hm_ev hF2
                  have hl_so := load_hdr_slice_off_ptr hm2_load
                  have hl_rn := load_hdr_root_node hm2_load
                  have hl_rl := zs_load_slice_off_root hso_lt hm2_load
                  have hl_ap := load_hdr_aig_ptr hm2_load
                  have hl_al := load_hdr_aig_len hm2_load
                  clear hm2_load
                  sym =>
                    fsteps_nogrp
                    ftactic => refine head_wp_load rfl hl_so ?_
                    fsteps_nogrp
                    ftactic => refine head_wp_load rfl hl_rn ?_
                    fsteps_nogrp
                    ftactic => refine head_wp_load rfl hl_rl ?_
                    tactic => exact hk m2 hF2 hl_ap hl_al
                · cases hc
              · cases hc
            rcases br with
              ⟨f_init, f_ev, m_init_sub, m_ev_sub, cfg, hdr_ev, ab, so', aw', ht', lp',
                hinit, heval, hm_ev, hr_out⟩ |
              ⟨f_init, f_ev, m_init_sub, m_ev_sub, cfg, hdr_ev, ab, so', aw', ht', lp',
                hinit, heval, hc_wb, hok_ev, hso_lt, hroot0, hm_ev, hr_out⟩ |
              ⟨f_init, f_ev, m_init_sub, m_ev_sub, cfg, hdr_ev, ab, so', aw', ht', lp',
                hinit, heval, hc_wb, hok_ev, hso_lt, hroot1, hm_ev, hr_out⟩ |
              ⟨f_init, f_ev, m_init_sub, m_ev_sub, cfg, hdr_ev, g', ab, so', aw', ht', lp',
                hinit, heval, hc_wb, hc_av, hok_ev, haig, haig_len_eq, hso_lt, hne0, hne1,
                hm_ev, cbr⟩
            · subst hr_out
              refine ⟨_, _, hstep_init hinit, fun r m1 ⟨hr_i, hF1⟩ => ?_, fun _ _ _ _ hx => hx⟩
              subst hr_i; c0_hsplit
              · clear hc
                refine ⟨_, _, hstep_eval hF1 heval,
                  fun r m2 ⟨hr_e, hF2⟩ => ?_, fun _ _ _ _ hx => hx⟩
                subst hr_e; c0_hsplit
                · cases hc
                · clear hc
                  rw [wp_store]; simp only [Arg.val_imm, Arg.val_var, wp_ret]
                  exact ⟨zs_bv_blast_store_ok hm_ev hF2, rfl⟩
              · cases hc
            · subst hr_out
              refine hto_root hinit heval hc_wb hok_ev hso_lt hm_ev fun m2 _ _ _ => ?_
              sym =>
                fsteps_nogrp
                tactic => exact rfl
            · subst hr_out
              refine hto_root hinit heval hc_wb hok_ev hso_lt hm_ev fun m2 hF2 _ _ => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [wp_store]; simp only [Arg.val_imm, Arg.val_var, wp_ret]
                  exact ⟨zs_bv_blast_store_ok hm_ev hF2, rfl⟩
            · refine hto_root hinit heval hc_wb hok_ev hso_lt hm_ev fun m2 hF2 hl_ap hl_al => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  obtain ⟨_, _, _, _, hmptr_bv, hmptr_toNat, _⟩ :=
                    bv_marksPtr_bounds hok_ev haig haig_len_eq (hc_wb ▸ hc_av ▸ hw_fit)
                  let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev.aig_len.toNat)
                  let hdr_mp : BVHdrState := { hdr_ev with marks_ptr := marksPtr }
                  have hm_ev_hdr : (bvHdrMem workPtr hdr_ev ⋆
                      (bytes progPtr progBytes ⋆
                       array (t := i32) (cfg.work_base + 128) ab ⋆
                       region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
                         (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
                       array (t := i32) (cfg.work_base +
                         BitVec.ofNat 64 (128 + cfg.atom_bytes)) so' ⋆
                       region (cfg.work_base +
                         BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
                         (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
                       array64 cfg.aig_ptr aw' ⋆ array (t := i32) cfg.ht_ptr ht' ⋆
                       array (t := i32) cfg.lits_ptr lp' ⋆
                       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
                         (cfg.lits_bytes - 4 * cfg.lits_cap))) m_ev_sub := by
                    unfold bvBlastMemAt at hm_ev; fperm hm_ev
                  obtain ⟨hok_mp_sub, hm_mp_sub⟩ := store_hdr_marks_ptr marksPtr hm_ev_hdr
                  sym =>
                    ftactic => refine head_wp_load rfl hl_ap ?_
                    fsteps_nogrp
                    ftactic => refine head_wp_load rfl hl_al ?_
                    fsteps_nogrp
                    ftactic =>
                      rw [hmptr_bv]
                      refine FC.Head.head_wp_store
                        (P := Eq (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr))
                        (R := Eq m_rest) rfl rfl
                        ⟨storeOk_frame hF2 hok_mp_sub,
                          storeMem_frame hF2 hok_mp_sub marksPtr⟩
                        fun m_mp hF_mp => ?_
                      have hm_mp_blast : (bytes progPtr progBytes ⋆
                          bvBlastMemAt workPtr cfg hdr_mp ab so' aw' ht' lp')
                          (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr) := by
                        unfold bvBlastMemAt; fperm hm_mp_sub
                      refine wp_join_group (ts := []) (fun _ ml =>
                          (hdr_ev.work_end.toNat < marksPtr.toNat ∨
                            hdr_ev.work_end.toNat - marksPtr.toNat < hdr_ev.aig_len.toNat) ∧
                          (Eq (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr) ⋆
                            Eq m_rest) ml) ?_ ?_
                      · intro Js _ ml ⟨hoom_m, hF_ml⟩
                        rw [Blocks.get_here]
                        rcases cbr with ⟨_, hr_out⟩ | ⟨_, _, _, _, _, _, hbd, _⟩ |
                            ⟨_, _, _, _, _, _, _, _, _, _, hbd, _⟩
                        · subst hr_out
                          rw [wp_store]
                          simp only [Arg.val_imm, Arg.val_var, wp_ret]
                          exact ⟨zs_bv_blast_store_ok hm_mp_blast hF_ml, rfl⟩
                        · exfalso
                          have hmp_nat : marksPtr.toNat =
                              cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat := hmptr_toNat
                          rcases hoom_m with h1 | h2 <;> omega
                        · exfalso
                          have hmp_nat : marksPtr.toNat =
                              cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat := hmptr_toNat
                          rcases hoom_m with h1 | h2 <;> omega
                      · intro Js hJs
                        have hm_hdr_mp := eq_frame_extract hm_mp_sub hF_mp
                        rw [sep_assoc] at hm_hdr_mp
                        have hl_mp := load_hdr_marks_ptr hm_hdr_mp
                        have hl_we := load_hdr_work_end hm_hdr_mp
                        have hl_al2 := load_hdr_aig_len hm_hdr_mp
                        clear hm_hdr_mp
                        sym =>
                          fsteps_nogrp
                          ftactic => refine head_wp_load rfl hl_mp ?_
                          fsteps_nogrp
                          ftactic => refine head_wp_load rfl hl_we ?_
                          fsteps_nogrp
                          · tactic => exact ⟨Or.inl hc, hF_mp⟩
                          · ftactic =>
                              have hle1 : marksPtr.toNat ≤ hdr_ev.work_end.toNat := by omega
                              clear hc
                              sym =>
                                ftactic => refine head_wp_load rfl hl_al2 ?_
                                fsteps_nogrp
                                ftactic => refine head_wp_load rfl hl_we ?_
                                fsteps_nogrp
                                ftactic => refine head_wp_load rfl hl_mp ?_
                                fsteps_nogrp
                                · tactic =>
                                    have hc' : hdr_ev.work_end.toNat - marksPtr.toNat <
                                        hdr_ev.aig_len.toNat := by
                                      have hm := marksPtr.isLt; have hw := hdr_ev.work_end.isLt
                                      have h_eq : (2 ^ 64 - marksPtr.toNat +
                                          hdr_ev.work_end.toNat) % 2 ^ 64 =
                                          hdr_ev.work_end.toNat - marksPtr.toNat := by omega
                                      rw [h_eq] at hc; have := hdr_ev.aig_len.isLt; omega
                                    exact ⟨Or.inr hc', hF_mp⟩
                                · ftactic =>
                                    have hle2 : hdr_ev.aig_len.toNat ≤
                                        hdr_ev.work_end.toNat - marksPtr.toNat := by
                                      have hm := marksPtr.isLt; have hw := hdr_ev.work_end.isLt
                                      have h_eq : (2 ^ 64 - marksPtr.toNat +
                                          hdr_ev.work_end.toNat) % 2 ^ 64 =
                                          hdr_ev.work_end.toNat - marksPtr.toNat := by omega
                                      omega
                                    clear hc
                                    have hcoi_dim : ∀ {f_coi f_dim : Nat} {ret_d : Bool}
                                        {m_coi_sub m_dim_sub : Mem 64}
                                        {k : Tup Val [.bool] → Expr Val Cont [i64]},
                                        interpFn bbCoreModule f_coi (Tseitin.fns[0])
                                          ⟨workPtr, so'.getD hdr_ev.root_node.toNat 0#32, ()⟩
                                          (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr) =
                                          .ok () m_coi_sub →
                                        interpFn bbCoreModule f_dim (Tseitin.fns[7])
                                          ⟨workPtr, so'.getD hdr_ev.root_node.toNat 0#32, ()⟩
                                          m_coi_sub = .ok (ret_d, ()) m_dim_sub →
                                        (∀ m4, (Eq m_dim_sub ⋆ Eq m_rest) m4 →
                                          wp (Env.ofModule M ((runEnv M).orRun M)) Q
                                            (fun _ _ _ _ => False) (k (ret_d, ())) m4) →
                                        wp (Env.ofModule M ((runEnv M).orRun M)) Q
                                          (fun _ _ _ _ => False)
                                          (.call "bv_coi_mark" (as := [i64, i32]) (bs := [])
                                            (.var workPtr,
                                              .var (so'.getD hdr_ev.root_node.toNat 0#32), ())
                                            fun _ => .call "bv_dimacs_write"
                                              (as := [i64, i32]) (bs := [.bool])
                                              (.var workPtr,
                                                .var (so'.getD hdr_ev.root_node.toNat 0#32), ())
                                              k) m_mp := by
                                      intro f_coi f_dim ret_d m_coi_sub m_dim_sub k hcoi hdim hk
                                      refine ⟨fun _ m' => (Eq m_coi_sub ⋆ Eq m_rest) m',
                                        fun _ _ _ _ => False,
                                        env_ofModule_runEnv_frame hnd
                                          (hCore _ mem_bbCore_coiMark) hF_mp
                                          (interpFn_bbCore_to_mod hnd hCore hcoi) (fun _ hm' =>
                                            hm'),
                                        fun _ m3 hF3 => ?_, fun _ _ _ _ hx => hx⟩
                                      exact ⟨fun r m' => r = (ret_d, ()) ∧
                                          (Eq m_dim_sub ⋆ Eq m_rest) m',
                                        fun _ _ _ _ => False,
                                        env_ofModule_runEnv_frame hnd
                                          (hCore _ mem_bbCore_dimacsWrite) hF3
                                          (interpFn_bbCore_to_mod hnd hCore hdim)
                                          (fun _ hm' => ⟨rfl, hm'⟩),
                                        fun r m4 ⟨hr_d, hF4⟩ => hr_d ▸ hk m4 hF4,
                                        fun _ _ _ _ hx => hx⟩
                                    rcases cbr with ⟨hoom, _⟩ |
                                        ⟨f_coi, f_dim, m_coi_sub, m_dim_sub, hdr_dim, R_dim, _,
                                          hcoi, hdim, hm_hdr, hr_out⟩ |
                                        ⟨f_coi, f_dim, fuelK, m_coi_sub, m_dim_sub, m_fin,
                                          hdr_dim, R_dim, dbs, dstart, kcap, _, hcoi, hdim,
                                          hdstart, hkcap, hdlen, hm_hdr, hK, hrunK⟩
                                    · exfalso
                                      have hmp_nat : marksPtr.toNat =
                                          cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat :=
                                            hmptr_toNat
                                      rcases hoom with h1 | h2 <;> omega
                                    · subst hr_out
                                      refine hcoi_dim hcoi hdim fun m4 hF4 => ?_
                                      c0_hsplit
                                      · cases hc
                                      · clear hc
                                        obtain ⟨hok_w, _⟩ := store_hdr_work_base 0#64 hm_hdr
                                        rw [wp_store]
                                        simp only [Arg.val_imm, Arg.val_var, wp_ret]
                                        exact ⟨storeOk_frame hF4 hok_w, rfl⟩
                                    · refine hcoi_dim hcoi hdim fun m4 hF4 => ?_
                                      c0_hsplit
                                      · clear hc
                                        have hm_dim_f :
                                            (bvHdrMem workPtr hdr_dim ⋆ (R_dim ⋆
                                              Eq m_rest)) m4 := by
                                          fperm (eq_frame_extract hm_hdr hF4)
                                        obtain ⟨hok_sub_w, _⟩ := store_hdr_work_base 0#64 hm_hdr
                                        have hl_ds := load_hdr_dimacs_start hm_dim_f
                                        have hl_dl := load_hdr_dimacs_len hm_dim_f
                                        clear hm_dim_f
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => refine head_wp_load rfl hl_ds ?_
                                          fsteps_nogrp
                                          ftactic => refine head_wp_load rfl hl_dl ?_
                                          fsteps_nogrp
                                          ftactic =>
                                            refine FC.Head.head_wp_store
                                                (P := Eq (storeMem m_dim_sub i64 workPtr 0#64))
                                                (R := Eq m_rest) rfl rfl
                                              ⟨storeOk_frame hF4 hok_sub_w,
                                                storeMem_frame hF4 hok_sub_w 0#64⟩
                                              fun m_k hF_k => ?_
                                            have hlen64 : hdr_dim.dimacs_len.setWidth 64 =
                                                BitVec.ofNat 64 dbs.length := by
                                              apply BitVec.eq_of_toNat_eq
                                              have hdl := hdr_dim.dimacs_len.isLt
                                              rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                                              omega
                                            rw [hkcap.symm, hdstart.symm, hlen64]
                                            have hsigK : ("kissat_solve_bytes",
                                                [i64, i64, i64, i64, i64], [i64]) ∈ M.sigs :=
                                              List.mem_append_left _ hK
                                            have hrun_mod := hrunK _ hF_k
                                            dsimp only [interpModule] at hrun_mod
                                            cases hlk : lookupFn M "kissat_solve_bytes"
                                                [i64, i64, i64, i64, i64] [i64] with
                                            | none => rw [hlk] at hrun_mod; cases hrun_mod
                                            | some fnBody =>
                                              rw [hlk] at hrun_mod
                                              refine ⟨fun r _ => r = (rOut, ()),
                                                fun _ _ _ _ => False,
                                                ⟨hsigK, Or.inr
                                                  ⟨fnBody, fuelK, .ok (rOut, ()) m_fin, hlk,
                                                    hrun_mod, (by intro h; cases h), rfl⟩⟩,
                                                fun _ _ hr_k => hr_k, fun _ _ _ _ hx => hx⟩
                                      · cases hc
  obtain ⟨f, r, m', hr, hreq⟩ := zs_bv_solve_bytes_of_wp hwp
  subst hreq; exact ⟨f, m', hr⟩

/-! ## 2. Kissat Plan Overlay & End-to-End Zero-Slack `bv_solve_bytes` Relocation -/

private theorem zs_kissatPlan_mem_solve_bytes :
    ∃ fnPlan ∈ (kissatModule.inlinePlan fullPlan).fns,
      fnPlan.name = "kissat_solve_bytes" ∧
      fnPlan.as = [i64, i64, i64, i64, i64] ∧ fnPlan.rs = [i64] := by
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  have hmem0 : ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
      kissatModule.sigs :=
    List.contains_iff_mem.mp (by t_kernel_rfl)
  rw [← hs] at hmem0
  simp only [Module.sigs, Module.inlinePlan, kissatModule_noExterns, List.map_nil,
    List.append_nil] at hmem0
  obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp hmem0
  refine ⟨fn, hfn, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst hsig
  · exact congrArg (Prod.fst ∘ Prod.snd) hsig
  · exact congrArg (Prod.snd ∘ Prod.snd) hsig

private theorem zs_interpModule_of_interpFn {M : Module} (hnd : M.namesNodup)
    {fn : Fn} (hfn : fn ∈ M.fns) {f : Nat} {nm : Sym} {as rs : List Ty}
    (hnm : fn.name = nm) (has : fn.as = as) (hrs : fn.rs = rs)
    {args : Tup Val as} {r : Tup Val rs} {m m' : Mem 64}
    (hr : interpFn M f fn (has ▸ args) m = .ok (hrs ▸ r) m') :
    interpModule M f nm as rs args m = .ok r m' := by
  subst hnm; subst has; subst hrs
  have hlk := lookupFn_of_mem hnd hfn
  dsimp only [interpModule]; rw [hlk]; exact hr

private theorem zs_bvSolveBufMod_has_bbCore :
    ∀ fn ∈ bbCoreModule.fns, fn ∈ bvSolveBufUnit.mod.fns := fun fn hfn => by
  have hbb : fn ∈ bitblastModule.fns := by
    rw [bitblastModule_fns, bitblastFns_split]; exact List.mem_append_left _ hfn
  exact List.mem_append_left _ (List.mem_append_right _ hbb)

private theorem zs_bvSolveBufMod_has_kissatPlan :
    ∀ fn ∈ (kissatModule.inlinePlan fullPlan).fns, fn ∈ bvSolveBufUnit.mod.fns := fun _ hfn =>
  List.mem_append_left _ (List.mem_append_left _ hfn)

private theorem zs_bvSolveBytesFn_mem_bufUnit :
    bvSolveBytesFn ∈ bvSolveBufUnit.mod.fns :=
  List.mem_append_left _
    (LeanQbe.T.Examples.Bitblast.FidelityPlanBridge.bvSolveBytesFn_mem_planLinked _ fullPlan)

private theorem zs_bv_solve_bytes_reloc_dimacs_true
    {ρ₁ ρ₂ : Placement} (hvp_pre : ZSValidPair bvPreMarkZSCfg ρ₁ ρ₂)
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2)
    (hp_ne₁ : ρ₁.base 0 ≠ 0#64) (hp_ne₂ : ρ₂.base 0 ≠ 0#64)
    (hw_ne₁ : ρ₁.base 1 ≠ 0#64) (hw_ne₂ : ρ₂.base 1 ≠ 0#64)
    (hal₁ : (ρ₁.base 1).toNat % 8 = 0) (hal₂ : (ρ₂.base 1).toNat % 8 = 0)
    {progBytes workInit preData dbs : List UInt8} {fuel : BitVec 64}
    (h128 : 128 ≤ workInit.length) (hinit_len : workInit.length = 128 + ρ₁.size 2)
    (htot : progBytes.length + workInit.length ≤ qbe3MaxBytes)
    (hp_fit₁ : (ρ₁.base 0).toNat + progBytes.length < 2 ^ 64)
    (hp_fit₂ : (ρ₂.base 0).toNat + progBytes.length < 2 ^ 64)
    (hw_fit₁ : (ρ₁.base 1).toNat + workInit.length < 2 ^ 64)
    (hw_fit₂ : (ρ₂.base 1).toNat + workInit.length < 2 ^ 64)
    (hfuel : fuel ≠ 0#64) (hval : ValidBVP1 progBytes)
    {m₁ m₂ m_sub₁ m_sub₂ m_rest₁ m_rest₂ : Mem 64}
    (hm_sub₁ : (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1) workInit) m_sub₁)
    (hm_sub₂ : (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1) workInit) m_sub₂)
    (hF₁ : (Eq m_sub₁ ⋆ Eq m_rest₁) m₁) (hF₂ : (Eq m_sub₂ ⋆ Eq m_rest₂) m₂)
    {f_init₁ f_init₂ f_ev₁ f_ev₂ f_coi f_dim₁ f_dim₂ : Nat}
    {m_init_sub₁ m_init_sub₂ m_ev_sub₁ m_ev_sub₂ m_coi_sub₁ m_coi_sub₂
      m_dim_sub₁ m_dim_sub₂ : Mem 64}
    {cfg₁ : BVWorkspaceCfg} {hdr_ev₁ hdr_dim₁ : BVHdrState} {g' : Aig}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    (hinit₁ : interpFn bbCoreModule f_init₁ (Driver.fns[5])
      ⟨ρ₁.base 1, ρ₁.base 1, BitVec.ofNat 64 workInit.length, ρ₁.base 0, ()⟩ m_sub₁ =
      .ok (true, ()) m_init_sub₁)
    (hinit₂ : interpFn bbCoreModule f_init₂ (Driver.fns[5])
      ⟨ρ₂.base 1, ρ₂.base 1, BitVec.ofNat 64 workInit.length, ρ₂.base 0, ()⟩ m_sub₂ =
      .ok (true, ()) m_init_sub₂)
    (heval₁ : interpFn bbCoreModule f_ev₁ bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m_init_sub₁ =
      .ok (true, ()) m_ev_sub₁)
    (heval₂ : interpFn bbCoreModule f_ev₂ bvEvalProgramFn ⟨ρ₂.base 1, ()⟩ m_init_sub₂ =
      .ok (true, ()) m_ev_sub₂)
    (hc1_wb : cfg₁.work_base = ρ₁.base 1) (hc1_av : cfg₁.avail = workInit.length)
    (hok_ev₁ : BVWorkspaceOkGen false cfg₁ hdr_ev₁ ab so' aw' ht' lp')
    (hok_ev₂ : BVWorkspaceOkGen false (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
      (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ab so' aw' ht' lp')
    (haig₁ : AigInv hdr_ev₁ g' aw' ht')
    (hso_lt : hdr_ev₁.root_node.toNat < so'.length)
    (hne0 : so'.getD hdr_ev₁.root_node.toNat 0#32 ≠ 0#32)
    (hne1 : so'.getD hdr_ev₁.root_node.toNat 0#32 ≠ 1#32)
    (hm_ev₁ : (bytes (ρ₁.base 0) progBytes ⋆
      bvBlastMemAt (ρ₁.base 1) cfg₁ hdr_ev₁ ab so' aw' ht' lp') m_ev_sub₁)
    (hm_ev₂ : (bytes (ρ₂.base 0) progBytes ⋆
      bvBlastMemAt (ρ₂.base 1) (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
        (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
        ab so' aw' ht' lp') m_ev_sub₂)
    (hbd₁ : cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat + hdr_ev₁.aig_len.toNat ≤
      hdr_ev₁.work_end.toNat)
    (hbd₂ : (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2)).aig_ptr.toNat +
      8 * (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).aig_len.toNat +
      (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).aig_len.toNat ≤
      (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).work_end.toNat)
    (hcoi₁ : interpFn bbCoreModule f_coi (Tseitin.fns[0])
      ⟨ρ₁.base 1, so'.getD hdr_ev₁.root_node.toNat 0#32, ()⟩
      (storeMem m_ev_sub₁ i64 (ρ₁.base 1 + 64#64)
        (cfg₁.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev₁.aig_len.toNat))) = .ok () m_coi_sub₁)
    (hcoi₂ : interpFn bbCoreModule f_coi (Tseitin.fns[0])
      ⟨ρ₂.base 1, so'.getD hdr_ev₁.root_node.toNat 0#32, ()⟩
      (storeMem m_ev_sub₂ i64 (ρ₂.base 1 + 64#64)
        ((relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2)).aig_ptr +
          BitVec.ofNat 64 (8 * (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1)
            (ρ₁.delta ρ₂ 2)).aig_len.toNat))) = .ok () m_coi_sub₂)
    (hdim₁ : interpFn bbCoreModule f_dim₁ (Tseitin.fns[7])
      ⟨ρ₁.base 1, so'.getD hdr_ev₁.root_node.toNat 0#32, ()⟩ m_coi_sub₁ =
      .ok (true, ()) m_dim_sub₁)
    (hdim₂ : interpFn bbCoreModule f_dim₂ (Tseitin.fns[7])
      ⟨ρ₂.base 1, so'.getD hdr_ev₁.root_node.toNat 0#32, ()⟩ m_coi_sub₂ =
      .ok (true, ()) m_dim_sub₂)
    (hds1 : hdr_dim₁.dimacs_start.toNat + dbs.length = (ρ₁.base 2).toNat + ρ₁.size 2)
    (hds2 : (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1)
        (ρ₁.delta ρ₂ 2)).dimacs_start.toNat + dbs.length = (ρ₂.base 2).toNat + ρ₂.size 2)
    (hdlen1 : hdr_dim₁.dimacs_len.toNat = dbs.length)
    (hdlen2 : (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1)
        (ρ₁.delta ρ₂ 2)).dimacs_len.toNat = dbs.length)
    (_hdge1 : (ρ₁.base 2).toNat ≤ hdr_dim₁.dimacs_start.toNat)
    (hdge2 : (ρ₂.base 2).toNat ≤
      (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).dimacs_start.toNat)
    (hpre1 : preData.length = hdr_dim₁.dimacs_start.toNat - (ρ₁.base 2).toNat)
    (hpre2 : preData.length =
      (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).dimacs_start.toNat -
        (ρ₂.base 2).toNat)
    (hm_dt1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr_dim₁ ⋆
      bytes (ρ₁.base 2) preData ⋆ bytes hdr_dim₁.dimacs_start dbs) m_dim_sub₁)
    (hm_dt2 : (bytes (ρ₂.base 0) progBytes ⋆
      bvHdrMem (ρ₂.base 1)
        (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆
      bytes (ρ₂.base 2) preData ⋆
      bytes (relocateBVHdr hdr_dim₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)).dimacs_start
        dbs) m_dim_sub₂) :
    ∃ (f₁ f₂ : Nat) (rOut : BitVec 64) (m₁' m₂' : Mem 64),
      interpFn bvSolveBufUnit.mod f₁ bvSolveBytesFn
        ⟨ρ₁.base 0, BitVec.ofNat 64 progBytes.length, ρ₁.base 1,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₁ = .ok (rOut, ()) m₁' ∧
      interpFn bvSolveBufUnit.mod f₂ bvSolveBytesFn
        ⟨ρ₂.base 0, BitVec.ofNat 64 progBytes.length, ρ₂.base 1,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₂ = .ok (rOut, ()) m₂' := by
  let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
  let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
  let hdr_ev₂ := relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂
  let hdr_dim₂ := relocateBVHdr hdr_dim₁ δ₀ δ₁ δ₂
  have hd21 := zs_bv64_delta2_eq_delta1 hwb1 hwb2
  have hc2_wb : cfg₂.work_base = ρ₂.base 1 := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg, δ₂]; rw [hc1_wb, hd21, Placement.base_add_delta]
  have hc2_av : cfg₂.avail = workInit.length := hc1_av
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp_pre.sameSize 2 (by decide)).symm
  have hwb1_nat : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 128 := by
    rw [← hwb1, BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hwb2_nat : (ρ₂.base 2).toNat = (ρ₂.base 1).toNat + 128 := by
    rw [← hwb2, BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  let dstart₁ := hdr_dim₁.dimacs_start; let dstart₂ := hdr_dim₂.dimacs_start
  let kcap : BitVec 64 := dstart₁ - ρ₁.base 1
  have hd_end1 : dstart₁.toNat + dbs.length = (ρ₁.base 1).toNat + workInit.length := by
    dsimp only [dstart₁]; rw [hds1, hwb1_nat, hinit_len]; omega
  have hd_end2 : dstart₂.toNat + dbs.length = (ρ₂.base 1).toNat + workInit.length := by
    dsimp only [dstart₂, hdr_dim₂]; rw [hds2, hwb2_nat, hsz2, hinit_len]; omega
  have hkcap_toNat : kcap.toNat = 128 + preData.length := by
    dsimp only [kcap, dstart₁]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega : (ρ₁.base 1).toNat ≤ _))]; omega
  have hkcap_eq2 : kcap = dstart₂ - ρ₂.base 1 := by
    apply BitVec.eq_of_toNat_eq
    have hdg2 : (ρ₂.base 2).toNat ≤ dstart₂.toNat := hdge2
    rw [hkcap_toNat, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega : (ρ₂.base 1).toNat ≤ _))]
    have hp2 : preData.length = dstart₂.toNat - (ρ₂.base 2).toNat := hpre2
    rw [hp2]; omega
  have hdstart1_eq : dstart₁ = ρ₁.base 1 + kcap := by
    dsimp only [kcap]; rw [BitVec.add_comm, Bitblast.DetReloc.bv64_sub_add_cancel]
  have hdstart2_eq : dstart₂ = ρ₂.base 1 + kcap := by
    rw [hkcap_eq2, BitVec.add_comm, Bitblast.DetReloc.bv64_sub_add_cancel]
  have hm_dt1' : (bvHdrMem (ρ₁.base 1) hdr_dim₁ ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1 + 128#64) preData ⋆
        bytes dstart₁ dbs)) m_dim_sub₁ := by rw [hwb1]; fperm hm_dt1
  have hm_dt2' : (bvHdrMem (ρ₂.base 1) hdr_dim₂ ⋆
      (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1 + 128#64) preData ⋆
        bytes dstart₂ dbs)) m_dim_sub₂ := by rw [hwb2]; fperm hm_dt2
  obtain ⟨_, hm_k1⟩ := store_hdr_work_base 0#64 hm_dt1'
  obtain ⟨_, hm_k2⟩ := store_hdr_work_base 0#64 hm_dt2'
  let hdr_k₁ := { hdr_dim₁ with work_base := 0#64 }
  let hdr_k₂ := { hdr_dim₂ with work_base := 0#64 }
  let kwork₁ := bvHdrBytes hdr_k₁ ++ preData
  let kwork₂ := bvHdrBytes hdr_k₂ ++ preData
  have hkw1_len : kwork₁.length = kcap.toNat := by
    rw [List.length_append, bvHdrBytes_length, hkcap_toNat]
  have hkw2_len : kwork₂.length = kcap.toNat := by
    rw [List.length_append, bvHdrBytes_length, hkcap_toNat]
  have hjoin_kw : ∀ {w p : BitVec 64} {hdr_k : BVHdrState} {ds : BitVec 64} {mk : Mem 64},
      w.toNat + workInit.length < 2 ^ 64 →
      (bvHdrMem w hdr_k ⋆
        (bytes p progBytes ⋆ bytes (w + 128#64) preData ⋆ bytes ds dbs)) mk →
      ((bytes ds dbs ⋆ bytes w (bvHdrBytes hdr_k ++ preData)) ⋆ bytes p progBytes) mk := by
    intro w p hdr_k ds mk hw_f hmk
    have hmk' : (bytes w (bvHdrBytes hdr_k) ⋆
        bytes (w + BitVec.ofNat 64 (bvHdrBytes hdr_k).length) preData ⋆
        (bytes ds dbs ⋆ bytes p progBytes)) mk := by
      rw [bvHdrBytes_length, show BitVec.ofNat 64 128 = 128#64 from rfl]
      have h1 := sep_mono (fun _ h => (bvHdrMem_iff_bytes w hdr_k _).mp h) hmk
      change (bytes w (bvHdrBytes hdr_k) ⋆
        (bytes p progBytes ⋆ bytes (w + 128#64) preData ⋆ bytes ds dbs)) mk at h1
      fperm h1
    have hj := bytes_append_join (a := w) (xs := bvHdrBytes hdr_k) (ys := preData)
      (by rw [bvHdrBytes_length]; omega) hmk'
    fperm hj
  have hm_kw_sub₁ := hjoin_kw hw_fit₁ hm_k1
  have hm_kw_sub₂ := hjoin_kw hw_fit₂ hm_k2
  have hkw_eq : zsKissatWorkScalEq kwork₁ kwork₂ := by
    have h128_1 : (bvHdrBytes hdr_k₁).length = 128 := bvHdrBytes_length hdr_k₁
    have h128_2 : (bvHdrBytes hdr_k₂).length = 128 := bvHdrBytes_length hdr_k₂
    refine ⟨by omega, fun off hge _ => ?_, fun off hge _ _ => ?_⟩
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        h128_1, h128_2]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        h128_1, h128_2]
  have hmk_kbuf : ∀ (w ds : BitVec 64),
      w ≠ 0#64 → w.toNat % 8 = 0 → w.toNat + workInit.length < 2 ^ 64 →
      ds = w + kcap → ds.toNat + dbs.length = w.toNat + workInit.length →
      ZSKissatBufsOk ds w dbs.length kwork₁.length := by
    intro w ds hw_ne hal_w hwf hds_w hde
    have hds_tn : ds.toNat = w.toNat + kcap.toNat := by
      rw [hds_w, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, hw_ne, hal_w, by omega, by omega, by rw [hkw1_len]; omega, fun i j hi hj heq => ?_⟩
    · intro h0; have := congrArg BitVec.toNat h0; change _ = 0 at this; omega
    · have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
      omega
  have hkb₁ := hmk_kbuf (ρ₁.base 1) dstart₁ hw_ne₁ hal₁ hw_fit₁ hdstart1_eq hd_end1
  have hkb₂ := hmk_kbuf (ρ₂.base 1) dstart₂ hw_ne₂ hal₂ hw_fit₂ hdstart2_eq hd_end2
  obtain ⟨fnPlan, hfnPlan, hnmPlan, hasPlan, hrsPlan⟩ := zs_kissatPlan_mem_solve_bytes
  obtain ⟨fK₁, fK₂, rK, mK₁', mK₂', hrK₁, hrK₂⟩ :=
    kissat_solve_bytes_plan_zs_reloc (by omega : kwork₁.length = kwork₂.length)
      hkb₁ hkb₂ hkw_eq fuel hfnPlan hnmPlan hasPlan hrsPlan
  have hnd := bvSolveBufUnit.modOk.nodup
  have hK_mem : fnPlan ∈ bvSolveBufUnit.mod.fns := zs_bvSolveBufMod_has_kissatPlan fnPlan hfnPlan
  have hK_sig : ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
      bvSolveBufUnit.mod.fns.map Fn.sig :=
    List.mem_map.mpr ⟨fnPlan, hK_mem, by rw [Fn.sig, hnmPlan, hasPlan, hrsPlan]⟩
  have hliftK : ∀ {fK : Nat} {ds w p : BitVec 64} {kwork : List UInt8}
      {m_dim_sub m_rest mK' : Mem 64},
      ((bytes ds dbs ⋆ bytes w kwork) ⋆ bytes p progBytes) (storeMem m_dim_sub i64 w 0#64) →
      interpFn (kissatModule.inlinePlan fullPlan) fK fnPlan
        (hasPlan ▸ (ds, BitVec.ofNat 64 dbs.length, w, BitVec.ofNat 64 kwork₁.length, fuel, ()))
        ((dbs.At ds).union (kwork.At w)) = .ok (hrsPlan ▸ (rK, ())) mK' →
      ∃ m_fin, ∀ mk, (Eq (storeMem m_dim_sub i64 w 0#64) ⋆ Eq m_rest) mk →
        interpModule bvSolveBufUnit.mod fK "kissat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64]
          ⟨ds, BitVec.ofNat 64 dbs.length, w, kcap, fuel, ()⟩ mk = .ok (rK, ()) m_fin := by
    intro fK ds w p kwork m_dim_sub m_rest mK' hsep hrK
    have hrun_buf := interpFn_mono_mod hnd zs_bvSolveBufMod_has_kissatPlan hrK
    obtain ⟨m_kw, m_p, hu_kw, hd_kw, hm_kw, _⟩ := sep_iff.mp hsep
    obtain ⟨m_d, m_w, hu_dw, _, hm_d, hm_w⟩ := sep_iff.mp hm_kw
    dsimp only [bytes] at hm_d hm_w; subst hm_d; subst hm_w; subst hu_dw
    have hF_inner : (Eq ((dbs.At ds).union (kwork.At w)) ⋆
        Eq m_p) (storeMem m_dim_sub i64 w 0#64) :=
      sep_iff.mpr ⟨_, m_p, hu_kw, hd_kw, rfl, rfl⟩
    obtain ⟨m_mid, hrun_mid, _⟩ := interpFn_frame_sep hF_inner hrun_buf
    refine ⟨m_mid.union m_rest, fun mk hFk => ?_⟩
    obtain ⟨_, _, hu_k, hd_k, rfl, rfl⟩ := sep_iff.mp hFk
    subst hu_k
    have hrun_full := (interpFn_frame hd_k hrun_mid).2
    have hkl : BitVec.ofNat 64 kwork₁.length = kcap := by
      rw [hkw1_len]; exact BitVec.eq_of_toNat_eq (by simp)
    rw [hkl] at hrun_full
    exact zs_interpModule_of_interpFn hnd hK_mem hnmPlan hasPlan hrsPlan hrun_full
  obtain ⟨m₁_fin, hrunK₁_mod⟩ := hliftK hm_kw_sub₁ hrK₁
  obtain ⟨m₂_fin, hrunK₂_mod⟩ := hliftK hm_kw_sub₂ hrK₂
  have haig₂ : AigInv hdr_ev₂ g' aw' ht' := { haig₁ with }
  obtain ⟨f₁, m₁', hr₁⟩ :=
    zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hp_ne₁ hw_ne₁ hal₁
      h128 hp_fit₁ hw_fit₁ hval hm_sub₁ hF₁
      (.coiPhase f_init₁ f_ev₁ m_init_sub₁ m_ev_sub₁ cfg₁ hdr_ev₁ g' ab so' aw' ht' lp'
        hinit₁ heval₁ hc1_wb hc1_av hok_ev₁ haig₁ haig₁.aig_len_eq hso_lt hne0 hne1 hm_ev₁
        (.kissatCall f_coi f_dim₁ fK₁ m_coi_sub₁ m_dim_sub₁ m₁_fin hdr_dim₁ _ dbs dstart₁ kcap
          hbd₁ hcoi₁ hdim₁ rfl rfl hdlen1 hm_dt1' hK_sig hrunK₁_mod))
  obtain ⟨f₂, m₂', hr₂⟩ :=
    zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hp_ne₂ hw_ne₂ hal₂
      h128 hp_fit₂ hw_fit₂ hval hm_sub₂ hF₂
      (.coiPhase f_init₂ f_ev₂ m_init_sub₂ m_ev_sub₂ cfg₂ hdr_ev₂ g' ab so' aw' ht' lp'
        hinit₂ heval₂ hc2_wb hc2_av hok_ev₂ haig₂ haig₂.aig_len_eq hso_lt hne0 hne1 hm_ev₂
        (.kissatCall f_coi f_dim₂ fK₂ m_coi_sub₂ m_dim_sub₂ m₂_fin hdr_dim₂ _ dbs dstart₂ kcap
          hbd₂ hcoi₂ hdim₂ rfl hkcap_eq2 hdlen2 hm_dt2' hK_sig hrunK₂_mod))
  exact ⟨f₁, f₂, rK, m₁', m₂', hr₁, hr₂⟩

private theorem zs_bv_solve_bytes_reloc_coi_dimacs
    {ρ₁ ρ₂ : Placement} (hvp_pre : ZSValidPair bvPreMarkZSCfg ρ₁ ρ₂)
    (hsz1 : ρ₁.size 1 = 128)
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2)
    (hp_ne₁ : ρ₁.base 0 ≠ 0#64) (hp_ne₂ : ρ₂.base 0 ≠ 0#64)
    (hw_ne₁ : ρ₁.base 1 ≠ 0#64) (hw_ne₂ : ρ₂.base 1 ≠ 0#64)
    (hal₁ : (ρ₁.base 1).toNat % 8 = 0) (hal₂ : (ρ₂.base 1).toNat % 8 = 0)
    {progBytes workInit : List UInt8} {fuel : BitVec 64}
    (h128 : 128 ≤ workInit.length) (hinit_len : workInit.length = 128 + ρ₁.size 2)
    (htot : progBytes.length + workInit.length ≤ qbe3MaxBytes)
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hp_fit₁ : (ρ₁.base 0).toNat + progBytes.length < 2 ^ 64)
    (hp_fit₂ : (ρ₂.base 0).toNat + progBytes.length < 2 ^ 64)
    (hw_fit₁ : (ρ₁.base 1).toNat + workInit.length < 2 ^ 64)
    (hw_fit₂ : (ρ₂.base 1).toNat + workInit.length < 2 ^ 64)
    (hfuel : fuel ≠ 0#64) (hval : ValidBVP1 progBytes)
    {m₁ m₂ m_sub₁ m_sub₂ m_rest₁ m_rest₂ : Mem 64}
    (hm_sub₁ : (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1) workInit) m_sub₁)
    (hm_sub₂ : (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1) workInit) m_sub₂)
    (hF₁ : (Eq m_sub₁ ⋆ Eq m_rest₁) m₁) (hF₂ : (Eq m_sub₂ ⋆ Eq m_rest₂) m₂)
    {f_init₁ f_init₂ f_ev₁ f_ev₂ : Nat}
    {m_init_sub₁ m_init_sub₂ m_ev_sub₁ m_ev_sub₂ : Mem 64}
    {cfg₁ : BVWorkspaceCfg} {hdr_ev₁ : BVHdrState} {g' : Aig}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    (hinit₁ : interpFn bbCoreModule f_init₁ (Driver.fns[5])
      ⟨ρ₁.base 1, ρ₁.base 1, BitVec.ofNat 64 workInit.length, ρ₁.base 0, ()⟩ m_sub₁ =
      .ok (true, ()) m_init_sub₁)
    (hinit₂ : interpFn bbCoreModule f_init₂ (Driver.fns[5])
      ⟨ρ₂.base 1, ρ₂.base 1, BitVec.ofNat 64 workInit.length, ρ₂.base 0, ()⟩ m_sub₂ =
      .ok (true, ()) m_init_sub₂)
    (heval₁ : interpFn bbCoreModule f_ev₁ bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m_init_sub₁ =
      .ok (true, ()) m_ev_sub₁)
    (heval₂ : interpFn bbCoreModule f_ev₂ bvEvalProgramFn ⟨ρ₂.base 1, ()⟩ m_init_sub₂ =
      .ok (true, ()) m_ev_sub₂)
    (hm_ev_rel : ZSMemRel bvPreMarkZSCfg ρ₁ ρ₂ m_ev_sub₁ m_ev_sub₂)
    (hc1_wb : cfg₁.work_base = ρ₁.base 1) (hc1_av : cfg₁.avail = workInit.length)
    (hok_ev₁ : BVWorkspaceOkGen false cfg₁ hdr_ev₁ ab so' aw' ht' lp')
    (hok_ev₂ : BVWorkspaceOkGen false (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
      (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ab so' aw' ht' lp')
    (haig₁ : AigInv hdr_ev₁ g' aw' ht')
    (haig₂ : AigInv (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
      g' aw' ht')
    (hso_lt : hdr_ev₁.root_node.toNat < so'.length)
    (hne0 : so'.getD hdr_ev₁.root_node.toNat 0#32 ≠ 0#32)
    (hne1 : so'.getD hdr_ev₁.root_node.toNat 0#32 ≠ 1#32)
    (hroot_lt : ((so'.getD hdr_ev₁.root_node.toNat 0#32) >>> 1).toNat < hdr_ev₁.aig_len.toNat)
    (hm_ev₁ : (bytes (ρ₁.base 0) progBytes ⋆
      bvBlastMemAt (ρ₁.base 1) cfg₁ hdr_ev₁ ab so' aw' ht' lp') m_ev_sub₁)
    (hm_ev₂ : (bytes (ρ₂.base 0) progBytes ⋆
      bvBlastMemAt (ρ₂.base 1) (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
        (relocateBVHdr hdr_ev₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
        ab so' aw' ht' lp') m_ev_sub₂) :
    ∃ (f₁ f₂ : Nat) (rOut : BitVec 64) (m₁' m₂' : Mem 64),
      interpFn bvSolveBufUnit.mod f₁ bvSolveBytesFn
        ⟨ρ₁.base 0, BitVec.ofNat 64 progBytes.length, ρ₁.base 1,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₁ = .ok (rOut, ()) m₁' ∧
      interpFn bvSolveBufUnit.mod f₂ bvSolveBytesFn
        ⟨ρ₂.base 0, BitVec.ofNat 64 progBytes.length, ρ₂.base 1,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₂ = .ok (rOut, ()) m₂' := by
  let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
  let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
  let hdr_ev₂ := relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂
  have hd21 := zs_bv64_delta2_eq_delta1 hwb1 hwb2
  have hc2_wb : cfg₂.work_base = ρ₂.base 1 := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg, δ₂]; rw [hc1_wb, hd21, Placement.base_add_delta]
  have hc2_av : cfg₂.avail = workInit.length := hc1_av
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp_pre.sameSize 2 (by decide)).symm
  have hfit1_2 := hvp_pre.valid₁.fits 2 (by decide)
  have hfit2_2 := hvp_pre.valid₂.fits 2 (by decide)
  obtain ⟨_, _, haig1_nat, _, _, _, hwe1_nat⟩ :=
    bv_marksPtr_bounds hok_ev₁ haig₁ haig₁.aig_len_eq (hc1_wb ▸ hc1_av ▸ hw_fit₁)
  obtain ⟨_, _, haig2_nat, _, _, _, hwe2_nat⟩ :=
    bv_marksPtr_bounds hok_ev₂ haig₂ haig₂.aig_len_eq (hc2_wb ▸ hc2_av ▸ hw_fit₂)
  have hwb1_nat : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 128 := by
    rw [← hwb1, BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hwb2_nat : (ρ₂.base 2).toNat = (ρ₂.base 1).toNat + 128 := by
    rw [← hwb2, BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have haig1_ptr : cfg₁.aig_ptr.toNat = (ρ₁.base 2).toNat + cfg₁.atom_bytes + cfg₁.slice_bytes := by
    rw [haig1_nat, hc1_wb, hwb1_nat]
  have hwe1_end : hdr_ev₁.work_end.toNat = (ρ₁.base 2).toNat + ρ₁.size 2 := by
    rw [hwe1_nat, hc1_wb, hc1_av, hinit_len, hwb1_nat, Nat.add_assoc]
  have hoom_iff : (hdr_ev₁.work_end.toNat < cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat ∨
      hdr_ev₁.work_end.toNat - (cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat) <
        hdr_ev₁.aig_len.toNat) ↔
      (hdr_ev₂.work_end.toNat < cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat ∨
      hdr_ev₂.work_end.toNat - (cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat) <
        hdr_ev₂.aig_len.toNat) := by
    dsimp only [cfg₂, hdr_ev₂, relocateBVWorkspaceCfg, relocateBVHdr] at *
    rw [hwe1_nat, haig1_nat, hwe2_nat, haig2_nat, hc1_av]; omega
  have hnd := bvSolveBufUnit.modOk.nodup
  by_cases hoom : hdr_ev₁.work_end.toNat < cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat ∨
      hdr_ev₁.work_end.toNat - (cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat) <
        hdr_ev₁.aig_len.toNat
  · have hoom₂ := hoom_iff.mp hoom
    obtain ⟨f₁, m₁', hr₁⟩ :=
      zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hp_ne₁ hw_ne₁ hal₁
        h128 hp_fit₁ hw_fit₁ hval hm_sub₁ hF₁
        (.coiPhase f_init₁ f_ev₁ m_init_sub₁ m_ev_sub₁ cfg₁ hdr_ev₁ g' ab so' aw' ht' lp'
          hinit₁ heval₁ hc1_wb hc1_av hok_ev₁ haig₁ haig₁.aig_len_eq hso_lt hne0 hne1 hm_ev₁
          (.oom hoom rfl))
    obtain ⟨f₂, m₂', hr₂⟩ :=
      zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hp_ne₂ hw_ne₂ hal₂
        h128 hp_fit₂ hw_fit₂ hval hm_sub₂ hF₂
        (.coiPhase f_init₂ f_ev₂ m_init_sub₂ m_ev_sub₂ cfg₂ hdr_ev₂ g' ab so' aw' ht' lp'
          hinit₂ heval₂ hc2_wb hc2_av hok_ev₂ haig₂ haig₂.aig_len_eq hso_lt hne0 hne1 hm_ev₂
          (.oom hoom₂ rfl))
    exact ⟨f₁, f₂, 0#64, m₁', m₂', hr₁, hr₂⟩
  · have hbd₁ : cfg₁.aig_ptr.toNat + 8 * hdr_ev₁.aig_len.toNat + hdr_ev₁.aig_len.toNat ≤
        hdr_ev₁.work_end.toNat := by omega
    have hbd₂ : cfg₂.aig_ptr.toNat + 8 * hdr_ev₂.aig_len.toNat + hdr_ev₂.aig_len.toNat ≤
        hdr_ev₂.work_end.toNat := by omega
    let marksPtr₁ := cfg₁.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev₁.aig_len.toNat)
    let marksPtr₂ := marksPtr₁ + δ₂
    let oM := cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * hdr_ev₁.aig_len.toNat
    have hoM_le : oM ≤ ρ₁.size 2 := by omega
    have hmptr₁_off : marksPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oM := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [marksPtr₁, oM]
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 * hdr_ev₁.aig_len.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cfg₁.atom_bytes + cfg₁.slice_bytes +
          8 * hdr_ev₁.aig_len.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), haig1_nat, hc1_wb, hwb1_nat]
      omega
    have hmptr₂_off : marksPtr₂ = ρ₂.base 2 + BitVec.ofNat 64 oM := by
      dsimp only [marksPtr₂, δ₂]; unfold Placement.delta
      rw [hmptr₁_off, BitVec.add_comm (ρ₁.base 2), BitVec.add_assoc,
        BitVec.add_comm (ρ₁.base 2), BitVec.sub_add_cancel, BitVec.add_comm]
    have hm_ev1_hdr : (bvHdrMem (ρ₁.base 1) hdr_ev₁ ⋆
        (bytes (ρ₁.base 0) progBytes ⋆
         array (t := i32) (cfg₁.work_base + 128) ab ⋆
         region (cfg₁.work_base + BitVec.ofNat 64 (128 + 4 * cfg₁.n_vars))
           (cfg₁.atom_bytes - 4 * cfg₁.n_vars) ⋆
         array (t := i32) (cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes)) so' ⋆
         region (cfg₁.work_base +
           BitVec.ofNat 64 (128 + cfg₁.atom_bytes + 4 * cfg₁.n_nodes))
           (cfg₁.slice_bytes - 4 * cfg₁.n_nodes) ⋆
         array64 cfg₁.aig_ptr aw' ⋆ array (t := i32) cfg₁.ht_ptr ht' ⋆
         array (t := i32) cfg₁.lits_ptr lp' ⋆
         region (cfg₁.lits_ptr + BitVec.ofNat 64 (4 * cfg₁.lits_cap))
           (cfg₁.lits_bytes - 4 * cfg₁.lits_cap))) m_ev_sub₁ := by
      unfold bvBlastMemAt at hm_ev₁; fperm hm_ev₁
    have hm_ev2_hdr : (bvHdrMem (ρ₂.base 1) hdr_ev₂ ⋆
        (bytes (ρ₂.base 0) progBytes ⋆
         array (t := i32) (cfg₂.work_base + 128) ab ⋆
         region (cfg₂.work_base + BitVec.ofNat 64 (128 + 4 * cfg₂.n_vars))
           (cfg₂.atom_bytes - 4 * cfg₂.n_vars) ⋆
         array (t := i32) (cfg₂.work_base + BitVec.ofNat 64 (128 + cfg₂.atom_bytes)) so' ⋆
         region (cfg₂.work_base +
           BitVec.ofNat 64 (128 + cfg₂.atom_bytes + 4 * cfg₂.n_nodes))
           (cfg₂.slice_bytes - 4 * cfg₂.n_nodes) ⋆
         array64 cfg₂.aig_ptr aw' ⋆ array (t := i32) cfg₂.ht_ptr ht' ⋆
         array (t := i32) cfg₂.lits_ptr lp' ⋆
         region (cfg₂.lits_ptr + BitVec.ofNat 64 (4 * cfg₂.lits_cap))
           (cfg₂.lits_bytes - 4 * cfg₂.lits_cap))) m_ev_sub₂ := by
      unfold bvBlastMemAt at hm_ev₂; fperm hm_ev₂
    obtain ⟨hs1_mp, hm_mp_sub₁⟩ := store_hdr_marks_ptr marksPtr₁ hm_ev1_hdr
    obtain ⟨hs2_mp, _⟩ := store_hdr_marks_ptr marksPtr₂ hm_ev2_hdr
    have hm_mp_rel : ZSMemRel bvPostMarkZSCfg ρ₁ ρ₂
        (storeMem m_ev_sub₁ i64 (ρ₁.base 1 + 64#64) marksPtr₁)
        (storeMem m_ev_sub₂ i64 (ρ₂.base 1 + 64#64) marksPtr₂) := by
      rw [hmptr₁_off, hmptr₂_off]
      exact zs_bv_upgrade_marksPtr hvp_pre hsz1 hm_ev_rel hoM_le hs1_mp hs2_mp
    let m_mp_sub₁ := storeMem m_ev_sub₁ i64 (ρ₁.base 1 + 64#64) marksPtr₁
    let m_mp_sub₂ := storeMem m_ev_sub₂ i64 (ρ₂.base 1 + 64#64) marksPtr₂
    let hdr_mp₁ : BVHdrState := { hdr_ev₁ with marks_ptr := marksPtr₁ }
    have hm_mp₁_b : (bytes (ρ₁.base 0) progBytes ⋆
        bvBlastMemAt (ρ₁.base 1) cfg₁ hdr_mp₁ ab so' aw' ht' lp') m_mp_sub₁ := by
      dsimp only [m_mp_sub₁, hdr_mp₁]; unfold bvBlastMemAt; fperm hm_mp_sub₁
    obtain ⟨m_p1, m_b1, hu1, hd1, hm_p1, hm_b1⟩ := sep_iff.mp hm_mp₁_b
    have hok_mp₁ : BVWorkspaceOkGen false cfg₁ hdr_mp₁ ab so' aw' ht' lp' := { hok_ev₁ with }
    have haig_le_cap : hdr_ev₁.aig_len.toNat ≤ cfg₁.aig_cap := by
      rw [← hok_ev₁.aig_len_eq, haig₁.aig_len_eq]; exact haig₁.aig_len_le_cap
    obtain ⟨marks0, hms_l, hm_coi0_b⟩ := bvBlastMemAt_to_coiMemDataAt hc1_wb
      (by rw [hc1_av, hinit_len]) hwb1 (by omega) hok_mp₁ haig_le_cap (by omega) hm_b1
    have hm_coi0 : (bytes (ρ₁.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) cfg₁.aig_ptr marksPtr₁ (ρ₁.size 2) hdr_mp₁
          (aw'.take hdr_ev₁.aig_len.toNat) marks0) m_mp_sub₁ :=
      sep_iff.mpr ⟨m_p1, m_b1, hu1, hd1, hm_p1, hm_coi0_b⟩
    have hvp_post : ZSValidPair bvPostMarkZSCfg ρ₁ ρ₂ :=
      ⟨⟨hvp_pre.valid₁.nonnull,
          (fun r hr hal => by
            have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
            rcases hr3 with rfl | rfl | rfl
            · cases hal
            · exact hvp_pre.valid₁.aligned 1 (by decide) rfl
            · exact hvp_pre.valid₁.aligned 2 (by decide) rfl),
          (fun r hr sd hsd => by
            have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
            rcases hr3 with rfl | rfl | rfl
            · cases hsd
            · cases hsd; change 128 ≤ ρ₁.size 1
              exact hvp_pre.valid₁.structSize 1 (by decide) _ rfl
            · cases hsd),
          hvp_pre.valid₁.fits, hvp_pre.valid₁.totalSize, hvp_pre.valid₁.disjoint⟩,
       ⟨hvp_pre.valid₂.nonnull,
          (fun r hr hal => by
            have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
            rcases hr3 with rfl | rfl | rfl
            · cases hal
            · exact hvp_pre.valid₂.aligned 1 (by decide) rfl
            · exact hvp_pre.valid₂.aligned 2 (by decide) rfl),
          (fun r hr sd hsd => by
            have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
            rcases hr3 with rfl | rfl | rfl
            · cases hsd
            · cases hsd; change 128 ≤ ρ₂.size 1
              exact hvp_pre.valid₂.structSize 1 (by decide) _ rfl
            · cases hsd),
          hvp_pre.valid₂.fits, hvp_pre.valid₂.totalSize, hvp_pre.valid₂.disjoint⟩,
       fun r hr => hvp_pre.sameSize r hr⟩
    have hmptr₁_ne : marksPtr₁ ≠ 0#64 := by
      intro h0; rw [hmptr₁_off] at h0
      have hn := congrArg BitVec.toNat h0
      rw [hvp_post.valid₁.add_ofNat_toNat (by decide) hoM_le] at hn
      have hnn := hvp_post.valid₁.nonnull 2 (by decide)
      have hpos : 0 < (ρ₁.base 2).toNat := Nat.pos_of_ne_zero fun hz =>
        hnn (BitVec.eq_of_toNat_eq hz)
      change _ = 0 at hn; omega
    have haig_w := aigWordsMatch_take_local haig₁.words_match haig₁.aig_len_eq
      (haig₁.aig_len_eq ▸ haig₁.aig_len_le_cap)
    have haig_l : (aw'.take hdr_ev₁.aig_len.toNat).length = hdr_mp₁.aig_len.toNat := by
      rw [List.length_take, hok_ev₁.aig_len_eq]; exact Nat.min_eq_left haig_le_cap
    have hcoi_mp2 : marksPtr₁ = cfg₁.aig_ptr +
        BitVec.ofNat 64 (8 * (aw'.take hdr_ev₁.aig_len.toNat).length) := by rw [haig_l]
    obtain ⟨f_coi, m_coi_sub₁, m_coi_sub₂, marks1, hcoi₁, hcoi₂, hm_coi_rel, hm1_len, _,
        hm_coi₁, _⟩ :=
      zs_bv_coi_mark_reloc hvp_post hsz1 (hdr₁ := hdr_mp₁) (m₁ := m_mp_sub₁) (m₂ := m_mp_sub₂)
        hm_mp_rel hp_len (by rw [haig1_ptr]; omega) hcoi_mp2
        (by dsimp only [hdr_mp₁] at haig_l hms_l; rw [haig_l, hms_l, haig1_ptr]; omega)
        (show hdr_mp₁.aig_ptr = cfg₁.aig_ptr from hok_ev₁.hdr_aig) rfl
        haig₁.wf (show hdr_mp₁.num_atoms.toNat = g'.A from haig₁.num_atoms_eq)
        (show hdr_mp₁.aig_len.toNat = g'.A + 1 + g'.nodes.size from haig₁.aig_len_eq)
        (Nat.lt_of_le_of_lt haig_le_cap (hok_ev₁.aig_len_eq ▸ haig₁.aig_cap_lt))
        haig_w haig_l hms_l hmptr₁_ne hm_coi0
    have hwe₁_post : hdr_mp₁.work_end = ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2) := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [hdr_mp₁]
      rw [hvp_post.valid₁.add_ofNat_toNat (by decide) (le_refl _), hwe1_end]
    obtain ⟨f_dim₁, f_dim₂, ret_dim, m_dim_sub₁, m_dim_sub₂, hdr_dim₁, hdim₁, hdim₂,
        ht_dim, hf_dim⟩ :=
      zs_bv_dimacs_write_reloc hvp_post hsz1 hm_coi_rel (hdr₁ := hdr_mp₁) hne0 hp_len hwe₁_post
        (show hdr_mp₁.aig_ptr = cfg₁.aig_ptr from hok_ev₁.hdr_aig) rfl
        (by rw [haig1_ptr]; omega) hcoi_mp2
        (by dsimp only [hdr_mp₁] at haig_l hm1_len; rw [haig_l, hm1_len, haig1_ptr]; omega)
        haig₁.wf (show hdr_mp₁.num_atoms.toNat = g'.A from haig₁.num_atoms_eq)
        (show hdr_mp₁.aig_len.toNat = g'.A + 1 + g'.nodes.size from haig₁.aig_len_eq)
        (Nat.lt_of_le_of_lt haig_le_cap (hok_ev₁.aig_len_eq ▸ haig₁.aig_cap_lt))
        haig_w haig_l hm1_len hroot_lt hmptr₁_ne hm_coi₁
    have hm_mp₂_eq : m_mp_sub₂ = storeMem m_ev_sub₂ i64 (ρ₂.base 1 + 64#64)
        (cfg₂.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev₂.aig_len.toNat)) := by
      dsimp only [m_mp_sub₂, marksPtr₂, marksPtr₁, cfg₂, relocateBVWorkspaceCfg, hdr_ev₂,
        relocateBVHdr, δ₂]
      rw [Bitblast.DetReloc.bv64_add_right_comm]
    cases ret_dim with
    | false =>
      obtain ⟨hm_df₁, hm_df₂⟩ := hf_dim rfl
      have hm_df₁' : (bvHdrMem (ρ₁.base 1) hdr_dim₁ ⋆
          (bytes (ρ₁.base 0) progBytes ⋆ region (ρ₁.base 2) (ρ₁.size 2))) m_dim_sub₁ := by
        fperm hm_df₁
      have hm_df₂' : (bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr_dim₁ δ₀ δ₁ δ₂) ⋆
          (bytes (ρ₂.base 0) progBytes ⋆ region (ρ₂.base 2) (ρ₂.size 2))) m_dim_sub₂ := by
        fperm hm_df₂
      obtain ⟨f₁, m₁', hr₁⟩ :=
        zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hp_ne₁ hw_ne₁ hal₁
          h128 hp_fit₁ hw_fit₁ hval hm_sub₁ hF₁
          (.coiPhase f_init₁ f_ev₁ m_init_sub₁ m_ev_sub₁ cfg₁ hdr_ev₁ g' ab so' aw' ht' lp'
            hinit₁ heval₁ hc1_wb hc1_av hok_ev₁ haig₁ haig₁.aig_len_eq hso_lt hne0 hne1 hm_ev₁
            (.dimacsFail f_coi f_dim₁ m_coi_sub₁ m_dim_sub₁ hdr_dim₁ _ hbd₁ hcoi₁ hdim₁
              hm_df₁' rfl))
      obtain ⟨f₂, m₂', hr₂⟩ :=
        zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hp_ne₂ hw_ne₂ hal₂
          h128 hp_fit₂ hw_fit₂ hval hm_sub₂ hF₂
          (.coiPhase f_init₂ f_ev₂ m_init_sub₂ m_ev_sub₂ cfg₂ hdr_ev₂ g' ab so' aw' ht' lp'
            hinit₂ heval₂ hc2_wb hc2_av hok_ev₂ haig₂ haig₂.aig_len_eq hso_lt hne0 hne1 hm_ev₂
            (.dimacsFail f_coi f_dim₂ m_coi_sub₂ m_dim_sub₂ (relocateBVHdr hdr_dim₁ δ₀ δ₁ δ₂) _
              hbd₂ (hm_mp₂_eq ▸ hcoi₂) hdim₂ hm_df₂' rfl))
      exact ⟨f₁, f₂, 0#64, m₁', m₂', hr₁, hr₂⟩
    | true =>
      obtain ⟨preData, _, hds1, hds2, hdlen1, hdlen2, hdge1, hdge2, hpre1, hpre2,
          hm_dt1, hm_dt2⟩ := ht_dim rfl
      exact zs_bv_solve_bytes_reloc_dimacs_true hvp_pre hwb1 hwb2 hp_ne₁ hp_ne₂ hw_ne₁ hw_ne₂
        hal₁ hal₂ h128 hinit_len htot hp_fit₁ hp_fit₂ hw_fit₁ hw_fit₂ hfuel hval hm_sub₁ hm_sub₂
        hF₁ hF₂ hinit₁ hinit₂ heval₁ heval₂ hc1_wb hc1_av hok_ev₁ hok_ev₂ haig₁
        hso_lt hne0 hne1 hm_ev₁ hm_ev₂ hbd₁ hbd₂ hcoi₁ (hm_mp₂_eq ▸ hcoi₂)
        hdim₁ hdim₂ hds1 hds2 hdlen1 hdlen2 hdge1 hdge2 hpre1 hpre2 hm_dt1 hm_dt2

public section

/-- **End-to-End Zero-Slack 8B-Aligned Relocation for `bv_solve_bytes` on `bvSolveBufUnit.mod`:**
For ANY two valid zero-slack 8B-aligned buffer pairs `(progPtr₁, workPtr₁)` and
`(progPtr₂, workPtr₂)` (with arbitrary frames `R₁, R₂`), `bv_solve_bytes` terminates on both
placements with the IDENTICAL return code `rOut`. -/
theorem zs_bv_solve_bytes_reloc
    {progPtr₁ progPtr₂ workPtr₁ workPtr₂ fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hb₁ : ZSKissatBufsOk progPtr₁ workPtr₁ progBytes.length workInit.length)
    (hb₂ : ZSKissatBufsOk progPtr₂ workPtr₂ progBytes.length workInit.length)
    (hm₁ : (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workInit ⋆ R₁) m₁)
    (hm₂ : (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workInit ⋆ R₂) m₂) :
    ∃ (f₁ f₂ : Nat) (rOut : BitVec 64) (m₁' m₂' : Mem 64),
      interpFn bvSolveBufUnit.mod f₁ bvSolveBytesFn
        ⟨progPtr₁, BitVec.ofNat 64 progBytes.length, workPtr₁,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₁ = .ok (rOut, ()) m₁' ∧
      interpFn bvSolveBufUnit.mod f₂ bvSolveBytesFn
        ⟨progPtr₂, BitVec.ofNat 64 progBytes.length, workPtr₂,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m₂ = .ok (rOut, ()) m₂' := by
  have hnd := bvSolveBufUnit.modOk.nodup
  by_cases hlt128 : workInit.length < 128
  · obtain ⟨f₁, m₁', hr₁⟩ := zs_bv_solve_bytes_lt128 (M := bvSolveBufUnit.mod)
      (progPtr := progPtr₁) (progLen := progBytes.length) (fuel := fuel) (m := m₁)
      hb₁.work_al8 hlt128
    obtain ⟨f₂, m₂', hr₂⟩ := zs_bv_solve_bytes_lt128 (M := bvSolveBufUnit.mod)
      (progPtr := progPtr₂) (progLen := progBytes.length) (fuel := fuel) (m := m₂)
      hb₂.work_al8 hlt128
    exact ⟨f₁, f₂, 0#64, m₁', m₂', hr₁, hr₂⟩
  · have h128 : 128 ≤ workInit.length := by omega
    by_cases hfail : fuel = 0#64 ∨ ¬ ValidBVP1 progBytes ∨
        (ValidBVP1 progBytes ∧ ¬ bvInitFitsCond progBytes workInit.length)
    · obtain ⟨f₁, m₁', hr₁⟩ := zs_bv_solve_bytes_exec_early hnd zs_bvSolveBufMod_has_bbCore
        hb₁.in_ne0 hb₁.work_ne0 hb₁.work_al8 h128 hb₁.in_fit hb₁.work_fit hm₁ hfail
      obtain ⟨f₂, m₂', hr₂⟩ := zs_bv_solve_bytes_exec_early hnd zs_bvSolveBufMod_has_bbCore
        hb₂.in_ne0 hb₂.work_ne0 hb₂.work_al8 h128 hb₂.in_fit hb₂.work_fit hm₂ hfail
      exact ⟨f₁, f₂, 0#64, m₁', m₂', hr₁, hr₂⟩
    · have hfuel : fuel ≠ 0#64 := fun h => hfail (Or.inl h)
      have hval : ValidBVP1 progBytes := Classical.byContradiction fun hn =>
        hfail (Or.inr (Or.inl hn))
      have hinit_ok : bvInitFitsCond progBytes workInit.length :=
        Classical.byContradiction fun hn => hfail (Or.inr (Or.inr ⟨hval, hn⟩))
      obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hval
      have hm1_re : ((bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workInit) ⋆ R₁) m₁ := by fperm hm₁
      have hm2_re : ((bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workInit) ⋆ R₂) m₂ := by fperm hm₂
      obtain ⟨m_sub₁, m_rest₁, hF₁, hm_sub₁, _⟩ := sep_split_sub hm1_re
      obtain ⟨m_sub₂, m_rest₂, hF₂, hm_sub₂, _⟩ := sep_split_sub hm2_re
      let ρ₁ := mkBvPlacement progPtr₁ workPtr₁ progBytes.length workInit.length
      let ρ₂ := mkBvPlacement progPtr₂ workPtr₂ progBytes.length workInit.length
      have hV₁ : ZSValidPlacement bvPreMarkZSCfg ρ₁ := zsBvValidPlacement hb₁ h128
      have hV₂ : ZSValidPlacement bvPreMarkZSCfg ρ₂ := zsBvValidPlacement hb₂ h128
      have hvp_pre : ZSValidPair bvPreMarkZSCfg ρ₁ ρ₂ := ⟨hV₁, hV₂, fun r hr => by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
        rcases hr3 with rfl | rfl | rfl <;> rfl⟩
      have hinit_len : workInit.length = 128 + ρ₁.size 2 := by
        change workInit.length = 128 + (workInit.length - 128); omega
      obtain ⟨f_i₁, f_i₂, ret_i, m_i₁, m_i₂, hi₁, hi₂, hiff_i, _, hok_i⟩ :=
        zs_bv_init_workspace_reloc hvp_pre rfl rfl rfl rfl hinit_len hp hm_sub₁ hm_sub₂
      have hret_it : ret_i = true := hiff_i.mpr hinit_ok
      subst hret_it
      obtain ⟨hm_i_rel, cfg₁, hdr₁, ab, so, aw, ht, lp, hc1_wb, hc1_av, hoom₁, hc2_wb, hc2_av,
          _, hinv₁, _, hm_i₁, _⟩ := hok_i rfl
      let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
      let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
      obtain ⟨f_ev, ret_ev, m_ev₁, m_ev₂, hev₁, hev₂, hm_ev_rel, hdr_ev₁, g', so', aw', ht', lp',
          hok_ev₁, hok_ev₂, haig₁, haig₂, _, _, hret_ev_t, hm_ev₁, hm_ev₂⟩ :=
        zs_bv_eval_program_reloc hvp_pre rfl hm_i_rel (le_refl _)
          (by rw [hc1_wb]; rfl) (by rw [hc1_av]; exact h128)
          (by change cfg₁.avail - 128 ≤ workInit.length - 128; omega)
          hoom₁ hinv₁ hm_i₁
      cases ret_ev with
      | false =>
        obtain ⟨f₁, m₁', hr₁⟩ :=
          zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hb₁.in_ne0
            hb₁.work_ne0 hb₁.work_al8 h128 hb₁.in_fit hb₁.work_fit hval hm_sub₁ hF₁
            (.evalFail f_i₁ f_ev m_i₁ m_ev₁ cfg₁ hdr_ev₁ ab so' aw' ht' lp' hi₁ hev₁ hm_ev₁ rfl)
        obtain ⟨f₂, m₂', hr₂⟩ :=
          zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hb₂.in_ne0
            hb₂.work_ne0 hb₂.work_al8 h128 hb₂.in_fit hb₂.work_fit hval hm_sub₂ hF₂
            (.evalFail f_i₂ f_ev m_i₂ m_ev₂ cfg₂ (relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂)
              ab so' aw' ht' lp' hi₂ hev₂ hm_ev₂ rfl)
        exact ⟨f₁, f₂, 0#64, m₁', m₂', hr₁, hr₂⟩
      | true =>
        obtain ⟨hoom_ev₁, _, hinv_ev₁, _⟩ := hret_ev_t rfl
        have hso_lt : hdr_ev₁.root_node.toNat < so'.length := by
          rw [hok_ev₁.so_len, hinv_ev₁.nn_eq, hinv_ev₁.root_eq]; exact hval.root_lt
        have hnd_root := hinv_ev₁.prefix_ok hoom_ev₁ hdr_ev₁.root_node.toNat
          (by rw [hinv_ev₁.nn_eq, hinv_ev₁.root_eq]; exact hval.root_lt)
        dsimp only [NodeDenotes] at hnd_root
        rw [hinv_ev₁.root_eq, hp.root_get] at hnd_root
        have hroot_lt : ((so'.getD hdr_ev₁.root_node.toNat 0#32) >>> 1).toNat <
            hdr_ev₁.aig_len.toNat := by
          rw [haig₁.aig_len_eq, hinv_ev₁.root_eq]; exact hnd_root.1
        let rootLit := so'.getD hdr_ev₁.root_node.toNat 0#32
        by_cases h0 : rootLit = 0#32
        · obtain ⟨f₁, m₁', hr₁⟩ :=
            zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hb₁.in_ne0
              hb₁.work_ne0 hb₁.work_al8 h128 hb₁.in_fit hb₁.work_fit hval hm_sub₁ hF₁
              (.trivialUnsat f_i₁ f_ev m_i₁ m_ev₁ cfg₁ hdr_ev₁ ab so' aw' ht' lp'
                hi₁ hev₁ hc1_wb hok_ev₁ hso_lt h0 hm_ev₁ rfl)
          obtain ⟨f₂, m₂', hr₂⟩ :=
            zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hb₂.in_ne0
              hb₂.work_ne0 hb₂.work_al8 h128 hb₂.in_fit hb₂.work_fit hval hm_sub₂ hF₂
              (.trivialUnsat f_i₂ f_ev m_i₂ m_ev₂ cfg₂ (relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂)
                ab so' aw' ht' lp' hi₂ hev₂ hc2_wb hok_ev₂ hso_lt h0 hm_ev₂ rfl)
          exact ⟨f₁, f₂, 20#64, m₁', m₂', hr₁, hr₂⟩
        · by_cases h1 : rootLit = 1#32
          · obtain ⟨f₁, m₁', hr₁⟩ :=
              zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hb₁.in_ne0
                hb₁.work_ne0 hb₁.work_al8 h128 hb₁.in_fit hb₁.work_fit hval hm_sub₁ hF₁
                (.trivialSat f_i₁ f_ev m_i₁ m_ev₁ cfg₁ hdr_ev₁ ab so' aw' ht' lp'
                  hi₁ hev₁ hc1_wb hok_ev₁ hso_lt h1 hm_ev₁ rfl)
            obtain ⟨f₂, m₂', hr₂⟩ :=
              zs_bv_solve_bytes_exec_post_init hnd zs_bvSolveBufMod_has_bbCore hfuel hb₂.in_ne0
                hb₂.work_ne0 hb₂.work_al8 h128 hb₂.in_fit hb₂.work_fit hval hm_sub₂ hF₂
                (.trivialSat f_i₂ f_ev m_i₂ m_ev₂ cfg₂ (relocateBVHdr hdr_ev₁ δ₀ δ₁ δ₂)
                  ab so' aw' ht' lp' hi₂ hev₂ hc2_wb hok_ev₂ hso_lt h1 hm_ev₂ rfl)
            exact ⟨f₁, f₂, 10#64, m₁', m₂', hr₁, hr₂⟩
          · exact zs_bv_solve_bytes_reloc_coi_dimacs hvp_pre rfl rfl rfl
              hb₁.in_ne0 hb₂.in_ne0 hb₁.work_ne0 hb₂.work_ne0 hb₁.work_al8 hb₂.work_al8
              h128 hinit_len hb₁.total_le (le_refl _) hb₁.in_fit hb₂.in_fit hb₁.work_fit
              hb₂.work_fit hfuel hval hm_sub₁ hm_sub₂ hF₁ hF₂ hi₁ hi₂ hev₁ hev₂ hm_ev_rel
              hc1_wb hc1_av hok_ev₁ hok_ev₂ haig₁ haig₂ hso_lt h0 h1 hroot_lt hm_ev₁ hm_ev₂

end

/-! ## 3. Wrapper Lift Through `bv_solve_bytes_buf` → Binary #1 Universal Theorem -/

private theorem zs_wp_call_buf {Γ : Env} {nm : Sym} {as bs : List Ty}
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont [i64]} {hint : InlineHint}
    {Q : Post [i64]} {X : XPost} {m : Mem 64} :
    wp Γ Q X (.call nm args k hint) m ↔
      ∃ Q' X', Γ nm as bs (vals args) m Q' X' ∧
        (∀ r m', Q' r m' → wp Γ Q X (k r) m') ∧
        (∀ s as' xs m', X' s as' xs m' → X s as' xs m') := Iff.rfl

private theorem zs_bvSolveBuf_exec_run {p0 p1 p2 : BitVec 64} {b0 b1 : ByteArray}
    {workCap : Nat} {m : Mem 64} {rOut : BitVec 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hm : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray workCap).data.toList) m)
    (hcall : ∀ (fuel : BitVec 64), 8 ≤ b1.size →
      loadVal m i64 p1 = some fuel →
      ∃ f_in m', interpFn bvSolveBufUnit.mod f_in bvSolveBytesFn
        ⟨p0, BitVec.ofNat 64 b0.size, p2, BitVec.ofNat 64 workCap, fuel, ()⟩ m =
        .ok (rOut, ()) m')
    (hlt8 : b1.size < 8 → rOut = 0#64) :
    ∃ f m', interpFn bvSolveBufUnit.mod f bvSolveBufFn
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) m = .ok (rOut, ()) m' := by
  have hnd := bvSolveBufUnit.modOk.nodup
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  have hwp : Func.wp (runEnv bvSolveBufUnit.mod) bvSolveBufFn.body
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) m
      (fun r _ => r = (rOut, ())) (fun _ _ _ _ => False) := by
    simp only [Func.wp, bvSolveBufFn, wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
      Arg.val_var, Arg.val_imm, evalBits_ult_eq, liftCmp, cast_eq]
    have hlt_iff : BitVec.ult (BitVec.ofNat 64 b1.size) 8 = true ↔ b1.size < 8 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
        show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega : b1.size < 2 ^ 64)]
    refine ⟨fun h => by simp [hlt8 (hlt_iff.mp h)], fun h => ?_⟩
    have h8 : 8 ≤ b1.size := Nat.le_of_not_lt fun hlt => by rw [hlt_iff.mpr hlt] at h; cases h
    have hmCfg : (bytes p1 b1.data.toList ⋆ (bytes p0 b0.data.toList ⋆
        bytes p2 (zeroByteArray workCap).data.toList)) m := by fperm hm
    have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
    have hload := loadVal_bytes_u64 (off := 0) (by omega) (by omega) hmCfg
    rw [BitVec.add_zero] at hload
    generalize hfuel_v : (BitVec.ofNat 64 b1.data.toList[0].toNat |||
      BitVec.ofNat 64 b1.data.toList[0 + 1].toNat <<< 8 |||
      BitVec.ofNat 64 b1.data.toList[0 + 2].toNat <<< 16 |||
      BitVec.ofNat 64 b1.data.toList[0 + 3].toNat <<< 24 |||
      BitVec.ofNat 64 b1.data.toList[0 + 4].toNat <<< 32 |||
      BitVec.ofNat 64 b1.data.toList[0 + 5].toNat <<< 40 |||
      BitVec.ofNat 64 b1.data.toList[0 + 6].toNat <<< 48 |||
      BitVec.ofNat 64 b1.data.toList[0 + 7].toNat <<< 56) = fuel at hload
    rw [wp_load]; simp only [Arg.val_var]
    refine ⟨fuel, hload, ?_⟩
    obtain ⟨f_in, m', hrun⟩ := hcall fuel h8 hload
    rw [zs_wp_call_buf]; simp only [vals_cons, vals_nil, Arg.val_var]
    have hlk := lookupFn_of_mem hnd zs_bvSolveBytesFn_mem_bufUnit
    have hrun' : interpFn bvSolveBufUnit.mod f_in
        ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], Driver.bv_solve_bytes_body⟩
        (p0, BitVec.ofNat 64 b0.size, p2, BitVec.ofNat 64 workCap, fuel, ()) m =
        .ok (rOut, ()) m' := by
      have hfn := bvSolveBytesFn_eq
      have : ∀ (fn : Fn), fn = ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
          Driver.bv_solve_bytes_body⟩ →
          ∀ (a : Tup Val fn.as) (r0 : Tup Val fn.rs),
            HEq a (p0, BitVec.ofNat 64 b0.size, p2, BitVec.ofNat 64 workCap, fuel, ()) →
            HEq r0 (rOut, ()) → interpFn bvSolveBufUnit.mod f_in fn a m = .ok r0 m' →
            interpFn bvSolveBufUnit.mod f_in ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
              Driver.bv_solve_bytes_body⟩
              (p0, BitVec.ofNat 64 b0.size, p2, BitVec.ofNat 64 workCap, fuel, ()) m =
              .ok (rOut, ()) m' := by
        intro fn hf; subst hf; intro a r0 ha hr h; cases ha; cases hr; exact h
      exact this bvSolveBytesFn hfn _ _ HEq.rfl HEq.rfl hrun
    have hlk' : lookupFn bvSolveBufUnit.mod "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] =
        some Driver.bv_solve_bytes_body := by
      rw [bvSolveBytesFn_eq] at hlk; exact hlk
    refine ⟨fun r _ => r = (rOut, ()), fun _ _ _ _ => False,
      ⟨Driver.bv_solve_bytes_body, f_in, .ok (rOut, ()) m', hlk', hrun',
        (by intro h; cases h), rfl⟩,
      fun r _ hr => by rw [wp_ret]; simp [vals_cons, vals_nil, Arg.val_var, hr],
      fun _ _ _ _ hx => hx⟩
  have hren := Func.renorm_spec (bvSolveBufUnit.modOk.wf_mem bvSolveBufFn_mem_unit) hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  obtain ⟨f, res, hrun, hne, hok⟩ :=
    wp_terminates_flat (zs_envTerminates_runEnv bvSolveBufUnit.mod)
      (fun r _ => r = (rOut, ())) (fun _ _ _ _ => False)
      (reifyFunc bvSolveBufFn.body) (by t_kernel_rfl) [] [] (pushTup _ []) m .nil hren
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => subst hok; exact ⟨f, m', hrun⟩

private theorem zs_kbufsOk_of_validPlacement3 {p0 p1 p2 : BitVec 64} {b0 b1 : ByteArray}
    {workCap : Nat}
    (hV : ZSValidPlacement zsScalar3Cfg (zsCustom3Placement p0 p1 p2 b0.size b1.size workCap))
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    ZSKissatBufsOk p0 p2 b0.size workCap :=
  ⟨hV.nonnull 0 (by decide), hV.nonnull 2 (by decide),
   hV.aligned 2 (by decide) rfl, hV.fits 0 (by decide), hV.fits 2 (by decide),
   by omega, fun i j hi hj heq =>
     hV.disjoint 0 (by decide) 2 (by decide) (by decide) (p0 + BitVec.ofNat 64 i)
       ⟨i, hi, rfl⟩ ⟨j, hj, heq⟩⟩

public section

/-- **Binary #1 (`bvSolveVerifiedBin`):** Universal zero-slack 8B-aligned
`NativeBinAlignedSlabIndep` for `bvSolveBufUnit` (`bv_solve_bytes_buf`, 483 functions,
full Bitblast + inlined Kissat)! -/
theorem bvSolve_universal_alignedSlabIndep (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
      (zeroByteArray workCap)) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc := by
  obtain ⟨hfit, _, _, _, _⟩ := qbe3WpSingleton_exists_interpFn bvSolveBufFn_mem_unit hwp
  refine nativeBinAlignedSlabIndep_of_interp_reloc bvSolveBufFn_mem_unit hwp ?_
  intro p0 p1 p2 m hp0 hp1 hp2 hal2 hnw hm fuel₁ rc m₁' hrun₁
  simp only [qbe3Args, zeroByteArray_size] at hrun₁
  change interpFn bvSolveBufUnit.mod fuel₁ bvSolveBufFn
    (qbe3P0, BitVec.ofNat 64 b0.size, qbe3P1 b0, BitVec.ofNat 64 b1.size,
     qbe3P2 b0 b1, BitVec.ofNat 64 workCap, ())
    (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rc, ()) m₁' at hrun₁
  have hV1 := zsValidPlacement_qbe3 hfit
  have hV2 := zsValidPlacement_custom3 hfit hp0 hp1 hp2 hal2 hnw hm
  have hkb1 : ZSKissatBufsOk qbe3P0 (qbe3P2 b0 b1) b0.size workCap :=
    zs_kbufsOk_of_validPlacement3 hV1 hfit
  have hkb2 : ZSKissatBufsOk p0 p2 b0.size workCap :=
    zs_kbufsOk_of_validPlacement3 hV2 hfit
  have hm1_sep : (bytes qbe3P0 b0.data.toList ⋆ bytes (qbe3P1 b0) b1.data.toList ⋆
      bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList)
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) :=
    zs_qbe3InitMem_sep hfit
  have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
  have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
  have hlen2 : (zeroByteArray workCap).data.toList.length = workCap := by
    simp [zeroByteArray_data_toList]
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  by_cases hlt8 : b1.size < 8
  · obtain ⟨f1, m1_0, hr1_0⟩ := zs_bvSolveBuf_exec_run (rOut := 0#64) hfit hm1_sep
      (fun _ h8 => absurd h8 (by omega)) (fun _ => rfl)
    obtain ⟨f2, m2_0, hr2_0⟩ := zs_bvSolveBuf_exec_run (rOut := 0#64) hfit hm
      (fun _ h8 => absurd h8 (by omega)) (fun _ => rfl)
    have hrc0 : rc = 0#64 := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1_0).1
    subst hrc0; exact ⟨f2, m2_0, hr2_0⟩
  · have h8 : 8 ≤ b1.size := by omega
    have hm1_cfg : (bytes (qbe3P1 b0) b1.data.toList ⋆ (bytes qbe3P0 b0.data.toList ⋆
        bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList))
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by fperm hm1_sep
    have hm2_cfg : (bytes p1 b1.data.toList ⋆ (bytes p0 b0.data.toList ⋆
        bytes p2 (zeroByteArray workCap).data.toList)) m := by fperm hm
    have hld1 := loadVal_bytes_u64 (off := 0) (by omega) (by omega) hm1_cfg
    have hld2 := loadVal_bytes_u64 (off := 0) (by omega) (by omega) hm2_cfg
    rw [BitVec.add_zero] at hld1 hld2
    generalize hfuel_eq : (BitVec.ofNat 64 b1.data.toList[0].toNat |||
      BitVec.ofNat 64 b1.data.toList[0 + 1].toNat <<< 8 |||
      BitVec.ofNat 64 b1.data.toList[0 + 2].toNat <<< 16 |||
      BitVec.ofNat 64 b1.data.toList[0 + 3].toNat <<< 24 |||
      BitVec.ofNat 64 b1.data.toList[0 + 4].toNat <<< 32 |||
      BitVec.ofNat 64 b1.data.toList[0 + 5].toNat <<< 40 |||
      BitVec.ofNat 64 b1.data.toList[0 + 6].toNat <<< 48 |||
      BitVec.ofNat 64 b1.data.toList[0 + 7].toNat <<< 56) = fuel at hld1 hld2
    have hm1_bv : (bytes qbe3P0 b0.data.toList ⋆
        bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList ⋆
        bytes (qbe3P1 b0) b1.data.toList)
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by fperm hm1_sep
    have hm2_bv : (bytes p0 b0.data.toList ⋆
        bytes p2 (zeroByteArray workCap).data.toList ⋆
        bytes p1 b1.data.toList) m := by fperm hm
    have hkb1' : ZSKissatBufsOk qbe3P0 (qbe3P2 b0 b1)
        b0.data.toList.length (zeroByteArray workCap).data.toList.length := by
      rw [hlen0, hlen2]; exact hkb1
    have hkb2' : ZSKissatBufsOk p0 p2
        b0.data.toList.length (zeroByteArray workCap).data.toList.length := by
      rw [hlen0, hlen2]; exact hkb2
    obtain ⟨f_b1, f_b2, rOut, m_b1, m_b2, hrb1, hrb2⟩ :=
      zs_bv_solve_bytes_reloc (fuel := fuel) hkb1' hkb2' hm1_bv hm2_bv
    rw [hlen0, hlen2] at hrb1 hrb2
    obtain ⟨f1, m1_fin, hr1_fin⟩ := zs_bvSolveBuf_exec_run (rOut := rOut) hfit hm1_sep
      (fun fl _ hld => by
        have hfe : fl = fuel := Option.some.inj (hld.symm.trans hld1)
        subst hfe; exact ⟨f_b1, m_b1, hrb1⟩)
      (fun h => absurd h hlt8)
    obtain ⟨f2, m2_fin, hr2_fin⟩ := zs_bvSolveBuf_exec_run (rOut := rOut) hfit hm
      (fun fl _ hld => by
        have hfe : fl = fuel := Option.some.inj (hld.symm.trans hld2)
        subst hfe; exact ⟨f_b2, m_b2, hrb2⟩)
      (fun h => absurd h hlt8)
    have hrc_eq : rc = rOut := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1_fin).1
    subst hrc_eq; exact ⟨f2, m2_fin, hr2_fin⟩

end

private theorem univNativeBinSlabIndepBitblast_std3_bundle : True := by
  let _ := @zs_bv_solve_bytes_reloc
  let _ := @bvSolve_universal_alignedSlabIndep
  trivial

#assert_std3 univNativeBinSlabIndepBitblast_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast

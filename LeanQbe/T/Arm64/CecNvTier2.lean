/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.CecCert
public import LeanQbe.T.Examples.Cec.NvTier2.FullNvTier2
import LeanQbe.T.Logic.MemLemmas

/-!
# AAPCS64 Arm64 `xor6` Tier-2 Kissat `cecCert` Non-Vacuity Certificate (`Arm64.CecNvTier2`)

Lifts the sharded kernel-verified `xor6` Tier-2 Kissat non-vacuity witness (`560,000` B workspace,
`tick_lim = 1`, Tier-1 Kitten timeout → `cec_cone_refute_kissat` → `kissat_solve_bytes` →
`X0 = 20#64`, `MiterEquiv`, preserved footprint, `kitten_ok = 1`, `kitten_max_v = 704`,
`out_ok = 1`, `cex_found = 0`, `subst[8] = 11`, and intact `159`-byte 20-clause Tseitin DIMACS
tail at `dimacs_buf + 10`) onto `Linked.cecCert.host` with zero recompilation via
`cecPlanMod_moduleOk_uSlabRunEnv` (`<= std3`, `0` `Kissat.Proof.*` direct imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.CecNvTier2

open Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.Arm64 LeanQbe.T.Arm64.CecCert
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.NvTier2
open LeanQbe.T.Examples.Cec.Build.Arm64

private theorem armInitMem_entry_1M (n : Nat) (bs : List UInt8)
    (hn : n ≤ 4096) (hbs : bs.length ≤ 1048576) :
    armInitMem n bs =⋆
      Eq (bs.At 0x1000#64) ⋆ armTarget.Entry 0x1000#64 0x1234 n ⋆ Std.ExtHashMap.emp := by
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have h1 := Mem.At_append_sep (stackZeros n) bs (0x1000#64 - BitVec.ofNat 64 n)
    (by rw [hzs]; exact Nat.le_trans (Nat.add_le_add hn hbs) (by decide))
  have e1 : 0x1000#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 (stackZeros n).length = 0x1000#64 := by
    rw [hzs, BitVec.sub_add_cancel]
  rw [e1] at h1
  have h0 : (Eq (bs.At 0x1000#64) ⋆
      Eq ((stackZeros n).At (0x1000#64 - BitVec.ofNat 64 n)) ⋆
      Std.ExtHashMap.emp) (armInitMem n bs) := by
    rw [Std.ExtHashMap.sep_emp]
    refine sep_cast (show Eq (armInitMem n bs) (armInitMem n bs) from rfl) ?_
    change Eq ((stackZeros n ++ bs).At (0x1000#64 - BitVec.ofNat 64 n)) = _
    rw [h1, Std.ExtHashMap.sep_comm]
  have hsub : ∀ m, Eq ((stackZeros n).At (0x1000#64 - BitVec.ofNat 64 n)) m →
      armTarget.Entry 0x1000#64 0x1234 n m := by
    intro m hm
    dsimp only [Target.Entry, armTarget, armFrameTarget, armFramePreds]
    simp only [region_zero, Std.ExtHashMap.sep_emp]
    exact ⟨stackZeros n, hzs, hm.symm⟩
  exact sep_mono_mid hsub h0

private noncomputable def armInit1M : TargetInit armTarget 4096 1048576 where
  sp0 := armInit.sp0
  ra0 := armInit.ra0
  ret0 := armInit.ret0
  arg0 := armInit.arg0
  initState := armInit.initState
  get_sp := armInit.get_sp
  argsIn := armInit.argsIn
  raReg := armInit.raReg
  spEntry := armInit.spEntry
  mem_entry n bs {_} _ hn hbs := armInitMem_entry_1M n bs hn hbs
  retsIn_singleton := armInit.retsIn_singleton
  argsIn_singleton := armInit.argsIn_singleton

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup, checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
  simpa using (hM.fnsOk pre fn post hsp).2.1

public section

/-- Closed concrete-host AAPCS64 Arm64 Tier-2 Kissat non-vacuity run on `Linked.cecCert.host` for
`xor6` (`cecTier2ProbBs` + `cecTier2HintsBs`, `560,000` B workspace, `tick_lim = 1`), returning
`X0 = 20#64` with `MiterEquiv` and post-state `cecTier2PostMem m'` (`kitten_ok = 1`,
`out_ok = 1`, `subst[8] = 11`, and intact `159`-byte 20-clause Tseitin DIMACS tail). -/
theorem cec_arm64_nv_tier2_kissat_run :
    Eventually (armTarget.mach.step Linked.cecCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (∃ p : CecProb, parseCecProb cecTier2ProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m' : Mem 64, cecTier2PostMem m' ∧
          (armTarget.mach.mem (armTarget.mach.data st) =⋆
            Eq m' ⋆
            armTarget.Exit armInit.sp0 (Linked.cecCert.bound "cec_check_bytes") ⋆
            emp))
      (armTarget.mach.mkState
        (armInit.initState (Linked.cecCert.bound "cec_check_bytes")
          cecTier2SlabBytes cecTier2Args)
        (armTarget.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) := by
  have hM : ModuleOk (cecTier2PlanEnv fullPlan) Linked.cecMod :=
    cecPlanMod_moduleOk_uSlabRunEnv cecLinked_uninl_moduleOk fullPlan
  have hfn :=
    (Linked.cecCert.fnSpec_noExit_of_legalSigAll Linked.cecCert.host (cecTier2PlanEnv fullPlan) 0
      Linked.cecCert.code_infix_host Linked.cecCert.labelsUnique
      (moduleOk_checkAcyclic hM)
      (fun _ hf => hM.wf_mem hf)
      cec_arm64_legalSigAll
      (fun _ hf _ _ _ _ hs => hM.wp_mem hf hs)
      (List.mem_append_right _ cecTier2CheckBytesFn_mem_cecCore)
      (fun xs m Q X X' h => cecTier2PlanEnv_noExit fullPlan _ _ _ xs m Q X X' h)).2
  refine Linked.cecCert.run_fnSpec armInit1M hfn cecTier2SlabBytes cecTier2Args
    (by rw [cecTier2SlabBytes_length]; decide) (by decide)
    (cecTier2PlanEnv_witness fullPlan) ?_ (by omega)
  rintro st (⟨hpc, _, m', ⟨rfl, hpost⟩, hrets, hdmem⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, armInit.retsIn_singleton cecAccept64 _ hrets, cecTier2_parse_equiv,
      m', hpost, hdmem⟩
  · exact hx.elim

end

end LeanQbe.T.Arm64.CecNvTier2

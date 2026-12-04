/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.CecCert
public import LeanQbe.T.Examples.Cec.NvTier2.FullNvTier2
import LeanQbe.T.Logic.MemLemmas

/-!
# SysV x64 `xor6` Tier-2 Kissat `cecCert` Non-Vacuity Certificate (`Amd64.CecNvTier2`)

Lifts the sharded kernel-verified `xor6` Tier-2 Kissat non-vacuity witness (`560,000` B workspace,
`tick_lim = 1`, Tier-1 Kitten timeout → `cec_cone_refute_kissat` → `kissat_solve_bytes` →
`%rax = 20#64`, `MiterEquiv`, preserved footprint, `kitten_ok = 1`, `kitten_max_v = 704`,
`out_ok = 1`, `cex_found = 0`, `subst[8] = 11`, and intact `159`-byte 20-clause Tseitin DIMACS
tail at `dimacs_buf + 10`) onto `Linked.cecCert.host` with zero recompilation via
`cecPlanMod_moduleOk_uSlabRunEnv` (`<= std3`, `0` `Kissat.Proof.*` direct imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.CecNvTier2

open Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.Amd64 LeanQbe.T.Amd64.CecCert
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.NvTier2
open LeanQbe.T.Examples.Cec.Build.Amd64

private theorem x64InitMem_entry_1M (n : Nat) (ra : Int64) (bs : List UInt8)
    (hn : n ≤ 4096) (hbs : bs.length ≤ 1048576) :
    x64InitMem n ra bs =⋆
      Eq (bs.At 0x1000#64) ⋆ x64Target.Entry 0x0ff8#64 ra n ⋆ Std.ExtHashMap.emp := by
  let raBytes : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
  have hra : raBytes.length = 8 := Int.toBytes_length 8 _
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have hsp : (0x0ff8#64 - BitVec.ofNat 64 n) + BitVec.ofNat 64 n = 0x0ff8#64 :=
    BitVec.sub_add_cancel _ _
  have h1000 : (0x0ff8#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x1000#64 := by decide
  have hlen1 : (stackZeros n).length + (raBytes ++ bs).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, hra]
    exact Nat.le_trans (Nat.add_le_add hn (Nat.add_le_add_left hbs 8)) (by decide)
  have hlen2 : raBytes.length + bs.length ≤ 2 ^ 64 := by
    rw [hra]
    exact Nat.le_trans (Nat.add_le_add_left hbs 8) (by decide)
  have h1 : Eq ((stackZeros n ++ (raBytes ++ bs)).At (0x0ff8#64 - BitVec.ofNat 64 n)) =
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆
        Eq ((raBytes ++ bs).At 0x0ff8#64)) := by
    have e := Mem.At_append_sep (stackZeros n) (raBytes ++ bs) (0x0ff8#64 - BitVec.ofNat 64 n) hlen1
    rwa [hzs, hsp] at e
  have h2 : Eq ((raBytes ++ bs).At 0x0ff8#64) =
      (Eq (raBytes.At 0x0ff8#64) ⋆ Eq (bs.At 0x1000#64)) := by
    have e := Mem.At_append_sep raBytes bs 0x0ff8#64 hlen2
    rwa [hra, h1000] at e
  have hmem : (Eq (bs.At 0x1000#64) ⋆
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆ Eq (raBytes.At 0x0ff8#64)) ⋆
      Std.ExtHashMap.emp) (x64InitMem n ra bs) := by
    rw [Std.ExtHashMap.sep_emp]
    refine sep_cast (show Eq (x64InitMem n ra bs) (x64InitMem n ra bs) from rfl) ?_
    change Eq ((stackZeros n ++ raBytes ++ bs).At (0x0ff8#64 - BitVec.ofNat 64 n)) = _
    rw [List.append_assoc, h1, h2]
    ac_rfl
  have hsub : ∀ m, (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆
      Eq (raBytes.At 0x0ff8#64)) m → x64Target.Entry 0x0ff8#64 ra n m := by
    intro m hm
    dsimp only [Target.Entry, x64Target, x64FrameTarget, x64FramePreds]
    exact sep_mono (fun _ hm' => ⟨stackZeros n, hzs, hm'.symm⟩) hm
  exact sep_mono_mid hsub hmem

private noncomputable def x64Init1M : TargetInit x64Target 4096 1048576 where
  sp0 := x64Init.sp0
  ra0 := x64Init.ra0
  ret0 := x64Init.ret0
  arg0 := x64Init.arg0
  initState := x64Init.initState
  get_sp := x64Init.get_sp
  argsIn := x64Init.argsIn
  raReg := x64Init.raReg
  spEntry := x64Init.spEntry
  mem_entry n bs {_} _ hn hbs := x64InitMem_entry_1M n 0x1234 bs hn hbs
  retsIn_singleton := x64Init.retsIn_singleton
  argsIn_singleton := x64Init.argsIn_singleton

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup, checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
  simpa using (hM.fnsOk pre fn post hsp).2.1

public section

/-- Closed concrete-host SysV x86-64 Tier-2 Kissat non-vacuity run on `Linked.cecCert.host` for
`xor6` (`cecTier2ProbBs` + `cecTier2HintsBs`, `560,000` B workspace, `tick_lim = 1`), returning
`%rax = 20#64` with `MiterEquiv` and post-state `cecTier2PostMem m'` (`kitten_ok = 1`,
`out_ok = 1`, `subst[8] = 11`, and intact `159`-byte 20-clause Tseitin DIMACS tail). -/
theorem cec_x64_nv_tier2_kissat_run :
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (∃ p : CecProb, parseCecProb cecTier2ProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m' : Mem 64, cecTier2PostMem m' ∧
          (x64Target.mach.mem (x64Target.mach.data st) =⋆
            Eq m' ⋆
            x64Target.Exit x64Init.sp0 (Linked.cecCert.bound "cec_check_bytes") ⋆
            emp))
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes")
          cecTier2SlabBytes cecTier2Args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) := by
  have hM : ModuleOk (cecTier2PlanEnv fullPlan) Linked.cecMod :=
    cecPlanMod_moduleOk_uSlabRunEnv cecLinked_uninl_moduleOk fullPlan
  have hfn :=
    (Linked.cecCert.fnSpec_noExit_of_legalSigAll Linked.cecCert.host (cecTier2PlanEnv fullPlan) 0
      Linked.cecCert.code_infix_host Linked.cecCert.labelsUnique
      (moduleOk_checkAcyclic hM)
      (fun _ hf => hM.wf_mem hf)
      cec_x64_legalSigAll
      (fun _ hf _ _ _ _ hs => hM.wp_mem hf hs)
      (List.mem_append_right _ cecTier2CheckBytesFn_mem_cecCore)
      (fun xs m Q X X' h => cecTier2PlanEnv_noExit fullPlan _ _ _ xs m Q X X' h)).2
  refine Linked.cecCert.run_fnSpec x64Init1M hfn cecTier2SlabBytes cecTier2Args
    (by rw [cecTier2SlabBytes_length]; decide) (by decide)
    (cecTier2PlanEnv_witness fullPlan) ?_ (by omega)
  rintro st (⟨hpc, _, m', ⟨rfl, hpost⟩, hrets, hdmem⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, x64Init.retsIn_singleton cecAccept64 _ hrets, cecTier2_parse_equiv,
      m', hpost, hdmem⟩
  · exact hx.elim

end

end LeanQbe.T.Amd64.CecNvTier2

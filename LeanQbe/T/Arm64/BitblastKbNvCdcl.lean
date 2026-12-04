/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Bitblast.NvCdcl.FullNvCdcl
import LeanQbe.T.Examples.Kissat.Proof.Full
import LeanQbe.T.Logic.MemLemmas

/-!
# AAPCS64 Arm64 `bv2XorTwice` CDCL `kbCert` Non-Vacuity Certificate (`Arm64.BitblastKbNvCdcl`)

Lifts the sharded kernel-verified `bv2XorTwice` (`¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)`,
`w = 2`, `184` B, `8,192` B workspace, full Bitblast AIG → Tseitin → `p cnf 12 13` DIMACS →
Kissat genuine CDCL search with `conflicts = 3 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 4 ≥ 1`,
`search_ticks = 38`, `probings = 1`, `inconsistent = 0`) witness onto `KLinked.kbCert.host` with
zero recompilation via `kbPlanMod_moduleOk_uSlabRunEnv` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.BitblastKbNvCdcl

open Std Std.ExtHashMap Std.Tactic.BVDecide Kraken
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.Arm64 LeanQbe.T.Arm64.BitblastPlanFidelity
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proof.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.NvCdcl
open LeanQbe.T.Examples.Bitblast.Build.Arm64

private theorem armInitMem_entry_16K (n : Nat) (bs : List UInt8)
    (hn : n ≤ 2048) (hbs : bs.length ≤ 16384) :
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

private noncomputable def armInit16K : TargetInit armTarget 2048 16384 where
  sp0 := armInit.sp0
  ra0 := armInit.ra0
  ret0 := armInit.ret0
  arg0 := armInit.arg0
  initState := armInit.initState
  get_sp := armInit.get_sp
  argsIn := armInit.argsIn
  raReg := armInit.raReg
  spEntry := armInit.spEntry
  mem_entry n bs {_} _ hn hbs := armInitMem_entry_16K n bs hn hbs
  retsIn_singleton := armInit.retsIn_singleton
  argsIn_singleton := armInit.argsIn_singleton

private noncomputable def bvCdclLinkEnv : Env :=
  Env.linkUnion (kissatModule.inlinePlan fullPlan) (uSlabRunEnv kbRawMod)
    bitblastModule (uSlabRunEnv kbRawMod)

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup, checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
  simpa using (hM.fnsOk pre fn post hsp).2.1

public section

/-- Closed concrete-host AAPCS64 Arm64 `bv2XorTwice` genuine-CDCL UNSAT non-vacuity witness on
`KLinked.kbCert.host` (`X0 = 20#64`, `prog.Unsat`, preserved `bytes ⋆ region`, Kissat `M6HdrExt`
magic, `conflicts = 3 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 4 ≥ 1`, `search_ticks = 38`,
`probings = 1`, `inconsistent = 0`). -/
theorem kb_arm64_nv_cdcl_run :
    Eventually (armTarget.mach.step KLinked.kbCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' =>
            (∀ prog : BVLogicalExpr, BVProg.parse bvCdclBytes = some prog → prog.Unsat) ∧
            (bytes bvCdclProgPtr bvCdclBytes ⋆
              region bvCdclWorkPtr bvCdclWorkCap.toNat ⋆ emp) m' ∧
            loadVal m' i64 bvCdclWorkBase = some 0x4D36484452455831#64 ∧
            loadVal m' i64 (bvCdclHdrPtr + 336#64) = some 3#64 ∧
            (∃ dr, loadVal m' i64 (bvCdclWorkBase + 8#64) = some dr ∧
              (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
            loadVal m' i64 (bvCdclHdrPtr + 344#64) = some 4#64 ∧
            loadVal m' i64 (bvCdclHdrPtr + 600#64) = some 38#64 ∧
            loadVal m' i64 (bvCdclHdrPtr + 984#64) = some 1#64 ∧
            loadVal m' i64 (bvCdclHdrPtr + 1024#64) = some 0#64) ⋆
          armTarget.Exit armInit.sp0 (KLinked.kbCert.bound "bv_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState
        (armInit.initState (KLinked.kbCert.bound "bv_solve_bytes") bvCdclSlabBytes bvCdclArgs)
        (armTarget.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) := by
  have hM : ModuleOk bvCdclLinkEnv KLinked.kbMod :=
    kbPlanMod_moduleOk_uSlabRunEnv full_moduleOk fullPlan
  have hfn :=
    (KLinked.kbCert.fnSpec_noExit_of_legalSigAll KLinked.kbCert.host bvCdclLinkEnv 0
      KLinked.kbCert.code_infix_host KLinked.kbCert.labelsUnique
      (moduleOk_checkAcyclic hM)
      (fun _ hf => hM.wf_mem hf)
      kb_arm64_legalSigAll
      (fun _ hf _ _ _ _ hs => hM.wp_mem hf hs)
      (List.mem_append_right _ bvCdclSolveBytesFn_mem_bb)
      (fun xs m Q X X' h =>
        Env.linkUnion_noExit
          (fun _ _ _ _ _ _ _ _ _ hu => uSlabRunEnv_noExit hu)
          (fun _ _ _ _ _ _ _ _ _ hu => uSlabRunEnv_noExit hu)
          _ _ _ xs m Q X X' h)).2
  have hspec : bvCdclLinkEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      bvCdclArgs bvCdclMem
      (fun rets m' => rets = (20#64, ()) ∧ bvCdclPostMem m')
      (fun _ _ _ _ => False) :=
    Env.linkUnion_inr
      (List.mem_map.mpr ⟨bvCdclSolveBytesFn, bvCdclSolveBytesFn_mem_bb, rfl⟩)
      bvCdcl_uSlabRunEnv_witness
  refine KLinked.kbCert.run_fnSpec armInit16K hfn bvCdclSlabBytes bvCdclArgs
    (by rw [bvCdclSlabBytes_length]; decide) (by decide) hspec ?_ (by omega)
  rintro st (⟨hpc, _, m', ⟨rfl, hpost⟩, hrets, hdmem⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, armInit.retsIn_singleton 20#64 _ hrets,
      sep_mono (fun _ hm => sep_mono (fun _ heq => heq ▸ hpost) hm) hdmem⟩
  · exact hx.elim

end

end LeanQbe.T.Arm64.BitblastKbNvCdcl

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Bitblast.NvCdcl.FullNvCdcl
import LeanQbe.T.Examples.Kissat.Proof.Full
import LeanQbe.T.Logic.MemLemmas

/-!
# SysV x64 `bv2XorTwice` Genuine-CDCL `kbCert` Non-Vacuity Certificate (`Amd64.BitblastKbNvCdcl`)

Lifts the sharded kernel-verified `bv2XorTwice` (`¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)`,
`w = 2`, `184` B, `8,192` B workspace, full Bitblast AIG → Tseitin → `p cnf 12 13` DIMACS →
Kissat genuine CDCL search with `conflicts = 3 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 4 ≥ 1`,
`search_ticks = 38`, `probings = 1`, `inconsistent = 0`) witness onto `KLinked.kbCert.host` with
zero recompilation via `kbPlanMod_moduleOk_uSlabRunEnv` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.BitblastKbNvCdcl

open Std Std.ExtHashMap Std.Tactic.BVDecide Kraken
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.Amd64 LeanQbe.T.Amd64.BitblastPlanFidelity
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proof.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.NvCdcl
open LeanQbe.T.Examples.Bitblast.Build.Amd64

private theorem x64InitMem_entry_16K (n : Nat) (ra : Int64) (bs : List UInt8)
    (hn : n ≤ 2048) (hbs : bs.length ≤ 16384) :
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

private noncomputable def x64Init16K : TargetInit x64Target 2048 16384 where
  sp0 := x64Init.sp0
  ra0 := x64Init.ra0
  ret0 := x64Init.ret0
  arg0 := x64Init.arg0
  initState := x64Init.initState
  get_sp := x64Init.get_sp
  argsIn := x64Init.argsIn
  raReg := x64Init.raReg
  spEntry := x64Init.spEntry
  mem_entry n bs {_} _ hn hbs := x64InitMem_entry_16K n 0x1234 bs hn hbs
  retsIn_singleton := x64Init.retsIn_singleton
  argsIn_singleton := x64Init.argsIn_singleton

private noncomputable def bvCdclLinkEnv : Env :=
  Env.linkUnion (kissatModule.inlinePlan fullPlan) (uSlabRunEnv kbRawMod)
    bitblastModule (uSlabRunEnv kbRawMod)

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup, checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
  simpa using (hM.fnsOk pre fn post hsp).2.1

public section

/-- Closed concrete-host SysV x86-64 `bv2XorTwice` genuine-CDCL UNSAT non-vacuity witness on
`KLinked.kbCert.host` (`%rax = 20#64`, `prog.Unsat`, preserved `bytes ⋆ region`, Kissat `M6HdrExt`
magic, `conflicts = 3 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 4 ≥ 1`, `search_ticks = 38`,
`probings = 1`, `inconsistent = 0`). -/
theorem kb_x64_nv_cdcl_run :
    Eventually (x64Target.mach.step KLinked.kbCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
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
          x64Target.Exit x64Init.sp0 (KLinked.kbCert.bound "bv_solve_bytes") ⋆ emp))
      (x64Target.mach.mkState
        (x64Init.initState (KLinked.kbCert.bound "bv_solve_bytes") bvCdclSlabBytes bvCdclArgs)
        (x64Target.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) := by
  have hM : ModuleOk bvCdclLinkEnv KLinked.kbMod :=
    kbPlanMod_moduleOk_uSlabRunEnv full_moduleOk fullPlan
  have hfn :=
    (KLinked.kbCert.fnSpec_noExit_of_legalSigAll KLinked.kbCert.host bvCdclLinkEnv 0
      KLinked.kbCert.code_infix_host KLinked.kbCert.labelsUnique
      (moduleOk_checkAcyclic hM)
      (fun _ hf => hM.wf_mem hf)
      kb_x64_legalSigAll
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
  refine KLinked.kbCert.run_fnSpec x64Init16K hfn bvCdclSlabBytes bvCdclArgs
    (by rw [bvCdclSlabBytes_length]; decide) (by decide) hspec ?_ (by omega)
  rintro st (⟨hpc, _, m', ⟨rfl, hpost⟩, hrets, hdmem⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, x64Init.retsIn_singleton 20#64 _ hrets,
      sep_mono (fun _ hm => sep_mono (fun _ heq => heq ▸ hpost) hm) hdmem⟩
  · exact hx.elim

end

end LeanQbe.T.Amd64.BitblastKbNvCdcl

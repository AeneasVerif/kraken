/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.BvFiDetOverlay
import LeanQbe.T.Det.Frame
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1

/-!
# End-to-End Relocation & Pure Determinism for `bv_solve_bytes` (`FastInterp.BvFiDetReloc`)

Proofs only (`0` definitions, `<= std3` axioms, `0` ISA imports):
1. `bv_solve_bytes_sat_vals_ge_3456`: single-placement proof that any non-trivial SAT (`rc = 10#64`)
   output of `bv_solve_bytes` on `kbPlanLinkedMod kissatUnsatPkg` has its Kissat `vals` pointer at
   offset `≥ 3456`.
2. `bv_solve_bytes_reloc`: full pairwise placement invariance across both `wlen < 128` and
   `128 ≤ wlen`, proving exact equality of `(rc, magic, model)`.
3. `bv_solve_bytes_pure_det`: pure placement-independent function `F(progBytes, wInit, fuel) =
   (rc, magic, model)` via `detFunc_of_reloc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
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
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.DetReloc

/-! ## 1. Single-Placement `3456 ≤ valsOff` Bound on Non-Trivial SAT (`rc = 10#64`) -/

private theorem sep_rearr_coi {A B C D E F : Mem 64 → Prop} :
    (D ⋆ (A ⋆ E ⋆ B ⋆ C ⋆ F)) = (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F)) := by ac_rfl

private theorem interpFn_split_to_driver {M : Module} {f : Nat}
    {args : Tup Val [i64, i64, i64, i64, i64]} {r : Tup Val [i64]} {m m' : Mem 64}
    (hr : interpFn M f Split.bvSolveBytesFn args m = .ok r m') :
    interpFn M f Driver.bv_solve_bytes args m = .ok r m' := by
  have haux : ∀ {fn : Fn} (heq : fn = Driver.bv_solve_bytes)
      (a : Tup Val fn.as) (res : Tup Val fn.rs),
      HEq a args → HEq res r →
      interpFn M f fn a m = .ok res m' →
      interpFn M f Driver.bv_solve_bytes args m = .ok r m' := by
    rintro _ rfl _ _ ha hreq h; cases ha; cases hreq; exact h
  exact haux bvSolveBytesFn_eq_driver _ _ HEq.rfl HEq.rfl hr

private theorem bv_solve_bytes_sat_coi_vals_ge_3456
    {progPtr workPtr fuel : BitVec 64} {progBytes workInit workOut : List UInt8}
    {m m' m_i m_ev : Mem 64} {f f_i f_ev : Nat}
    {cfg : BVWorkspaceCfg} {hdr_ev : BVHdrState} {g' : Aig}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    (hfuel : fuel ≠ 0#64) (hp_ne : progPtr ≠ 0#64) (hw_ne : workPtr ≠ 0#64)
    (halign : 64 ∣ workPtr.toNat) (h128 : 128 ≤ workInit.length)
    (hp_f : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hw_fit2 : workPtr.toNat + 2 * workInit.length + relocSlack < 2 ^ 64)
    (hw56 : workInit.length < 2 ^ 56)
    (hval : ValidBVP1 progBytes)
    (hm : (bytes progPtr progBytes ⋆ bytes workPtr workInit) m)
    (hF : (Eq m ⋆ Eq (∅ : Mem 64)) m)
    (hrun : interpFn (kbPlanLinkedMod kissatUnsatPkg) f Driver.bv_solve_bytes
      ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
        BitVec.ofNat 64 workInit.length, fuel, ()⟩ m = .ok (10#64, ()) m')
    (hw_len : workOut.length = workInit.length)
    (hm' : (bytes progPtr progBytes ⋆ bytes workPtr workOut) m')
    (hrun_i : interpFn bbCoreModule f_i (Driver.fns[5])
      ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m = .ok (true, ()) m_i)
    (hrun_ev : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_i = .ok (true, ()) m_ev)
    (hc_wb : cfg.work_base = workPtr) (hc_av : cfg.avail = workInit.length)
    (hok_ev : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
    (haig_ev : AigInv hdr_ev g' aw' ht')
    (hso_lt : hdr_ev.root_node.toNat < so'.length)
    (hroot_lt : ((so'.getD hdr_ev.root_node.toNat 0#32) >>> 1).toNat < hdr_ev.aig_len.toNat)
    (h0 : so'.getD hdr_ev.root_node.toNat 0#32 ≠ 0#32)
    (h1 : so'.getD hdr_ev.root_node.toNat 0#32 ≠ 1#32)
    (hm_ev : (bytes progPtr progBytes ⋆
      bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev) :
    3456 ≤ (readU64LE workOut 2368 - workPtr).toNat := by
  have hreloc : relocSlack = 2 ^ 40 := rfl
  have hw_f : workPtr.toNat + workInit.length < 2 ^ 64 := by omega
  have hnd := kbPlanLinked_namesNodup
  have hCore := kbPlanLinked_bbCore_sub
  have hSolveMem : Split.bvSolveBytesFn ∈ (kbPlanLinkedMod kissatUnsatPkg).fns := by
    rw [bvSolveBytesFn_eq_driver]; exact driver_bvSolveBytes_mem_kbPlanLinked
  have hrun_cast : ∀ {f2 : Nat} {r2 : Tup Val [i64]} {m2 : Mem 64},
      interpFn (kbPlanLinkedMod kissatUnsatPkg) f2 Split.bvSolveBytesFn
        ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m = .ok r2 m2 →
      r2 = (10#64, ()) ∧ m2 = m' := by
    intro f2 r2 m2 hr2
    have hdet := interpFn_det_result (interpFn_split_to_driver hr2)
      (fun h => by cases h) hrun (fun h => by cases h)
    cases hdet; exact ⟨rfl, rfl⟩
  let rootLit := so'.getD hdr_ev.root_node.toNat 0#32
  obtain ⟨haig_le_cap, _, haig_nat, _, _, _, hwe_nat⟩ :=
    bv_marksPtr_bounds hok_ev haig_ev haig_ev.aig_len_eq (hc_wb ▸ hc_av ▸ hw_f)
  by_cases hoom : hdr_ev.work_end.toNat <
      cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat ∨
      hdr_ev.work_end.toNat - (cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat) <
        hdr_ev.aig_len.toNat
  · obtain ⟨_, _, _, hr2, hr0⟩ := bv_solve_bytes_exec_post_init hnd hCore hSolveMem
      hfuel hp_ne hw_ne halign h128 hp_f hw_f hval hm hF (Q := fun r _ => r.1 = 0#64)
      (.coiPhase f_i f_ev m_i m_ev cfg hdr_ev g' ab so' aw' ht' lp' hrun_i hrun_ev
        hc_wb hc_av hok_ev haig_ev haig_ev.aig_len_eq hso_lt h0 h1 hm_ev
        (.oom hoom fun _ _ _ _ _ => rfl))
    have ⟨h10, _⟩ := hrun_cast hr2
    rw [h10] at hr0; cases hr0
  · have hbd : cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat + hdr_ev.aig_len.toNat ≤
        hdr_ev.work_end.toNat := by omega
    let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev.aig_len.toNat)
    let m_mp := storeMem m_ev i64 (workPtr + 64#64) marksPtr
    let hdr_mp := { hdr_ev with marks_ptr := marksPtr }
    have hm_ev_hdr : (bvHdrMem workPtr hdr_ev ⋆
        (bytes progPtr progBytes ⋆
         array (t := i32) (cfg.work_base + 128) ab ⋆
         region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
           (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
         array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so' ⋆
         region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
           (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
         array64 cfg.aig_ptr aw' ⋆ array (t := i32) cfg.ht_ptr ht' ⋆
         array (t := i32) cfg.lits_ptr lp' ⋆
         region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
           (cfg.lits_bytes - 4 * cfg.lits_cap))) m_ev := by
      unfold bvBlastMemAt at hm_ev; exact sep_cast hm_ev (by ac_rfl)
    obtain ⟨_, hm_mp_hdr⟩ := store_hdr_marks_ptr marksPtr hm_ev_hdr
    have hm_mp_bl : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_mp ab so' aw' ht' lp') m_mp := by
      unfold bvBlastMemAt; exact sep_cast hm_mp_hdr (by ac_rfl)
    have hok_mp : BVWorkspaceOkGen false cfg hdr_mp ab so' aw' ht' lp' :=
      { hok_ev with hdr_aig := hok_ev.hdr_aig }
    let ρ := mkBvPlacement progPtr workPtr progBytes.length workInit.length
    have hwb2_nat : (workPtr + 128#64).toNat = workPtr.toNat + 128 := by
      rw [BitVec.toNat_add, show (128#64 : BitVec 64).toNat = 128 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hm_coi_ex : ∃ marks0 : List UInt8, marks0.length = hdr_ev.aig_len.toNat ∧
        (bytes progPtr progBytes ⋆
          bvCoiMemDataAt workPtr (workPtr + 128#64) cfg.aig_ptr marksPtr
            (workInit.length - 128) hdr_mp (aw'.take hdr_ev.aig_len.toNat) marks0) m_mp := by
      have hm_b := sep_mono_r (fun _ hb => bvBlastMemAt_to_coiMemDataAt (ρ₁ := ρ)
        hc_wb (by change cfg.avail = 128 + (workInit.length - 128); omega) rfl
        (by change (workPtr + 128#64).toNat + (workInit.length - 128) < 2 ^ 64; omega)
        hok_mp haig_le_cap (by omega) hb) hm_mp_bl
      rw [sep_ex_r] at hm_b; obtain ⟨marks0, hm_b'⟩ := hm_b
      rw [sep_pure_r] at hm_b'; exact ⟨marks0, hm_b'.1, hm_b'.2⟩
    obtain ⟨marks0, hms0_len, hm_coi0⟩ := hm_coi_ex
    have haig_w : AigWordsMatch g' (aw'.take hdr_ev.aig_len.toNat) :=
      aigWordsMatch_take_local haig_ev.words_match haig_ev.aig_len_eq
        (by rw [hok_ev.aig_len_eq]; exact haig_le_cap)
    have haig_l : (aw'.take hdr_ev.aig_len.toNat).length = hdr_ev.aig_len.toNat := by
      rw [List.length_take, hok_ev.aig_len_eq]; omega
    have hmptr_nat : marksPtr.toNat = cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat := by
      dsimp only [marksPtr]; rw [bv64_add_ofNat_toNat_local (by omega)]
    have hmptr_ne : marksPtr ≠ 0#64 := fun h0' => by
      have := congrArg BitVec.toNat h0'; rw [hmptr_nat, BitVec.toNat_zero] at this
      have : workPtr.toNat ≠ 0 := fun hw0 => hw_ne (BitVec.eq_of_toNat_eq hw0); omega
    let Rf_coi : Mem 64 → Prop := bytes progPtr progBytes ⋆
      region (workPtr + 128#64) (cfg.aig_ptr.toNat - (workPtr + 128#64).toNat) ⋆
      region (marksPtr + BitVec.ofNat 64 hdr_ev.aig_len.toNat)
        ((workPtr + 128#64).toNat + (workInit.length - 128) -
          (marksPtr.toNat + hdr_ev.aig_len.toNat))
    have hm_coi_un : (bvHdrMem workPtr hdr_mp ⋆
        array64 hdr_mp.aig_ptr (aw'.take hdr_ev.aig_len.toNat) ⋆
        bytes hdr_mp.marks_ptr marks0 ⋆ Rf_coi) m_mp := by
      unfold bvCoiMemDataAt at hm_coi0
      rw [hms0_len] at hm_coi0
      rw [show hdr_mp.aig_ptr = cfg.aig_ptr from hok_ev.hdr_aig,
        show hdr_mp.marks_ptr = marksPtr from rfl]
      exact sep_cast hm_coi0 sep_rearr_coi
    have hwp_coi : bbCoreAtEnv "bv_coi_mark" [i64, i32] [] ⟨workPtr, rootLit, ()⟩ m_mp
        (fun _ m_c => ∃ marks1 : List UInt8, marks1.length = hdr_ev.aig_len.toNat ∧
          (bytes progPtr progBytes ⋆
            bvCoiMemDataAt workPtr (workPtr + 128#64) cfg.aig_ptr marksPtr
              (workInit.length - 128) hdr_mp (aw'.take hdr_ev.aig_len.toNat) marks1) m_c)
        (fun _ _ _ _ => False) := by
      refine bbCoreAtEnv_row_at 15 _ rfl (fun _ _ _ _ h => h) _ _ _ _ ?_
      refine ⟨hdr_mp, g', aw'.take hdr_ev.aig_len.toNat, marks0, Rf_coi,
        haig_ev.wf, haig_ev.num_atoms_eq, haig_ev.aig_len_eq,
        Nat.lt_of_le_of_lt haig_le_cap (hok_ev.aig_len_eq ▸ haig_ev.aig_cap_lt),
        haig_w, haig_l, hms0_len, hmptr_ne, by rw [hmptr_nat, hms0_len]; omega,
        hm_coi_un, fun marks1 m_c hm1_l _ hm_c => ⟨marks1, hm1_l, by
          unfold bvCoiMemDataAt
          rw [show hdr_mp.aig_ptr = cfg.aig_ptr from hok_ev.hdr_aig,
            show hdr_mp.marks_ptr = marksPtr from rfl] at hm_c
          have hm1_l' : marks1.length = hdr_ev.aig_len.toNat := hm1_l
          rw [hm1_l']
          exact sep_cast hm_c sep_rearr_coi.symm⟩⟩
    obtain ⟨⟨marks1, hm1_l, hm_coi⟩, f_coi, hrun_coi⟩ :=
      detOutcome_spec bbCoreAt_moduleOk rfl mem_bbCore_coiMark hwp_coi
    let m_coi := (detOutcome bbCoreModule (Tseitin.fns[0]) ⟨workPtr, rootLit, ()⟩ m_mp).2
    change interpFn bbCoreModule f_coi (Tseitin.fns[0]) _ m_mp = .ok () m_coi at hrun_coi
    have hwe_mp : hdr_mp.work_end =
        (workPtr + 128#64) + BitVec.ofNat 64 (workInit.length - 128) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add_ofNat_toNat_local (by omega), hwb2_nat]
      change hdr_ev.work_end.toNat = _; rw [hwe_nat, hc_wb, hc_av]; omega
    let cnf_t := LeanQbe.T.Examples.Bitblast.Ref.Tseitin.tseitin
      g' (marksToBool marks1) (UInt32.ofBitVec rootLit)
    let dbs := LeanQbe.T.Examples.LratBytes.encodeDimacs cnf_t
    have hwp_dim : bbCoreAtEnv "bv_dimacs_write" [i64, i32] [.bool]
        ⟨workPtr, rootLit, ()⟩ m_coi
        (fun r m_d => ∃ hdr_d : BVHdrState,
          (r.1 = true →
            hdr_d.dimacs_start.toNat + dbs.length =
              (workPtr + 128#64).toNat + (workInit.length - 128) ∧
            hdr_d.dimacs_len.toNat = dbs.length ∧
            (workPtr + 128#64).toNat ≤ hdr_d.dimacs_start.toNat ∧
            (bytes progPtr progBytes ⋆ bvHdrMem workPtr hdr_d ⋆
              region (workPtr + 128#64)
                (hdr_d.dimacs_start.toNat - (workPtr + 128#64).toNat) ⋆
              bytes hdr_d.dimacs_start dbs) m_d) ∧
          (r.1 = false →
            (bytes progPtr progBytes ⋆ bvHdrMem workPtr hdr_d ⋆
              region (workPtr + 128#64) (workInit.length - 128)) m_d))
        (fun _ _ _ _ => False) := by
      refine bbCoreAtEnv_row_at 22 _ rfl (fun _ _ _ _ h => h) _ _ _ _ ?_
      refine ⟨workPtr + 128#64, cfg.aig_ptr, marksPtr, workInit.length - 128, hdr_mp,
        g', aw'.take hdr_ev.aig_len.toNat, marks1, bytes progPtr progBytes,
        by omega, fun hr0 => absurd hr0 h0, hwe_mp, hok_ev.hdr_aig, rfl,
        by rw [hwb2_nat, haig_nat, hc_wb]; omega,
        by rw [haig_l],
        by rw [haig_l, hm1_l, hwb2_nat]; rw [hc_wb, hc_av] at hwe_nat; omega,
        haig_ev.wf, haig_ev.num_atoms_eq, haig_ev.aig_len_eq,
        Nat.lt_of_le_of_lt haig_le_cap (hok_ev.aig_len_eq ▸ haig_ev.aig_cap_lt),
        haig_w, haig_l, hm1_l, hroot_lt, hmptr_ne, by rw [sep_comm]; exact hm_coi,
        fun _ hdr_d m_d =>
          ⟨fun _ ⟨_, hdend, hdlen, hdge, hmd⟩ =>
              ⟨hdr_d, fun _ => ⟨hdend, hdlen, hdge, sep_cast hmd (by ac_rfl)⟩,
                fun hf => by cases hf⟩,
           fun _ hmd =>
              ⟨hdr_d, (fun ht => by cases ht),
                fun _ => sep_cast hmd (by ac_rfl)⟩⟩⟩
    obtain ⟨⟨hdr_d, hdt, hdf⟩, f_dim, hrun_dim⟩ :=
      detOutcome_spec bbCoreAt_moduleOk rfl mem_bbCore_dimacsWrite hwp_dim
    let res_dim := detOutcome bbCoreModule (Tseitin.fns[7]) ⟨workPtr, rootLit, ()⟩ m_coi
    change interpFn bbCoreModule f_dim (Tseitin.fns[7]) _ m_coi =
      .ok (res_dim.1.1, ()) res_dim.2 at hrun_dim
    cases hrd : res_dim.1.1
    · rw [hrd] at hrun_dim hdf
      obtain ⟨_, _, _, hr2, hr0⟩ := bv_solve_bytes_exec_post_init hnd hCore hSolveMem
        hfuel hp_ne hw_ne halign h128 hp_f hw_f hval hm hF (Q := fun r _ => r.1 = 0#64)
        (.coiPhase f_i f_ev m_i m_ev cfg hdr_ev g' ab so' aw' ht' lp' hrun_i hrun_ev
          hc_wb hc_av hok_ev haig_ev haig_ev.aig_len_eq hso_lt h0 h1 hm_ev
          (.dimacsFail f_coi f_dim m_coi res_dim.2 hdr_d hbd hrun_coi hrun_dim (hdf rfl)
            fun _ _ _ _ _ => rfl))
      have ⟨h10, _⟩ := hrun_cast hr2; rw [h10] at hr0; cases hr0
    · rw [hrd] at hrun_dim hdt
      obtain ⟨hdend, hdlen, hdge, hm_d_reg⟩ := hdt rfl
      have hre : (region (workPtr + 128#64)
          (hdr_d.dimacs_start.toNat - (workPtr + 128#64).toNat) ⋆
          (bytes progPtr progBytes ⋆ bvHdrMem workPtr hdr_d ⋆
            bytes hdr_d.dimacs_start dbs)) res_dim.2 := sep_cast hm_d_reg (by ac_rfl)
      obtain ⟨preData, hpre_len, hm_p⟩ := region_sep_elim hre
      have hm_dim : (bytes progPtr progBytes ⋆ bvHdrMem workPtr hdr_d ⋆
          bytes (workPtr + 128#64) preData ⋆ bytes hdr_d.dimacs_start dbs) res_dim.2 := by
        change (bytes (workPtr + 128#64) preData ⋆
          (bytes progPtr progBytes ⋆ bvHdrMem workPtr hdr_d ⋆
            bytes hdr_d.dimacs_start dbs)) res_dim.2 at hm_p
        exact sep_cast hm_p (by ac_rfl)
      let dstart := hdr_d.dimacs_start; let kcap := dstart - workPtr
      have hdend' : dstart.toNat + dbs.length = workPtr.toNat + workInit.length := by
        dsimp only [dstart]; rw [hwb2_nat] at hdend; omega
      have hkcap_nat : kcap.toNat = dstart.toNat - workPtr.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
      have hdstart_eq : dstart = workPtr + kcap :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, hkcap_nat, Nat.mod_eq_of_lt (by omega)]; omega)
      let m_k := storeMem res_dim.2 i64 workPtr 0#64
      obtain ⟨_, hm_k_h⟩ := store_hdr_work_base 0#64 (sep_cast hm_dim (by ac_rfl) :
        (bvHdrMem workPtr hdr_d ⋆ (bytes progPtr progBytes ⋆
          bytes (workPtr + 128#64) preData ⋆ bytes dstart dbs)) res_dim.2)
      let kwork := bvHdrBytes { hdr_d with work_base := 0#64 } ++ preData
      have hkw_len : kwork.length = kcap.toNat := by
        rw [List.length_append, bvHdrBytes_length, hpre_len, hkcap_nat, hwb2_nat]; omega
      have hm_k_ov : (bytes dstart dbs ⋆ bytes workPtr kwork ⋆
          (bytes progPtr progBytes ⋆ (emp : Mem 64 → Prop))) m_k := by
        have h1 : (bytes workPtr (bvHdrBytes { hdr_d with work_base := 0#64 }) ⋆
            bytes (workPtr + BitVec.ofNat 64
              (bvHdrBytes { hdr_d with work_base := 0#64 }).length) preData ⋆
            (bytes dstart dbs ⋆ bytes progPtr progBytes)) m_k := by
          rw [bvHdrBytes_length, show BitVec.ofNat 64 128 = 128#64 from rfl]
          have hm_k_b : (bytes workPtr (bvHdrBytes { hdr_d with work_base := 0#64 }) ⋆
              (bytes progPtr progBytes ⋆ bytes (workPtr + 128#64) preData ⋆
                bytes dstart dbs)) m_k :=
            sep_mono (fun _ h =>
              (bvHdrMem_iff_bytes workPtr { hdr_d with work_base := 0#64 } _).mp h) hm_k_h
          exact sep_cast hm_k_b (by ac_rfl)
        have hj := bytes_append_join (a := workPtr) (ys := preData)
          (by rw [bvHdrBytes_length, hpre_len]; omega) h1
        rw [sep_assoc, sep_emp]; exact sep_cast hj (by ac_rfl)
      obtain ⟨fuelK, _, rK, kworkOut, _, m_fin, _, hK_sig, hrunK, _, hkwo_len, _,
          hm_fin, _, hK_lt, hK_10⟩ :=
        kbPlanLinked_kissatOverlay_strong (progPtr₁ := progPtr) (progPtr₂ := progPtr)
          (workPtr₁ := workPtr) (workPtr₂ := workPtr) (fuel := fuel)
          (progBytes := progBytes) (workInit := workInit) (R₁ := emp) (R₂ := emp)
          hw_ne hw_ne halign halign hw_fit2 hw_fit2 hw56
          dstart dstart (BitVec.ofNat 64 dbs.length) kcap dbs kwork kwork m_k m_k
          rfl (by have := hdr_d.dimacs_len.isLt; omega) (by omega) (by omega)
          hdstart_eq hdstart_eq hkw_len hkw_len (fun _ _ _ => rfl) hm_k_ov hm_k_ov
      obtain ⟨_, _, _, hr2, hr2_eq, hm2_eq⟩ := bv_solve_bytes_exec_post_init
        hnd hCore hSolveMem hfuel hp_ne hw_ne halign h128 hp_f hw_f hval hm hF
        (Q := fun r m2 => r.1 = rK ∧ m2 = m_fin)
        (.coiPhase f_i f_ev m_i m_ev cfg hdr_ev g' ab so' aw' ht' lp' hrun_i hrun_ev
          hc_wb hc_av hok_ev haig_ev haig_ev.aig_len_eq hso_lt h0 h1 hm_ev
          (.kissatCall f_coi f_dim fuelK m_coi res_dim.2 m_fin hdr_d preData dbs
            dstart kcap rK hbd hrun_coi hrun_dim rfl rfl hdlen hdend' hdge hpre_len hm_dim
            hK_sig (fun mk hFk => by
              have hu : mk = m_k := by
                rw [eq_empty_eq_emp, sep_emp] at hFk; exact hFk.symm
              rw [hu]; exact hrunK) ⟨rfl, rfl⟩))
      have ⟨h10_r2, hm_eq⟩ := hrun_cast hr2
      have hrK10 : rK = 10#64 := hr2_eq.symm.trans (congrArg Prod.fst h10_r2)
      have hmfin_eq : m_fin = m' := hm2_eq.symm.trans hm_eq
      subst hmfin_eq
      have hk3456 : 3456 ≤ kcap.toNat := Classical.byContradiction fun hlt => by
        have hc := (hK_lt (by omega)).1; rw [hrK10] at hc; cases hc
      have hvals_ge := (hK_10 hrK10).2.2.2.2.2
      have hm_fin_join : (bytes progPtr progBytes ⋆ bytes workPtr (kworkOut ++ dbs)) m_fin := by
        have h1 : (bytes workPtr kworkOut ⋆
            bytes (workPtr + BitVec.ofNat 64 kworkOut.length) dbs ⋆
            bytes progPtr progBytes) m_fin := by
          rw [hkwo_len, show BitVec.ofNat 64 kcap.toNat = kcap from
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt kcap.isLt]),
            ← hdstart_eq]
          rw [sep_assoc, sep_emp] at hm_fin; exact sep_cast hm_fin (by ac_rfl)
        exact sep_cast (bytes_append_join (a := workPtr) (xs := kworkOut) (ys := dbs)
          (by rw [hkwo_len]; omega) h1) (by ac_rfl)
      have hl1 := loadBytes_sep_At (bs := kworkOut ++ dbs)
        (by rw [List.length_append, hkwo_len]; omega)
        (by rw [sep_comm]; exact hm_fin_join)
      have hl2 := loadBytes_sep_At (by omega : workOut.length ≤ 2 ^ 64)
        (by rw [sep_comm]; exact hm')
      rw [List.length_append, hkwo_len, show kcap.toNat + dbs.length = workInit.length by omega]
        at hl1
      rw [hw_len] at hl2; rw [hl1] at hl2
      have hwo_eq : kworkOut ++ dbs = workOut := Option.some.inj hl2
      have hread_eq : readU64LE workOut 2368 = readU64LE kworkOut 2368 := by
        rw [← hwo_eq]; apply readU64LE_congr; intro k hk; rw [List.getElem?_append_left (by omega)]
      rwa [hread_eq]

private theorem bv_solve_bytes_sat_vals_ge_3456
    {progPtr workPtr fuel : BitVec 64} {progBytes workInit workOut : List UInt8}
    {m m' : Mem 64} {f : Nat}
    (hp_ne : progPtr ≠ 0#64) (hw_ne : workPtr ≠ 0#64) (halign : 64 ∣ workPtr.toNat)
    (h128 : 128 ≤ workInit.length)
    (hp_fit : progPtr.toNat + progBytes.length + relocSlack < 2 ^ 64)
    (hw_fit2 : workPtr.toNat + 2 * workInit.length + relocSlack < 2 ^ 64)
    (hw56 : workInit.length < 2 ^ 56)
    (hm : (bytes progPtr progBytes ⋆ bytes workPtr workInit) m)
    (hrun : interpFn (kbPlanLinkedMod kissatUnsatPkg) f Driver.bv_solve_bytes
      ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
        BitVec.ofNat 64 workInit.length, fuel, ()⟩ m = .ok (10#64, ()) m')
    (hw_len : workOut.length = workInit.length)
    (hm' : (bytes progPtr progBytes ⋆ bytes workPtr workOut) m')
    (hnot_triv : workOut.take 8 ≠ Int.toBytes 8 bvTrivialSatMagic.toInt) :
    3456 ≤ (readU64LE workOut 2368 - workPtr).toNat := by
  have hreloc : relocSlack = 2 ^ 40 := rfl
  have hp_f : progPtr.toNat + progBytes.length < 2 ^ 64 := by omega
  have hw_f : workPtr.toNat + workInit.length < 2 ^ 64 := by omega
  have hnd := kbPlanLinked_namesNodup
  have hCore := kbPlanLinked_bbCore_sub
  have hSolveMem : Split.bvSolveBytesFn ∈ (kbPlanLinkedMod kissatUnsatPkg).fns := by
    rw [bvSolveBytesFn_eq_driver]; exact driver_bvSolveBytes_mem_kbPlanLinked
  have hrun_cast : ∀ {f2 : Nat} {r2 : Tup Val [i64]} {m2 : Mem 64},
      interpFn (kbPlanLinkedMod kissatUnsatPkg) f2 Split.bvSolveBytesFn
        ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
          BitVec.ofNat 64 workInit.length, fuel, ()⟩ m = .ok r2 m2 →
      r2 = (10#64, ()) ∧ m2 = m' := by
    intro f2 r2 m2 hr2
    have hdet := interpFn_det_result (interpFn_split_to_driver hr2)
      (fun h => by cases h) hrun (fun h => by cases h)
    cases hdet; exact ⟨rfl, rfl⟩
  have hF : (Eq m ⋆ Eq (∅ : Mem 64)) m := by rw [eq_empty_eq_emp, sep_emp]
  have hm_e : (bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆ (emp : Mem 64 → Prop)) m := by
    rw [sep_assoc, sep_emp]; exact hm
  by_cases hfail : fuel = 0#64 ∨ ¬ ValidBVP1 progBytes ∨
      (ValidBVP1 progBytes ∧ ¬ bvInitFitsCond progBytes workInit.length)
  · obtain ⟨_, _, _, hr2, _, _, _, _⟩ :=
      bv_solve_bytes_exec_early hnd hCore hSolveMem hp_ne hw_ne halign h128 hp_f hw_f hm_e hfail
    have ⟨h0, _⟩ := hrun_cast hr2; cases h0
  · have hfuel : fuel ≠ 0#64 := fun h => hfail (Or.inl h)
    have hval : ValidBVP1 progBytes := Classical.byContradiction fun hn =>
      hfail (Or.inr (Or.inl hn))
    have hinit_ok : bvInitFitsCond progBytes workInit.length := Classical.byContradiction fun hn =>
      hfail (Or.inr (Or.inr ⟨hval, hn⟩))
    obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hval
    have hm_reg : (bytes progPtr progBytes ⋆
        region workPtr (BitVec.ofNat 64 workInit.length).toNat ⋆ (emp : Mem 64 → Prop)) m := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), sep_assoc, sep_emp]
      exact sep_mono_r (fun _ hb => ⟨workInit, rfl, hb.symm⟩) hm
    have hwp_init : bbCoreAtEnv "bv_init_workspace" [i64, i64, i64, i64] [.bool]
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m
        (fun r m_i => r = (true, ()) ∧
          ∃ (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
            (ab so : List (BitVec 32)) (aw : List (BitVec 64)) (ht lp : List (BitVec 32)),
            cfg.work_base = workPtr ∧ cfg.avail = workInit.length ∧ hdr.oom = 0#32 ∧
            BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr
              ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩ ab so aw ht lp 0 ∧
            (bytes progPtr progBytes ⋆
              bvBlastMemAt workPtr cfg hdr ab so aw ht lp) m_i)
        (fun _ _ _ _ => False) := by
      refine bbCoreAtEnv_row_at 62 _ rfl (fun _ _ _ _ h => h) _ _ _ _ ?_
      refine ⟨progBytes, vars, cwords, nodes, prog, emp, rfl, hp, hp_f,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hw_f, hm_reg,
        ⟨fun _ cfg hdr ab so aw ht lp m_i hwb hav hoom hinv hm_i =>
            ⟨rfl, cfg, hdr, ab, so, aw, ht, lp, hwb,
              by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hav; exact hav,
              hoom, hinv, by
                rw [sep_assoc, sep_emp] at hm_i
                change (bytes progPtr progBytes ⋆
                  bvBlastMemAt cfg.work_base cfg hdr ab so aw ht lp) m_i at hm_i
                rwa [hwb] at hm_i⟩,
         fun hnf => absurd hinit_ok (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnf; exact hnf)⟩⟩
    obtain ⟨⟨hret_i, cfg, hdr, ab, so, aw, ht, lp, hc_wb, hc_av, hoom0, hinv0, hm_i⟩,
        f_i, hrun_i⟩ := detOutcome_spec bbCoreAt_moduleOk rfl mem_bbCore_initWorkspace hwp_init
    let m_i := (detOutcome bbCoreModule (Driver.fns[5])
      ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m).2
    change interpFn bbCoreModule f_i (Driver.fns[5]) _ m = .ok _ m_i at hrun_i
    rw [hret_i] at hrun_i
    have hwp_ev : bbCoreAtEnv "bv_eval_program" [i64] [.bool] ⟨workPtr, ()⟩ m_i
        (fun r m_ev =>
          ∃ (hdr_ev : BVHdrState) (g' : Aig) (so' : List (BitVec 32))
            (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32)),
            BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp' ∧
            AigInv hdr_ev g' aw' ht' ∧
            (r.1 = true → hdr_ev.oom = 0#32 ∧
              BlastEvalInvGen false cfg progPtr progBytes vars cwords nodes prog hdr_ev g'
                ab so' aw' ht' lp' cfg.n_nodes) ∧
            (bytes progPtr progBytes ⋆
              bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev)
        (fun _ _ _ _ => False) := by
      refine bbCoreAtEnv_row_at 61 _ rfl (fun _ _ _ _ h => h) _ _ _ _ ?_
      refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
        ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩, ab, so, aw, ht, lp, emp,
        trivial, hoom0, hinv0.toUnpinned, by rw [sep_assoc, sep_emp]; exact hm_i,
        fun ret hdr_ev g' so' aw' ht' lp' m_ev hok_ev haig_ev _ _ hret_t _ hm_ev =>
          ⟨hdr_ev, g', so', aw', ht', lp', hok_ev, haig_ev, hret_t,
            by rw [sep_assoc, sep_emp] at hm_ev; exact hm_ev⟩⟩
    obtain ⟨⟨hdr_ev, g', so', aw', ht', lp', hok_ev, haig_ev, hret_t, hm_ev⟩,
        f_ev, hrun_ev⟩ := detOutcome_spec bbCoreAt_moduleOk rfl mem_bbCore_evalProgram hwp_ev
    let res_ev := detOutcome bbCoreModule bvEvalProgramFn ⟨workPtr, ()⟩ m_i
    change interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_i =
      .ok (res_ev.1.1, ()) res_ev.2 at hrun_ev
    change res_ev.1.1 = true → _ at hret_t
    cases hre : res_ev.1.1
    · rw [hre] at hrun_ev
      obtain ⟨_, _, _, hr2, hr0⟩ := bv_solve_bytes_exec_post_init hnd hCore hSolveMem
        hfuel hp_ne hw_ne halign h128 hp_f hw_f hval hm hF (Q := fun r _ => r.1 = 0#64)
        (.evalFail f_i f_ev m_i res_ev.2 cfg hdr_ev ab so' aw' ht' lp' hrun_i hrun_ev
          hc_wb hc_av hok_ev hm_ev fun _ _ _ _ _ => rfl)
      have ⟨h10, _⟩ := hrun_cast hr2; rw [h10] at hr0; cases hr0
    · rw [hre] at hrun_ev hret_t
      obtain ⟨hoom_ev, hinv_ev⟩ := hret_t rfl
      have hso_lt : hdr_ev.root_node.toNat < so'.length := by
        rw [hok_ev.so_len, hinv_ev.nn_eq, hinv_ev.root_eq]; exact hval.root_lt
      have hnd_root := hinv_ev.prefix_ok hoom_ev hdr_ev.root_node.toNat
        (by rw [hinv_ev.nn_eq, hinv_ev.root_eq]; exact hval.root_lt)
      dsimp only [NodeDenotes] at hnd_root
      rw [hinv_ev.root_eq, hp.root_get] at hnd_root
      have hroot_lt : ((so'.getD hdr_ev.root_node.toNat 0#32) >>> 1).toNat <
          hdr_ev.aig_len.toNat := by
        rw [haig_ev.aig_len_eq, hinv_ev.root_eq]; exact hnd_root.1
      by_cases h0 : so'.getD hdr_ev.root_node.toNat 0#32 = 0#32
      · obtain ⟨_, _, _, hr2, hr20⟩ := bv_solve_bytes_exec_post_init hnd hCore hSolveMem
          hfuel hp_ne hw_ne halign h128 hp_f hw_f hval hm hF (Q := fun r _ => r.1 = 20#64)
          (.trivialUnsat f_i f_ev m_i res_ev.2 cfg hdr_ev ab so' aw' ht' lp' hrun_i hrun_ev
            hc_wb hc_av hok_ev hso_lt h0 hm_ev fun _ _ _ _ => rfl)
        have ⟨h10, _⟩ := hrun_cast hr2; rw [h10] at hr20; cases hr20
      · by_cases h1 : so'.getD hdr_ev.root_node.toNat 0#32 = 1#32
        · obtain ⟨_, _, m2, hr2, wO, hwl, htk, hm_wO⟩ := bv_solve_bytes_exec_post_init
            hnd hCore hSolveMem hfuel hp_ne hw_ne halign h128 hp_f hw_f hval hm hF
            (Q := fun _ m2 => ∃ wO : List UInt8, wO.length = workInit.length ∧
              wO.take 8 = Int.toBytes 8 bvTrivialSatMagic.toInt ∧
              (bytes progPtr progBytes ⋆ bytes workPtr wO ⋆ Eq (∅ : Mem 64)) m2)
            (.trivialSat f_i f_ev m_i res_ev.2 cfg hdr_ev ab so' aw' ht' lp' hrun_i hrun_ev
              hc_wb hc_av hok_ev hso_lt h1 hm_ev fun wO _ hwl htk hm2 => ⟨wO, hwl, htk, hm2⟩)
          have ⟨_, hm_eq⟩ := hrun_cast hr2; subst hm_eq
          have hm_wO' : (bytes progPtr progBytes ⋆ bytes workPtr wO) m2 := by
            rw [sep_assoc, eq_empty_eq_emp, sep_emp] at hm_wO; exact hm_wO
          have hl1 := loadBytes_sep_At (by omega : wO.length ≤ 2 ^ 64)
            (by rw [sep_comm]; exact hm_wO')
          have hl2 := loadBytes_sep_At (by omega : workOut.length ≤ 2 ^ 64)
            (by rw [sep_comm]; exact hm')
          rw [hwl] at hl1; rw [hw_len] at hl2; rw [hl1] at hl2
          exact absurd (Option.some.inj hl2 ▸ htk) hnot_triv
        · exact bv_solve_bytes_sat_coi_vals_ge_3456 hfuel hp_ne hw_ne halign h128 hp_f hw_fit2
            hw56 hval hm hF hrun hw_len hm' hrun_i hrun_ev hc_wb hc_av hok_ev haig_ev
            hso_lt hroot_lt h0 h1 hm_ev

/-! ## 2. End-to-End Pairwise `bv_solve_bytes_reloc` & Pure Function `bv_solve_bytes_pure_det` -/

private theorem bv_take8_eq_iff_readU64LE {w : List UInt8} (h8 : 8 ≤ w.length) :
    w.take 8 = Int.toBytes 8 bvTrivialSatMagic.toInt ↔ readU64LE w 0 = bvTrivialSatMagic := by
  have hlw : loadWord64LE w 0 = readU64LE w 0 := loadWord64LE_eq_readU64LE h8
  constructor
  · intro htk
    rw [← hlw]; unfold loadWord64LE; rw [List.drop_zero, htk]
    exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl bvTrivialSatMagic
  · intro hread
    have hlen8 : (w.take 8).length = 8 := by rw [List.length_take]; omega
    have hofInt : BitVec.ofInt 64 (Int.ofBytes (w.take 8)) = bvTrivialSatMagic := by
      have h0 : loadWord64LE w 0 = bvTrivialSatMagic := hlw.trans hread
      simpa [loadWord64LE] using h0
    rw [← toBytes8_ofInt_ofBytes hlen8, hofInt]

/-- **End-to-End Pairwise Placement Invariance for `bv_solve_bytes` on `kbPlanLinkedMod
kissatUnsatPkg`** (handles both `wInit.length < 128` and `128 ≤ wInit.length`, returning exact
equality of `(rc, magic, model)` across any two valid disjoint placements). -/
public theorem bv_solve_bytes_reloc
    {progPtr₁ workPtr₁ progPtr₂ workPtr₂ fuel : BitVec 64}
    {progBytes wInit : List UInt8}
    (hbuf₁ : DetBuffersOk progPtr₁ workPtr₁ progBytes.length wInit.length)
    (hdj₁ : DisjointBytes progPtr₁ progBytes.length workPtr₁ wInit.length)
    (hbuf₂ : DetBuffersOk progPtr₂ workPtr₂ progBytes.length wInit.length)
    (hdj₂ : DisjointBytes progPtr₂ progBytes.length workPtr₂ wInit.length)
    (hw_fit₁ : workPtr₁.toNat + 2 * wInit.length + relocSlack < 2 ^ 64)
    (hw_fit₂ : workPtr₂.toNat + 2 * wInit.length + relocSlack < 2 ^ 64)
    (htot56 : progBytes.length + wInit.length < 2 ^ 56) :
    let M := kbPlanLinkedMod kissatUnsatPkg
    let m₁ := (progBytes.At progPtr₁).union (wInit.At workPtr₁)
    let m₂ := (progBytes.At progPtr₂).union (wInit.At workPtr₂)
    let res₁ := detOutcome M Driver.bv_solve_bytes
      (progPtr₁, BitVec.ofNat 64 progBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit.length, fuel, ()) m₁
    let res₂ := detOutcome M Driver.bv_solve_bytes
      (progPtr₂, BitVec.ofNat 64 progBytes.length, workPtr₂,
        BitVec.ofNat 64 wInit.length, fuel, ()) m₂
    res₁.1 = res₂.1 ∧
    ∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit.length ∧ wOut₂.length = wInit.length ∧
      (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
      (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
      (res₁.1.1 = 10#64 → readU64LE wOut₁ 0 = readU64LE wOut₂ 0) ∧
      (res₁.1.1 = 10#64 → readU64LE wOut₁ 0 ≠ bvTrivialSatMagic →
        extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂) := by
  intro M m₁ m₂ res₁ res₂
  have hreloc : relocSlack = 2 ^ 40 := rfl
  have hdj_m1 := bytes_At_inter_empty hbuf₁.in_fit hbuf₁.work_fit hdj₁
  have hdj_m2 := bytes_At_inter_empty hbuf₂.in_fit hbuf₂.work_fit hdj₂
  have hm₁_b : (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ wInit) m₁ :=
    sep_iff.mpr ⟨_, _, rfl, hdj_m1, rfl, rfl⟩
  have hm₂_b : (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ wInit) m₂ :=
    sep_iff.mpr ⟨_, _, rfl, hdj_m2, rfl, rfl⟩
  by_cases h128 : 128 ≤ wInit.length
  · have hm₁_e : (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ wInit ⋆ (emp : Mem 64 → Prop)) m₁ := by
      rw [sep_assoc, sep_emp]; exact hm₁_b
    have hm₂_e : (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ wInit ⋆ (emp : Mem 64 → Prop)) m₂ := by
      rw [sep_assoc, sep_emp]; exact hm₂_b
    have hSolveMem : Split.bvSolveBytesFn ∈ M.fns := by
      rw [bvSolveBytesFn_eq_driver]; exact driver_bvSolveBytes_mem_kbPlanLinked
    have halign₁ : 64 ∣ workPtr₁.toNat := Nat.dvd_of_mod_eq_zero hbuf₁.work_align
    have halign₂ : 64 ∣ workPtr₂.toNat := Nat.dvd_of_mod_eq_zero hbuf₂.work_align
    have hOv := kbPlanLinked_kissatOverlay (progPtr₁ := progPtr₁) (progPtr₂ := progPtr₂)
      (workPtr₁ := workPtr₁) (workPtr₂ := workPtr₂) (fuel := fuel)
      (progBytes := progBytes) (workInit := wInit) (R₁ := emp) (R₂ := emp)
      hbuf₁.work_ne hbuf₂.work_ne halign₁ halign₂ hw_fit₁ hw_fit₂ (by omega)
    obtain ⟨f₁, f₂, rOut, m₁', m₂', hrun₁, hrun₂, hpost⟩ :=
      bv_solve_bytes_reloc_of_overlay kbPlanLinked_namesNodup kbPlanLinked_bbCore_sub hSolveMem
        hbuf₁.in_ne hbuf₂.in_ne hbuf₁.work_ne hbuf₂.work_ne halign₁ halign₂ h128
        (by have := hbuf₁.in_slack; omega) (by have := hbuf₂.in_slack; omega)
        (by omega) (by omega) htot56 hm₁_e hm₂_e hOv
    have hrun₁' := interpFn_split_to_driver hrun₁
    have hrun₂' := interpFn_split_to_driver hrun₂
    have hd1 : res₁ = ((rOut, ()), m₁') := detOutcome_eq_of_interpFn hrun₁'
    have hd2 : res₂ = ((rOut, ()), m₂') := detOutcome_eq_of_interpFn hrun₂'
    obtain ⟨wO₁, wO₂, hwO1_l, hwO2_l, hmO₁, hmO₂, _, h10_post⟩ := hpost
    have hmO₁' : (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ wO₁) m₁' := by
      rw [sep_assoc, sep_emp] at hmO₁; exact hmO₁
    have hmO₂' : (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ wO₂) m₂' := by
      rw [sep_assoc, sep_emp] at hmO₂; exact hmO₂
    refine ⟨by rw [hd1, hd2], wO₁, wO₂, hwO1_l, hwO2_l,
      by rw [hd1]; exact hmO₁', by rw [hd2]; exact hmO₂', ?_, ?_⟩
    · intro hr10
      have hr10' : rOut = 10#64 := by rw [hd1] at hr10; exact hr10
      obtain ⟨htk8, _⟩ := h10_post hr10'
      apply readU64LE_congr; intro k hk
      have h := congrArg (fun l => l[k]?) htk8
      simpa only [List.getElem?_take, hk, ↓reduceIte, Nat.zero_add] using h
    · intro hr10 hnot_mag
      have hr10' : rOut = 10#64 := by rw [hd1] at hr10; exact hr10
      subst hr10'
      obtain ⟨_, htriv | ⟨kcap, dbs, hk3456, hk_sum, _, h2304_2312, h3456_k, hk_end,
          hlen2376, _, hvals_eq⟩⟩ := h10_post rfl
      · exact absurd ((bv_take8_eq_iff_readU64LE (by omega)).mp htriv.1) hnot_mag
      · have hnot_tk : wO₁.take 8 ≠ Int.toBytes 8 bvTrivialSatMagic.toInt := fun h =>
          hnot_mag ((bv_take8_eq_iff_readU64LE (by omega)).mp h)
        have hvals_ge : 3456 ≤ (readU64LE wO₁ 2368 - workPtr₁).toNat :=
          bv_solve_bytes_sat_vals_ge_3456 hbuf₁.in_ne hbuf₁.work_ne halign₁ h128
            (by have := hbuf₁.in_slack; omega) hw_fit₁ (by omega) hm₁_b hrun₁' hwO1_l hmO₁' hnot_tk
        have hmv_eq : readU64LE wO₁ 2304 = readU64LE wO₂ 2304 := by
          apply readU64LE_congr; intro k hk
          exact h2304_2312 (2304 + k) (by omega) (by omega)
        have hvp_eq : readU64LE wO₁ 2368 - workPtr₁ = readU64LE wO₂ 2368 - workPtr₂ := by
          rw [← loadWord64LE_eq_readU64LE (by omega),
            ← loadWord64LE_eq_readU64LE (by omega)]
          exact hvals_eq
        unfold extractSolverModel; dsimp only; rw [hmv_eq, hvp_eq]
        have hlen_ext : (wO₁.extract (readU64LE wO₂ 2368 - workPtr₂).toNat
              ((readU64LE wO₂ 2368 - workPtr₂).toNat + 2 * (readU64LE wO₂ 2304).toNat)).length =
            (wO₂.extract (readU64LE wO₂ 2368 - workPtr₂).toNat
              ((readU64LE wO₂ 2368 - workPtr₂).toNat + 2 * (readU64LE wO₂ 2304).toNat)).length := by
          simp [List.extract, List.length_take, List.length_drop, hwO1_l, hwO2_l]
        apply List.ext_getElem?; intro k
        by_cases hk : k < (wO₁.extract (readU64LE wO₂ 2368 - workPtr₂).toNat
            ((readU64LE wO₂ 2368 - workPtr₂).toNat + 2 * (readU64LE wO₂ 2304).toNat)).length
        · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlen_ext ▸ hk)]
          simp only [List.extract, List.getElem_take, List.getElem_drop]
          have hoff_lt : (readU64LE wO₂ 2368 - workPtr₂).toNat + k < wInit.length := by
            simp only [List.extract, List.length_take, List.length_drop, hwO1_l] at hk; omega
          have hoff_ge : 3456 ≤ (readU64LE wO₂ 2368 - workPtr₂).toNat + k := by
            rw [← hvp_eq]; omega
          have heq : wO₁[(readU64LE wO₂ 2368 - workPtr₂).toNat + k]? =
              wO₂[(readU64LE wO₂ 2368 - workPtr₂).toNat + k]? := by
            by_cases hlt_k : (readU64LE wO₂ 2368 - workPtr₂).toNat + k < kcap
            · exact h3456_k _ hoff_ge hlt_k
            · exact hk_end _ (by omega) hoff_lt
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
          exact heq
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · have hwlt : wInit.length < 128 := by omega
    have hal1 : workPtr₁.toNat % 8 = 0 := by have := hbuf₁.work_align; omega
    have hal2 : workPtr₂.toNat % 8 = 0 := by have := hbuf₂.work_align; omega
    have hd1 : res₁ = ((0#64, ()), m₁) := bv_solve_bytes_lt128_eq hal1 hwlt
    have hd2 : res₂ = ((0#64, ()), m₂) := bv_solve_bytes_lt128_eq hal2 hwlt
    refine ⟨by rw [hd1, hd2], wInit, wInit, rfl, rfl,
      by rw [hd1]; exact hm₁_b, by rw [hd2]; exact hm₂_b,
      fun _ => rfl, fun h _ => by rw [hd1] at h; cases h⟩

/-- **Placement-Independent Pure Function `F` for `bv_solve_bytes` (`bv_solve_bytes_pure_det`):**
There exists a pure mathematical function `F(progBytes, wInit, fuel) = (rc, magic, model)` such
that executing `bv_solve_bytes` on `kbPlanLinkedMod kissatUnsatPkg` at ANY valid disjoint aligned
placement (with `workPtr + 2 * wInit.length + 2^40 < 2^64`) returns `F ⟨(progBytes, wInit, fuel),
hfit⟩` bit-for-bit on return code, trivial-SAT magic word, and extracted SAT model bytes. -/
public theorem bv_solve_bytes_pure_det :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 // x.1.length + x.2.1.length < 2 ^ 56 } →
        BitVec 64 × BitVec 64 × List UInt8,
      ∀ (progBytes wInit : List UInt8) (fuel progPtr workPtr : BitVec 64)
        (hfit : progBytes.length + wInit.length < 2 ^ 56),
        DetBuffersOk progPtr workPtr progBytes.length wInit.length →
        DisjointBytes progPtr progBytes.length workPtr wInit.length →
        workPtr.toNat + 2 * wInit.length + relocSlack < 2 ^ 64 →
        (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
            (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
              BitVec.ofNat 64 wInit.length, fuel, ())
            ((progBytes.At progPtr).union (wInit.At workPtr))
         let wOut := (Mem.loadBytes res.2 workPtr wInit.length).getD []
         let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
         let model := if res.1.1 == 10#64 then
             if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
           else []
         (res.1.1, magic, model)) = F ⟨(progBytes, wInit, fuel), hfit⟩ := by
  let InTy := { x : List UInt8 × List UInt8 × BitVec 64 // x.1.length + x.2.1.length < 2 ^ 56 }
  let Valid : InTy → BitVec 64 × BitVec 64 → Prop := fun x p =>
    DetBuffersOk p.1 p.2 x.1.1.length x.1.2.1.length ∧
    DisjointBytes p.1 x.1.1.length p.2 x.1.2.1.length ∧
    p.2.toNat + 2 * x.1.2.1.length + relocSlack < 2 ^ 64
  let Obs : InTy → BitVec 64 × BitVec 64 → BitVec 64 × BitVec 64 × List UInt8 := fun x p =>
    let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (p.1, BitVec.ofNat 64 x.1.1.length, p.2, BitVec.ofNat 64 x.1.2.1.length, x.1.2.2, ())
      ((x.1.1.At p.1).union (x.1.2.1.At p.2))
    let wOut := (Mem.loadBytes res.2 p.2 x.1.2.1.length).getD []
    let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
    let model := if res.1.1 == 10#64 then
        if magic == bvTrivialSatMagic then [] else extractSolverModel p.2 wOut
      else []
    (res.1.1, magic, model)
  have hcanon : ∀ x : InTy, ∃ p : BitVec 64 × BitVec 64, Valid x p := by
    rintro ⟨⟨progBytes, wInit, fuel⟩, hfit⟩
    dsimp only at hfit
    have hreloc : relocSlack = 2 ^ 40 := rfl
    let pNat := 64
    let wNat := ((64 + progBytes.length + 63) / 64) * 64
    refine ⟨(BitVec.ofNat 64 pNat, BitVec.ofNat 64 wNat), ?_⟩
    have hp_toNat : (BitVec.ofNat 64 pNat).toNat = 64 := by decide
    have hw_toNat : (BitVec.ofNat 64 wNat).toNat = wNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hp_ne : BitVec.ofNat 64 pNat ≠ 0#64 := by decide
    have hw_ne : BitVec.ofNat 64 wNat ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [hw_toNat, BitVec.toNat_zero] at this; omega
    dsimp only [Valid]
    refine ⟨DetBuffersOk.ofFields hp_ne hw_ne (by rw [hw_toNat]; exact Nat.mul_mod_left _ 64)
        (by rw [hp_toNat]; omega) (by rw [hw_toNat]; omega) (by omega),
      Or.inr (Or.inr (Or.inl (by rw [hp_toNat, hw_toNat]; omega))), by rw [hw_toNat]; omega⟩
  have hinv : ∀ x p₁ p₂, Valid x p₁ → Valid x p₂ → Obs x p₁ = Obs x p₂ := by
    rintro ⟨⟨progBytes, wInit, fuel⟩, hfit⟩ ⟨pp1, wp1⟩ ⟨pp2, wp2⟩ ⟨hb1, hd1, hf1⟩ ⟨hb2, hd2, hf2⟩
    dsimp only at hfit hb1 hd1 hf1 hb2 hd2 hf2
    obtain ⟨hrc, wO1, wO2, hl1, hl2, hm1, hm2, hmag, hmod⟩ :=
      bv_solve_bytes_reloc (fuel := fuel) hb1 hd1 hb2 hd2 hf1 hf2 hfit
    have hload1 : (Mem.loadBytes (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
        (pp1, BitVec.ofNat 64 progBytes.length, wp1, BitVec.ofNat 64 wInit.length, fuel, ())
        ((progBytes.At pp1).union (wInit.At wp1))).2 wp1 wInit.length).getD [] = wO1 := by
      have hl := loadBytes_sep_At (by rw [hl1]; have := hb1.work_fit; omega)
        (by rw [sep_comm]; exact hm1)
      rw [hl1] at hl; rw [hl]; rfl
    have hload2 : (Mem.loadBytes (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
        (pp2, BitVec.ofNat 64 progBytes.length, wp2, BitVec.ofNat 64 wInit.length, fuel, ())
        ((progBytes.At pp2).union (wInit.At wp2))).2 wp2 wInit.length).getD [] = wO2 := by
      have hl := loadBytes_sep_At (by rw [hl2]; have := hb2.work_fit; omega)
        (by rw [sep_comm]; exact hm2)
      rw [hl2] at hl; rw [hl]; rfl
    have hrc1 : (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
        (pp1, BitVec.ofNat 64 progBytes.length, wp1, BitVec.ofNat 64 wInit.length, fuel, ())
        ((progBytes.At pp1).union (wInit.At wp1))).1.1 =
        (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
          (pp2, BitVec.ofNat 64 progBytes.length, wp2, BitVec.ofNat 64 wInit.length, fuel, ())
          ((progBytes.At pp2).union (wInit.At wp2))).1.1 := congrArg Prod.fst hrc
    dsimp only [Obs]
    rw [hload1, hload2, hrc1]
    by_cases h10 : (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
        (pp2, BitVec.ofNat 64 progBytes.length, wp2, BitVec.ofNat 64 wInit.length, fuel, ())
        ((progBytes.At pp2).union (wInit.At wp2))).1.1 = 10#64
    · have h10_1 : (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
          (pp1, BitVec.ofNat 64 progBytes.length, wp1, BitVec.ofNat 64 wInit.length, fuel, ())
          ((progBytes.At pp1).union (wInit.At wp1))).1.1 = 10#64 := hrc1.trans h10
      have hmag_eq := hmag h10_1
      simp only [h10, beq_self_eq_true, ↓reduceIte, hmag_eq]
      by_cases htr : readU64LE wO2 0 = bvTrivialSatMagic
      · simp [htr]
      · have htr1 : readU64LE wO1 0 ≠ bvTrivialSatMagic := by rw [hmag_eq]; exact htr
        have hbeq : (readU64LE wO2 0 == bvTrivialSatMagic) = false :=
          beq_eq_false_iff_ne.mpr htr
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hmod h10_1 htr1]
    · have hbeq : ((detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
          (pp2, BitVec.ofNat 64 progBytes.length, wp2, BitVec.ofNat 64 wInit.length, fuel, ())
          ((progBytes.At pp2).union (wInit.At wp2))).1.1 == 10#64) = false :=
        beq_eq_false_iff_ne.mpr h10
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F, hF⟩ := detFunc_of_reloc Valid Obs hcanon hinv
  exact ⟨F, fun progBytes wInit fuel progPtr workPtr hfit hbuf hdj hwfit =>
    hF ⟨(progBytes, wInit, fuel), hfit⟩ (progPtr, workPtr) ⟨hbuf, hdj, hwfit⟩⟩

end LeanQbe.T.Examples.FastInterp

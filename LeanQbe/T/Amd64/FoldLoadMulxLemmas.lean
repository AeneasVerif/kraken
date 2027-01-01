/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.FoldLoadMulx
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Amd64.BlockLayoutLemmas
import LeanQbe.T.BlockLayoutTarget
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Amd64.FoldLoadMulxSnippetsVecLemmas
import LeanQbe.T.Amd64.FoldLoadMulxSnippetsGprLemmas
import LeanQbe.T.Amd64.FoldLoadMulxHostLemmas

/-!
# SysV x86-64 `foldLoadMulxDirs` Composed Soundness (`Amd64/FoldLoadMulxLemmas`)

Assembles `foldTarget`, `foldLayoutHostSpec`, and the four composed soundness theorems
`x64_lowerFn_layout_fold_{tables,tables_ro,gen,}_correct` for `foldLoadMulxDirs ∘ x64LayoutDirs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std LeanQbe.T LeanQbe.T.BlockLayout Kraken.X64
open Kraken (Labels)

/-! ## 7. `foldTarget`, `foldLayoutHostSpec`, and Composed Soundness Theorems -/

@[reducible] private noncomputable def foldFramePreds : FramePreds foldMach where
  RetAddr sp ra m := match ra with
    | .real a => x64FramePreds.RetAddr sp a m
    | .mid _ _ => False
  raReg s ra := match ra with
    | .real a => x64FramePreds.raReg s a
    | .mid _ _ => False
  spEntry := x64FramePreds.spEntry
  spOk := x64FramePreds.spOk
  Saved sp ra ns m := match ra with
    | .real a => x64FramePreds.Saved sp a ns m
    | .mid _ _ => False
  CsFrame sp ra ns savedVals m := match ra with
    | .real a => x64FramePreds.CsFrame sp a ns savedVals m
    | .mid _ _ => False

private theorem foldFrameSpec :
    FrameSpec foldMach x64Frame x64Gpr.condReads foldFramePreds where
  sp_disj := x64Target.frameSpec.spec.sp_disj
  scratch_disj := x64Target.frameSpec.spec.scratch_disj
  cs_disj := x64Target.frameSpec.spec.cs_disj
  ra_disj := x64Target.frameSpec.spec.ra_disj
  argRegs_nodup := x64Target.frameSpec.spec.argRegs_nodup
  retRegs_nodup := x64Target.frameSpec.spec.retRegs_nodup
  retAddr_region a ra m hra := by
    cases ra with
    | real a' => exact x64Target.frameSpec.spec.retAddr_region a a' m hra
    | mid _ _ => exact False.elim hra
  raReg_of_raRegs s s' ra hreg hra := by
    cases ra with
    | real a' => exact x64Target.frameSpec.spec.raReg_of_raRegs s s' a' hreg hra
    | mid _ _ => exact False.elim hra
  slots_le_frameSize := x64Target.frameSpec.spec.slots_le_frameSize
  spOk_frame := x64Target.frameSpec.spec.spOk_frame
  spEntry_call := x64Target.frameSpec.spec.spEntry_call
  labelAddr_eq := @foldOrigProg_labelAddr_eq
  label_spec := @foldOrigProg_label_spec
  prologue_spec {hf k ns s ra G post} hra hsp hbd hmem := by
    cases ra with
    | mid _ _ => exact False.elim hra
    | real a' =>
      exact fold_lift_nonfold_fallsTo (noFold_emitClean (x64PrologueIns_nofold ns))
        (fun {h k' post'} => x64Target.frameSpec.spec.prologue_spec hra hsp hbd hmem)
  epilogue_spec {hf k ns s ra G post} hsp hbd hmem := by
    cases ra with
    | mid _ _ =>
      dsimp only [foldFramePreds] at hmem
      rcases sep_iff.mp hmem with ⟨_, _, _, _, hf', _⟩; exact False.elim hf'
    | real a' =>
      exact fold_lift_nonfold_fallsTo (noFold_emitClean (x64EpilogueIns_nofold ns))
        (fun {h k' post'} => x64Target.frameSpec.spec.epilogue_spec hsp hbd hmem)
  slotSt_spec hns hsp hmem :=
    fold_lift_nonfold_fallsTo (noFold_emitClean (x64SlotStIns_nofold _ _))
      (fun {h k' post'} => x64Target.frameSpec.spec.slotSt_spec hns hsp hmem)
  slotLd_spec hns hsp hmem :=
    fold_lift_ok_fallsTo (Or.inr (x64SlotLdIns_pure _ _))
      (fun {h k' post'} => x64Target.frameSpec.spec.slotLd_spec hns hsp hmem)
  canonAbi_spec ht hr hgr :=
    fold_lift_nonfold_fallsTo (noFold_emitClean (x64CanonAbiIns_nofold _ _))
      (fun {h k' post'} => x64Target.frameSpec.spec.canonAbi_spec ht hr hgr)
  call_spec {hf k sym s G post} hc hmem hcont := by
    refine fold_lift_nonfold_run hc (by simp [emitClean])
      (noFold_emitClean (noFoldI_cons rfl noFoldI_nil)) fun hiff hc' _ hend => ?_
    refine x64Target.frameSpec.spec.call_spec hc' hmem fun s' hsp hfr hra hm => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [foldMach] at hcont ⊢
    exact hcont s' hsp hfr (by rw [hend]; exact hra) (by rw [hend]; exact hm)
  exitJmp_spec {hf k sym s post} hc hcont := by
    refine fold_lift_nonfold_run hc (by simp [emitClean])
      (noFold_emitClean (noFoldI_cons rfl noFoldI_nil)) fun hiff hc' _ _ => ?_
    refine x64Target.frameSpec.spec.exitJmp_spec hc' fun s' hfr hm => ?_
    exact Eventually.done _ ((hiff _).mpr (hcont s' hfr hm))
  ret_spec {hf k s ra R post} hc hra hmem hcont := by
    cases ra with
    | mid _ _ => exact False.elim hra
    | real a' =>
      refine fold_lift_nonfold_run hc (by simp [emitClean])
        (noFold_emitClean (noFoldI_cons rfl noFoldI_nil)) fun hiff hc' _ _ => ?_
      refine x64Target.frameSpec.spec.ret_spec hc' hra hmem fun s' hkg hkv hsp hm => ?_
      exact Eventually.done _ ((hiff _).mpr (hcont s' hkg hkv hsp hm))
  enterFn_spec {fn hf k nslots saved s ra G post} hfn hra hsp hnd hcs hbd hmem := by
    cases hfn
    cases ra with
    | mid _ _ => exact False.elim hra
    | real a' =>
      exact fold_lift_nonfold_fallsTo (noFold_emitClean (x64PushPrologueIns_nofold nslots saved))
        (fun {h k' post'} => x64Target.frameSpec.spec.enterFn_spec rfl hra hsp hnd hcs hbd hmem)
  leaveFn_spec {fn hf k nslots saved s0 s ra G post} hfn hnd hcs hsp hbd hmem := by
    cases hfn
    cases ra with
    | mid _ _ =>
      dsimp only [foldFramePreds] at hmem
      rcases sep_iff.mp hmem with ⟨_, _, _, _, h1, _⟩
      rcases sep_iff.mp h1 with ⟨_, _, _, _, _, hf'⟩
      exact False.elim hf'
    | real a' =>
      exact fold_lift_nonfold_fallsTo (noFold_emitClean (x64PopEpilogueIns_nofold nslots saved))
        (fun {h k' post'} => x64Target.frameSpec.spec.leaveFn_spec rfl hnd hcs hsp hbd hmem)
  callIdxReg_disj := x64Target.frameSpec.spec.callIdxReg_disj
  callTable_spec {hf k tblName r idx s G post} hr hc hidx hmem hcont := by
    cases hr
    refine fold_lift_nonfold_run hc (by simp [x64CallTable, x64CallTableIns, emitClean])
      (noFold_emitClean (noFoldI_cons rfl (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil))))
      fun hiff hc' _ hend => ?_
    refine x64Target.frameSpec.spec.callTable_spec rfl hc' hidx hmem fun s' hsp hfr hra hm => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [foldMach] at hcont ⊢
    exact hcont s' hsp hfr (by rw [hend]; exact hra) (by rw [hend]; exact hm)
  preCallVzero_spec hvz := nomatch hvz
  epilogueVzero_spec hvz := by
    cases hvz
    obtain ⟨vClob, hft⟩ := x64Target.frameSpec.spec.epilogueVzero_spec rfl
    exact ⟨vClob, fun {_ _ _ _} =>
      fold_lift_nonfold_fallsTo (noFold_emitClean (noFoldI_cons rfl noFoldI_nil)) (fun
        {_ _ _} => hft)⟩
  roAddr_spec {fn hf k rd sym s post} hfn hns hnsp hc hcont := by
    cases hfn
    refine fold_lift_nonfold_run hc (by simp [x64SymAddr, emitClean])
      (noFold_emitClean (noFoldI_cons rfl noFoldI_nil)) fun hiff hc' _ hend => ?_
    refine x64Target.frameSpec.spec.roAddr_spec rfl hns hnsp hc' fun s' hq hfr => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [foldMach] at hcont ⊢
    rw [← hend]; exact hcont s' hq hfr
  spOff_spec hfn hrd hsp := by
    cases hfn
    exact fold_lift_nonfold_fallsTo (noFold_emitClean (x64SpOffIns_nofold _ _))
      (fun {h k' post'} => x64Target.frameSpec.spec.spOff_spec rfl hrd hsp)
  spFrame_aligned := x64Target.frameSpec.spec.spFrame_aligned
  callIndReg_disj := x64Target.frameSpec.spec.callIndReg_disj
  callInd_spec {fn hf k r s G post} hr hfn hc hmem hcont := by
    cases hr; cases hfn
    refine fold_lift_nonfold_run hc (by simp [x64CallReg, emitClean])
      (noFold_emitClean (noFoldI_cons rfl noFoldI_nil)) fun hiff hc' _ hend => ?_
    refine x64Target.frameSpec.spec.callInd_spec rfl rfl hc' hmem fun s' hsp hfr hra hm => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [foldMach] at hcont ⊢
    exact hcont s' hsp hfr (by rw [hend]; exact hra) (by rw [hend]; exact hm)
  fnAddr_spec {fn hf k rd sym s post} hfn hns hnsp hc hcont := by
    cases hfn
    refine fold_lift_nonfold_run hc (by simp [x64SymAddr, emitClean])
      (noFold_emitClean (noFoldI_cons rfl noFoldI_nil)) fun hiff hc' _ hend => ?_
    refine x64Target.frameSpec.spec.fnAddr_spec rfl hns hnsp hc' fun s' hq hfr => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [foldMach] at hcont ⊢
    rw [← hend]; exact hcont s' hq hfr

@[reducible] private noncomputable def foldFrameTarget : FrameTarget foldMach x64Frame
  x64Gpr.condReads where
  toFramePreds := foldFramePreds
  spec := foldFrameSpec

private theorem foldVecSpec :
    VecTarget foldMach x64Vec x64Gpr.condReads x64Frame.sp x64Scratch foldFrameTarget.spOk where
  vecScratch_disj := x64Target.vecSpec.vecScratch_disj
  vecArgRegs_nodup := x64Target.vecSpec.vecArgRegs_nodup
  vecRetRegs_nodup := x64Target.vecSpec.vecRetRegs_nodup
  abiVec_slot := x64Target.vecSpec.abiVec_slot
  vmov_spec := fold_lift_nonfold_fallsTo (noFold_emitClean (x64VmovIns_nofold _ _ _))
    x64Target.vecSpec.vmov_spec
  vmovi_spec hv hns := by
    dsimp only [x64Vec, x64Vmovi, emitCleanOpt] at hv
    rw [Option.map_eq_some_iff] at hv; obtain ⟨is0, his, rfl⟩ := hv
    exact fold_lift_nonfold_fallsTo (noFold_emitClean (x64VmoviIns_nofold his))
      (x64Target.vecSpec.vmovi_spec (by
        dsimp only [x64Vec, x64Vmovi, emitCleanOpt]; rw [his]; rfl) hns)
  vslotSt_spec hns hsp hmem :=
    fold_lift_nonfold_fallsTo (noFold_emitClean (x64VslotStIns_nofold _ _ _))
      (x64Target.vecSpec.vslotSt_spec hns hsp hmem)
  vslotLd_spec hns hsp hmem :=
    fold_lift_nonfold_fallsTo (noFold_emitClean (x64VslotLdIns_nofold _ _ _))
      (x64Target.vecSpec.vslotLd_spec hns hsp hmem)
  vop_spec hop h1 h2 h3 h4 h5 h6 :=
    fold_lift_ok_pair_fallsTo hop (fun _ _ ho => Or.inl (x64VopIns_nofold ho))
      (x64Target.vecSpec.vop_spec hop h1 h2 h3 h4 h5 h6)
  vload_spec hld h1 h2 h3 :=
    fold_lift_ok_pair_fallsTo hld (fun _ _ ho => Or.inl (x64VloadIns_nofold ho))
      (x64Target.vecSpec.vload_spec hld h1 h2 h3)
  vstore_spec hst h1 h2 h3 h4 :=
    fold_lift_ok_pair_fallsTo hst (fun _ _ ho => Or.inl (x64VstoreIns_nofold ho))
      (x64Target.vecSpec.vstore_spec hst h1 h2 h3 h4)
  vffmaMem_spec hfn hc h1 h2 h3 h4 h5 h6 h7 h8 := by
    cases hfn
    exact fold_lift_ok_pair_fallsTo hc (fun _ _ ho => Or.inl (x64EmitFmaMemIns_nofold ho))
      (x64Target.vecSpec.vffmaMem_spec rfl hc h1 h2 h3 h4 h5 h6 h7 h8)
  vfcvtMem_spec hfn hc h1 h2 h3 h4 := by
    cases hfn
    exact fold_lift_ok_pair_fallsTo hc (fun _ _ ho => Or.inl (x64EmitVfcvtMemIns_nofold ho))
      (x64Target.vecSpec.vfcvtMem_spec rfl hc h1 h2 h3 h4)
  fcmpJcc_spec hfn hfj hc hlab h1 h2 h3 h4 hcont := by
    cases hfn
    dsimp only [x64EmitF64CmpJcc, emitCleanPair] at hfj
    rw [Option.map_eq_some_iff] at hfj; obtain ⟨⟨is0, cl0⟩, his, hfj⟩ := hfj; cases hfj
    obtain ⟨hne, hnf⟩ := x64EmitF64CmpJccIns_nofold his
    exact fold_lift_nonfold_branch (vClob := x64VecScratch) _ hc (by simpa [emitClean] using hne)
      (noFold_emitClean hnf) hlab hcont fun hc' hlab' hcont' =>
        x64Target.vecSpec.fcmpJcc_spec rfl (by
          dsimp only [x64EmitF64CmpJcc, emitCleanPair]; rw [his]; rfl)
          hc' hlab' h1 h2 h3 h4 hcont'

private theorem foldGprSpec : GprTarget foldMach x64Gpr x64Scratch where
  negCond_reads := x64Target.gprSpec.negCond_reads
  negCond_eval := x64Target.gprSpec.negCond_eval
  clearFlags_spec := fold_lift_nonfold_fallsTo (noFold_emitClean (noFoldI_cons rfl noFoldI_nil))
    x64Target.gprSpec.clearFlags_spec
  mov_spec := fold_lift_nonfold_fallsTo (noFold_emitClean (noFoldI_cons rfl noFoldI_nil))
    x64Target.gprSpec.mov_spec
  movi_spec :=
    fold_lift_nonfold_fallsTo (noFold_emitClean (noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil))
    x64Target.gprSpec.movi_spec
  setcc_spec hns := fold_lift_nonfold_fallsTo (noFold_emitClean (isFoldCandI_setccOnly _ _))
    (x64Target.gprSpec.setcc_spec hns)
  jmp_spec {hf k j l s post} hc hlab hcont := by
    obtain ⟨j', hlab', hj'⟩ := fold_labelAddr_inv hlab
    refine fold_lift_nonfold_run hc (by simp [x64Gpr, emitClean])
      (noFold_emitClean (noFoldI_cons rfl noFoldI_nil)) fun hiff hc' _ _ => ?_
    refine x64Target.gprSpec.jmp_spec hc' hlab' fun s' hfr hm => ?_
    exact Eventually.done _ ((hiff _).mpr
      (by dsimp only [foldMach] at hj' ⊢; rw [← hj']; exact hcont s' hfr hm))
  jcc_spec hc hlab hcont :=
    fold_lift_nonfold_branch (vClob := []) _ hc (by simp [x64Gpr, emitClean])
      (noFold_emitClean (noFoldI_cons rfl noFoldI_nil)) hlab hcont fun hc' hlab' hcont' =>
        x64Target.gprSpec.jcc_spec hc' hlab' hcont'
  jnzGpr_spec hc hlab hns hgr hcont :=
    fold_lift_nonfold_branch (vClob := []) _ hc (by simp [x64Gpr, x64JnzGpr, emitClean])
      (noFold_emitClean (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil))) hlab hcont
      fun hc' hlab' hcont' => x64Target.gprSpec.jnzGpr_spec hc' hlab' hns hgr hcont'
  op_spec hop h1 h2 h3 h4 := fold_lift_ok_pair_fallsTo hop (fun _ _ ho => x64OpIns_ok ho)
    (x64Target.gprSpec.op_spec hop h1 h2 h3 h4)
  load_spec hld h1 h2 h3 :=
    fold_lift_ok_pair_fallsTo hld (fun _ _ ho => Or.inr (x64LoadIns_pure ho))
    (x64Target.gprSpec.load_spec hld h1 h2 h3)
  store_spec hst h1 h2 h3 :=
    fold_lift_ok_pair_fallsTo hst (fun _ _ ho => Or.inl (x64StoreIns_nofold ho))
    (x64Target.gprSpec.store_spec hst h1 h2 h3)
  opZ_spec hfn := nomatch hfn
  load_zero32 hz := fun hld h1 h2 h3 =>
    fold_lift_ok_pair_fallsTo hld (fun _ _ ho => Or.inr (x64LoadIns_pure ho))
      (x64Target.gprSpec.load_zero32 hz hld h1 h2 h3)
  load_zext hz := fun hld h1 h2 h3 =>
    fold_lift_ok_pair_fallsTo hld (fun _ _ ho => Or.inr (x64LoadIns_pure ho))
      (x64Target.gprSpec.load_zext hz hld h1 h2 h3)
  op_zero32 hz hop h1 h2 h3 h4 h5 :=
    fold_lift_ok_pair_fallsTo hop (fun _ _ ho => x64OpIns_ok ho)
      (x64Target.gprSpec.op_zero32 hz hop h1 h2 h3 h4 h5)
  testOp_spec ht h1 h2 h3 h4 :=
    fold_lift_ok_pair_fallsTo ht (fun _ _ ho => Or.inl (x64TestOpIns_nofold ho))
      (x64Target.gprSpec.testOp_spec ht h1 h2 h3 h4)
  cmpMem_spec hcm h1 h2 h3 h4 :=
    fold_lift_ok_pair_fallsTo hcm (fun _ _ ho => Or.inl (x64CmpMemIns_nofold ho))
      (x64Target.gprSpec.cmpMem_spec hcm h1 h2 h3 h4)
  testMem_spec htm h1 h2 h3 h4 :=
    fold_lift_ok_pair_fallsTo htm (fun _ _ ho => Or.inl (x64TestMemIns_nofold ho))
      (x64Target.gprSpec.testMem_spec htm h1 h2 h3 h4)
  loadSext_spec hls h1 h2 h3 :=
    fold_lift_ok_pair_fallsTo hls (fun _ _ ho => Or.inl (x64LoadSextIns_nofold ho))
      (x64Target.gprSpec.loadSext_spec hls h1 h2 h3)
  cmpZeroJcc_spec hcm := nomatch hcm
  testJcc_spec htj hc hlab hns hgr hcont := by
    dsimp only [x64Gpr, x64TestJcc, emitCleanPair] at htj
    rw [Option.map_eq_some_iff] at htj; obtain ⟨⟨is0, cl0⟩, his, htj⟩ := htj; cases htj
    obtain ⟨hne, hnf⟩ := x64TestJccIns_nofold his
    exact fold_lift_nonfold_branch (vClob := []) _ hc (by simpa [emitClean] using hne)
      (noFold_emitClean hnf) hlab hcont fun hc' hlab' hcont' =>
        x64Target.gprSpec.testJcc_spec (by
          dsimp only [x64Gpr, x64TestJcc, emitCleanPair]; rw [his]; rfl)
          hc' hlab' hns hgr hcont'
  aluMem_spec ham h1 h2 h3 h4 h5 :=
    fold_lift_ok_pair_fallsTo ham (fun _ _ ho => Or.inl (x64AluMemIns_nofold ho))
      (x64Target.gprSpec.aluMem_spec ham h1 h2 h3 h4 h5)
  aluMem_zero32 hz := fun ham h1 h2 h3 h4 h5 =>
    fold_lift_ok_pair_fallsTo ham (fun _ _ ho => Or.inl (x64AluMemIns_nofold ho))
      (x64Target.gprSpec.aluMem_zero32 hz ham h1 h2 h3 h4 h5)
  jnzMem_spec hjm hc hlab h1 h2 h3 hcont := by
    dsimp only [x64Gpr, x64JnzMem, emitCleanPair] at hjm
    rw [Option.map_eq_some_iff] at hjm; obtain ⟨⟨is0, cl0⟩, his, hjm⟩ := hjm; cases hjm
    obtain ⟨hne, hnf⟩ := x64JnzMemIns_nofold his
    exact fold_lift_nonfold_branch (vClob := []) _ hc (by simpa [emitClean] using hne)
      (noFold_emitClean hnf) hlab hcont fun hc' hlab' hcont' =>
        x64Target.gprSpec.jnzMem_spec (by
          dsimp only [x64Gpr, x64JnzMem, emitCleanPair]; rw [his]; rfl)
          hc' hlab' h1 h2 h3 hcont'
  rmwMem_spec hrm h1 h2 h3 h4 h5 :=
    fold_lift_ok_pair_fallsTo hrm (fun _ _ ho => Or.inl (x64RmwMemIns_nofold ho))
      (x64Target.gprSpec.rmwMem_spec hrm h1 h2 h3 h4 h5)
  leaArith_spec hla h1 h2 h3 h4 h5 :=
    fold_lift_ok_pair_fallsTo hla (fun _ _ ho => Or.inl (x64LeaArithIns_nofold ho))
      (x64Target.gprSpec.leaArith_spec hla h1 h2 h3 h4 h5)
  leaArith_zero32 hz := fun hla h1 h2 h3 h4 h5 =>
    fold_lift_ok_pair_fallsTo hla (fun _ _ ho => Or.inl (x64LeaArithIns_nofold ho))
      (x64Target.gprSpec.leaArith_zero32 hz hla h1 h2 h3 h4 h5)
  jnzGprInv_spec hfn hc hlab hns hgr hcont := by
    cases hfn
    exact fold_lift_nonfold_branch (vClob := []) _ hc (by simp [x64JnzGpr, emitClean])
      (noFold_emitClean (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil))) hlab hcont
      fun hc' hlab' hcont' => x64Target.gprSpec.jnzGprInv_spec rfl hc' hlab' hns hgr hcont'
  op_boolFlag_spec hbf hop h1 h2 h3 h4 :=
    fold_lift_ok_pair_fallsTo hop (fun _ _ ho => x64OpIns_ok ho)
      (x64Target.gprSpec.op_boolFlag_spec hbf hop h1 h2 h3 h4)
  op_cmpFlags_spec hcf hop h1 h2 h3 h4 :=
    fold_lift_ok_pair_fallsTo hop (fun _ _ ho => x64OpIns_ok ho)
      (x64Target.gprSpec.op_cmpFlags_spec hcf hop h1 h2 h3 h4)
  op_aluZero_spec haz hcl hop h1 h2 h3 h4 :=
    fold_lift_ok_pair_fallsTo hop (fun _ _ ho => x64OpIns_ok ho)
      (x64Target.gprSpec.op_aluZero_spec haz hcl hop h1 h2 h3 h4)
  testOp_boolFlag_spec htf := fun hcl hco ht h1 h2 h3 h4 =>
    fold_lift_ok_pair_fallsTo ht (fun _ _ ho => Or.inl (x64TestOpIns_nofold ho))
      (x64Target.gprSpec.testOp_boolFlag_spec htf hcl hco ht h1 h2 h3 h4)
  testMem_boolFlag_spec htf := fun hcl hco htm h1 h2 h3 h4 =>
    fold_lift_ok_pair_fallsTo htm (fun _ _ ho => Or.inl (x64TestMemIns_nofold ho))
      (x64Target.gprSpec.testMem_boolFlag_spec htf hcl hco htm h1 h2 h3 h4)
  cmpMem_flags_spec hcf hcm h1 h2 h3 h4 :=
    fold_lift_ok_pair_fallsTo hcm (fun _ _ ho => Or.inl (x64CmpMemIns_nofold ho))
      (x64Target.gprSpec.cmpMem_flags_spec hcf hcm h1 h2 h3 h4)
  loadZextIdx_spec hld := nomatch hld
  loadZextIdx_zero32 _ := fun hld => nomatch hld
  loadZextIdx_zext _ := fun hld => nomatch hld
  loadSextZextIdx_spec hls := nomatch hls
  storeZextIdx_spec hst := nomatch hst
  leaArithZext_spec hla := nomatch hla
  moviDeadFlags?_spec hfn := by
    cases hfn
    exact fold_lift_nonfold_fallsTo (x64MoviDeadFlags_nofold _ _)
      (x64Target.gprSpec.moviDeadFlags?_spec rfl)
  shiftAlu_spec hsa := nomatch hsa
  shiftAlu_zero32 _ := fun hsa => nomatch hsa
  shiftCmp_spec hsc := nomatch hsc
  shiftCmp_flags_spec _ hsc := nomatch hsc
  setcc_zext hz := fun hns =>
    fold_lift_nonfold_fallsTo (noFold_emitClean (isFoldCandI_setccOnly _ _))
      (x64Target.gprSpec.setcc_zext hz hns)
  op_zext hz hop h1 h2 h3 h4 :=
    fold_lift_ok_pair_fallsTo hop (fun _ _ ho => x64OpIns_ok ho)
      (x64Target.gprSpec.op_zext hz hop h1 h2 h3 h4)
  testOp_zext hz := fun ht h1 h2 h3 h4 =>
    fold_lift_ok_pair_fallsTo ht (fun _ _ ho => Or.inl (x64TestOpIns_nofold ho))
      (x64Target.gprSpec.testOp_zext hz ht h1 h2 h3 h4)
  cmpMem_zext hz := fun hcm h1 h2 h3 h4 =>
    fold_lift_ok_pair_fallsTo hcm (fun _ _ ho => Or.inl (x64CmpMemIns_nofold ho))
      (x64Target.gprSpec.cmpMem_zext hz hcm h1 h2 h3 h4)
  testMem_zext hz := fun htm h1 h2 h3 h4 =>
    fold_lift_ok_pair_fallsTo htm (fun _ _ ho => Or.inl (x64TestMemIns_nofold ho))
      (x64Target.gprSpec.testMem_zext hz htm h1 h2 h3 h4)
  shiftCmp_zext _ := fun hsc => nomatch hsc
  mulHi_spec hfn := nomatch hfn
  storeScr_spec hfn hst h1 h2 h3 h4 := by
    cases hfn
    exact fold_lift_nonfold_fallsTo (x64StoreScr_nofold hst)
      (x64Target.gprSpec.storeScr_spec rfl hst h1 h2 h3 h4)
  storeZextIdxScr_spec hfn := nomatch hfn
  loadScr_spec hfn hld h1 h2 h3 h4 := by
    cases hfn
    have hld' := hld
    dsimp only [x64LoadScr] at hld'
    rw [Option.map_eq_some_iff] at hld'; obtain ⟨⟨is0, cl0⟩, his, hld'⟩ := hld'; cases hld'
    exact fold_lift_ok_fallsTo (Or.inr (x64LoadIns_pure his))
      (x64Target.gprSpec.loadScr_spec rfl hld h1 h2 h3 h4)
  loadZextIdxScr_spec hfn := nomatch hfn
  opScr_spec hfn hop h1 h2 h3 h4 h5 := by
    cases hfn
    obtain ⟨is0, rfl, hok⟩ := x64OpScr_ok hop
    exact fold_lift_ok_fallsTo hok (x64Target.gprSpec.opScr_spec rfl hop h1 h2 h3 h4 h5)
  ccmp_spec hfn := nomatch hfn
  selectNeg_spec hfn := nomatch hfn
  cmpZeroMemJcc_spec hfn := nomatch hfn
  cmpZeroMemZextIdxJcc_spec hfn := nomatch hfn
  opZ_zext _ hfn := nomatch hfn
  bitfield_spec hfn := nomatch hfn
  selectExt_spec hfn := nomatch hfn
  shiftInvAlu_spec hfn := nomatch hfn
  shiftTest_spec hfn := nomatch hfn
  shiftCmnZero_spec hfn := nomatch hfn
  cmnImmZero_spec hfn := nomatch hfn
  shiftCmnNegEqNe_spec _ hfn := nomatch hfn

private theorem foldGprSpecExt : GprTargetExt foldMach x64Gpr x64Scratch where
  cmpMemZextIdx_spec hcm := nomatch hcm
  cmpMemZextIdx_flags_spec _ hcm := nomatch hcm
  cmpMemZextIdx_zext _ := fun hcm => nomatch hcm
  widenZextCmp_aluMem_none := x64Target.gprSpecExt.widenZextCmp_aluMem_none
  op_sub_zext32 hw := fun h1 h2 h3 h4 hop h5 =>
    fold_lift_ok_pair_fallsTo hop (fun _ _ ho => x64OpIns_ok ho)
      (x64Target.gprSpecExt.op_sub_zext32 hw h1 h2 h3 h4 hop h5)
  opScr_sub_zext32 hw := fun hfn h1 h2 h3 h4 hop h5 h6 => by
    cases hfn
    obtain ⟨is0, rfl, hok⟩ := x64OpScr_ok hop
    exact fold_lift_ok_fallsTo hok
      (x64Target.gprSpecExt.opScr_sub_zext32 hw rfl h1 h2 h3 h4 hop h5 h6)
  opAddrScr_sub_zext32 hw := fun hfn h1 h2 h3 h4 hop h5 h6 h7 => by
    cases hfn
    have hop' := hop; dsimp only [x64OpAddrScr] at hop'
    rw [Option.map_eq_some_iff] at hop'; obtain ⟨⟨c0, cl0, s0⟩, hscr, hop'⟩ := hop'; cases hop'
    obtain ⟨is0, rfl, hok⟩ := x64OpScr_ok hscr
    exact fold_lift_ok_fallsTo hok
      (x64Target.gprSpecExt.opAddrScr_sub_zext32 hw rfl h1 h2 h3 h4 hop h5 h6 h7)
  storeAddrScr_spec hfn := nomatch hfn
  storeZextIdxAddrScr_spec hfn := nomatch hfn
  loadAddrScr_spec hfn := nomatch hfn
  loadZextIdxAddrScr_spec hfn := nomatch hfn
  opAddrScr_spec hfn hop h1 h2 h3 h4 h5 h6 := by
    cases hfn
    have hop' := hop; dsimp only [x64OpAddrScr] at hop'
    rw [Option.map_eq_some_iff] at hop'; obtain ⟨⟨c0, cl0, s0⟩, hscr, hop'⟩ := hop'; cases hop'
    obtain ⟨is0, rfl, hok⟩ := x64OpScr_ok hscr
    exact fold_lift_ok_fallsTo hok
      (x64Target.gprSpecExt.opAddrScr_spec rfl hop h1 h2 h3 h4 h5 h6)
  leaArithScr_spec hfn := nomatch hfn
  leaArithZextScr_spec hfn := nomatch hfn
  shiftAlu_scrReg_spec _ hsa := nomatch hsa
  opAddrScr_aluZero_spec hfn haz hcl hop h1 h2 h3 h4 h5 h6 := by
    cases hfn
    have hop' := hop; dsimp only [x64OpAddrScr] at hop'
    rw [Option.map_eq_some_iff] at hop'; obtain ⟨⟨c0, cl0, s0⟩, hscr, hop'⟩ := hop'; cases hop'
    obtain ⟨is0, rfl, hok⟩ := x64OpScr_ok hscr
    exact fold_lift_ok_fallsTo hok
      (x64Target.gprSpecExt.opAddrScr_aluZero_spec rfl haz hcl hop h1 h2 h3 h4 h5 h6)
  cmpMemAddrScr_spec hfn hcm h1 h2 h3 h4 h5 h6 := by
    cases hfn
    exact fold_lift_nonfold_fallsTo (x64CmpMemAddrScr_nofold hcm)
      (x64Target.gprSpecExt.cmpMemAddrScr_spec rfl hcm h1 h2 h3 h4 h5 h6)
  cmpMemZextIdxAddrScr_spec hfn := nomatch hfn
  loadSextAddrScr_spec hfn := nomatch hfn
  loadSextZextIdxAddrScr_spec hfn := nomatch hfn
  mulAdd_spec hfn := nomatch hfn
  testMemZextIdx_spec hfn htm h1 h2 h3 h4 h5 h6 h7 h8 := by
    cases hfn
    exact fold_lift_ok_pair_fallsTo htm (fun _ _ ho => Or.inl (x64TestMemZextIdxIns_nofold ho))
      (x64Target.gprSpecExt.testMemZextIdx_spec rfl htm h1 h2 h3 h4 h5 h6 h7 h8)
  testMemZextIdx_boolFlag_spec htf := fun hfn hcl hco htm h1 h2 h3 h4 h5 h6 h7 h8 => by
    cases hfn
    exact fold_lift_ok_pair_fallsTo htm (fun _ _ ho => Or.inl (x64TestMemZextIdxIns_nofold ho))
      (x64Target.gprSpecExt.testMemZextIdx_boolFlag_spec htf rfl hcl hco htm h1 h2 h3 h4 h5 h6 h7
        h8)
  testMemZextIdx_zext hz := fun hfn htm h1 h2 h3 h4 h5 h6 h7 h8 => by
    cases hfn
    exact fold_lift_ok_pair_fallsTo htm (fun _ _ ho => Or.inl (x64TestMemZextIdxIns_nofold ho))
      (x64Target.gprSpecExt.testMemZextIdx_zext hz rfl htm h1 h2 h3 h4 h5 h6 h7 h8)
  testOpScr_spec hfn hto h1 h2 h3 h4 h5 := by
    cases hfn
    have hto' := hto; dsimp only [x64TestOpScr] at hto'
    rw [Option.map_eq_some_iff] at hto'; obtain ⟨⟨is0, cl0, s0⟩, his, hto'⟩ := hto'; cases hto'
    exact fold_lift_nonfold_fallsTo (noFold_emitClean (x64TestOpScrIns_nofold his))
      (x64Target.gprSpecExt.testOpScr_spec rfl hto h1 h2 h3 h4 h5)
  testMemScr_spec hfn htm h1 h2 h3 h4 h5 := by
    cases hfn
    have htm' := htm; dsimp only [x64TestMemScr] at htm'
    rw [Option.map_eq_some_iff] at htm'; obtain ⟨⟨is0, cl0, s0⟩, his, htm'⟩ := htm'; cases htm'
    exact fold_lift_nonfold_fallsTo (noFold_emitClean (x64TestMemScrIns_nofold his))
      (x64Target.gprSpecExt.testMemScr_spec rfl htm h1 h2 h3 h4 h5)

@[reducible] private noncomputable def foldTarget : Target where
  toIsa := x64Target.toIsa
  mach := foldMach
  gprSpec := foldGprSpec
  frameSpec := foldFrameTarget
  vecSpec := foldVecSpec
  gprSpecExt := foldGprSpecExt

/-! ### 7a. `foldTarget` ↔ `x64Target` Contract Transports -/

private theorem fold_defined_iff {hf : FoldHost} {l : Sym} :
    foldTarget.Defined hf l ↔ x64Target.Defined hf.base l := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hbase, _, _, _⟩ := foldOrigProg_single_step hk rfl
    exact ⟨baseIdxOf hf k, hbase⟩
  · rintro ⟨j, hj⟩
    by_cases hlt : j < hf.k0
    · exact ⟨j, by rw [foldOrigProg_get_lt hlt]; exact hj⟩
    · by_cases hmid : j < hf.k0 + (foldLoadMulxDirs hf.origCode).length
      · have hplt : j - hf.k0 < (foldLoadMulxDirs hf.origCode).length := by omega
        have hgetP : ((foldChunks hf.origCode).flatMap FoldChunk.out)[j - hf.k0]? = some
          (.label l) := by
          rw [foldChunks_out]
          have := List.isInfixAt_iff_getElem?.mp hf.hInfix (j - hf.k0) hplt
          rw [show hf.k0 + (j - hf.k0) = j by omega, hj] at this
          simpa [List.getElem?_eq_getElem hplt] using this.symm
        obtain ⟨off, hoff, _, hgetO⟩ := mapFoldPos_label_preimage _ hgetP
        rw [foldChunks_orig] at hoff hgetO
        exact ⟨hf.k0 + off, by
          rw [foldOrigProg_get_mid (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]
          exact hgetO⟩
      · exact ⟨hf.k0 + hf.origCode.length + (j - (hf.k0 + (foldLoadMulxDirs hf.origCode).length)),
        by
          rw [foldOrigProg_get_gt (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            show hf.k0 + (foldLoadMulxDirs hf.origCode).length +
              (j - (hf.k0 + (foldLoadMulxDirs hf.origCode).length)) = j by omega]
          exact hj⟩

private theorem fold_labelsUnique {hf : FoldHost} (hu : x64Target.LabelsUnique hf.base) :
    foldTarget.LabelsUnique hf := by
  intro i j l hi hj
  obtain ⟨hbi, _, _, _⟩ := foldOrigProg_single_step hi rfl
  obtain ⟨hbj, _, _, _⟩ := foldOrigProg_single_step hj rfl
  have hbeq : baseIdxOf hf i = baseIdxOf hf j := hu _ _ l hbi hbj
  by_cases hi0 : i < hf.k0
  · by_cases hj0 : j < hf.k0
    · simp only [baseIdxOf, hi0, hj0, ↓reduceIte] at hbeq; exact hbeq
    · simp only [baseIdxOf, hi0, hj0, ↓reduceIte] at hbeq; omega
  · by_cases hj0 : j < hf.k0
    · simp only [baseIdxOf, hi0, hj0, ↓reduceIte] at hbeq; omega
    · by_cases him : i < hf.k0 + hf.origCode.length
      · by_cases hjm : j < hf.k0 + hf.origCode.length
        · have hi_o : hf.origCode[i - hf.k0]? = some (.label l) := by
            rwa [foldOrigProg_get_mid (by omega) (by omega)] at hi
          have hj_o : hf.origCode[j - hf.k0]? = some (.label l) := by
            rwa [foldOrigProg_get_mid (by omega) (by omega)] at hj
          have hu_out : ∀ a b : Nat,
              (foldLoadMulxDirs hf.origCode)[a]? = some (.label l) →
              (foldLoadMulxDirs hf.origCode)[b]? = some (.label l) → a = b := fun a b ha hb => by
            have ha' : a < (foldLoadMulxDirs hf.origCode).length :=
              (List.getElem?_eq_some_iff.mp ha).1
            have hb' : b < (foldLoadMulxDirs hf.origCode).length :=
              (List.getElem?_eq_some_iff.mp hb).1
            have h1 := List.isInfixAt_iff_getElem?.mp hf.hInfix a ha'
            have h2 := List.isInfixAt_iff_getElem?.mp hf.hInfix b hb'
            rw [List.getElem?_eq_getElem ha'] at ha; rw [List.getElem?_eq_getElem hb'] at hb
            have := hu (hf.k0 + a) (hf.k0 + b) l (by rw [h1, ha]) (by rw [h2, hb]); omega
          have hle1 := filterMap_foldLabel_le1 (xs := foldLoadMulxDirs hf.origCode) (l := l) hu_out
          rw [foldLoadMulxDirs_filterMap_label] at hle1
          by_cases heq : i - hf.k0 = j - hf.k0
          · omega
          · have hge2 := filterMap_foldLabel_ge2 hi_o hj_o heq; omega
        · have hbi_lt := baseIdxOf_lt_origCode_bound hf him
          obtain ⟨_, hbj_gt⟩ := foldAddrOf_gt (hf := hf) (idx := j) (by omega)
          omega
      · by_cases hjm : j < hf.k0 + hf.origCode.length
        · have hbj_lt := baseIdxOf_lt_origCode_bound hf hjm
          obtain ⟨_, hbi_gt⟩ := foldAddrOf_gt (hf := hf) (idx := i) (by omega)
          omega
        · obtain ⟨_, hbi_gt⟩ := foldAddrOf_gt (hf := hf) (idx := i) (by omega)
          obtain ⟨_, hbj_gt⟩ := foldAddrOf_gt (hf := hf) (idx := j) (by omega)
          omega

private theorem x64_fnSpecGen_of_fold_real {hf : FoldHost} {ro? : Option RoState} {a : Int64}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (h : foldTarget.FnSpecGen hf ro? (.real a) spec n nX) :
    x64Target.FnSpecGen hf.base ro? a spec n nX := by
  cases ro? <;> (
    intro args m Q X hsp s ra R hargs hra hspE hmem
    refine x64_of_eventually_fold hf ?_
    have hev := h args m Q X hsp s (.real ra) R hargs hra hspE hmem
    refine eventually_bind hev fun st hst => Eventually.done _ ?_
    rcases st with ⟨d, pc⟩
    rcases hst with ⟨hpc, rest⟩ |
        ⟨sym', cs', xs', m', hX, hdef, hpc, has, hsp', ra', n', F, hnX, hle, hra', hm'⟩
    · cases hpc; exact Or.inl ⟨rfl, rest⟩
    · cases hpc
      cases ra' with
      | mid _ _ => exact False.elim hra'
      | real ra'' =>
        exact Or.inr ⟨sym', cs', xs', m', hX, fold_defined_iff.mp hdef, rfl, has, hsp', ra'', n', F,
          hnX, hle, hra', hm'⟩)

private theorem fold_fnSpecGen_of_x64_real {hf : FoldHost} {ro? : Option RoState} {a : Int64}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (h : x64Target.FnSpecGen hf.base ro? a spec n nX) :
    foldTarget.FnSpecGen hf ro? (.real a) spec n nX := by
  cases ro? <;> (
    intro args m Q X hsp s ra R hargs hra hspE hmem
    cases ra with
    | mid _ _ => exact False.elim hra
    | real ra' =>
      have hev := eventually_fold_of_x64 hf (h args m Q X hsp s ra' R hargs hra hspE hmem)
      refine eventually_bind hev fun st hst => Eventually.done _ ?_
      rcases st with ⟨d, pc⟩
      cases pc with
      | mid _ _ => exact False.elim hst
      | real a' =>
        rcases hst with ⟨hpc, rest⟩ |
            ⟨sym', cs', xs', m', hX, hdef, hpc, has, hsp', ra'', n', F, hnX, hle, hra', hm'⟩
        · exact Or.inl ⟨congrArg FoldAddr.real hpc, rest⟩
        · exact Or.inr ⟨sym', cs', xs', m', hX, fold_defined_iff.mpr hdef,
            congrArg FoldAddr.real hpc, has, hsp', .real ra'', n', F, hnX, hle, hra', hm'⟩)

private theorem fold_tablesOk_of_x64 {hf : FoldHost} {tables : List CallTable}
    (h : x64Target.TablesOk hf.base tables) : foldTarget.TablesOk hf tables := by
  intro tbl htbl i f hi
  dsimp only [foldTarget, foldMach] at ⊢
  intro s
  have hev := eventually_fold_of_x64 hf (h tbl htbl i f hi s)
  refine eventually_bind hev fun st hst => Eventually.done _ ?_
  rcases st with ⟨d, pc⟩
  cases pc with
  | mid _ _ => exact False.elim hst
  | real a => exact ⟨congrArg FoldAddr.real hst.1, hst.2.1, hst.2.2⟩

private theorem fold_roAddrOk_of_x64 {hf : FoldHost} {ro : RoState}
    (h : x64Target.RoAddrOk hf.base ro) : foldTarget.RoAddrOk hf ro := h

private theorem fold_codeAddrOk_of_x64 {hf : FoldHost} {ro : RoState}
    (h : x64Target.CodeAddrOk hf.base ro) : foldTarget.CodeAddrOk hf ro := h

private theorem fold_codeSpecOk_of_x64 {hf : FoldHost} {ro : RoState} {Ψ : CodeSpecEnv}
    {b nX : Nat} (h : x64Target.CodeSpecOk hf.base ro Ψ b nX) :
    foldTarget.CodeSpecOk hf ro Ψ b nX := fun p as bs =>
  fold_fnSpecGen_of_x64_real (h p as bs)

/-! ### 7b. `foldLayoutHostSpec` & Main Composed Theorems (`x64LayoutDirs` + `foldLoadMulxDirs`) -/

private theorem fold_label_addr_succ (hf : FoldHost) (j : Nat) (l : Sym)
    (hj : (foldMach.prog hf)[j]? = some (.label l)) :
    foldMach.addrOf hf (j + 1) = foldMach.addrOf hf j := by
  obtain ⟨hbase, _, ha0, ha1⟩ := foldOrigProg_single_step hj rfl
  letI := hf.base
  have hs := Host.addrOf_succ (k := baseIdxOf hf j) hbase
  have hsz0 : Host.layout.size (baseIdxOf hf j) = 0 := by
    dsimp only [Kraken.Layout.size]; rw [hbase]
  rw [hsz0] at hs
  dsimp only [foldMach, x64Mach] at ha0 ha1 ⊢
  rw [ha1, ha0]; simpa using congrArg FoldAddr.real hs

private theorem fold_jmp_step_eventually (hf : FoldHost) {idx : Nat} {l : Sym}
    (hget : (foldOrigProg hf)[idx]? = some (x64MkJmp l))
    {s : MachineData} {post : FoldState → Prop}
    (hcont : Eventually (foldMach.step hf) post ⟨s, foldMach.labelAddr hf l⟩) :
    Eventually (foldMach.step hf) post ⟨s, foldMach.addrOf hf idx⟩ := by
  have hinf : [x64MkJmp l].IsInfixAt (foldOrigProg hf) idx :=
    List.isInfixAt_iff_getElem?.mpr fun i hi => by
      cases i with | zero => simpa using hget | succ _ => simp at hi
  refine fold_lift_nonfold_run hinf (by simp)
    (fun d hd => by simp only [List.mem_singleton] at hd; subst hd; rfl) fun hiff hc' _ _ => ?_
  have hgetB : hf.base.prog[baseIdxOf hf idx]? = some (x64MkJmp l) := by
    simpa using List.isInfixAt_iff_getElem?.mp hc' 0 Nat.zero_lt_one
  letI := hf.base
  have hinfB : [x64MkJmp l].IsInfixAt Host.prog (baseIdxOf hf idx) :=
    List.isInfixAt_iff_getElem?.mpr fun i hi => by
      cases i with | zero => simpa using hgetB | succ _ => simp at hi
  refine eventually_bind (Host.eventually_of_interp (d := x64MkJmp l) (p := []) hinfB
      (post := fun st => st = ⟨s, Labels.label! l⟩) ?_) fun st hst => by
    rw [hst]; exact Eventually.done _ ((hiff _).mpr hcont)
  dsimp only [x64MkJmp, Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!]
  have hadd : ∀ a b : Int64, a + (b - a) = b := fun a b => by
    apply Int64.toBitVec.inj
    simp [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.add_comm a.toBitVec, BitVec.sub_add_cancel]
  simp only [Kraken.Effects.All, hadd, Int64.ofBitVec_toBitVec]

private theorem fold_jcc_step_eventually (hf : FoldHost) {idx : Nat} {cc : CondCode} {l : Sym}
    (hget : (foldOrigProg hf)[idx]? = some (x64MkCond cc l))
    {s : MachineData} {post : FoldState → Prop}
    (ht : cc.interp s.status = true →
      Eventually (foldMach.step hf) post ⟨s, foldMach.labelAddr hf l⟩)
    (hf' : cc.interp s.status = false →
      Eventually (foldMach.step hf) post ⟨s, foldMach.addrOf hf (idx + 1)⟩) :
    Eventually (foldMach.step hf) post ⟨s, foldMach.addrOf hf idx⟩ := by
  have hinf : [x64MkCond cc l].IsInfixAt (foldOrigProg hf) idx :=
    List.isInfixAt_iff_getElem?.mpr fun i hi => by
      cases i with | zero => simpa using hget | succ _ => simp at hi
  refine fold_lift_nonfold_run hinf (by simp)
    (fun d hd => by simp only [List.mem_singleton] at hd; subst hd; rfl) fun hiff hc' _ hend => ?_
  have hgetB : hf.base.prog[baseIdxOf hf idx]? = some (x64MkCond cc l) := by
    simpa using List.isInfixAt_iff_getElem?.mp hc' 0 Nat.zero_lt_one
  letI := hf.base
  have hinfB : [x64MkCond cc l].IsInfixAt Host.prog (baseIdxOf hf idx) :=
    List.isInfixAt_iff_getElem?.mpr fun i hi => by
      cases i with | zero => simpa using hgetB | succ _ => simp at hi
  refine eventually_bind (Host.eventually_of_interp (d := x64MkCond cc l) (p := []) hinfB
      (post := fun st =>
        st = ⟨s,
          if cc.interp s.status then Labels.label! l else Host.addrOf (baseIdxOf hf idx + 1)⟩) ?_)
    fun st hst => by
      rw [hst]
      cases hcc : cc.interp s.status
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Eventually.done _ ((hiff _).mpr (by
          dsimp only [foldMach] at hend hf' ⊢
          simp only [List.length_singleton] at hend
          rw [← hend]; exact hf' hcc))
      · simp only [↓reduceIte]
        exact Eventually.done _ ((hiff _).mpr (ht hcc))
  dsimp only [x64MkCond, Directive.interp, Instr.interp, Operation.interp]
  cases cc.interp s.status <;> rfl

private theorem foldSimBaseOps (hl : LayoutHost foldTarget x64LayoutOps) (post : FoldState → Prop) :
    SimBaseOps x64LayoutOps x64CodeSem x64InsStraight x64BrCondEval
      (fun j s => Eventually (foldMach.step hl.base) post ⟨s, foldMach.addrOf hl.base (hl.k0 + j)⟩)
      (fun l s => Eventually (foldMach.step hl.base) post ⟨s, foldMach.labelAddr hl.base l⟩)
      hl.origCode hl.mapIdx where
  hp2 := hl.hp2
  hp3 := hl.hp3
  hp4 := hl.hp4
  reaches := fun {_ _} hr {_} hcont => reaches_base_of hl (fun _ => rfl) fold_label_addr_succ
    (fun {_ _} hget {_ _} hc => fold_jmp_step_eventually hl.base hget hc) hr hcont
  jmpBase := fun {_ _} hnew {_} hcont =>
    fold_jmp_step_eventually hl.base (base_getElem?_of_newCode hl hnew) hcont
  condBase := fun {j _ _} hnew {_} ht hf' =>
    fold_jcc_step_eventually hl.base (base_getElem?_of_newCode hl hnew) ht fun hfb => by
      rw [show hl.k0 + j + 1 = hl.k0 + (j + 1) from by omega]
      exact hf' hfb
  lblIff := fun {_ _} hjl {_} => by
    rw [labelAddr_of_newCode hl (fun _ => rfl) hjl]
  straightBase := fun {j ins} hnew hstr {h1 _ i s _ _} hi1 hi2 hnext => by
    have hfold_d : (foldOrigProg hl.base)[hl.k0 + j]? = some (.instr ins) :=
      base_getElem?_of_newCode hl hnew
    have hdp : x64DirPure (.instr ins) = true := by
      cases ins <;> exact hstr
    refine Eventually.step _ _
      (origProg_pure_step hfold_d hdp (Kraken.Executable.labels hl.base.base.exe)
        (h1.addrOf i) (h1.addrOf (i + 1)) s
        (fun ms => Eventually (foldMach.step hl.base) post ms) ?_)
      (fun _ h => h)
    dsimp only [x64CodeSem, Directive.interp, Instr.interp, Kraken.Effects.All] at hi1 hi2 ⊢
    have hstep_post : ∀ s',
        Eventually (foldMach.step hl.base) post ⟨s', foldMach.addrOf hl.base (hl.k0 + (j + 1))⟩ →
        Eventually (foldMach.step hl.base) post ⟨s', foldMach.addrOf hl.base (hl.k0 + j + 1)⟩ :=
      fun _ h => by rwa [show hl.k0 + j + 1 = hl.k0 + (j + 1) from by omega]
    cases ins with
    | avx addr_sz _ _ =>
      letI : AddressSize := .mk addr_sz
      exact x64AvxOpPure_zip hstr s _ _ _ hi1 hi2 fun s' ha hb => hstep_post s' (hnext s' ha hb)
    | regular addr_sz _ _ =>
      letI : AddressSize := .mk addr_sz
      exact x64OpStraightPure_zip hstr s _ _ _ hi1 hi2 fun s' ha hb =>
        hstep_post s' (hnext s' ha hb)

@[reducible] private def emptyFoldHost (h : Host) : FoldHost where
  base := h
  origCode := []
  k0 := 0
  hk0 := Nat.zero_le _
  hInfix := ⟨h.prog, by simp [foldLoadMulxDirs, foldLoadMulxDirsAux]⟩

private theorem emptyFoldHost_addrOf (h : Host) (m : Nat) :
    foldMach.addrOf (emptyFoldHost h) m = .real (@Host.addrOf h m) := by
  simp [foldMach, foldAddrOf, foldChunks, foldChunksAux, mapFoldPos]

private theorem fold_layout_lift_fallsTo (hl : LayoutHost foldTarget x64LayoutOps)
    {k : Nat} {c : List Directive}
    {gClob : List Reg64} {vClob : List RegMm} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : FoldState → Prop}
    (hnl : Rega.NoLab foldTarget.toIsa c)
    (hspec : ∀ (h : FoldHost) (k' : Nat) (post' : FoldState → Prop),
      foldMach.FallsTo x64Gpr.condReads h k' c gClob vClob fClob s Q post') :
    (layoutMach foldTarget x64LayoutOps trapPadDir).FallsTo x64Gpr.condReads hl k c gClob vClob
      fClob s Q post :=
  fun hc hcont =>
    sim_lift_fallsTo x64SimEnv (foldSimBaseOps hl post) hl.hlen hl.hrel
      (LayoutRun := fun idx s' =>
        Eventually (foldMach.step hl.base) post ⟨s', layoutAddrOf hl idx⟩)
      (fun hlt _ hr => by rwa [layoutAddrOf_of_le hl (Nat.le_of_lt hlt)])
      (fun hle _ hr => by rwa [← layoutAddrOf_of_le hl hle])
      hnl (noLab_infix_origProg_of x64LayoutOps_law (fun _ => rfl) trapPadDir hl hnl hc)
      (fun hkle => origProg_infix_at trapPadDir hl hkle hc)
      (P := fun s' => Q s' ∧ x64Mach.Frame x64Gpr.condReads s s' gClob vClob fClob)
      (fun s' hp => hcont s' hp.1 hp.2)
      fun h post' hc0 hci => by
        let hf := emptyFoldHost h
        have hci' : c.IsInfixAt (foldMach.prog hf) 0 := by
          simpa [foldMach, foldOrigProg, hf, foldLoadMulxDirs, foldLoadMulxDirsAux] using hc0
        have hev := hspec hf 0 (FoldPost post') hci' fun s' hq hfr => by
          change Eventually (foldMach.step hf) (FoldPost post')
            ⟨s', foldMach.addrOf hf (0 + c.length)⟩
          rw [emptyFoldHost_addrOf h (0 + c.length)]
          exact eventually_fold_of_x64 hf (hci s' ⟨hq, hfr⟩)
        change Eventually (foldMach.step hf) (FoldPost post') ⟨s, foldMach.addrOf hf 0⟩ at hev
        rw [emptyFoldHost_addrOf h 0] at hev
        exact x64_of_eventually_fold hf hev

private theorem fold_layout_lift_branch (vClob : List RegMm)
    (hl : LayoutHost foldTarget x64LayoutOps) {k j : Nat} {l : Sym} {c : List Directive}
    {fClob : FlagMask} (vb : Bool) {s : MachineData} {post : FoldState → Prop}
    (hnl : Rega.NoLab foldTarget.toIsa c)
    (hc : c.IsInfixAt (BlockLayout.origProg trapPadDir hl) k)
    (hlab : foldMach.labelAddr hl.base l = layoutAddrOf hl j)
    (hcont : ∀ s', foldMach.Frame x64Gpr.condReads s s' x64Scratch vClob fClob →
      foldMach.mem s' = foldMach.mem s →
      (vb = true → (layoutMach foldTarget x64LayoutOps trapPadDir).Run hl j s' post) ∧
      (vb = false → (layoutMach foldTarget x64LayoutOps trapPadDir).Run hl (k + c.length) s' post))
    (hspec : ∀ (h : FoldHost) (k' j' : Nat) (post' : FoldState → Prop),
      c.IsInfixAt (foldMach.prog h) k' →
      foldMach.labelAddr h l = foldMach.addrOf h j' →
      (∀ s', foldMach.Frame x64Gpr.condReads s s' x64Scratch vClob fClob →
        foldMach.mem s' = foldMach.mem s →
        (vb = true → foldMach.Run h j' s' post') ∧
        (vb = false → foldMach.Run h (k' + c.length) s' post')) →
      foldMach.Run h k' s post') :
    (layoutMach foldTarget x64LayoutOps trapPadDir).Run hl k s post :=
  sim_lift_branch x64SimEnv (foldSimBaseOps hl post) hl.hlen hl.hrel
    (LayoutRun := fun idx s' =>
      Eventually (foldMach.step hl.base) post ⟨s', layoutAddrOf hl idx⟩)
    (fun hlt _ hr => by rwa [layoutAddrOf_of_le hl (Nat.le_of_lt hlt)])
    (fun hle _ hr => by rwa [← layoutAddrOf_of_le hl hle])
    vb hnl (noLab_infix_origProg_of x64LayoutOps_law (fun _ => rfl) trapPadDir hl hnl hc)
    (fun hkle => origProg_infix_at trapPadDir hl hkle hc)
    (Fr := fun s' => x64Mach.Frame x64Gpr.condReads s s' x64Scratch vClob fClob ∧ s'.dmem = s.dmem)
    (fun _ _ h1 h2 => h1.2.trans h2.2.symm)
    (fun s' hfr ht => by rw [hlab]; exact (hcont s' hfr.1 hfr.2).1 ht)
    (fun s' hfr hf' => (hcont s' hfr.1 hfr.2).2 hf')
    fun h j' post' hc0 hlab0 hci => by
      let hf := emptyFoldHost h
      have hci' : c.IsInfixAt (foldMach.prog hf) 0 := by
        simpa [foldMach, foldOrigProg, hf, foldLoadMulxDirs, foldLoadMulxDirsAux] using hc0
      have hlab' : foldMach.labelAddr hf l = foldMach.addrOf hf j' := by
        rw [emptyFoldHost_addrOf h j']
        exact congrArg FoldAddr.real hlab0
      have hev := hspec hf 0 j' (FoldPost post') hci' hlab' fun s' hfr hm =>
        ⟨fun ht => by
           change Eventually (foldMach.step hf) (FoldPost post') ⟨s', foldMach.addrOf hf j'⟩
           rw [emptyFoldHost_addrOf h j']
           exact eventually_fold_of_x64 hf ((hci s' ⟨hfr, hm⟩).1 ht),
         fun hf' => by
           change Eventually (foldMach.step hf) (FoldPost post')
             ⟨s', foldMach.addrOf hf (0 + c.length)⟩
           rw [emptyFoldHost_addrOf h (0 + c.length)]
           exact eventually_fold_of_x64 hf ((hci s' ⟨hfr, hm⟩).2 hf')⟩
      change Eventually (foldMach.step hf) (FoldPost post') ⟨s, foldMach.addrOf hf 0⟩ at hev
      rw [emptyFoldHost_addrOf h 0] at hev
      exact x64_of_eventually_fold hf hev

private def foldLayoutHostSpec (hcl : Rega.LabelClean x64Target.toIsa) :
    LayoutHostSpec foldTarget x64LayoutOps where
  opsLaw := x64LayoutOps_law
  labelClean := hcl
  opZ_none := rfl
  mkLabel_eq _ := rfl
  padDir := trapPadDir
  padDir_noLab := rfl
  label_addr_succ := fold_label_addr_succ
  lift_fallsTo := fun {hl} => fold_layout_lift_fallsTo hl
  lift_branch := fun {hl} => fold_layout_lift_branch [] hl
  lift_branch_vec := fun {_} _ {hl} => fold_layout_lift_branch x64VecScratch hl
  call_single sym := ⟨.instr (x64CallI sym), rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  ret_single := ⟨.instr x64RetI, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  exitJmp_single _ := ⟨rfl, fun h => by cases h⟩
  callTable_not_reloc := by
    intro r hr tblName; cases hr
    refine ⟨.instr (x64SymAddrI tblName .r10), ?_, rfl, rfl, fun h => by cases h⟩
    simp [foldTarget, x64Target, x64Isa, x64Frame, x64CallTable, x64CallTableIns, emitClean]
  roAddr_not_reloc := by
    intro _ hfn rd sym _ _; cases hfn
    refine ⟨.instr (x64SymAddrI sym rd), ?_, rfl, rfl, fun h => by cases h⟩
    simp [foldTarget, x64Target, x64Isa, x64Frame, x64SymAddr, emitClean]
  callInd_not_reloc := by
    intro _ _ hr hfn; cases hr; cases hfn
    refine ⟨.instr (x64CallRegI .rax), ?_, rfl, rfl, fun h => by cases h⟩
    simp [foldTarget, x64Target, x64Isa, x64Frame, x64CallReg, emitClean]
  fnAddr_not_reloc := by
    intro _ hfn rd sym _ _; cases hfn
    refine ⟨.instr (x64SymAddrI sym rd), ?_, rfl, rfl, fun h => by cases h⟩
    simp [foldTarget, x64Target, x64Isa, x64Frame, x64SymAddr, emitClean]

private def mkLayoutFoldHost (host : x64Mach.Host) (hints : x64Target.toIsa.Hints)
    (E : Rega.Ext) (tables : List CallTable) (f : Fn) {origCode : List Directive} {k₀ : Nat}
    (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (foldLoadMulxDirs (x64LayoutDirs origCode)).IsInfixAt (x64Mach.prog host) k₀) :
    FoldHost where
  base := host
  origCode := x64LayoutDirs origCode
  k0 := k₀
  hInfix := hc
  hk0 := by
    have hmem1 := x64LayoutDirs_label_mem_of_mem origCode f.name (lowerFn_entry_label_mem hl)
    have hne := foldLoadMulxDirs_ne_nil_of_ne_nil (ds := x64LayoutDirs origCode)
      (fun hemp => by rw [hemp] at hmem1; cases hmem1)
    rcases hc with ⟨tl, htl⟩
    have hlen := congrArg List.length htl
    have hpos : 0 < (foldLoadMulxDirs (x64LayoutDirs origCode)).length :=
      Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hne)
    dsimp only [x64Mach] at hlen ⊢
    simp only [List.length_append, List.length_drop] at hlen
    omega

/-- **Main x86-64 `foldLoadMulxDirs ∘ x64LayoutDirs` soundness theorem (with call tables).** -/
public theorem x64_lowerFn_layout_fold_tables_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (foldLoadMulxDirs (x64LayoutDirs origCode)).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E tables ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n)
    (htables : x64Target.TablesOk host tables) :
    x64Target.FnSpec host f.name (Func.spec Γ f.body) n nX := by
  let hf := mkLayoutFoldHost host hints E tables f hl hc
  exact x64_fnSpecGen_of_fold_real <|
    layoutDirs_lowerFn_tables_correct (foldLayoutHostSpec hcl) hf hints E tables f Γ n nX bound
      hwf hl (origCode_infix_foldOrigProg hf) (fold_labelsUnique hu) hfr hn
      (fun g as bs hg => ⟨fold_fnSpecGen_of_x64_real (hcal g as bs hg).1, (hcal g as bs hg).2⟩)
      (fun g hg => ⟨fold_defined_iff.mpr (hex g hg).1, (hex g hg).2⟩)
      (fold_tablesOk_of_x64 htables)

/-- **Main x86-64 `foldLoadMulxDirs ∘ x64LayoutDirs` soundness theorem (with tables & SLRO).** -/
public theorem x64_lowerFn_layout_fold_tables_ro_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (foldLoadMulxDirs (x64LayoutDirs origCode)).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E tables ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n)
    (htables : x64Target.TablesOk host tables) (hro : x64Target.RoAddrOk host ro) :
    x64Target.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX := by
  let hf := mkLayoutFoldHost host hints E tables f hl hc
  exact x64_fnSpecGen_of_fold_real <|
    layoutDirs_lowerFn_tables_ro_correct (foldLayoutHostSpec hcl) hf hints E tables ro f Γ n nX
      bound hwf hl (origCode_infix_foldOrigProg hf) (fold_labelsUnique hu) hfr hn
      (fun g as bs hg => ⟨fold_fnSpecGen_of_x64_real (hcal g as bs hg).1, (hcal g as bs hg).2⟩)
      (fun g hg => ⟨fold_defined_iff.mpr (hex g hg).1, (hex g hg).2⟩)
      (fold_tablesOk_of_x64 htables) (fold_roAddrOk_of_x64 hro)

/-- **Master x86-64 `foldLoadMulxDirs ∘ x64LayoutDirs` generalized soundness theorem.** -/
public theorem x64_lowerFn_layout_fold_gen_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv)
    (n nX indBound : Nat) (bound : Sym → Nat) {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f tables = .ok origCode)
    (hc : (foldLoadMulxDirs (x64LayoutDirs origCode)).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E tables ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n)
    (htables : x64Target.TablesOk host tables) (hro : x64Target.RoAddrOk host ro)
    (hca : x64Target.CodeAddrOk host ro)
    (hcs : E.hasCallInd = true → x64Target.CodeSpecOk host ro Ψ indBound nX ∧
      Rega.effFrame x64Target.toIsa hints E tables + x64Frame.raBytes + indBound ≤ n) :
    x64Target.FnSpecGen host (some ro) (x64Mach.labelAddr host f.name)
      (Func.specRoInd ro Γ Ψ f.body) n nX := by
  let hf := mkLayoutFoldHost host hints E tables f hl hc
  exact x64_fnSpecGen_of_fold_real <|
    layoutDirs_lowerFn_gen_correct (foldLayoutHostSpec hcl) hf hints E tables ro f Γ Ψ n nX
      indBound bound hwf hl (origCode_infix_foldOrigProg hf) (fold_labelsUnique hu) hfr hn
      (fun g as bs hg => ⟨fold_fnSpecGen_of_x64_real (hcal g as bs hg).1, (hcal g as bs hg).2⟩)
      (fun g hg => ⟨fold_defined_iff.mpr (hex g hg).1, (hex g hg).2⟩)
      (fold_tablesOk_of_x64 htables) (fold_roAddrOk_of_x64 hro) (fold_codeAddrOk_of_x64 hca)
      (fun hci => ⟨fold_codeSpecOk_of_x64 (hcs hci).1, (hcs hci).2⟩)

/-- **Main x86-64 `foldLoadMulxDirs ∘ x64LayoutDirs` soundness theorem.** -/
public theorem x64_lowerFn_layout_fold_correct (hcl : Rega.LabelClean x64Target.toIsa)
    (host : x64Mach.Host) (hints : x64Target.toIsa.Hints) (E : Rega.Ext) (f : Fn)
    (Γ : Env) (n nX : Nat) (bound : Sym → Nat) {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn x64Target.toIsa hints E f = .ok origCode)
    (hc : (foldLoadMulxDirs (x64LayoutDirs origCode)).IsInfixAt (x64Mach.prog host) k₀)
    (hu : x64Target.LabelsUnique host) (hfr : Rega.effFrame x64Target.toIsa hints E ≤ n)
    (hn : n + x64Frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      x64Target.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame x64Target.toIsa hints E + x64Frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → x64Target.Defined host g ∧ nX ≤ n) :
    x64Target.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  x64_lowerFn_layout_fold_tables_correct hcl host hints E [] f Γ n nX bound hwf hl hc hu hfr hn
    hcal hex (x64Target.TablesOk_nil host)

end LeanQbe.T.Amd64

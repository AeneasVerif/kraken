/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas4
public import LeanQbe.T.Arm64.Targ
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Arm64.IselPure
import LeanQbe.T.Arm64.FrameLemmas
import LeanQbe.T.Arm64.IselShiftLemmas
import LeanQbe.T.Arm64.IselNarrowLemmas
import LeanQbe.T.Arm64.IselCcmpLemmas
import LeanQbe.T.Arm64.IselFlagHooksLemmas
import LeanQbe.T.Arm64.IselLemmas4

/-!
# `pairTarget` Lowering Correctness Dispatcher (`IselPairLemmas5`)

1. Lifts `armFrameSpec`, `armGprSpec`, and `armGprSpecExt` to `pairTarget : Target` using the
   co-located `PureB` and `NonPair` theorems from each Arm64 `*Lemmas` module.
2. Proves `lowerFn_pair_correct`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T Kraken.AArch64

/-! ## 1. Lifting Control Flow and `FallsTo` to `pairMach` -/

private theorem eventually_bind {State : Type} {trans : State → _root_.Post → Prop}
    {P Q : State → Prop} {s : State}
    (h1 : Eventually trans P s) (h2 : ∀ st, P st → Eventually trans Q st) :
    Eventually trans Q s :=
  Eventually.rec h2 (fun initial mid_p htr _ ih => Eventually.step initial mid_p htr ih) h1

private theorem eventually_mono {State : Type} {trans : State → _root_.Post → Prop}
    {P Q : State → Prop} {s : State}
    (h1 : Eventually trans P s) (h2 : ∀ st, P st → Q st) : Eventually trans Q s :=
  eventually_bind h1 fun st hp => Eventually.done st (h2 st hp)

private theorem pair_fallsTo_of_arm {hp : PairHost} {k : Nat} {c : List Directive}
    {gClob : List Reg} {vClob : List Empty} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : PairState → Prop}
    (hpure : PureB c)
    (harm : ∀ {h : Host} {k' : Nat} {post' : MachineState → Prop},
      armMach.FallsTo armCondReads h k' c gClob vClob fClob s Q post') :
    pairMach.FallsTo armCondReads hp k c gClob vClob fClob s Q post :=
  lift_local_fallsTo hpure.2 hpure.1 harm

private theorem pair_labelAddr_inv {hp : PairHost} {j : Nat} {l : Sym}
    (hlab : pairMach.labelAddr hp l = pairMach.addrOf hp j) :
    ∃ j', armMach.labelAddr hp.base l = armMach.addrOf hp.base j' ∧
      pairMach.addrOf hp j = PairAddr.real (armMach.addrOf hp.base j') := by
  dsimp only [pairMach, pairAddrOf] at hlab ⊢
  by_cases hj : j < hp.k0
  · simp only [hj, ↓reduceIte, PairAddr.real.injEq] at hlab ⊢; exact ⟨j, hlab, rfl⟩
  · simp only [hj, ↓reduceIte] at hlab ⊢
    cases hm : mapChunksPos (pairChunks hp.origCode) 0 0 (j - hp.k0) with
    | atBase pIdx =>
      rw [hm] at hlab; simp only [PairAddr.real.injEq] at hlab
      exact ⟨hp.k0 + pIdx, hlab, rfl⟩
    | inPair _ _ | inPair3_1 _ _ | inPair3_2 _ _ | inBlk _ _ _ => rw [hm] at hlab; cases hlab

private theorem lift_local_run {hp : PairHost} {k : Nat} {c : List Directive}
    {s : MachineData} {post : PairState → Prop}
    (hc : c.IsInfixAt (origProg hp) k) (hnp : NonPair c)
    (harm : ∀ {post' : MachineState → Prop},
      (∀ st, post' st ↔ Eventually (pairMach.step hp) post ⟨st.data, PairAddr.real st.pc⟩) →
      c.IsInfixAt (armMach.prog hp.base) (baseIdxOf hp k) →
      pairAddrOf hp k = PairAddr.real (armMach.addrOf hp.base (baseIdxOf hp k)) →
      pairAddrOf hp (k + c.length) =
        PairAddr.real (armMach.addrOf hp.base (baseIdxOf hp k + c.length)) →
      armMach.Run hp.base (baseIdxOf hp k) s post') :
    pairMach.Run hp k s post := by
  rcases nonpair_infix_map hc hnp.1 hnp.2.1 (hnp.2.2 hnp.1) with ⟨hc', hstart, hend⟩
  let post' : MachineState → Prop := fun st =>
    Eventually (pairMach.step hp) post ⟨st.data, PairAddr.real st.pc⟩
  have hr := eventually_pair_of_arm hp (harm (fun _ => Iff.rfl) hc' hstart hend)
  dsimp only [Machine.Run, pairMach] at hr ⊢
  rw [hstart]
  refine eventually_bind hr fun st hst => ?_
  rcases st with ⟨sd, pc⟩
  cases pc with
  | real a => exact hst
  | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hst

private theorem lift_branch_run {hp : PairHost} {k j : Nat} {l : Sym} {c : List Directive}
    {fClob : FlagMask} (vb : Bool) {s : MachineData} {post : PairState → Prop}
    (hc : c.IsInfixAt (origProg hp) k) (hnp : NonPair c)
    (hlab : pairMach.labelAddr hp l = pairMach.addrOf hp j)
    (hcont : ∀ s', pairMach.Frame armGpr.condReads s s' armScratch [] fClob →
      pairMach.mem s' = pairMach.mem s →
      (vb = true → pairMach.Run hp j s' post) ∧
        (vb = false → pairMach.Run hp (k + c.length) s' post))
    (harm : ∀ {j'} {post' : MachineState → Prop},
      c.IsInfixAt (armMach.prog hp.base) (baseIdxOf hp k) →
      armMach.labelAddr hp.base l = armMach.addrOf hp.base j' →
      (∀ s', armMach.Frame armGpr.condReads s s' armScratch [] fClob →
        armMach.mem s' = armMach.mem s →
        (vb = true → armMach.Run hp.base j' s' post') ∧
          (vb = false → armMach.Run hp.base (baseIdxOf hp k + c.length) s' post')) →
      armMach.Run hp.base (baseIdxOf hp k) s post') :
    pairMach.Run hp k s post := by
  rcases pair_labelAddr_inv hlab with ⟨j', hlab', hj'⟩
  refine lift_local_run hc hnp fun hiff hc' _ hend => harm hc' hlab' fun s' hfr hm => ?_
  rcases hcont s' hfr hm with ⟨ht, hf⟩
  refine ⟨fun he => Eventually.done _ ((hiff _).mpr ?_),
    fun he => Eventually.done _ ((hiff _).mpr ?_)⟩
  · dsimp only [pairMach] at hj' ⊢; rw [← hj']; exact ht he
  · dsimp only [pairMach] at hend ⊢; rw [← hend]; exact hf he

/-! ## 2. `pairFrameSpec`, `pairGprSpec`, `pairGprSpecExt`, `pairTarget`, `lowerFn_pair_correct` -/

theorem pairFrameSpec :
    FrameSpec pairMach armFrame armGpr.condReads pairFramePreds where
  sp_disj := armTarget.frameSpec.spec.sp_disj
  scratch_disj := armTarget.frameSpec.spec.scratch_disj
  cs_disj := armTarget.frameSpec.spec.cs_disj
  ra_disj := armTarget.frameSpec.spec.ra_disj
  argRegs_nodup := armTarget.frameSpec.spec.argRegs_nodup
  retRegs_nodup := armTarget.frameSpec.spec.retRegs_nodup
  retAddr_region a ra m hra := by
    cases ra with
    | real a' => exact armTarget.frameSpec.spec.retAddr_region a a' m hra
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hra
  raReg_of_raRegs s s' ra hreg hra := by
    cases ra with
    | real a' => exact armTarget.frameSpec.spec.raReg_of_raRegs s s' a' hreg hra
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hra
  slots_le_frameSize := armTarget.frameSpec.spec.slots_le_frameSize
  spOk_frame := armTarget.frameSpec.spec.spOk_frame
  spEntry_call := armTarget.frameSpec.spec.spEntry_call
  labelAddr_eq := @origProg_labelAddr_eq
  label_spec := @origProg_label_spec
  prologue_spec {hp k ns s ra G post} hra hsp hbd hmem := by
    cases ra with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hra
    | real a' =>
      exact pair_fallsTo_of_arm (armPrologue_pureB ns)
        (fun {h k' post'} => armTarget.frameSpec.spec.prologue_spec hra hsp hbd hmem)
  epilogue_spec {hp k ns s ra G post} hsp hbd hmem := by
    cases ra with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ =>
      dsimp only [pairFramePreds] at hmem
      rcases sep_iff.mp hmem with ⟨_, _, _, _, hf, _⟩; exact False.elim hf
    | real a' =>
      exact pair_fallsTo_of_arm (armEpilogue_pureB ns)
        (fun {h k' post'} => armTarget.frameSpec.spec.epilogue_spec hsp hbd hmem)
  slotSt_spec hns hsp hmem := pair_fallsTo_of_arm (armSlotSt_pureB _ _)
    (fun {h k' post'} => armTarget.frameSpec.spec.slotSt_spec hns hsp hmem)
  slotLd_spec hns hsp hmem := pair_fallsTo_of_arm (armSlotLd_pureB _ _)
    (fun {h k' post'} => armTarget.frameSpec.spec.slotLd_spec hns hsp hmem)
  canonAbi_spec ht hr hgr := pair_fallsTo_of_arm (armCanonAbi_pureB _ _)
    (fun {h k' post'} => armTarget.frameSpec.spec.canonAbi_spec ht hr hgr)
  call_spec {hp k sym s G post} hc hmem hcont := by
    refine lift_local_run hc (armCall_nonpair sym) fun hiff hc' _ hend => ?_
    refine armTarget.frameSpec.spec.call_spec hc' hmem fun s' hsp hfr hra hm => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [pairMach] at hcont ⊢
    exact hcont s' hsp hfr (by rw [hend]; exact hra) (by rw [hend]; exact hm)
  exitJmp_spec {hp k sym s post} hc hcont := by
    refine lift_local_run hc (armExitJmp_nonpair sym) fun hiff hc' _ _ => ?_
    refine armTarget.frameSpec.spec.exitJmp_spec hc' fun s' hfr hm => ?_
    exact Eventually.done _ ((hiff _).mpr (hcont s' hfr hm))
  ret_spec {hp k s ra R post} hc hra hmem hcont := by
    cases ra with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hra
    | real a' =>
      refine lift_local_run hc armRet_nonpair fun hiff hc' _ _ => ?_
      refine armTarget.frameSpec.spec.ret_spec hc' hra hmem fun s' hkg hkv hsp hm => ?_
      exact Eventually.done _ ((hiff _).mpr (hcont s' hkg hkv hsp hm))
  enterFn_spec {fn hp k nslots saved s ra G post} hfn hra hsp hnd hcs hbd hmem := by
    cases hfn
    cases ra with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hra
    | real a' =>
      exact pair_fallsTo_of_arm (armEnterFn_pureB hnd hcs)
        (fun {h k' post'} => armTarget.frameSpec.spec.enterFn_spec rfl hra hsp hnd hcs hbd hmem)
  leaveFn_spec {fn hp k nslots saved s0 s ra G post} hfn hnd hcs hsp hbd hmem := by
    cases hfn
    cases ra with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ =>
      dsimp only [pairFramePreds] at hmem
      rcases sep_iff.mp hmem with ⟨_, _, _, _, h1, _⟩
      rcases sep_iff.mp h1 with ⟨_, _, _, _, _, hf⟩
      exact False.elim hf
    | real a' =>
      exact pair_fallsTo_of_arm (armLeaveFn_pureB hnd hcs)
        (fun {h k' post'} => armTarget.frameSpec.spec.leaveFn_spec rfl hnd hcs hsp hbd hmem)
  callIdxReg_disj := armTarget.frameSpec.spec.callIdxReg_disj
  callTable_spec {hp k tblName r idx s G post} hr hc hidx hmem hcont := by
    refine lift_local_run hc (armCallTable_nonpair tblName hr) fun hiff hc' _ hend => ?_
    refine armTarget.frameSpec.spec.callTable_spec hr hc' hidx hmem fun s' hsp hfr hra hm => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [pairMach] at hcont ⊢
    exact hcont s' hsp hfr (by rw [hend]; exact hra) (by rw [hend]; exact hm)
  roAddr_spec {fn hp k rd sym s post} hfn hns hnsp hc hcont := by
    cases hfn
    refine lift_local_run hc (armSymAddrReg_nonpair sym rd hnsp) fun hiff hc' _ hend => ?_
    refine armTarget.frameSpec.spec.roAddr_spec rfl hns hnsp hc' fun s' hq hfr => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [pairMach] at hcont ⊢
    rw [← hend]
    exact hcont s' hq hfr
  spOff_spec hfn hrd hsp := by
    cases hfn
    exact pair_fallsTo_of_arm (armSpOff_pureB _ _)
      (fun {h k' post'} => armTarget.frameSpec.spec.spOff_spec rfl hrd hsp)
  spFrame_aligned := armTarget.frameSpec.spec.spFrame_aligned
  callIndReg_disj := armTarget.frameSpec.spec.callIndReg_disj
  callInd_spec {fn hp k r s G post} hr hfn hc hmem hcont := by
    cases hr; cases hfn
    refine lift_local_run hc (armCallReg_nonpair (by decide)) fun hiff hc' _ hend => ?_
    refine armTarget.frameSpec.spec.callInd_spec rfl rfl hc' hmem fun s' hsp hfr hra hm => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [pairMach] at hcont ⊢
    exact hcont s' hsp hfr (by rw [hend]; exact hra) (by rw [hend]; exact hm)
  fnAddr_spec {fn hp k rd sym s post} hfn hns hnsp hc hcont := by
    cases hfn
    refine lift_local_run hc (armSymAddrReg_nonpair sym rd hnsp) fun hiff hc' _ hend => ?_
    refine armTarget.frameSpec.spec.fnAddr_spec rfl hns hnsp hc' fun s' hq hfr => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [pairMach] at hcont ⊢
    rw [← hend]
    exact hcont s' hq hfr

theorem pairGprSpec : GprTarget pairMach armGpr armScratch where
  negCond_reads := armTarget.gprSpec.negCond_reads
  negCond_eval := armTarget.gprSpec.negCond_eval
  clearFlags_spec := pair_fallsTo_of_arm armClearFlags_pureB armTarget.gprSpec.clearFlags_spec
  mov_spec := pair_fallsTo_of_arm (armMov_pureB _ _) armTarget.gprSpec.mov_spec
  movi_spec := pair_fallsTo_of_arm (armMovi_pureB _ _) armTarget.gprSpec.movi_spec
  setcc_spec hns := pair_fallsTo_of_arm (armSetcc_pureB _ _) (armTarget.gprSpec.setcc_spec hns)
  jmp_spec {hp k j l s post} hc hlab hcont := by
    rcases pair_labelAddr_inv hlab with ⟨j', hlab', hj'⟩
    refine lift_local_run hc (armJmp_nonpair l) fun hiff hc' _ _ => ?_
    refine armTarget.gprSpec.jmp_spec hc' hlab' fun s' hfr hm => ?_
    exact Eventually.done _ ((hiff _).mpr
      (by dsimp only [pairMach] at hj' ⊢; rw [← hj']; exact hcont s' hfr hm))
  jcc_spec hc hlab hcont := lift_branch_run _ hc (armJcc_nonpair _ _) hlab hcont
    fun hc' hlab' hcont' => armTarget.gprSpec.jcc_spec hc' hlab' hcont'
  jnzGpr_spec hc hlab hns hgr hcont :=
    lift_branch_run _ hc (armJnzGprInv_nonpair _ false _) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.jnzGpr_spec hc' hlab' hns hgr hcont'
  op_spec hop ha hd hpa hwp :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_spec hop ha hd hpa hwp)
  load_spec hld hrd ha hm :=
    pair_fallsTo_of_arm (armLoad_pureB hld) (armTarget.gprSpec.load_spec hld hrd ha hm)
  store_spec hst ha hp hs :=
    pair_fallsTo_of_arm (armStore_pureB hst) (armTarget.gprSpec.store_spec hst ha hp hs)
  opZ_spec hfn hop ha hd hpa hwp := by
    cases hfn
    exact pair_fallsTo_of_arm (armOpZ_pureB hop)
      (armTarget.gprSpec.opZ_spec rfl hop ha hd hpa hwp)
  load_zero32 hz := fun hld hrd ha hm =>
    pair_fallsTo_of_arm (armLoad_pureB hld) (armTarget.gprSpec.load_zero32 hz hld hrd ha hm)
  load_zext hz := fun hld hrd ha hm =>
    pair_fallsTo_of_arm (armLoad_pureB hld) (armTarget.gprSpec.load_zext hz hld hrd ha hm)
  op_zero32 hz hop hds ha hrd hpa hwp :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_zero32 hz hop hds ha hrd hpa hwp)
  testOp_spec ht ha hd hpa hpb :=
    pair_fallsTo_of_arm (armTestOp_pureB ht) (armTarget.gprSpec.testOp_spec ht ha hd hpa hpb)
  cmpMem_spec hcm ha hd hm hpb :=
    pair_fallsTo_of_arm (armCmpMem_pureB hcm) (armTarget.gprSpec.cmpMem_spec hcm ha hd hm hpb)
  testMem_spec htm := by cases htm
  loadSext_spec hls hrd ha hm :=
    pair_fallsTo_of_arm (armLoadSext_pureB hls) (armTarget.gprSpec.loadSext_spec hls hrd ha hm)
  cmpZeroJcc_spec hcm hc hlab hns hgr hcont :=
    lift_branch_run _ hc (armCmpZeroJcc_nonpair hcm) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.cmpZeroJcc_spec hcm hc' hlab' hns hgr hcont'
  testJcc_spec htj hc hlab hns hgr hcont :=
    lift_branch_run _ hc (armTestJcc_nonpair htj) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.testJcc_spec htj hc' hlab' hns hgr hcont'
  aluMem_spec hal := by cases hal
  aluMem_zero32 _ := fun hal => by cases hal
  jnzMem_spec hjm := by cases hjm
  rmwMem_spec hrm := by cases hrm
  leaArith_spec hl ha hi hd hb hiv :=
    pair_fallsTo_of_arm (armLeaArith_pureB hl) (armTarget.gprSpec.leaArith_spec hl ha hi hd hb hiv)
  leaArith_zero32 hz := fun hl ha hi hd hb hiv => pair_fallsTo_of_arm (armLeaArith_pureB hl)
    (armTarget.gprSpec.leaArith_zero32 hz hl ha hi hd hb hiv)
  jnzGprInv_spec hfn hc hlab hns hgr hcont := by
    cases hfn
    exact lift_branch_run _ hc (armJnzGprInv_nonpair _ _ _) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.jnzGprInv_spec rfl hc' hlab' hns hgr hcont'
  op_boolFlag_spec hbf hop ha hd hpa hwp :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_boolFlag_spec hbf hop ha hd hpa hwp)
  op_cmpFlags_spec hcf hop ha hd hpa hpb :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_cmpFlags_spec hcf hop ha hd hpa hpb)
  op_aluZero_spec haz hnz hop ha hd hpa hwp := pair_fallsTo_of_arm (armOp_pureB hop)
    (armTarget.gprSpec.op_aluZero_spec haz hnz hop ha hd hpa hwp)
  testOp_boolFlag_spec hz := fun hcl hco ht ha hd hpa hpb =>
    pair_fallsTo_of_arm (armTestOp_pureB ht)
      (armTarget.gprSpec.testOp_boolFlag_spec hz hcl hco ht ha hd hpa hpb)
  testMem_boolFlag_spec _ := fun _ _ htm => by cases htm
  cmpMem_flags_spec hcf hcm ha hd hm hpb :=
    pair_fallsTo_of_arm (armCmpMem_pureB hcm)
      (armTarget.gprSpec.cmpMem_flags_spec hcf hcm ha hd hm hpb)
  loadZextIdx_spec hl hrd hb hi hgb hgi hm := pair_fallsTo_of_arm (armLoadZextIdx_pureB hl)
    (armTarget.gprSpec.loadZextIdx_spec hl hrd hb hi hgb hgi hm)
  loadZextIdx_zero32 hz := fun hl hrd hb hi hgb hgi hm =>
    pair_fallsTo_of_arm (armLoadZextIdx_pureB hl)
      (armTarget.gprSpec.loadZextIdx_zero32 hz hl hrd hb hi hgb hgi hm)
  loadZextIdx_zext hz := fun hl hrd hb hi hgb hgi hm =>
    pair_fallsTo_of_arm (armLoadZextIdx_pureB hl)
      (armTarget.gprSpec.loadZextIdx_zext hz hl hrd hb hi hgb hgi hm)
  loadSextZextIdx_spec hl hrd hb hi hgb hgi hm :=
    pair_fallsTo_of_arm (armLoadSextZextIdx_pureB hl)
      (armTarget.gprSpec.loadSextZextIdx_spec hl hrd hb hi hgb hgi hm)
  storeZextIdx_spec hst ha hb hi hpa hgb hgi hm :=
    pair_fallsTo_of_arm (armStoreZextIdx_pureB hst)
      (armTarget.gprSpec.storeZextIdx_spec hst ha hb hi hpa hgb hgi hm)
  leaArithZext_spec hl ha hi hd hgb hgi := pair_fallsTo_of_arm (armLeaArithZext_pureB hl)
    (armTarget.gprSpec.leaArithZext_spec hl ha hi hd hgb hgi)
  moviDeadFlags?_spec hfn := by cases hfn
  shiftAlu_spec hs ha hb hd hga hgb := pair_fallsTo_of_arm (armShiftAlu_pureB hs)
    (armTarget.gprSpec.shiftAlu_spec hs ha hb hd hga hgb)
  shiftAlu_zero32 hz := fun hs ha hb hd hga hgb => pair_fallsTo_of_arm (armShiftAlu_pureB hs)
    (armTarget.gprSpec.shiftAlu_zero32 hz hs ha hb hd hga hgb)
  shiftCmp_spec hs ha hb hd hga hgb := pair_fallsTo_of_arm (armShiftCmp_pureB hs)
    (armTarget.gprSpec.shiftCmp_spec hs ha hb hd hga hgb)
  shiftCmp_flags_spec hcf hs ha hb hd hga hgb := pair_fallsTo_of_arm (armShiftCmp_pureB hs)
    (armTarget.gprSpec.shiftCmp_flags_spec hcf hs ha hb hd hga hgb)
  setcc_zext hz := fun hns =>
    pair_fallsTo_of_arm (armSetcc_pureB _ _) (armTarget.gprSpec.setcc_zext hz hns)
  op_zext hz hop ha hrd hpa hwp :=
    pair_fallsTo_of_arm (armOp_pureB hop) (armTarget.gprSpec.op_zext hz hop ha hrd hpa hwp)
  testOp_zext hz := fun ht ha hrd hpa hpb =>
    pair_fallsTo_of_arm (armTestOp_pureB ht) (armTarget.gprSpec.testOp_zext hz ht ha hrd hpa hpb)
  cmpMem_zext hz := fun hcm ha hrd hm hpb =>
    pair_fallsTo_of_arm (armCmpMem_pureB hcm) (armTarget.gprSpec.cmpMem_zext hz hcm ha hrd hm hpb)
  testMem_zext _ := fun htm => by cases htm
  shiftCmp_zext hz := fun hs ha hb hrd hga hgb => pair_fallsTo_of_arm (armShiftCmp_pureB hs)
    (armTarget.gprSpec.shiftCmp_zext hz hs ha hb hrd hga hgb)
  mulHi_spec hfn hm ha hrd hpa hpb := by
    cases hfn; exact pair_fallsTo_of_arm (armMulHi_pureB hm)
      (armTarget.gprSpec.mulHi_spec rfl hm ha hrd hpa hpb)
  storeScr_spec hfn hst ha hscr hpa hm := by
    cases hfn; exact pair_fallsTo_of_arm (armStoreScr_pureB hst)
      (armTarget.gprSpec.storeScr_spec rfl hst ha hscr hpa hm)
  storeZextIdxScr_spec hfn hst ha hb hi hscr hpa hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armStoreZextIdxScr_pureB hst)
      (armTarget.gprSpec.storeZextIdxScr_spec rfl hst ha hb hi hscr hpa hgb hgi hm)
  loadScr_spec hfn hld hrd ha hscr hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadScr_pureB hld)
      (armTarget.gprSpec.loadScr_spec rfl hld hrd ha hscr hm)
  loadZextIdxScr_spec hfn hld hrd hb hi hscr hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadZextIdxScr_pureB hld)
      (armTarget.gprSpec.loadZextIdxScr_spec rfl hld hrd hb hi hscr hgb hgi hm)
  opScr_spec hfn hop ha hd hscr hpa hwp := by
    cases hfn; exact pair_fallsTo_of_arm (armOpScr_pureB hop)
      (armTarget.gprSpec.opScr_spec rfl hop ha hd hscr hpa hwp)
  ccmp_spec hfn hc ha hpa hpb := by
    cases hfn; exact pair_fallsTo_of_arm (armCcmp_pureB hc)
      (armTarget.gprSpec.ccmp_spec rfl hc ha hpa hpb)
  selectNeg_spec hfn hs ha hrx hrd hpc hgx := by
    cases hfn; exact pair_fallsTo_of_arm (armSelectNeg_pureB hs)
      (armTarget.gprSpec.selectNeg_spec rfl hs ha hrx hrd hpc hgx)
  cmpZeroMemJcc_spec hfn hcz hc hlab ha hm hcont := by
    cases hfn
    exact lift_branch_run _ hc (armCmpZeroMemJcc_nonpair hcz) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.cmpZeroMemJcc_spec rfl hcz hc' hlab' ha hm hcont'
  cmpZeroMemZextIdxJcc_spec hfn hcz hc hlab hrb hri hvb hvi hm hcont := by
    cases hfn
    exact lift_branch_run _ hc (armCmpZeroMemZextIdxJcc_nonpair hcz) hlab hcont
      fun hc' hlab' hcont' => armTarget.gprSpec.cmpZeroMemZextIdxJcc_spec rfl hcz hc' hlab'
        hrb hri hvb hvi hm hcont'
  opZ_zext hz hfn hop ha hd hpa hwp := by
    cases hfn
    exact pair_fallsTo_of_arm (armOpZ_pureB hop)
      (armTarget.gprSpec.opZ_zext hz rfl hop ha hd hpa hwp)
  bitfield_spec hfn hbf hrn hrd hgn := by
    cases hfn
    exact pair_fallsTo_of_arm (armBitfieldHook_pureB hbf)
      (armTarget.gprSpec.bitfield_spec rfl hbf hrn hrd hgn)
  selectExt_spec hfn hse hpc hra hrb hrd hgpc hga hgb := by
    cases hfn
    exact pair_fallsTo_of_arm (armSelectExtHook_pureB hse)
      (armTarget.gprSpec.selectExt_spec rfl hse hpc hra hrb hrd hgpc hga hgb)
  shiftInvAlu_spec hfn hsi hra hrb hrd hga hgb := by
    cases hfn
    exact pair_fallsTo_of_arm (armShiftInvAluHook_pureB hsi)
      (armTarget.gprSpec.shiftInvAlu_spec rfl hsi hra hrb hrd hga hgb)
  shiftTest_spec hfn hst hra hrb hpd hga hgb := by
    cases hfn
    exact pair_fallsTo_of_arm (armShiftTest_pureB hst)
      (armTarget.gprSpec.shiftTest_spec rfl hst hra hrb hpd hga hgb)
  shiftCmnZero_spec hfn hcm hra hrb hpd hga hgb := by
    cases hfn
    exact pair_fallsTo_of_arm (armShiftCmnZero_pureB hcm)
      (armTarget.gprSpec.shiftCmnZero_spec rfl hcm hra hrb hpd hga hgb)
  cmnImmZero_spec hfn hcm hra hpd hga := by
    cases hfn
    exact pair_fallsTo_of_arm (armCmnImmZero_pureB hcm)
      (armTarget.gprSpec.cmnImmZero_spec rfl hcm hra hpd hga)
  shiftCmnNegEqNe_spec ho hfn hcm hra hrb hpd hga hgb := by
    cases hfn
    exact pair_fallsTo_of_arm (armShiftCmnNegEqNeHook_pureB hcm)
      (armTarget.gprSpec.shiftCmnNegEqNe_spec ho rfl hcm hra hrb hpd hga hgb)

theorem pairGprSpecExt : GprTargetExt pairMach armGpr armScratch where
  cmpMemZextIdx_spec hcm hb hi ha hd hgb hgi hm hpb :=
    pair_fallsTo_of_arm (armCmpMemZextIdx_pureB hcm)
      (armTarget.gprSpecExt.cmpMemZextIdx_spec hcm hb hi ha hd hgb hgi hm hpb)
  cmpMemZextIdx_flags_spec hcf hcm hb hi ha hd hgb hgi hm hpb :=
    pair_fallsTo_of_arm (armCmpMemZextIdx_pureB hcm)
      (armTarget.gprSpecExt.cmpMemZextIdx_flags_spec hcf hcm hb hi ha hd hgb hgi hm hpb)
  cmpMemZextIdx_zext hz := fun hcm hb hi ha hrd hgb hgi hm hpb =>
    pair_fallsTo_of_arm (armCmpMemZextIdx_pureB hcm)
      (armTarget.gprSpecExt.cmpMemZextIdx_zext hz hcm hb hi ha hrd hgb hgi hm hpb)
  widenZextCmp_aluMem_none := armTarget.gprSpecExt.widenZextCmp_aluMem_none
  op_sub_zext32 hw := fun hm hbd hrx hrd hop hgr => pair_fallsTo_of_arm (armOp_pureB hop)
    (armTarget.gprSpecExt.op_sub_zext32 hw hm hbd hrx hrd hop hgr)
  opScr_sub_zext32 hw := fun hfn hm hbd hrx hrd hop hscr hgr => by
    cases hfn; exact pair_fallsTo_of_arm (armOpScr_pureB hop)
      (armTarget.gprSpecExt.opScr_sub_zext32 hw rfl hm hbd hrx hrd hop hscr hgr)
  opAddrScr_sub_zext32 hw := fun hfn hm hbd hrx hrd hop hscr hsa hgr => by
    cases hfn; exact pair_fallsTo_of_arm (armOpAddrScr_pureB hop)
      (armTarget.gprSpecExt.opAddrScr_sub_zext32 hw rfl hm hbd hrx hrd hop hscr hsa hgr)
  storeAddrScr_spec hfn hst ha hscr hsa hpa hm := by
    cases hfn; exact pair_fallsTo_of_arm (armStoreAddrScr_pureB hst)
      (armTarget.gprSpecExt.storeAddrScr_spec rfl hst ha hscr hsa hpa hm)
  storeZextIdxAddrScr_spec hfn hst ha hb hi hscr hsa hpa hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armStoreZextIdxAddrScr_pureB hst)
      (armTarget.gprSpecExt.storeZextIdxAddrScr_spec rfl hst ha hb hi hscr hsa hpa hgb hgi hm)
  loadAddrScr_spec hfn hld hrd ha hscr hsa hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadAddrScr_pureB hld)
      (armTarget.gprSpecExt.loadAddrScr_spec rfl hld hrd ha hscr hsa hm)
  loadZextIdxAddrScr_spec hfn hld hrd hb hi hscr hsa hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadZextIdxAddrScr_pureB hld)
      (armTarget.gprSpecExt.loadZextIdxAddrScr_spec rfl hld hrd hb hi hscr hsa hgb hgi hm)
  opAddrScr_spec hfn hop ha hd hscr hsa hpa hwp := by
    cases hfn; exact pair_fallsTo_of_arm (armOpAddrScr_pureB hop)
      (armTarget.gprSpecExt.opAddrScr_spec rfl hop ha hd hscr hsa hpa hwp)
  leaArithScr_spec hfn hl ha hi hd hsa hgb hgi := by
    cases hfn; exact pair_fallsTo_of_arm (armLeaArithScr_pureB hl)
      (armTarget.gprSpecExt.leaArithScr_spec rfl hl ha hi hd hsa hgb hgi)
  leaArithZextScr_spec hfn hl ha hi hd hsa hgb hgi := by
    cases hfn; exact pair_fallsTo_of_arm (armLeaArithZextScr_pureB hl)
      (armTarget.gprSpecExt.leaArithZextScr_spec rfl hl ha hi hd hsa hgb hgi)
  shiftAlu_scrReg_spec hsr hs ha hb hd hga hgb := pair_fallsTo_of_arm (armShiftAlu_pureB hs)
    (armTarget.gprSpecExt.shiftAlu_scrReg_spec hsr hs ha hb hd hga hgb)
  opAddrScr_aluZero_spec hfn haz hnz hop ha hd hscr hsa hpa hwp := by
    cases hfn; exact pair_fallsTo_of_arm (armOpAddrScr_pureB hop)
      (armTarget.gprSpecExt.opAddrScr_aluZero_spec rfl haz hnz hop ha hd hscr hsa hpa hwp)
  cmpMemAddrScr_spec hfn hcm ha hd hscr hsa hm hpb := by
    cases hfn; exact pair_fallsTo_of_arm (armCmpMemAddrScr_pureB hcm)
      (armTarget.gprSpecExt.cmpMemAddrScr_spec rfl hcm ha hd hscr hsa hm hpb)
  cmpMemZextIdxAddrScr_spec hfn hcm hb hi ha hd hscr hsa hgb hgi hm hpb := by
    cases hfn; exact pair_fallsTo_of_arm (armCmpMemZextIdxAddrScr_pureB hcm)
      (armTarget.gprSpecExt.cmpMemZextIdxAddrScr_spec rfl hcm hb hi ha hd hscr hsa hgb hgi hm hpb)
  loadSextAddrScr_spec hfn hld hrd ha hscr hsa hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadSextAddrScr_pureB hld)
      (armTarget.gprSpecExt.loadSextAddrScr_spec rfl hld hrd ha hscr hsa hm)
  loadSextZextIdxAddrScr_spec hfn hld hrd hb hi hscr hsa hgb hgi hm := by
    cases hfn; exact pair_fallsTo_of_arm (armLoadSextZextIdxAddrScr_pureB hld)
      (armTarget.gprSpecExt.loadSextZextIdxAddrScr_spec rfl hld hrd hb hi hscr hsa hgb hgi hm)
  mulAdd_spec := fun {fn h k w isSub rn rm ra rd c clob vn vm va s post}
      hfn hm hrn hrm hra hrd hgn hgm hga => by
    cases hfn
    exact pair_fallsTo_of_arm (armMulAdd_pureB hm)
      (armTarget.gprSpecExt.mulAdd_spec rfl hm hrn hrm hra hrd hgn hgm hga)

def pairFrameTarget : FrameTarget pairMach armFrame armGpr.condReads where
  toFramePreds := pairFramePreds
  spec := pairFrameSpec

@[reducible] def pairTarget : Target where
  toIsa := armIsa
  mach := pairMach
  gprSpec := pairGprSpec
  frameSpec := pairFrameTarget
  vecSpec := VecTarget.empty pairMach armGpr.condReads armFrame.sp armScratch pairFramePreds.spOk
  gprSpecExt := pairGprSpecExt

private theorem filterMap_label_pos {xs : List Directive} {l : Sym} :
    0 < (xs.filterMap dirLabelOf?).count l ↔
      ∃ (k : Nat), xs[k]? = some (Kraken.Directive.label l) := by
  rw [List.count_pos_iff, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hdl⟩
    cases d with
    | label s =>
      simp only [dirLabelOf?, Option.some.injEq] at hdl; subst hdl
      exact List.getElem?_of_mem hd
    | _ => cases hdl
  · rintro ⟨k, hk⟩; exact ⟨.label l, List.mem_of_getElem? hk, rfl⟩

private theorem filterMap_label_ge2 {xs : List Directive} {i j : Nat} {l : Sym}
    (hi : xs[i]? = some (Kraken.Directive.label l))
    (hj : xs[j]? = some (Kraken.Directive.label l)) (hne : i ≠ j) :
    2 ≤ (xs.filterMap dirLabelOf?).count l := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; rcases hi with rfl
        have hpos := filterMap_label_pos.mpr ⟨j', hj⟩
        simp only [List.filterMap_cons, dirLabelOf?, List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; rcases hj with rfl
        have hpos := filterMap_label_pos.mpr ⟨i', hi⟩
        simp only [List.filterMap_cons, dirLabelOf?, List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        have := ih hi hj (fun h => hne (congrArg Nat.succ h))
        cases d <;> simp only [List.filterMap_cons, dirLabelOf?, List.count_cons] <;> omega

private theorem filterMap_label_le1 {xs : List Directive} {l : Sym}
    (hu : ∀ (i j : Nat), xs[i]? = some (Kraken.Directive.label l) →
      xs[j]? = some (Kraken.Directive.label l) → i = j) :
    (xs.filterMap dirLabelOf?).count l ≤ 1 := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    cases d with
    | label s =>
      by_cases hs : s = l
      · subst hs
        by_cases hnz : (ds.filterMap dirLabelOf?).count s = 0
        · simp [dirLabelOf?, hnz]
        · rcases filterMap_label_pos.mp (Nat.pos_of_ne_zero hnz) with ⟨k, hk⟩
          exact absurd (hu 0 (k + 1) rfl hk) (Nat.zero_ne_add_one k)
      · have ih' := ih fun i j hi hj => Nat.succ.inj (hu (i + 1) (j + 1) hi hj)
        simp [dirLabelOf?, List.count_cons, beq_false_of_ne hs, ih']
    | _ =>
      exact (by simpa [List.filterMap_cons, dirLabelOf?] using ih fun i j hi hj =>
        Nat.succ.inj (hu (i + 1) (j + 1) hi hj))

private theorem origProg_filterMap_label (hp : PairHost) :
    (origProg hp).filterMap dirLabelOf? = (armMach.prog hp.base).filterMap dirLabelOf? := by
  rcases hp.hInfix with ⟨tl, htl⟩
  have hdrop : (armMach.prog hp.base).drop (hp.k0 + (pairDirs hp.origCode).length) = tl := by
    rw [← List.drop_drop, ← htl, List.drop_left]
  have hprog : armMach.prog hp.base =
      (armMach.prog hp.base).take hp.k0 ++ pairDirs hp.origCode ++
        (armMach.prog hp.base).drop (hp.k0 + (pairDirs hp.origCode).length) := by
    rw [List.append_assoc, hdrop, htl, List.take_append_drop]
  rw [congrArg (List.filterMap dirLabelOf?) hprog]
  simp only [origProg, List.filterMap_append, List.append_assoc, pairDirs_filterMap_label]

theorem pair_labelsUnique {hp : PairHost} (hu : armTarget.LabelsUnique hp.base) :
    pairTarget.LabelsUnique hp := by
  intro i j l hi hj; by_cases hne : i = j
  · exact hne
  · dsimp only [pairTarget, pairMach] at hi hj
    have hge := filterMap_label_ge2 hi hj hne
    have hle := filterMap_label_le1 (l := l) fun i' j' hi' hj' => hu i' j' l hi' hj'
    rw [← origProg_filterMap_label hp] at hle; omega

theorem pair_defined_iff {hp : PairHost} {l : Sym} :
    pairTarget.Defined hp l ↔ armTarget.Defined hp.base l := by
  have hf := origProg_filterMap_label hp
  dsimp only [armMach] at hf
  dsimp only [Target.Defined, pairTarget, armTarget, pairMach]
  rw [← filterMap_label_pos, ← filterMap_label_pos, hf]

theorem pair_fnSpec_of_arm {hp : PairHost} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat}
    (h : armTarget.FnSpec hp.base g spec n nX) :
    pairTarget.FnSpec hp g spec n nX := by
  intro args m Q X hsp s ra R hargs hra hentry hmem
  cases ra with
  | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hra
  | real a =>
    have hev := eventually_pair_of_arm hp (h args m Q X hsp s a R hargs hra hentry hmem)
    dsimp only [pairTarget, pairMach] at hev ⊢
    refine eventually_mono hev fun ⟨sd, pc⟩ hst => ?_
    cases pc with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hst
    | real pc' =>
      dsimp only [PairPost] at hst
      rcases hst with ⟨rfl, hret⟩ | ⟨sym', cs', xs', m', hX, hdef, rfl, hxa, hxsp, ra', n', F,
          hle, hbd, hxra, hxmem⟩
      · left; exact ⟨rfl, hret⟩
      · right; exact ⟨sym', cs', xs', m', hX, pair_defined_iff.mpr hdef, rfl, hxa, hxsp,
          PairAddr.real ra', n', F, hle, hbd, hxra, hxmem⟩

theorem arm_fnSpec_of_pair {hp : PairHost} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat}
    (h : pairTarget.FnSpec hp g spec n nX) :
    armTarget.FnSpec hp.base g spec n nX := by
  intro args m Q X hsp s a R hargs hra hentry hmem
  have hpair := h args m Q X hsp s (PairAddr.real a) R hargs hra hentry hmem
  dsimp only [pairTarget, pairMach] at hpair
  refine arm_of_eventually_pair hp (eventually_mono hpair fun ⟨sd, pc⟩ hst => ?_)
  cases pc with
  | mid _ _ | mid3_1 _ _ | mid3_2 _ _ =>
    rcases hst with ⟨heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ <;> cases heq
  | real pc' =>
    dsimp only [PairPost]
    rcases hst with ⟨heq, hret⟩ | ⟨sym', cs', xs', m', hX, hdef, heq, hxa, hxsp, ra', n', F,
        hle, hbd, hxra, hxmem⟩
    · cases heq; left; exact ⟨rfl, hret⟩
    · cases heq; cases ra' with
      | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hxra
      | real a' => right; exact ⟨sym', cs', xs', m', hX, pair_defined_iff.mp hdef, rfl, hxa, hxsp,
          a', n', F, hle, hbd, hxra, hxmem⟩

theorem pair_fnSpecGen_real_of_arm {hp : PairHost} {ro : RoState} {addr : Int64}
    {as bs : List Ty} {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat}
    (h : armTarget.FnSpecGen hp.base (some ro) addr spec n nX) :
    pairTarget.FnSpecGen hp (some ro) (PairAddr.real addr) spec n nX := by
  intro args m Q X hsp s ra R hargs hra hentry hmem
  cases ra with
  | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hra
  | real a =>
    have hev := eventually_pair_of_arm hp (h args m Q X hsp s a R hargs hra hentry hmem)
    dsimp only [pairTarget, pairMach] at hev ⊢
    refine eventually_mono hev fun ⟨sd, pc⟩ hst => ?_
    cases pc with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hst
    | real pc' =>
      dsimp only [PairPost] at hst
      rcases hst with ⟨rfl, hret⟩ | ⟨sym', cs', xs', m', hX, hdef, rfl, hxa, hxsp, ra', n', F,
          hle, hbd, hxra, hxmem⟩
      · left; exact ⟨rfl, hret⟩
      · right; exact ⟨sym', cs', xs', m', hX, pair_defined_iff.mpr hdef, rfl, hxa, hxsp,
          PairAddr.real ra', n', F, hle, hbd, hxra, hxmem⟩

theorem pair_fnSpecRo_of_arm {hp : PairHost} {ro : RoState} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat}
    (h : armTarget.FnSpecRo hp.base ro g spec n nX) :
    pairTarget.FnSpecRo hp ro g spec n nX :=
  pair_fnSpecGen_real_of_arm h

theorem arm_fnSpecGen_of_pair_real {hp : PairHost} {ro : RoState} {addr : Int64}
    {as bs : List Ty} {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat}
    (h : pairTarget.FnSpecGen hp (some ro) (PairAddr.real addr) spec n nX) :
    armTarget.FnSpecGen hp.base (some ro) addr spec n nX := by
  intro args m Q X hsp s a R hargs hra hentry hmem
  have hpair := h args m Q X hsp s (PairAddr.real a) R hargs hra hentry hmem
  dsimp only [pairTarget, pairMach] at hpair
  refine arm_of_eventually_pair hp (eventually_mono hpair fun ⟨sd, pc⟩ hst => ?_)
  cases pc with
  | mid _ _ | mid3_1 _ _ | mid3_2 _ _ =>
    rcases hst with ⟨heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ <;> cases heq
  | real pc' =>
    dsimp only [PairPost]
    rcases hst with ⟨heq, hret⟩ | ⟨sym', cs', xs', m', hX, hdef, heq, hxa, hxsp, ra', n', F,
        hle, hbd, hxra, hxmem⟩
    · cases heq; left; exact ⟨rfl, hret⟩
    · cases heq; cases ra' with
      | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hxra
      | real a' => right; exact ⟨sym', cs', xs', m', hX, pair_defined_iff.mp hdef, rfl, hxa, hxsp,
          a', n', F, hle, hbd, hxra, hxmem⟩

theorem arm_fnSpecRo_of_pair {hp : PairHost} {ro : RoState} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat}
    (h : pairTarget.FnSpecRo hp ro g spec n nX) :
    armTarget.FnSpecRo hp.base ro g spec n nX :=
  arm_fnSpecGen_of_pair_real h

theorem pair_roAddrOk_of_arm {hp : PairHost} {ro : RoState}
    (hro : armTarget.RoAddrOk hp.base ro) :
    pairTarget.RoAddrOk hp ro :=
  fun sym p hpAddr => hro sym p hpAddr

theorem pair_codeAddrOk_of_arm {hp : PairHost} {ro : RoState}
    (hca : armTarget.CodeAddrOk hp.base ro) :
    pairTarget.CodeAddrOk hp ro :=
  fun sym p hpAddr => hca sym p hpAddr

theorem pair_codeSpecOk_of_arm {hp : PairHost} {ro : RoState} {Ψ : CodeSpecEnv}
    {indBound nX : Nat} (hcs : armTarget.CodeSpecOk hp.base ro Ψ indBound nX) :
    pairTarget.CodeSpecOk hp ro Ψ indBound nX :=
  fun p as bs => pair_fnSpecGen_real_of_arm (hcs p as bs)

theorem pair_tablesOk_of_arm {hp : PairHost} {tables : List CallTable}
    (ht : armTarget.TablesOk hp.base tables) :
    pairTarget.TablesOk hp tables := by
  dsimp only [Target.TablesOk]
  intro tbl hmem i f hget s
  have hev := eventually_pair_of_arm hp (ht tbl hmem i f hget s)
  dsimp only [pairTarget, pairMach] at hev ⊢
  refine eventually_mono hev fun ⟨sd, pc⟩ hst => ?_
  cases pc with
  | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hst
  | real pc' =>
    dsimp only [PairPost] at hst
    exact ⟨congrArg PairAddr.real hst.1, hst.2⟩

theorem pairDirs_ne_nil_of_ne_nil {ds : List Directive} (h : ds ≠ []) :
    pairDirs ds ≠ [] := by
  cases ds with
  | nil => exact absurd rfl h
  | cons d1 tl =>
    cases tl with
    | nil => simp [pairDirs, pairDirsAux]
    | cons d2 tl' =>
      cases tl' with
      | nil => dsimp only [pairDirs, pairDirsAux, List.length]; split <;> simp
      | cons d3 tl'' =>
        dsimp only [pairDirs, List.length, pairDirsAux]
        split
        · simp
        · split
          · split
            · split
              · rename_i out hb
                intro hnil
                have hlen := (pairBlock_props hb).2.1
                have := congrArg List.length hnil
                simp only [List.length_append, List.length_nil] at this; omega
              · simp
            · simp
          · split
            · split
              · rename_i out hb
                intro hnil
                have hlen := (pairBlock_props hb).2.1
                have := congrArg List.length hnil
                simp only [List.length_append, List.length_nil] at this; omega
              · simp
            · simp

theorem lowerFn_pairDirs_ne_nil {hints : armIsa.Hints} {E : Rega.Ext} {f : Fn}
    {tables : List CallTable} {origCode : List Directive}
    (hl : Rega.lowerFn armIsa hints E f tables = .ok origCode) :
    pairDirs origCode ≠ [] := by
  dsimp only [Rega.lowerFn] at hl
  split at hl
  · cases hl
  · cases h1 : armIsa.assignArgs f.as <;> cases h2 : armIsa.assignRets f.rs <;>
      rw [h1, h2] at hl <;> dsimp only at hl
    all_goals try cases hl
    cases h3 : Rega.bindAbiParams _ _ _ _ <;> rw [h3] at hl <;> dsimp only at hl
    · cases hl
    · split at hl
      · simp only [Except.ok.injEq] at hl; subst hl
        exact pairDirs_ne_nil_of_ne_nil (List.cons_ne_nil _ _)
      · cases hl

/-- End-to-end Arm64 lowering soundness after the `pairDirs` (`stp`/`ldp`) peephole pass
(with indirect jump tables `tables`): if `Rega.lowerFn` emits `origCode` and `pairDirs origCode`
appears at `k₀` inside `host`, then the paired machine code in `host` satisfies
`Func.spec Γ f.body`. -/
theorem lowerFn_pair_tables_correct (host : armMach.Host) (hints : armIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn armIsa hints E f tables = .ok origCode)
    (hc : (pairDirs origCode).IsInfixAt (armMach.prog host) k₀)
    (hu : armTarget.LabelsUnique host) (hfr : Rega.effFrame armIsa hints E tables ≤ n)
    (hn : n + armFrame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTarget.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armIsa hints E tables + armFrame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTarget.Defined host g ∧ nX ≤ n)
    (htables : armTarget.TablesOk host tables) :
    armTarget.FnSpec host f.name (Func.spec Γ f.body) n nX := by
  have hne : pairDirs origCode ≠ [] := lowerFn_pairDirs_ne_nil hl
  have hdrop : (armMach.prog host).drop k₀ ≠ [] := by
    intro hd; rw [List.IsInfixAt, hd, List.prefix_nil] at hc; exact hne hc
  have hklt : k₀ < (armMach.prog host).length := by
    cases Nat.lt_or_ge k₀ (armMach.prog host).length with
    | inl h => exact h
    | inr h => exact absurd (List.drop_of_length_le h) hdrop
  have hlen : k₀ + (pairDirs origCode).length ≤ (armMach.prog host).length := by
    have hl' := List.IsPrefix.length_le hc; rw [List.length_drop] at hl'; omega
  let hp : PairHost := ⟨host, origCode, k₀, hlen, hc⟩
  have hcOrig : origCode.IsInfixAt (pairTarget.mach.prog hp) k₀ := by
    dsimp only [pairTarget, pairMach, origProg, List.IsInfixAt]
    have htake : ((armMach.prog host).take k₀).length = k₀ :=
      List.length_take_of_le (Nat.le_of_lt hklt)
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq htake.symm),
      List.drop_of_length_le (Nat.le_of_eq htake), List.nil_append]
    exact ⟨_, rfl⟩
  have hpair := Rega.lowerFn_tables_correct pairTarget hp hints E tables f Γ n nX bound
    hwf hl hcOrig (pair_labelsUnique hu) hfr hn
    (fun g as bs hmem => ⟨pair_fnSpec_of_arm (hcal g as bs hmem).1, (hcal g as bs hmem).2⟩)
    (fun g hmem => ⟨pair_defined_iff.mpr (hex g hmem).1, (hex g hmem).2⟩)
    (pair_tablesOk_of_arm htables)
  exact arm_fnSpec_of_pair hpair

/-- End-to-end Arm64 lowering soundness after the `pairDirs` (`stp`/`ldp`) peephole pass:
if `Rega.lowerFn` emits `origCode` and `pairDirs origCode` appears at `k₀` inside `host`, then
the paired machine code in `host` satisfies `Func.spec Γ f.body`. -/
theorem lowerFn_pair_correct (host : armMach.Host) (hints : armIsa.Hints) (E : Rega.Ext)
    (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn armIsa hints E f = .ok origCode)
    (hc : (pairDirs origCode).IsInfixAt (armMach.prog host) k₀)
    (hu : armTarget.LabelsUnique host) (hfr : Rega.effFrame armIsa hints E ≤ n)
    (hn : n + armFrame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTarget.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armIsa hints E + armFrame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTarget.Defined host g ∧ nX ≤ n) :
    armTarget.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  lowerFn_pair_tables_correct host hints E [] f Γ n nX bound hwf hl hc hu hfr hn hcal hex
    (armTarget.TablesOk_nil host)

/-! ## 3. Large-Code-Model (`±4 GiB` `ADRP + ADD :lo12:`) `armTargetLarge` & `pairTargetLarge` -/

/-- Large-code-model (`±4 GiB`) AAPCS64 Arm64 scalar `Isa` (`ADRP + ADD :lo12:` `callTable`). -/
@[reducible] def armIsaLarge : Isa :=
  { armIsa with frame := armFrameLarge }

/-- Firewall theorem exposing `armFrameLargeSpec.spec` without exporting `FrameLemmas`. -/
theorem arm_frameLargeSpec : FrameSpec armMach armFrameLarge armCondReads armFramePreds :=
  armFrameLargeSpec.spec

/-- AAPCS64 Arm64 large-code-model `FrameTarget` (`ADRP + ADD :lo12:` `callTable`). -/
def armFrameLargeTarget : FrameTarget armMach armFrameLarge armCondReads where
  toFramePreds := armFramePreds
  spec := arm_frameLargeSpec

/-- Verified AAPCS64 Arm64 large-code-model (`±4 GiB`) scalar `Target`. -/
@[reducible] def armTargetLarge : Target where
  toIsa := armIsaLarge
  mach := armMach
  gprSpec := armTarget.gprSpec
  frameSpec := armFrameLargeTarget
  vecSpec := armTarget.vecSpec
  gprSpecExt := armTarget.gprSpecExt

theorem pairFrameLargeSpec :
    FrameSpec pairMach armFrameLarge armGpr.condReads pairFramePreds where
  sp_disj := pairFrameSpec.sp_disj
  scratch_disj := pairFrameSpec.scratch_disj
  cs_disj := pairFrameSpec.cs_disj
  ra_disj := pairFrameSpec.ra_disj
  argRegs_nodup := pairFrameSpec.argRegs_nodup
  retRegs_nodup := pairFrameSpec.retRegs_nodup
  retAddr_region := pairFrameSpec.retAddr_region
  raReg_of_raRegs := pairFrameSpec.raReg_of_raRegs
  slots_le_frameSize := pairFrameSpec.slots_le_frameSize
  spOk_frame := pairFrameSpec.spOk_frame
  spEntry_call := pairFrameSpec.spEntry_call
  labelAddr_eq := pairFrameSpec.labelAddr_eq
  label_spec := pairFrameSpec.label_spec
  prologue_spec := pairFrameSpec.prologue_spec
  epilogue_spec := pairFrameSpec.epilogue_spec
  slotSt_spec := pairFrameSpec.slotSt_spec
  slotLd_spec := pairFrameSpec.slotLd_spec
  canonAbi_spec := pairFrameSpec.canonAbi_spec
  call_spec := pairFrameSpec.call_spec
  exitJmp_spec := pairFrameSpec.exitJmp_spec
  ret_spec := pairFrameSpec.ret_spec
  enterFn_spec := pairFrameSpec.enterFn_spec
  leaveFn_spec := pairFrameSpec.leaveFn_spec
  callIdxReg_disj := pairFrameSpec.callIdxReg_disj
  callTable_spec {hp k tblName r idx s G post} hr hc hidx hmem hcont := by
    refine lift_local_run hc (armCallTableLarge_nonpair tblName hr) fun hiff hc' _ hend => ?_
    refine armTargetLarge.frameSpec.spec.callTable_spec hr hc' hidx hmem
      fun s' hsp hfr hra hm => ?_
    refine Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [pairMach] at hcont ⊢
    exact hcont s' hsp hfr (by rw [hend]; exact hra) (by rw [hend]; exact hm)
  roAddr_spec := pairFrameSpec.roAddr_spec
  spOff_spec := pairFrameSpec.spOff_spec
  spFrame_aligned := pairFrameSpec.spFrame_aligned
  callIndReg_disj := pairFrameSpec.callIndReg_disj
  callInd_spec := pairFrameSpec.callInd_spec
  fnAddr_spec := pairFrameSpec.fnAddr_spec

def pairFrameLargeTarget : FrameTarget pairMach armFrameLarge armGpr.condReads where
  toFramePreds := pairFramePreds
  spec := pairFrameLargeSpec

@[reducible] def pairTargetLarge : Target where
  toIsa := armIsaLarge
  mach := pairMach
  gprSpec := pairGprSpec
  frameSpec := pairFrameLargeTarget
  vecSpec :=
    VecTarget.empty pairMach armGpr.condReads armFrameLarge.sp armScratch pairFramePreds.spOk
  gprSpecExt := pairGprSpecExt

private theorem armIsaLarge_assignSig (ts : List Ty) (gs : List Reg) (vs : List Empty) :
    armIsaLarge.assignSig ts gs vs = armIsa.assignSig ts gs vs := by
  induction ts generalizing gs vs with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> cases gs <;> cases vs <;>
      simp only [Isa.assignSig, armIsaLarge, armIsa, armFrameLarge, ih]

private theorem armIsaLarge_assignArgs (as : List Ty) :
    armIsaLarge.assignArgs as = armIsa.assignArgs as :=
  armIsaLarge_assignSig as _ _

private theorem armIsaLarge_assignRets (rs : List Ty) :
    armIsaLarge.assignRets rs = armIsa.assignRets rs :=
  armIsaLarge_assignSig rs _ _

theorem armTargetLarge_tablesOk_iff {h : armMach.Host} {tables : List CallTable} :
    armTargetLarge.TablesOk h tables ↔ armTarget.TablesOk h tables := Iff.rfl

theorem armTargetLarge_roAddrOk_iff {h : armMach.Host} {ro : RoState} :
    armTargetLarge.RoAddrOk h ro ↔ armTarget.RoAddrOk h ro := Iff.rfl

theorem armTargetLarge_fnSpec_iff {h : armMach.Host} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat} :
    armTargetLarge.FnSpec h g spec n nX ↔ armTarget.FnSpec h g spec n nX := by
  dsimp only [Target.FnSpec, Target.FnSpecGen, Target.FnSpecAtStep, Target.ArgsIn, Target.RetsIn,
    Target.Entry, Target.Exit, Target.Restored, Target.Defined, armTargetLarge, armTarget,
    armFrameLargeTarget, armFrameTarget]
  simp only [armIsaLarge_assignArgs, armIsaLarge_assignRets]

theorem armTargetLarge_fnSpecRo_iff {h : armMach.Host} {ro : RoState} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat} :
    armTargetLarge.FnSpecRo h ro g spec n nX ↔ armTarget.FnSpecRo h ro g spec n nX := by
  dsimp only [Target.FnSpecRo, Target.FnSpecGen, Target.FnSpecAtStep, Target.ArgsIn, Target.RetsIn,
    Target.Entry, Target.Exit, Target.Restored, Target.Defined, armTargetLarge, armTarget,
    armFrameLargeTarget, armFrameTarget]
  simp only [armIsaLarge_assignArgs, armIsaLarge_assignRets]

theorem pairTargetLarge_fnSpec_iff {hp : PairHost} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat} :
    pairTargetLarge.FnSpec hp g spec n nX ↔ pairTarget.FnSpec hp g spec n nX := by
  dsimp only [Target.FnSpec, Target.FnSpecGen, Target.FnSpecAtStep, Target.ArgsIn, Target.RetsIn,
    Target.Entry, Target.Exit, Target.Restored, Target.Defined, pairTargetLarge, pairTarget,
    pairFrameLargeTarget, pairFrameTarget]
  simp only [armIsaLarge_assignArgs, armIsaLarge_assignRets]

theorem pairTargetLarge_fnSpecRo_iff {hp : PairHost} {ro : RoState} {g : Sym} {as bs : List Ty}
    {spec : Tup Val as → Mem 64 → Post bs → XPost → Prop} {n nX : Nat} :
    pairTargetLarge.FnSpecRo hp ro g spec n nX ↔ pairTarget.FnSpecRo hp ro g spec n nX := by
  dsimp only [Target.FnSpecRo, Target.FnSpecGen, Target.FnSpecAtStep, Target.ArgsIn, Target.RetsIn,
    Target.Entry, Target.Exit, Target.Restored, Target.Defined, pairTargetLarge, pairTarget,
    pairFrameLargeTarget, pairFrameTarget]
  simp only [armIsaLarge_assignArgs, armIsaLarge_assignRets]

theorem pair_tablesOk_large_of_arm {hp : PairHost} {tables : List CallTable}
    (ht : armTargetLarge.TablesOk hp.base tables) :
    pairTargetLarge.TablesOk hp tables :=
  pair_tablesOk_of_arm (armTargetLarge_tablesOk_iff.mp ht)

private theorem lowerFn_pairDirs_ne_nil_large {hints : armIsaLarge.Hints} {E : Rega.Ext} {f : Fn}
    {tables : List CallTable} {origCode : List Directive}
    (hl : Rega.lowerFn armIsaLarge hints E f tables = .ok origCode) :
    pairDirs origCode ≠ [] := by
  dsimp only [Rega.lowerFn] at hl
  split at hl
  · cases hl
  · cases h1 : armIsaLarge.assignArgs f.as <;> cases h2 : armIsaLarge.assignRets f.rs <;>
      rw [h1, h2] at hl <;> dsimp only at hl
    all_goals try cases hl
    cases h3 : Rega.bindAbiParams _ _ _ _ <;> rw [h3] at hl <;> dsimp only at hl
    · cases hl
    · split at hl
      · simp only [Except.ok.injEq] at hl; subst hl
        exact pairDirs_ne_nil_of_ne_nil (List.cons_ne_nil _ _)
      · cases hl

/-- End-to-end Arm64 large-code-model (`ADRP + ADD :lo12:` `callTable`, `±4 GiB`) lowering
soundness after `pairDirs`, with indirect jump tables `tables`. -/
theorem lowerFn_pair_large_tables_correct (host : armMach.Host) (hints : armIsaLarge.Hints)
    (E : Rega.Ext) (tables : List CallTable) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn armIsaLarge hints E f tables = .ok origCode)
    (hc : (pairDirs origCode).IsInfixAt (armMach.prog host) k₀)
    (hu : armTargetLarge.LabelsUnique host) (hfr : Rega.effFrame armIsaLarge hints E tables ≤ n)
    (hn : n + armFrameLarge.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTargetLarge.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armIsaLarge hints E tables + armFrameLarge.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTargetLarge.Defined host g ∧ nX ≤ n)
    (htables : armTargetLarge.TablesOk host tables) :
    armTargetLarge.FnSpec host f.name (Func.spec Γ f.body) n nX := by
  have hne : pairDirs origCode ≠ [] := lowerFn_pairDirs_ne_nil_large hl
  have hdrop : (armMach.prog host).drop k₀ ≠ [] := by
    intro hd; rw [List.IsInfixAt, hd, List.prefix_nil] at hc; exact hne hc
  have hklt : k₀ < (armMach.prog host).length := by
    cases Nat.lt_or_ge k₀ (armMach.prog host).length with
    | inl h => exact h
    | inr h => exact absurd (List.drop_of_length_le h) hdrop
  have hlen : k₀ + (pairDirs origCode).length ≤ (armMach.prog host).length := by
    have hl' := List.IsPrefix.length_le hc; rw [List.length_drop] at hl'; omega
  let hp : PairHost := ⟨host, origCode, k₀, hlen, hc⟩
  have hcOrig : origCode.IsInfixAt (pairTargetLarge.mach.prog hp) k₀ := by
    dsimp only [pairTargetLarge, pairMach, origProg, List.IsInfixAt]
    have htake : ((armMach.prog host).take k₀).length = k₀ :=
      List.length_take_of_le (Nat.le_of_lt hklt)
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq htake.symm),
      List.drop_of_length_le (Nat.le_of_eq htake), List.nil_append]
    exact ⟨_, rfl⟩
  have hpair := Rega.lowerFn_tables_correct pairTargetLarge hp hints E tables f Γ n nX bound
    hwf hl hcOrig (pair_labelsUnique hu) hfr hn
    (fun g as bs hmem =>
      ⟨pairTargetLarge_fnSpec_iff.mpr
          (pair_fnSpec_of_arm (armTargetLarge_fnSpec_iff.mp (hcal g as bs hmem).1)),
        (hcal g as bs hmem).2⟩)
    (fun g hmem => ⟨pair_defined_iff.mpr (hex g hmem).1, (hex g hmem).2⟩)
    (pair_tablesOk_large_of_arm htables)
  exact armTargetLarge_fnSpec_iff.mpr (arm_fnSpec_of_pair (pairTargetLarge_fnSpec_iff.mp hpair))

/-- End-to-end Arm64 large-code-model (`ADRP + ADD :lo12:` `callTable`, `±4 GiB`) lowering
soundness after `pairDirs`, with indirect jump tables `tables` and SLRO `.rodata` state `ro`
(for direct composition with `Arm64.Native.byteSemRo` / `spec_byteSemRo_of_fnSpecRo`). -/
theorem lowerFn_pair_large_tables_ro_correct (host : armMach.Host) (hints : armIsaLarge.Hints)
    (E : Rega.Ext) (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (n nX : Nat)
    (bound : Sym → Nat) {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn armIsaLarge hints E f tables = .ok origCode)
    (hc : (pairDirs origCode).IsInfixAt (armMach.prog host) k₀)
    (hu : armTargetLarge.LabelsUnique host) (hfr : Rega.effFrame armIsaLarge hints E tables ≤ n)
    (hn : n + armFrameLarge.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTargetLarge.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armIsaLarge hints E tables + armFrameLarge.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTargetLarge.Defined host g ∧ nX ≤ n)
    (htables : armTargetLarge.TablesOk host tables)
    (hro : armTargetLarge.RoAddrOk host ro) :
    armTargetLarge.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX := by
  have hne : pairDirs origCode ≠ [] := lowerFn_pairDirs_ne_nil_large hl
  have hdrop : (armMach.prog host).drop k₀ ≠ [] := by
    intro hd; rw [List.IsInfixAt, hd, List.prefix_nil] at hc; exact hne hc
  have hklt : k₀ < (armMach.prog host).length := by
    cases Nat.lt_or_ge k₀ (armMach.prog host).length with
    | inl h => exact h
    | inr h => exact absurd (List.drop_of_length_le h) hdrop
  have hlen : k₀ + (pairDirs origCode).length ≤ (armMach.prog host).length := by
    have hl' := List.IsPrefix.length_le hc; rw [List.length_drop] at hl'; omega
  let hp : PairHost := ⟨host, origCode, k₀, hlen, hc⟩
  have hcOrig : origCode.IsInfixAt (pairTargetLarge.mach.prog hp) k₀ := by
    dsimp only [pairTargetLarge, pairMach, origProg, List.IsInfixAt]
    have htake : ((armMach.prog host).take k₀).length = k₀ :=
      List.length_take_of_le (Nat.le_of_lt hklt)
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq htake.symm),
      List.drop_of_length_le (Nat.le_of_eq htake), List.nil_append]
    exact ⟨_, rfl⟩
  have hpair := Rega.lowerFn_tables_ro_correct pairTargetLarge hp hints E tables ro f Γ n nX bound
    hwf hl hcOrig (pair_labelsUnique hu) hfr hn
    (fun g as bs hmem =>
      ⟨pairTargetLarge_fnSpecRo_iff.mpr
          (pair_fnSpecRo_of_arm (armTargetLarge_fnSpecRo_iff.mp (hcal g as bs hmem).1)),
        (hcal g as bs hmem).2⟩)
    (fun g hmem => ⟨pair_defined_iff.mpr (hex g hmem).1, (hex g hmem).2⟩)
    (pair_tablesOk_large_of_arm htables) (pair_roAddrOk_of_arm hro)
  exact armTargetLarge_fnSpecRo_iff.mpr
    (arm_fnSpecRo_of_pair (pairTargetLarge_fnSpecRo_iff.mp hpair))

end LeanQbe.T.Arm64

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.CtIselProof
public import LeanQbe.T.Rv32.CompileProof

/-!
# RV32IM Constant-Time Compiler Soundness — Directive Level (`LeanQbe.T.Rv32.CtCompileBase`)

Instantiates the unified parametric RV32IM compiler proof (`Rv32ExecCtx` / `Rv32ExecSem` in
`LeanQbe.T.Rv32.CompileProof`) with RISC-V `Zkt` constant-time omnisemantics
(`Kraken.RISCV.CT.stepCT .rv32im .zkt`) and deterministic public leakage simulation
(`PubSteps` / `PubRun` from `LeanQbe.T.Rv32.CtIselBase`):

1. **Calling-Convention & Body CT Invariants (`FnExitPubOk`, `BodyPubOk`, `Rv32FnPostCT`,
   `Rv32FnSpecCT`, `LabelEnvRelCT`, `CallEnvRelCT`, `mkGroupContsCT`)**.
2. **Constant-Time `Rv32ExecSem` Instance (`ctExecCtx`, `ctExecSem`)**.
3. **Body, Single-Function & Acyclic Module CT Soundness (`compileTFlat_ct`, `compileTBlocks_ct`,
   `compileTFlatFn_ctSpec_aligned`, `compileTFlatFn_ctSpec`, `compileTFlatModule_ctSpec_aligned`,
   `compileTFlatModule_ctSpec`)** derived directly from `compileTFlatM`, `compileTBlocksM`,
   `compileTFlatFnM_aligned`, and `compileTFlatModuleM_aux`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.CT
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

public section

/-! ## 1. Label Stepping & Calling-Convention CT Contracts -/

/-- Step both `stepCT` and `PubSteps` silently across `.label lbl` at index `k`. -/
private theorem stepCT_label_with_pub [Host] {k : Nat} {lbl : Label}
    {post : MachineStateCT 32 → Prop}
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk : Host.prog[k]? = some (.label lbl))
    (hpsK : ps.k = k) (hag : PubStateAgrees ps s)
    (hnext :
      PubSteps ps [] [] { ps with k := k + 1 } →
      PubStateAgrees { ps with k := k + 1 } s →
      Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf (k + 1)⟩, tr⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ := by
  have hpub : pubStepSilent ps = some ({ ps with k := k + 1 }, []) := by
    rcases ps with ⟨_, _, _, _, _, _, _, _⟩
    obtain ⟨hh, _, _, _⟩ := hag
    dsimp only at hh hpsK ⊢
    subst hh; subst hpsK
    unfold pubStepSilent
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    rw [hk]; rfl
  apply stepCT_label hk
  exact hnext (PubSteps.singleSilent hag.1 hpub) ⟨hag.1, hag.2.1, hag.2.2.1, hag.2.2.2⟩

/-- Public abstract state invariant inside a compiled function body with frame pointer `sp1`,
saved return address `ra`, outer saved-RA stack `raStack₀`, and outer return-index stack
`retIdxStack₀`. -/
@[expose] def BodyPubOk (sp1 ra : BitVec 32) (raStack₀ : List (BitVec 32))
    (retIdxStack₀ : List Nat) (ps : PubState) (s : MachineData 32) : Prop :=
  PubStateAgrees ps s ∧
  ps.sp = sp1 ∧
  ps.raStack = ra :: raStack₀ ∧
  ps.retIdxStack = retIdxStack₀

/-- Relationship between entry `ps₀` and post-`JALR` `ps'` upon function return:
halts when `ps₀.retIdxStack = []` (top-level call) and pops `kRet` while preserving
`PubStateAgrees` and outer stack metadata when returning to an internal caller. -/
@[expose] def FnExitPubOk (ps₀ : PubState) (ra : BitVec 32) (ps' : PubState)
    (dRet : MachineData 32) : Prop :=
  match ps₀.retIdxStack with
  | [] => ps'.halted = true
  | kRet :: rest =>
    PubStateAgrees ps' dRet ∧
    ps'.k = kRet ∧
    ps'.sp = ps₀.sp ∧
    ps'.raReg = ra ∧
    ps'.raStack = ps₀.raStack ∧
    ps'.retIdxStack = rest

/-- Function-return machine + leakage postcondition for a constant-time RV32IM call returning to
`ra` from entry trace origin `(src₀, ps₀, tgt₀)`. -/
@[expose] def Rv32FnPostCT [Host] {rs : List Ty} (Q : PostG LeanQbe.T.CT.LeakTrace rs)
    (initRegs : RegFile 32) (ra : BitVec 32) (bound : Nat) (R : Mem 32 → Prop)
    (src₀ : LeanQbe.T.CT.LeakTrace) (ps₀ : PubState) (tgt₀ : Kraken.RISCV.CT.LeakTrace 32)
    (st : MachineStateCT 32) : Prop :=
  st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
  ∃ rets m32' m64' srcΔ tgtΔ ps',
    MemEmb m32' m64' ∧
    Q rets m64' (src₀ ++ srcΔ) ∧
    Rv32RetsIn st.ms.data.regs rets ∧
    Rv32Restored initRegs st.ms.data.regs ∧
    (st.ms.data.dmem =⋆ Eq m32' ⋆ Reserve bound (initRegs.get .sp) ⋆ R) ∧
    PubSteps ps₀ srcΔ tgtΔ ps' ∧
    FnExitPubOk ps₀ ra ps' st.ms.data ∧
    st.leak = tgt₀ ++ tgtΔ

/-- Directive-level RV32IM constant-time calling-convention contract over `[Host]` for symbol `sym`
implementing `spec : SpecG LeanQbe.T.CT.LeakTrace as rs` within stack bound `bound`. -/
@[expose] def Rv32FnSpecCT [Host] {as rs : List Ty} (sym : Sym)
    (spec : SpecG LeanQbe.T.CT.LeakTrace as rs) (bound : Nat) : Prop :=
  ∀ (args : Tup Val as) (m32 : Mem 32) (m64 : Mem 64)
    (Q : PostG LeanQbe.T.CT.LeakTrace rs)
    (s : MachineData 32) (ra : BitVec 32) (R : Mem 32 → Prop)
    (src₀ : LeanQbe.T.CT.LeakTrace) (ps₀ : PubState)
    (tgt₀ : Kraken.RISCV.CT.LeakTrace 32) (kEntry : Nat),
    Host.prog[kEntry]? = some (.label sym) →
    ps₀.k = kEntry →
    PubStateAgrees ps₀ s →
    MemEmb m32 m64 →
    spec args m64 src₀ Q (fun _ _ _ _ _ => False) →
    ra.toNat % 4 = 0 →
    Rv32ArgsIn s.regs args →
    s.regs.get .ra = ra →
    (s.regs.get .sp).toNat % 16 = 0 →
    bound ≤ (s.regs.get .sp).toNat →
    (s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R) →
    Eventually (stepCT .rv32im .zkt Host.exe)
      (Rv32FnPostCT Q s.regs ra bound R src₀ ps₀ tgt₀)
      ⟨⟨s, Kraken.label! sym⟩, tgt₀⟩

/-- Relational invariant between `TFlat`'s CT continuation environment `ls` and the compiler's
block label stack `lblStack : List (Label × Nat)` relative to fixed function-entry trace origin
`(src₀, ps₀, tgt₀)`. -/
@[expose] def LabelEnvRelCT [Host] (finalPost : MachineStateCT 32 → Prop)
    (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (tmpBase numSlots : Nat) (R_body : Mem 32 → Prop)
    (src₀ : LeanQbe.T.CT.LeakTrace) (ps₀ : PubState) (tgt₀ : Kraken.RISCV.CT.LeakTrace 32)
    (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts))
    (lblStack : List (Label × Nat)) : Prop :=
  ∃ hlen : ls.length = lblStack.length,
    ∀ idx (hidx : idx < ls.length),
      let entry := lblStack[idx]'(by omega)
      let ts := ls[idx].1
      let J := ls[idx].2
      entry.2 ≤ vs.length ∧
      entry.2 + ts.length ≤ tmpBase ∧
      (∃ (kLbl : Nat), Host.prog[kLbl]? = some (.label entry.1)) ∧
      ∀ xs m64 srcCur, J xs m64 srcCur →
        ∀ s slots m32 ps srcPref tgtPref (kLbl : Nat),
          srcCur = src₀ ++ srcPref →
          Host.prog[kLbl]? = some (.label entry.1) →
          ps.k = kLbl →
          PubSteps ps₀ srcPref tgtPref ps →
          BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s →
          BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
          SlotPrefixHolds vs slots entry.2 →
          TupSlotsHold slots entry.2 xs →
          Eventually (stepCT .rv32im .zkt Host.exe) finalPost
            ⟨⟨s, Kraken.label! entry.1⟩, tgt₀ ++ tgtPref⟩

/-- Callee environment invariant for constant-time internal RV32IM calls. -/
@[expose] def CallEnvRelCT [Host] (Γ : WpEnvG LeanQbe.T.CT.LeakTrace) (allowed : List SigEntry)
    (called : List Sym) (calleeBudget : Nat) : Prop :=
  ∀ g as bs, (g, as, bs) ∈ allowed → g ∈ called →
    Rv32HostOk ∧
    (∃ (kCallee : Nat), Host.prog[kCallee]? = some (.label g)) ∧
    ∃ calleeBound, calleeBound ≤ calleeBudget ∧
      Rv32FnSpecCT g (Γ.call g as bs) calleeBound

/-- Concrete CT machine continuations chosen for a `.group` block list `entries`. -/
@[expose] def mkGroupContsCT [Host] (finalPost : MachineStateCT 32 → Prop)
    (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (numSlots : Nat) (R_body : Mem 32 → Prop)
    (src₀ : LeanQbe.T.CT.LeakTrace) (ps₀ : PubState) (tgt₀ : Kraken.RISCV.CT.LeakTrace 32)
    (vs : List ((t : Ty) × Val t)) :
    (sig : List (List Ty)) → List (Label × Nat) → Tup (ContG LeanQbe.T.CT.LeakTrace) sig
  | [], _ => ()
  | _ :: sig, (lbl, _) :: rest =>
    (fun xs m64 srcCur =>
      ∀ s slots m32 ps srcPref tgtPref (kLbl : Nat),
        srcCur = src₀ ++ srcPref →
        Host.prog[kLbl]? = some (.label lbl) →
        ps.k = kLbl →
        PubSteps ps₀ srcPref tgtPref ps →
        BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s →
        BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
        SlotPrefixHolds vs slots vs.length →
        TupSlotsHold slots vs.length xs →
        Eventually (stepCT .rv32im .zkt Host.exe) finalPost
          ⟨⟨s, Kraken.label! lbl⟩, tgt₀ ++ tgtPref⟩,
     mkGroupContsCT finalPost initRegs ra sp1 numSlots R_body src₀ ps₀ tgt₀ vs sig rest)
  | _ :: sig, [] =>
    (fun _ _ _ => False,
     mkGroupContsCT finalPost initRegs ra sp1 numSlots R_body src₀ ps₀ tgt₀ vs sig [])

/-! ## 2. Constant-Time `Rv32ExecSem` Instance (`ctExecCtx`, `ctExecSem`) -/

private abbrev CtOrigin : Type :=
  LeanQbe.T.CT.LeakTrace × PubState × Kraken.RISCV.CT.LeakTrace 32

private abbrev CtMeta : Type :=
  PubState × LeanQbe.T.CT.LeakTrace × Kraken.RISCV.CT.LeakTrace 32

private abbrev ctExecCtx [Host] :
    Rv32ExecCtx LeanQbe.T.CT.LeakTrace (ObsSem.ctDefault .portable) CtOrigin CtMeta where
  worldOf orig mt := orig.1 ++ mt.2.1
  OriginOk orig initRegs := orig.2.1.sp = initRegs.get .sp
  MetaOk orig sp1 ra k0 mt s :=
    mt.1.k = k0 ∧
    BodyPubOk sp1 ra orig.2.1.raStack orig.2.1.retIdxStack mt.1 s ∧
    PubSteps orig.2.1 mt.2.1 mt.2.2 mt.1
  LabelOk lbl := ∃ (kLbl : Nat), Host.prog[kLbl]? = some (.label lbl)
  LabelMetaOk orig sp1 ra lbl mt s :=
    ∃ (kLbl : Nat),
      Host.prog[kLbl]? = some (.label lbl) ∧
      mt.1.k = kLbl ∧
      BodyPubOk sp1 ra orig.2.1.raStack orig.2.1.retIdxStack mt.1 s ∧
      PubSteps orig.2.1 mt.2.1 mt.2.2 mt.1
  PlainCode p := IsStraightRv32im p ∧ ∃ b', PubPlainSeq p false b'
  FnSpecEntry sym spec bound :=
    (∃ (kEntry : Nat), Host.prog[kEntry]? = some (.label sym)) ∧
    Rv32FnSpecCT sym spec bound
  RunAt Q initRegs ra bound R orig s pc mt :=
    Eventually (stepCT .rv32im .zkt Host.exe)
      (Rv32FnPostCT Q initRegs ra bound R orig.1 orig.2.1 orig.2.2)
      ⟨⟨s, pc⟩, orig.2.2 ++ mt.2.2⟩

private theorem ctExecSem [Host] : Rv32ExecSem ctExecCtx where
  onHlt_false _ h := h
  fnSpecEntry_conseq hle hfn :=
    ⟨hfn.1, fun args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry hk hps hag hemb hsp =>
      hfn.2 args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry hk hps hag hemb (hle _ _ _ _ _ hsp)⟩
  labelOk_of_getElem? hk := ⟨_, hk⟩
  plain_storeRegs h hne :=
    ⟨isStraightRv32im_emitStoreRegsToSlots h, pubPlainSeq_emitStoreRegsToSlots h hne false⟩
  plain_loadArgs h hne :=
    ⟨isStraightRv32im_emitLoadArgsToRegs h, pubPlainSeq_emitLoadArgsToRegs _ h hne false⟩
  plain_loadBool h :=
    ⟨isStraightRv32im_emitLoadArg h,
     pubPlainSeq_emitLoadArg h (by decide) (by decide) (by decide) false⟩
  plain_parMoves h :=
    ⟨isStraightRv32im_emitParallelArgMoves h, pubPlainSeq_emitParallelArgMoves h false⟩
  step_block_label := by
    intro _ _ _ _ _ _ k0 _ orig lbl s mt hk0 hlm hcont
    obtain ⟨kLbl, hkLbl, hpsK, hpubOk, hsteps⟩ := hlm
    have hkEq : kLbl = k0 := Host.labelsUnique kLbl k0 lbl hkLbl hk0
    rw [hkEq] at hpsK
    rw [Host.label!_eq_addrOf hk0]
    apply stepCT_label_with_pub hk0 hpsK hpubOk.1
    intro hstepLbl hag'
    exact hcont ({ mt.1 with k := k0 + 1 }, mt.2.1, mt.2.2) rfl
      ⟨rfl, ⟨hag', hpubOk.2.1, hpubOk.2.2.1, hpubOk.2.2.2⟩,
        by simpa using hsteps.trans hstepLbl⟩
  step_plain := by
    intro _ _ _ _ _ _ k0 _ orig p P s mt hp hkP hmt hwp hcont
    obtain ⟨hstr, _, hplain⟩ := hp
    obtain ⟨hpsK, hpubOk, hsteps⟩ := hmt
    have hev := stepCT_of_wp_pubPlainSeq (tr := orig.2.2 ++ mt.2.2) hplain hstr.2.2 hkP hwp
      hpsK hpubOk.1 (fun h => by cases h)
    refine eventually_trans _ _ _ _ hev ?_
    rintro ⟨⟨s', pc'⟩, lk'⟩ ⟨hpc', hq', ps', Δ, hag', hk', hsp', _, hras', hret', _, hst', hlk'⟩
    dsimp only at hpc' hq' hag' hlk' ⊢
    subst hpc'; subst hlk'
    rw [List.append_assoc]
    exact hcont s' (ps', mt.2.1, mt.2.2 ++ Δ) hq' rfl
      ⟨hk', ⟨hag', hsp'.trans hpubOk.2.1, hras'.trans hpubOk.2.2.1, hret'.trans hpubOk.2.2.2⟩,
        by simpa using hsteps.trans hst'⟩
  step_emitOp := by
    intro _ _ _ _ _ _ k0 _ orig _ rTy code args dst slotOf cOp slots F xs P s mt
      hop hkOp hmt hsp hmem hargs hdst hwp hcont
    obtain ⟨hpsK, hpubOk, hsteps⟩ := hmt
    have hevOp := emitOp_ct code args [dst] slotOf hop
      (tr := orig.2.2 ++ mt.2.2)
      (Q := fun s' => ∃ r' dmem' w, ∃ (v : Val rTy),
        s' = { s with regs := r', dmem := dmem' } ∧
        ScratchOnly s.regs r' ∧
        (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dst w) ⋆ F) ∧
        Rv32ValHolds w rTy v ∧
        P v ((orig.1 ++ mt.2.1) ++ code.leakEvents .portable xs))
      hsp hmem hargs (fun d hd => by simp at hd; subst hd; exact hdst)
      (OpCode.wp_mono code xs (fun (v, ()) hv r' dmem' w hscr hdmem' hholds =>
        ⟨r', dmem', w, v, rfl, hscr, hdmem', hholds, hv⟩) hwp)
      hkOp hpsK hpubOk.1
    refine eventually_trans _ _ _ _ hevOp ?_
    rintro ⟨⟨s', pc'⟩, lk'⟩
      ⟨hpc', ⟨r', dmem', w, v, hsEq, hscr, hdmem', hholds, hres⟩,
        ps', Δ, hag', hk', hsp', _, hras', hret', hsteps', hleak'⟩
    dsimp only at hpc' hsEq hag' hleak' ⊢
    subst hpc'; subst hsEq; subst hleak'
    rw [List.append_assoc] at hres ⊢
    exact hcont r' dmem' w v (ps', mt.2.1 ++ code.leakEvents .portable xs, mt.2.2 ++ Δ)
      hscr hdmem' hholds hres
      ⟨hk', ⟨hag', hsp'.trans hpubOk.2.1, hras'.trans hpubOk.2.2.1, hret'.trans hpubOk.2.2.2⟩,
        hsteps.trans hsteps'⟩
  step_emitLoadHeap := by
    intro _ _ _ _ _ _ k0 _ orig t a dst slotOf cL slots m32 m64 F addr64 v P s mt
      hl hkL hmt hsp hmem hemb harg hload hdst hwp hcont
    obtain ⟨hpsK, hpubOk, hsteps⟩ := hmt
    have hevL := emitLoadHeap_ct t a dst slotOf hl
      (tr := orig.2.2 ++ mt.2.2)
      (Q := fun s' => ∃ r' dmem' w,
        s' = { s with regs := r', dmem := dmem' } ∧
        ScratchOnly s.regs r' ∧
        (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dst w) ⋆ Eq m32 ⋆ F) ∧
        Rv32ValHolds w t v)
      hsp hmem hemb harg hload hdst
      (fun r' dmem' w hscr hdmem' hholds => ⟨r', dmem', w, rfl, hscr, hdmem', hholds⟩)
      hkL hpsK hpubOk.1
    refine eventually_trans _ _ _ _ hevL ?_
    rintro ⟨⟨s', pc'⟩, lk'⟩
      ⟨hpc', ⟨r', dmem', w, hsEq, hscr, hdmem', hholds⟩,
        ps', Δ, hag', hk', hsp', _, hras', hret', hsteps', hleak'⟩
    dsimp only at hpc' hsEq hag' hleak' ⊢
    subst hpc'; subst hsEq; subst hleak'
    dsimp only [ObsSem.ctDefault] at hwp
    rw [List.append_assoc] at hwp ⊢
    exact hcont r' dmem' w (ps', mt.2.1 ++ [.load t addr64], mt.2.2 ++ Δ)
      hscr hdmem' hholds hwp
      ⟨hk', ⟨hag', hsp'.trans hpubOk.2.1, hras'.trans hpubOk.2.2.1, hret'.trans hpubOk.2.2.2⟩,
        hsteps.trans hsteps'⟩
  step_emitStoreHeap := by
    intro _ _ _ _ _ _ k0 _ orig t v a slotOf cS slots m32 m64 F addr64 val P s mt
      hs hkS hmt hsp hmem hemb hv ha hok hal hwp hcont
    obtain ⟨hpsK, hpubOk, hsteps⟩ := hmt
    have hevS := emitStoreHeap_ct t v a slotOf hs
      (tr := orig.2.2 ++ mt.2.2)
      (Q := fun s' => ∃ r' dmem' m32',
        s' = { s with regs := r', dmem := dmem' } ∧
        ScratchOnly s.regs r' ∧
        (dmem' =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32' ⋆ F) ∧
        MemEmb m32' (storeMem m64 t addr64 val))
      hsp hmem hemb hv ha hok hal
      (fun r' dmem' m32' hscr hdmem' hemb' => ⟨r', dmem', m32', rfl, hscr, hdmem', hemb'⟩)
      hkS hpsK hpubOk.1
    refine eventually_trans _ _ _ _ hevS ?_
    rintro ⟨⟨s', pc'⟩, lk'⟩
      ⟨hpc', ⟨r', dmem', m32', hsEq, hscr, hdmem', hemb'⟩,
        ps', Δ, hag', hk', hsp', _, hras', hret', hsteps', hleak'⟩
    dsimp only at hpc' hsEq hag' hleak' ⊢
    subst hpc'; subst hsEq; subst hleak'
    dsimp only [ObsSem.ctDefault] at hwp
    rw [List.append_assoc] at hwp ⊢
    exact hcont r' dmem' m32' (ps', mt.2.1 ++ [.store t addr64], mt.2.2 ++ Δ)
      hscr hdmem' hemb' hwp
      ⟨hk', ⟨hag', hsp'.trans hpubOk.2.1, hras'.trans hpubOk.2.2.1, hret'.trans hpubOk.2.2.2⟩,
        hsteps.trans hsteps'⟩
  step_bne := by
    intro _ _ _ _ _ _ kBne kLbl _ orig lblT b Pt Pf s mt hkBne hkLbl hmt ht0 hwp hT hE
    obtain ⟨hpsK, hpubOk, hsteps⟩ := hmt
    dsimp only [ObsSem.ctDefault] at hwp
    apply stepCT_bne_t0_x0 hkBne hkLbl ht0 hpsK hpubOk.1.1
    · intro htrue hstepBne
      rw [Host.label!_eq_addrOf hkLbl]
      apply stepCT_label_with_pub (ps := { mt.1 with k := kLbl }) hkLbl rfl
        ⟨hpubOk.1.1, hpubOk.1.2.1, hpubOk.1.2.2.1, hpubOk.1.2.2.2⟩
      intro hstepLbl hag2
      have hwpT := hwp.1 htrue
      rw [htrue, List.append_assoc] at hwpT
      rw [List.append_assoc]
      exact hT ({ mt.1 with k := kLbl + 1 }, mt.2.1 ++ [.branch true],
          mt.2.2 ++ [.execPc (Host.addrOf kBne), .branch true])
        hwpT
        ⟨rfl, ⟨hag2, hpubOk.2.1, hpubOk.2.2.1, hpubOk.2.2.2⟩,
          by simpa [List.append_assoc] using (hsteps.trans hstepBne).trans hstepLbl⟩
    · intro hfalse hstepBne
      have hwpE := hwp.2 hfalse
      rw [hfalse, List.append_assoc] at hwpE
      rw [List.append_assoc]
      exact hE ({ mt.1 with k := kBne + 1 }, mt.2.1 ++ [.branch false],
          mt.2.2 ++ [.execPc (Host.addrOf kBne), .branch false])
        hwpE
        ⟨rfl, ⟨⟨hpubOk.1.1, hpubOk.1.2.1, hpubOk.1.2.2.1, hpubOk.1.2.2.2⟩,
            hpubOk.2.1, hpubOk.2.2.1, hpubOk.2.2.2⟩,
          by simpa [List.append_assoc] using hsteps.trans hstepBne⟩
  step_jal_x0 := by
    intro _ _ _ _ _ _ kJal _ orig lbl P s mt hkJal hlblOk hmt hwp hcont
    obtain ⟨kLbl, hkLbl⟩ := hlblOk
    obtain ⟨hpsK, hpubOk, hsteps⟩ := hmt
    dsimp only [ObsSem.ctDefault] at hwp
    apply stepCT_jal_x0 hkJal hkLbl hpsK hpubOk.1.1
    intro hstepJal
    rw [List.append_assoc]
    exact hcont ({ mt.1 with k := kLbl }, mt.2.1,
        mt.2.2 ++ [.execPc (Host.addrOf kJal), .jump])
      hwp
      ⟨kLbl, hkLbl, rfl,
        ⟨⟨hpubOk.1.1, hpubOk.1.2.1, hpubOk.1.2.2.1, hpubOk.1.2.2.2⟩,
          hpubOk.2.1, hpubOk.2.2.1, hpubOk.2.2.2⟩,
        by simpa [List.append_assoc] using hsteps.trans hstepJal⟩
  step_call := by
    intro _ as bs _ _ ra sp1 _ calleeBound kJal _ R_call orig g spec args
      m32 m64 PK s1 mt1 hHostOk hsp16 hcalSp hfn hjalAt hmt1 hsp1 hemb hargs1 hdmem_call
      hwp hcont
    obtain ⟨⟨kCallee, hkCallee⟩, hfnSpec⟩ := hfn
    obtain ⟨hpsK1, ⟨hag1, hspPs1, hrasPs1, hretPs1⟩, hsteps1⟩ := hmt1
    dsimp only [ObsSem.ctDefault] at hwp
    obtain ⟨P, E', hspecG, hP, hE⟩ := hwp
    have hE_eq : E' = fun _ _ _ _ _ => False := by
      funext h cs xs m' tr'; exact propext ⟨hE h cs xs m' tr', False.elim⟩
    rw [hE_eq] at hspecG
    have hkJal_lt : kJal < Host.prog.length := (List.getElem?_eq_some_iff.mp hjalAt).1
    have hlinkRT := host_link_roundtrip hHostOk (by omega : kJal + 1 ≤ Host.prog.length)
    let link : BitVec 32 := (Host.addrOf (kJal + 1)).toBitVec.setWidth 32
    apply stepCT_jal_ra hjalAt hkCallee hpsK1 hag1.1
    dsimp only
    intro hstepJal
    let s2 : MachineData 32 := { s1 with regs := s1.regs.set .ra link }
    let psCall : PubState :=
      { mt1.1 with k := kCallee, raReg := link, retIdxStack := (kJal + 1) :: mt1.1.retIdxStack }
    have hsp2 : s2.regs.get .sp = sp1 := by
      dsimp only [s2]; rw [RegFile.get_set_of_ne _ (by decide), hsp1]
    have hargs2 : Rv32ArgsIn s2.regs args :=
      rv32ValsInRegs_congr
        (fun r hr => RegFile.get_set_of_ne _ (argRegs_ne_ra r hr).symm _) hargs1
    have hra2 : s2.regs.get .ra = link :=
      RegFile.get_set_same s1.regs (show Reg.ra ≠ .x0 by decide) link
    have hagCall : PubStateAgrees psCall s2 :=
      ⟨hag1.1, by rw [hsp2]; exact hspPs1.symm, hra2, fun v hv => by
        dsimp only [s2]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hag1.2.2.2 v hv⟩
    have hcallEv := hfnSpec args m32 m64 P s2 link R_call
      ((orig.1 ++ mt1.2.1) ++ [.call g]) psCall
      ((orig.2.2 ++ mt1.2.2) ++ [.execPc (Host.addrOf kJal), .jump])
      kCallee hkCallee rfl hagCall hemb hspecG hlinkRT.1 hargs2 hra2
      (by rw [hsp2]; exact hsp16) (by rw [hsp2]; exact hcalSp) (by dsimp only [s2]; rwa [hsp2])
    refine eventually_trans _ _ _ _ hcallEv ?_
    rintro ⟨⟨dRet, pcRet⟩, lkRet⟩
      ⟨hpcRet, rets, m32', m64', srcΔg, tgtΔg, psRet,
        hemb', hPrets, hretsIn, hrest, hdmemRet, hstepsG, hexitG, hleakRet⟩
    dsimp only at hpcRet hretsIn hrest hdmemRet hexitG hleakRet ⊢
    have hpcEq : pcRet = Host.addrOf (kJal + 1) := hpcRet.trans hlinkRT.2
    subst hpcEq; subst hleakRet
    have hretStackEq : psCall.retIdxStack = (kJal + 1) :: orig.2.1.retIdxStack := by
      dsimp only [psCall]; rw [hretPs1]
    dsimp only [FnExitPubOk] at hexitG
    rw [hretStackEq] at hexitG
    obtain ⟨hagRet, hkRet, hspPsRet, _, hrasPsRet, hretPsRet⟩ := hexitG
    rw [hsp2] at hdmemRet
    have htgtEq :
        ((orig.2.2 ++ mt1.2.2) ++ [.execPc (Host.addrOf kJal), .jump]) ++ tgtΔg =
          orig.2.2 ++ (mt1.2.2 ++ [.execPc (Host.addrOf kJal), .jump] ++ tgtΔg) := by
      simp [List.append_assoc]
    rw [htgtEq]
    have hPK := hP rets m64' (orig.1 ++ (mt1.2.1 ++ [.call g] ++ srcΔg))
      (by simpa [List.append_assoc] using hPrets)
    exact hcont dRet rets m32' m64'
      (psRet, mt1.2.1 ++ [.call g] ++ srcΔg,
       mt1.2.2 ++ [.execPc (Host.addrOf kJal), .jump] ++ tgtΔg)
      hemb' hPK hretsIn (hrest.1.trans hsp2)
      (fun r hr =>
        (hrest.2 r hr).trans (RegFile.get_set_of_ne _ (ra_not_mem_calleeSaved r hr).symm _))
      hdmemRet
      ⟨hkRet, ⟨hagRet, hspPsRet.trans hspPs1, hrasPsRet.trans hrasPs1, hretPsRet⟩,
        by simpa [List.append_assoc] using (hsteps1.trans hstepJal).trans hstepsG⟩
  step_epilogue_ret := by
    intro _ Q initRegs ra sp1 numSlots fb pad calleeBudget bound kLdRa R orig
      rets slots m32 m64 s1 mt1 hraMod hsp1_eq hsp1_add hsp1_mod16 hfb_eq hbound_eq hbound_fit
      hps₀Sp hkLdRa hkAdd hkJalr hmt1 hsp1 hcs1 hrets1 hslen hraSlot hemb hdmem1 hwp
    obtain ⟨hraLt, hraVal⟩ := hraSlot
    obtain ⟨hpsK1, ⟨hag1, hspPs1, hrasPs1, hretPs1⟩, hsteps1⟩ := hmt1
    dsimp only [ObsSem.ctDefault] at hwp
    have hdmem_slots : s1.dmem =⋆ SlotMem (s1.regs.get .sp) slots ⋆
        (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
          Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
      rw [hsp1]; rwa [sep_assoc] at hdmem1
    have hevLdRa := emitLoadSlot_ra_ct numSlots (tr := orig.2.2 ++ mt1.2.2)
      hkLdRa (by rw [hsp1]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots
      hraLt hraVal hpsK1 hag1 hrasPs1
    refine eventually_trans _ _ _ _ hevLdRa ?_
    rintro ⟨⟨s2, pc2⟩, lk2⟩
      ⟨hpc2, hdmem2, h2, hra2, ps2, ΔRa, hag2, hk2, hsp2, hraPs2, hras2, hret2,
        hstepsRa, hleakRa⟩
    dsimp only at hpc2 hdmem2 h2 hra2 hag2 hleakRa ⊢
    subst hpc2; subst hleakRa
    have hsp2' : s2.regs.get .sp = sp1 := (h2 .sp (by simp)).trans hsp1
    have hcs2 : ∀ r ∈ calleeSaved, s2.regs.get r = initRegs.get r := fun r hr =>
      (h2 r (by simp [ra_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])).trans (hcs1 r hr)
    have hrets2 : Rv32RetsIn s2.regs rets :=
      rv32ValsInRegs_congr (fun r hr =>
        h2 r (by simp [retRegs_ne_ra r hr, retRegs_ne_t3 r hr])) hrets1
    have hevAdd := emitAddSpImm_sp_ct (fb : Int)
      (tr := (orig.2.2 ++ mt1.2.2) ++ ΔRa) hkAdd hk2 hag2
    refine eventually_trans _ _ _ _ hevAdd ?_
    rintro ⟨⟨s3, pc3⟩, lk3⟩
      ⟨hpc3, hdmem3, h3, hsp3, ps3, ΔSp, hag3, hk3, hspPs3, hraPs3, hrasPs3, hretPs3,
        hstepsSp, hleakSp⟩
    dsimp only at hpc3 hdmem3 h3 hsp3 hag3 hleakSp ⊢
    subst hpc3; subst hleakSp
    have hsp3' : s3.regs.get .sp = initRegs.get .sp := by
      rw [hsp3, hsp2', hsp1_add]
    have hra3 : s3.regs.get .ra = ra := (h3 .ra (by simp)).trans hra2
    have hcs3 : ∀ r ∈ calleeSaved, s3.regs.get r = initRegs.get r := fun r hr =>
      (h3 r (by simp [sp_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])).trans (hcs2 r hr)
    have hrets3 : Rv32RetsIn s3.regs rets :=
      rv32ValsInRegs_congr (fun r hr =>
        h3 r (by simp [retRegs_ne_sp r hr, retRegs_ne_t3 r hr])) hrets2
    let kJalr := kLdRa + (emitLoadSlot .ra numSlots).length +
        (emitAddSpImm .sp .sp (fb : Int)).length
    apply stepCT_jalr_ret hkJalr hra3 (hraPs3.trans hraPs2) hraMod hk3 hag3.1
    intro hstepRet
    refine ⟨rfl, rets, m32, m64, mt1.2.1 ++ [.retFn],
      mt1.2.2 ++ ΔRa ++ ΔSp ++ [.execPc (Host.addrOf kJalr), .jalr ra],
      retNextPubState ps3, hemb, by simpa [List.append_assoc] using hwp,
      hrets3, ⟨hsp3', hcs3⟩, ?_, ?_, ?_, by simp [kJalr, List.append_assoc]⟩
    · rw [hdmem3, hdmem2]
      exact reassemble_frame hsp1_eq hfb_eq hbound_eq hbound_fit hslen hdmem1
    · simpa [List.append_assoc] using
        ((hsteps1.trans hstepsRa).trans hstepsSp).trans hstepRet
    · have hretEq : ps3.retIdxStack = orig.2.1.retIdxStack :=
        hretPs3.trans (hret2.trans hretPs1)
      have hspPs3Eq : ps3.sp = orig.2.1.sp := by
        rw [hspPs3, hsp2.trans hspPs1, hsp1_add, hps₀Sp]
      have hrasPs3Eq : ps3.raStack = orig.2.1.raStack := hrasPs3.trans hras2
      have hraPs3Eq : ps3.raReg = ra := hraPs3.trans hraPs2
      unfold FnExitPubOk retNextPubState
      rw [hretEq]
      cases orig.2.1.retIdxStack with
      | nil => rfl
      | cons kRet rest =>
        exact ⟨⟨hag3.1, hag3.2.1, hag3.2.2.1, hag3.2.2.2⟩,
          rfl, hspPs3Eq, hraPs3Eq, hrasPs3Eq, rfl⟩
  step_prologue sym spec bound fb numSlots kDef hkLbl hkSubSp hkSaveRa
      hbound_ge hfb16 hfb_ge hcont := by
    refine ⟨⟨kDef, hkLbl⟩, ?_⟩
    intro args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry
      hkEntryLbl hps₀K hag₀ hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
    have hkEq : kEntry = kDef := Host.labelsUnique kEntry kDef sym hkEntryLbl hkLbl
    subst hkEq
    rw [Host.label!_eq_addrOf hkLbl]
    apply stepCT_label_with_pub hkLbl hps₀K hag₀
    intro hstepLbl hag₀'
    let pad := fb - 4 * (numSlots + 1)
    let calleeBudget := bound - fb
    have hfb_eq : 4 * (numSlots + 1) + pad = fb := by omega
    have hbound_eq : fb + calleeBudget = bound := by omega
    have hbound_fit : bound ≤ 2 ^ 32 :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt hbound_sp (s.regs.get .sp).isLt)
    have hcal_fit : calleeBudget ≤ 2 ^ 32 := by omega
    have hfb_le_sp : fb ≤ (s.regs.get .sp).toNat := Nat.le_trans hbound_ge hbound_sp
    obtain ⟨hsp1_eq, hsp1_toNat, hsp1_mod16, hsp1_mod4, hsp1_add⟩ :=
      frame_split_sp_sub hsp16 hfb16 hfb_le_sp
    let sp1 := s.regs.get .sp + BitVec.ofInt 32 (-(fb : Int))
    have hcal_le_sp1 : calleeBudget ≤ sp1.toNat := by
      change calleeBudget ≤ (s.regs.get .sp + BitVec.ofInt 32 (-(fb : Int))).toNat
      rw [hsp1_toNat]; omega
    obtain ⟨slots0, hslen0, hdmem0⟩ :=
      split_frame hsp1_eq hfb_eq hbound_eq hbound_fit hdmem
    have hevSub := emitAddSpImm_sp_ct (-(fb : Int)) (tr := tgt₀) hkSubSp rfl hag₀'
    refine eventually_trans _ _ _ _ hevSub ?_
    rintro ⟨⟨s1, pc1⟩, lk1⟩
      ⟨hpc1, hdmem1, h1, hsp1_s1, ps1, Δ1, hag1, hk1, hspPs1, _, hrasPs1, hretPs1,
        hsteps1, hleak1⟩
    dsimp only at hpc1 hdmem1 h1 hsp1_s1 hag1 hleak1 ⊢
    subst hpc1; subst hleak1
    have hra1 : s1.regs.get .ra = ra := (h1 .ra (by simp)).trans hra
    have hcs1 : ∀ r ∈ calleeSaved, s1.regs.get r = s.regs.get r := fun r hr =>
      h1 r (by simp [sp_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])
    have hargs1 : Rv32ArgsIn s1.regs args :=
      rv32ValsInRegs_congr
        (fun r hr => h1 r (by simp [argRegs_ne_sp r hr, argRegs_ne_t3 r hr])) hargs
    have hdmem1_slots : s1.dmem =⋆ SlotMem (s1.regs.get .sp) slots0 ⋆
        (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
          Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
      rw [hdmem1, hsp1_s1]; rwa [sep_assoc] at hdmem0
    have hevSaveRa := emitStoreSlot_ra_ct numSlots (tr := tgt₀ ++ Δ1) hkSaveRa
      (by rw [hsp1_s1]; exact hsp1_mod4) hdmem1_slots (by omega) hk1 hag1
    refine eventually_trans _ _ _ _ hevSaveRa ?_
    rintro ⟨⟨s2, pc2⟩, lk2⟩
      ⟨hpc2, h2, hdmem2, ps2, Δ2, hag2, hk2, hspPs2, _, hrasPs2, hretPs2,
        hsteps2, hleak2⟩
    dsimp only at hpc2 h2 hdmem2 hag2 hleak2 ⊢
    subst hpc2; subst hleak2
    have hsp2 : s2.regs.get .sp = sp1 := (h2 .sp (by simp)).trans hsp1_s1
    have hcs2 : ∀ r ∈ calleeSaved, s2.regs.get r = s.regs.get r := fun r hr =>
      (h2 r (by simp [t3_not_mem_calleeSaved r hr])).trans (hcs1 r hr)
    have hargs2 : Rv32ArgsIn s2.regs args :=
      rv32ValsInRegs_congr (fun r hr => h2 r (by simp [argRegs_ne_t3 r hr])) hargs1
    let slots1 := slots0.set numSlots ra
    have hdmem2_slots : s2.dmem =⋆ SlotMem sp1 slots1 ⋆
        (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
          Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
      dsimp only [slots1]; simpa [hsp1_s1, hra1] using hdmem2
    have hslen1 : slots1.length = numSlots + 1 := by simpa [slots1] using hslen0
    have hlt1 : numSlots < slots1.length := by omega
    have hraSlot1 : ∃ h : numSlots < slots1.length, slots1[numSlots] = ra :=
      ⟨hlt1, by dsimp only [slots1] at hlt1 ⊢; exact List.getElem_set_self hlt1⟩
    have hpubOk2 : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps2 s2 := by
      refine ⟨hag2, ?_, ?_, hretPs2.trans hretPs1⟩
      · rw [hspPs2, hspPs1]; dsimp only [sp1]; rw [← hag₀.2.1]
      · rw [hrasPs2, hrasPs1]
        have hraPs1 : ps1.raReg = ra := hag1.2.2.1.symm.trans hra1
        rw [hraPs1]
    have hstepsPro : PubSteps ps₀ [] (Δ1 ++ Δ2) ps2 := by
      simpa [List.append_assoc] using (hstepLbl.trans hsteps1).trans hsteps2
    rw [List.append_assoc]
    exact hcont args m32 m64 Q s.regs ra sp1 R (src₀, ps₀, tgt₀) s2 slots1 (ps2, [], Δ1 ++ Δ2)
      hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq hbound_fit hcal_fit
      hag₀.2.1.symm ⟨hk2, hpubOk2, hstepsPro⟩ hsp2 hcs2 hargs2 hslen1 hraSlot1 hemb hdmem2_slots
      (by simpa using hspec)

/-! ## 3. Bridge Lemmas & Public Constant-Time Compiler Soundness Theorems -/

private theorem mkGroupContsM_ct_eq [Host] {rs : List Ty}
    (Q : PostG LeanQbe.T.CT.LeakTrace rs) (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (numSlots bound : Nat) (R R_body : Mem 32 → Prop)
    (src₀ : LeanQbe.T.CT.LeakTrace) (ps₀ : PubState) (tgt₀ : Kraken.RISCV.CT.LeakTrace 32)
    (vs : List ((t : Ty) × Val t)) :
    ∀ (sig : List (List Ty)) (entries : List (Label × Nat)),
      mkGroupContsM ctExecCtx Q initRegs ra sp1 numSlots bound R R_body (src₀, ps₀, tgt₀)
          vs sig entries =
        mkGroupContsCT (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
          initRegs ra sp1 numSlots R_body src₀ ps₀ tgt₀ vs sig entries
  | [], _ => rfl
  | _ :: sig, (lbl, _) :: rest => by
    refine Prod.ext ?_ (mkGroupContsM_ct_eq Q initRegs ra sp1 numSlots bound R R_body
      src₀ ps₀ tgt₀ vs sig rest)
    funext xs m64 srcCur
    exact propext
      ⟨fun h s slots m32 ps srcPref tgtPref kLbl hsrc hkLbl hpsK hst hpub hb hp ht =>
         h s slots m32 (ps, srcPref, tgtPref) hsrc ⟨kLbl, hkLbl, hpsK, hpub, hst⟩ hb hp ht,
       fun h s slots m32 ⟨ps, srcPref, tgtPref⟩ hsrc ⟨kLbl, hkLbl, hpsK, hpub, hst⟩ hb hp ht =>
         h s slots m32 ps srcPref tgtPref kLbl hsrc hkLbl hpsK hst hpub hb hp ht⟩
  | _ :: sig, [] =>
    Prod.ext rfl (mkGroupContsM_ct_eq Q initRegs ra sp1 numSlots bound R R_body
      src₀ ps₀ tgt₀ vs sig [])

private theorem labelEnvRelCT_to_M [Host] {rs : List Ty}
    {Q : PostG LeanQbe.T.CT.LeakTrace rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots bound : Nat} {R R_body : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)}
    (hls : LabelEnvRelCT (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
      initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀ vs ls lblStack) :
    LabelEnvRelM ctExecCtx Q initRegs ra sp1 tmpBase numSlots bound R R_body
      (src₀, ps₀, tgt₀) vs ls lblStack := by
  obtain ⟨hlen, hget⟩ := hls
  refine ⟨hlen, fun idx hidx => ?_⟩
  obtain ⟨hle, htmp, hexLbl, hcont⟩ := hget idx hidx
  exact ⟨hle, htmp, hexLbl,
    fun xs m64 srcCur hJ s slots m32 ⟨ps, srcPref, tgtPref⟩ hsrc
        ⟨kLbl, hkLbl, hpsK, hpub, hst⟩ hbody hpref htup =>
      hcont xs m64 srcCur hJ s slots m32 ps srcPref tgtPref kLbl
        hsrc hkLbl hpsK hst hpub hbody hpref htup⟩

private theorem callEnvRelCT_to_M [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry}
    {called : List Sym} {calleeBudget : Nat}
    (h : CallEnvRelCT Γ allowed called calleeBudget) :
    CallEnvRelM ctExecCtx Γ allowed called calleeBudget := by
  intro g as bs hmem hcal
  obtain ⟨hHostOk, hexLbl, cb, hle, hspec⟩ := h g as bs hmem hcal
  exact ⟨hHostOk, cb, hle, hexLbl, hspec⟩

/-- **Body Compiler Constant-Time Soundness (`compileTFlat_ct`):**
lifts `wpGen (ctAlignedObs .portable)` over any checked `TFlat rs` term directly to
`Eventually (stepCT .rv32im .zkt Host.exe) (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)`. -/
theorem compileTFlat_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hps₀Sp : ps₀.sp = initRegs.get .sp)
    (hCallees : CallEnvRelCT Γ allowed called calleeBudget) :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts))
      (lblStack : List (Label × Nat)) (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTFlat fnName tmpBase numSlots fb tf vs.length lblStack nextLbl =
        some (prog, nextLbl') →
      checkTFlat allowed tf = true →
      (∀ g ∈ flatCallees tf, g ∈ called) →
      maxSlotsFlat tf vs.length ≤ tmpBase →
      tmpBase + maxJumpArityFlat tf ≤ numSlots →
      LabelEnvRelCT (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
        initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        src₀ ps₀ tgt₀ vs ls lblStack →
      ∀ {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64}
        {ps : PubState} {srcPref : LeanQbe.T.CT.LeakTrace}
        {tgtPref : Kraken.RISCV.CT.LeakTrace 32},
        BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s →
        BodyStateOk initRegs ra sp1 numSlots
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          s slots m32 m64 →
        SlotEnvRel vs slots →
        PubSteps ps₀ srcPref tgtPref ps →
        wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
          (denote Val (ContG LeanQbe.T.CT.LeakTrace) tf vs ls) m64 (src₀ ++ srcPref) →
        ∀ k0, ps.k = k0 → WP.IsInfixAt prog Host.prog k0 →
          Eventually (stepCT .rv32im .zkt Host.exe)
            (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
            ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩ := by
  intro tf vs ls lblStack nextLbl prog nextLbl' hcomp hchk hcalSub hmaxS hmaxJ hls
    s slots m32 m64 ps srcPref tgtPref hpubOk hbody hvs hsteps hwp k0 hpsK hk0
  exact compileTFlatM ctExecSem hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
    hbound_fit hcal_fit hps₀Sp (callEnvRelCT_to_M hCallees)
    tf vs ls lblStack nextLbl hcomp hchk hcalSub hmaxS hmaxJ (labelEnvRelCT_to_M hls)
    (mt := (ps, srcPref, tgtPref)) hbody hvs hwp k0 ⟨hpsK, hpubOk, hsteps⟩ hk0

/-- Companion to `compileTFlat_ct`: establishes `ClosedG (ctAlignedObs .portable)` for
`mkGroupContsCT` over every block in a compiled `TBlocks rs sig`. -/
theorem compileTBlocks_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hps₀Sp : ps₀.sp = initRegs.get .sp)
    (hCallees : CallEnvRelCT Γ allowed called calleeBudget) :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts))
      (lblStack entries : List (Label × Nat))
      (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs vs.length lblStack entries nextLbl =
        some (prog, nextLbl') →
      checkTBlocks allowed bs = true →
      (∀ g ∈ blocksCallees bs, g ∈ called) →
      maxSlotsBlocks bs vs.length ≤ tmpBase →
      tmpBase + maxJumpArityBlocks bs ≤ numSlots →
      LabelEnvRelCT (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
        initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        src₀ ps₀ tgt₀ vs ls lblStack →
      entries.length = sig.length →
      ∀ k0, WP.IsInfixAt prog Host.prog k0 →
        ClosedG (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
          (denoteB Val (ContG LeanQbe.T.CT.LeakTrace) bs vs ls)
          (mkGroupContsCT (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
            initRegs ra sp1 numSlots
            (Reserve calleeBudget sp1 ⋆
              Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
            src₀ ps₀ tgt₀ vs sig entries) := by
  intro sig bs vs ls lblStack entries nextLbl prog nextLbl'
    hcomp hchk hcalSub hmaxS hmaxJ hls hEntLen k0 hk0
  have hcl := compileTBlocksM ctExecSem hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
    hbound_eq hbound_fit hcal_fit hps₀Sp (callEnvRelCT_to_M hCallees)
    bs vs ls lblStack entries nextLbl hcomp hchk hcalSub hmaxS hmaxJ
    (labelEnvRelCT_to_M hls) hEntLen k0 hk0
  rwa [mkGroupContsM_ct_eq] at hcl

/-- **Single-Function CT Soundness (`compileTFlatFn_ctSpec_aligned`):**
proves `Rv32FnSpecCT` for any compiled `TFlatFn` against `Func.wpGen (ctAlignedObs .portable)`. -/
theorem compileTFlatFn_ctSpec_aligned [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry}
    {f : TFlatFn} {codeF : Program} {bound : Nat}
    (hcomp : compileTFlatFn f = some codeF)
    (hchk : checkTFlatFn allowed f = true)
    (hbound_ge : fnFrameBytes f ≤ bound)
    (hCallees : CallEnvRelCT Γ allowed (flatCallees f.body) (bound - fnFrameBytes f))
    (hinfix : (.label f.name :: codeF) <:+: Host.prog) :
    Rv32FnSpecCT f.name
      (Func.wpGen (ctAlignedObs .portable) Γ (denoteFunc (as := f.as) f.body)) bound :=
  (compileTFlatFnM_aligned ctExecSem hcomp hchk hbound_ge (callEnvRelCT_to_M hCallees) hinfix).2

/-- **Single-Function CT Soundness (`compileTFlatFn_ctSpec`):**
store-free specialization of `compileTFlatFn_ctSpec_aligned` against `Func.wpCt .portable`. -/
theorem compileTFlatFn_ctSpec [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry}
    {f : TFlatFn} {codeF : Program} {bound : Nat}
    (hcomp : compileTFlatFn f = some codeF)
    (hchk : checkTFlatFn allowed f = true)
    (hns : noStoresFlat f.body = true)
    (hbound_ge : fnFrameBytes f ≤ bound)
    (hCallees : CallEnvRelCT Γ allowed (flatCallees f.body) (bound - fnFrameBytes f))
    (hinfix : (.label f.name :: codeF) <:+: Host.prog) :
    Rv32FnSpecCT f.name (Func.wpCt .portable Γ (denoteFunc (as := f.as) f.body)) bound := by
  intro args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry
    hkEntryLbl hps₀K hag₀ hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
  exact compileTFlatFn_ctSpec_aligned hcomp hchk hbound_ge hCallees hinfix
    args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry hkEntryLbl hps₀K hag₀ hemb
    (func_wpCtAligned_of_noStores .portable hns hspec)
    hraMod hargs hra hsp16 hbound_sp hdmem

/-- **Acyclic Module CT Soundness — Aligned-Store General Form
(`compileTFlatModule_ctSpec_aligned`):**
proves `Rv32FnSpecCT` for EVERY function in a checked acyclic module `fns : List TFlatFn`
against `Func.wpGen (ctAlignedObs .portable)`. -/
theorem compileTFlatModule_ctSpec_aligned [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hModSpec : ∀ f ∈ fns, ∀ xs m tr Q X,
      Γ.call f.name f.as f.rs xs m tr Q X →
        Func.wpGen (ctAlignedObs .portable) Γ (denoteFunc f.body) xs m tr Q X) :
    ∀ f ∈ fns, Rv32FnSpecCT f.name (Γ.call f.name f.as f.rs) (fnStackBound fns f) := by
  have hacyc : checkTFlatFnsAcyclic [] fns = true := by
    have h := hchk; dsimp only [checkTFlatModule] at h; simp only [Bool.and_eq_true] at h; exact h.2
  have hall := compileTFlatModuleM_aux ctExecSem hchk hModSpec (fun _ _ _ => hHostOk)
    [] fns rfl hacyc hcomp hinfix (fun _ h => nomatch h)
  exact fun f hf => (hall f hf).2

/-- **Acyclic Module CT Soundness (`compileTFlatModule_ctSpec`):**
proves `Rv32FnSpecCT` for EVERY function in a checked acyclic store-free module `fns` against
`Func.wpCt .portable`. -/
theorem compileTFlatModule_ctSpec [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hns : fns.all (fun f => noStoresFlat f.body) = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hModSpec : ∀ f ∈ fns, ∀ xs m tr Q X,
      Γ.call f.name f.as f.rs xs m tr Q X →
        Func.wpCt .portable Γ (denoteFunc f.body) xs m tr Q X) :
    ∀ f ∈ fns, Rv32FnSpecCT f.name (Γ.call f.name f.as f.rs) (fnStackBound fns f) := by
  rw [List.all_eq_true] at hns
  exact compileTFlatModule_ctSpec_aligned hchk hcomp hinfix hHostOk
    (fun f hf xs m tr Q X hg =>
      func_wpCtAligned_of_noStores .portable (hns f hf) (hModSpec f hf xs m tr Q X hg))

end

/-! ## 4. Axiom Hygiene Verification (`<= std3`) -/

/-- info: 'LeanQbe.T.Rv32.compileTFlat_ct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlat_ct

/-- info: 'LeanQbe.T.Rv32.compileTFlatFn_ctSpec_aligned' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatFn_ctSpec_aligned

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_ctSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatModule_ctSpec

end LeanQbe.T.Rv32

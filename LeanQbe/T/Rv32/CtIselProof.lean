/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.CtIselBase

/-!
# RV32IM Constant-Time Instruction Selection Proofs (`LeanQbe.T.Rv32.CtIselProof`)

Proves `Kraken.RISCV.CT.stepCT .rv32im .zkt` soundness with `PubSteps` trace tracking for all
non-`PubPlain` RV32IM instruction-selection builders and control-flow instructions (building on
and publicly re-exporting `LeanQbe.T.Rv32.CtIselBase`):

1. Frame prologue/epilogue: `emitAddSpImm_sp_ct`, `emitStoreSlot_ra_ct`, `emitLoadSlot_ra_ct`.
2. Complete operation lowering: `emitOp_ct` (all 18 zero-leak ops + `udiv`/`urem`/`sdiv`/`srem`).
3. Heap accesses: `emitLoadHeap_ct` (`.bool`, `i8`, `i16`, `i32`), `emitStoreHeap_ct` (`i32`).
4. Control flow: `stepCT_label`, `stepCT_jal_x0`, `stepCT_jal_ra`, `stepCT_bne_t0_x0`,
   `stepCT_jalr_ret`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.CT
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

/-! ## 6. Non-`PubPlain` Instruction Selection & Control-Flow CT Lemmas -/

theorem Host.stepCT_iff_interp_zkt [Host] {k : Nat} {i : Instr}
    (hd : Host.prog[k]? = some (.instr i))
    {s : MachineData 32} {tr : Kraken.RISCV.CT.LeakTrace 32}
    {Q : MachineStateCT 32 → Prop} :
    stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf k⟩, tr⟩ Q ↔
      (@Instr.interp Host.exe.labels .rv32im i s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All
        (fun ms' => Q ⟨ms', tr ++ @Instr.leakEvents Host.exe.labels .rv32im .zkt i
          ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s⟩) := by
  letI : Kraken.WellFormedLayout Host.prog := Host.layout
  have hpos := host_size_pos_of_instr hd
  have hc : Host.exe.program[k]? = some { directive := .instr i, size := Host.layout.size k } := by
    rw [Host.exe_getElem?, hd]; rfl
  have hsucc := Host.exe.addrOf_succ hc
  unfold Host.exe at hsucc
  unfold stepCT step1 Executable.step stepCTDelta Host.addrOf Host.exe
  letI : Kraken.Labels := Host.prog.toExecutable.labels
  dsimp only
  have hz := Kraken.Program.directivesAtAddress_addrOf Host.prog hd hpos
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix .rv32im hz,
    Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix .rv32im .zkt hz]
  dsimp only [Directives.interp, Directive.interp, Directives.stepCTDelta]
  rw [← hsucc]

private theorem stepCT_of_interp_zkt [Host] {k : Nat} {i : Instr}
    (hd : Host.prog[k]? = some (.instr i))
    {post : MachineStateCT 32 → Prop} {s : MachineData 32}
    {tr : Kraken.RISCV.CT.LeakTrace 32}
    (h : (@Instr.interp Host.exe.labels .rv32im i s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
      (fun a s' => .done ⟨s', a⟩)).All
      (fun ms' => Eventually (stepCT .rv32im .zkt Host.exe) post
        ⟨ms', tr ++ @Instr.leakEvents Host.exe.labels .rv32im .zkt i
          ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s⟩)) :
    Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ :=
  Eventually.step _ _ ((Host.stepCT_iff_interp_zkt hd).mpr h) (fun _ hm => hm)

/-- CT soundness for `emitAddSpImm .sp .sp off` (prologue/epilogue stack pointer update). -/
theorem emitAddSpImm_sp_ct [Host] (off : Int) {k0 : Nat} {s : MachineData 32}
    {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk0 : WP.IsInfixAt (emitAddSpImm .sp .sp off) Host.prog k0)
    (hk : ps.k = k0) (hag : PubStateAgrees ps s) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + (emitAddSpImm .sp .sp off).length) ∧
        st.ms.data.dmem = s.dmem ∧
        RegsEqOutside [.sp, .t3] s.regs st.ms.data.regs ∧
        st.ms.data.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + (emitAddSpImm .sp .sp off).length ∧
          ps'.sp = ps.sp + BitVec.ofInt 32 off ∧
          ps'.raReg = ps.raReg ∧ ps'.raStack = ps.raStack ∧
          ps'.retIdxStack = ps.retIdxStack ∧
          PubSteps ps [] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
  have hstraight := isStraightRv32im_emitAddSpImm .sp .sp off
  have hwp : ∀ [h : Kraken.RISCV.Host],
      @Program.wp .rv32im h (emitAddSpImm .sp .sp off)
        (fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs s'.regs ∧
          s'.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)
        (fun _ _ => False) s := by
    intro h
    exact @emitAddSpImm_wp h _ _ s .sp .sp off (by decide) fun r' hEq hr' =>
      ⟨rfl, hEq, by rw [hr', RegFile.get_set_same _ (by decide)]⟩
  have hallInstr : ∀ d ∈ emitAddSpImm .sp .sp off, ∃ ins, d = .instr ins := by
    intro d hd
    have h1 := (hstraight.1 d hd).1
    cases d with
    | instr ins => exact ⟨ins, rfl⟩
    | label l =>
      have hmem : l ∈ Kraken.Program.labels (emitAddSpImm .sp .sp off) :=
        List.mem_filterMap.mpr ⟨.label l, hd, rfl⟩
      rw [hstraight.2.1] at hmem; cases hmem
    | byteArray _ | word _ _ => cases h1
  let p := emitAddSpImm .sp .sp off
  have mkSubEv : ∀ {q : Program} (hkq : WP.IsInfixAt q Host.prog k0)
      (hnl : Kraken.Program.labels q = [])
      (hwq : ∀ [h : Kraken.RISCV.Host],
        @Program.wp .rv32im h q
          (fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs s'.regs ∧
            s'.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)
          (fun _ _ => False) s),
      Eventually (step1 .rv32im (@Host.exe (subHost q k0 hkq hnl)))
        (fun st => (st.pc = Host.addrOf (k0 + q.length) ∧
          (st.data.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs st.data.regs ∧
            st.data.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)) ∨ False)
        ⟨s, Host.addrOf (k0 + 0)⟩ := by
    intro q hkq hnl hwq
    have hinf0 : WP.IsInfixAt q q 0 := ⟨[], by simp⟩
    have hev0 := @hwq (subHost q k0 hkq hnl) 0 hinf0
    have ha0 : @Host.addrOf (subHost q k0 hkq hnl) 0 = Host.addrOf (k0 + 0) :=
      subHost_addrOf hkq hnl (Nat.zero_le _)
    have haE : @Host.addrOf (subHost q k0 hkq hnl) q.length = Host.addrOf (k0 + q.length) :=
      subHost_addrOf hkq hnl (Nat.le_refl _)
    rwa [ha0, Nat.zero_add, haE] at hev0
  unfold emitAddSpImm at hk0 hwp hstraight hallInstr ⊢
  by_cases hfit : (decide (-2048 ≤ off) && decide (off ≤ 2047)) = true
  · -- Single `ADDI .sp .sp (.int64 (Int64.ofInt off))`
    simp only [hfit, ↓reduceIte] at hk0 hwp hstraight hallInstr ⊢
    have hevSub0 := mkSubEv hk0 hstraight.2.1 hwp
    have hdSub : ([.instr ⟨.ADDI .sp .sp (.int64 (Int64.ofInt off))⟩] : Program)[0]? =
        some (.instr ⟨.ADDI .sp .sp (.int64 (Int64.ofInt off))⟩) := rfl
    have hstep1 := subHost_inv_step1
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs s'.regs ∧
        s'.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)
      hk0 hstraight.2.1 (by simp) hdSub
      (by simp [Operation.usedLabels, ConstExpr.usedLabels]) hevSub0
    have hdHost : Host.prog[k0]? = some (.instr ⟨.ADDI .sp .sp (.int64 (Int64.ofInt off))⟩) :=
      hk0.cons.1
    obtain ⟨hh, hsp, hra, ht3⟩ := hag
    subst hk
    let sp' := s.regs.get .sp + (Int64.ofInt off).toBitVec.setWidth 32
    let ps' : PubState :=
      { ps with k := ps.k + 1, sp := ps.sp + (Int64.ofInt off).toBitVec.setWidth 32 }
    have hpub : pubStepSilent ps = some (ps', [.execPc (Host.addrOf ps.k)]) := by
      rcases ps with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
      dsimp only [ps'] at hh hdHost ⊢; subst hh
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]; rfl
    have hctStep : stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf ps.k⟩, tr⟩
        (fun st' =>
          Eventually (step1 .rv32im (@Host.exe (subHost _ ps.k hk0 hstraight.2.1)))
            (fun st => (st.pc = Host.addrOf (ps.k + 1) ∧
              (st.data.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs st.data.regs ∧
                st.data.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)) ∨ False) st'.ms ∧
          st'.ms.pc = Host.addrOf (ps.k + 1) ∧
          st'.ms.data = { s with regs := s.regs.set .sp sp' } ∧
          st'.leak = tr ++ [.execPc (Host.addrOf ps.k)]) := by
      rw [Host.stepCT_iff_interp_zkt hdHost]
      rw [Nat.add_zero] at hstep1
      rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
      simpa [sp', Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
        MachineData.setReg, Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents,
        Operation.ctClass] using hstep1
    refine .step _ _ hctStep ?_
    rintro st' ⟨hevEnd, hpc', hdata', hleak'⟩
    have hpost := subHost_extract_post
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs s'.regs ∧
        s'.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)
      (s := st'.ms.data) hk0 hstraight.2.1 hallInstr
      (by rcases st' with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc' hevEnd ⊢; subst hpc'; exact hevEnd)
    have hspEqOff : (Int64.ofInt off).toBitVec.setWidth 32 = BitVec.ofInt 32 off := by
      have h1 := hpost.2.2
      rw [hdata'] at h1
      dsimp only [sp'] at h1
      rw [RegFile.get_set_same _ (by decide)] at h1
      have hsub := congrArg (fun x => x - s.regs.get .sp) h1
      simpa [BitVec.add_comm (s.regs.get .sp), BitVec.add_sub_cancel] using hsub
    refine .done _ ⟨hpc', hpost.1, hpost.2.1, hpost.2.2, ps',
      [.execPc (Host.addrOf ps.k)], ?_, rfl, by dsimp only [ps']; rw [hspEqOff], rfl, rfl, rfl,
      PubSteps.singleSilent hh hpub, hleak'⟩
    rw [hdata']
    exact ⟨hh, by rw [RegFile.get_set_same _ (by decide)]; dsimp only [sp', ps']; rw [hsp],
      by rw [RegFile.get_set_of_ne _ (by decide), hra],
      fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3 v hv]⟩
  · -- `emitLi32 .t3 (BitVec.ofInt 32 off) ++ [.instr ⟨.ADD .sp .sp .t3⟩]`
    simp only [Bool.eq_false_iff.mpr hfit, Bool.false_eq_true, ↓reduceIte]
      at hk0 hwp hstraight hallInstr ⊢
    have hevSub0 := mkSubEv hk0 hstraight.2.1 hwp
    let cLi := emitLi32 .t3 (BitVec.ofInt 32 off)
    have hcLiInf : WP.IsInfixAt cLi (cLi ++ [.instr ⟨.ADD .sp .sp .t3⟩]) 0 :=
      ⟨[.instr ⟨.ADD .sp .sp .t3⟩], by simp⟩
    have hlock := stepCT_lockstep_subHost_pubPlainSeq
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs s'.regs ∧
        s'.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)
      (tr := tr) hk0 hstraight.2.1 hstraight.2.2
      (pubPlainSeq_emitLi32_t3 (BitVec.ofInt 32 off) false) (i0 := 0) hcLiInf
      (by simpa using hk) hag (fun h => by cases h) hevSub0
    refine eventually_trans _ _ _ _ hlock ?_
    rintro st₁ ⟨hpc₁, hev₁, ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁, ht3₁, hsteps₁, hleak₁⟩
    simp only [Nat.add_zero] at hpc₁ hk₁
    obtain ⟨v3, hv3⟩ := Option.isSome_iff_exists.mp (ht3₁ rfl)
    have hdSub : (cLi ++ [.instr ⟨.ADD .sp .sp .t3⟩])[cLi.length]? =
        some (.instr ⟨.ADD .sp .sp .t3⟩) := by simp
    have hiLt : cLi.length < (cLi ++ ([.instr ⟨.ADD .sp .sp .t3⟩] : Program)).length := by simp
    have hstep1 := subHost_inv_step1
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs s'.regs ∧
        s'.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)
      (s := st₁.ms.data) hk0 hstraight.2.1 hiLt hdSub
      (by simp [Operation.usedLabels])
      (by rcases st₁ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₁ hev₁ ⊢; subst hpc₁; exact hev₁)
    have hdHost : Host.prog[k0 + cLi.length]? = some (.instr ⟨.ADD .sp .sp .t3⟩) := by
      have h := (WP.isInfixAt_iff_getElem?.mp hk0) cLi.length hiLt
      rw [List.getElem?_eq_getElem hiLt] at hdSub
      injection hdSub with heq
      rwa [heq] at h
    obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
    have hpub₂ : pubStepSilent ps₁ =
        some ({ ps₁ with k := k0 + cLi.length + 1, sp := ps₁.sp + v3 },
              [.execPc (Host.addrOf (k0 + cLi.length))]) := by
      rcases ps₁ with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
      dsimp only at hh₁ hk₁ hv3 ⊢; subst hh₁; subst hk₁; subst hv3
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]; rfl
    have hct₂ : stepCT .rv32im .zkt Host.exe
        ⟨⟨st₁.ms.data, Host.addrOf (k0 + cLi.length)⟩, tr ++ Δ₁⟩
        (fun st' =>
          Eventually (step1 .rv32im (@Host.exe (subHost _ k0 hk0 hstraight.2.1)))
            (fun st => (st.pc = Host.addrOf
                (k0 + (cLi ++ ([.instr ⟨.ADD .sp .sp .t3⟩] : Program)).length) ∧
              (st.data.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs st.data.regs ∧
                st.data.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)) ∨ False) st'.ms ∧
          st'.ms.pc = Host.addrOf (k0 + cLi.length + 1) ∧
          st'.ms.data = { st₁.ms.data with
            regs := st₁.ms.data.regs.set .sp (ps₁.sp + v3) } ∧
          st'.leak = (tr ++ Δ₁) ++ [.execPc (Host.addrOf (k0 + cLi.length))]) := by
      rw [Host.stepCT_iff_interp_zkt hdHost]
      rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
      simpa [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg,
        Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
        hspAg₁, ht3Ag₁ v3 hv3] using hstep1
    have hst₁Eq : st₁ = ⟨⟨st₁.ms.data, Host.addrOf (k0 + cLi.length)⟩, tr ++ Δ₁⟩ := by
      rcases st₁ with ⟨⟨d, pc⟩, lk⟩; dsimp only at hpc₁ hleak₁ ⊢; rw [hpc₁, hleak₁]
    rw [hst₁Eq]
    refine .step _ _ hct₂ ?_
    rintro st₂ ⟨hevEnd, hpc₂, hdata₂, hleak₂⟩
    have hlenEq : k0 + cLi.length + 1 =
        k0 + (cLi ++ ([.instr ⟨.ADD .sp .sp .t3⟩] : Program)).length := by
      simp [List.length_append, Nat.add_assoc]
    have hpost := subHost_extract_post
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs s'.regs ∧
        s'.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off)
      (s := st₂.ms.data) hk0 hstraight.2.1 hallInstr
      (by rcases st₂ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₂ hevEnd ⊢
          rw [hlenEq] at hpc₂; subst hpc₂; exact hevEnd)
    have hspEqOff : ps₁.sp + v3 = ps.sp + BitVec.ofInt 32 off := by
      have h1 := hpost.2.2
      rw [hdata₂] at h1
      dsimp only at h1
      rw [RegFile.get_set_same _ (by decide), hag.2.1] at h1
      exact h1
    refine .done _ ⟨by rwa [← hlenEq], hpost.1, hpost.2.1, hpost.2.2,
      { ps₁ with k := k0 + cLi.length + 1, sp := ps₁.sp + v3 },
      Δ₁ ++ [.execPc (Host.addrOf (k0 + cLi.length))], ?_, by rw [hlenEq], hspEqOff,
      hra₁, hras₁, hret₁,
      by simpa using hsteps₁.trans (PubSteps.singleSilent hh₁ hpub₂),
      by simpa [List.append_assoc] using hleak₂⟩
    rw [hdata₂]
    exact ⟨hh₁, by rw [RegFile.get_set_same _ (by decide)],
      by rw [RegFile.get_set_of_ne _ (by decide), hraAg₁],
      fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag₁ v hv]⟩

/-- CT soundness for `emitStoreSlot .ra slotIdx` (prologue saving `ra` onto the stack frame). -/
theorem emitStoreSlot_ra_ct [Host] (slotIdx : Nat) {k0 : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk0 : WP.IsInfixAt (emitStoreSlot .ra slotIdx) Host.prog k0)
    (hsp4 : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hi : slotIdx < slots.length)
    (hk : ps.k = k0) (hag : PubStateAgrees ps s) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + (emitStoreSlot .ra slotIdx).length) ∧
        RegsEqOutside [.t3] s.regs st.ms.data.regs ∧
        (st.ms.data.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R) ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + (emitStoreSlot .ra slotIdx).length ∧
          ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raReg :: ps.raStack ∧
          ps'.retIdxStack = ps.retIdxStack ∧
          PubSteps ps [] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
  have hstraight := isStraightRv32im_emitStoreSlot .ra slotIdx
  have hwp : ∀ [h : Kraken.RISCV.Host],
      @Program.wp .rv32im h (emitStoreSlot .ra slotIdx)
        (fun s' => RegsEqOutside [.t3] s.regs s'.regs ∧
          (s'.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R))
        (fun _ _ => False) s := by
    intro h
    exact @emitStoreSlot_wp h _ _ s .ra slotIdx (by decide) slots R hsp4 hmem hi
      fun r' dmem' hEq hm' => ⟨hEq, hm'⟩
  have hallInstr : ∀ d ∈ emitStoreSlot .ra slotIdx, ∃ ins, d = .instr ins := by
    intro d hd
    have h1 := (hstraight.1 d hd).1
    cases d with
    | instr ins => exact ⟨ins, rfl⟩
    | label l =>
      have hmemL : l ∈ Kraken.Program.labels (emitStoreSlot .ra slotIdx) :=
        List.mem_filterMap.mpr ⟨.label l, hd, rfl⟩
      rw [hstraight.2.1] at hmemL; cases hmemL
    | byteArray _ | word _ _ => cases h1
  have mkSubEv : ∀ {q : Program} (hkq : WP.IsInfixAt q Host.prog k0)
      (hnl : Kraken.Program.labels q = [])
      (hwq : ∀ [h : Kraken.RISCV.Host],
        @Program.wp .rv32im h q
          (fun s' => RegsEqOutside [.t3] s.regs s'.regs ∧
            (s'.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R))
          (fun _ _ => False) s),
      Eventually (step1 .rv32im (@Host.exe (subHost q k0 hkq hnl)))
        (fun st => (st.pc = Host.addrOf (k0 + q.length) ∧
          (RegsEqOutside [.t3] s.regs st.data.regs ∧
            (st.data.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R))) ∨
          False)
        ⟨s, Host.addrOf (k0 + 0)⟩ := by
    intro q hkq hnl hwq
    have hinf0 : WP.IsInfixAt q q 0 := ⟨[], by simp⟩
    have hev0 := @hwq (subHost q k0 hkq hnl) 0 hinf0
    have ha0 : @Host.addrOf (subHost q k0 hkq hnl) 0 = Host.addrOf (k0 + 0) :=
      subHost_addrOf hkq hnl (Nat.zero_le _)
    have haE : @Host.addrOf (subHost q k0 hkq hnl) q.length = Host.addrOf (k0 + q.length) :=
      subHost_addrOf hkq hnl (Nat.le_refl _)
    rwa [ha0, Nat.zero_add, haE] at hev0
  unfold emitStoreSlot at hk0 hwp hstraight hallInstr ⊢
  dsimp only at hk0 hwp hstraight hallInstr ⊢
  by_cases hfit : 4 * slotIdx < 2048
  · -- Direct `SW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }`
    simp only [hfit, ↓reduceIte] at hk0 hwp hstraight hallInstr ⊢
    have hevSub0 := mkSubEv hk0 hstraight.2.1 hwp
    have hdSub : ([.instr ⟨.SW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }⟩] :
        Program)[0]? =
        some (.instr ⟨.SW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }⟩) := rfl
    have hstep1 := subHost_inv_step1
      (Q := fun s' => RegsEqOutside [.t3] s.regs s'.regs ∧
        (s'.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R))
      hk0 hstraight.2.1 (by simp) hdSub
      (by simp [Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]) hevSub0
    have hdHost : Host.prog[k0]? =
        some (.instr ⟨.SW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }⟩) :=
      hk0.cons.1
    obtain ⟨hh, hsp, hra, ht3⟩ := hag
    subst hk
    let Δ : Kraken.RISCV.CT.LeakTrace 32 :=
      [.execPc (Host.addrOf ps.k),
       .store (ps.sp + (Int64.ofNat (4 * slotIdx)).toBitVec.setWidth 32) .W32]
    let ps' : PubState := { ps with k := ps.k + 1, raStack := ps.raReg :: ps.raStack }
    have hpub : pubStepSilent ps = some (ps', Δ) := by
      rcases ps with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
      dsimp only [ps', Δ] at hh hdHost ⊢; subst hh
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]; rfl
    have hctStep : stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf ps.k⟩, tr⟩
        (fun st' =>
          Eventually (step1 .rv32im (@Host.exe (subHost _ ps.k hk0 hstraight.2.1)))
            (fun st => (st.pc = Host.addrOf (ps.k + 1) ∧
              (RegsEqOutside [.t3] s.regs st.data.regs ∧
                (st.data.dmem =⋆ SlotMem (s.regs.get .sp)
                  (slots.set slotIdx (s.regs.get .ra)) ⋆ R))) ∨ False) st'.ms ∧
          st'.ms.pc = Host.addrOf (ps.k + 1) ∧ st'.ms.data.regs = s.regs ∧
          st'.leak = tr ++ Δ) := by
      rw [Host.stepCT_iff_interp_zkt hdHost]
      rw [Nat.add_zero] at hstep1
      rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
      have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt
          ⟨.SW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }⟩
          ⟨Host.addrOf ps.k, Host.addrOf (ps.k + 1)⟩ s = Δ := by
        simp [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
          ConstExpr.interp!, hsp, Δ]
      rw [hleak]
      have hpres := store_all_preserves_regs hstep1
      exact effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ⟨h1, hpc, hregs, rfl⟩) _
        (instr_interp_all_and hstep1 hpres)
    refine .step _ _ hctStep ?_
    rintro st' ⟨hevEnd, hpc', hregs', hleak'⟩
    have hpost := subHost_extract_post
      (Q := fun s' => RegsEqOutside [.t3] s.regs s'.regs ∧
        (s'.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R))
      (s := st'.ms.data) hk0 hstraight.2.1 hallInstr
      (by rcases st' with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc' hevEnd ⊢; subst hpc'; exact hevEnd)
    refine .done _ ⟨hpc', hpost.1, hpost.2, ps', Δ, ?_, rfl, rfl, rfl, rfl, rfl,
      PubSteps.singleSilent hh hpub, hleak'⟩
    exact ⟨hh, by rw [hregs', hsp], by rw [hregs', hra], fun v hv => by rw [hregs', ht3 v hv]⟩
  · -- Large offset: `emitLi32 .t3 ++ [ADD .t3 .sp .t3, SW .ra (.t3 + 0)]`
    simp only [hfit, ↓reduceIte] at hk0 hwp hstraight hallInstr ⊢
    let cPre := emitLi32 .t3 (BitVec.ofNat 32 (4 * slotIdx)) ++ [.instr ⟨.ADD .t3 .sp .t3⟩]
    have hPreEq : emitLi32 .t3 (BitVec.ofNat 32 (4 * slotIdx)) ++
        [.instr ⟨.ADD .t3 .sp .t3⟩, .instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩] =
        cPre ++ [.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩] := by
      simp [cPre, List.append_assoc]
    rw [hPreEq] at hk0 hwp hstraight hallInstr ⊢
    have hevSub0 := mkSubEv hk0 hstraight.2.1 hwp
    have hcPreInf : WP.IsInfixAt cPre
        (cPre ++ [.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩]) 0 :=
      ⟨[.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩], by simp⟩
    have hplainPre : PubPlainSeq cPre false true :=
      (pubPlainSeq_emitLi32_t3 _ false).append (.cons .addT3SpT3 (.nil true))
    have hlock := stepCT_lockstep_subHost_pubPlainSeq
      (Q := fun s' => RegsEqOutside [.t3] s.regs s'.regs ∧
        (s'.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R))
      (tr := tr) hk0 hstraight.2.1 hstraight.2.2
      hplainPre (i0 := 0) hcPreInf (by simpa using hk) hag (fun h => by cases h)
      hevSub0
    refine eventually_trans _ _ _ _ hlock ?_
    rintro st₁ ⟨hpc₁, hev₁, ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁, ht3₁, hsteps₁, hleak₁⟩
    simp only [Nat.add_zero] at hpc₁ hk₁
    obtain ⟨v3, hv3⟩ := Option.isSome_iff_exists.mp (ht3₁ rfl)
    have hdSub : (cPre ++ [.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩])[cPre.length]? =
        some (.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩) := by simp
    have hiLt : cPre.length <
        (cPre ++ ([.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩] : Program)).length := by
      simp
    have hstep1 := subHost_inv_step1
      (Q := fun s' => RegsEqOutside [.t3] s.regs s'.regs ∧
        (s'.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R))
      (s := st₁.ms.data) hk0 hstraight.2.1 hiLt hdSub
      (by simp [Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels])
      (by rcases st₁ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₁ hev₁ ⊢; subst hpc₁; exact hev₁)
    have hdHost : Host.prog[k0 + cPre.length]? =
        some (.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩) := by
      have h := (WP.isInfixAt_iff_getElem?.mp hk0) cPre.length hiLt
      rw [List.getElem?_eq_getElem hiLt] at hdSub
      injection hdSub with heq
      rwa [heq] at h
    obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
    let Δ₂ : Kraken.RISCV.CT.LeakTrace 32 :=
      [.execPc (Host.addrOf (k0 + cPre.length)), .store v3 .W32]
    let ps₂ : PubState :=
      { ps₁ with k := k0 + cPre.length + 1, raStack := ps₁.raReg :: ps₁.raStack }
    have hpub₂ : pubStepSilent ps₁ = some (ps₂, Δ₂) := by
      rcases ps₁ with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
      dsimp only [ps₂, Δ₂] at hh₁ hk₁ hv3 ⊢; subst hh₁; subst hk₁; subst hv3
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]
      have h0eq : ((0 : Int64) == 0) = true := rfl
      dsimp only [Reg.t3, Option.map]; rw [h0eq]; rfl
    have hct₂ : stepCT .rv32im .zkt Host.exe
        ⟨⟨st₁.ms.data, Host.addrOf (k0 + cPre.length)⟩, tr ++ Δ₁⟩
        (fun st' =>
          Eventually (step1 .rv32im (@Host.exe (subHost _ k0 hk0 hstraight.2.1)))
            (fun st => (st.pc = Host.addrOf
                (k0 + (cPre ++ ([.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩] :
                  Program)).length) ∧
              (RegsEqOutside [.t3] s.regs st.data.regs ∧
                (st.data.dmem =⋆ SlotMem (s.regs.get .sp)
                  (slots.set slotIdx (s.regs.get .ra)) ⋆ R))) ∨ False) st'.ms ∧
          st'.ms.pc = Host.addrOf (k0 + cPre.length + 1) ∧ st'.ms.data.regs = st₁.ms.data.regs ∧
          st'.leak = (tr ++ Δ₁) ++ Δ₂) := by
      rw [Host.stepCT_iff_interp_zkt hdHost]
      rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
      have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt
          ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩
          ⟨Host.addrOf (k0 + cPre.length), Host.addrOf (k0 + cPre.length + 1)⟩
          st₁.ms.data = Δ₂ := by
        simp [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
          ConstExpr.interp!, ht3Ag₁ v3 hv3, Δ₂]
      rw [hleak]
      have hpres := store_all_preserves_regs hstep1
      exact effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ⟨h1, hpc, hregs, rfl⟩) _
        (instr_interp_all_and hstep1 hpres)
    have hst₁Eq : st₁ = ⟨⟨st₁.ms.data, Host.addrOf (k0 + cPre.length)⟩, tr ++ Δ₁⟩ := by
      rcases st₁ with ⟨⟨d, pc⟩, lk⟩; dsimp only at hpc₁ hleak₁ ⊢; rw [hpc₁, hleak₁]
    rw [hst₁Eq]
    refine .step _ _ hct₂ ?_
    rintro st₂ ⟨hevEnd, hpc₂, hregs₂, hleak₂⟩
    have hlenEq : k0 + cPre.length + 1 =
        k0 +
          (cPre ++ ([.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩] : Program)).length := by
      simp [List.length_append, Nat.add_assoc]
    have hpost := subHost_extract_post
      (Q := fun s' => RegsEqOutside [.t3] s.regs s'.regs ∧
        (s'.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R))
      (s := st₂.ms.data) hk0 hstraight.2.1 hallInstr
      (by rcases st₂ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₂ hevEnd ⊢
          rw [hlenEq] at hpc₂; subst hpc₂; exact hevEnd)
    refine .done _ ⟨by rwa [← hlenEq], hpost.1, hpost.2, ps₂, Δ₁ ++ Δ₂, ?_,
      by dsimp only [ps₂]; rw [hlenEq], hsp₁, hra₁, by simp [ps₂, hra₁, hras₁], hret₁,
      by simpa using hsteps₁.trans (PubSteps.singleSilent hh₁ hpub₂),
      by simpa [List.append_assoc] using hleak₂⟩
    exact ⟨hh₁, by rw [hregs₂, hspAg₁], by rw [hregs₂, hraAg₁],
      fun v hv => by rw [hregs₂, ht3Ag₁ v hv]⟩

/-- CT soundness for `emitLoadSlot .ra slotIdx` (epilogue restoring `ra` from `slots[slotIdx]`). -/
theorem emitLoadSlot_ra_ct [Host] (slotIdx : Nat) {k0 : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    {ra : BitVec 32} {raRest : List (BitVec 32)}
    {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk0 : WP.IsInfixAt (emitLoadSlot .ra slotIdx) Host.prog k0)
    (hsp4 : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hi : slotIdx < slots.length) (hraSlot : slots[slotIdx] = ra)
    (hk : ps.k = k0) (hag : PubStateAgrees ps s) (hras : ps.raStack = ra :: raRest) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + (emitLoadSlot .ra slotIdx).length) ∧
        st.ms.data.dmem = s.dmem ∧
        RegsEqOutside [.ra, .t3] s.regs st.ms.data.regs ∧
        st.ms.data.regs.get .ra = ra ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + (emitLoadSlot .ra slotIdx).length ∧
          ps'.sp = ps.sp ∧ ps'.raReg = ra ∧
          ps'.raStack = raRest ∧ ps'.retIdxStack = ps.retIdxStack ∧
          PubSteps ps [] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
  have hstraight := isStraightRv32im_emitLoadSlot .ra slotIdx
  have hwp : ∀ [h : Kraken.RISCV.Host],
      @Program.wp .rv32im h (emitLoadSlot .ra slotIdx)
        (fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs s'.regs ∧
          s'.regs.get .ra = ra)
        (fun _ _ => False) s := by
    intro h
    exact @emitLoadSlot_wp h _ _ s .ra slotIdx slots R hsp4 hmem hi fun r' hEq hra' =>
      ⟨rfl, hEq, (hra' (by decide)).trans hraSlot⟩
  have hallInstr : ∀ d ∈ emitLoadSlot .ra slotIdx, ∃ ins, d = .instr ins := by
    intro d hd
    have h1 := (hstraight.1 d hd).1
    cases d with
    | instr ins => exact ⟨ins, rfl⟩
    | label l =>
      have hmemL : l ∈ Kraken.Program.labels (emitLoadSlot .ra slotIdx) :=
        List.mem_filterMap.mpr ⟨.label l, hd, rfl⟩
      rw [hstraight.2.1] at hmemL; cases hmemL
    | byteArray _ | word _ _ => cases h1
  have mkSubEv : ∀ {q : Program} (hkq : WP.IsInfixAt q Host.prog k0)
      (hnl : Kraken.Program.labels q = [])
      (hwq : ∀ [h : Kraken.RISCV.Host],
        @Program.wp .rv32im h q
          (fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs s'.regs ∧
            s'.regs.get .ra = ra)
          (fun _ _ => False) s),
      Eventually (step1 .rv32im (@Host.exe (subHost q k0 hkq hnl)))
        (fun st => (st.pc = Host.addrOf (k0 + q.length) ∧
          (st.data.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs st.data.regs ∧
            st.data.regs.get .ra = ra)) ∨ False)
        ⟨s, Host.addrOf (k0 + 0)⟩ := by
    intro q hkq hnl hwq
    have hinf0 : WP.IsInfixAt q q 0 := ⟨[], by simp⟩
    have hev0 := @hwq (subHost q k0 hkq hnl) 0 hinf0
    have ha0 : @Host.addrOf (subHost q k0 hkq hnl) 0 = Host.addrOf (k0 + 0) :=
      subHost_addrOf hkq hnl (Nat.zero_le _)
    have haE : @Host.addrOf (subHost q k0 hkq hnl) q.length = Host.addrOf (k0 + q.length) :=
      subHost_addrOf hkq hnl (Nat.le_refl _)
    rwa [ha0, Nat.zero_add, haE] at hev0
  unfold emitLoadSlot at hk0 hwp hstraight hallInstr ⊢
  dsimp only at hk0 hwp hstraight hallInstr ⊢
  by_cases hfit : 4 * slotIdx < 2048
  · -- Direct `LW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }`
    simp only [hfit, ↓reduceIte] at hk0 hwp hstraight hallInstr ⊢
    have hevSub0 := mkSubEv hk0 hstraight.2.1 hwp
    have hdSub : ([.instr ⟨.LW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }⟩] :
        Program)[0]? =
        some (.instr ⟨.LW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }⟩) := rfl
    have hstep1 := subHost_inv_step1
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs s'.regs ∧
        s'.regs.get .ra = ra)
      hk0 hstraight.2.1 (by simp) hdSub
      (by simp [Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]) hevSub0
    have hdHost : Host.prog[k0]? =
        some (.instr ⟨.LW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }⟩) :=
      hk0.cons.1
    obtain ⟨hh, hsp, hra, ht3⟩ := hag
    subst hk
    let Δ : Kraken.RISCV.CT.LeakTrace 32 :=
      [.execPc (Host.addrOf ps.k),
       .load (ps.sp + (Int64.ofNat (4 * slotIdx)).toBitVec.setWidth 32) .W32]
    let ps' : PubState := { ps with k := ps.k + 1, raReg := ra, raStack := raRest }
    have hpub : pubStepSilent ps = some (ps', Δ) := by
      rcases ps with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
      dsimp only [ps', Δ] at hh hdHost hras ⊢; subst hh; subst hras
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]; rfl
    have hctStep : stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf ps.k⟩, tr⟩
        (fun st' =>
          Eventually (step1 .rv32im (@Host.exe (subHost _ ps.k hk0 hstraight.2.1)))
            (fun st => (st.pc = Host.addrOf (ps.k + 1) ∧
              (st.data.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs st.data.regs ∧
                st.data.regs.get .ra = ra)) ∨ False) st'.ms ∧
          st'.ms.pc = Host.addrOf (ps.k + 1) ∧
          (∀ r, r ≠ .ra → st'.ms.data.regs.get r = s.regs.get r) ∧
          st'.leak = tr ++ Δ) := by
      rw [Host.stepCT_iff_interp_zkt hdHost]
      rw [Nat.add_zero] at hstep1
      rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
      have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt
          ⟨.LW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }⟩
          ⟨Host.addrOf ps.k, Host.addrOf (ps.k + 1)⟩ s = Δ := by
        simp [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
          ConstExpr.interp!, hsp, Δ]
      rw [hleak]
      have hpres := load_all_preserves_regs hstep1
      exact effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ⟨h1, hpc, hregs, rfl⟩) _
        (instr_interp_all_and hstep1 hpres)
    refine .step _ _ hctStep ?_
    rintro st' ⟨hevEnd, hpc', hregs', hleak'⟩
    have hpost := subHost_extract_post
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs s'.regs ∧
        s'.regs.get .ra = ra)
      (s := st'.ms.data) hk0 hstraight.2.1 hallInstr
      (by rcases st' with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc' hevEnd ⊢; subst hpc'; exact hevEnd)
    refine .done _ ⟨hpc', hpost.1, hpost.2.1, hpost.2.2, ps', Δ, ?_, rfl, rfl, rfl, rfl, rfl,
      PubSteps.singleSilent hh hpub, hleak'⟩
    exact ⟨hh, by rw [hregs' .sp (by decide), hsp], hpost.2.2,
      fun v hv => by rw [hregs' .t3 (by decide), ht3 v hv]⟩
  · -- Large offset: `emitLi32 .t3 ++ [ADD .t3 .sp .t3, LW .ra (.t3 + 0)]`
    simp only [hfit, ↓reduceIte] at hk0 hwp hstraight hallInstr ⊢
    let cPre := emitLi32 .t3 (BitVec.ofNat 32 (4 * slotIdx)) ++ [.instr ⟨.ADD .t3 .sp .t3⟩]
    have hPreEq : emitLi32 .t3 (BitVec.ofNat 32 (4 * slotIdx)) ++
        [.instr ⟨.ADD .t3 .sp .t3⟩, .instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩] =
        cPre ++ [.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩] := by
      simp [cPre, List.append_assoc]
    rw [hPreEq] at hk0 hwp hstraight hallInstr ⊢
    have hevSub0 := mkSubEv hk0 hstraight.2.1 hwp
    have hcPreInf : WP.IsInfixAt cPre
        (cPre ++ [.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩]) 0 :=
      ⟨[.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩], by simp⟩
    have hplainPre : PubPlainSeq cPre false true :=
      (pubPlainSeq_emitLi32_t3 _ false).append (.cons .addT3SpT3 (.nil true))
    have hlock := stepCT_lockstep_subHost_pubPlainSeq
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs s'.regs ∧
        s'.regs.get .ra = ra)
      (tr := tr) hk0 hstraight.2.1 hstraight.2.2
      hplainPre (i0 := 0) hcPreInf (by simpa using hk) hag (fun h => by cases h)
      hevSub0
    refine eventually_trans _ _ _ _ hlock ?_
    rintro st₁ ⟨hpc₁, hev₁, ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁, ht3₁, hsteps₁, hleak₁⟩
    simp only [Nat.add_zero] at hpc₁ hk₁
    obtain ⟨v3, hv3⟩ := Option.isSome_iff_exists.mp (ht3₁ rfl)
    have hdSub : (cPre ++ [.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩])[cPre.length]? =
        some (.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩) := by simp
    have hiLt : cPre.length <
        (cPre ++ ([.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩] : Program)).length := by
      simp
    have hstep1 := subHost_inv_step1
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs s'.regs ∧
        s'.regs.get .ra = ra)
      (s := st₁.ms.data) hk0 hstraight.2.1 hiLt hdSub
      (by simp [Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels])
      (by rcases st₁ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₁ hev₁ ⊢; subst hpc₁; exact hev₁)
    have hdHost : Host.prog[k0 + cPre.length]? =
        some (.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩) := by
      have h := (WP.isInfixAt_iff_getElem?.mp hk0) cPre.length hiLt
      rw [List.getElem?_eq_getElem hiLt] at hdSub
      injection hdSub with heq
      rwa [heq] at h
    obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
    let Δ₂ : Kraken.RISCV.CT.LeakTrace 32 :=
      [.execPc (Host.addrOf (k0 + cPre.length)), .load v3 .W32]
    let ps₂ : PubState := { ps₁ with k := k0 + cPre.length + 1, raReg := ra, raStack := raRest }
    have hpub₂ : pubStepSilent ps₁ = some (ps₂, Δ₂) := by
      have hras1' : ps₁.raStack = ra :: raRest := hras₁.trans hras
      rcases ps₁ with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
      dsimp only [ps₂, Δ₂] at hh₁ hk₁ hv3 hras1' ⊢; subst hh₁; subst hk₁; subst hv3; subst hras1'
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]
      have h0eq : ((0 : Int64) == 0) = true := rfl
      dsimp only [Reg.t3, Option.bind]; rw [h0eq]; rfl
    have hct₂ : stepCT .rv32im .zkt Host.exe
        ⟨⟨st₁.ms.data, Host.addrOf (k0 + cPre.length)⟩, tr ++ Δ₁⟩
        (fun st' =>
          Eventually (step1 .rv32im (@Host.exe (subHost _ k0 hk0 hstraight.2.1)))
            (fun st => (st.pc = Host.addrOf
                (k0 + (cPre ++ ([.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩] :
                  Program)).length) ∧
              (st.data.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs st.data.regs ∧
                st.data.regs.get .ra = ra)) ∨ False) st'.ms ∧
          st'.ms.pc = Host.addrOf (k0 + cPre.length + 1) ∧
          (∀ r, r ≠ .ra → st'.ms.data.regs.get r = st₁.ms.data.regs.get r) ∧
          st'.leak = (tr ++ Δ₁) ++ Δ₂) := by
      rw [Host.stepCT_iff_interp_zkt hdHost]
      rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
      have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt
          ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩
          ⟨Host.addrOf (k0 + cPre.length), Host.addrOf (k0 + cPre.length + 1)⟩
          st₁.ms.data = Δ₂ := by
        simp [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
          ConstExpr.interp!, ht3Ag₁ v3 hv3, Δ₂]
      rw [hleak]
      have hpres := load_all_preserves_regs hstep1
      exact effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ⟨h1, hpc, hregs, rfl⟩) _
        (instr_interp_all_and hstep1 hpres)
    have hst₁Eq : st₁ = ⟨⟨st₁.ms.data, Host.addrOf (k0 + cPre.length)⟩, tr ++ Δ₁⟩ := by
      rcases st₁ with ⟨⟨d, pc⟩, lk⟩; dsimp only at hpc₁ hleak₁ ⊢; rw [hpc₁, hleak₁]
    rw [hst₁Eq]
    refine .step _ _ hct₂ ?_
    rintro st₂ ⟨hevEnd, hpc₂, hregs₂, hleak₂⟩
    have hlenEq : k0 + cPre.length + 1 =
        k0 +
          (cPre ++ ([.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩] : Program)).length := by
      simp [List.length_append, Nat.add_assoc]
    have hpost := subHost_extract_post
      (Q := fun s' => s'.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs s'.regs ∧
        s'.regs.get .ra = ra)
      (s := st₂.ms.data) hk0 hstraight.2.1 hallInstr
      (by rcases st₂ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₂ hevEnd ⊢
          rw [hlenEq] at hpc₂; subst hpc₂; exact hevEnd)
    refine .done _ ⟨by rwa [← hlenEq], hpost.1, hpost.2.1, hpost.2.2, ps₂, Δ₁ ++ Δ₂, ?_,
      by dsimp only [ps₂]; rw [hlenEq], hsp₁, rfl, rfl, hret₁,
      by simpa using hsteps₁.trans (PubSteps.singleSilent hh₁ hpub₂),
      by simpa [List.append_assoc] using hleak₂⟩
    exact ⟨hh₁, by rw [hregs₂ .sp (by decide), hspAg₁], hpost.2.2,
      fun v hv => by rw [hregs₂ .t3 (by decide), ht3Ag₁ v hv]⟩


private theorem subHost_stepCT_div_instr [Host]
    {pFull : Program} {k0 i0 : Nat} (hk0 : WP.IsInfixAt pFull Host.prog k0)
    (hnoLbl : Kraken.Program.labels pFull = [])
    {op : Operation} {srcEv : LeanQbe.T.CT.LeakEvent} {rvK : Kraken.RISCV.CT.VarOpKind}
    {lhs rhs : BitVec 32}
    (hpi : pFull[i0]? = some (.instr ⟨op⟩))
    (hop : op = .DIVU .t0 .t0 .t1 ∨ op = .REMU .t0 .t0 .t1 ∨
           op = .DIV .t0 .t0 .t1 ∨ op = .REM .t0 .t0 .t1)
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    {Q : MachineData 32 → Prop}
    (_hk : ps.k = k0 + i0) (hag : PubStateAgrees ps s)
    (_hlhs : s.regs.get .t0 = lhs) (_hrhs : s.regs.get .t1 = rhs)
    (hpub : pubStepEvent ps srcEv =
      some ({ ps with k := k0 + i0 + 1 }, [.execPc (Host.addrOf (k0 + i0)), .varOp rvK lhs rhs]))
    (hleak : @Operation.leakEvents Host.exe.labels .rv32im .zkt op
      ⟨Host.addrOf (k0 + i0), Host.addrOf (k0 + i0 + 1)⟩ s = [.varOp rvK lhs rhs])
    (hev : Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
      (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Q st.data) ∨ False)
      ⟨s, Host.addrOf (k0 + i0)⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + i0 + 1) ∧
        Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
          (fun st' => (st'.pc = Host.addrOf (k0 + pFull.length) ∧ Q st'.data) ∨ False) st.ms ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + i0 + 1 ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          PubSteps ps [srcEv] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf (k0 + i0)⟩, tr⟩ := by
  have hi0 : i0 < pFull.length := (List.getElem?_eq_some_iff.mp hpi).1
  have hused : op.usedLabels = [] := by
    rcases hop with rfl | rfl | rfl | rfl <;> rfl
  have hdHost : Host.prog[k0 + i0]? = some (.instr ⟨op⟩) := by
    have h := (WP.isInfixAt_iff_getElem?.mp hk0) i0 hi0
    rw [List.getElem?_eq_getElem hi0] at hpi
    injection hpi with heq
    rwa [heq] at h
  have hstep1 := subHost_inv_step1 hk0 hnoLbl hi0 hpi hused hev
  obtain ⟨hh, hsp, hra, ht3⟩ := hag
  let ps' := { ps with k := k0 + i0 + 1 }
  let Δ : Kraken.RISCV.CT.LeakTrace 32 := [.execPc (Host.addrOf (k0 + i0)), .varOp rvK lhs rhs]
  have hctStep : stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf (k0 + i0)⟩, tr⟩
      (fun st' =>
        Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
          (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Q st.data) ∨ False) st'.ms ∧
        st'.ms.pc = Host.addrOf (k0 + i0 + 1) ∧
        PubStateAgrees ps' st'.ms.data ∧
        st'.leak = tr ++ Δ) := by
    rw [Host.stepCT_iff_interp_zkt hdHost]
    rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
    have hileak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ⟨op⟩
        ⟨Host.addrOf (k0 + i0), Host.addrOf (k0 + i0 + 1)⟩ s = Δ := by
      unfold Instr.leakEvents; rw [hleak]
    rw [hileak]
    rcases hop with rfl | rfl | rfl | rfl
    all_goals
      dsimp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg,
        Kraken.Effects.All] at hstep1 ⊢
      refine ⟨hstep1, rfl, ⟨hh, ?_, ?_, ?_⟩, rfl⟩
      · rw [RegFile.get_set_of_ne _ (by decide), hsp]
      · rw [RegFile.get_set_of_ne _ (by decide), hra]
      · intro v hv; rw [RegFile.get_set_of_ne _ (by decide), ht3 v hv]
  refine .step _ _ hctStep ?_
  rintro st' ⟨hev', hpc', hag', hleak'⟩
  exact .done _ ⟨hpc', hev', ps', Δ, hag', rfl, rfl, rfl, rfl, rfl,
    PubSteps.singleEvent hh hpub, hleak'⟩

private theorem div_rem_ct_helper [Host] {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32)
    {aArg bArg : Arg K (.bits n)} {dstSlot : Nat} {slotOf : Nat → Nat}
    {preBody postBody : List Directive} {divOp : Operation}
    {rvK : Kraken.RISCV.CT.VarOpKind} {srcEv : LeanQbe.T.CT.LeakEvent}
    {va vb : BitVec n} {lhs rhs : BitVec 32}
    {prog : List Directive} {k0 : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32} {Q : MachineData 32 → Prop}
    (hemit : emitBinOp (.bits n) aArg bArg (preBody ++ [.instr ⟨divOp⟩] ++ postBody)
      dstSlot slotOf = some prog)
    (hstraight : IsStraightRv32im prog)
    (hprePlain : ∀ b, PubPlainSeq preBody b b)
    (hpostPlain : ∀ b, PubPlainSeq postBody b b)
    (hdivOp : divOp = .DIVU .t0 .t0 .t1 ∨ divOp = .REMU .t0 .t0 .t1 ∨
              divOp = .DIV .t0 .t0 .t1 ∨ divOp = .REM .t0 .t0 .t1)
    (hsp4 : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (ha : ArgHolds slots slotOf aArg va) (hb : ArgHolds slots slotOf bArg vb)
    (hpreWp : ∀ (r2 : RegFile 32),
      r2.get .t0 = va.zeroExtend 32 → r2.get .t1 = vb.zeroExtend 32 →
      ∀ [h : Kraken.RISCV.Host],
        @Program.wp .rv32im h preBody
          (fun s3 => s3.regs.get .t0 = lhs ∧ s3.regs.get .t1 = rhs)
          (fun _ _ => False) { regs := r2, dmem := s.dmem })
    (hpubEv : ∀ ps₁, ps₁.halted = false → Host.prog[ps₁.k]? = some (.instr ⟨divOp⟩) →
      pubStepEvent ps₁ srcEv =
        some ({ ps₁ with k := ps₁.k + 1 }, [.execPc (Host.addrOf ps₁.k), .varOp rvK lhs rhs]))
    (hdivLeak : ∀ k s₁, s₁.regs.get .t0 = lhs → s₁.regs.get .t1 = rhs →
      @Operation.leakEvents Host.exe.labels .rv32im .zkt divOp
        ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s₁ = [.varOp rvK lhs rhs])
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hwpFull : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h prog Q (fun _ _ => False) s)
    (hk : ps.k = k0) (hag : PubStateAgrees ps s) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + prog.length) ∧
        Q st.ms.data ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + prog.length ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          PubSteps ps [srcEv] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
  unfold emitBinOp at hemit
  cases hc0 : emitLoadArg .t0 (.bits n) aArg slotOf with
  | none => simp [hc0] at hemit
  | some c0 =>
    cases hc1 : emitLoadArg .t1 (.bits n) bArg slotOf with
    | none => simp [hc0, hc1] at hemit
    | some c1 =>
      simp only [hc0, hc1, Option.some.injEq] at hemit
      subst hemit
      have hallInstr := all_instr_of_isStraightRv32im hstraight
      let pFull := c0 ++ c1 ++ (preBody ++ [.instr ⟨divOp⟩] ++ postBody) ++
        emitStoreSlot .t0 dstSlot
      have hsubInf : WP.IsInfixAt pFull pFull 0 := ⟨[], by simp⟩
      have hevSub0 := @hwpFull (subHost pFull k0 hk0 hstraight.2.1) 0 hsubInf
      have haddr0 : @Host.addrOf (subHost pFull k0 hk0 hstraight.2.1) 0 = Host.addrOf k0 := by
        simpa using subHost_addrOf hk0 hstraight.2.1 (Nat.zero_le _)
      have haddrEnd : @Host.addrOf (subHost pFull k0 hk0 hstraight.2.1) pFull.length =
          Host.addrOf (k0 + pFull.length) :=
        subHost_addrOf hk0 hstraight.2.1 (Nat.le_refl _)
      rw [haddr0, Nat.zero_add, haddrEnd] at hevSub0
      let preAll := c0 ++ c1 ++ preBody
      let postAll := postBody ++ emitStoreSlot .t0 dstSlot
      have hpSplit : pFull = preAll ++ [.instr ⟨divOp⟩] ++ postAll := by
        simp [pFull, preAll, postAll, List.append_assoc]
      have hpreInf : WP.IsInfixAt preAll pFull 0 :=
        ⟨[.instr ⟨divOp⟩] ++ postAll, by simp [hpSplit]⟩
      have hpostInf : WP.IsInfixAt postAll pFull (preAll.length + 1) := by
        refine ⟨[], ?_⟩
        rw [hpSplit, List.append_assoc, List.drop_left' (by simp [List.length_append])]
        simp [postAll]
      obtain ⟨b1, hp0⟩ := pubPlainSeq_emitLoadArg hc0 (by decide) (by decide) (by decide) false
      obtain ⟨b2, hp1⟩ := pubPlainSeq_emitLoadArg hc1 (by decide) (by decide) (by decide) b1
      have hpreAllPlain : PubPlainSeq preAll false b2 := (hp0.append hp1).append (hprePlain b2)
      obtain ⟨b3, hstPlain⟩ := pubPlainSeq_emitStoreSlot .t0 dstSlot false (by decide)
      have hpostAllPlain : PubPlainSeq postAll false b3 := (hpostPlain false).append hstPlain
      have hpreAllWp : ∀ [h : Kraken.RISCV.Host],
          @Program.wp .rv32im h preAll
            (fun s3 => s3.regs.get .t0 = lhs ∧ s3.regs.get .t1 = rhs) (fun _ _ => False) s := by
        intro h
        dsimp only [preAll]
        apply Program.wp_append; apply Program.wp_append
        apply emitLoadArg_wp .t0 (by decide) (.bits n) aArg slotOf hc0 hsp4 hmem ha
        intro r1 h1 hva1
        have hsp1 : r1.get .sp = s.regs.get .sp := h1 .sp (by simp)
        apply emitLoadArg_wp .t1 (by decide) (.bits n) bArg slotOf hc1
          (by rwa [hsp1]) (by rw [hsp1]; exact hmem) hb
        intro r2 h2 hvb2
        have ht0_eq : r2.get .t0 = va.zeroExtend 32 := by
          rw [h2 .t0 (by simp)]
          rcases hn with rfl | rfl | rfl <;> simpa [Rv32ValHolds, BitVec.zeroExtend] using hva1
        have ht1_eq : r2.get .t1 = vb.zeroExtend 32 := by
          rcases hn with rfl | rfl | rfl <;> simpa [Rv32ValHolds, BitVec.zeroExtend] using hvb2
        exact hpreWp r2 ht0_eq ht1_eq
      have hlockPre := stepCT_lockstep_subHost_with_mid (tr := tr) hk0 hstraight.2.1 hstraight.2.2
        hpreAllPlain (i0 := 0) hpreInf hpreAllWp (by simpa using hk) hag (fun h => by cases h)
        hevSub0
      refine eventually_trans _ _ _ _ hlockPre ?_
      rintro st₁ ⟨hpc₁, ⟨ht0_1, ht1_1⟩, hev₁, ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁, _,
        hsteps₁, hleak₁⟩
      simp only [Nat.add_zero] at hpc₁ hk₁
      have hdivAt : pFull[preAll.length]? = some (.instr ⟨divOp⟩) := by
        rw [hpSplit]; simp
      have hdivHost : Host.prog[k0 + preAll.length]? = some (.instr ⟨divOp⟩) := by
        have hiLt : preAll.length < pFull.length := (List.getElem?_eq_some_iff.mp hdivAt).1
        have h := (WP.isInfixAt_iff_getElem?.mp hk0) preAll.length hiLt
        rw [List.getElem?_eq_getElem hiLt] at hdivAt
        injection hdivAt with heq
        rwa [heq] at h
      have hst₁Eq : st₁ = ⟨⟨st₁.ms.data, Host.addrOf (k0 + preAll.length)⟩, tr ++ Δ₁⟩ := by
        rcases st₁ with ⟨⟨d, pc⟩, lk⟩; dsimp only at hpc₁ hleak₁ ⊢; rw [hpc₁, hleak₁]
      rw [hst₁Eq]
      have hlockDiv := subHost_stepCT_div_instr (tr := tr ++ Δ₁) hk0 hstraight.2.1 hdivAt hdivOp
        hk₁ hag₁ ht0_1 ht1_1
        (by simpa [hk₁] using hpubEv ps₁ hag₁.1 (by rwa [hk₁]))
        (hdivLeak (k0 + preAll.length) st₁.ms.data ht0_1 ht1_1)
        (by rcases st₁ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₁ hev₁ ⊢; subst hpc₁; exact hev₁)
      refine eventually_trans _ _ _ _ hlockDiv ?_
      rintro st₂ ⟨hpc₂, hev₂, ps₂, Δ₂, hag₂, hk₂, hsp₂, hra₂, hras₂, hret₂, hsteps₂, hleak₂⟩
      have hst₂Eq : st₂ = ⟨⟨st₂.ms.data, Host.addrOf (k0 + (preAll.length + 1))⟩,
          (tr ++ Δ₁) ++ Δ₂⟩ := by
        rcases st₂ with ⟨⟨d, pc⟩, lk⟩
        dsimp only at hpc₂ hleak₂ ⊢
        rw [hpc₂, hleak₂, Nat.add_assoc]
      rw [hst₂Eq]
      have hlockPost := stepCT_lockstep_subHost_pubPlainSeq (tr := (tr ++ Δ₁) ++ Δ₂)
        hk0 hstraight.2.1 hstraight.2.2
        hpostAllPlain (i0 := preAll.length + 1) hpostInf (by omega) hag₂ (fun h => by cases h)
        (by rcases st₂ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₂ hev₂ ⊢
            rw [Nat.add_assoc] at hpc₂; subst hpc₂; exact hev₂)
      refine eventually_weaken _ _ _ _ ?_ hlockPost
      rintro st₃ ⟨hpc₃, hev₃, ps₃, Δ₃, hag₃, hk₃, hsp₃, hra₃, hras₃, hret₃, _, hsteps₃, hleak₃⟩
      have hlenEq : k0 + (preAll.length + 1) + postAll.length = k0 + pFull.length := by
        rw [hpSplit]; simp [List.length_append]; omega
      rw [hlenEq] at hpc₃ hk₃
      have hq : Q st₃.ms.data :=
        subHost_extract_post hk0 hstraight.2.1 hallInstr
          (by rcases st₃ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₃ hev₃ ⊢; subst hpc₃; exact hev₃)
      have hstepsAll : PubSteps ps [srcEv] (Δ₁ ++ Δ₂ ++ Δ₃) ps₃ := by
        simpa [List.append_assoc] using (hsteps₁.trans hsteps₂).trans hsteps₃
      exact ⟨hpc₃, hq, ps₃, Δ₁ ++ Δ₂ ++ Δ₃, hag₃, hk₃,
        hsp₃.trans (hsp₂.trans hsp₁), hra₃.trans (hra₂.trans hra₁),
        hras₃.trans (hras₂.trans hras₁), hret₃.trans (hret₂.trans hret₁),
        hstepsAll, by simpa [List.append_assoc] using hleak₃⟩

/-- **Complete Constant-Time Soundness for `emitOp` (`emitOp_ct`):**
covers EVERY whitelisted `OpCode` in `rv32SupportedOp` (both all 18 zero-leak ops AND
`udiv`/`urem`/`sdiv`/`srem` at widths 8, 16, 32), matching `OpCode.leakEvents .portable`. -/
theorem emitOp_ct [Host] {sig rs : List Ty} (code : OpCode sig rs) (args : Tup (Arg K) sig)
    (dstSlots : List Nat) (slotOf : Nat → Nat) {prog : List Directive}
    (hemit : emitOp code args dstSlots slotOf = some prog)
    {k0 : Nat} {s : MachineData 32} {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    {xs : Tup Val sig} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    {Q : MachineData 32 → Prop}
    (hsp4 : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hargs : ArgsHolds slots slotOf args xs)
    (hdst : ∀ d ∈ dstSlots, d < slots.length)
    (hwp : code.wp xs fun res =>
      match rs, res, dstSlots with
      | [rTy], (v, ()), [dst] =>
        ∀ r' dmem' w,
          ScratchOnly s.regs r' →
          (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dst w) ⋆ R) →
          Rv32ValHolds w rTy v →
          Q { regs := r', dmem := dmem' }
      | _, _, _ => False)
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hk : ps.k = k0) (hag : PubStateAgrees ps s) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + prog.length) ∧
        Q st.ms.data ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + prog.length ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          PubSteps ps (code.leakEvents .portable xs) Δ ps' ∧
          st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
  have hstraight := isStraightRv32im_emitOp hemit
  have hwpFull : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h prog Q (fun _ _ => False) s := by
    intro h
    exact @emitOp_wp h Q (fun _ _ => False) s sig rs code args dstSlots slotOf prog
      hemit slots R xs hsp4 hmem hargs hdst hwp
  by_cases hz : code.isZeroLeak .portable = true
  · rw [OpCode.leakEvents_eq_nil_of_isZeroLeak hz xs]
    obtain ⟨b', hplain⟩ := pubPlainSeq_emitOp_of_zeroLeak hemit hz false
    have hev := stepCT_of_wp_pubPlainSeq (tr := tr) hplain hstraight.2.2 hk0 hwpFull hk hag
      (fun h => by cases h)
    refine eventually_weaken _ _ _ _ ?_ hev
    rintro st ⟨hpc, hq, ps', Δ, hag', hk', hsp', hra', hras', hret', _, hsteps', hleak'⟩
    exact ⟨hpc, hq, ps', Δ, hag', hk', hsp', hra', hras', hret', hsteps', hleak'⟩
  · cases dstSlots with
    | nil => cases hemit
    | cons dstSlot rest =>
      cases rest with
      | cons _ _ => cases hemit
      | nil =>
        cases code with
        | udiv n =>
          rcases args with ⟨a, bArg, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn : n = 8 ∨ n = 16 ∨ n = 32 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hw
              rcases hw with (rfl | rfl) | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            exact div_rem_ct_helper hn (preBody := []) (postBody := []) (divOp := .DIVU .t0 .t0 .t1)
              (rvK := .divu) (srcEv := .varOp (.udiv n) [⟨n, va⟩, ⟨n, vb⟩])
              (lhs := va.zeroExtend 32) (rhs := vb.zeroExtend 32)
              hemit hstraight (fun b => .nil b) (fun b => .nil b) (Or.inl rfl)
              hsp4 hmem hargs.1 hargs.2.1
              (fun _ ht0 ht1 => by intro h; exact @Program.wp_nil .rv32im h _ _ _ ⟨ht0, ht1⟩)
              (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
              (fun _ _ ht0 ht1 => by
                simp [Operation.leakEvents, Operation.ctClass, CtProfile.zkt, ht0, ht1])
              hk0 hwpFull hk hag
          · cases hemit
        | urem n =>
          rcases args with ⟨a, bArg, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn : n = 8 ∨ n = 16 ∨ n = 32 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hw
              rcases hw with (rfl | rfl) | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            exact div_rem_ct_helper hn (preBody := []) (postBody := []) (divOp := .REMU .t0 .t0 .t1)
              (rvK := .remu) (srcEv := .varOp (.urem n) [⟨n, va⟩, ⟨n, vb⟩])
              (lhs := va.zeroExtend 32) (rhs := vb.zeroExtend 32)
              hemit hstraight (fun b => .nil b) (fun b => .nil b) (Or.inr (Or.inl rfl))
              hsp4 hmem hargs.1 hargs.2.1
              (fun _ ht0 ht1 => by intro h; exact @Program.wp_nil .rv32im h _ _ _ ⟨ht0, ht1⟩)
              (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
              (fun _ _ ht0 ht1 => by
                simp [Operation.leakEvents, Operation.ctClass, CtProfile.zkt, ht0, ht1])
              hk0 hwpFull hk hag
          · cases hemit
        | sdiv n =>
          rcases args with ⟨a, bArg, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn : n = 8 ∨ n = 16 ∨ n = 32 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hw
              rcases hw with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            have hnLe : n ≤ 32 := by rcases hn with rfl | rfl | rfl <;> decide
            have hemit' : emitBinOp (.bits n) a bArg
                ((emitSextFrom .t0 n ++ emitSextFrom .t1 n) ++ [.instr ⟨.DIV .t0 .t0 .t1⟩] ++
                  emitMaskWidth .t0 n) dstSlot slotOf = some prog := by
              simpa [List.append_assoc] using hemit
            exact div_rem_ct_helper hn hemit' hstraight
              (fun b =>
                (pubPlainSeq_emitSextFrom .t0 n b (by decide) (by decide) (by decide)).append
                (pubPlainSeq_emitSextFrom .t1 n b (by decide) (by decide) (by decide)))
              (fun b => pubPlainSeq_emitMaskWidth .t0 n b (by decide) (by decide) (by decide))
              (Or.inr (Or.inr (Or.inl rfl)))
              hsp4 hmem hargs.1 hargs.2.1
              (fun r2 ht0 ht1 => by
                intro h
                apply Program.wp_append
                apply emitSextFrom_wp .t0 (by decide) hn
                apply emitSextFrom_wp .t1 (by decide) hn
                simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
                  RegFile.get_set_same _ (show Reg.t1 ≠ .x0 by decide),
                  RegFile.get_set_of_ne _ (show Reg.t0 ≠ .t1 by decide),
                  RegFile.get_set_of_ne _ (show Reg.t1 ≠ .t0 by decide),
                  ht0, ht1, setWidth_zeroExtend_eq hnLe]
                exact ⟨rfl, rfl⟩)
              (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
              (fun _ _ ht0 ht1 => by
                simp [Operation.leakEvents, Operation.ctClass, CtProfile.zkt, ht0, ht1])
              hk0 hwpFull hk hag
          · split at hemit
            · next hn32 =>
              have h32 : n = 32 := beq_iff_eq.mp hn32
              subst h32
              exact div_rem_ct_helper (Or.inr (Or.inr rfl)) (preBody := []) (postBody := [])
                (divOp := .DIV .t0 .t0 .t1) (rvK := .div)
                (srcEv := .varOp (.sdiv 32) [⟨32, va⟩, ⟨32, vb⟩])
                (lhs := va.signExtend 32) (rhs := vb.signExtend 32)
                hemit hstraight (fun b => .nil b) (fun b => .nil b)
                (Or.inr (Or.inr (Or.inl rfl)))
                hsp4 hmem hargs.1 hargs.2.1
                (fun _ ht0 ht1 => by
                  intro h
                  exact @Program.wp_nil .rv32im h _ _ _
                    ⟨by simpa [BitVec.zeroExtend, BitVec.signExtend] using ht0,
                     by simpa [BitVec.zeroExtend, BitVec.signExtend] using ht1⟩)
                (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
                (fun _ _ ht0 ht1 => by
                  simp [Operation.leakEvents, Operation.ctClass, CtProfile.zkt, ht0, ht1])
                hk0 hwpFull hk hag
            · cases hemit
        | srem n =>
          rcases args with ⟨a, bArg, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
          dsimp only [emitOp] at hemit
          split at hemit
          · next hw =>
            have hn : n = 8 ∨ n = 16 ∨ n = 32 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hw
              rcases hw with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            have hnLe : n ≤ 32 := by rcases hn with rfl | rfl | rfl <;> decide
            have hemit' : emitBinOp (.bits n) a bArg
                ((emitSextFrom .t0 n ++ emitSextFrom .t1 n) ++ [.instr ⟨.REM .t0 .t0 .t1⟩] ++
                  emitMaskWidth .t0 n) dstSlot slotOf = some prog := by
              simpa [List.append_assoc] using hemit
            exact div_rem_ct_helper hn hemit' hstraight
              (fun b =>
                (pubPlainSeq_emitSextFrom .t0 n b (by decide) (by decide) (by decide)).append
                (pubPlainSeq_emitSextFrom .t1 n b (by decide) (by decide) (by decide)))
              (fun b => pubPlainSeq_emitMaskWidth .t0 n b (by decide) (by decide) (by decide))
              (Or.inr (Or.inr (Or.inr rfl)))
              hsp4 hmem hargs.1 hargs.2.1
              (fun r2 ht0 ht1 => by
                intro h
                apply Program.wp_append
                apply emitSextFrom_wp .t0 (by decide) hn
                apply emitSextFrom_wp .t1 (by decide) hn
                simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
                  RegFile.get_set_same _ (show Reg.t1 ≠ .x0 by decide),
                  RegFile.get_set_of_ne _ (show Reg.t0 ≠ .t1 by decide),
                  RegFile.get_set_of_ne _ (show Reg.t1 ≠ .t0 by decide),
                  ht0, ht1, setWidth_zeroExtend_eq hnLe]
                exact ⟨rfl, rfl⟩)
              (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
              (fun _ _ ht0 ht1 => by
                simp [Operation.leakEvents, Operation.ctClass, CtProfile.zkt, ht0, ht1])
              hk0 hwpFull hk hag
          · split at hemit
            · next hn32 =>
              have h32 : n = 32 := beq_iff_eq.mp hn32
              subst h32
              exact div_rem_ct_helper (Or.inr (Or.inr rfl)) (preBody := []) (postBody := [])
                (divOp := .REM .t0 .t0 .t1) (rvK := .rem)
                (srcEv := .varOp (.srem 32) [⟨32, va⟩, ⟨32, vb⟩])
                (lhs := va.signExtend 32) (rhs := vb.signExtend 32)
                hemit hstraight (fun b => .nil b) (fun b => .nil b)
                (Or.inr (Or.inr (Or.inr rfl)))
                hsp4 hmem hargs.1 hargs.2.1
                (fun _ ht0 ht1 => by
                  intro h
                  exact @Program.wp_nil .rv32im h _ _ _
                    ⟨by simpa [BitVec.zeroExtend, BitVec.signExtend] using ht0,
                     by simpa [BitVec.zeroExtend, BitVec.signExtend] using ht1⟩)
                (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
                (fun _ _ ht0 ht1 => by
                  simp [Operation.leakEvents, Operation.ctClass, CtProfile.zkt, ht0, ht1])
                hk0 hwpFull hk hag
            · cases hemit
        | copy _ | add _ | sub _ | mul _ | neg _ | and _ | or _ | xor _ | not _
        | shl _ | lshr _ | ashr _ | cmp _ _ _ _ | select _ | ofBool _
        | zext _ _ | sext _ _ | trunc _ _ =>
          exact absurd rfl hz
        | _ => cases hemit

/-- Single-instruction `LBU` lockstep helper for byte 0 (`off = 0`, consumes `.load t addr64`)
and bytes 1..3 (`off ≠ 0`, silent). -/
private theorem subHost_stepCT_lbu0 [Host]
    {pFull : Program} {k0 i0 : Nat} (hk0 : WP.IsInfixAt pFull Host.prog k0)
    (hnoLbl : Kraken.Program.labels pFull = [])
    {rd : Reg} (hsp : rd ≠ .sp) (hra : rd ≠ .ra) (ht3 : rd ≠ .t3)
    {t : Ty} {addr64 : BitVec 64}
    (hpi : pFull[i0]? = some (.instr ⟨.LBU rd { base := .t0, offset := .int64 0 }⟩))
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    {Q : MachineData 32 → Prop}
    (hk : ps.k = k0 + i0) (hag : PubStateAgrees ps s)
    (ht0 : s.regs.get .t0 = addr64.setWidth 32)
    (hev : Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
      (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Q st.data) ∨ False)
      ⟨s, Host.addrOf (k0 + i0)⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + i0 + 1) ∧
        (rd ≠ .t0 → st.ms.data.regs.get .t0 = addr64.setWidth 32) ∧
        Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
          (fun st' => (st'.pc = Host.addrOf (k0 + pFull.length) ∧ Q st'.data) ∨ False) st.ms ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + i0 + 1 ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          ps'.heapAddr = some (addr64.setWidth 32) ∧
          PubSteps ps [.load t addr64] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf (k0 + i0)⟩, tr⟩ := by
  have hi0 : i0 < pFull.length := (List.getElem?_eq_some_iff.mp hpi).1
  have hdHost : Host.prog[k0 + i0]? =
      some (.instr ⟨.LBU rd { base := .t0, offset := .int64 0 }⟩) := by
    have h := (WP.isInfixAt_iff_getElem?.mp hk0) i0 hi0
    rw [List.getElem?_eq_getElem hi0] at hpi
    injection hpi with heq
    rwa [heq] at h
  have hstep1 := subHost_inv_step1 hk0 hnoLbl hi0 hpi
    (by simp [Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]) hev
  obtain ⟨hh, hspAg, hraAg, ht3Ag⟩ := hag
  let a32 := addr64.setWidth 32
  let ps' := { ps with k := k0 + i0 + 1, heapAddr := some a32 }
  let Δ : Kraken.RISCV.CT.LeakTrace 32 := [.execPc (Host.addrOf (k0 + i0)), .load a32 .W8]
  have hpub : pubStepEvent ps (.load t addr64) = some (ps', Δ) := by
    rcases ps with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
    dsimp only [ps', Δ] at hh hk ⊢; subst hh; subst hk
    unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]
    have h0eq : ((0 : Int64) == 0) = true := rfl
    dsimp only [Reg.t0]; rw [h0eq]; rfl
  have hctStep : stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf (k0 + i0)⟩, tr⟩
      (fun st' =>
        Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
          (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Q st.data) ∨ False) st'.ms ∧
        st'.ms.pc = Host.addrOf (k0 + i0 + 1) ∧
        (∀ r, r ≠ rd → st'.ms.data.regs.get r = s.regs.get r) ∧
        st'.leak = tr ++ Δ) := by
    rw [Host.stepCT_iff_interp_zkt hdHost]
    rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
    have hileak : @Instr.leakEvents Host.exe.labels .rv32im .zkt
        ⟨.LBU rd { base := .t0, offset := .int64 0 }⟩
        ⟨Host.addrOf (k0 + i0), Host.addrOf (k0 + i0 + 1)⟩ s = Δ := by
      simp [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
        ConstExpr.interp!, ht0, Δ, a32]
    rw [hileak]
    have hpres := load_all_preserves_regs hstep1
    exact effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ⟨h1, hpc, hregs, rfl⟩) _
      (instr_interp_all_and hstep1 hpres)
  refine .step _ _ hctStep ?_
  rintro st' ⟨hev', hpc', hregs', hleak'⟩
  refine .done _ ⟨hpc', fun hnt0 => by rw [hregs' .t0 hnt0.symm, ht0], hev', ps', Δ, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, PubSteps.singleEvent hh hpub, hleak'⟩
  exact ⟨hh, by rw [hregs' .sp hsp.symm, hspAg], by rw [hregs' .ra hra.symm, hraAg],
    fun v hv => by rw [hregs' .t3 ht3.symm, ht3Ag v hv]⟩

private theorem subHost_stepCT_lbu_off [Host]
    {pFull : Program} {k0 i0 : Nat} (hk0 : WP.IsInfixAt pFull Host.prog k0)
    (hnoLbl : Kraken.Program.labels pFull = [])
    {off : Int64} (hoff : off ≠ 0) {a32 : BitVec 32}
    (hpi : pFull[i0]? = some (.instr ⟨.LBU .t2 { base := .t0, offset := .int64 off }⟩))
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    {Q : MachineData 32 → Prop}
    (hk : ps.k = k0 + i0) (hag : PubStateAgrees ps s)
    (ht0 : s.regs.get .t0 = a32) (hheap : ps.heapAddr = some a32)
    (hev : Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
      (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Q st.data) ∨ False)
      ⟨s, Host.addrOf (k0 + i0)⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + i0 + 1) ∧
        st.ms.data.regs.get .t0 = a32 ∧
        Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
          (fun st' => (st'.pc = Host.addrOf (k0 + pFull.length) ∧ Q st'.data) ∨ False) st.ms ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + i0 + 1 ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          ps'.heapAddr = some a32 ∧
          PubSteps ps [] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf (k0 + i0)⟩, tr⟩ := by
  have hi0 : i0 < pFull.length := (List.getElem?_eq_some_iff.mp hpi).1
  have hdHost : Host.prog[k0 + i0]? =
      some (.instr ⟨.LBU .t2 { base := .t0, offset := .int64 off }⟩) := by
    have h := (WP.isInfixAt_iff_getElem?.mp hk0) i0 hi0
    rw [List.getElem?_eq_getElem hi0] at hpi
    injection hpi with heq
    rwa [heq] at h
  have hstep1 := subHost_inv_step1 hk0 hnoLbl hi0 hpi
    (by simp [Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]) hev
  obtain ⟨hh, hspAg, hraAg, ht3Ag⟩ := hag
  let ps' := { ps with k := k0 + i0 + 1 }
  let Δ : Kraken.RISCV.CT.LeakTrace 32 :=
    [.execPc (Host.addrOf (k0 + i0)), .load (a32 + off.toBitVec.setWidth 32) .W8]
  have hpub : pubStepSilent ps = some (ps', Δ) := by
    rcases ps with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
    dsimp only [ps', Δ] at hh hk hheap ⊢; subst hh; subst hk; subst hheap
    unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]
    dsimp only [Reg.t0]; rw [beq_false_of_ne hoff]; rfl
  have hctStep : stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf (k0 + i0)⟩, tr⟩
      (fun st' =>
        Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
          (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Q st.data) ∨ False) st'.ms ∧
        st'.ms.pc = Host.addrOf (k0 + i0 + 1) ∧
        (∀ r, r ≠ .t2 → st'.ms.data.regs.get r = s.regs.get r) ∧
        st'.leak = tr ++ Δ) := by
    rw [Host.stepCT_iff_interp_zkt hdHost]
    rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
    have hileak : @Instr.leakEvents Host.exe.labels .rv32im .zkt
        ⟨.LBU .t2 { base := .t0, offset := .int64 off }⟩
        ⟨Host.addrOf (k0 + i0), Host.addrOf (k0 + i0 + 1)⟩ s = Δ := by
      simp [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
        ConstExpr.interp!, ht0, Δ]
    rw [hileak]
    have hpres := load_all_preserves_regs hstep1
    exact effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ⟨h1, hpc, hregs, rfl⟩) _
      (instr_interp_all_and hstep1 hpres)
  refine .step _ _ hctStep ?_
  rintro st' ⟨hev', hpc', hregs', hleak'⟩
  refine .done _ ⟨hpc', by rw [hregs' .t0 (by decide), ht0], hev', ps', Δ, ?_,
    rfl, rfl, rfl, rfl, rfl, hheap, PubSteps.singleSilent hh hpub, hleak'⟩
  exact ⟨hh, by rw [hregs' .sp (by decide), hspAg], by rw [hregs' .ra (by decide), hraAg],
    fun v hv => by rw [hregs' .t3 (by decide), ht3Ag v hv]⟩

private theorem subHost_stepCT_zkt_preserve_t0 [Host]
    {pFull : Program} {k0 i0 : Nat} (hk0 : WP.IsInfixAt pFull Host.prog k0)
    (hnoLbl : Kraken.Program.labels pFull = [])
    {op : Operation} {a32 : BitVec 32}
    (hpi : pFull[i0]? = some (.instr ⟨op⟩))
    (hop : (∃ sh, sh < 32 ∧ op = .SLLI .t2 .t2 sh) ∨ op = .OR .t1 .t1 .t2 ∨ op = .OR .t0 .t1 .t2)
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    {Q : MachineData 32 → Prop}
    (hk : ps.k = k0 + i0) (hag : PubStateAgrees ps s)
    (ht0 : s.regs.get .t0 = a32)
    (hev : Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
      (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Q st.data) ∨ False)
      ⟨s, Host.addrOf (k0 + i0)⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + i0 + 1) ∧
        (op ≠ .OR .t0 .t1 .t2 → st.ms.data.regs.get .t0 = a32) ∧
        Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
          (fun st' => (st'.pc = Host.addrOf (k0 + pFull.length) ∧ Q st'.data) ∨ False) st.ms ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + i0 + 1 ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          ps'.heapAddr = ps.heapAddr ∧
          PubSteps ps [] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf (k0 + i0)⟩, tr⟩ := by
  have hi0 : i0 < pFull.length := (List.getElem?_eq_some_iff.mp hpi).1
  have hused : op.usedLabels = [] := by
    rcases hop with ⟨_, _, rfl⟩ | rfl | rfl <;> rfl
  have hdHost : Host.prog[k0 + i0]? = some (.instr ⟨op⟩) := by
    have h := (WP.isInfixAt_iff_getElem?.mp hk0) i0 hi0
    rw [List.getElem?_eq_getElem hi0] at hpi
    injection hpi with heq
    rwa [heq] at h
  have hstep1 := subHost_inv_step1 hk0 hnoLbl hi0 hpi hused hev
  obtain ⟨hh, hspAg, hraAg, ht3Ag⟩ := hag
  let ps' := { ps with k := k0 + i0 + 1 }
  let Δ : Kraken.RISCV.CT.LeakTrace 32 := [.execPc (Host.addrOf (k0 + i0))]
  have hpub : pubStepSilent ps = some (ps', Δ) := by
    rcases ps with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
    dsimp only [ps', Δ] at hh hk ⊢; subst hh; subst hk
    unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]
    rcases hop with ⟨_, _, rfl⟩ | rfl | rfl <;> rfl
  have hctStep : stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf (k0 + i0)⟩, tr⟩
      (fun st' =>
        Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hnoLbl)))
          (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Q st.data) ∨ False) st'.ms ∧
        st'.ms.pc = Host.addrOf (k0 + i0 + 1) ∧
        (op ≠ .OR .t0 .t1 .t2 → st'.ms.data.regs.get .t0 = a32) ∧
        PubStateAgrees ps' st'.ms.data ∧
        st'.leak = tr ++ Δ) := by
    rw [Host.stepCT_iff_interp_zkt hdHost]
    rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
    rcases hop with ⟨sh, hsh, rfl⟩ | rfl | rfl
    · dsimp only [Directive.interp, Instr.interp, Operation.interp, Config.bits, Xlen.bits,
        Instr.leakEvents, Operation.leakEvents, Operation.ctClass] at hstep1 ⊢
      simp only [hsh, MachineData.setReg, Kraken.Effects.All] at hstep1 ⊢
      refine ⟨hstep1, rfl, fun _ => by rw [RegFile.get_set_of_ne _ (by decide), ht0],
        ⟨hh, by rw [RegFile.get_set_of_ne _ (by decide), hspAg],
             by rw [RegFile.get_set_of_ne _ (by decide), hraAg],
             fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag v hv]⟩, rfl⟩
    · dsimp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg,
        Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents, Operation.ctClass] at hstep1 ⊢
      refine ⟨hstep1, rfl, fun _ => by rw [RegFile.get_set_of_ne _ (by decide), ht0],
        ⟨hh, by rw [RegFile.get_set_of_ne _ (by decide), hspAg],
             by rw [RegFile.get_set_of_ne _ (by decide), hraAg],
             fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag v hv]⟩, rfl⟩
    · dsimp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg,
        Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents, Operation.ctClass] at hstep1 ⊢
      refine ⟨hstep1, rfl, fun h => absurd rfl h,
        ⟨hh, by rw [RegFile.get_set_of_ne _ (by decide), hspAg],
             by rw [RegFile.get_set_of_ne _ (by decide), hraAg],
             fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag v hv]⟩, rfl⟩
  refine .step _ _ hctStep ?_
  rintro st' ⟨hev', hpc', ht0', hag', hleak'⟩
  exact .done _ ⟨hpc', ht0', hev', ps', Δ, hag', rfl, rfl, rfl, rfl, rfl, rfl,
    PubSteps.singleSilent hh hpub, hleak'⟩

private theorem addr64_to_t0 {w : BitVec 32} {addr64 : BitVec 64}
    (h : Rv32ValHolds w i64 addr64) : w = addr64.setWidth 32 := by
  simp only [Rv32ValHolds] at h
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hlt : w.toNat < 2 ^ 32 := w.isLt
  rw [Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt]

/-- **Constant-Time Soundness for `emitLoadHeap` (`emitLoadHeap_ct`):**
covers `.bool`, `i8`, `i16`, and `i32`, consuming `[.load t addr64]` and leaking only the
byte-load addresses `addr64.setWidth 32 + 0..bytes-1` plus stack-slot addresses. -/
theorem emitLoadHeap_ct [Host] (t : Ty) (addrArg : Arg K i64) (dstSlot : Nat)
    (slotOf : Nat → Nat) {prog : List Directive}
    (hemit : emitLoadHeap t addrArg dstSlot slotOf = some prog)
    {k0 : Nat} {s : MachineData 32} {slots : List (BitVec 32)}
    {m32 : Mem 32} {m64 : Mem 64} {R : Mem 32 → Prop}
    {addr64 : BitVec 64} {v : Val t} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    {Q : MachineData 32 → Prop}
    (hsp4 : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32 ⋆ R)
    (hemb : MemEmb m32 m64)
    (harg : ArgHolds slots slotOf addrArg addr64)
    (hload : loadVal m64 t addr64 = some v)
    (hdst : dstSlot < slots.length)
    (hQ : ∀ r' dmem' w, ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dstSlot w) ⋆ Eq m32 ⋆ R) →
      Rv32ValHolds w t v →
      Q { regs := r', dmem := dmem' })
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hk : ps.k = k0) (hag : PubStateAgrees ps s) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + prog.length) ∧
        Q st.ms.data ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + prog.length ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          PubSteps ps [.load t addr64] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
  have hstraight := isStraightRv32im_emitLoadHeap hemit
  have hallInstr := all_instr_of_isStraightRv32im hstraight
  have hwpFull : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h prog Q (fun _ _ => False) s := by
    intro h
    exact @emitLoadHeap_wp h Q (fun _ _ => False) s t addrArg dstSlot slotOf prog
      hemit slots m32 m64 R addr64 v hsp4 hmem hemb harg hload hdst hQ
  clear hload hQ v
  have hmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R) := by
    rwa [← sep_assoc]
  have hsubInf : WP.IsInfixAt prog prog 0 := ⟨[], by simp⟩
  have hevSub0 := @hwpFull (subHost prog k0 hk0 hstraight.2.1) 0 hsubInf
  have haddr0 : @Host.addrOf (subHost prog k0 hk0 hstraight.2.1) 0 = Host.addrOf k0 := by
    simpa using subHost_addrOf hk0 hstraight.2.1 (Nat.zero_le _)
  have haddrEnd : @Host.addrOf (subHost prog k0 hk0 hstraight.2.1) prog.length =
      Host.addrOf (k0 + prog.length) :=
    subHost_addrOf hk0 hstraight.2.1 (Nat.le_refl _)
  rw [haddr0, Nat.zero_add, haddrEnd] at hevSub0
  -- Helper finishing `emitStoreSlot .t0 dstSlot` at the tail of `prog`
  have finishStore : ∀ (cPre : Program) (hpEq : prog = cPre ++ emitStoreSlot .t0 dstSlot)
      (s₁ : MachineData 32) (ps₁ : PubState) (Δ₁ : Kraken.RISCV.CT.LeakTrace 32),
      ps₁.k = k0 + cPre.length → PubStateAgrees ps₁ s₁ →
      ps₁.sp = ps.sp → ps₁.raReg = ps.raReg →
      ps₁.raStack = ps.raStack → ps₁.retIdxStack = ps.retIdxStack →
      PubSteps ps [.load t addr64] Δ₁ ps₁ →
      Eventually (step1 .rv32im (@Host.exe (subHost prog k0 hk0 hstraight.2.1)))
        (fun st => (st.pc = Host.addrOf (k0 + prog.length) ∧ Q st.data) ∨ False)
        ⟨s₁, Host.addrOf (k0 + cPre.length)⟩ →
      Eventually (stepCT .rv32im .zkt Host.exe)
        (fun st => st.ms.pc = Host.addrOf (k0 + prog.length) ∧
          Q st.ms.data ∧
          ∃ ps' Δ,
            PubStateAgrees ps' st.ms.data ∧
            ps'.k = k0 + prog.length ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
            ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
            PubSteps ps [.load t addr64] Δ ps' ∧ st.leak = tr ++ Δ)
        ⟨⟨s₁, Host.addrOf (k0 + cPre.length)⟩, tr ++ Δ₁⟩ := by
    intro cPre hpEq s₁ ps₁ Δ₁ hk₁ hag₁ hsp₁ hra₁ hras₁ hret₁ hsteps₁ hev₁
    obtain ⟨b', hstPlain⟩ := pubPlainSeq_emitStoreSlot .t0 dstSlot false (by decide)
    have hstInf : WP.IsInfixAt (emitStoreSlot .t0 dstSlot) prog cPre.length := by
      refine ⟨[], ?_⟩; rw [hpEq, List.drop_left]; simp
    have hlock := stepCT_lockstep_subHost_pubPlainSeq (tr := tr ++ Δ₁)
      hk0 hstraight.2.1 hstraight.2.2
      hstPlain hstInf hk₁ hag₁ (fun h => by cases h) hev₁
    refine eventually_weaken _ _ _ _ ?_ hlock
    rintro st ⟨hpc', hev', ps', Δ', hag', hk', hsp', hra', hras', hret', _, hsteps', hleak'⟩
    have hlen : k0 + cPre.length + (emitStoreSlot .t0 dstSlot).length = k0 + prog.length := by
      rw [hpEq, List.length_append, Nat.add_assoc]
    rw [hlen] at hpc' hk'
    have hq : Q st.ms.data := subHost_extract_post (Q := Q) (s := st.ms.data)
      hk0 hstraight.2.1 hallInstr
      (by rcases st with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc' hev' ⊢; subst hpc'; exact hev')
    exact ⟨hpc', hq, ps', Δ₁ ++ Δ', hag', hk', hsp'.trans hsp₁, hra'.trans hra₁,
      hras'.trans hras₁, hret'.trans hret₁,
      by simpa using hsteps₁.trans hsteps', by simpa [List.append_assoc] using hleak'⟩
  -- Helper running `cAddr` prefix and returning `t0 = addr64.setWidth 32`
  have runAddr : ∀ (cAddr cRest : Program) (hcA : emitLoadArg .t0 i64 addrArg slotOf = some cAddr)
      (hpEq : prog = cAddr ++ cRest),
      Eventually (stepCT .rv32im .zkt Host.exe)
        (fun st => st.ms.pc = Host.addrOf (k0 + cAddr.length) ∧
          st.ms.data.regs.get .t0 = addr64.setWidth 32 ∧
          Eventually (step1 .rv32im (@Host.exe (subHost prog k0 hk0 hstraight.2.1)))
            (fun st' => (st'.pc = Host.addrOf (k0 + prog.length) ∧ Q st'.data) ∨ False) st.ms ∧
          ∃ ps₁ Δ₁,
            PubStateAgrees ps₁ st.ms.data ∧
            ps₁.k = k0 + cAddr.length ∧ ps₁.sp = ps.sp ∧ ps₁.raReg = ps.raReg ∧
            ps₁.raStack = ps.raStack ∧ ps₁.retIdxStack = ps.retIdxStack ∧
            PubSteps ps [] Δ₁ ps₁ ∧ st.leak = tr ++ Δ₁)
        ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
    intro cAddr cRest hcA hpEq
    obtain ⟨b1, hplainA⟩ := pubPlainSeq_emitLoadArg hcA (by decide) (by decide) (by decide) false
    have hinfA : WP.IsInfixAt cAddr prog 0 := ⟨cRest, by simp [hpEq]⟩
    have hwpA : ∀ [h : Kraken.RISCV.Host],
        @Program.wp .rv32im h cAddr (fun s₁ => s₁.regs.get .t0 = addr64.setWidth 32)
          (fun _ _ => False) s := by
      intro h
      exact @emitLoadArg_wp h _ _ s .t0 (by decide) i64 addrArg slotOf cAddr hcA slots (Eq m32 ⋆ R)
        addr64 hsp4 hmem_slots harg fun _ _ hholds => addr64_to_t0 hholds
    have hlock := stepCT_lockstep_subHost_with_mid (tr := tr) hk0 hstraight.2.1 hstraight.2.2
      hplainA (i0 := 0) hinfA hwpA (by simpa using hk) hag (fun h => by cases h)
      hevSub0
    refine eventually_weaken _ _ _ _ ?_ hlock
    rintro st ⟨hpc, ht0, hev', ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁, _, hsteps₁, hleak₁⟩
    simp only [Nat.add_zero] at hpc hk₁
    exact ⟨hpc, ht0, hev', ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁, hsteps₁, hleak₁⟩
  -- Case split on `t ∈ {.bool, .bits 8, .bits 16, .bits 32}`
  have case1Byte : ∀ (cAddr : Program),
      emitLoadArg .t0 i64 addrArg slotOf = some cAddr →
      prog = cAddr ++ [.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩] ++
        emitStoreSlot .t0 dstSlot →
      Eventually (stepCT .rv32im .zkt Host.exe)
        (fun st => st.ms.pc = Host.addrOf (k0 + prog.length) ∧ Q st.ms.data ∧
          ∃ ps' Δ, PubStateAgrees ps' st.ms.data ∧ ps'.k = k0 + prog.length ∧
            ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧ ps'.raStack = ps.raStack ∧
            ps'.retIdxStack = ps.retIdxStack ∧ PubSteps ps [.load t addr64] Δ ps' ∧
            st.leak = tr ++ Δ)
        ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
    intro cAddr hcA hpEq
    refine eventually_trans _ _ _ _
      (runAddr cAddr _ hcA (by simpa [List.append_assoc] using hpEq)) ?_
    rintro ⟨⟨s₁, pc₁⟩, lk₁⟩ ⟨hpc₁, ht0₁, hev₁, ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁,
      hsteps₁, hleak₁⟩
    dsimp only at hpc₁ ht0₁ hev₁ hleak₁ ⊢; subst hpc₁; subst hleak₁
    have hpi : prog[cAddr.length]? =
        some (.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩) := by rw [hpEq]; simp
    refine eventually_trans _ _ _ _
      (subHost_stepCT_lbu0 (t := t) (tr := tr ++ Δ₁) hk0 hstraight.2.1
        (by decide) (by decide) (by decide) hpi
        hk₁ hag₁ ht0₁ hev₁) ?_
    rintro ⟨⟨s₂, pc₂⟩, lk₂⟩ ⟨hpc₂, _, hev₂, ps₂, Δ₂, hag₂, hk₂, hsp₂, hra₂, hras₂, hret₂, _,
      hsteps₂, hleak₂⟩
    dsimp only at hpc₂ hev₂ hleak₂ ⊢; subst hpc₂; subst hleak₂
    rw [List.append_assoc]
    have hlen :
        (cAddr ++ ([.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩] : Program)).length =
          cAddr.length + 1 := by simp
    have hpcEq : k0 + cAddr.length + 1 =
        k0 +
          (cAddr ++ ([.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩] : Program)).length :=
      by omega
    rw [hpcEq]
    exact finishStore (cAddr ++ ([.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩] : Program))
      hpEq s₂ ps₂ (Δ₁ ++ Δ₂) (by omega) hag₂ (hsp₂.trans hsp₁) (hra₂.trans hra₁)
      (hras₂.trans hras₁) (hret₂.trans hret₁) (by simpa using hsteps₁.trans hsteps₂)
      (by rwa [hpcEq] at hev₂)
  cases t with
  | bool =>
    dsimp only [emitLoadHeap] at hemit
    cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
    | none => simp [hcA] at hemit
    | some cAddr =>
      simp only [hcA, Option.map_some, Option.some.injEq] at hemit
      exact case1Byte cAddr hcA hemit.symm
  | bits n =>
    match n, hemit with
    | 8, hemit =>
      dsimp only [emitLoadHeap] at hemit
      cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
      | none => simp [hcA] at hemit
      | some cAddr =>
        simp only [hcA, Option.map_some, Option.some.injEq] at hemit
        exact case1Byte cAddr hcA hemit.symm
    | 16, hemit =>
      dsimp only [emitLoadHeap] at hemit
      cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
      | none => simp [hcA] at hemit
      | some cAddr =>
        simp only [hcA, Option.map_some, Option.some.injEq] at hemit
        have hpEq := hemit.symm
        let body4 : Program :=
          [ .instr ⟨.LBU .t1 { base := .t0, offset := .int64 0 }⟩,
            .instr ⟨.LBU .t2 { base := .t0, offset := .int64 1 }⟩,
            .instr ⟨.SLLI .t2 .t2 8⟩,
            .instr ⟨.OR .t0 .t1 .t2⟩ ]
        refine eventually_trans _ _ _ _
          (runAddr cAddr _ hcA (by simpa [body4, List.append_assoc] using hpEq)) ?_
        rintro ⟨⟨s₁, pc₁⟩, lk₁⟩ ⟨hpc₁, ht0₁, hev₁, ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁,
          hsteps₁, hleak₁⟩
        dsimp only at hpc₁ ht0₁ hev₁ hleak₁ ⊢; subst hpc₁; subst hleak₁
        have h0 : prog[cAddr.length]? =
            some (.instr ⟨.LBU .t1 { base := .t0, offset := .int64 0 }⟩) := by rw [hpEq]; simp
        have h1 : prog[cAddr.length + 1]? =
            some (.instr ⟨.LBU .t2 { base := .t0, offset := .int64 1 }⟩) := by
          rw [hpEq]; simp
        have h2 : prog[cAddr.length + 2]? = some (.instr ⟨.SLLI .t2 .t2 8⟩) := by
          rw [hpEq]; simp
        have h3 : prog[cAddr.length + 3]? = some (.instr ⟨.OR .t0 .t1 .t2⟩) := by
          rw [hpEq]; simp
        refine eventually_trans _ _ _ _
          (subHost_stepCT_lbu0 (t := .bits 16) (tr := tr ++ Δ₁) hk0 hstraight.2.1
            (by decide) (by decide) (by decide) h0
            hk₁ hag₁ ht0₁ hev₁) ?_
        rintro ⟨⟨s₂, pc₂⟩, lk₂⟩ ⟨hpc₂, ht0₂, hev₂, ps₂, Δ₂, hag₂, hk₂, hsp₂, hra₂, hras₂, hret₂,
          hheap₂, hsteps₂, hleak₂⟩
        dsimp only at hpc₂ ht0₂ hev₂ hleak₂ ⊢; subst hpc₂; subst hleak₂
        refine eventually_trans _ _ _ _
          (subHost_stepCT_lbu_off hk0 hstraight.2.1 (by decide) h1
            (by omega) hag₂ (ht0₂ (by decide)) hheap₂ (by simpa [Nat.add_assoc] using hev₂)) ?_
        rintro ⟨⟨s₃, pc₃⟩, lk₃⟩ ⟨hpc₃, ht0₃, hev₃, ps₃, Δ₃, hag₃, hk₃, hsp₃, hra₃, hras₃, hret₃,
          _, hsteps₃, hleak₃⟩
        dsimp only at hpc₃ ht0₃ hev₃ hleak₃ ⊢; subst hpc₃; subst hleak₃
        refine eventually_trans _ _ _ _
          (subHost_stepCT_zkt_preserve_t0 hk0 hstraight.2.1 h2 (Or.inl ⟨8, by decide, rfl⟩)
            (by omega) hag₃ ht0₃ (by simpa [Nat.add_assoc] using hev₃)) ?_
        rintro ⟨⟨s₄, pc₄⟩, lk₄⟩ ⟨hpc₄, ht0₄, hev₄, ps₄, Δ₄, hag₄, hk₄, hsp₄, hra₄, hras₄, hret₄,
          _, hsteps₄, hleak₄⟩
        dsimp only at hpc₄ ht0₄ hev₄ hleak₄ ⊢; subst hpc₄; subst hleak₄
        refine eventually_trans _ _ _ _
          (subHost_stepCT_zkt_preserve_t0 hk0 hstraight.2.1 h3 (Or.inr (Or.inr rfl))
            (by omega) hag₄ (ht0₄ (by decide)) (by simpa [Nat.add_assoc] using hev₄)) ?_
        rintro ⟨⟨s₅, pc₅⟩, lk₅⟩ ⟨hpc₅, _, hev₅, ps₅, Δ₅, hag₅, hk₅, hsp₅, hra₅, hras₅, hret₅,
          _, hsteps₅, hleak₅⟩
        dsimp only at hpc₅ hev₅ hleak₅ ⊢; subst hpc₅; subst hleak₅
        have hlen : (cAddr ++ body4).length = cAddr.length + 4 := by simp [body4]
        have hpcEq : k0 + (cAddr.length + 3) + 1 = k0 + (cAddr ++ body4).length := by omega
        have htrEq : ((((tr ++ Δ₁) ++ Δ₂) ++ Δ₃) ++ Δ₄) ++ Δ₅ =
            tr ++ (Δ₁ ++ Δ₂ ++ Δ₃ ++ Δ₄ ++ Δ₅) := by simp [List.append_assoc]
        rw [htrEq, hpcEq]
        have hstepsAll :
            PubSteps ps [.load (.bits 16) addr64] (Δ₁ ++ Δ₂ ++ Δ₃ ++ Δ₄ ++ Δ₅) ps₅ := by
          simpa [List.append_assoc] using
            (((hsteps₁.trans hsteps₂).trans hsteps₃).trans hsteps₄).trans hsteps₅
        exact finishStore (cAddr ++ body4) hpEq s₅ ps₅ _ (by omega) hag₅
          (hsp₅.trans (hsp₄.trans (hsp₃.trans (hsp₂.trans hsp₁))))
          (hra₅.trans (hra₄.trans (hra₃.trans (hra₂.trans hra₁))))
          (hras₅.trans (hras₄.trans (hras₃.trans (hras₂.trans hras₁))))
          (hret₅.trans (hret₄.trans (hret₃.trans (hret₂.trans hret₁))))
          hstepsAll (by rwa [hpcEq] at hev₅)
    | 32, hemit =>
      dsimp only [emitLoadHeap] at hemit
      cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
      | none => simp [hcA] at hemit
      | some cAddr =>
        simp only [hcA, Option.map_some, Option.some.injEq] at hemit
        have hpEq := hemit.symm
        let body10 : Program :=
          [ .instr ⟨.LBU .t1 { base := .t0, offset := .int64 0 }⟩,
            .instr ⟨.LBU .t2 { base := .t0, offset := .int64 1 }⟩,
            .instr ⟨.SLLI .t2 .t2 8⟩,
            .instr ⟨.OR .t1 .t1 .t2⟩,
            .instr ⟨.LBU .t2 { base := .t0, offset := .int64 2 }⟩,
            .instr ⟨.SLLI .t2 .t2 16⟩,
            .instr ⟨.OR .t1 .t1 .t2⟩,
            .instr ⟨.LBU .t2 { base := .t0, offset := .int64 3 }⟩,
            .instr ⟨.SLLI .t2 .t2 24⟩,
            .instr ⟨.OR .t0 .t1 .t2⟩ ]
        refine eventually_trans _ _ _ _
          (runAddr cAddr _ hcA (by simpa [body10, List.append_assoc] using hpEq)) ?_
        rintro ⟨⟨s₁, pc₁⟩, lk₁⟩ ⟨hpc₁, ht0₁, hev₁, ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁,
          hsteps₁, hleak₁⟩
        dsimp only at hpc₁ ht0₁ hev₁ hleak₁ ⊢; subst hpc₁; subst hleak₁
        have hgetB : ∀ j (hj : j < 10), prog[cAddr.length + j]? = some (body10[j]'hj) := by
          intro j hj
          have hjL : j < body10.length := hj
          have hpEq' : prog = cAddr ++ (body10 ++ emitStoreSlot .t0 dstSlot) := by
            simpa [body10, List.append_assoc] using hpEq
          rw [hpEq', List.getElem?_append_right (by omega : cAddr.length ≤ cAddr.length + j),
            Nat.add_sub_cancel_left, List.getElem?_append_left hjL,
            List.getElem?_eq_getElem hjL]
        -- Byte 0 (`LBU .t1 (.t0 + 0)`)
        refine eventually_trans _ _ _ _
          (subHost_stepCT_lbu0 (rd := .t1) (t := .bits 32) (tr := tr ++ Δ₁)
            hk0 hstraight.2.1 (by decide) (by decide) (by decide)
            (by rw [show cAddr.length = cAddr.length + 0 by omega]; exact hgetB 0 (by decide))
            hk₁ hag₁ ht0₁ hev₁) ?_
        rintro ⟨⟨s₂, pc₂⟩, lk₂⟩ ⟨hpc₂, ht0₂, hev₂, ps₂, Δ₂, hag₂, hk₂, hsp₂, hra₂, hras₂, hret₂,
          hheap₂, hsteps₂, hleak₂⟩
        dsimp only at hpc₂ ht0₂ hev₂ hleak₂ ⊢; subst hpc₂; subst hleak₂
        -- Helper for a 3-instruction byte step (`LBU .t2`, `SLLI .t2`, `OR .t1`)
        have stepMidByte : ∀ (idx : Nat) (off : Int64) (sh : Nat) (hoff : off ≠ 0) (hsh : sh < 32),
            prog[idx]? = some (.instr ⟨.LBU .t2 { base := .t0, offset := .int64 off }⟩) →
            prog[idx + 1]? = some (.instr ⟨.SLLI .t2 .t2 sh⟩) →
            prog[idx + 2]? = some (.instr ⟨.OR .t1 .t1 .t2⟩) →
            ∀ (sA : MachineData 32) (psA : PubState) (lkA : Kraken.RISCV.CT.LeakTrace 32),
              psA.k = k0 + idx → PubStateAgrees psA sA →
              sA.regs.get .t0 = addr64.setWidth 32 → psA.heapAddr = some (addr64.setWidth 32) →
              Eventually (step1 .rv32im (@Host.exe (subHost prog k0 hk0 hstraight.2.1)))
                (fun st => (st.pc = Host.addrOf (k0 + prog.length) ∧ Q st.data) ∨ False)
                ⟨sA, Host.addrOf (k0 + idx)⟩ →
              Eventually (stepCT .rv32im .zkt Host.exe)
                (fun st => st.ms.pc = Host.addrOf (k0 + (idx + 3)) ∧
                  st.ms.data.regs.get .t0 = addr64.setWidth 32 ∧
                  Eventually (step1 .rv32im (@Host.exe (subHost prog k0 hk0 hstraight.2.1)))
                    (fun st' => (st'.pc = Host.addrOf (k0 + prog.length) ∧ Q st'.data) ∨ False)
                    st.ms ∧
                  ∃ psB ΔB, PubStateAgrees psB st.ms.data ∧
                    psB.k = k0 + (idx + 3) ∧ psB.sp = psA.sp ∧ psB.raReg = psA.raReg ∧
                    psB.raStack = psA.raStack ∧ psB.retIdxStack = psA.retIdxStack ∧
                    psB.heapAddr = some (addr64.setWidth 32) ∧
                    PubSteps psA [] ΔB psB ∧ st.leak = lkA ++ ΔB)
                ⟨⟨sA, Host.addrOf (k0 + idx)⟩, lkA⟩ := by
          intro idx off sh hoff hsh hiA hiB hiC sA psA lkA hkA hagA ht0A hhA hevA
          refine eventually_trans _ _ _ _
            (subHost_stepCT_lbu_off hk0 hstraight.2.1 hoff hiA hkA hagA ht0A hhA hevA) ?_
          rintro ⟨⟨sB, pcB⟩, lkB⟩ ⟨hpcB, ht0B, hevB, psB, ΔB, hagB, hkB, hspB, hraB, hrasB, hretB,
            hhB, hstepsB, hleakB⟩
          dsimp only at hpcB ht0B hevB hleakB ⊢; subst hpcB; subst hleakB
          refine eventually_trans _ _ _ _
            (subHost_stepCT_zkt_preserve_t0 hk0 hstraight.2.1 hiB (Or.inl ⟨sh, hsh, rfl⟩)
              (by omega) hagB ht0B (by simpa [Nat.add_assoc] using hevB)) ?_
          rintro ⟨⟨sC, pcC⟩, lkC⟩ ⟨hpcC, ht0C, hevC, psC, ΔC, hagC, hkC, hspC, hraC, hrasC, hretC,
            hhC, hstepsC, hleakC⟩
          dsimp only at hpcC ht0C hevC hleakC ⊢; subst hpcC; subst hleakC
          refine eventually_trans _ _ _ _
            (subHost_stepCT_zkt_preserve_t0 hk0 hstraight.2.1 hiC (Or.inr (Or.inl rfl))
              (by omega) hagC (ht0C (fun h => Operation.noConfusion h))
              (by simpa [Nat.add_assoc] using hevC)) ?_
          rintro stD ⟨hpcD, ht0D, hevD, psD, ΔD, hagD, hkD, hspD, hraD, hrasD, hretD,
            hhD, hstepsD, hleakD⟩
          exact .done _ ⟨by simpa [Nat.add_assoc] using hpcD, ht0D (by decide), hevD,
            psD, ΔB ++ ΔC ++ ΔD, hagD, by omega,
            hspD.trans (hspC.trans hspB), hraD.trans (hraC.trans hraB),
            hrasD.trans (hrasC.trans hrasB), hretD.trans (hretC.trans hretB),
            hhD.trans (hhC.trans hhB),
            by simpa [List.append_assoc] using (hstepsB.trans hstepsC).trans hstepsD,
            by simpa [List.append_assoc] using hleakD⟩
        -- Byte 1 (`+1`, `<<8`, `OR .t1`)
        refine eventually_trans _ _ _ _
          (stepMidByte (cAddr.length + 1) 1 8 (by decide) (by decide)
            (hgetB 1 (by decide))
            (by
              rw [show cAddr.length + 1 + 1 = cAddr.length + 2 by omega]
              exact hgetB 2 (by decide))
            (by
              rw [show cAddr.length + 1 + 2 = cAddr.length + 3 by omega]
              exact hgetB 3 (by decide))
            s₂ ps₂ ((tr ++ Δ₁) ++ Δ₂) (by omega) hag₂ (ht0₂ (by decide)) hheap₂
            (by simpa [Nat.add_assoc] using hev₂)) ?_
        rintro ⟨⟨s₃, pc₃⟩, lk₃⟩ ⟨hpc₃, ht0₃, hev₃, ps₃, Δ₃, hag₃, hk₃, hsp₃, hra₃, hras₃, hret₃,
          hheap₃, hsteps₃, hleak₃⟩
        dsimp only at hpc₃ ht0₃ hev₃ hleak₃ ⊢; subst hpc₃; subst hleak₃
        -- Byte 2 (`+2`, `<<16`, `OR .t1`)
        refine eventually_trans _ _ _ _
          (stepMidByte (cAddr.length + 4) 2 16 (by decide) (by decide)
            (hgetB 4 (by decide))
            (by
              rw [show cAddr.length + 4 + 1 = cAddr.length + 5 by omega]
              exact hgetB 5 (by decide))
            (by
              rw [show cAddr.length + 4 + 2 = cAddr.length + 6 by omega]
              exact hgetB 6 (by decide))
            s₃ ps₃ _ (by omega) hag₃ ht0₃ hheap₃ (by simpa [Nat.add_assoc] using hev₃)) ?_
        rintro ⟨⟨s₄, pc₄⟩, lk₄⟩ ⟨hpc₄, ht0₄, hev₄, ps₄, Δ₄, hag₄, hk₄, hsp₄, hra₄, hras₄, hret₄,
          hheap₄, hsteps₄, hleak₄⟩
        dsimp only at hpc₄ ht0₄ hev₄ hleak₄ ⊢; subst hpc₄; subst hleak₄
        -- Byte 3 (`+3`, `<<24`, `OR .t0`)
        refine eventually_trans _ _ _ _
          (subHost_stepCT_lbu_off hk0 hstraight.2.1 (by decide)
            (hgetB 7 (by decide))
            (by omega) hag₄ ht0₄ hheap₄ (by simpa [Nat.add_assoc] using hev₄)) ?_
        rintro ⟨⟨s₅, pc₅⟩, lk₅⟩ ⟨hpc₅, ht0₅, hev₅, ps₅, Δ₅, hag₅, hk₅, hsp₅, hra₅, hras₅, hret₅,
          _, hsteps₅, hleak₅⟩
        dsimp only at hpc₅ ht0₅ hev₅ hleak₅ ⊢; subst hpc₅; subst hleak₅
        refine eventually_trans _ _ _ _
          (subHost_stepCT_zkt_preserve_t0 hk0 hstraight.2.1
            (hgetB 8 (by decide)) (Or.inl ⟨24, by decide, rfl⟩)
            (by omega) hag₅ ht0₅ (by simpa [Nat.add_assoc] using hev₅)) ?_
        rintro ⟨⟨s₆, pc₆⟩, lk₆⟩ ⟨hpc₆, ht0₆, hev₆, ps₆, Δ₆, hag₆, hk₆, hsp₆, hra₆, hras₆, hret₆,
          _, hsteps₆, hleak₆⟩
        dsimp only at hpc₆ ht0₆ hev₆ hleak₆ ⊢; subst hpc₆; subst hleak₆
        refine eventually_trans _ _ _ _
          (subHost_stepCT_zkt_preserve_t0 hk0 hstraight.2.1
            (hgetB 9 (by decide)) (Or.inr (Or.inr rfl))
            (by omega) hag₆ (ht0₆ (by decide)) (by simpa [Nat.add_assoc] using hev₆)) ?_
        rintro ⟨⟨s₇, pc₇⟩, lk₇⟩ ⟨hpc₇, _, hev₇, ps₇, Δ₇, hag₇, hk₇, hsp₇, hra₇, hras₇, hret₇,
          _, hsteps₇, hleak₇⟩
        dsimp only at hpc₇ hev₇ hleak₇ ⊢; subst hpc₇; subst hleak₇
        have hlen : (cAddr ++ body10).length = cAddr.length + 10 := by simp [body10]
        have hpcEq : k0 + (cAddr.length + 9) + 1 = k0 + (cAddr ++ body10).length := by omega
        have htrEq : ((((((tr ++ Δ₁) ++ Δ₂) ++ Δ₃) ++ Δ₄) ++ Δ₅) ++ Δ₆) ++ Δ₇ =
            tr ++ (Δ₁ ++ Δ₂ ++ Δ₃ ++ Δ₄ ++ Δ₅ ++ Δ₆ ++ Δ₇) := by simp [List.append_assoc]
        rw [htrEq, hpcEq]
        have hstepsAll : PubSteps ps [.load (.bits 32) addr64]
            (Δ₁ ++ Δ₂ ++ Δ₃ ++ Δ₄ ++ Δ₅ ++ Δ₆ ++ Δ₇) ps₇ := by
          simpa [List.append_assoc] using
            (((((hsteps₁.trans hsteps₂).trans hsteps₃).trans hsteps₄).trans hsteps₅).trans
              hsteps₆).trans hsteps₇
        exact finishStore (cAddr ++ body10) hpEq s₇ ps₇ _ (by omega) hag₇
          (hsp₇.trans (hsp₆.trans (hsp₅.trans (hsp₄.trans (hsp₃.trans (hsp₂.trans hsp₁))))))
          (hra₇.trans (hra₆.trans (hra₅.trans (hra₄.trans (hra₃.trans (hra₂.trans hra₁))))))
          (hras₇.trans (hras₆.trans (hras₅.trans (hras₄.trans (hras₃.trans (hras₂.trans hras₁))))))
          (hret₇.trans (hret₆.trans (hret₅.trans (hret₄.trans (hret₃.trans (hret₂.trans hret₁))))))
          hstepsAll (by rwa [hpcEq] at hev₇)
    | 0, hemit | 1, hemit | 2, hemit | 3, hemit | 4, hemit
    | 5, hemit | 6, hemit | 7, hemit | 9, hemit | 10, hemit
    | 11, hemit | 12, hemit | 13, hemit | 14, hemit | 15, hemit
    | 17, hemit | 18, hemit | 19, hemit | 20, hemit | 21, hemit
    | 22, hemit | 23, hemit | 24, hemit | 25, hemit | 26, hemit
    | 27, hemit | 28, hemit | 29, hemit | 30, hemit | 31, hemit
    | _ + 33, hemit => cases hemit
  | float _ => cases hemit
  | pair _ _ => cases hemit

/-- **Constant-Time Soundness for `emitStoreHeap` (`emitStoreHeap_ct`):**
full-word `SW` for `i32`, consuming `[.store i32 addr64]` and leaking ONLY `addr64.setWidth 32`
(never the stored data value `v`). -/
theorem emitStoreHeap_ct [Host] (t : Ty) (valArg : Arg K t) (addrArg : Arg K i64)
    (slotOf : Nat → Nat) {prog : List Directive}
    (hemit : emitStoreHeap t valArg addrArg slotOf = some prog)
    {k0 : Nat} {s : MachineData 32} {slots : List (BitVec 32)}
    {m32 : Mem 32} {m64 : Mem 64} {R : Mem 32 → Prop}
    {addr64 : BitVec 64} {v : Val t} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    {Q : MachineData 32 → Prop}
    (hsp4 : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32 ⋆ R)
    (hemb : MemEmb m32 m64)
    (hval : ArgHolds slots slotOf valArg v)
    (haddr : ArgHolds slots slotOf addrArg addr64)
    (hok : storeOk m64 t addr64)
    (halign : isAligned .W32 (addr64.setWidth 32) = true)
    (hQ : ∀ r' dmem' m32', ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32' ⋆ R) →
      MemEmb m32' (storeMem m64 t addr64 v) →
      Q { regs := r', dmem := dmem' })
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hk : ps.k = k0) (hag : PubStateAgrees ps s) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (fun st => st.ms.pc = Host.addrOf (k0 + prog.length) ∧
        Q st.ms.data ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + prog.length ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          PubSteps ps [.store t addr64] Δ ps' ∧ st.leak = tr ++ Δ)
      ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
  have hstraight := isStraightRv32im_emitStoreHeap hemit
  have hallInstr := all_instr_of_isStraightRv32im hstraight
  have hwpFull : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h prog Q (fun _ _ => False) s := by
    intro h
    exact @emitStoreHeap_wp h Q (fun _ _ => False) s t valArg addrArg slotOf prog
      hemit slots m32 m64 R addr64 v hsp4 hmem hemb hval haddr hok halign hQ
  have hmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R) := by
    rwa [← sep_assoc]
  cases t with
  | bool | float _ | pair _ _ => cases hemit
  | bits n =>
    clear hok hQ
    match n, valArg, v, hemit, hval with
    | 32, valArg, v, hemit, hval =>
      dsimp only [emitStoreHeap] at hemit
      cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
      | none => simp [hcA] at hemit
      | some cAddr =>
        cases hcV : emitLoadArg .t1 (.bits 32) valArg slotOf with
        | none => simp [hcA, hcV] at hemit
        | some cVal =>
          simp only [hcA, hcV, Option.some.injEq] at hemit
          subst hemit
          let pPre := cAddr ++ cVal
          let pFull := pPre ++ [.instr ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩]
          have hsubInf : WP.IsInfixAt pFull pFull 0 := ⟨[], by simp⟩
          have hevSub0 := @hwpFull (subHost pFull k0 hk0 hstraight.2.1) 0 hsubInf
          have haddr0 : @Host.addrOf (subHost pFull k0 hk0 hstraight.2.1) 0 = Host.addrOf k0 := by
            simpa using subHost_addrOf hk0 hstraight.2.1 (Nat.zero_le _)
          have haddrEnd : @Host.addrOf (subHost pFull k0 hk0 hstraight.2.1) pFull.length =
              Host.addrOf (k0 + pFull.length) :=
            subHost_addrOf hk0 hstraight.2.1 (Nat.le_refl _)
          rw [haddr0, Nat.zero_add, haddrEnd] at hevSub0
          obtain ⟨b1, hplainA⟩ :=
            pubPlainSeq_emitLoadArg hcA (by decide) (by decide) (by decide) false
          obtain ⟨b2, hplainV⟩ := pubPlainSeq_emitLoadArg hcV (by decide) (by decide) (by decide) b1
          have hpreInf : WP.IsInfixAt pPre pFull 0 :=
            ⟨[.instr ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩], by simp [pFull]⟩
          have hpreWp : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h pPre (fun s₂ => s₂.regs.get .t0 = addr64.setWidth 32)
                (fun _ _ => False) s := by
            intro h
            apply Program.wp_append
            apply emitLoadArg_wp .t0 (by decide) i64 addrArg slotOf hcA hsp4 hmem_slots haddr
            intro r1 h1 haddr1
            have hsp1 : r1.get .sp = s.regs.get .sp := h1 .sp (by simp)
            apply emitLoadArg_wp .t1 (by decide) (.bits 32) valArg slotOf hcV
              (by rwa [hsp1]) (by rw [hsp1]; exact hmem_slots) hval
            intro r2 h2 _
            rw [h2 .t0 (by simp)]
            exact addr64_to_t0 haddr1
          have hlock := stepCT_lockstep_subHost_with_mid (tr := tr) hk0 hstraight.2.1 hstraight.2.2
            (hplainA.append hplainV) (i0 := 0) hpreInf hpreWp (by simpa using hk) hag
            (fun h => by cases h) hevSub0
          refine eventually_trans _ _ _ _ hlock ?_
          rintro ⟨⟨s₁, pc₁⟩, lk₁⟩ ⟨hpc₁, ht0₁, hev₁, ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁,
            _, hsteps₁, hleak₁⟩
          dsimp only at hpc₁ ht0₁ hev₁ hleak₁ ⊢; subst hpc₁; subst hleak₁
          simp only [Nat.add_zero] at hk₁ hev₁ ⊢
          have hswAt : pFull[pPre.length]? =
              some (.instr ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩) := by simp [pFull]
          have hiLt : pPre.length < pFull.length := (List.getElem?_eq_some_iff.mp hswAt).1
          have hswHost : Host.prog[k0 + pPre.length]? =
              some (.instr ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩) := by
            have h := (WP.isInfixAt_iff_getElem?.mp hk0) pPre.length hiLt
            rw [List.getElem?_eq_getElem hiLt] at hswAt
            injection hswAt with heq
            rwa [heq] at h
          have hstep1 := subHost_inv_step1 hk0 hstraight.2.1 hiLt hswAt
            (by simp [Operation.usedLabels, MemExpr.usedLabels, ConstExpr.usedLabels]) hev₁
          obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
          let a32 := addr64.setWidth 32
          let ps₂ := { ps₁ with k := k0 + pPre.length + 1 }
          let Δ₂ : Kraken.RISCV.CT.LeakTrace 32 :=
            [.execPc (Host.addrOf (k0 + pPre.length)), .store a32 .W32]
          have hpub₂ : pubStepEvent ps₁ (.store (.bits 32) addr64) = some (ps₂, Δ₂) := by
            rcases ps₁ with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
            dsimp only [ps₂, Δ₂] at hh₁ hk₁ ⊢; subst hh₁; subst hk₁
            unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hswHost]
            have h0eq : ((0 : Int64) == 0) = true := rfl
            dsimp only [Reg.t1, Reg.t0]; rw [h0eq]; rfl
          have hct₂ : stepCT .rv32im .zkt Host.exe
              ⟨⟨s₁, Host.addrOf (k0 + pPre.length)⟩, tr ++ Δ₁⟩
              (fun st' =>
                Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hstraight.2.1)))
                  (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Q st.data) ∨ False) st'.ms ∧
                st'.ms.pc = Host.addrOf (k0 + pPre.length + 1) ∧
                st'.ms.data.regs = s₁.regs ∧
                st'.leak = (tr ++ Δ₁) ++ Δ₂) := by
            rw [Host.stepCT_iff_interp_zkt hswHost]
            rw [Host.step1_iff_interp .rv32im hswHost (host_size_pos_of_instr hswHost)] at hstep1
            have hileak : @Instr.leakEvents Host.exe.labels .rv32im .zkt
                ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩
                ⟨Host.addrOf (k0 + pPre.length), Host.addrOf (k0 + pPre.length + 1)⟩ s₁ = Δ₂ := by
              simp [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
                ConstExpr.interp!, ht0₁, Δ₂, a32]
            rw [hileak]
            have hpres := store_all_preserves_regs hstep1
            exact effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ⟨h1, hpc, hregs, rfl⟩) _
              (instr_interp_all_and hstep1 hpres)
          refine .step _ _ hct₂ ?_
          rintro st₂ ⟨hev₂, hpc₂, hregs₂, hleak₂⟩
          have hlenEq : k0 + pPre.length + 1 = k0 + pFull.length := by
            simp [pFull, List.length_append, Nat.add_assoc]
          rw [hlenEq] at hpc₂
          have hq : Q st₂.ms.data := subHost_extract_post (Q := Q) (s := st₂.ms.data)
            hk0 hstraight.2.1 hallInstr
            (by rcases st₂ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₂ hev₂ ⊢; subst hpc₂; exact hev₂)
          refine .done _ ⟨hpc₂, hq, ps₂, Δ₁ ++ Δ₂, ?_, by dsimp only [ps₂]; rw [hlenEq],
            hsp₁, hra₁, hras₁, hret₁,
            by simpa using hsteps₁.trans (PubSteps.singleEvent hh₁ hpub₂),
            by simpa [List.append_assoc] using hleak₂⟩
          exact ⟨hh₁, by rw [hregs₂, hspAg₁], by rw [hregs₂, hraAg₁],
            fun v hv => by rw [hregs₂, ht3Ag₁ v hv]⟩
    | 0, _, _, hemit, _ | 1, _, _, hemit, _ | 2, _, _, hemit, _
    | 3, _, _, hemit, _ | 4, _, _, hemit, _ | 5, _, _, hemit, _
    | 6, _, _, hemit, _ | 7, _, _, hemit, _ | 8, _, _, hemit, _
    | 9, _, _, hemit, _ | 10, _, _, hemit, _ | 11, _, _, hemit, _
    | 12, _, _, hemit, _ | 13, _, _, hemit, _ | 14, _, _, hemit, _
    | 15, _, _, hemit, _ | 16, _, _, hemit, _ | 17, _, _, hemit, _
    | 18, _, _, hemit, _ | 19, _, _, hemit, _ | 20, _, _, hemit, _
    | 21, _, _, hemit, _ | 22, _, _, hemit, _ | 23, _, _, hemit, _
    | 24, _, _, hemit, _ | 25, _, _, hemit, _ | 26, _, _, hemit, _
    | 27, _, _, hemit, _ | 28, _, _, hemit, _ | 29, _, _, hemit, _
    | 30, _, _, hemit, _ | 31, _, _, hemit, _
    | _ + 33, _, _, hemit, _ => cases hemit

/-! ### Control-Flow Single-Instruction CT Lemmas -/

theorem stepCT_label [Host] {k : Nat} {lbl : Label} {post : MachineStateCT 32 → Prop}
    {s : MachineData 32} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk : Host.prog[k]? = some (.label lbl))
    (hnext : Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf (k + 1)⟩, tr⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ := by
  have hsucc := @addrOf_succ_of_label Host.prog Host.layout k lbl hk
  unfold Host.addrOf Host.exe at hnext ⊢
  rwa [← hsucc]

theorem stepCT_jal_x0 [Host] {k kTgt : Nat} {lbl : Label} {post : MachineStateCT 32 → Prop}
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk : Host.prog[k]? = some (.instr ⟨.JAL .x0 (.label lbl)⟩))
    (hLbl : Host.prog[kTgt]? = some (.label lbl))
    (hpsK : ps.k = k) (hnh : ps.halted = false)
    (hnext :
      PubSteps ps [] [.execPc (Host.addrOf k), .jump] { ps with k := kTgt } →
      Eventually (stepCT .rv32im .zkt Host.exe) post
        ⟨⟨s, Kraken.label! lbl⟩, tr ++ [.execPc (Host.addrOf k), .jump]⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ := by
  have hfind := findLabelIdx_of_getElem? hLbl
  have hpub : pubStepSilent ps =
      some ({ ps with k := kTgt }, [.execPc (Host.addrOf k), .jump]) := by
    rcases ps with ⟨_, _, _, _, _, _, _, _⟩
    dsimp only at hnh hpsK ⊢; subst hnh; subst hpsK
    unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte, Reg.x0]
    rw [hk]; dsimp only [Option.map]; rw [hfind]; rfl
  apply stepCT_of_interp_zkt hk
  rcases s with ⟨regs, dmem⟩
  simpa [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, RegFile.set_x0, Kraken.Effects.All, Instr.leakEvents,
    Operation.leakEvents, Operation.ctClass]
    using hnext (PubSteps.singleSilent hnh hpub)

theorem stepCT_jal_ra [Host] {k kTgt : Nat} {g : Label} {post : MachineStateCT 32 → Prop}
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk : Host.prog[k]? = some (.instr ⟨.JAL .ra (.label g)⟩))
    (hLbl : Host.prog[kTgt]? = some (.label g))
    (hpsK : ps.k = k) (hnh : ps.halted = false)
    (hnext :
      let link := (Host.addrOf (k + 1)).toBitVec.setWidth 32
      let ps' := { ps with k := kTgt, raReg := link, retIdxStack := (k + 1) :: ps.retIdxStack }
      PubSteps ps [.call g] [.execPc (Host.addrOf k), .jump] ps' →
      Eventually (stepCT .rv32im .zkt Host.exe) post
        ⟨⟨{ s with regs := s.regs.set .ra link }, Kraken.label! g⟩,
         tr ++ [.execPc (Host.addrOf k), .jump]⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ := by
  have hfind := findLabelIdx_of_getElem? hLbl
  let link := (Host.addrOf (k + 1)).toBitVec.setWidth 32
  let ps' := { ps with k := kTgt, raReg := link, retIdxStack := (k + 1) :: ps.retIdxStack }
  have hpub : pubStepEvent ps (.call g) = some (ps', [.execPc (Host.addrOf k), .jump]) := by
    rcases ps with ⟨_, _, _, _, _, _, _, _⟩
    dsimp only [ps', link] at hnh hpsK ⊢; subst hnh; subst hpsK
    unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte, Reg.ra]; rw [hk]
    simp only [beq_self_eq_true, ↓reduceIte, Option.map, hfind]; rfl
  apply stepCT_of_interp_zkt hk
  simpa [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents,
    Operation.ctClass, link]
    using hnext (PubSteps.singleEvent hnh hpub)

theorem stepCT_bne_t0_x0 [Host] {k kTgt : Nat} {lbl : Label} {b : Bool}
    {post : MachineStateCT 32 → Prop}
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk : Host.prog[k]? = some (.instr ⟨.BNE .t0 .x0 (.label lbl)⟩))
    (hLbl : Host.prog[kTgt]? = some (.label lbl))
    (ht0 : s.regs.get .t0 = BitVec.ofNat 32 b.toNat)
    (hpsK : ps.k = k) (hnh : ps.halted = false)
    (htrue : b = true →
      PubSteps ps [.branch true] [.execPc (Host.addrOf k), .branch true] { ps with k := kTgt } →
      Eventually (stepCT .rv32im .zkt Host.exe) post
        ⟨⟨s, Kraken.label! lbl⟩, tr ++ [.execPc (Host.addrOf k), .branch true]⟩)
    (hfalse : b = false →
      PubSteps ps [.branch false] [.execPc (Host.addrOf k), .branch false] { ps with k := k + 1 } →
      Eventually (stepCT .rv32im .zkt Host.exe) post
        ⟨⟨s, Host.addrOf (k + 1)⟩, tr ++ [.execPc (Host.addrOf k), .branch false]⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ := by
  have hfind := findLabelIdx_of_getElem? hLbl
  apply stepCT_of_interp_zkt hk
  cases b with
  | true =>
    have hne : (s.regs.get .t0 != s.regs.get .x0) = true := by
      rw [ht0, RegFile.get_x0]; decide
    have hpub : pubStepEvent ps (.branch true) =
        some ({ ps with k := kTgt }, [.execPc (Host.addrOf k), .branch true]) := by
      rcases ps with ⟨_, _, _, _, _, _, _, _⟩
      dsimp only at hnh hpsK ⊢; subst hnh; subst hpsK
      unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte, Reg.t0, Reg.x0]
      rw [hk]; simp only [↓reduceIte, Option.map, hfind]; rfl
    have hileak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ⟨.BNE .t0 .x0 (.label lbl)⟩
        ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s = [.execPc (Host.addrOf k), .branch true] := by
      simp [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, Operation.isTaken, ht0]
    rw [hileak]
    dsimp only [Instr.interp, Operation.interp]
    rw [hne]
    simpa [ConstExpr.evalBranchTarget, ConstExpr.interp!, Kraken.Effects.All]
      using htrue rfl (PubSteps.singleEvent hnh hpub)
  | false =>
    have heq : (s.regs.get .t0 != s.regs.get .x0) = false := by
      rw [ht0, RegFile.get_x0]; decide
    have hpub : pubStepEvent ps (.branch false) =
        some ({ ps with k := k + 1 }, [.execPc (Host.addrOf k), .branch false]) := by
      rcases ps with ⟨_, _, _, _, _, _, _, _⟩
      dsimp only at hnh hpsK ⊢; subst hnh; subst hpsK
      unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte, Reg.t0, Reg.x0]
      rw [hk]; rfl
    have hileak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ⟨.BNE .t0 .x0 (.label lbl)⟩
        ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s = [.execPc (Host.addrOf k), .branch false] := by
      simp [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, Operation.isTaken, ht0]
    rw [hileak]
    dsimp only [Instr.interp, Operation.interp]
    rw [heq]
    simpa [Kraken.Effects.All] using hfalse rfl (PubSteps.singleEvent hnh hpub)

/-- Return `PubState` produced by `JALR .x0 .ra 0` depending on `retIdxStack`. -/
def retNextPubState (ps : PubState) : PubState :=
  match ps.retIdxStack with
  | [] => { ps with halted := true }
  | kRet :: rest => { ps with k := kRet, retIdxStack := rest }

theorem stepCT_jalr_ret [Host] {k : Nat} {ra : BitVec 32} {post : MachineStateCT 32 → Prop}
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk : Host.prog[k]? = some (.instr ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hra : s.regs.get .ra = ra) (hraPs : ps.raReg = ra)
    (hmod4 : ra.toNat % 4 = 0)
    (hpsK : ps.k = k) (hnh : ps.halted = false)
    (hpost :
      PubSteps ps [.retFn] [.execPc (Host.addrOf k), .jalr ra] (retNextPubState ps) →
      post ⟨⟨s, Int64.ofBitVec (ra.zeroExtend 64)⟩, tr ++ [.execPc (Host.addrOf k), .jalr ra]⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ := by
  have hpub : pubStepEvent ps .retFn =
      some (retNextPubState ps, [.execPc (Host.addrOf k), .jalr ra]) := by
    rcases ps with ⟨_, _, _, _, _, prets, _, _⟩
    dsimp only [retNextPubState] at hnh hpsK hraPs ⊢; subst hnh; subst hpsK; subst hraPs
    unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hk]
    have h0eq : ((0 : Int64) == 0) = true := rfl
    dsimp only [Reg.x0, Reg.ra]
    simp only [h0eq, ↓reduceIte]
    cases prets <;> rfl
  apply stepCT_of_interp_zkt hk
  have h0 : (ConstExpr.interp! (.int64 0)
      ⟨Host.addrOf k, Host.addrOf (k + 1)⟩).toBitVec.setWidth 32 = 0#32 := rfl
  have hclr : (s.regs.get .ra + 0#32) &&& ~~~1#32 = ra := by
    rw [hra]; exact ra_clear_lsb_of_mod4 hmod4
  have hbit1 : ra.getLsbD 1 = false := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hdiv : (ra.toNat / 2) % 2 = 0 := by omega
    simp [hdiv]
  have hileak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ⟨.JALR .x0 .ra (.int64 0)⟩
      ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s = [.execPc (Host.addrOf k), .jalr ra] := by
    dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass]
    rw [h0, hclr]
  rw [hileak]
  rcases s with ⟨regs, dmem⟩
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, RegFile.set_x0,
    Kraken.Effects.All] at hclr ⊢
  rw [h0, hclr, hbit1]
  simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  exact Eventually.done _ (hpost (PubSteps.singleEvent hnh hpub))

/-! ## 7. Axiom Hygiene Verification (`<= std3`) -/

/-- info: 'LeanQbe.T.Rv32.PubRun_det' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PubRun_det

/-- info: 'LeanQbe.T.Rv32.emitOp_ct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emitOp_ct

/-- info: 'LeanQbe.T.Rv32.emitLoadHeap_ct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emitLoadHeap_ct

/-- info: 'LeanQbe.T.Rv32.emitStoreHeap_ct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emitStoreHeap_ct

end LeanQbe.T.Rv32

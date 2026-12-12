/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.CtIselBase

/-!
# RV32IM Constant-Time Instruction Selection Proofs (`LeanQbe.T.Rv32.CtIselProof`)

Proves `Kraken.RISCV.CT.stepCT .rv32im .zkt` soundness with `PubSteps` trace tracking for all
non-`PubPlain` RV32IM instruction-selection builders and control-flow instructions using the
generic straight-line lockstep lifting kit (`stepCT_lockstep_subHost_instr`,
`stepCT_of_wp_sandwich`) from `LeanQbe.T.Rv32.CtIselBase`:

1. Frame prologue/epilogue: `emitAddSpImm_sp_ct`, `emitStoreSlot_ra_ct`, `emitLoadSlot_ra_ct`.
2. Complete operation lowering: `emitOp_ct` (all 18 zero-leak ops + `udiv`/`urem`/`sdiv`/`srem`).
3. Heap accesses: `emitLoadHeap_ct` (`.bool`, `i8`, `i16`, `i32`), `emitStoreHeap_ct` (`i32`).
4. Control flow: `stepCT_label`, `stepCT_jal_x0`, `stepCT_jal_ra`, `stepCT_bne_t0_x0`,
   `stepCT_jalr_ret`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.CT
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

public section

/-! ## 6. Non-`PubPlain` Instruction Selection & Control-Flow CT Lemmas -/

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

private theorem bv_off0_rv32 :
    BitVec.setWidth Config.rv32im.bits (Int64.toBitVec 0) = 0#32 := rfl

private theorem host_prog_at_of_sub [Host] {pFull : Program} {k0 i0 : Nat}
    (hk0 : WP.IsInfixAt pFull Host.prog k0) {d : Directive} (hpi : pFull[i0]? = some d) :
    Host.prog[k0 + i0]? = some d := by
  have hi0 : i0 < pFull.length := (List.getElem?_eq_some_iff.mp hpi).1
  have h := (WP.isInfixAt_iff_getElem?.mp hk0) i0 hi0
  rw [List.getElem?_eq_getElem hi0] at hpi
  injection hpi with heq
  rwa [heq] at h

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
  let Qsp : MachineData 32 → Prop := fun s' =>
    s'.dmem = s.dmem ∧ RegsEqOutside [.sp, .t3] s.regs s'.regs ∧
      s'.regs.get .sp = s.regs.get .sp + BitVec.ofInt 32 off
  have hwp : ∀ [h : Kraken.RISCV.Host],
      @Program.wp .rv32im h (emitAddSpImm .sp .sp off) Qsp (fun _ _ => False) s := fun {h} =>
    @emitAddSpImm_wp h _ _ s .sp .sp off (by decide) fun r' hEq hr' =>
      ⟨rfl, hEq, by rw [hr', RegFile.get_set_same _ (by decide)]⟩
  unfold emitAddSpImm at hk0 hwp hstraight ⊢
  by_cases hfit : (decide (-2048 ≤ off) && decide (off ≤ 2047)) = true
  · simp only [hfit, ↓reduceIte] at hk0 hwp hstraight ⊢
    let dlt := (Int64.ofInt off).toBitVec.setWidth 32
    have hsw := stepCT_of_wp_sandwich
      (cPre := []) (cMid := [.instr ⟨.ADDI .sp .sp (.int64 (Int64.ofInt off))⟩]) (cPost := [])
      (P := fun s₁ => s₁ = s) (Q := Qsp)
      (PubRel := fun p p' => p'.sp = p.sp + dlt ∧
        p'.raReg = p.raReg ∧ p'.raStack = p.raStack ∧ p'.retIdxStack = p.retIdxStack)
      (srcEvs := []) (tr := tr) (by rfl) hstraight (.nil false) (.nil false) hk0 hwp
      (fun {h} => @Program.wp_nil .rv32im h _ _ _ rfl) hk hag
      (fun s₁ ps₁ tr₁ hs₁ hk₁ hag₁ hsp₁ hra₁ hras₁ hret₁ _ hev₁ => by
        subst s₁
        let addiOp : Operation := .ADDI .sp .sp (.int64 (Int64.ofInt off))
        have hpi : ([.instr ⟨addiOp⟩] : Program)[0]? = some (.instr ⟨addiOp⟩) := rfl
        have hdHost := host_prog_at_of_sub hk0 hpi
        have hdHost0 : Host.prog[k0]? = some (.instr ⟨addiOp⟩) := by
          rwa [Nat.add_zero] at hdHost
        let ps₂ : PubState := { ps₁ with k := k0 + 0 + 1, sp := ps₁.sp + dlt }
        have hpub : pubStepSilent ps₁ = some (ps₂, [.execPc (Host.addrOf (k0 + 0))]) := by
          rcases ps₁ with ⟨pk, _, _, _, _, _, _, _⟩
          obtain ⟨hh₁, _, _, _⟩ := hag₁
          dsimp only [ps₂, List.length_nil] at hh₁ hk₁ ⊢
          rw [Nat.add_zero] at hk₁; subst hh₁; rw [hk₁]
          unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]
          rw [hdHost0]; rfl
        have hstep := stepCT_lockstep_subHost_instr (s := s) (Q := Qsp)
          (R := fun s' => s'.regs.get .sp = ps.sp + dlt)
          (tr := tr₁) hk0 hstraight.2.1 hpi rfl rfl (PubSteps.singleSilent hag₁.1 hpub) rfl
          (fun hp => by
            dsimp only [Instr.interp, Operation.interp, ConstExpr.interp!, MachineData.setReg,
              Kraken.Effects.All, addiOp]
            obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
            exact ⟨rfl, by rw [RegFile.get_set_same _ (by decide), hspAg₁, hsp₁],
              hh₁, by rw [RegFile.get_set_same _ (by decide), hspAg₁],
              by rw [RegFile.get_set_of_ne _ (by decide), hraAg₁],
              fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag₁ v hv]⟩)
          hev₁
        refine eventually_weaken _ _ _ _ ?_ hstep
        rintro st ⟨hpc, _, hev', hag₂, hk₂, hsteps₂, hleak₂⟩
        exact ⟨hpc, hev', ps₂, _, hag₂, hk₂, ⟨by dsimp [ps₂]; rw [hsp₁], hra₁, hras₁, hret₁⟩,
          hsteps₂, hleak₂⟩)
      (fun ⟨h1, h2, h3, h4⟩ hs hr hrs hrt => ⟨hs.trans h1, hr.trans h2, hrs.trans h3, hrt.trans h4⟩)
    refine eventually_weaken _ _ _ _ ?_ hsw
    rintro st ⟨hpc, ⟨hdmem, hregs, hspEq⟩, ps', Δ, hag', hk', ⟨hspP, hraP, hrasP, hretP⟩, hst, hlk⟩
    have hdltEq : ps.sp + dlt = ps.sp + BitVec.ofInt 32 off := by
      rw [← hspP, ← hag'.2.1, hspEq, hag.2.1]
    exact ⟨hpc, hdmem, hregs, hspEq, ps', Δ, hag', hk', hspP.trans hdltEq, hraP, hrasP, hretP,
      hst, hlk⟩
  · simp only [Bool.eq_false_iff.mpr hfit, Bool.false_eq_true, ↓reduceIte] at hk0 hwp hstraight ⊢
    let cPre := emitLi32 .t3 (BitVec.ofInt 32 off)
    have hsw := stepCT_of_wp_sandwich
      (cPre := cPre) (cMid := [.instr ⟨.ADD .sp .sp .t3⟩]) (cPost := [])
      (P := fun _ => True) (Q := Qsp)
      (PubRel := fun p p' => ∃ v3, p'.sp = p.sp + v3 ∧
        p'.raReg = p.raReg ∧ p'.raStack = p.raStack ∧ p'.retIdxStack = p.retIdxStack)
      (srcEvs := []) (tr := tr) (by simp [cPre]) hstraight
      (pubPlainSeq_emitLi32_t3 (BitVec.ofInt 32 off) false) (.nil false) hk0 hwp
      (fun {h} => by apply emitLi32_wp; trivial)
      hk hag
      (fun s₁ ps₁ tr₁ _ hk₁ hag₁ hsp₁ hra₁ hras₁ hret₁ ht3₁ hev₁ => by
        obtain ⟨v3, hv3⟩ := Option.isSome_iff_exists.mp (ht3₁ rfl)
        have hpi : (cPre ++ [.instr ⟨.ADD .sp .sp .t3⟩])[cPre.length]? =
            some (.instr ⟨.ADD .sp .sp .t3⟩) := by simp
        have hdHost := host_prog_at_of_sub hk0 hpi
        let ps₂ : PubState := { ps₁ with k := k0 + cPre.length + 1, sp := ps₁.sp + v3 }
        have hpub : pubStepSilent ps₁ = some (ps₂, [.execPc (Host.addrOf (k0 + cPre.length))]) := by
          rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩
          obtain ⟨hh₁, _, _, _⟩ := hag₁
          dsimp only [ps₂] at hh₁ hk₁ hv3 ⊢; subst hh₁; subst hk₁; subst hv3
          unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]; rfl
        have hstep := stepCT_lockstep_subHost_instr (s := s₁) (Q := Qsp) (R := fun _ => True)
          (tr := tr₁) hk0 hstraight.2.1 hpi rfl rfl (PubSteps.singleSilent hag₁.1 hpub) rfl
          (fun _ => by
            dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All]
            obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
            exact ⟨rfl, trivial, hh₁,
              by rw [RegFile.get_set_same _ (by decide), hspAg₁, ht3Ag₁ v3 hv3],
              by rw [RegFile.get_set_of_ne _ (by decide), hraAg₁],
              fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag₁ v hv]⟩)
          hev₁
        refine eventually_weaken _ _ _ _ ?_ hstep
        rintro st ⟨hpc, _, hev', hag₂, hk₂, hsteps₂, hleak₂⟩
        exact ⟨hpc, hev', ps₂, _, hag₂, hk₂,
          ⟨v3, by dsimp [ps₂]; rw [hsp₁], hra₁, hras₁, hret₁⟩, hsteps₂, hleak₂⟩)
      (fun ⟨v3, h1, h2, h3, h4⟩ hs hr hrs hrt =>
        ⟨v3, hs.trans h1, hr.trans h2, hrs.trans h3, hrt.trans h4⟩)
    refine eventually_weaken _ _ _ _ ?_ hsw
    rintro st ⟨hpc, ⟨hdmem, hregs, hspEq⟩, ps', Δ, hag', hk', ⟨_, _, hraP, hrasP, hretP⟩, hst, hlk⟩
    have hspP' : ps'.sp = ps.sp + BitVec.ofInt 32 off := by
      rw [← hag'.2.1, hspEq, hag.2.1]
    exact ⟨hpc, hdmem, hregs, hspEq, ps', Δ, hag', hk', hspP', hraP, hrasP, hretP, hst, hlk⟩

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
  let Qsw : MachineData 32 → Prop := fun s' =>
    RegsEqOutside [.t3] s.regs s'.regs ∧
      (s'.dmem =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get .ra)) ⋆ R)
  have hwp : ∀ [h : Kraken.RISCV.Host],
      @Program.wp .rv32im h (emitStoreSlot .ra slotIdx) Qsw (fun _ _ => False) s := fun {h} =>
    @emitStoreSlot_wp h _ _ s .ra slotIdx (by decide) slots R hsp4 hmem hi
      fun _ _ hEq hm' => ⟨hEq, hm'⟩
  unfold emitStoreSlot at hk0 hwp hstraight ⊢
  dsimp only at hk0 hwp hstraight ⊢
  by_cases hfit : 4 * slotIdx < 2048
  · simp only [hfit, ↓reduceIte] at hk0 hwp hstraight ⊢
    have hsw := stepCT_of_wp_sandwich
      (cPre := [])
      (cMid := [.instr ⟨.SW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }⟩])
      (cPost := []) (P := fun s₁ => s₁ = s) (Q := Qsw)
      (PubRel := fun p p' => p'.sp = p.sp ∧ p'.raReg = p.raReg ∧
        p'.raStack = p.raReg :: p.raStack ∧ p'.retIdxStack = p.retIdxStack)
      (srcEvs := []) (tr := tr) (by rfl) hstraight (.nil false) (.nil false) hk0 hwp
      (fun {h} => @Program.wp_nil .rv32im h _ _ _ rfl) hk hag
      (fun s₁ ps₁ tr₁ hs₁ hk₁ hag₁ hsp₁ hra₁ hras₁ hret₁ _ hev₁ => by
        subst s₁
        let swOp : Operation :=
          .SW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }
        have hpi : ([.instr ⟨swOp⟩] : Program)[0]? = some (.instr ⟨swOp⟩) := rfl
        have hdHost := host_prog_at_of_sub hk0 hpi
        have hdHost0 : Host.prog[k0]? = some (.instr ⟨swOp⟩) := by
          rwa [Nat.add_zero] at hdHost
        let Δ : Kraken.RISCV.CT.LeakTrace 32 :=
          [.execPc (Host.addrOf (k0 + 0)),
           .store (ps₁.sp + (Int64.ofNat (4 * slotIdx)).toBitVec.setWidth 32) .W32]
        let ps₂ : PubState := { ps₁ with k := k0 + 0 + 1, raStack := ps₁.raReg :: ps₁.raStack }
        have hpub : pubStepSilent ps₁ = some (ps₂, Δ) := by
          rcases ps₁ with ⟨pk, _, _, _, _, _, _, _⟩
          obtain ⟨hh₁, _, _, _⟩ := hag₁
          dsimp only [ps₂, Δ, List.length_nil] at hh₁ hk₁ ⊢
          rw [Nat.add_zero] at hk₁; subst hh₁; rw [hk₁]
          unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]
          rw [hdHost0]; rfl
        have hstep := stepCT_lockstep_subHost_instr (s := s) (Q := Qsw) (R := fun _ => True)
          (tr := tr₁) hk0 hstraight.2.1 hpi rfl rfl (PubSteps.singleSilent hag₁.1 hpub)
          (by dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
                ConstExpr.interp!, Δ, swOp]; rw [hag₁.2.1])
          (fun hs1 => by
            have hpr := store_all_preserves_regs hs1
            obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
            exact effects_all_mono (fun ms' ⟨hpc, hregs⟩ =>
              ⟨hpc, trivial, hh₁, by rw [hregs, hspAg₁], by rw [hregs, hraAg₁],
                fun v hv => by rw [hregs, ht3Ag₁ v hv]⟩) _ hpr)
          hev₁
        refine eventually_weaken _ _ _ _ ?_ hstep
        rintro st ⟨hpc, _, hev', hag₂, hk₂, hsteps₂, hleak₂⟩
        exact ⟨hpc, hev', ps₂, Δ, hag₂, hk₂,
          ⟨hsp₁, hra₁, by dsimp [ps₂]; rw [hra₁, hras₁], hret₁⟩, hsteps₂, hleak₂⟩)
      (fun ⟨h1, h2, h3, h4⟩ hs hr hrs hrt => ⟨hs.trans h1, hr.trans h2, hrs.trans h3, hrt.trans h4⟩)
    refine eventually_weaken _ _ _ _ ?_ hsw
    rintro st ⟨hpc, ⟨h1, h2⟩, ps', Δ, hag', hk', ⟨hsp', hra', hras', hret'⟩, hst, hlk⟩
    exact ⟨hpc, h1, h2, ps', Δ, hag', hk', hsp', hra', hras', hret', hst, hlk⟩
  · simp only [hfit, ↓reduceIte] at hk0 hwp hstraight ⊢
    let cPre := emitLi32 .t3 (BitVec.ofNat 32 (4 * slotIdx)) ++ [.instr ⟨.ADD .t3 .sp .t3⟩]
    have hsw := stepCT_of_wp_sandwich
      (cPre := cPre) (cMid := [.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩]) (cPost := [])
      (P := fun _ => True) (Q := Qsw)
      (PubRel := fun p p' => p'.sp = p.sp ∧ p'.raReg = p.raReg ∧
        p'.raStack = p.raReg :: p.raStack ∧ p'.retIdxStack = p.retIdxStack)
      (srcEvs := []) (tr := tr) (by simp [cPre, List.append_assoc]) hstraight
      ((pubPlainSeq_emitLi32_t3 _ false).append (.cons .addT3SpT3 (.nil true))) (.nil false)
      hk0 hwp
      (fun {h} => by
        apply Program.wp_append
        apply emitLi32_wp
        apply wp_add
        trivial)
      hk hag
      (fun s₁ ps₁ tr₁ _ hk₁ hag₁ hsp₁ hra₁ hras₁ hret₁ ht3₁ hev₁ => by
        obtain ⟨v3, hv3⟩ := Option.isSome_iff_exists.mp (ht3₁ rfl)
        have hpi : (emitLi32 .t3 (BitVec.ofNat 32 (4 * slotIdx)) ++
            [.instr ⟨.ADD .t3 .sp .t3⟩,
             .instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩])[cPre.length]? =
            some (.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩) := by
          have : emitLi32 .t3 (BitVec.ofNat 32 (4 * slotIdx)) ++
              [.instr ⟨.ADD .t3 .sp .t3⟩,
               .instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩] =
              cPre ++ [.instr ⟨.SW .ra { base := .t3, offset := .int64 0 }⟩] := by
            simp [cPre, List.append_assoc]
          rw [this]; simp
        have hdHost := host_prog_at_of_sub hk0 hpi
        let Δ : Kraken.RISCV.CT.LeakTrace 32 :=
          [.execPc (Host.addrOf (k0 + cPre.length)), .store v3 .W32]
        let ps₂ : PubState :=
          { ps₁ with k := k0 + cPre.length + 1, raStack := ps₁.raReg :: ps₁.raStack }
        have hpub : pubStepSilent ps₁ = some (ps₂, Δ) := by
          rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩
          obtain ⟨hh₁, _, _, _⟩ := hag₁
          dsimp only [ps₂, Δ] at hh₁ hk₁ hv3 ⊢; subst hh₁; subst hk₁; subst hv3
          unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]; rfl
        have hstep := stepCT_lockstep_subHost_instr (s := s₁) (Q := Qsw) (R := fun _ => True)
          (tr := tr₁) hk0 hstraight.2.1 hpi rfl rfl (PubSteps.singleSilent hag₁.1 hpub)
          (by dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
                ConstExpr.interp!, Δ]; rw [hag₁.2.2.2 v3 hv3, bv_off0_rv32, BitVec.add_zero])
          (fun hs1 => by
            have hpr := store_all_preserves_regs hs1
            obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
            exact effects_all_mono (fun ms' ⟨hpc, hregs⟩ =>
              ⟨hpc, trivial, hh₁, by rw [hregs, hspAg₁], by rw [hregs, hraAg₁],
                fun v hv => by rw [hregs, ht3Ag₁ v hv]⟩) _ hpr)
          hev₁
        refine eventually_weaken _ _ _ _ ?_ hstep
        rintro st ⟨hpc, _, hev', hag₂, hk₂, hsteps₂, hleak₂⟩
        exact ⟨hpc, hev', ps₂, Δ, hag₂, hk₂,
          ⟨hsp₁, hra₁, by dsimp [ps₂]; rw [hra₁, hras₁], hret₁⟩, hsteps₂, hleak₂⟩)
      (fun ⟨h1, h2, h3, h4⟩ hs hr hrs hrt => ⟨hs.trans h1, hr.trans h2, hrs.trans h3, hrt.trans h4⟩)
    refine eventually_weaken _ _ _ _ ?_ hsw
    rintro st ⟨hpc, ⟨h1, h2⟩, ps', Δ, hag', hk', ⟨hsp', hra', hras', hret'⟩, hst, hlk⟩
    exact ⟨hpc, h1, h2, ps', Δ, hag', hk', hsp', hra', hras', hret', hst, hlk⟩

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
  let Qlw : MachineData 32 → Prop := fun s' =>
    s'.dmem = s.dmem ∧ RegsEqOutside [.ra, .t3] s.regs s'.regs ∧ s'.regs.get .ra = ra
  have hwp : ∀ [h : Kraken.RISCV.Host],
      @Program.wp .rv32im h (emitLoadSlot .ra slotIdx) Qlw (fun _ _ => False) s := fun {h} =>
    @emitLoadSlot_wp h _ _ s .ra slotIdx slots R hsp4 hmem hi fun _ hEq hra' =>
      ⟨rfl, hEq, (hra' (by decide)).trans hraSlot⟩
  unfold emitLoadSlot at hk0 hwp hstraight ⊢
  dsimp only at hk0 hwp hstraight ⊢
  by_cases hfit : 4 * slotIdx < 2048
  · simp only [hfit, ↓reduceIte] at hk0 hwp hstraight ⊢
    let lwOp : Operation :=
      .LW .ra { base := .sp, offset := .int64 (Int64.ofNat (4 * slotIdx)) }
    have hsw := stepCT_of_wp_sandwich
      (cPre := []) (cMid := [.instr ⟨lwOp⟩]) (cPost := [])
      (P := fun s₁ => s₁ = s) (Q := Qlw)
      (PubRel := fun p p' => p'.sp = p.sp ∧ p'.raReg = ra ∧
        p'.raStack = raRest ∧ p'.retIdxStack = p.retIdxStack)
      (srcEvs := []) (tr := tr) (by rfl) hstraight (.nil false) (.nil false) hk0 hwp
      (fun {h} => @Program.wp_nil .rv32im h _ _ _ rfl) hk hag
      (fun s₁ ps₁ tr₁ hs₁ hk₁ hag₁ hsp₁ _ hras₁ hret₁ _ hev₁ => by
        subst s₁
        have hpi : ([.instr ⟨lwOp⟩] : Program)[0]? = some (.instr ⟨lwOp⟩) := rfl
        have hdHost0 : Host.prog[k0]? = some (.instr ⟨lwOp⟩) := by
          have hd := host_prog_at_of_sub hk0 hpi; rwa [Nat.add_zero] at hd
        let Δ : Kraken.RISCV.CT.LeakTrace 32 :=
          [.execPc (Host.addrOf (k0 + 0)),
           .load (ps₁.sp + (Int64.ofNat (4 * slotIdx)).toBitVec.setWidth 32) .W32]
        let ps₂ : PubState := { ps₁ with k := k0 + 0 + 1, raReg := ra, raStack := raRest }
        have hpub : pubStepSilent ps₁ = some (ps₂, Δ) := by
          have hras1' : ps₁.raStack = ra :: raRest := hras₁.trans hras
          rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩
          obtain ⟨hh₁, _, _, _⟩ := hag₁
          dsimp only [ps₂, Δ, List.length_nil] at hh₁ hk₁ hras1' ⊢
          rw [Nat.add_zero] at hk₁; subst hh₁; subst hras1'; rw [hk₁]
          unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost0]; rfl
        have hi0 : 0 < ([.instr ⟨lwOp⟩] : Program).length := Nat.zero_lt_succ 0
        have hstep1 := subHost_inv_step1 (Q := Qlw) hk0 hstraight.2.1 hi0 hpi rfl hev₁
        have hdHost := host_prog_at_of_sub hk0 hpi
        have hctStep : stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf (k0 + 0)⟩, tr₁⟩
            (fun st' =>
              Eventually (step1 .rv32im (@Host.exe (subHost [.instr ⟨lwOp⟩] k0 hk0 hstraight.2.1)))
                (fun st => (st.pc = Host.addrOf (k0 + 1) ∧ Qlw st.data) ∨ False) st'.ms ∧
              st'.ms.pc = Host.addrOf (k0 + 0 + 1) ∧
              (∀ r, r ≠ .ra → st'.ms.data.regs.get r = s.regs.get r) ∧
              st'.leak = tr₁ ++ Δ) := by
          rw [Host.stepCT_iff_interp_zkt hdHost]
          rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
          have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt
              ⟨lwOp⟩ ⟨Host.addrOf (k0 + 0), Host.addrOf (k0 + 0 + 1)⟩ s = Δ := by
            dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
              ConstExpr.interp!, Δ, lwOp]; rw [hag₁.2.1]
          rw [hleak]
          exact effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ⟨h1, hpc, hregs, rfl⟩) _
            (instr_interp_all_and hstep1 (load_all_preserves_regs hstep1))
        refine .step _ _ hctStep ?_
        rintro st' ⟨hevEnd, hpc', hregs', hleak'⟩
        have hpost := subHost_extract_post (Q := Qlw) (s := st'.ms.data) hk0 hstraight.2.1
          (all_instr_of_isStraightRv32im hstraight)
          (by rcases st' with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc' hevEnd ⊢
              rw [Nat.add_zero] at hpc'; subst hpc'; exact hevEnd)
        exact .done _ ⟨hpc', hevEnd, ps₂, Δ,
          ⟨hag₁.1, by rw [hregs' .sp (by decide), hag₁.2.1], hpost.2.2,
            fun v hv => by rw [hregs' .t3 (by decide), hag₁.2.2.2 v hv]⟩,
          rfl, ⟨hsp₁, rfl, rfl, hret₁⟩, PubSteps.singleSilent hag₁.1 hpub, hleak'⟩)
      (fun ⟨h1, h2, h3, h4⟩ hs hr hrs hrt => ⟨hs.trans h1, hr.trans h2, hrs.trans h3, hrt.trans h4⟩)
    refine eventually_weaken _ _ _ _ ?_ hsw
    rintro st ⟨hpc, ⟨h1, h2, h3⟩, ps', Δ, hag', hk', ⟨hsp', hra', hras', hret'⟩, hst, hlk⟩
    exact ⟨hpc, h1, h2, h3, ps', Δ, hag', hk', hsp', hra', hras', hret', hst, hlk⟩
  · simp only [hfit, ↓reduceIte] at hk0 hwp hstraight ⊢
    let cPre := emitLi32 .t3 (BitVec.ofNat 32 (4 * slotIdx)) ++ [.instr ⟨.ADD .t3 .sp .t3⟩]
    have hsw := stepCT_of_wp_sandwich
      (cPre := cPre) (cMid := [.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩]) (cPost := [])
      (P := fun _ => True) (Q := Qlw)
      (PubRel := fun p p' => p'.sp = p.sp ∧ p'.raReg = ra ∧
        p'.raStack = raRest ∧ p'.retIdxStack = p.retIdxStack)
      (srcEvs := []) (tr := tr) (by simp [cPre, List.append_assoc]) hstraight
      ((pubPlainSeq_emitLi32_t3 _ false).append (.cons .addT3SpT3 (.nil true))) (.nil false)
      hk0 hwp
      (fun {h} => by apply Program.wp_append; apply emitLi32_wp; apply wp_add; trivial)
      hk hag
      (fun s₁ ps₁ tr₁ _ hk₁ hag₁ hsp₁ _ hras₁ hret₁ ht3₁ hev₁ => by
        obtain ⟨v3, hv3⟩ := Option.isSome_iff_exists.mp (ht3₁ rfl)
        let pFull : Program := emitLi32 .t3 (BitVec.ofNat 32 (4 * slotIdx)) ++
          [.instr ⟨.ADD .t3 .sp .t3⟩, .instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩]
        have hpi : pFull[cPre.length]? =
            some (.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩) := by
          have : pFull = cPre ++ [.instr ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩] := by
            simp [pFull, cPre, List.append_assoc]
          rw [this]; simp
        have hiLt : cPre.length < pFull.length := (List.getElem?_eq_some_iff.mp hpi).1
        have hdHost := host_prog_at_of_sub hk0 hpi
        have hstep1 := subHost_inv_step1 (Q := Qlw) hk0 hstraight.2.1 hiLt hpi rfl hev₁
        let Δ₂ : Kraken.RISCV.CT.LeakTrace 32 :=
          [.execPc (Host.addrOf (k0 + cPre.length)), .load v3 .W32]
        let ps₂ : PubState := { ps₁ with k := k0 + cPre.length + 1, raReg := ra, raStack := raRest }
        have hpub₂ : pubStepSilent ps₁ = some (ps₂, Δ₂) := by
          have hras1' : ps₁.raStack = ra :: raRest := hras₁.trans hras
          rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩
          obtain ⟨hh₁, _, _, _⟩ := hag₁
          dsimp only [ps₂, Δ₂] at hh₁ hk₁ hv3 hras1' ⊢
          subst hh₁; subst hk₁; subst hv3; subst hras1'
          unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]; rfl
        have hct₂ : stepCT .rv32im .zkt Host.exe
            ⟨⟨s₁, Host.addrOf (k0 + cPre.length)⟩, tr₁⟩
            (fun st' =>
              Eventually (step1 .rv32im (@Host.exe (subHost pFull k0 hk0 hstraight.2.1)))
                (fun st => (st.pc = Host.addrOf (k0 + pFull.length) ∧ Qlw st.data) ∨ False)
                st'.ms ∧
              st'.ms.pc = Host.addrOf (k0 + cPre.length + 1) ∧
              (∀ r, r ≠ .ra → st'.ms.data.regs.get r = s₁.regs.get r) ∧
              st'.leak = tr₁ ++ Δ₂) := by
          rw [Host.stepCT_iff_interp_zkt hdHost]
          rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
          have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt
              ⟨.LW .ra { base := .t3, offset := .int64 0 }⟩
              ⟨Host.addrOf (k0 + cPre.length), Host.addrOf (k0 + cPre.length + 1)⟩ s₁ = Δ₂ := by
            dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
              ConstExpr.interp!, Δ₂]; rw [hag₁.2.2.2 v3 hv3, bv_off0_rv32, BitVec.add_zero]
          rw [hleak]
          exact effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ⟨h1, hpc, hregs, rfl⟩) _
            (instr_interp_all_and hstep1 (load_all_preserves_regs hstep1))
        refine .step _ _ hct₂ ?_
        rintro st₂ ⟨hevEnd, hpc₂, hregs₂, hleak₂⟩
        have hlenEq : k0 + cPre.length + 1 = k0 + pFull.length := by
          simp [pFull, cPre, List.length_append]; omega
        have hpost := subHost_extract_post (Q := Qlw) (s := st₂.ms.data) hk0 hstraight.2.1
          (all_instr_of_isStraightRv32im hstraight)
          (by rcases st₂ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₂ hevEnd ⊢
              rw [hlenEq] at hpc₂; subst hpc₂; exact hevEnd)
        exact .done _ ⟨hpc₂, hevEnd, ps₂, Δ₂,
          ⟨hag₁.1, by rw [hregs₂ .sp (by decide), hag₁.2.1], hpost.2.2,
            fun v hv => by rw [hregs₂ .t3 (by decide), hag₁.2.2.2 v hv]⟩,
          rfl, ⟨hsp₁, rfl, rfl, hret₁⟩, PubSteps.singleSilent hag₁.1 hpub₂, hleak₂⟩)
      (fun ⟨h1, h2, h3, h4⟩ hs hr hrs hrt => ⟨hs.trans h1, hr.trans h2, hrs.trans h3, hrt.trans h4⟩)
    refine eventually_weaken _ _ _ _ ?_ hsw
    rintro st ⟨hpc, ⟨h1, h2, h3⟩, ps', Δ, hag', hk', ⟨hsp', hra', hras', hret'⟩, hst, hlk⟩
    exact ⟨hpc, h1, h2, h3, ps', Δ, hag', hk', hsp', hra', hras', hret', hst, hlk⟩

/-! ### Variable-Latency `DIV`/`REM` & Complete `emitOp_ct` -/

private theorem ite_none_eq_some_cip {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c then x else none) = some y) : c = true ∧ x = some y := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

private theorem ite2_none_eq_some_cip {α : Type} {c1 c2 : Bool} {x y : Option α} {z : α}
    (h : (if c1 then x else if c2 then y else none) = some z) :
    (c1 = true ∧ x = some z) ∨ (c1 = false ∧ c2 = true ∧ y = some z) := by
  cases c1 with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, ite_none_eq_some_cip h⟩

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
          (fun _ _ => False) { s with regs := r2, dmem := s.dmem })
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
      let preAll := c0 ++ c1 ++ preBody
      let postAll := postBody ++ emitStoreSlot .t0 dstSlot
      obtain ⟨b1, hp0⟩ := pubPlainSeq_emitLoadArg hc0 (by decide) (by decide) (by decide) false
      obtain ⟨b2, hp1⟩ := pubPlainSeq_emitLoadArg hc1 (by decide) (by decide) (by decide) b1
      obtain ⟨b3, hstPlain⟩ := pubPlainSeq_emitStoreSlot .t0 dstSlot false (by decide)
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
          rcases hn with rfl | rfl | rfl
          · exact hva1
          · exact hva1
          · have h : r1.get .t0 = va := hva1
            rw [h, BitVec.zeroExtend, BitVec.setWidth_eq]
        have ht1_eq : r2.get .t1 = vb.zeroExtend 32 := by
          rcases hn with rfl | rfl | rfl
          · exact hvb2
          · exact hvb2
          · have h : r2.get .t1 = vb := hvb2
            rw [h, BitVec.zeroExtend, BitVec.setWidth_eq]
        exact hpreWp r2 ht0_eq ht1_eq
      have hsw := stepCT_of_wp_sandwich
        (cPre := preAll) (cMid := [.instr ⟨divOp⟩]) (cPost := postAll)
        (PubRel := fun p p' => p'.sp = p.sp ∧ p'.raReg = p.raReg ∧
          p'.raStack = p.raStack ∧ p'.retIdxStack = p.retIdxStack)
        (srcEvs := [srcEv]) (tr := tr)
        (by simp [preAll, postAll, List.append_assoc]) hstraight
        ((hp0.append hp1).append (hprePlain b2)) ((hpostPlain false).append hstPlain)
        hk0 hwpFull hpreAllWp hk hag
        (fun s₁ ps₁ tr₁ ⟨ht0_1, ht1_1⟩ hk₁ hag₁ hsp₁ hra₁ hras₁ hret₁ _ hev₁ => by
          have hpi : (c0 ++ c1 ++ (preBody ++ [.instr ⟨divOp⟩] ++ postBody) ++
              emitStoreSlot .t0 dstSlot)[preAll.length]? = some (.instr ⟨divOp⟩) := by
            have : c0 ++ c1 ++ (preBody ++ [.instr ⟨divOp⟩] ++ postBody) ++
                emitStoreSlot .t0 dstSlot = preAll ++ (.instr ⟨divOp⟩ :: postAll) := by
              simp [preAll, postAll, List.append_assoc]
            rw [this]; simp
          have hdHost := host_prog_at_of_sub hk0 hpi
          let ps₂ : PubState := { ps₁ with k := k0 + preAll.length + 1 }
          let Δ₂ : Kraken.RISCV.CT.LeakTrace 32 :=
            [.execPc (Host.addrOf (k0 + preAll.length)), .varOp rvK lhs rhs]
          have hpub : pubStepEvent ps₁ srcEv = some (ps₂, Δ₂) := by
            simpa [ps₂, Δ₂, hk₁] using hpubEv ps₁ hag₁.1 (by rwa [hk₁])
          have hused : divOp.usedLabels = [] := by
            rcases hdivOp with rfl | rfl | rfl | rfl <;> rfl
          have hstep := stepCT_lockstep_subHost_instr (R := fun _ => True)
            (tr := tr₁) hk0 hstraight.2.1 hpi hused rfl (PubSteps.singleEvent hag₁.1 hpub)
            (by unfold Instr.leakEvents; rw [hdivLeak _ _ ht0_1 ht1_1])
            (fun _ => by
              obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
              rcases hdivOp with rfl | rfl | rfl | rfl
              all_goals
                dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All]
                exact ⟨rfl, trivial, hh₁,
                  by rw [RegFile.get_set_of_ne _ (by decide), hspAg₁],
                  by rw [RegFile.get_set_of_ne _ (by decide), hraAg₁],
                  fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag₁ v hv]⟩)
            hev₁
          refine eventually_weaken _ _ _ _ ?_ hstep
          rintro st ⟨hpc, _, hev', hag₂, hk₂, hsteps₂, hleak₂⟩
          exact ⟨hpc, hev', ps₂, Δ₂, hag₂, hk₂, ⟨hsp₁, hra₁, hras₁, hret₁⟩, hsteps₂, hleak₂⟩)
        (fun ⟨h1, h2, h3, h4⟩ hs hr hrs hrt =>
          ⟨hs.trans h1, hr.trans h2, hrs.trans h3, hrt.trans h4⟩)
      refine eventually_weaken _ _ _ _ ?_ hsw
      rintro st ⟨hpc, hq, ps', Δ, hag', hk', ⟨hsp', hra', hras', hret'⟩, hst, hlk⟩
      exact ⟨hpc, hq, ps', Δ, hag', hk', hsp', hra', hras', hret', hst, hlk⟩

private theorem w8_16_32_of_isRv32IntWidth {n : Nat} (hw : isRv32IntWidth n = true) :
    n = 8 ∨ n = 16 ∨ n = 32 := by
  simp only [isRv32IntWidth, Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with (rfl | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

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
          Q { s with regs := r', dmem := dmem' }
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
  have hwpFull : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h prog Q (fun _ _ => False) s :=
    fun {h} => @emitOp_wp h Q (fun _ _ => False) s sig rs code args dstSlots slotOf prog
      hemit slots R xs hsp4 hmem hargs hdst hwp
  by_cases hz : code.isZeroLeak .portable = true
  · rw [OpCode.leakEvents_eq_nil_of_isZeroLeak hz xs]
    obtain ⟨b', hplain⟩ := pubPlainSeq_emitOp_of_zeroLeak hemit hz false
    refine eventually_weaken _ _ _ _ ?_
      (stepCT_of_wp_pubPlainSeq (tr := tr) hplain hstraight.2.2 hk0 hwpFull hk hag
        (fun h => by cases h))
    rintro st ⟨hpc, hq, ps', Δ, hag', hk', hsp', hra', hras', hret', _, hsteps', hleak'⟩
    exact ⟨hpc, hq, ps', Δ, hag', hk', hsp', hra', hras', hret', hsteps', hleak'⟩
  · have hsext2_wp : ∀ {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32) (hnLe : n ≤ 32)
        {va vb : BitVec n} (r2 : RegFile 32),
        r2.get .t0 = va.zeroExtend 32 → r2.get .t1 = vb.zeroExtend 32 →
        ∀ [h : Kraken.RISCV.Host],
          @Program.wp .rv32im h (emitSextFrom .t0 n ++ emitSextFrom .t1 n)
            (fun s3 => s3.regs.get .t0 = va.signExtend 32 ∧ s3.regs.get .t1 = vb.signExtend 32)
            (fun _ _ => False) { s with regs := r2, dmem := s.dmem } := by
      intro n hn hnLe va vb r2 ht0 ht1 h
      apply Program.wp_append
      apply emitSextFrom_wp .t0 (by decide) hn
      apply emitSextFrom_wp .t1 (by decide) hn
      refine ⟨?_, ?_⟩
      all_goals
        simp only [RegFile.get_set_same _ (show Reg.t0 ≠ .x0 by decide),
          RegFile.get_set_same _ (show Reg.t1 ≠ .x0 by decide),
          RegFile.get_set_of_ne _ (show Reg.t0 ≠ .t1 by decide),
          RegFile.get_set_of_ne _ (show Reg.t1 ≠ .t0 by decide),
          ht0, ht1, setWidth_zeroExtend_eq hnLe]
    cases dstSlots with
    | nil => cases hemit
    | cons dstSlot rest =>
      cases rest with
      | cons _ _ => cases hemit
      | nil =>
        cases code with
        | udiv n =>
          rcases args with ⟨a, bArg, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
          obtain ⟨hw, hemit⟩ := ite_none_eq_some_cip hemit
          exact div_rem_ct_helper (w8_16_32_of_isRv32IntWidth hw)
            (preBody := []) (postBody := []) (divOp := .DIVU .t0 .t0 .t1)
            (rvK := .divu) (srcEv := .varOp (.udiv n) [⟨n, va⟩, ⟨n, vb⟩])
            (lhs := va.zeroExtend 32) (rhs := vb.zeroExtend 32)
            hemit hstraight (fun b => .nil b) (fun b => .nil b) (Or.inl rfl)
            hsp4 hmem hargs.1 hargs.2.1
            (fun _ ht0 ht1 {h} => @Program.wp_nil .rv32im h _ _ _ ⟨ht0, ht1⟩)
            (fun ps₁ hh₁ hd₁ => by
              rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
              unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
            (fun _ _ ht0 ht1 => by
              dsimp only [Operation.leakEvents, Operation.ctClass, CtProfile.zkt]
              rw [ht0, ht1]; rfl)
            hk0 hwpFull hk hag
        | urem n =>
          rcases args with ⟨a, bArg, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
          obtain ⟨hw, hemit⟩ := ite_none_eq_some_cip hemit
          exact div_rem_ct_helper (w8_16_32_of_isRv32IntWidth hw)
            (preBody := []) (postBody := []) (divOp := .REMU .t0 .t0 .t1)
            (rvK := .remu) (srcEv := .varOp (.urem n) [⟨n, va⟩, ⟨n, vb⟩])
            (lhs := va.zeroExtend 32) (rhs := vb.zeroExtend 32)
            hemit hstraight (fun b => .nil b) (fun b => .nil b) (Or.inr (Or.inl rfl))
            hsp4 hmem hargs.1 hargs.2.1
            (fun _ ht0 ht1 {h} => @Program.wp_nil .rv32im h _ _ _ ⟨ht0, ht1⟩)
            (fun ps₁ hh₁ hd₁ => by
              rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
              unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
            (fun _ _ ht0 ht1 => by
              dsimp only [Operation.leakEvents, Operation.ctClass, CtProfile.zkt]
              rw [ht0, ht1]; rfl)
            hk0 hwpFull hk hag
        | sdiv n =>
          rcases args with ⟨a, bArg, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
          rcases ite2_none_eq_some_cip hemit with ⟨hw, hemit⟩ | ⟨_, hn32, hemit⟩
          · have hn : n = 8 ∨ n = 16 ∨ n = 32 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hw
              exact hw.elim Or.inl (fun h => Or.inr (Or.inl h))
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
              hsp4 hmem hargs.1 hargs.2.1 (hsext2_wp hn hnLe)
              (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
              (fun _ _ ht0 ht1 => by
                dsimp only [Operation.leakEvents, Operation.ctClass, CtProfile.zkt]
                rw [ht0, ht1]; rfl)
              hk0 hwpFull hk hag
          · have h32 := beq_iff_eq.mp hn32; subst h32
            exact div_rem_ct_helper (Or.inr (Or.inr rfl)) (preBody := []) (postBody := [])
              (divOp := .DIV .t0 .t0 .t1) (rvK := .div)
              (srcEv := .varOp (.sdiv 32) [⟨32, va⟩, ⟨32, vb⟩])
              (lhs := va.signExtend 32) (rhs := vb.signExtend 32)
              hemit hstraight (fun b => .nil b) (fun b => .nil b)
              (Or.inr (Or.inr (Or.inl rfl))) hsp4 hmem hargs.1 hargs.2.1
              (fun _ ht0 ht1 {h} => @Program.wp_nil .rv32im h _ _ _
                ⟨by simpa [BitVec.zeroExtend, BitVec.signExtend] using ht0,
                 by simpa [BitVec.zeroExtend, BitVec.signExtend] using ht1⟩)
              (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
              (fun _ _ ht0 ht1 => by
                dsimp only [Operation.leakEvents, Operation.ctClass, CtProfile.zkt]
                rw [ht0, ht1]; rfl)
              hk0 hwpFull hk hag
        | srem n =>
          rcases args with ⟨a, bArg, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩
          rcases ite2_none_eq_some_cip hemit with ⟨hw, hemit⟩ | ⟨_, hn32, hemit⟩
          · have hn : n = 8 ∨ n = 16 ∨ n = 32 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hw
              exact hw.elim Or.inl (fun h => Or.inr (Or.inl h))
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
              hsp4 hmem hargs.1 hargs.2.1 (hsext2_wp hn hnLe)
              (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
              (fun _ _ ht0 ht1 => by
                dsimp only [Operation.leakEvents, Operation.ctClass, CtProfile.zkt]
                rw [ht0, ht1]; rfl)
              hk0 hwpFull hk hag
          · have h32 := beq_iff_eq.mp hn32; subst h32
            exact div_rem_ct_helper (Or.inr (Or.inr rfl)) (preBody := []) (postBody := [])
              (divOp := .REM .t0 .t0 .t1) (rvK := .rem)
              (srcEv := .varOp (.srem 32) [⟨32, va⟩, ⟨32, vb⟩])
              (lhs := va.signExtend 32) (rhs := vb.signExtend 32)
              hemit hstraight (fun b => .nil b) (fun b => .nil b)
              (Or.inr (Or.inr (Or.inr rfl))) hsp4 hmem hargs.1 hargs.2.1
              (fun _ ht0 ht1 {h} => @Program.wp_nil .rv32im h _ _ _
                ⟨by simpa [BitVec.zeroExtend, BitVec.signExtend] using ht0,
                 by simpa [BitVec.zeroExtend, BitVec.signExtend] using ht1⟩)
              (fun ps₁ hh₁ hd₁ => by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hh₁ hd₁ ⊢; subst hh₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd₁]; rfl)
              (fun _ _ ht0 ht1 => by
                dsimp only [Operation.leakEvents, Operation.ctClass, CtProfile.zkt]
                rw [ht0, ht1]; rfl)
              hk0 hwpFull hk hag
        | copy _ | add _ | sub _ | mul _ | neg _ | and _ | or _ | xor _ | not _
        | shl _ | lshr _ | ashr _ | cmp _ _ _ _ | select _ | ofBool _
        | zext _ _ | sext _ _ | trunc _ _ =>
          exact absurd rfl hz
        | _ => cases hemit

/-! ### Heap Load (`emitLoadHeap_ct`) and Heap Store (`emitStoreHeap_ct`) -/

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
  have hdHost := host_prog_at_of_sub hk0 hpi
  let a32 := addr64.setWidth 32
  let ps' := { ps with k := k0 + i0 + 1, heapAddr := some a32 }
  let Δ : Kraken.RISCV.CT.LeakTrace 32 := [.execPc (Host.addrOf (k0 + i0)), .load a32 .W8]
  have hpub : pubStepEvent ps (.load t addr64) = some (ps', Δ) := by
    rcases ps with ⟨_, _, _, _, _, _, _, _⟩
    obtain ⟨hh, _, _, _⟩ := hag
    dsimp only [ps', Δ] at hh hk ⊢; subst hh; subst hk
    unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]; rfl
  have hstep := stepCT_lockstep_subHost_instr
    (R := fun s' => rd ≠ .t0 → s'.regs.get .t0 = a32)
    (tr := tr) hk0 hnoLbl hpi rfl rfl (PubSteps.singleEvent hag.1 hpub)
    (by dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
          ConstExpr.interp!, Δ, a32]; rw [ht0, bv_off0_rv32, BitVec.add_zero])
    (fun hs1 => by
      have hpr := load_all_preserves_regs hs1
      obtain ⟨hh, hspAg, hraAg, ht3Ag⟩ := hag
      exact effects_all_mono (fun ms' ⟨hpc, hregs⟩ =>
        ⟨hpc, fun hnt0 => by rw [hregs .t0 hnt0.symm, ht0],
          hh, by rw [hregs .sp hsp.symm, hspAg], by rw [hregs .ra hra.symm, hraAg],
          fun v hv => by rw [hregs .t3 ht3.symm, ht3Ag v hv]⟩) _ hpr)
    hev
  refine eventually_weaken _ _ _ _ ?_ hstep
  rintro st ⟨hpc, hr, hev', hag', hk', hst, hlk⟩
  exact ⟨hpc, hr, hev', ps', Δ, hag', hk', rfl, rfl, rfl, rfl, rfl, hst, hlk⟩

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
  have hdHost := host_prog_at_of_sub hk0 hpi
  let ps' := { ps with k := k0 + i0 + 1 }
  let Δ : Kraken.RISCV.CT.LeakTrace 32 :=
    [.execPc (Host.addrOf (k0 + i0)), .load (a32 + off.toBitVec.setWidth 32) .W8]
  have hpub : pubStepSilent ps = some (ps', Δ) := by
    rcases ps with ⟨_, _, _, _, _, _, _, _⟩
    obtain ⟨hh, _, _, _⟩ := hag
    dsimp only [ps', Δ] at hh hk hheap ⊢; subst hh; subst hk; subst hheap
    unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]
    dsimp only [Reg.t0]; rw [beq_false_of_ne hoff]; rfl
  have hstep := stepCT_lockstep_subHost_instr
    (R := fun s' => s'.regs.get .t0 = a32)
    (tr := tr) hk0 hnoLbl hpi rfl rfl (PubSteps.singleSilent hag.1 hpub)
    (by dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
          ConstExpr.interp!, Δ]; rw [ht0])
    (fun hs1 => by
      have hpr := load_all_preserves_regs hs1
      obtain ⟨hh, hspAg, hraAg, ht3Ag⟩ := hag
      exact effects_all_mono (fun ms' ⟨hpc, hregs⟩ =>
        ⟨hpc, by rw [hregs .t0 (by decide), ht0],
          hh, by rw [hregs .sp (by decide), hspAg], by rw [hregs .ra (by decide), hraAg],
          fun v hv => by rw [hregs .t3 (by decide), ht3Ag v hv]⟩) _ hpr)
    hev
  refine eventually_weaken _ _ _ _ ?_ hstep
  rintro st ⟨hpc, hr, hev', hag', hk', hst, hlk⟩
  exact ⟨hpc, hr, hev', ps', Δ, hag', hk', rfl, rfl, rfl, rfl, hheap, hst, hlk⟩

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
  have hdHost := host_prog_at_of_sub hk0 hpi
  let ps' := { ps with k := k0 + i0 + 1 }
  let Δ : Kraken.RISCV.CT.LeakTrace 32 := [.execPc (Host.addrOf (k0 + i0))]
  have hpub : pubStepSilent ps = some (ps', Δ) := by
    rcases ps with ⟨_, _, _, _, _, _, _, _⟩
    obtain ⟨hh, _, _, _⟩ := hag
    dsimp only [ps', Δ] at hh hk ⊢; subst hh; subst hk
    unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]
    rcases hop with ⟨_, _, rfl⟩ | rfl | rfl <;> rfl
  have hused : op.usedLabels = [] := by rcases hop with ⟨_, _, rfl⟩ | rfl | rfl <;> rfl
  have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ⟨op⟩
      ⟨Host.addrOf (k0 + i0), Host.addrOf (k0 + i0 + 1)⟩ s = Δ := by
    rcases hop with ⟨_, _, rfl⟩ | rfl | rfl <;> rfl
  have hstep := stepCT_lockstep_subHost_instr
    (R := fun s' => op ≠ .OR .t0 .t1 .t2 → s'.regs.get .t0 = a32)
    (tr := tr) hk0 hnoLbl hpi hused rfl (PubSteps.singleSilent hag.1 hpub) hleak
    (fun _ => by
      obtain ⟨hh, hspAg, hraAg, ht3Ag⟩ := hag
      rcases hop with ⟨sh, hsh, rfl⟩ | rfl | rfl
      · dsimp only [Instr.interp, Operation.interp, Config.bits, Xlen.bits]
        simp only [hsh, MachineData.setReg, Kraken.Effects.All]
        exact ⟨rfl, fun _ => by rw [RegFile.get_set_of_ne _ (by decide), ht0],
          hh, by rw [RegFile.get_set_of_ne _ (by decide), hspAg],
          by rw [RegFile.get_set_of_ne _ (by decide), hraAg],
          fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag v hv]⟩
      · dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All]
        exact ⟨rfl, fun _ => by rw [RegFile.get_set_of_ne _ (by decide), ht0],
          hh, by rw [RegFile.get_set_of_ne _ (by decide), hspAg],
          by rw [RegFile.get_set_of_ne _ (by decide), hraAg],
          fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag v hv]⟩
      · dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All]
        exact ⟨rfl, fun h => absurd rfl h,
          hh, by rw [RegFile.get_set_of_ne _ (by decide), hspAg],
          by rw [RegFile.get_set_of_ne _ (by decide), hraAg],
          fun v hv => by rw [RegFile.get_set_of_ne _ (by decide), ht3Ag v hv]⟩)
    hev
  refine eventually_weaken _ _ _ _ ?_ hstep
  rintro st ⟨hpc, hr, hev', hag', hk', hst, hlk⟩
  exact ⟨hpc, hr, hev', ps', Δ, hag', hk', rfl, rfl, rfl, rfl, rfl, hst, hlk⟩

private theorem addr64_to_t0 {w : BitVec 32} {addr64 : BitVec 64}
    (h : Rv32ValHolds w i64 addr64) : w = addr64.setWidth 32 := by
  have h' : addr64 = w.zeroExtend 64 := h
  rw [h']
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
      Q { s with regs := r', dmem := dmem' })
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
  have hwpFull : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h prog Q (fun _ _ => False) s :=
    fun {h} => @emitLoadHeap_wp h Q (fun _ _ => False) s t addrArg dstSlot slotOf prog
      hemit slots m32 m64 R addr64 v hsp4 hmem hemb harg hload hdst hQ
  clear hload hQ v
  have hmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R) := by
    rwa [← sep_assoc]
  have runLoadSandwich : ∀ (cAddr cMid : Program)
      (hcA : emitLoadArg .t0 i64 addrArg slotOf = some cAddr)
      (hpEq : prog = cAddr ++ cMid ++ emitStoreSlot .t0 dstSlot)
      (hmid : ∀ (s₁ : MachineData 32) (ps₁ : PubState) (tr₁ : Kraken.RISCV.CT.LeakTrace 32),
        s₁.regs.get .t0 = addr64.setWidth 32 →
        ps₁.k = k0 + cAddr.length →
        PubStateAgrees ps₁ s₁ →
        Eventually (step1 .rv32im (@Host.exe (subHost prog k0 hk0 hstraight.2.1)))
          (fun st => (st.pc = Host.addrOf (k0 + prog.length) ∧ Q st.data) ∨ False)
          ⟨s₁, Host.addrOf (k0 + cAddr.length)⟩ →
        Eventually (stepCT .rv32im .zkt Host.exe)
          (fun st => st.ms.pc = Host.addrOf (k0 + cAddr.length + cMid.length) ∧
            Eventually (step1 .rv32im (@Host.exe (subHost prog k0 hk0 hstraight.2.1)))
              (fun st' => (st'.pc = Host.addrOf (k0 + prog.length) ∧ Q st'.data) ∨ False) st.ms ∧
            ∃ ps₂ Δ₂,
              PubStateAgrees ps₂ st.ms.data ∧
              ps₂.k = k0 + cAddr.length + cMid.length ∧
              ps₂.sp = ps₁.sp ∧ ps₂.raReg = ps₁.raReg ∧
              ps₂.raStack = ps₁.raStack ∧ ps₂.retIdxStack = ps₁.retIdxStack ∧
              PubSteps ps₁ [.load t addr64] Δ₂ ps₂ ∧
              st.leak = tr₁ ++ Δ₂)
          ⟨⟨s₁, Host.addrOf (k0 + cAddr.length)⟩, tr₁⟩),
      Eventually (stepCT .rv32im .zkt Host.exe)
        (fun st => st.ms.pc = Host.addrOf (k0 + prog.length) ∧ Q st.ms.data ∧
          ∃ ps' Δ, PubStateAgrees ps' st.ms.data ∧ ps'.k = k0 + prog.length ∧
            ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧ ps'.raStack = ps.raStack ∧
            ps'.retIdxStack = ps.retIdxStack ∧ PubSteps ps [.load t addr64] Δ ps' ∧
            st.leak = tr ++ Δ)
        ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
    intro cAddr cMid hcA hpEq hmid
    obtain ⟨b1, hplainA⟩ := pubPlainSeq_emitLoadArg hcA (by decide) (by decide) (by decide) false
    obtain ⟨b2, hstPlain⟩ := pubPlainSeq_emitStoreSlot .t0 dstSlot false (by decide)
    have hwpA : ∀ [h : Kraken.RISCV.Host],
        @Program.wp .rv32im h cAddr (fun s₁ => s₁.regs.get .t0 = addr64.setWidth 32)
          (fun _ _ => False) s := fun {h} =>
      @emitLoadArg_wp h _ _ s .t0 (by decide) i64 addrArg slotOf cAddr hcA slots (Eq m32 ⋆ R)
        addr64 hsp4 hmem_slots harg fun _ _ hholds => addr64_to_t0 hholds
    have hsw := stepCT_of_wp_sandwich
      (cPre := cAddr) (cMid := cMid) (cPost := emitStoreSlot .t0 dstSlot)
      (PubRel := fun p p' => p'.sp = p.sp ∧ p'.raReg = p.raReg ∧
        p'.raStack = p.raStack ∧ p'.retIdxStack = p.retIdxStack)
      (srcEvs := [.load t addr64]) (tr := tr) hpEq hstraight hplainA hstPlain
      hk0 hwpFull hwpA hk hag
      (fun s₁ ps₁ tr₁ ht0₁ hk₁ hag₁ hsp₁ hra₁ hras₁ hret₁ _ hev₁ => by
        refine eventually_weaken _ _ _ _ ?_ (hmid s₁ ps₁ tr₁ ht0₁ hk₁ hag₁ hev₁)
        rintro st ⟨hpc, hev', ps₂, Δ₂, hag₂, hk₂, hs₂, hr₂, hrs₂, hrt₂, hst₂, hlk₂⟩
        exact ⟨hpc, hev', ps₂, Δ₂, hag₂, hk₂,
          ⟨hs₂.trans hsp₁, hr₂.trans hra₁, hrs₂.trans hras₁, hrt₂.trans hret₁⟩, hst₂, hlk₂⟩)
      (fun ⟨h1, h2, h3, h4⟩ hs hr hrs hrt => ⟨hs.trans h1, hr.trans h2, hrs.trans h3, hrt.trans h4⟩)
    refine eventually_weaken _ _ _ _ ?_ hsw
    rintro st ⟨hpc, hq, ps', Δ, hag', hk', ⟨hsp', hra', hras', hret'⟩, hst, hlk⟩
    exact ⟨hpc, hq, ps', Δ, hag', hk', hsp', hra', hras', hret', hst, hlk⟩
  have case1Byte :
      (emitLoadArg .t0 i64 addrArg slotOf).map
        (fun cAddr => cAddr ++ [.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩] ++
          emitStoreSlot .t0 dstSlot) = some prog →
      Eventually (stepCT .rv32im .zkt Host.exe)
        (fun st => st.ms.pc = Host.addrOf (k0 + prog.length) ∧ Q st.ms.data ∧
          ∃ ps' Δ, PubStateAgrees ps' st.ms.data ∧ ps'.k = k0 + prog.length ∧
            ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧ ps'.raStack = ps.raStack ∧
            ps'.retIdxStack = ps.retIdxStack ∧ PubSteps ps [.load t addr64] Δ ps' ∧
            st.leak = tr ++ Δ)
        ⟨⟨s, Host.addrOf k0⟩, tr⟩ := by
    intro hm
    cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
    | none => simp [hcA] at hm
    | some cAddr =>
      simp only [hcA, Option.map_some, Option.some.injEq] at hm
      exact runLoadSandwich cAddr [.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩] hcA
        hm.symm fun s₁ ps₁ tr₁ ht0₁ hk₁ hag₁ hev₁ => by
          have hpi : prog[cAddr.length]? =
              some (.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩) := by
            rw [← hm]; simp
          refine eventually_weaken _ _ _ _ ?_
            (subHost_stepCT_lbu0 (t := t) (tr := tr₁) hk0 hstraight.2.1
              (by decide) (by decide) (by decide) hpi hk₁ hag₁ ht0₁ hev₁)
          rintro st ⟨hpc, _, hev', ps₂, Δ₂, hag₂, hk₂, hs₂, hr₂, hrs₂, hrt₂, _, hst₂, hlk₂⟩
          exact ⟨hpc, hev', ps₂, Δ₂, hag₂, hk₂, hs₂, hr₂, hrs₂, hrt₂, hst₂, hlk₂⟩
  have stepFinalByte : ∀ (idx : Nat) (off : Int64) (sh : Nat)
      (hoff : off ≠ 0) (hsh : sh < 32),
      prog[idx]? = some (.instr ⟨.LBU .t2 { base := .t0, offset := .int64 off }⟩) →
      prog[idx + 1]? = some (.instr ⟨.SLLI .t2 .t2 sh⟩) →
      prog[idx + 2]? = some (.instr ⟨.OR .t0 .t1 .t2⟩) →
      ∀ (sA : MachineData 32) (psA : PubState) (lkA : Kraken.RISCV.CT.LeakTrace 32),
        psA.k = k0 + idx → PubStateAgrees psA sA →
        sA.regs.get .t0 = addr64.setWidth 32 → psA.heapAddr = some (addr64.setWidth 32) →
        Eventually (step1 .rv32im (@Host.exe (subHost prog k0 hk0 hstraight.2.1)))
          (fun st => (st.pc = Host.addrOf (k0 + prog.length) ∧ Q st.data) ∨ False)
          ⟨sA, Host.addrOf (k0 + idx)⟩ →
        Eventually (stepCT .rv32im .zkt Host.exe)
          (fun st => st.ms.pc = Host.addrOf (k0 + (idx + 3)) ∧
            Eventually (step1 .rv32im (@Host.exe (subHost prog k0 hk0 hstraight.2.1)))
              (fun st' => (st'.pc = Host.addrOf (k0 + prog.length) ∧ Q st'.data) ∨ False) st.ms ∧
            ∃ psB ΔB, PubStateAgrees psB st.ms.data ∧
              psB.k = k0 + (idx + 3) ∧ psB.sp = psA.sp ∧ psB.raReg = psA.raReg ∧
              psB.raStack = psA.raStack ∧ psB.retIdxStack = psA.retIdxStack ∧
              PubSteps psA [] ΔB psB ∧ st.leak = lkA ++ ΔB)
          ⟨⟨sA, Host.addrOf (k0 + idx)⟩, lkA⟩ := by
    intro idx off sh hoff hsh hiA hiB hiC sA psA lkA hkA hagA ht0A hhA hevA
    refine eventually_trans _ _ _ _
      (subHost_stepCT_lbu_off hk0 hstraight.2.1 hoff hiA hkA hagA ht0A hhA hevA) ?_
    rintro ⟨⟨sB, pcB⟩, lkB⟩ ⟨hpcB, ht0B, hevB, psB, ΔB, hagB, hkB, hspB, hraB, hrasB, hretB,
      _, hstepsB, hleakB⟩
    dsimp only at hpcB ht0B hevB hleakB ⊢; subst hpcB; subst hleakB
    refine eventually_trans _ _ _ _
      (subHost_stepCT_zkt_preserve_t0 hk0 hstraight.2.1 hiB (Or.inl ⟨sh, hsh, rfl⟩)
        (by omega) hagB ht0B (by simpa [Nat.add_assoc] using hevB)) ?_
    rintro ⟨⟨sC, pcC⟩, lkC⟩ ⟨hpcC, ht0C, hevC, psC, ΔC, hagC, hkC, hspC, hraC, hrasC, hretC,
      _, hstepsC, hleakC⟩
    dsimp only at hpcC ht0C hevC hleakC ⊢; subst hpcC; subst hleakC
    refine eventually_weaken _ _ _ _ ?_
      (subHost_stepCT_zkt_preserve_t0 hk0 hstraight.2.1 hiC (Or.inr (Or.inr rfl))
        (by omega) hagC (ht0C (fun h => Operation.noConfusion h))
        (by simpa [Nat.add_assoc] using hevC))
    rintro stD ⟨hpcD, _, hevD, psD, ΔD, hagD, hkD, hspD, hraD, hrasD, hretD, _, hstepsD, hleakD⟩
    exact ⟨by simpa [Nat.add_assoc] using hpcD, hevD, psD, ΔB ++ ΔC ++ ΔD, hagD, by omega,
      hspD.trans (hspC.trans hspB), hraD.trans (hraC.trans hraB),
      hrasD.trans (hrasC.trans hrasB), hretD.trans (hretC.trans hretB),
      by simpa [List.append_assoc] using (hstepsB.trans hstepsC).trans hstepsD,
      by simpa [List.append_assoc] using hleakD⟩
  cases t with
  | bool => exact case1Byte hemit
  | float _ | pair _ _ => cases hemit
  | bits n =>
    dsimp only [emitLoadHeap] at hemit
    cases h8 : n == 8
    · rw [h8, ite_eq_right Bool.false_ne_true] at hemit
      cases h16 : n == 16
      · rw [h16, ite_eq_right Bool.false_ne_true] at hemit
        obtain ⟨h32, hemit32⟩ := ite_none_eq_some_cip hemit
        have hn32 : n = 32 := beq_iff_eq.mp h32
        subst hn32
        cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
        | none => simp [hcA] at hemit32
        | some cAddr =>
          simp only [hcA, Option.map_some, Option.some.injEq] at hemit32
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
          have hpEq : prog = cAddr ++ body10 ++ emitStoreSlot .t0 dstSlot := hemit32.symm
          have hgetB : ∀ j (hj : j < 10), prog[cAddr.length + j]? = some (body10[j]'hj) := by
            intro j hj
            have hjL : j < body10.length := hj
            have hpEq' : prog = cAddr ++ (body10 ++ emitStoreSlot .t0 dstSlot) := by
              simpa [List.append_assoc] using hpEq
            rw [hpEq', List.getElem?_append_right (by omega : cAddr.length ≤ cAddr.length + j),
              Nat.add_sub_cancel_left, List.getElem?_append_left hjL,
              List.getElem?_eq_getElem hjL]
          have stepMidByte : ∀ (idx : Nat) (off : Int64) (sh : Nat)
              (hoff : off ≠ 0) (hsh : sh < 32),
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
          exact runLoadSandwich cAddr body10 hcA hpEq fun s₁ ps₁ tr₁ ht0₁ hk₁ hag₁ hev₁ => by
            refine eventually_trans _ _ _ _
              (subHost_stepCT_lbu0 (rd := .t1) (t := .bits 32) (tr := tr₁)
                hk0 hstraight.2.1 (by decide) (by decide) (by decide)
                (by rw [show cAddr.length = cAddr.length + 0 by omega]; exact hgetB 0 (by decide))
                hk₁ hag₁ ht0₁ hev₁) ?_
            rintro ⟨⟨s₂, pc₂⟩, lk₂⟩ ⟨hpc₂, ht0₂, hev₂, ps₂, Δ₂, hag₂, hk₂, hsp₂, hra₂, hras₂, hret₂,
              hheap₂, hsteps₂, hleak₂⟩
            dsimp only at hpc₂ ht0₂ hev₂ hleak₂ ⊢; subst hpc₂; subst hleak₂
            refine eventually_trans _ _ _ _
              (stepMidByte (cAddr.length + 1) 1 8 (by decide) (by decide)
                (hgetB 1 (by decide))
                (by rw [show cAddr.length + 1 + 1 = cAddr.length + 2 by omega]
                    exact hgetB 2 (by decide))
                (by rw [show cAddr.length + 1 + 2 = cAddr.length + 3 by omega]
                    exact hgetB 3 (by decide))
                s₂ ps₂ (tr₁ ++ Δ₂) (by omega) hag₂ (ht0₂ (by decide)) hheap₂
                (by simpa [Nat.add_assoc] using hev₂)) ?_
            rintro ⟨⟨s₃, pc₃⟩, lk₃⟩ ⟨hpc₃, ht0₃, hev₃, ps₃, Δ₃, hag₃, hk₃, hsp₃, hra₃, hras₃, hret₃,
              hheap₃, hsteps₃, hleak₃⟩
            dsimp only at hpc₃ ht0₃ hev₃ hleak₃ ⊢; subst hpc₃; subst hleak₃
            refine eventually_trans _ _ _ _
              (stepMidByte (cAddr.length + 4) 2 16 (by decide) (by decide)
                (hgetB 4 (by decide))
                (by rw [show cAddr.length + 4 + 1 = cAddr.length + 5 by omega]
                    exact hgetB 5 (by decide))
                (by rw [show cAddr.length + 4 + 2 = cAddr.length + 6 by omega]
                    exact hgetB 6 (by decide))
                s₃ ps₃ _ (by omega) hag₃ ht0₃ hheap₃ (by simpa [Nat.add_assoc] using hev₃)) ?_
            rintro ⟨⟨s₄, pc₄⟩, lk₄⟩ ⟨hpc₄, ht0₄, hev₄, ps₄, Δ₄, hag₄, hk₄, hsp₄, hra₄, hras₄, hret₄,
              hheap₄, hsteps₄, hleak₄⟩
            dsimp only at hpc₄ ht0₄ hev₄ hleak₄ ⊢; subst hpc₄; subst hleak₄
            refine eventually_weaken _ _ _ _ ?_
              (stepFinalByte (cAddr.length + 7) 3 24 (by decide) (by decide)
                (hgetB 7 (by decide))
                (by rw [show cAddr.length + 7 + 1 = cAddr.length + 8 by omega]
                    exact hgetB 8 (by decide))
                (by rw [show cAddr.length + 7 + 2 = cAddr.length + 9 by omega]
                    exact hgetB 9 (by decide))
                s₄ ps₄ _ (by omega) hag₄ ht0₄ hheap₄ (by simpa [Nat.add_assoc] using hev₄))
            rintro st₇ ⟨hpc₇, hev₇, ps₇, Δ₅, hag₇, hk₇, hsp₇, hra₇, hras₇, hret₇, hsteps₇, hleak₇⟩
            have hpcEq : k0 + (cAddr.length + 7 + 3) = k0 + cAddr.length + body10.length := by
              simp [body10]; omega
            rw [hpcEq] at hpc₇ hk₇
            exact ⟨hpc₇, hev₇, ps₇, Δ₂ ++ Δ₃ ++ Δ₄ ++ Δ₅, hag₇, hk₇,
              hsp₇.trans (hsp₄.trans (hsp₃.trans hsp₂)),
              hra₇.trans (hra₄.trans (hra₃.trans hra₂)),
              hras₇.trans (hras₄.trans (hras₃.trans hras₂)),
              hret₇.trans (hret₄.trans (hret₃.trans hret₂)),
              by simpa [List.append_assoc] using
                ((hsteps₂.trans hsteps₃).trans hsteps₄).trans hsteps₇,
              by simpa [List.append_assoc] using hleak₇⟩
      · rw [h16, ite_eq_left rfl] at hemit
        have hn16 : n = 16 := beq_iff_eq.mp h16
        subst hn16
        cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
        | none => simp [hcA] at hemit
        | some cAddr =>
          simp only [hcA, Option.map_some, Option.some.injEq] at hemit
          let body4 : Program :=
            [ .instr ⟨.LBU .t1 { base := .t0, offset := .int64 0 }⟩,
              .instr ⟨.LBU .t2 { base := .t0, offset := .int64 1 }⟩,
              .instr ⟨.SLLI .t2 .t2 8⟩,
              .instr ⟨.OR .t0 .t1 .t2⟩ ]
          have hpEq : prog = cAddr ++ body4 ++ emitStoreSlot .t0 dstSlot := hemit.symm
          exact runLoadSandwich cAddr body4 hcA hpEq fun s₁ ps₁ tr₁ ht0₁ hk₁ hag₁ hev₁ => by
            have h0 : prog[cAddr.length]? =
                some (.instr ⟨.LBU .t1 { base := .t0, offset := .int64 0 }⟩) := by
              simp [hpEq, body4, List.append_assoc]
            have h1 : prog[cAddr.length + 1]? =
                some (.instr ⟨.LBU .t2 { base := .t0, offset := .int64 1 }⟩) := by
              simp [hpEq, body4, List.append_assoc]
            have h2 : prog[cAddr.length + 1 + 1]? = some (.instr ⟨.SLLI .t2 .t2 8⟩) := by
              simp [hpEq, body4, List.append_assoc, Nat.add_assoc]
            have h3 : prog[cAddr.length + 1 + 2]? = some (.instr ⟨.OR .t0 .t1 .t2⟩) := by
              simp [hpEq, body4, List.append_assoc, Nat.add_assoc]
            refine eventually_trans _ _ _ _
              (subHost_stepCT_lbu0 (t := .bits 16) (tr := tr₁) hk0 hstraight.2.1
                (by decide) (by decide) (by decide) h0 hk₁ hag₁ ht0₁ hev₁) ?_
            rintro ⟨⟨s₂, pc₂⟩, lk₂⟩ ⟨hpc₂, ht0₂, hev₂, ps₂, Δ₂, hag₂, hk₂, hsp₂, hra₂, hras₂, hret₂,
              hheap₂, hsteps₂, hleak₂⟩
            dsimp only at hpc₂ ht0₂ hev₂ hleak₂ ⊢; subst hpc₂; subst hleak₂
            refine eventually_weaken _ _ _ _ ?_
              (stepFinalByte (cAddr.length + 1) 1 8 (by decide) (by decide) h1 h2 h3
                s₂ ps₂ _ (by omega) hag₂ (ht0₂ (by decide)) hheap₂
                (by simpa [Nat.add_assoc] using hev₂))
            rintro st₅ ⟨hpc₅, hev₅, ps₅, Δ₃, hag₅, hk₅, hsp₅, hra₅, hras₅, hret₅, hsteps₅, hleak₅⟩
            have hpcEq : k0 + (cAddr.length + 1 + 3) = k0 + cAddr.length + body4.length := by
              simp [body4]; omega
            rw [hpcEq] at hpc₅ hk₅
            exact ⟨hpc₅, hev₅, ps₅, Δ₂ ++ Δ₃, hag₅, hk₅,
              hsp₅.trans hsp₂, hra₅.trans hra₂, hras₅.trans hras₂, hret₅.trans hret₂,
              hsteps₂.trans hsteps₅, by simpa [List.append_assoc] using hleak₅⟩
    · rw [h8, ite_eq_left rfl] at hemit
      have hn8 : n = 8 := beq_iff_eq.mp h8
      subst hn8
      exact case1Byte hemit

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
      Q { s with regs := r', dmem := dmem' })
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
  have hwpFull : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h prog Q (fun _ _ => False) s :=
    fun {h} => @emitStoreHeap_wp h Q (fun _ _ => False) s t valArg addrArg slotOf prog
      hemit slots m32 m64 R addr64 v hsp4 hmem hemb hval haddr hok halign hQ
  have hmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R) := by
    rwa [← sep_assoc]
  cases t with
  | bool | float _ | pair _ _ => cases hemit
  | bits n =>
    clear hok hQ
    by_cases hn : n = 32
    · subst hn
      change (match emitLoadArg .t0 i64 addrArg slotOf,
                    emitLoadArg .t1 (.bits 32) valArg slotOf with
        | some cAddr, some cVal =>
          some (cAddr ++ cVal ++ [.instr ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩])
        | _, _ => none) = some prog at hemit
      cases hcA : emitLoadArg .t0 i64 addrArg slotOf with
      | none => simp [hcA] at hemit
      | some cAddr =>
        cases hcV : emitLoadArg .t1 (.bits 32) valArg slotOf with
        | none => simp [hcA, hcV] at hemit
        | some cVal =>
          simp only [hcA, hcV, Option.some.injEq] at hemit
          subst hemit
          let pPre := cAddr ++ cVal
          obtain ⟨b1, hplainA⟩ :=
            pubPlainSeq_emitLoadArg hcA (by decide) (by decide) (by decide) false
          obtain ⟨b2, hplainV⟩ := pubPlainSeq_emitLoadArg hcV (by decide) (by decide) (by decide) b1
          have hpreWp : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h pPre (fun s₂ => s₂.regs.get .t0 = addr64.setWidth 32)
                (fun _ _ => False) s := fun {h} => by
            apply Program.wp_append
            apply emitLoadArg_wp .t0 (by decide) i64 addrArg slotOf hcA hsp4 hmem_slots haddr
            intro r1 h1 haddr1
            have hsp1 : r1.get .sp = s.regs.get .sp := h1 .sp (by simp)
            apply emitLoadArg_wp .t1 (by decide) (.bits 32) valArg slotOf hcV
              (by rwa [hsp1]) (by rw [hsp1]; exact hmem_slots) hval
            intro r2 h2 _
            rw [h2 .t0 (by simp)]
            exact addr64_to_t0 haddr1
          have hsw := stepCT_of_wp_sandwich
            (cPre := pPre) (cMid := [.instr ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩])
            (cPost := [])
            (PubRel := fun p p' => p'.sp = p.sp ∧ p'.raReg = p.raReg ∧
              p'.raStack = p.raStack ∧ p'.retIdxStack = p.retIdxStack)
            (srcEvs := [.store (.bits 32) addr64]) (tr := tr)
            (by simp [pPre]) hstraight (hplainA.append hplainV) (.nil false)
            hk0 hwpFull hpreWp hk hag
            (fun s₁ ps₁ tr₁ ht0₁ hk₁ hag₁ hsp₁ hra₁ hras₁ hret₁ _ hev₁ => by
              have hpi : (pPre ++
                  [.instr ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩])[pPre.length]? =
                  some (.instr ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩) := by simp
              have hdHost := host_prog_at_of_sub hk0 hpi
              let a32 := addr64.setWidth 32
              let ps₂ := { ps₁ with k := k0 + pPre.length + 1 }
              let Δ₂ : Kraken.RISCV.CT.LeakTrace 32 :=
                [.execPc (Host.addrOf (k0 + pPre.length)), .store a32 .W32]
              have hpub₂ : pubStepEvent ps₁ (.store (.bits 32) addr64) = some (ps₂, Δ₂) := by
                rcases ps₁ with ⟨_, _, _, _, _, _, _, _⟩
                obtain ⟨hh₁, _, _, _⟩ := hag₁
                dsimp only [ps₂, Δ₂] at hh₁ hk₁ ⊢; subst hh₁; subst hk₁
                unfold pubStepEvent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hdHost]; rfl
              have hstep := stepCT_lockstep_subHost_instr (s := s₁) (R := fun _ => True)
                (tr := tr₁) hk0 hstraight.2.1 hpi rfl rfl (PubSteps.singleEvent hag₁.1 hpub₂)
                (by dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
                      MemExpr.eval, ConstExpr.interp!, Δ₂, a32]
                    rw [ht0₁, bv_off0_rv32, BitVec.add_zero])
                (fun hs1 => by
                  have hpr := store_all_preserves_regs hs1
                  obtain ⟨hh₁, hspAg₁, hraAg₁, ht3Ag₁⟩ := hag₁
                  exact effects_all_mono (fun ms' ⟨hpc, hregs⟩ =>
                    ⟨hpc, trivial, hh₁, by rw [hregs, hspAg₁], by rw [hregs, hraAg₁],
                      fun v hv => by rw [hregs, ht3Ag₁ v hv]⟩) _ hpr)
                (by simpa [pPre] using hev₁)
              refine eventually_weaken _ _ _ _ ?_ hstep
              rintro st ⟨hpc, _, hev', hag₂, hk₂, hst₂, hlk₂⟩
              exact ⟨hpc, hev', ps₂, Δ₂, hag₂, hk₂, ⟨hsp₁, hra₁, hras₁, hret₁⟩, hst₂, hlk₂⟩)
            (fun ⟨h1, h2, h3, h4⟩ hs hr hrs hrt =>
              ⟨hs.trans h1, hr.trans h2, hrs.trans h3, hrt.trans h4⟩)
          refine eventually_weaken _ _ _ _ ?_ hsw
          rintro st ⟨hpc, hq, ps', Δ, hag', hk', ⟨hsp', hra', hras', hret'⟩, hst, hlk⟩
          exact ⟨hpc, hq, ps', Δ, hag', hk', hsp', hra', hras', hret', hst, hlk⟩
    · dsimp only [emitStoreHeap] at hemit
      rw [dite_eq_right_iff.mpr (fun h => absurd h hn)] at hemit
      cases hemit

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
  rcases s with ⟨regs, dmem, csrs⟩
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents,
    Operation.ctClass]
  simpa [RegFile.set_x0] using hnext (PubSteps.singleSilent hnh hpub)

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
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents,
    Operation.ctClass, link]
  simpa using hnext (PubSteps.singleEvent hnh hpub)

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
      dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, Operation.isTaken]
      rw [hne]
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
      dsimp only [Instr.leakEvents, Operation.leakEvents, Operation.ctClass, Operation.isTaken]
      rw [heq]
    rw [hileak]
    dsimp only [Instr.interp, Operation.interp]
    rw [heq]
    simpa [Kraken.Effects.All] using hfalse rfl (PubSteps.singleEvent hnh hpub)

/-- Return `PubState` produced by `JALR .x0 .ra 0` depending on `retIdxStack`. -/
@[expose] def retNextPubState (ps : PubState) : PubState :=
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
  rcases s with ⟨regs, dmem, csrs⟩
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, RegFile.set_x0,
    Kraken.Effects.All] at hclr ⊢
  rw [h0, hclr, hbit1]
  simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  exact Eventually.done _ (hpost (PubSteps.singleEvent hnh hpub))

end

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

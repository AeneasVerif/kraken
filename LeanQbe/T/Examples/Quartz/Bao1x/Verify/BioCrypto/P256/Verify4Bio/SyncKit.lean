/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.BlockKit
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Existential-State Elimination & 4-Byte Event Set/Clear Helpers (`P256.Verify4Bio.SyncKit`)

Shared helpers used across all 4 `p256_verify_4bio_mega` cores:
1. `CoreIoExec.exists_elim`: eliminates existential scratch values (from `evWait` / `readClk`)
   across any fixed-trace `CoreIoExec` continuation.
2. `checkEvClrAt` / `coreIoExec_evClr` and `checkEvSetAt` / `coreIoExec_evSet`: handle both
   compressed 2-byte `ADD x29/x28, x0, rs` (`c.mv`) and 4-byte `ADDI x29/x28, rs, 0` (`mv` under
   `.option norvc`).
3. `rvMulhu_eq_mulhu32`: definitional bridge between `rvMulhu` and `mulhu32`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg bv32_even_and_not1)
open Kraken.RISCV

@[expose] public section

theorem rvMulhu_eq_mulhu32 (a b : W32) : rvMulhu a b = mulhu32 a b := rfl

theorem commProj_nil : commProj [] = [] := rfl

theorem commProj_cons_ite (pc : W32) (op : BioIoOp) (rest : IoTr) :
    commProj ((pc, op) :: rest) = (if op.isComm then [op] else []) ++ commProj rest := by
  change (if op.isComm then op :: commProj rest else commProj rest) = _
  cases op.isComm <;> rfl

/-! ## 1. `CoreIoExec` Existential Elimination -/

private theorem ioStepMatches_mono {cid : CoreId} {op : BioIoOp} {c : CSt} {sh : SSt}
    {M₁ M₂ : CSt → Imem → Prop} (h : IoStepMatches cid op c sh M₁)
    (himp : ∀ c' im', M₁ c' im' → M₂ c' im') : IoStepMatches cid op c sh M₂ := by
  cases op with
  | pure =>
    intro env
    obtain ⟨c', im', hst, hm⟩ := h env
    exact ⟨c', im', hst, himp c' im' hm⟩
  | readClk | evSet _ | evClr _ =>
    intro env
    obtain ⟨c', hst, hm⟩ := h env
    exact ⟨c', hst, himp c' _ hm⟩
  | fifoPush fid val =>
    refine ⟨fun hnw env => ?_, fun hw env => ?_⟩
    · rcases h.1 hnw env with hb | ⟨cwb, hwb, hpc, htr, hlat⟩
      · exact Or.inl hb
      · refine Or.inr ⟨cwb, hwb, hpc, htr, fun sh1 him1 => ?_⟩
        obtain ⟨hnq, hng, hbl, hst⟩ := hlat sh1 him1
        exact ⟨hnq, hng, hbl, fun hw1 env1 =>
          let ⟨c'', hs1, hm1⟩ := hst hw1 env1
          ⟨c'', hs1, himp c'' _ hm1⟩⟩
    · obtain ⟨c', hst, hm⟩ := h.2 hw env
      exact ⟨c', hst, himp c' _ hm⟩
  | fifoPushAny fid =>
    exact ⟨h.1, fun hw env =>
      let ⟨c', val, hst, hm⟩ := h.2 hw env
      ⟨c', val, hst, himp c' _ hm⟩⟩
  | fifoPop fid val =>
    exact ⟨h.1, fun rest he env =>
      let ⟨c', im', hst, hm⟩ := h.2 rest he env
      ⟨c', im', hst, himp c' im' hm⟩⟩
  | evWait mask =>
    exact ⟨h.1, fun hnz env =>
      let ⟨c', hst, hm⟩ := h.2 hnz env
      ⟨c', hst, himp c' _ hm⟩⟩
  | halt =>
    intro env
    obtain ⟨hst, hm⟩ := h env
    exact ⟨hst, himp _ _ hm⟩

private theorem coreIoExec_step_inv {cid : CoreId} {pc : W32} {op : BioIoOp} {rest : IoTr}
    {P Q : CSt → Imem → Prop} (h : CoreIoExec cid ((pc, op) :: rest) P Q) :
    ∃ M : CSt → Imem → Prop,
      (∀ c im sh, P c im → sh.imems.get cid = im →
        c.pc = pc ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im ∧
        c.pc.toNat < megaTextBytes cid ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid op c sh M) ∧
      CoreIoExec cid rest M Q := by
  cases h with
  | step hs hr => exact ⟨_, hs, hr⟩

/-- Eliminate an existential witness `a : α` from the precondition of a `CoreIoExec` whose trace
`tr` does not depend on `a` (e.g. an environment-chosen register value from `evWait` / `readClk`).
  -/
theorem CoreIoExec.exists_elim {α : Type} {cid : CoreId} {tr : IoTr}
    {P : α → CSt → Imem → Prop} {Q : CSt → Imem → Prop}
    (h : ∀ a, CoreIoExec cid tr (P a) Q) :
    CoreIoExec cid tr (fun c im => ∃ a, P a c im) Q := by
  induction tr generalizing P with
  | nil =>
    apply CoreIoExec.nil
    rintro c im ⟨a, hp⟩
    cases ha : h a with
    | nil hPQ => exact hPQ c im hp
  | cons hd tl ih =>
    rcases hd with ⟨pc, op⟩
    have hex : ∀ a, ∃ M : CSt → Imem → Prop,
        (∀ c im sh, P a c im → sh.imems.get cid = im →
          c.pc = pc ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im ∧
          c.pc.toNat < megaTextBytes cid ∧
          NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
          IoStepMatches cid op c sh M) ∧
        CoreIoExec cid tl M Q := fun a => coreIoExec_step_inv (h a)
    let M : α → CSt → Imem → Prop := fun a => Classical.choose (hex a)
    have hstep := fun a => (Classical.choose_spec (hex a)).1
    have hrest := fun a => (Classical.choose_spec (hex a)).2
    refine CoreIoExec.step (M := fun c im => ∃ a, M a c im) ?_ (ih hrest)
    rintro c im sh ⟨a, hp⟩ him
    obtain ⟨hpc, hnt, hnp, hld, hlt, hnq, hng, hm⟩ := hstep a c im sh hp him
    exact ⟨hpc, hnt, hnp, hld, hlt, hnq, hng,
      ioStepMatches_mono hm (fun c' im' hm' => ⟨a, hm'⟩)⟩

/-! ## 2. Reflective Event Clear & Event Set (`ADD` 2B or `ADDI` 4B) -/

def checkEvClrAt (cid : CoreId) (pc : Nat) (rs : Reg) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < megaTextBytes cid && isSReg rs &&
  match megaDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .ADD .x29 .x0 s => s == rs
      | .ADDI .x29 s (.int64 imm) => s == rs && imm == 0
      | _ => false
  | none => false

def checkEvSetAt (cid : CoreId) (pc : Nat) (rs : Reg) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < megaTextBytes cid && isSReg rs &&
  match megaDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .ADD .x28 .x0 s => s == rs
      | .ADDI .x28 s (.int64 imm) => s == rs && imm == 0
      | _ => false
  | none => false

private theorem stepCoreCleanOp_evClr_addi (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADDI .x29 rs (.int64 0)) sz =
      ({ c with pc := nextPc },
       { sh with eventBits := sh.eventBits &&& ~~~((getSReg c rs).extractLsb' 0 24) },
       .stepped) := by
  have hmr := sreg_no_fifo hrs
  have her := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADDI .x29 rs (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmr, her]
    rfl
  have ham : archFifoRdMask (.ADDI .x29 rs (.int64 0)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmr]
    rfl
  have hgr := archEvalRegs_get_sreg_1 cid c sh env (op := .ADDI .x29 rs (.int64 0)) rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, isFenceOp]
  simp only [show (Reg.x29 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, RegFile.get_set_same _ (by decide : Reg.x29 ≠ .x0) _, hgr,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
    show checkWriteBlock sh env .x29 = none from rfl,
    show ∀ v, applyDeviceWrite c sh .x29 v =
      (c, { sh with eventBits := sh.eventBits &&& ~~~(v.extractLsb' 0 24) }) from fun _ => rfl,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

private theorem stepCoreCleanOp_evSet_addi (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rs : Reg) (sz : Nat) (hrs : isSReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.ADDI .x28 rs (.int64 0)) sz =
      ({ c with pc := nextPc },
       { sh with eventBits := sh.eventBits ||| (getSReg c rs).extractLsb' 0 24 },
       .stepped) := by
  have hmr := sreg_no_fifo hrs
  have her := sreg_no_event hrs
  have hrb : checkArchReadBlock c sh (.ADDI .x28 rs (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hmr, her]
    rfl
  have ham : archFifoRdMask (.ADDI .x28 rs (.int64 0)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hmr]
    rfl
  have hgr := archEvalRegs_get_sreg_1 cid c sh env (op := .ADDI .x28 rs (.int64 0)) rfl hrs
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, isFenceOp]
  simp only [show (Reg.x28 == Reg.x0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, RegFile.get_set_same _ (by decide : Reg.x28 ≠ .x0) _, hgr,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
    show checkWriteBlock sh env .x28 = none from rfl,
    show ∀ v, applyDeviceWrite c sh .x28 v =
      (c, { sh with eventBits := sh.eventBits ||| v.extractLsb' 0 24 }) from fun _ => rfl,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem coreIoExec_evClr (cid : CoreId) (pc : Nat) (rs : Reg) (sz : Nat) (nextPc : W32)
    (hchk : checkEvClrAt cid pc rs sz = true) (hnext : w32 pc + w32 sz = nextPc)
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) :
    CoreIoExec cid [(w32 pc, .evClr ((getSReg c0 rs).extractLsb' 0 24))]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with pc := nextPc } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im) := by
  unfold checkEvClrAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt2⟩, hrs⟩, hmatch⟩
  cases hd : megaDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hop⟩
    subst hsz
    have hlt : pc < megaTextBytes cid := by omega
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have hldSh : MegaImemLoaded cid (sh.imems.get cid) := him ▸ hld
    have hbioDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_mega cid hldSh heven hlt (Or.inl hlt2), hd]
    have htb := megaTextBytes_lt_0x1000 cid
    have hpcNat : c.pc.toNat < megaTextBytes cid := by
      rw [hpc]; simp only [BitVec.toNat_ofNat]; omega
    have hsz24 := bioDecode_size_2_or_4 hbioDec
    have ⟨hnextPc, _⟩ := pc_next_even cid heven hlt hsz24
    have hnq : NoQuantumAccess cid c sh :=
      noQuantumAccess_of_cleanOp
        (stepCore_eq_clean_of_wellFormed cid c sh {} hnt hnp hbioDec hwf)
        (by cases hdi : d.instr.op with
          | ADD r1 r2 s =>
            rw [hdi] at hop; cases r1 <;> try (cases hop; done)
            cases r2 <;> try (cases hop; done)
            intro h; cases h
          | ADDI r1 s ce =>
            rw [hdi] at hop; cases r1 <;> try (cases hop; done)
            cases ce <;> try (cases hop; done)
            intro h; cases h
          | _ => rw [hdi] at hop; cases hop)
    have hngA := noGpioAccess_of_decoded hnt hnp hbioDec hng
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
    rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbioDec hwf]
    cases hdi : d.instr.op with
    | ADD r1 r2 s =>
      rw [hdi] at hop
      cases r1 <;> try (cases hop; done)
      cases r2 <;> try (cases hop; done)
      have hsEq := reg_beq_eq hop
      subst hsEq
      rw [stepCoreCleanOp_evClr cid c sh env s d.size hrs, hpc, hnextPc, hnext]
      exact ⟨_, rfl, rfl, him, hnt, hnp, him ▸ hld⟩
    | ADDI r1 s ce =>
      rw [hdi] at hop
      cases r1 <;> try (cases hop; done)
      cases ce with
      | int64 imm =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        have hsEq := reg_beq_eq hop.1
        have hiEq := hop.2
        subst hsEq; subst hiEq
        rw [stepCoreCleanOp_evClr_addi cid c sh env s d.size hrs, hpc, hnextPc, hnext]
        exact ⟨_, rfl, rfl, him, hnt, hnp, him ▸ hld⟩
      | _ => cases hop
    | _ => rw [hdi] at hop; cases hop

theorem coreIoExec_evSet (cid : CoreId) (pc : Nat) (rs : Reg) (sz : Nat) (nextPc : W32)
    (hchk : checkEvSetAt cid pc rs sz = true) (hnext : w32 pc + w32 sz = nextPc)
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) :
    CoreIoExec cid [(w32 pc, .evSet ((getSReg c0 rs).extractLsb' 0 24))]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with pc := nextPc } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im) := by
  unfold checkEvSetAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt2⟩, hrs⟩, hmatch⟩
  cases hd : megaDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hop⟩
    subst hsz
    have hlt : pc < megaTextBytes cid := by omega
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have hldSh : MegaImemLoaded cid (sh.imems.get cid) := him ▸ hld
    have hbioDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_mega cid hldSh heven hlt (Or.inl hlt2), hd]
    have htb := megaTextBytes_lt_0x1000 cid
    have hpcNat : c.pc.toNat < megaTextBytes cid := by
      rw [hpc]; simp only [BitVec.toNat_ofNat]; omega
    have hsz24 := bioDecode_size_2_or_4 hbioDec
    have ⟨hnextPc, _⟩ := pc_next_even cid heven hlt hsz24
    have hnq : NoQuantumAccess cid c sh :=
      noQuantumAccess_of_cleanOp
        (stepCore_eq_clean_of_wellFormed cid c sh {} hnt hnp hbioDec hwf)
        (by cases hdi : d.instr.op with
          | ADD r1 r2 s =>
            rw [hdi] at hop; cases r1 <;> try (cases hop; done)
            cases r2 <;> try (cases hop; done)
            intro h; cases h
          | ADDI r1 s ce =>
            rw [hdi] at hop; cases r1 <;> try (cases hop; done)
            cases ce <;> try (cases hop; done)
            intro h; cases h
          | _ => rw [hdi] at hop; cases hop)
    have hngA := noGpioAccess_of_decoded hnt hnp hbioDec hng
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
    rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbioDec hwf]
    cases hdi : d.instr.op with
    | ADD r1 r2 s =>
      rw [hdi] at hop
      cases r1 <;> try (cases hop; done)
      cases r2 <;> try (cases hop; done)
      have hsEq := reg_beq_eq hop
      subst hsEq
      rw [stepCoreCleanOp_evSet cid c sh env s d.size hrs, hpc, hnextPc, hnext]
      exact ⟨_, rfl, rfl, him, hnt, hnp, him ▸ hld⟩
    | ADDI r1 s ce =>
      rw [hdi] at hop
      cases r1 <;> try (cases hop; done)
      cases ce with
      | int64 imm =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        have hsEq := reg_beq_eq hop.1
        have hiEq := hop.2
        subst hsEq; subst hiEq
        rw [stepCoreCleanOp_evSet_addi cid c sh env s d.size hrs, hpc, hnextPc, hnext]
        exact ⟨_, rfl, rfl, him, hnt, hnp, him ▸ hld⟩
      | _ => cases hop
    | _ => rw [hdi] at hop; cases hop

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

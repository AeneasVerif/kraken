/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrUtil

/-!
# Fast Symbolic Register-File Straight-Line Executor (`Ecdh4Bio.SLRun`)

Provides a flat 17-register state `SRegs` (`ra..a5` + BIO scratch `x26, x27`) that projects
directly to `BioCoreState`, eliminating nested `BioRegs` struct updates and per-instruction
`BitVec` PC proofs across straight-line `MiniOp4` basic blocks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg)

@[expose] public section

/-- Flat 17-register snapshot of RV32E `x1..x15` plus BIO scratch `x26` (`gpioMask`) and
`x27` (`eventMask`). -/
structure SRegs where
  ra  : BitVec 32
  sp  : BitVec 32
  gp  : BitVec 32
  tp  : BitVec 32
  t0  : BitVec 32
  t1  : BitVec 32
  t2  : BitVec 32
  s0  : BitVec 32
  s1  : BitVec 32
  a0  : BitVec 32
  a1  : BitVec 32
  a2  : BitVec 32
  a3  : BitVec 32
  a4  : BitVec 32
  a5  : BitVec 32
  x26 : BitVec 32
  x27 : BitVec 32

def SRegs.ofCore (c : BioCoreState) : SRegs :=
  { ra := c.regs.X1, sp := c.regs.X2, gp := c.regs.X3, tp := c.regs.X4,
    t0 := c.regs.X5, t1 := c.regs.X6, t2 := c.regs.X7, s0 := c.regs.X8,
    s1 := c.regs.X9, a0 := c.regs.X10, a1 := c.regs.X11, a2 := c.regs.X12,
    a3 := c.regs.X13, a4 := c.regs.X14, a5 := c.regs.X15,
    x26 := c.gpioMask, x27 := c.eventMask }

def SRegs.toCore (r : SRegs) (pc : BitVec 32) : BioCoreState :=
  { pc := pc,
    regs :=
      { X1 := r.ra, X2 := r.sp, X3 := r.gp, X4 := r.tp,
        X5 := r.t0, X6 := r.t1, X7 := r.t2, X8 := r.s0,
        X9 := r.s1, X10 := r.a0, X11 := r.a1, X12 := r.a2,
        X13 := r.a3, X14 := r.a4, X15 := r.a5 },
    gpioMask := r.x26, eventMask := r.x27,
    trapped := false, pendingWb := none }

theorem SRegs.toCore_ofCore {c : BioCoreState} (hnt : c.trapped = false)
    (hnp : c.pendingWb = none) :
    (SRegs.ofCore c).toCore c.pc = c := by
  cases c with
  | mk pc regs gm em tr pw =>
    cases regs
    subst hnt hnp
    rfl

def SRegs.get (r : SRegs) : Reg → BitVec 32
  | .x1  => r.ra  | .x2  => r.sp  | .x3  => r.gp  | .x4  => r.tp
  | .x5  => r.t0  | .x6  => r.t1  | .x7  => r.t2  | .x8  => r.s0
  | .x9  => r.s1  | .x10 => r.a0  | .x11 => r.a1  | .x12 => r.a2
  | .x13 => r.a3  | .x14 => r.a4  | .x15 => r.a5
  | .x26 => r.x26 | .x27 => r.x27 | _    => 0#32

def SRegs.set (r : SRegs) (reg : Reg) (v : BitVec 32) : SRegs :=
  match reg with
  | .x1  => { r with ra  := v } | .x2  => { r with sp  := v }
  | .x3  => { r with gp  := v } | .x4  => { r with tp  := v }
  | .x5  => { r with t0  := v } | .x6  => { r with t1  := v }
  | .x7  => { r with t2  := v } | .x8  => { r with s0  := v }
  | .x9  => { r with s1  := v } | .x10 => { r with a0  := v }
  | .x11 => { r with a1  := v } | .x12 => { r with a2  := v }
  | .x13 => { r with a3  := v } | .x14 => { r with a4  := v }
  | .x15 => { r with a5  := v } | .x26 => { r with x26 := v }
  | .x27 => { r with x27 := v } | _    => r

theorem getSReg_toCore (r : SRegs) (pc : BitVec 32) (reg : Reg) :
    getSReg (r.toCore pc) reg = r.get reg := by
  cases reg <;> rfl

theorem setSReg_toCore (r : SRegs) (pc : BitVec 32) (reg : Reg) (v : BitVec 32) :
    setSReg (r.toCore pc) reg v = (r.set reg v).toCore pc := by
  cases reg <;> rfl

theorem SRegs.toCore_pc (r : SRegs) (pc : BitVec 32) : (r.toCore pc).pc = pc := rfl
theorem SRegs.toCore_trapped (r : SRegs) (pc : BitVec 32) : (r.toCore pc).trapped = false := rfl
theorem SRegs.toCore_pendingWb (r : SRegs) (pc : BitVec 32) : (r.toCore pc).pendingWb = none := rfl

/-- Symbolic single-op step on `(SRegs, Nat pc, Imem, pops)`. -/
noncomputable def execMini4S (op : MiniOp4) (pc _sz : Nat)
    (r : SRegs) (im : Imem) (pops : List (BitVec 32)) :
    SRegs × Imem × List (BitVec 32) × CoreStepSpec :=
  let pcBv := BitVec.ofNat 32 pc
  match op with
  | .nop => (r, im, pops, (pcBv, none, .pure))
  | .bin bop rd rs1 rs2 =>
    (r.set rd (evalBinOp4 bop (r.get rs1) (r.get rs2)), im, pops, (pcBv, none, .pure))
  | .imm iop rd rs1 v =>
    (r.set rd (evalImmOp4 pcBv iop (r.get rs1) v), im, pops, (pcBv, none, .pure))
  | .lw rd base ofs =>
    let addr := r.get base + ofs.toBitVec.setWidth 32
    let v := im.readWord (addr.extractLsb' 2 10)
    (r.set rd v, im, pops, (pcBv, some (false, addr, 4), .pure))
  | .sw rs2 base ofs =>
    let addr := r.get base + ofs.toBitVec.setWidth 32
    let im' := im.writeWord (addr.extractLsb' 2 10) (r.get rs2)
    (r, im', pops, (pcBv, some (true, addr, 4), .pure))
  | .fifoPush fid rs =>
    (r, im, pops, (pcBv, none, .fifoPush fid (r.get rs)))
  | .fifoPushZero fid =>
    (r, im, pops, (pcBv, none, .fifoPush fid 0#32))
  | .fifoPop rd fid =>
    let v := pops.headD 0#32
    (r.set rd v, im, pops.tail, (pcBv, none, .fifoPop fid v))
  | .addFifoPop rd rs1 fid =>
    let v := pops.headD 0#32
    (r.set rd (r.get rs1 + v), im, pops.tail, (pcBv, none, .fifoPop fid v))
  | .evSet rs =>
    (r, im, pops, (pcBv, none, .evSet ((r.get rs).setWidth 24)))
  | .evClr rs =>
    (r, im, pops, (pcBv, none, .evClr ((r.get rs).setWidth 24)))

def Mini4PreS (cid : CoreId) (op : MiniOp4) (r : SRegs) (pops : List (BitVec 32)) : Prop :=
  match op with
  | .nop | .bin _ _ _ _ | .imm _ _ _ _ | .fifoPush _ _ | .fifoPushZero _
  | .evSet _ | .evClr _ => True
  | .lw _ base ofs => isLocalWordAddr (r.get base + ofs.toBitVec.setWidth 32)
  | .sw _ base ofs => isCoreStackAddr cid (r.get base + ofs.toBitVec.setWidth 32)
  | .fifoPop _ _ | .addFifoPop _ _ _ => pops ≠ []

theorem mini4PreS_iff (cid : CoreId) (op : MiniOp4) (r : SRegs) (pc : BitVec 32)
    (pops : List (BitVec 32)) :
    Mini4Pre cid op (r.toCore pc) pops ↔ Mini4PreS cid op r pops := by
  cases op <;> simp only [Mini4Pre, Mini4PreS, getSReg_toCore]

theorem execMini4_toCore (op : MiniOp4) (pc sz : Nat) (r : SRegs) (im : Imem)
    (pops : List (BitVec 32)) :
    let (r', im', pops', st) := execMini4S op pc sz r im pops
    execMini4 op sz (r.toCore (BitVec.ofNat 32 pc)) im pops =
      (r'.toCore (BitVec.ofNat 32 (pc + sz)), im', pops', st) := by
  have hpcAdd : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  cases op <;>
    simp only [execMini4, execMini4S, mini4MemAccess, getSReg_toCore, setSReg_toCore,
      SRegs.toCore_pc, hpcAdd] <;>
    rfl

/-- Symbolic multi-op straight-line block evaluator over `SRegs`. -/
noncomputable def evalSLBlock4S : List (Nat × MiniOp4 × Nat) →
    SRegs → Imem → List (BitVec 32) →
    SRegs × Imem × List (BitVec 32) × List CoreStepSpec
  | [], r, im, pops => (r, im, pops, [])
  | (pc, op, sz) :: rest, r, im, pops =>
    let (r1, im1, pops1, st) := execMini4S op pc sz r im pops
    let (r2, im2, pops2, tr) := evalSLBlock4S rest r1 im1 pops1
    (r2, im2, pops2, st :: tr)

def SLBlock4PreS (cid : CoreId) : List (Nat × MiniOp4 × Nat) →
    SRegs → Imem → List (BitVec 32) → Prop
  | [], _, _, _ => True
  | (pc, op, sz) :: rest, r, im, pops =>
    Mini4PreS cid op r pops ∧
    let (r1, im1, pops1, _) := execMini4S op pc sz r im pops
    SLBlock4PreS cid rest r1 im1 pops1

def slBlockEndPc (pc : Nat) : List (Nat × MiniOp4 × Nat) → Nat
  | [] => pc
  | (_, _, sz) :: rest => slBlockEndPc (pc + sz) rest

/-- Master straight-line `SRegs` execution theorem: runs ANY `decodeSLBlock4`-certified block
directly over flat `SRegs`, returning exact post-state `r'.toCore (BitVec.ofNat 32 endPc)`! -/
theorem coreObsIoExec_of_slBlock4S {cid : CoreId} {pc n : Nat}
    {blk : List (Nat × MiniOp4 × Nat)}
    (hblk : decodeSLBlock4 cid pc n = some blk)
    (r : SRegs) (im : Imem) (pops : List (BitVec 32))
    (hload : coreImemLoaded cid im)
    (hpre : SLBlock4PreS cid blk r im pops) :
    let (r', im', _, tr) := evalSLBlock4S blk r im pops
    CoreObsIoExec cid tr
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 => c0 = r'.toCore (BitVec.ofNat 32 (slBlockEndPc pc blk)) ∧ im0 = im') ∧
    coreImemLoaded cid im' := by
  induction n generalizing pc blk r im pops with
  | zero =>
    unfold decodeSLBlock4 at hblk
    cases hblk
    exact ⟨.nil fun _ _ h => h, hload⟩
  | succ k ih =>
    unfold decodeSLBlock4 at hblk
    cases h1 : decodeMini4At cid pc with
    | none => rw [h1] at hblk; cases hblk
    | some p =>
      rcases p with ⟨op, sz⟩
      rw [h1] at hblk
      dsimp only at hblk
      cases h2 : decodeSLBlock4 cid (pc + sz) k with
      | none => rw [h2] at hblk; cases hblk
      | some rest =>
        rw [h2] at hblk
        cases hblk
        dsimp only [SLBlock4PreS] at hpre
        rcases hpre with ⟨hmp, hrestPre⟩
        have hstep1 := stepMini4_exec h1 hload rfl rfl rfl
          ((mini4PreS_iff cid op r (BitVec.ofNat 32 pc) pops).mpr hmp)
          (execMini4_toCore op pc sz r im pops)
        have hstep2 := ih h2
          (execMini4S op pc sz r im pops).1
          (execMini4S op pc sz r im pops).2.1
          (execMini4S op pc sz r im pops).2.2.1
          hstep1.2.1 hrestPre
        exact ⟨hstep1.1.trans hstep2.1, hstep2.2⟩

/-- Convenience wrapper for a `CoreObsIoExec` over `SRegs` with explicit post-state equalities. -/
theorem slBlock4S_exec {cid : CoreId} {pc n : Nat}
    {blk : List (Nat × MiniOp4 × Nat)}
    (hblk : decodeSLBlock4 cid pc n = some blk)
    {r r' : SRegs} {im im' : Imem} {pops pops' : List (BitVec 32)} {tr : List CoreStepSpec}
    (hload : coreImemLoaded cid im) (hpre : SLBlock4PreS cid blk r im pops)
    (heval : evalSLBlock4S blk r im pops = (r', im', pops', tr)) :
    CoreObsIoExec cid tr
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 => c0 = r'.toCore (BitVec.ofNat 32 (slBlockEndPc pc blk)) ∧ im0 = im') ∧
    coreImemLoaded cid im' := by
  have h := coreObsIoExec_of_slBlock4S hblk r im pops hload hpre
  rw [heval] at h
  exact h

/-- `SRegs` return helper: executes `ret` from `r.toCore pc` to `r.toCore (r.ra &&& ~~~1#32)`. -/
theorem retS_exec {cid : CoreId} {pc sz : Nat}
    (hret : checkRetAt cid pc sz = true)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)]
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 => c0 = r.toCore (r.ra &&& ~~~1#32) ∧ im0 = im) :=
  coreObsIoExec_ret hret fun c0 im0 ⟨hc, him⟩ => by
    subst hc him
    exact ⟨hload, rfl, rfl, rfl, rfl, rfl⟩

/-- `SRegs` JAL helper for `j` (`rd = .x0`) from `r.toCore pc`. -/
theorem jal0S_exec {cid : CoreId} {pc : Nat} {ofs : Int64} {sz : Nat}
    (hjal : checkJalAt cid pc .x0 ofs sz = true)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im)
    {tgtPc : Nat}
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 tgtPc) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)]
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 tgtPc) ∧ im0 = im) :=
  coreObsIoExec_jal hjal fun c0 im0 ⟨hc, him⟩ => by
    subst hc him
    refine ⟨hload, rfl, rfl, rfl, ?_, rfl⟩
    simp only [↓reduceIte, htgt]; rfl

/-- `SRegs` JAL helper for `jal ra, ofs` from `r.toCore pc`. -/
theorem jalRaS_exec {cid : CoreId} {pc : Nat} {ofs : Int64} {sz : Nat}
    (hjal : checkJalAt cid pc .ra ofs sz = true)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im)
    {tgtPc : Nat}
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 tgtPc)
    (hlink : (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = BitVec.ofNat 32 (pc + sz)) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)]
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 =>
        c0 = ({ r with ra := BitVec.ofNat 32 (pc + sz) }).toCore (BitVec.ofNat 32 tgtPc) ∧
        im0 = im) :=
  coreObsIoExec_jal hjal fun c0 im0 ⟨hc, him⟩ => by
    subst hc him
    refine ⟨hload, rfl, rfl, rfl, ?_, rfl⟩
    rw [htgt, hlink]
    simp only [show (Reg.ra : Reg) ≠ .x0 by decide, ↓reduceIte]
    rfl

/-- `SRegs` branch helper: executes branch from `r.toCore pc`. -/
theorem branchS_exec {cid : CoreId} {pc kind : Nat} {rs1 rs2 : Reg} {ofs : Int64} {sz : Nat}
    (hbr : checkBranchAt cid pc kind rs1 rs2 ofs sz = true)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im)
    {taken : Bool} {nextPc : Nat}
    (hcond : evalBrCond kind (r.get rs1) (r.get rs2) = taken)
    (hnext : (if taken then (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
              else (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32) =
             BitVec.ofNat 32 nextPc) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)]
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 nextPc) ∧ im0 = im) :=
  coreObsIoExec_branch hbr fun c0 im0 ⟨hc, him⟩ => by
    subst hc him
    refine ⟨hload, rfl, rfl, rfl, ?_, rfl⟩
    rw [getSReg_toCore, getSReg_toCore, hcond, hnext]
    rfl

/-- `SRegs` register preservation helper for `SRegs.toCore`. -/
theorem regsPreservedExcept_toCore (r₁ r₂ : SRegs) (pc₁ pc₂ : BitVec 32) (ch : List Reg)
    (h : ∀ reg : Reg, reg.toNat < 16 → reg ∉ ch → r₂.get reg = r₁.get reg) :
    RegsPreservedExcept (r₁.toCore pc₁) (r₂.toCore pc₂) ch := fun reg hr hni => by
  have h1 := h reg hr hni
  cases reg <;> first | exact h1 | rfl | (simp only [Reg.toNat] at hr; omega)

theorem evalSLBlock4S_append (b₁ b₂ : List (Nat × MiniOp4 × Nat))
    (r : SRegs) (im : Imem) (pops : List (BitVec 32)) :
    evalSLBlock4S (b₁ ++ b₂) r im pops =
      let s1 := evalSLBlock4S b₁ r im pops
      let s2 := evalSLBlock4S b₂ s1.1 s1.2.1 s1.2.2.1
      (s2.1, s2.2.1, s2.2.2.1, s1.2.2.2 ++ s2.2.2.2) := by
  induction b₁ generalizing r im pops with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    dsimp only [List.cons_append, evalSLBlock4S]
    rw [ih]

theorem slBlock4PreS_append (cid : CoreId) (b₁ b₂ : List (Nat × MiniOp4 × Nat))
    (r : SRegs) (im : Imem) (pops : List (BitVec 32)) :
    SLBlock4PreS cid (b₁ ++ b₂) r im pops ↔
      SLBlock4PreS cid b₁ r im pops ∧
      let s1 := evalSLBlock4S b₁ r im pops
      SLBlock4PreS cid b₂ s1.1 s1.2.1 s1.2.2.1 := by
  induction b₁ generalizing r im pops with
  | nil => simp only [List.nil_append, SLBlock4PreS, evalSLBlock4S, true_and]
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    dsimp only [List.cons_append, SLBlock4PreS, evalSLBlock4S]
    rw [ih, and_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

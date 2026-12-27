/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulSpec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulCerts

/-!
# Shared 4-Limb Sliding-Window `fe_mul` / `fe_sqr` / `fe_mul_a_fifo` (`Ed25519_3Bio.SharedFieldMul`)

Single parametric zero-Kraken-TCB `CoreIoExec` verification of `fe_mul`, `fe_sqr`, and
`fe_mul_a_fifo` shared across ALL THREE cores `c ∈ {0, 1, 2}` of `ed25519_3core`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

/-! ### 4.1 Clean Destructured `WMAC_PP`, `P2_STEP`, `PeelJ0`, & `Win4Pass` Executors -/

private theorem bv32_add_const_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv32_ofNat_add (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

private theorem pureRelTrace_wmacPp (b o : Nat) (ai wdst cin cout : Kraken.RISCV.Reg) :
    pureRelTrace b (wmacPpRel o ai wdst cin cout) = pureOffsTrace b (wmacPpOffs o) := rfl

private theorem pureRelTrace_p2Head (b : Nat) (j : Fin 4) :
    pureRelTrace b (p2HeadRel j) = pureOffsTrace b (p2HeadOffs (p2StepOff j)) := rfl

private theorem pureRelTrace_mulPeelA (b : Nat) :
    pureRelTrace b mulPeelA = pureOffsTrace b mulPeelAOffs := rfl

private theorem pureRelTrace_mulPeelB (b : Nat) :
    pureRelTrace b mulPeelB = pureOffsTrace b mulPeelBOffs := rfl

private theorem pureRelTrace_mulLoopInc (b : Nat) :
    pureRelTrace b mulLoopIncRel = pureOffsTrace b mulLoopIncOffs := rfl

private theorem wmacPp_exec (c : Fin 3) (o : Nat) (ai wdst cin cout : Kraken.RISCV.Reg)
    (st : BioCoreState) (im : Imem)
    (hdec : decodeSLBlock c (mulBase c + o) 8 = some
      (shiftOps (mulBase c) (wmacPpRel o ai wdst cin cout)))
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + o))
    (hreg :
      (ai = .x9 ∧ cin = .x1 ∧ cout = .x14 ∧ (wdst = .x6 ∨ wdst = .x7 ∨ wdst = .x26 ∨ wdst = .x5)) ∨
            (ai = .x3 ∧ cin = .x14 ∧ cout = .x1 ∧
              (wdst = .x7 ∨ wdst = .x26 ∨ wdst = .x5 ∨ wdst = .x6)) ∨
            (ai = .x4 ∧ cin = .x1 ∧
              ((wdst = .x26 ∧ cout = .x5) ∨ (wdst = .x5 ∧ cout = .x6) ∨
               (wdst = .x6 ∧ cout = .x7) ∨ (wdst = .x7 ∧ cout = .x26)))) :
    let res := wmacPP (X25519_1Bio.getSReg st ai).toNat st.eventMask.toNat
      (X25519_1Bio.getSReg st wdst).toNat (X25519_1Bio.getSReg st cin).toNat
    CoreIoExec (activeCoreId c) (pureOffsTrace (mulBase c) (wmacPpOffs o))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + (o + 24)) ∧
        s.eventMask = st.eventMask ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧ s.regs.X4 = st.regs.X4 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧ s.regs.X10 = st.regs.X10 ∧
        s.regs.X11 = st.regs.X11 ∧ s.regs.X12 = st.regs.X12 ∧
        (∀ r, (r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x26) → r ≠ wdst → r ≠ cout →
          X25519_1Bio.getSReg s r = X25519_1Bio.getSReg st r) ∧
        (X25519_1Bio.getSReg s wdst).toNat = res.1 ∧
        (X25519_1Bio.getSReg s cout).toNat = res.2) := by
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc
  subst tr
  subst pwb
  subst hpc
  have hpcSum : BitVec.ofNat 32 (mulBase c + o) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
      2#32 = BitVec.ofNat 32 (mulBase c + (o + 24)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + o),
     ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hw := wmac_bv_eq_wmacPP (X25519_1Bio.getSReg st0 ai) r27
    (X25519_1Bio.getSReg st0 wdst) (X25519_1Bio.getSReg st0 cin)
  rcases hreg with ⟨rfl, rfl, rfl, rfl | rfl | rfl | rfl⟩ |
    ⟨rfl, rfl, rfl, rfl | rfl | rfl | rfl⟩ |
    ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  all_goals
    have hExec := coreIoExec_of_slBlock c (mulBase c + o) 8 _ st0 im [] hdec hload rfl rfl rfl
      (by
        dsimp only [shiftOps, List.map, wmacPpRel, SLBlockPre, MiniPre, execMini]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only at hExec
    rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl, pureRelTrace_wmacPp] at hExec
    refine hExec.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', hnt', hnp'⟩ => ?_
    dsimp only [st0, shiftOps, List.map, wmacPpRel, evalSLBlock, execMini, evalBinOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs hm
    subst hs
    subst hm
    dsimp only [st0, X25519_1Bio.getSReg, BioRegs.get] at hw ⊢
    refine ⟨rfl, hld', rfl, rfl, hpcSum, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun r hr hnw hnc => by
        rcases hr with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hnw | exact absurd rfl hnc | rfl,
      hw.1, hw.2⟩

private theorem p2HeadA_exec (c : Fin 3) (o ofs : Nat) (st : BioCoreState) (im : Imem)
    (bPtr pPtr : BitVec 32) (hofs : ofs = 0 ∨ ofs = 4 ∨ ofs = 8 ∨ ofs = 12)
    (hb : isLocalWordRange bPtr 4) (hp : isCoreStackRange c pPtr 4)
    (hdec : decodeSLBlock c (mulBase c + o) 6 = some (shiftOps (mulBase c) (p2HeadARel o ofs)))
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + o))
    (ha2 : st.regs.X12 = bPtr) (ha1 : st.regs.X11 = pPtr) :
    let bj := im.readWord ((bPtr + BitVec.ofNat 32 ofs).extractLsb' 2 10)
    let prev := im.readWord ((pPtr + BitVec.ofNat 32 ofs).extractLsb' 2 10)
    let s1 := st.regs.X8 * bj + prev
    CoreIoExec (activeCoreId c) (pureRelTrace (mulBase c) (p2HeadARel o ofs))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + (o + 20)) ∧
        s.eventMask = bj ∧ s.regs.X1 = Kraken.RISCV.rvMulhu st.regs.X8 bj ∧
        s.regs.X13 = s1 ∧ s.regs.X15 = (if s1.ult prev = true then 1#32 else 0#32) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧ s.regs.X4 = st.regs.X4 ∧
        s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧ s.regs.X10 = st.regs.X10 ∧
        s.regs.X11 = pPtr ∧ s.regs.X12 = bPtr ∧ s.gpioMask = st.gpioMask) := by
  have h4 : (Int64.ofNat ofs).toBitVec.setWidth 32 = BitVec.ofNat 32 ofs := by
    rcases hofs with rfl | rfl | rfl | rfl <;> decide
  have hofs_le : ofs ≤ 12 ∧ ofs % 4 = 0 := by rcases hofs with rfl | rfl | rfl | rfl <;> decide
  rcases hb with ⟨hbAl, hbLt⟩
  rcases hp with ⟨hpLo, hpAl, hpLt⟩
  have hbLoc : isLocalWordAddr (bPtr + (Int64.ofNat ofs).toBitVec.setWidth 32) := by
    rw [h4]
    have := bv32_add_const_toNat (a := bPtr) (k := ofs) (by omega)
    exact ⟨by omega, by omega⟩
  have hpLoc : isLocalWordAddr (pPtr + (Int64.ofNat ofs).toBitVec.setWidth 32) := by
    rw [h4]
    have := bv32_add_const_toNat (a := pPtr) (k := ofs) (by omega)
    exact ⟨by omega, by omega⟩
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc ha1 ha2
  subst tr
  subst pwb
  subst hpc
  subst r11
  subst r12
  have hpcSum : BitVec.ofNat 32 (mulBase c + o) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (mulBase c + (o + 20)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + o),
     ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, pPtr, bPtr, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hExec := coreIoExec_of_slBlock c (mulBase c + o) 6 _ st0 im [] hdec hload rfl rfl rfl
    (by
      dsimp only [st0, shiftOps, List.map, p2HeadARel, SLBlockPre, MiniPre, execMini,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨hbLoc, trivial, trivial, hpLoc, trivial, trivial, trivial⟩)
  dsimp only at hExec
  rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl] at hExec
  refine hExec.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', _, _⟩ => ?_
  dsimp only [st0, shiftOps, List.map, p2HeadARel, evalSLBlock, execMini, evalBinOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs hm
  rw [h4] at hs
  subst hs
  subst hm
  exact ⟨rfl, hld', rfl, rfl, hpcSum, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

private theorem p2HeadB_exec (c : Fin 3) (o ofs : Nat) (w0 : Kraken.RISCV.Reg)
    (st : BioCoreState) (im : Imem) (pPtr : BitVec 32)
    (hw0 : w0 = .x5 ∨ w0 = .x6 ∨ w0 = .x7 ∨ w0 = .x26)
    (hofs : ofs = 0 ∨ ofs = 4 ∨ ofs = 8 ∨ ofs = 12)
    (hp : isCoreStackRange c pPtr 4)
    (hdec : decodeSLBlock c (mulBase c + (o + 20)) 5 =
      some (shiftOps (mulBase c) (p2HeadBRel o ofs w0)))
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + (o + 20))) (ha1 : st.regs.X11 = pPtr) :
    let v0 := X25519_1Bio.getSReg st w0
    let s2 := st.regs.X13 + v0
    let im' := im.writeWord ((pPtr + BitVec.ofNat 32 ofs).extractLsb' 2 10) s2
    CoreIoExec (activeCoreId c) (pureRelTrace (mulBase c) (p2HeadBRel o ofs w0))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im' ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + (o + 32)) ∧
        s.eventMask = st.eventMask ∧
        s.regs.X1 = st.regs.X1 + st.regs.X15 + (if s2.ult v0 = true then 1#32 else 0#32) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧ s.regs.X4 = st.regs.X4 ∧
        s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧ s.regs.X10 = st.regs.X10 ∧
        s.regs.X11 = pPtr ∧ s.regs.X12 = st.regs.X12 ∧ s.gpioMask = st.gpioMask) := by
  have h4 : (Int64.ofNat ofs).toBitVec.setWidth 32 = BitVec.ofNat 32 ofs := by
    rcases hofs with rfl | rfl | rfl | rfl <;> decide
  have hofs_le : ofs ≤ 12 ∧ ofs % 4 = 0 := by rcases hofs with rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hpLo, hpAl, hpLt⟩
  have hpStk : isCoreStackAddr c (pPtr + (Int64.ofNat ofs).toBitVec.setWidth 32) := by
    rw [h4]
    have := bv32_add_const_toNat (a := pPtr) (k := ofs) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc ha1
  subst tr
  subst pwb
  subst hpc
  subst r11
  have hpcSum : BitVec.ofNat 32 (mulBase c + (o + 20)) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (mulBase c + (o + 32)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + (o + 20)),
     ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, pPtr, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  rcases hw0 with rfl | rfl | rfl | rfl
  all_goals
    have hExec :=
      coreIoExec_of_slBlock c (mulBase c + (o + 20)) 5 _ st0 im [] hdec hload rfl rfl rfl
      (by
        dsimp only [st0, shiftOps, List.map, p2HeadBRel, SLBlockPre, MiniPre, execMini,
          X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
        exact ⟨trivial, hpStk, trivial, trivial, trivial, trivial⟩)
    dsimp only at hExec
    rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl] at hExec
    refine hExec.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', _, _⟩ => ?_
    dsimp only [st0, shiftOps, List.map, p2HeadBRel, evalSLBlock, execMini, evalBinOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs hm
    rw [h4] at hm
    subst hs
    subst hm
    exact ⟨rfl, hld', rfl, rfl, hpcSum, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩

private theorem p2Head_exec (c : Fin 3) (j : Fin 4) (st : BioCoreState) (im : Imem)
    (bPtr pPtr : BitVec 32)
    (hb : isLocalWordRange bPtr 4) (hp : isCoreStackRange c pPtr 4)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + p2StepOff j))
    (ha2 : st.regs.X12 = bPtr) (ha1 : st.regs.X11 = pPtr) :
    let w0 := (p2StepRegs j).1
    let bj := im.readWord ((bPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10)
    let prev := im.readWord ((pPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10)
    let res0 := wmacPP st.regs.X8.toNat bj.toNat prev.toNat (X25519_1Bio.getSReg st w0).toNat
    let im' := im.writeWord ((pPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10)
      (BitVec.ofNat 32 res0.1)
    CoreIoExec (activeCoreId c) (pureOffsTrace (mulBase c) (p2HeadOffs (p2StepOff j)))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im' ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + (p2StepOff j + 32)) ∧
        s.eventMask = bj ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧ s.regs.X4 = st.regs.X4 ∧
        s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧ s.regs.X10 = st.regs.X10 ∧
        s.regs.X11 = pPtr ∧ s.regs.X12 = bPtr ∧ s.gpioMask = st.gpioMask ∧
        s.regs.X1.toNat = res0.2) := by
  have hofs : 4 * j.val = 0 ∨ 4 * j.val = 4 ∨ 4 * j.val = 8 ∨ 4 * j.val = 12 := by
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;> decide
  have hw0 : (p2StepRegs j).1 = .x5 ∨ (p2StepRegs j).1 = .x6 ∨
      (p2StepRegs j).1 = .x7 ∨ (p2StepRegs j).1 = .x26 := by
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp [p2StepRegs]
  have hA := p2HeadA_exec c (p2StepOff j) (4 * j.val) st im bPtr pPtr hofs hb hp
    (dec_p2HeadA c j) hload hnt hnp hpc ha2 ha1
  rw [← pureRelTrace_p2Head]
  dsimp only [p2HeadRel, pureRelTrace]
  rw [List.map_append]
  refine hA.bind fun s1 m1 ⟨hm1, hld1, hnt1, hnp1, hpc1, hev1, hx1_1, hx13_1, hx15_1, hx2_1,
      hx3_1, hx4_1, hx5_1, hx6_1, hx7_1, hx8_1, hx9_1, hx10_1, hx11_1, hx12_1, hx26_1⟩ => ?_
  have hB := p2HeadB_exec c (p2StepOff j) (4 * j.val) (p2StepRegs j).1 s1 m1 pPtr hw0 hofs hp
    (dec_p2HeadB c j) hld1 hnt1 hnp1 hpc1 hx11_1
  refine hB.conseq (fun _ _ h => h) fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hev2, hx1_2, hx2_2,
      hx3_2, hx4_2, hx5_2, hx6_2, hx7_2, hx8_2, hx9_2, hx10_2, hx11_2, hx12_2, hx26_2⟩ => ?_
  have hget : X25519_1Bio.getSReg s1 (p2StepRegs j).1 = X25519_1Bio.getSReg st (p2StepRegs j).1 :=
    by
    rcases hw0 with h | h | h | h <;> rw [h] <;>
      simp [X25519_1Bio.getSReg, BioRegs.get, hx5_1, hx6_1, hx7_1, hx26_1]
  have hw := p2_first_bv_eq_wmacPP st.regs.X8
    (im.readWord ((bPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10))
    (im.readWord ((pPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10))
    (X25519_1Bio.getSReg st (p2StepRegs j).1)
  refine ⟨?_, hld2, hnt2, hnp2, hpc2, hev2.trans hev1,
    hx2_2.trans hx2_1, hx3_2.trans hx3_1, hx4_2.trans hx4_1, hx5_2.trans hx5_1,
    hx6_2.trans hx6_1, hx7_2.trans hx7_1, hx8_2.trans hx8_1, hx9_2.trans hx9_1,
    hx10_2.trans hx10_1, hx11_2, hx12_2.trans hx12_1, hx26_2.trans hx26_1, ?_⟩
  · rw [hm2, hm1, hx13_1, hget]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hw.1; omega), hw.1]
  · rw [hx1_2, hx1_1, hx15_1, hx13_1, hget]
    exact hw.2

private theorem p2Step_exec (c : Fin 3) (j : Fin 4) (st : BioCoreState) (im : Imem)
    (bPtr pPtr : BitVec 32)
    (hb : isLocalWordRange bPtr 4) (hp : isCoreStackRange c pPtr 4)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + p2StepOff j))
    (ha2 : st.regs.X12 = bPtr) (ha1 : st.regs.X11 = pPtr) :
    let (w0, w1, w2, w3) := p2StepRegs j
    let bj := im.readWord ((bPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10)
    let prev := im.readWord ((pPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10)
    let res := win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
      bj.toNat prev.toNat
      (X25519_1Bio.getSReg st w0).toNat (X25519_1Bio.getSReg st w1).toNat
      (X25519_1Bio.getSReg st w2).toNat (X25519_1Bio.getSReg st w3).toNat
    let im' := im.writeWord ((pPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10)
      (BitVec.ofNat 32 res.1)
    CoreIoExec (activeCoreId c) (p2StepTrace (mulBase c) j)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im' ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + (p2StepOff j + 0x68)) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧ s.regs.X4 = st.regs.X4 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧ s.regs.X10 = st.regs.X10 ∧
        s.regs.X11 = pPtr ∧ s.regs.X12 = bPtr ∧
        (X25519_1Bio.getSReg s w1).toNat = res.2.1 ∧
        (X25519_1Bio.getSReg s w2).toNat = res.2.2.1 ∧
        (X25519_1Bio.getSReg s w3).toNat = res.2.2.2.1 ∧
        (X25519_1Bio.getSReg s w0).toNat = res.2.2.2.2) := by
  have hHead := p2Head_exec c j st im bPtr pPtr hb hp hload hnt hnp hpc ha2 ha1
  dsimp only [p2StepTrace]
  rw [List.append_assoc, List.append_assoc]
  refine hHead.bind fun s1 m1 ⟨hm1, hld1, hnt1, hnp1, hpc1, hev1, hx2, hx3, hx4, hx5, hx6, hx7,
      hx8, hx9, hx10, hx11, hx12, hx26, hr1⟩ => ?_
  have hw1 := wmacPp_exec c (p2StepOff j + 32) .x9 (p2StepRegs j).2.1 .x1 .x14 s1 m1
    (dec_p2Wmac1 c j) hld1 hnt1 hnp1 hpc1
    (by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp [p2StepRegs])
  refine hw1.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hev2, hx2', hx3', hx4', hx8', hx9',
      hx10', hx11', hx12', hpres2, hw1v, hc1v⟩ => ?_
  have hw2 := wmacPp_exec c (p2StepOff j + 56) .x3 (p2StepRegs j).2.2.1 .x14 .x1 s2 m2
    (dec_p2Wmac2 c j) hld2 hnt2 hnp2 (by simpa only [Nat.add_assoc] using hpc2)
    (by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp [p2StepRegs])
  refine hw2.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hev3, hx2'', hx3'', hx4'', hx8'', hx9'',
      hx10'', hx11'', hx12'', hpres3, hw2v, hc2v⟩ => ?_
  have hw3 := wmacPp_exec c (p2StepOff j + 80) .x4 (p2StepRegs j).2.2.2 .x1 (p2StepRegs j).1 s3 m3
    (dec_p2Wmac3 c j) hld3 hnt3 hnp3 (by simpa only [Nat.add_assoc] using hpc3)
    (by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp [p2StepRegs])
  refine hw3.conseq (fun _ _ h => h) fun s4 m4 ⟨hm4, hld4, hnt4, hnp4, hpc4, _, hx2''', hx3''',
      hx4''', hx8''', hx9''', hx10''', hx11''', hx12''', hpres4, hw3v, hc3v⟩ => ?_
  dsimp only [win4Step] at *
  have hgetS1 : ∀ r, (r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x26) →
      X25519_1Bio.getSReg s1 r = X25519_1Bio.getSReg st r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [X25519_1Bio.getSReg, BioRegs.get, hx5, hx6, hx7,
      hx26]
  have hw1_st : X25519_1Bio.getSReg s4 (p2StepRegs j).2.1 = X25519_1Bio.getSReg s2
    (p2StepRegs j).2.1 := by
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
      dsimp only [p2StepRegs] at hpres3 hpres4 ⊢ <;>
      rw [hpres4 _ (by simp) (by decide) (by decide), hpres3 _ (by simp) (by decide) (by decide)]
  have hw2_st : X25519_1Bio.getSReg s4 (p2StepRegs j).2.2.1 = X25519_1Bio.getSReg s3
    (p2StepRegs j).2.2.1 := by
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
      dsimp only [p2StepRegs] at hpres4 ⊢ <;>
      rw [hpres4 _ (by simp) (by decide) (by decide)]
  have hw2_s2 : X25519_1Bio.getSReg s2 (p2StepRegs j).2.2.1 = X25519_1Bio.getSReg s1
    (p2StepRegs j).2.2.1 := by
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
      dsimp only [p2StepRegs] at hpres2 ⊢ <;>
      rw [hpres2 _ (by simp) (by decide) (by decide)]
  have hw3_s3 : X25519_1Bio.getSReg s3 (p2StepRegs j).2.2.2 = X25519_1Bio.getSReg s1
    (p2StepRegs j).2.2.2 := by
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
      dsimp only [p2StepRegs] at hpres2 hpres3 ⊢ <;>
      rw [hpres3 _ (by simp) (by decide) (by decide), hpres2 _ (by simp) (by decide) (by decide)]
  have hw1_s1 : X25519_1Bio.getSReg s1 (p2StepRegs j).2.1 = X25519_1Bio.getSReg st
    (p2StepRegs j).2.1 :=
    hgetS1 _ (by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp [p2StepRegs])
  have hw2_s1 : X25519_1Bio.getSReg s1 (p2StepRegs j).2.2.1 = X25519_1Bio.getSReg st
    (p2StepRegs j).2.2.1 :=
    hgetS1 _ (by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp [p2StepRegs])
  have hw3_s1 : X25519_1Bio.getSReg s1 (p2StepRegs j).2.2.2 = X25519_1Bio.getSReg st
    (p2StepRegs j).2.2.2 :=
    hgetS1 _ (by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> simp [p2StepRegs])
  have h1r : (X25519_1Bio.getSReg s1 .x1).toNat = (wmacPP st.regs.X8.toNat
      (im.readWord ((bPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10)).toNat
      (im.readWord ((pPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10)).toNat
      (X25519_1Bio.getSReg st (p2StepRegs j).1).toNat).2 := hr1
  have h9s1 : X25519_1Bio.getSReg s1 .x9 = st.regs.X9 := hx9
  have h3s2 : X25519_1Bio.getSReg s2 .x3 = st.regs.X3 := hx3'.trans hx3
  have h4s3 : X25519_1Bio.getSReg s3 .x4 = st.regs.X4 := hx4''.trans (hx4'.trans hx4)
  rw [h9s1, hev1, hw1_s1, h1r] at hw1v hc1v
  rw [h3s2, hev2, hev1, hw2_s2, hw2_s1, hc1v] at hw2v hc2v
  rw [h4s3, hev3, hev2, hev1, hw3_s3, hw3_s1, hc2v] at hw3v hc3v
  refine ⟨by rw [hm4, hm3, hm2, hm1], hld4, hnt4, hnp4,
    by simpa only [Nat.add_assoc] using hpc4,
    hx2'''.trans (hx2''.trans (hx2'.trans hx2)),
    hx3'''.trans (hx3''.trans (hx3'.trans hx3)),
    hx4'''.trans (hx4''.trans (hx4'.trans hx4)),
    hx8'''.trans (hx8''.trans (hx8'.trans hx8)),
    hx9'''.trans (hx9''.trans (hx9'.trans hx9)),
    hx10'''.trans (hx10''.trans (hx10'.trans hx10)),
    hx11'''.trans (hx11''.trans (hx11'.trans hx11)),
    hx12'''.trans (hx12''.trans (hx12'.trans hx12)),
    by rw [hw1_st]; exact hw1v, by rw [hw2_st]; exact hw2v, hw3v, hc3v⟩

private theorem p2Step_exec_val (c : Fin 3) (j : Fin 4) (st : BioCoreState) (im : Imem)
    (bPtr pPtr a0 a1 a2 a3 bj prev : BitVec 32) (w0v w1v w2v w3v : Nat)
    (r : Nat × Nat × Nat × Nat × Nat)
    (hb : isLocalWordRange bPtr 4) (hp : isCoreStackRange c pPtr 4)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + p2StepOff j))
    (ha2 : st.regs.X12 = bPtr) (ha1 : st.regs.X11 = pPtr)
    (hx8 : st.regs.X8 = a0) (hx9 : st.regs.X9 = a1) (hx3 : st.regs.X3 = a2) (hx4 : st.regs.X4 = a3)
    (hbj : im.readWord ((bPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10) = bj)
    (hpr : im.readWord ((pPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10) = prev)
    (hw0 : (X25519_1Bio.getSReg st (p2StepRegs j).1).toNat = w0v)
    (hw1 : (X25519_1Bio.getSReg st (p2StepRegs j).2.1).toNat = w1v)
    (hw2 : (X25519_1Bio.getSReg st (p2StepRegs j).2.2.1).toNat = w2v)
    (hw3 : (X25519_1Bio.getSReg st (p2StepRegs j).2.2.2).toNat = w3v)
    (hr : win4Step a0.toNat a1.toNat a2.toNat a3.toNat bj.toNat prev.toNat w0v w1v w2v w3v = r) :
    CoreIoExec (activeCoreId c) (p2StepTrace (mulBase c) j)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im.writeWord ((pPtr + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10)
          (BitVec.ofNat 32 r.1) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + (p2StepOff j + 0x68)) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = a2 ∧ s.regs.X4 = a3 ∧
        s.regs.X8 = a0 ∧ s.regs.X9 = a1 ∧ s.regs.X10 = st.regs.X10 ∧
        s.regs.X11 = pPtr ∧ s.regs.X12 = bPtr ∧
        (X25519_1Bio.getSReg s (p2StepRegs j).2.1).toNat = r.2.1 ∧
        (X25519_1Bio.getSReg s (p2StepRegs j).2.2.1).toNat = r.2.2.1 ∧
        (X25519_1Bio.getSReg s (p2StepRegs j).2.2.2).toNat = r.2.2.2.1 ∧
        (X25519_1Bio.getSReg s (p2StepRegs j).1).toNat = r.2.2.2.2) := by
  rcases fin4_eq j with rfl | rfl | rfl | rfl
  all_goals
    refine (p2Step_exec c _ st im bPtr pPtr hb hp hload hnt hnp hpc ha2 ha1).conseq
      (fun _ _ h => h) fun s m h => ?_
    dsimp only [p2StepRegs] at h hw0 hw1 hw2 hw3 ⊢
    rw [hx8, hx9, hx3, hx4, hbj, hpr, hw0, hw1, hw2, hw3, hr] at h
    exact h

private theorem win4Step_eq (a0 a1 a2 a3 bj prev w0 w1 w2 w3 : Nat) :
    win4Step a0 a1 a2 a3 bj prev w0 w1 w2 w3 =
      ((wmacPP a0 bj prev w0).1,
       (wmacPP a1 bj w1 (wmacPP a0 bj prev w0).2).1,
       (wmacPP a2 bj w2 (wmacPP a1 bj w1 (wmacPP a0 bj prev w0).2).2).1,
       (wmacPP a3 bj w3 (wmacPP a2 bj w2 (wmacPP a1 bj w1 (wmacPP a0 bj prev w0).2).2).2).1,
       (wmacPP a3 bj w3 (wmacPP a2 bj w2 (wmacPP a1 bj w1 (wmacPP a0 bj prev w0).2).2).2).2) := rfl

private theorem peelJ0_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (bPtr pPtr : BitVec 32)
    (hb : isLocalWordRange bPtr 4) (hp : isCoreStackRange c pPtr 4)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x02c))
    (ha2 : st.regs.X12 = bPtr) (ha1 : st.regs.X11 = pPtr) :
    let b0 := im.readWord (bPtr.extractLsb' 2 10)
    let p0 := im.readWord (pPtr.extractLsb' 2 10)
    let res := win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
      b0.toNat p0.toNat 0 0 0 0
    let im' := im.writeWord (pPtr.extractLsb' 2 10) (BitVec.ofNat 32 res.1)
    CoreIoExec (activeCoreId c)
      (pureOffsTrace (mulBase c) mulPeelAOffs ++ pureOffsTrace (mulBase c) mulPeelBOffs ++
        [(BitVec.ofNat 32 (mulBase c + 0x076), .pure)])
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im' ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + p2StepOff 1) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧ s.regs.X4 = st.regs.X4 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧ s.regs.X10 = 2#32 ∧
        s.regs.X11 = pPtr ∧ s.regs.X12 = bPtr ∧
        s.regs.X6.toNat = res.2.1 ∧ s.regs.X7.toNat = res.2.2.1 ∧
        s.gpioMask.toNat = res.2.2.2.1 ∧ s.regs.X5.toNat = res.2.2.2.2) := by
  rcases hb with ⟨hbAl, hbLt⟩
  rcases hp with ⟨hpLo, hpAl, hpLt⟩
  have hbLoc : isLocalWordAddr (bPtr + (0 : Int64).toBitVec.setWidth 32) := by
    have : bPtr + (0 : Int64).toBitVec.setWidth 32 = bPtr := BitVec.add_zero _
    rw [this]
    exact ⟨by omega, hbAl⟩
  have hpStk : isCoreStackAddr c (pPtr + (0 : Int64).toBitVec.setWidth 32) := by
    have : pPtr + (0 : Int64).toBitVec.setWidth 32 = pPtr := BitVec.add_zero _
    rw [this]
    exact ⟨hpLo, by omega, hpAl⟩
  have hpLoc : isLocalWordAddr (pPtr + (0 : Int64).toBitVec.setWidth 32) :=
    ⟨hpStk.2.1, hpStk.2.2⟩
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc ha1 ha2
  subst tr
  subst pwb
  subst hpc
  subst r11
  subst r12
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x02c),
     ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, pPtr, bPtr, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hA := coreIoExec_of_slBlock c (mulBase c + 0x02c) 8 _ st0 im [] (dec_mulPeelA c)
    hload rfl rfl rfl (by
      dsimp only [st0, shiftOps, List.map, mulPeelA, SLBlockPre, MiniPre, execMini,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨hbLoc, trivial, trivial, hpLoc, trivial, trivial, hpStk, trivial, trivial⟩)
  dsimp only at hA
  rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im (by decide)] at hA
  have hpcA : BitVec.ofNat 32 (mulBase c + 0x02c) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      2#32 + 2#32 = BitVec.ofNat 32 (mulBase c + 0x044) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpcB1 : BitVec.ofNat 32 (mulBase c + 0x044) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (mulBase c + 0x054) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpcB2 : BitVec.ofNat 32 (mulBase c + 0x054) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (mulBase c + 0x064) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpcB3 : BitVec.ofNat 32 (mulBase c + 0x064) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 =
      BitVec.ofNat 32 (mulBase c + 0x076) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hTgt :
    (BitVec.ofNat 32 (mulBase c + 0x076) + (106 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + p2StepOff 1) := by
    rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have h0eq : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  let b0 := im.readWord (bPtr.extractLsb' 2 10)
  let p0 := im.readWord (pPtr.extractLsb' 2 10)
  let res := win4Step r8.toNat r9.toNat r3.toNat r4.toNat b0.toNat p0.toNat 0 0 0 0
  let im' := im.writeWord (pPtr.extractLsb' 2 10) (BitVec.ofNat 32 res.1)
  have hAB : CoreIoExec (activeCoreId c)
      (pureRelTrace (mulBase c) mulPeelA ++ pureRelTrace (mulBase c) mulPeelB)
      (fun s m => s = st0 ∧ m = im)
      (fun s m => m = im' ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x076) ∧
        s.regs.X2 = r2 ∧ s.regs.X3 = r3 ∧ s.regs.X4 = r4 ∧
        s.regs.X8 = r8 ∧ s.regs.X9 = r9 ∧ s.regs.X10 = 2#32 ∧
        s.regs.X11 = pPtr ∧ s.regs.X12 = bPtr ∧
        s.regs.X6.toNat = res.2.1 ∧ s.regs.X7.toNat = res.2.2.1 ∧
        s.gpioMask.toNat = res.2.2.2.1 ∧ s.regs.X5.toNat = res.2.2.2.2) := by
    refine hA.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
    dsimp only [st0, shiftOps, List.map, mulPeelA, evalSLBlock, execMini, evalBinOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
    rw [h0eq, BitVec.add_zero, BitVec.add_zero] at hs1 hm1
    rw [hpcA] at hs1
    have hcomm0 : wmacPP r8.toNat b0.toNat p0.toNat 0 = wmacPP r8.toNat b0.toNat 0 p0.toNat := by
      have ha := wmacPP_exact r8.toNat b0.toNat p0.toNat 0 r8.isLt b0.isLt p0.isLt (by decide)
      have hb := wmacPP_exact r8.toNat b0.toNat 0 p0.toNat r8.isLt b0.isLt (by decide) p0.isLt
      exact Prod.ext (by omega) (by omega)
    have hw0 := p1_first_bv_eq_wmacPP r8 b0 p0
    have hm1Eq : m1 = im' := by
      rw [hm1]
      dsimp only [im', res]
      rw [win4Step_eq]
      dsimp only
      rw [hcomm0]
      exact congrArg (im.writeWord _) (BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hw0.1; omega), hw0.1]))
    have hx1_1 : s1.regs.X1.toNat = (wmacPP r8.toNat b0.toNat p0.toNat 0).2 := by
      rw [hs1, hcomm0]
      exact hw0.2
    have hpc1 : s1.pc = BitVec.ofNat 32 (mulBase c + 0x044) := by rw [hs1]
    have hB1 := coreIoExec_of_slBlock c (mulBase c + 0x044) 5 _ s1 m1 [] (dec_mulPeelB1 c)
      hld1 hnt1 hnp1 hpc1 (by
        dsimp only [shiftOps, List.map, mulPeelB1, SLBlockPre, MiniPre, execMini]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only at hB1
    rw [evalSLBlock_trace_pureRel (mulBase c) _ s1 m1 rfl] at hB1
    have hBtrace : pureRelTrace (mulBase c) mulPeelB =
        pureRelTrace (mulBase c) mulPeelB1 ++
        (pureRelTrace (mulBase c) mulPeelB2 ++ pureRelTrace (mulBase c) mulPeelB3) := by
      simp [mulPeelB, pureRelTrace, List.map_append, List.append_assoc]
    rw [hBtrace]
    refine hB1.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
    have hpc2 : s2.pc = BitVec.ofNat 32 (mulBase c + 0x054) := by
      rw [hs2]
      dsimp only [shiftOps, List.map, mulPeelB1, evalSLBlock, execMini]
      rw [hpc1, hpcB1]
    have hB2 := coreIoExec_of_slBlock c (mulBase c + 0x054) 5 _ s2 m2 [] (dec_mulPeelB2 c)
      hld2 hnt2 hnp2 hpc2 (by
        dsimp only [shiftOps, List.map, mulPeelB2, SLBlockPre, MiniPre, execMini]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only at hB2
    rw [evalSLBlock_trace_pureRel (mulBase c) _ s2 m2 rfl] at hB2
    refine hB2.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
    have hpc3 : s3.pc = BitVec.ofNat 32 (mulBase c + 0x064) := by
      rw [hs3]
      dsimp only [shiftOps, List.map, mulPeelB2, evalSLBlock, execMini]
      rw [hpc2, hpcB2]
    have hB3 := coreIoExec_of_slBlock c (mulBase c + 0x064) 6 _ s3 m3 [] (dec_mulPeelB3 c)
      hld3 hnt3 hnp3 hpc3 (by
        dsimp only [shiftOps, List.map, mulPeelB3, SLBlockPre, MiniPre, execMini]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only at hB3
    rw [evalSLBlock_trace_pureRel (mulBase c) _ s3 m3 rfl] at hB3
    refine hB3.conseq (fun _ _ h => h) fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
    have hpc4 : s4.pc = BitVec.ofNat 32 (mulBase c + 0x076) := by
      rw [hs4]
      dsimp only [shiftOps, List.map, mulPeelB3, evalSLBlock, execMini]
      rw [hpc3, hpcB3]
    have hs1r : s1.regs.X2 = r2 ∧ s1.regs.X3 = r3 ∧ s1.regs.X4 = r4 ∧ s1.regs.X8 = r8 ∧
        s1.regs.X9 = r9 ∧ s1.regs.X11 = pPtr ∧ s1.regs.X12 = bPtr ∧ s1.eventMask = b0 := by
      rw [hs1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hw1 := p1_first_bv_eq_wmacPP r9 b0 s1.regs.X1
    have hs2r : s2.regs.X2 = r2 ∧ s2.regs.X3 = r3 ∧ s2.regs.X4 = r4 ∧ s2.regs.X8 = r8 ∧
        s2.regs.X9 = r9 ∧ s2.regs.X10 = 2#32 ∧ s2.regs.X11 = pPtr ∧ s2.regs.X12 = bPtr ∧
        s2.eventMask = b0 ∧ s2.regs.X6.toNat = (wmacPP r9.toNat b0.toNat 0 s1.regs.X1.toNat).1 ∧
        (s2.regs.X14 + s2.regs.X15).toNat = (wmacPP r9.toNat b0.toNat 0 s1.regs.X1.toNat).2 := by
      rw [hs2]; dsimp only [shiftOps, List.map, mulPeelB1, evalSLBlock, execMini, evalBinOp3,
        evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      rw [hs1r.1, hs1r.2.1, hs1r.2.2.1, hs1r.2.2.2.1, hs1r.2.2.2.2.1, hs1r.2.2.2.2.2.1,
        hs1r.2.2.2.2.2.2.1, hs1r.2.2.2.2.2.2.2]
      exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, hw1.1, hw1.2⟩
    have hw2 := p1_first_bv_eq_wmacPP r3 b0 (s2.regs.X14 + s2.regs.X15)
    have hs3r : s3.regs.X2 = r2 ∧ s3.regs.X3 = r3 ∧ s3.regs.X4 = r4 ∧ s3.regs.X6 = s2.regs.X6 ∧
        s3.regs.X8 = r8 ∧ s3.regs.X9 = r9 ∧ s3.regs.X10 = 2#32 ∧ s3.regs.X11 = pPtr ∧
        s3.regs.X12 = bPtr ∧ s3.eventMask = b0 ∧
        s3.regs.X7.toNat = (wmacPP r3.toNat b0.toNat 0 (s2.regs.X14 + s2.regs.X15).toNat).1 ∧
        (s3.regs.X1 + s3.regs.X15).toNat =
          (wmacPP r3.toNat b0.toNat 0 (s2.regs.X14 + s2.regs.X15).toNat).2 := by
      rw [hs3]; dsimp only [shiftOps, List.map, mulPeelB2, evalSLBlock, execMini, evalBinOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      rw [hs2r.1, hs2r.2.1, hs2r.2.2.1, hs2r.2.2.2.1, hs2r.2.2.2.2.1, hs2r.2.2.2.2.2.1,
        hs2r.2.2.2.2.2.2.1, hs2r.2.2.2.2.2.2.2.1, hs2r.2.2.2.2.2.2.2.2.1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw2.1, hw2.2⟩
    have hw3 := p1_first_bv_eq_wmacPP r4 b0 (s3.regs.X1 + s3.regs.X15)
    have hs4r : s4.regs.X2 = r2 ∧ s4.regs.X3 = r3 ∧ s4.regs.X4 = r4 ∧ s4.regs.X6 = s2.regs.X6 ∧
        s4.regs.X7 = s3.regs.X7 ∧ s4.regs.X8 = r8 ∧ s4.regs.X9 = r9 ∧ s4.regs.X10 = 2#32 ∧
        s4.regs.X11 = pPtr ∧ s4.regs.X12 = bPtr ∧
        s4.gpioMask.toNat = (wmacPP r4.toNat b0.toNat 0 (s3.regs.X1 + s3.regs.X15).toNat).1 ∧
        s4.regs.X5.toNat = (wmacPP r4.toNat b0.toNat 0 (s3.regs.X1 + s3.regs.X15).toNat).2 := by
      rw [hs4]; dsimp only [shiftOps, List.map, mulPeelB3, evalSLBlock, execMini, evalBinOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      rw [hs3r.1, hs3r.2.1, hs3r.2.2.1, hs3r.2.2.2.1, hs3r.2.2.2.2.1, hs3r.2.2.2.2.2.1,
        hs3r.2.2.2.2.2.2.1, hs3r.2.2.2.2.2.2.2.1, hs3r.2.2.2.2.2.2.2.2.1, hs3r.2.2.2.2.2.2.2.2.2.1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw3.1, hw3.2⟩
    have hm4Eq : m4 = im' := by
      rw [hm4, hm3, hm2]; dsimp only [shiftOps, List.map, mulPeelB1, mulPeelB2, mulPeelB3,
        evalSLBlock, execMini]; exact hm1Eq
    dsimp only [res]
    rw [win4Step_eq]
    dsimp only
    refine ⟨hm4Eq, hld4, hnt4, hnp4, hpc4, hs4r.1, hs4r.2.1, hs4r.2.2.1, hs4r.2.2.2.2.2.1,
      hs4r.2.2.2.2.2.2.1, hs4r.2.2.2.2.2.2.2.1, hs4r.2.2.2.2.2.2.2.2.1, hs4r.2.2.2.2.2.2.2.2.2.1,
      ?_, ?_, ?_, ?_⟩
    · rw [hs4r.2.2.2.1, hs2r.2.2.2.2.2.2.2.2.2.1, hx1_1]
    · rw [hs4r.2.2.2.2.1, hs3r.2.2.2.2.2.2.2.2.2.2.1, hs2r.2.2.2.2.2.2.2.2.2.2, hx1_1]
    · rw [hs4r.2.2.2.2.2.2.2.2.2.2.1, hs3r.2.2.2.2.2.2.2.2.2.2.2, hs2r.2.2.2.2.2.2.2.2.2.2, hx1_1]
    · rw [hs4r.2.2.2.2.2.2.2.2.2.2.2, hs3r.2.2.2.2.2.2.2.2.2.2.2, hs2r.2.2.2.2.2.2.2.2.2.2, hx1_1]
  rw [← pureRelTrace_mulPeelA, ← pureRelTrace_mulPeelB]
  refine hAB.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx2, hx3, hx4, hx8, hx9, hx10, hx11,
      hx12, hr6, hr7, hr26, hr5⟩ => ?_
  have hJ := coreIoExec_jal c (mulBase c + 0x076) .x0 106 2 _ _ s2 m2
    (chk_mulJPeel c) rfl hTgt hld2 hnt2 hnp2 hpc2
  exact hJ.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => by
    subst hs3
    subst hm3
    exact ⟨hm2, hld3, hnt3, hnp3, rfl, hx2, hx3, hx4, hx8, hx9, hx10, hx11, hx12,
      hr6, hr7, hr26, hr5⟩

private theorem win4Pass_cons (a0 a1 a2 a3 bj p : Nat) (bs ps : List Nat) (w0 w1 w2 w3 : Nat) :
    win4Pass a0 a1 a2 a3 (bj :: bs) (p :: ps) w0 w1 w2 w3 =
      (win4Step a0 a1 a2 a3 bj p w0 w1 w2 w3).1 ::
        win4Pass a0 a1 a2 a3 bs ps
          (win4Step a0 a1 a2 a3 bj p w0 w1 w2 w3).2.1
          (win4Step a0 a1 a2 a3 bj p w0 w1 w2 w3).2.2.1
          (win4Step a0 a1 a2 a3 bj p w0 w1 w2 w3).2.2.2.1
          (win4Step a0 a1 a2 a3 bj p w0 w1 w2 w3).2.2.2.2 := rfl

private theorem readWord_writeWord_idx_ne (m : Imem) (base : BitVec 32) (n i k : Nat)
    (v : BitVec 32) (hal : base.toNat % 4 = 0) (hlt : base.toNat + 4 * n ≤ 0x1000)
    (hi : i < n) (hk : k < n) (hne : i ≠ k) :
    (m.writeWord ((base + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) v).readWord
      ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
    m.readWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  have h1 : ((base + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10).toNat = base.toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
    omega
  have h2 : ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
    omega
  have := congrArg BitVec.toNat heq
  omega

private theorem mulLoopTail_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (pPtr bPtr : BitVec 32) (isFirst : Bool)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x218))
    (hx10 : st.regs.X10 = if isFirst then 2#32 else 1#32)
    (hx11 : st.regs.X11 = pPtr) (hx12 : st.regs.X12 = bPtr) :
    CoreIoExec (activeCoreId c)
      (pureOffsTrace (mulBase c) mulLoopIncOffs ++ [(BitVec.ofNat 32 (mulBase c + 0x220), .pure)])
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + if isFirst then p2StepOff 0 else 0x224) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧ s.regs.X4 = st.regs.X4 ∧
        s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧
        s.regs.X10 = (if isFirst then 1#32 else 0#32) ∧
        s.regs.X11 = pPtr + 16#32 ∧ s.regs.X12 = bPtr + 16#32 ∧
        s.gpioMask = st.gpioMask) := by
  have hLoopTgt :
    (BitVec.ofNat 32 (mulBase c + 0x220) + (-424 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + p2StepOff 0) := by
    rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have hLoopFall : BitVec.ofNat 32 (mulBase c + 0x220) + 4#32 =
      BitVec.ofNat 32 (mulBase c + 0x224) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpc220 : BitVec.ofNat 32 (mulBase c + 0x218) + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (mulBase c + 0x220) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx10 hx11 hx12
  subst tr
  subst pwb
  subst hpc
  subst hx10
  subst r11
  subst r12
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x218),
     ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, if isFirst then 2#32 else 1#32, pPtr, bPtr, r13, r14,
       r15⟩,
     r26, r27, false, none⟩
  have hInc := coreIoExec_of_slBlock c (mulBase c + 0x218) 3 _ st0 im [] (dec_mulLoopInc c)
    hload rfl rfl rfl (by
      dsimp only [st0, shiftOps, List.map, mulLoopIncRel, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial⟩)
  dsimp only at hInc
  rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl, pureRelTrace_mulLoopInc] at hInc
  refine hInc.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  dsimp only [st0, shiftOps, List.map, mulLoopIncRel, evalSLBlock, execMini, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
  have hs1Pc : s1.pc = BitVec.ofNat 32 (mulBase c + 0x220) := by rw [hs1, hpc220]
  have hBr := coreIoExec_branch c (mulBase c + 0x220) 1 .x10 .x0 (-424) 4 _ _ s1 m1
    (chk_mulBnezLoop c) hLoopTgt hLoopFall hld1 hnt1 hnp1 hs1Pc
  refine hBr.conseq (fun _ _ h => h) fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst hs2
  subst hm2
  subst hs1
  subst hm1
  cases isFirst
  · refine ⟨rfl, hld2, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only; decide,
      rfl, rfl, rfl⟩
    simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
    rfl
  · refine ⟨rfl, hld2, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only; decide,
      rfl, rfl, rfl⟩
    simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
    rfl

private theorem readWord_writeWord_disj (m : Imem) (pPtr bPtr : BitVec 32) (n i k : Nat)
    (v : BitVec 32) (hp : pPtr.toNat % 4 = 0 ∧ pPtr.toNat + 4 * n ≤ 0x1000)
    (hb : bPtr.toNat % 4 = 0 ∧ bPtr.toNat + 4 * n ≤ 0x1000)
    (hdisj : rangesDisjoint bPtr (4 * n) pPtr (4 * n)) (hi : i < n) (hk : k < n) :
    (m.writeWord ((pPtr + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) v).readWord
      ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
    m.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  have h1 : ((pPtr + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10).toNat = pPtr.toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
    omega
  have h2 : ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = bPtr.toNat / 4 + k := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
    omega
  have := congrArg BitVec.toNat heq
  rcases hdisj with hd | hd <;> omega

private theorem win4FirstHalf_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (bPtr pPtr : BitVec 32) (b0 b1 b2 b3 p0 p1 p2 p3 : BitVec 32)
    (hb : isLocalWordRange bPtr 4) (hp : isCoreStackRange c pPtr 4)
    (hdisj : rangesDisjoint bPtr 16 pPtr 16)
    (hbs : readWords im bPtr 4 = [b0, b1, b2, b3])
    (hprevs : readWords im pPtr 4 = [p0, p1, p2, p3])
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x02c))
    (ha2 : st.regs.X12 = bPtr) (ha1 : st.regs.X11 = pPtr) :
    let res := win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
      ([b0, b1, b2, b3].map BitVec.toNat) ([p0, p1, p2, p3].map BitVec.toNat) 0 0 0 0
    CoreIoExec (activeCoreId c) (mulHalf1Trace (mulBase c))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im pPtr ((res.map (BitVec.ofNat 32)).take 4) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + p2StepOff 0) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧ s.regs.X4 = st.regs.X4 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧ s.regs.X10 = 1#32 ∧
        s.regs.X11 = pPtr + 16#32 ∧ s.regs.X12 = bPtr + 16#32 ∧
        s.regs.X5.toNat = res.getD 4 0 ∧ s.regs.X6.toNat = res.getD 5 0 ∧
        s.regs.X7.toNat = res.getD 6 0 ∧ s.gpioMask.toNat = res.getD 7 0) := by
  rcases hb with ⟨hbAl, hbLt⟩
  rcases hp with ⟨hpLo, hpAl, hpLt⟩
  have hbRd : ∀ k (hk : k < 4),
      im.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        ([b0, b1, b2, b3].getD k 0#32) := fun k hk => by
    have h1 := readWords_getElem im bPtr 4 k hk hbLt
    rw [List.getD_eq_getElem?_getD, ← hbs,
      List.getElem?_eq_getElem (by rw [readWords_length]; omega), Option.getD_some, h1]
  have hpRd : ∀ k (hk : k < 4),
      im.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        ([p0, p1, p2, p3].getD k 0#32) := fun k hk => by
    have h1 := readWords_getElem im pPtr 4 k hk hpLt
    rw [List.getD_eq_getElem?_getD, ← hprevs,
      List.getElem?_eq_getElem (by rw [readWords_length]; omega), Option.getD_some, h1]
  rcases (⟨_, rfl⟩ : ∃ r0, win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
    st.regs.X4.toNat b0.toNat p0.toNat 0 0 0 0 = r0) with ⟨r0, hr0⟩
  rcases (⟨_, rfl⟩ : ∃ r1, win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
    st.regs.X4.toNat b1.toNat p1.toNat r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2 = r1) with ⟨r1, hr1⟩
  rcases (⟨_, rfl⟩ : ∃ r2, win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
    st.regs.X4.toNat b2.toNat p2.toNat r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 = r2) with ⟨r2, hr2⟩
  rcases (⟨_, rfl⟩ : ∃ r3, win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
    st.regs.X4.toNat b3.toNat p3.toNat r2.2.1 r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2 = r3) with ⟨r3, hr3⟩
  have hhb0 : im.readWord (bPtr.extractLsb' 2 10) = b0 := by
    have := hbRd 0 (by decide)
    simpa using this
  have hhp0 : im.readWord (pPtr.extractLsb' 2 10) = p0 := by
    have := hpRd 0 (by decide)
    simpa using this
  have hp0' : pPtr.extractLsb' 2 10 = (pPtr + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10 := by simp
  have hPeel :=
    peelJ0_exec c st im bPtr pPtr ⟨hbAl, hbLt⟩ ⟨hpLo, hpAl, hpLt⟩ hload hnt hnp hpc ha2 ha1
  have hTr : mulHalf1Trace (mulBase c) =
      (pureOffsTrace (mulBase c) mulPeelAOffs ++ pureOffsTrace (mulBase c) mulPeelBOffs ++
        [(BitVec.ofNat 32 (mulBase c + 0x076), .pure)]) ++
      (p2StepTrace (mulBase c) 1 ++ (p2StepTrace (mulBase c) 2 ++ (p2StepTrace (mulBase c) 3 ++
        (pureOffsTrace (mulBase c) mulLoopIncOffs ++
          [(BitVec.ofNat 32 (mulBase c + 0x220), .pure)])))) := by
    simp only [mulHalf1Trace, List.append_assoc]
  rw [hTr]
  refine hPeel.bind fun s0 m0 ⟨hm0, hld0, hnt0, hnp0, hpc0, hx2_0, hx3_0, hx4_0, hx8_0, hx9_0,
      hx10_0, hx11_0, hx12_0, hw6_0, hw7_0, hw26_0, hw5_0⟩ => ?_
  rw [hhb0, hhp0, hr0] at hm0 hw6_0 hw7_0 hw26_0 hw5_0
  have hwb0 : ∀ k, k < 4 → m0.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      im.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk => by
    rw [hm0, hp0']
    exact readWord_writeWord_disj im pPtr bPtr 4 0 k _ ⟨hpAl, hpLt⟩ ⟨hbAl, hbLt⟩ hdisj
      (by decide) hk
  have hwp0 : ∀ k, k < 4 → 0 ≠ k → m0.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      im.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk hne => by
    rw [hm0, hp0']
    exact readWord_writeWord_idx_ne im pPtr 4 0 k _ hpAl hpLt (by decide) hk hne
  have hS1 := p2Step_exec_val c 1 s0 m0 bPtr pPtr st.regs.X8 st.regs.X9 st.regs.X3 st.regs.X4
    b1 p1 r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2 r1 ⟨hbAl, hbLt⟩ ⟨hpLo, hpAl, hpLt⟩
    hld0 hnt0 hnp0 hpc0 hx12_0 hx11_0 hx8_0 hx9_0 hx3_0 hx4_0
    (by change m0.readWord ((bPtr + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10) = b1
        rw [hwb0 1 (by decide)]; exact hbRd 1 (by decide))
    (by change m0.readWord ((pPtr + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10) = p1
        rw [hwp0 1 (by decide) (by decide)]; exact hpRd 1 (by decide))
    hw6_0 hw7_0 hw26_0 hw5_0 hr1
  refine hS1.bind fun s1 m1 ⟨hm1, hld1, hnt1, hnp1, hpc1, hx2_1, hx3_1, hx4_1, hx8_1, hx9_1,
      hx10_1, hx11_1, hx12_1, hw7_1, hw26_1, hw5_1, hw6_1⟩ => ?_
  have hwb1 : ∀ k, k < 4 → m1.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      m0.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk => by
    rw [hm1]
    exact readWord_writeWord_disj m0 pPtr bPtr 4 1 k _ ⟨hpAl, hpLt⟩ ⟨hbAl, hbLt⟩ hdisj
      (by decide) hk
  have hwp1 : ∀ k, k < 4 → 1 ≠ k → m1.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      m0.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk hne => by
    rw [hm1]
    exact readWord_writeWord_idx_ne m0 pPtr 4 1 k _ hpAl hpLt (by decide) hk hne
  have hS2 := p2Step_exec_val c 2 s1 m1 bPtr pPtr st.regs.X8 st.regs.X9 st.regs.X3 st.regs.X4
    b2 p2 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 r2 ⟨hbAl, hbLt⟩ ⟨hpLo, hpAl, hpLt⟩
    hld1 hnt1 hnp1 (by rw [hpc1]; rfl) hx12_1 hx11_1 hx8_1 hx9_1 hx3_1 hx4_1
    (by change m1.readWord ((bPtr + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) = b2
        rw [hwb1 2 (by decide), hwb0 2 (by decide)]; exact hbRd 2 (by decide))
    (by change m1.readWord ((pPtr + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) = p2
        rw [hwp1 2 (by decide) (by decide), hwp0 2 (by decide) (by decide)]; exact hpRd 2
          (by decide))
    hw7_1 hw26_1 hw5_1 hw6_1 hr2
  refine hS2.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx2_2, hx3_2, hx4_2, hx8_2, hx9_2,
      hx10_2, hx11_2, hx12_2, hw26_2, hw5_2, hw6_2, hw7_2⟩ => ?_
  have hwb2 : ∀ k, k < 4 → m2.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      m1.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk => by
    rw [hm2]
    exact readWord_writeWord_disj m1 pPtr bPtr 4 2 k _ ⟨hpAl, hpLt⟩ ⟨hbAl, hbLt⟩ hdisj
      (by decide) hk
  have hwp2 : ∀ k, k < 4 → 2 ≠ k → m2.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      m1.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk hne => by
    rw [hm2]
    exact readWord_writeWord_idx_ne m1 pPtr 4 2 k _ hpAl hpLt (by decide) hk hne
  have hS3 := p2Step_exec_val c 3 s2 m2 bPtr pPtr st.regs.X8 st.regs.X9 st.regs.X3 st.regs.X4
    b3 p3 r2.2.1 r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2 r3 ⟨hbAl, hbLt⟩ ⟨hpLo, hpAl, hpLt⟩
    hld2 hnt2 hnp2 (by rw [hpc2]; rfl) hx12_2 hx11_2 hx8_2 hx9_2 hx3_2 hx4_2
    (by change m2.readWord ((bPtr + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) = b3
        rw [hwb2 3 (by decide), hwb1 3 (by decide), hwb0 3 (by decide)]; exact hbRd 3 (by decide))
    (by change m2.readWord ((pPtr + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) = p3
        rw [hwp2 3 (by decide) (by decide), hwp1 3 (by decide) (by decide),
          hwp0 3 (by decide) (by decide)]; exact hpRd 3 (by decide))
    hw26_2 hw5_2 hw6_2 hw7_2 hr3
  refine hS3.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, hx3_3, hx4_3, hx8_3, hx9_3,
      hx10_3, hx11_3, hx12_3, hw5_3, hw6_3, hw7_3, hw26_3⟩ => ?_
  have hTail := mulLoopTail_exec c s3 m3 pPtr bPtr true hld3 hnt3 hnp3
    (by rw [hpc3]; rfl) (hx10_3.trans (hx10_2.trans (hx10_1.trans hx10_0))) hx11_3 hx12_3
  refine hTail.conseq (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx2_E, hx3_E, hx4_E,
      hx5_E, hx6_E, hx7_E, hx8_E, hx9_E, hx10_E, hx11_E, hx12_E, hx26_E⟩ => ?_
  have hPassEq : win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
      ([b0, b1, b2, b3].map BitVec.toNat) ([p0, p1, p2, p3].map BitVec.toNat) 0 0 0 0 =
      [r0.1, r1.1, r2.1, r3.1, r3.2.1, r3.2.2.1, r3.2.2.2.1, r3.2.2.2.2] := by
    dsimp only [List.map]
    rw [win4Pass_cons, hr0, win4Pass_cons, hr1, win4Pass_cons, hr2, win4Pass_cons, hr3]
    rfl
  have hmEq : mE = writeWords im pPtr
      (((win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
        ([b0, b1, b2, b3].map BitVec.toNat) ([p0, p1, p2, p3].map BitVec.toNat)
        0 0 0 0).map (BitVec.ofNat 32)).take 4) := by
    rw [hPassEq, hmE, hm3, hm2, hm1, hm0]
    dsimp only [writeWords, List.map, List.take]
    simp only [
      show pPtr + 4#32 + 4#32 = pPtr + 8#32 by rw [BitVec.add_assoc]; rfl,
      show pPtr + 8#32 + 4#32 = pPtr + 12#32 by rw [BitVec.add_assoc]; rfl]
    rfl
  refine ⟨hmEq, hldE, hntE, hnpE, hpcE,
    hx2_E.trans (hx2_3.trans (hx2_2.trans (hx2_1.trans hx2_0))),
    hx3_E.trans hx3_3, hx4_E.trans hx4_3, hx8_E.trans hx8_3, hx9_E.trans hx9_3,
    hx10_E, hx11_E, hx12_E, ?_, ?_, ?_, ?_⟩
  · rw [hPassEq, hx5_E]
    exact hw5_3
  · rw [hPassEq, hx6_E]
    exact hw6_3
  · rw [hPassEq, hx7_E]
    exact hw7_3
  · rw [hPassEq, hx26_E]
    exact hw26_3

private theorem win4SecondHalf_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (bPtr pPtr : BitVec 32) (b0 b1 b2 b3 p0 p1 p2 p3 : BitVec 32)
    (hb : isLocalWordRange bPtr 4) (hp : isCoreStackRange c pPtr 4)
    (hdisj : rangesDisjoint bPtr 16 pPtr 16)
    (hbs : readWords im bPtr 4 = [b0, b1, b2, b3])
    (hprevs : readWords im pPtr 4 = [p0, p1, p2, p3])
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + p2StepOff 0))
    (ha0 : st.regs.X10 = 1#32) (ha2 : st.regs.X12 = bPtr) (ha1 : st.regs.X11 = pPtr) :
    let res := win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
      ([b0, b1, b2, b3].map BitVec.toNat) ([p0, p1, p2, p3].map BitVec.toNat)
      st.regs.X5.toNat st.regs.X6.toNat st.regs.X7.toNat st.gpioMask.toNat
    CoreIoExec (activeCoreId c) (mulHalf2Trace (mulBase c))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im pPtr ((res.map (BitVec.ofNat 32)).take 4) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x224) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X11 = pPtr + 16#32 ∧ s.regs.X12 = bPtr + 16#32 ∧
        s.regs.X5.toNat = res.getD 4 0 ∧ s.regs.X6.toNat = res.getD 5 0 ∧
        s.regs.X7.toNat = res.getD 6 0 ∧ s.gpioMask.toNat = res.getD 7 0) := by
  rcases hb with ⟨hbAl, hbLt⟩
  rcases hp with ⟨hpLo, hpAl, hpLt⟩
  have hbRd : ∀ k (hk : k < 4),
      im.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        ([b0, b1, b2, b3].getD k 0#32) := fun k hk => by
    have h1 := readWords_getElem im bPtr 4 k hk hbLt
    rw [List.getD_eq_getElem?_getD, ← hbs,
      List.getElem?_eq_getElem (by rw [readWords_length]; omega), Option.getD_some, h1]
  have hpRd : ∀ k (hk : k < 4),
      im.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        ([p0, p1, p2, p3].getD k 0#32) := fun k hk => by
    have h1 := readWords_getElem im pPtr 4 k hk hpLt
    rw [List.getD_eq_getElem?_getD, ← hprevs,
      List.getElem?_eq_getElem (by rw [readWords_length]; omega), Option.getD_some, h1]
  rcases (⟨_, rfl⟩ : ∃ r0, win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
    st.regs.X4.toNat b0.toNat p0.toNat st.regs.X5.toNat st.regs.X6.toNat st.regs.X7.toNat
    st.gpioMask.toNat = r0) with ⟨r0, hr0⟩
  rcases (⟨_, rfl⟩ : ∃ r1, win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
    st.regs.X4.toNat b1.toNat p1.toNat r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2 = r1) with ⟨r1, hr1⟩
  rcases (⟨_, rfl⟩ : ∃ r2, win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
    st.regs.X4.toNat b2.toNat p2.toNat r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 = r2) with ⟨r2, hr2⟩
  rcases (⟨_, rfl⟩ : ∃ r3, win4Step st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
    st.regs.X4.toNat b3.toNat p3.toNat r2.2.1 r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2 = r3) with ⟨r3, hr3⟩
  have hS0 := p2Step_exec_val c 0 st im bPtr pPtr st.regs.X8 st.regs.X9 st.regs.X3 st.regs.X4
    b0 p0 st.regs.X5.toNat st.regs.X6.toNat st.regs.X7.toNat st.gpioMask.toNat r0
    ⟨hbAl, hbLt⟩ ⟨hpLo, hpAl, hpLt⟩ hload hnt hnp hpc ha2 ha1 rfl rfl rfl rfl
    (hbRd 0 (by decide)) (hpRd 0 (by decide)) rfl rfl rfl rfl hr0
  have hTr2 : mulHalf2Trace (mulBase c) =
      p2StepTrace (mulBase c) 0 ++ (p2StepTrace (mulBase c) 1 ++ (p2StepTrace (mulBase c) 2 ++
        (p2StepTrace (mulBase c) 3 ++ (pureOffsTrace (mulBase c) mulLoopIncOffs ++
          [(BitVec.ofNat 32 (mulBase c + 0x220), .pure)])))) := by
    simp only [mulHalf2Trace, List.append_assoc]
  rw [hTr2]
  refine hS0.bind fun s0 m0 ⟨hm0, hld0, hnt0, hnp0, hpc0, hx2_0, hx3_0, hx4_0, hx8_0, hx9_0,
      hx10_0, hx11_0, hx12_0, hw6_0, hw7_0, hw26_0, hw5_0⟩ => ?_
  have hwb0 : ∀ k, k < 4 → m0.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      im.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk => by
    rw [hm0]
    exact readWord_writeWord_disj im pPtr bPtr 4 0 k _ ⟨hpAl, hpLt⟩ ⟨hbAl, hbLt⟩ hdisj
      (by decide) hk
  have hwp0 : ∀ k, k < 4 → 0 ≠ k → m0.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      im.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk hne => by
    rw [hm0]
    exact readWord_writeWord_idx_ne im pPtr 4 0 k _ hpAl hpLt (by decide) hk hne
  have hS1 := p2Step_exec_val c 1 s0 m0 bPtr pPtr st.regs.X8 st.regs.X9 st.regs.X3 st.regs.X4
    b1 p1 r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2 r1 ⟨hbAl, hbLt⟩ ⟨hpLo, hpAl, hpLt⟩
    hld0 hnt0 hnp0 (by rw [hpc0]; rfl) hx12_0 hx11_0 hx8_0 hx9_0 hx3_0 hx4_0
    (by change m0.readWord ((bPtr + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10) = b1
        rw [hwb0 1 (by decide)]; exact hbRd 1 (by decide))
    (by change m0.readWord ((pPtr + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10) = p1
        rw [hwp0 1 (by decide) (by decide)]; exact hpRd 1 (by decide))
    hw6_0 hw7_0 hw26_0 hw5_0 hr1
  refine hS1.bind fun s1 m1 ⟨hm1, hld1, hnt1, hnp1, hpc1, hx2_1, hx3_1, hx4_1, hx8_1, hx9_1,
      hx10_1, hx11_1, hx12_1, hw7_1, hw26_1, hw5_1, hw6_1⟩ => ?_
  have hwb1 : ∀ k, k < 4 → m1.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      m0.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk => by
    rw [hm1]
    exact readWord_writeWord_disj m0 pPtr bPtr 4 1 k _ ⟨hpAl, hpLt⟩ ⟨hbAl, hbLt⟩ hdisj
      (by decide) hk
  have hwp1 : ∀ k, k < 4 → 1 ≠ k → m1.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      m0.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk hne => by
    rw [hm1]
    exact readWord_writeWord_idx_ne m0 pPtr 4 1 k _ hpAl hpLt (by decide) hk hne
  have hS2 := p2Step_exec_val c 2 s1 m1 bPtr pPtr st.regs.X8 st.regs.X9 st.regs.X3 st.regs.X4
    b2 p2 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 r2 ⟨hbAl, hbLt⟩ ⟨hpLo, hpAl, hpLt⟩
    hld1 hnt1 hnp1 (by rw [hpc1]; rfl) hx12_1 hx11_1 hx8_1 hx9_1 hx3_1 hx4_1
    (by change m1.readWord ((bPtr + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) = b2
        rw [hwb1 2 (by decide), hwb0 2 (by decide)]; exact hbRd 2 (by decide))
    (by change m1.readWord ((pPtr + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) = p2
        rw [hwp1 2 (by decide) (by decide), hwp0 2 (by decide) (by decide)]; exact hpRd 2
          (by decide))
    hw7_1 hw26_1 hw5_1 hw6_1 hr2
  refine hS2.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx2_2, hx3_2, hx4_2, hx8_2, hx9_2,
      hx10_2, hx11_2, hx12_2, hw26_2, hw5_2, hw6_2, hw7_2⟩ => ?_
  have hwb2 : ∀ k, k < 4 → m2.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      m1.readWord ((bPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk => by
    rw [hm2]
    exact readWord_writeWord_disj m1 pPtr bPtr 4 2 k _ ⟨hpAl, hpLt⟩ ⟨hbAl, hbLt⟩ hdisj
      (by decide) hk
  have hwp2 : ∀ k, k < 4 → 2 ≠ k → m2.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      m1.readWord ((pPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk hne => by
    rw [hm2]
    exact readWord_writeWord_idx_ne m1 pPtr 4 2 k _ hpAl hpLt (by decide) hk hne
  have hS3 := p2Step_exec_val c 3 s2 m2 bPtr pPtr st.regs.X8 st.regs.X9 st.regs.X3 st.regs.X4
    b3 p3 r2.2.1 r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2 r3 ⟨hbAl, hbLt⟩ ⟨hpLo, hpAl, hpLt⟩
    hld2 hnt2 hnp2 (by rw [hpc2]; rfl) hx12_2 hx11_2 hx8_2 hx9_2 hx3_2 hx4_2
    (by change m2.readWord ((bPtr + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) = b3
        rw [hwb2 3 (by decide), hwb1 3 (by decide), hwb0 3 (by decide)]; exact hbRd 3 (by decide))
    (by change m2.readWord ((pPtr + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) = p3
        rw [hwp2 3 (by decide) (by decide), hwp1 3 (by decide) (by decide),
          hwp0 3 (by decide) (by decide)]; exact hpRd 3 (by decide))
    hw26_2 hw5_2 hw6_2 hw7_2 hr3
  refine hS3.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, hx3_3, hx4_3, hx8_3, hx9_3,
      hx10_3, hx11_3, hx12_3, hw5_3, hw6_3, hw7_3, hw26_3⟩ => ?_
  have hTail := mulLoopTail_exec c s3 m3 pPtr bPtr false hld3 hnt3 hnp3
    (by rw [hpc3]; rfl)
      (hx10_3.trans (hx10_2.trans (hx10_1.trans (hx10_0.trans ha0)))) hx11_3 hx12_3
  refine hTail.conseq (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx2_E, _, _,
      hx5_E, hx6_E, hx7_E, _, _, _, hx11_E, hx12_E, hx26_E⟩ => ?_
  have hPassEq : win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
      ([b0, b1, b2, b3].map BitVec.toNat) ([p0, p1, p2, p3].map BitVec.toNat)
      st.regs.X5.toNat st.regs.X6.toNat st.regs.X7.toNat st.gpioMask.toNat =
      [r0.1, r1.1, r2.1, r3.1, r3.2.1, r3.2.2.1, r3.2.2.2.1, r3.2.2.2.2] := by
    dsimp only [List.map]
    rw [win4Pass_cons, hr0, win4Pass_cons, hr1, win4Pass_cons, hr2, win4Pass_cons, hr3]
    rfl
  have hmEq : mE = writeWords im pPtr
      (((win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
        ([b0, b1, b2, b3].map BitVec.toNat) ([p0, p1, p2, p3].map BitVec.toNat)
        st.regs.X5.toNat st.regs.X6.toNat st.regs.X7.toNat st.gpioMask.toNat).map
          (BitVec.ofNat 32)).take 4) := by
    rw [hPassEq, hmE, hm3, hm2, hm1, hm0]
    dsimp only [writeWords, List.map, List.take]
    simp only [
      show pPtr + BitVec.ofNat 32 (4 * (0 : Fin 4).val) = pPtr by exact BitVec.add_zero pPtr,
      show pPtr + 4#32 + 4#32 = pPtr + 8#32 by rw [BitVec.add_assoc]; rfl,
      show pPtr + 8#32 + 4#32 = pPtr + 12#32 by rw [BitVec.add_assoc]; rfl]
    rfl
  refine ⟨hmEq, hldE, hntE, hnpE, hpcE,
    hx2_E.trans (hx2_3.trans (hx2_2.trans (hx2_1.trans hx2_0))), hx11_E, hx12_E, ?_, ?_, ?_, ?_⟩
  · rw [hPassEq, hx5_E]
    exact hw5_3
  · rw [hPassEq, hx6_E]
    exact hw6_3
  · rw [hPassEq, hx7_E]
    exact hw7_3
  · rw [hPassEq, hx26_E]
    exact hw26_3

private theorem win4Pass_append (a0 a1 a2 a3 : Nat) :
    ∀ (bs1 bs2 ps1 ps2 : List Nat) (w0 w1 w2 w3 : Nat),
      ps1.length = bs1.length →
      let h1 := win4Pass a0 a1 a2 a3 bs1 ps1 w0 w1 w2 w3
      win4Pass a0 a1 a2 a3 (bs1 ++ bs2) (ps1 ++ ps2) w0 w1 w2 w3 =
        h1.take bs1.length ++ win4Pass a0 a1 a2 a3 bs2 ps2
          (h1.getD bs1.length 0) (h1.getD (bs1.length + 1) 0)
          (h1.getD (bs1.length + 2) 0) (h1.getD (bs1.length + 3) 0)
  | [], _, [], _, _, _, _, _, _ => by simp [win4Pass]
  | _ :: _, _, [], _, _, _, _, _, h => by simp at h
  | [], _, _ :: _, _, _, _, _, _, h => by simp at h
  | b :: bs1, bs2, p :: ps1, ps2, w0, w1, w2, w3, hlen => by
    simp only [List.cons_append, List.length_cons, win4Pass, List.headD_cons,
      List.tail_cons] at hlen ⊢
    rcases hr : win4Step a0 a1 a2 a3 b p w0 w1 w2 w3 with ⟨o, u0, u1, u2, u3⟩
    simpa [List.take_succ_cons, List.getD_cons_succ] using
      win4Pass_append a0 a1 a2 a3 bs1 bs2 ps1 ps2 u0 u1 u2 u3 (by omega)

private theorem win4Pass_append4 (a0 a1 a2 a3 : Nat) (b0 b1 b2 b3 p0 p1 p2 p3 : Nat)
    (bs2 ps2 : List Nat) (w0 w1 w2 w3 : Nat) :
    let h1 := win4Pass a0 a1 a2 a3 [b0, b1, b2, b3] [p0, p1, p2, p3] w0 w1 w2 w3
    win4Pass a0 a1 a2 a3 (b0 :: b1 :: b2 :: b3 :: bs2) (p0 :: p1 :: p2 :: p3 :: ps2) w0 w1 w2 w3 =
      h1.take 4 ++ win4Pass a0 a1 a2 a3 bs2 ps2
        (h1.getD 4 0) (h1.getD 5 0) (h1.getD 6 0) (h1.getD 7 0) :=
  win4Pass_append a0 a1 a2 a3 [b0, b1, b2, b3] bs2 [p0, p1, p2, p3] ps2 w0 w1 w2 w3 rfl

public theorem win4Pass_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (bPtr pPtr : BitVec 32) (bs prevs : List (BitVec 32))
    (hb : isLocalWordRange bPtr 8) (hp : isCoreStackRange c pPtr 8)
    (hdisj : rangesDisjoint bPtr 32 pPtr 32)
    (hbs : readWords im bPtr 8 = bs) (hprevs : readWords im pPtr 8 = prevs)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x02c))
    (ha2 : st.regs.X12 = bPtr) (ha1 : st.regs.X11 = pPtr) :
    let res := win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
      (bs.map BitVec.toNat) (prevs.map BitVec.toNat) 0 0 0 0
    let outWs := res.map (BitVec.ofNat 32)
    CoreIoExec (activeCoreId c) (mulPassBodyTrace (mulBase c))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im pPtr (outWs.take 8) ∧ coreImemLoaded c m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x224) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X11 = pPtr + 32#32 ∧ s.regs.X12 = bPtr + 32#32 ∧
        s.regs.X5 = outWs.getD 8 0#32 ∧ s.regs.X6 = outWs.getD 9 0#32 ∧
        s.regs.X7 = outWs.getD 10 0#32 ∧ s.gpioMask = outWs.getD 11 0#32) := by
  have hbsLen : bs.length = 8 := by rw [← hbs, readWords_length]
  have hpsLen : prevs.length = 8 := by rw [← hprevs, readWords_length]
  match hbl : bs, hbsLen, hpl : prevs, hpsLen with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _, [p0, p1, p2, p3, p4, p5, p6, p7], _ =>
    subst hbl
    subst hpl
    rcases hb with ⟨hbAl, hbLt⟩
    rcases hp with ⟨hpLo, hpAl, hpLt⟩
    have hbSplit := readWords_split4 im bPtr
    have hpSplit := readWords_split4 im pPtr
    rw [hbs] at hbSplit
    rw [hprevs] at hpSplit
    have hb1 : readWords im bPtr 4 = [b0, b1, b2, b3] := by
      have := congrArg (List.take 4) hbSplit
      simpa [readWords_length] using this.symm
    have hb2 : readWords im (bPtr + 16#32) 4 = [b4, b5, b6, b7] := by
      have := congrArg (List.drop 4) hbSplit
      simpa [readWords_length] using this.symm
    have hp1 : readWords im pPtr 4 = [p0, p1, p2, p3] := by
      have := congrArg (List.take 4) hpSplit
      simpa [readWords_length] using this.symm
    have hp2 : readWords im (pPtr + 16#32) 4 = [p4, p5, p6, p7] := by
      have := congrArg (List.drop 4) hpSplit
      simpa [readWords_length] using this.symm
    have hb16 : isLocalWordRange (bPtr + 16#32) 4 := by
      have := bv32_add_const_toNat (a := bPtr) (k := 16) (by omega)
      exact ⟨by omega, by omega⟩
    have hp16 : isCoreStackRange c (pPtr + 16#32) 4 := by
      have := bv32_add_const_toNat (a := pPtr) (k := 16) (by omega)
      exact ⟨by omega, by omega, by omega⟩
    have hdisj1 : rangesDisjoint bPtr 16 pPtr 16 :=
      hdisj.elim (fun hd => .inl (by omega)) (fun hd => .inr (by omega))
    have hdisj2 : rangesDisjoint (bPtr + 16#32) 16 (pPtr + 16#32) 16 := by
      have h1 := bv32_add_const_toNat (a := bPtr) (k := 16) (by omega)
      have h2 := bv32_add_const_toNat (a := pPtr) (k := 16) (by omega)
      exact hdisj.elim (fun hd => .inl (by omega)) (fun hd => .inr (by omega))
    rcases (⟨_, rfl⟩ : ∃ w1, win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
      st.regs.X4.toNat ([b0, b1, b2, b3].map BitVec.toNat) ([p0, p1, p2, p3].map BitVec.toNat)
      0 0 0 0 = w1) with ⟨w1, hw1_eq⟩
    have hw1_len : w1.length = 8 := by
      rw [← hw1_eq]
      have := win4Pass_correct st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
        ([b0, b1, b2, b3].map BitVec.toNat) ([p0, p1, p2, p3].map BitVec.toNat) 0 0 0 0
        st.regs.X8.isLt st.regs.X9.isLt st.regs.X3.isLt st.regs.X4.isLt
        (limbs32Bounded_map_toNat _) (limbs32Bounded_map_toNat _) rfl
        (by decide) (by decide) (by decide) (by decide)
      simpa using this.1
    have hTake4Len : ((w1.map (BitVec.ofNat 32)).take 4).length = 4 := by
      simp [List.length_take, List.length_map, hw1_len]
    have hH1 := win4FirstHalf_exec c st im bPtr pPtr b0 b1 b2 b3 p0 p1 p2 p3
      ⟨hbAl, by omega⟩ ⟨hpLo, hpAl, by omega⟩ hdisj1 hb1 hp1 hload hnt hnp hpc ha2 ha1
    dsimp only [mulPassBodyTrace]
    refine hH1.bind fun s1 m1 ⟨hm1, hld1, hnt1, hnp1, hpc1, hx2_1, hx3_1, hx4_1, hx8_1, hx9_1,
        hx10_1, hx11_1, hx12_1, hw5_1, hw6_1, hw7_1, hw26_1⟩ => ?_
    rw [hw1_eq] at hm1 hw5_1 hw6_1 hw7_1 hw26_1
    have hb2' : readWords m1 (bPtr + 16#32) 4 = [b4, b5, b6, b7] := by
      rw [hm1, readWords_writeWords_disj im pPtr (bPtr + 16#32) _ 4
        ⟨hpAl, by rw [hTake4Len]; omega⟩ hb16
        (by
          have h1 := bv32_add_const_toNat (a := bPtr) (k := 16) (by omega)
          rw [hTake4Len]; exact hdisj.elim (fun hd => .inl (by omega)) (fun hd => .inr (by omega))),
            hb2]
    have hp2' : readWords m1 (pPtr + 16#32) 4 = [p4, p5, p6, p7] := by
      rw [hm1, readWords_writeWords_disj im pPtr (pPtr + 16#32) _ 4
        ⟨hpAl, by rw [hTake4Len]; omega⟩ ⟨hp16.2.1, hp16.2.2⟩
        (by
          have h1 := bv32_add_const_toNat (a := pPtr) (k := 16) (by omega)
          rw [hTake4Len]; right; omega), hp2]
    have hH2 := win4SecondHalf_exec c s1 m1 (bPtr + 16#32) (pPtr + 16#32) b4 b5 b6 b7 p4 p5 p6 p7
      hb16 hp16 hdisj2 hb2' hp2' hld1 hnt1 hnp1 hpc1 hx10_1 hx12_1 hx11_1
    refine hH2.conseq (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx2_E, hx11_E,
        hx12_E, hw5_E, hw6_E, hw7_E, hw26_E⟩ => ?_
    rcases (⟨_, rfl⟩ : ∃ w2, win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
      st.regs.X4.toNat ([b4, b5, b6, b7].map BitVec.toNat) ([p4, p5, p6, p7].map BitVec.toNat)
      (w1.getD 4 0) (w1.getD 5 0) (w1.getD 6 0) (w1.getD 7 0) = w2) with ⟨w2, hw2_eq⟩
    rw [hx8_1, hx9_1, hx3_1, hx4_1, hw5_1, hw6_1, hw7_1, hw26_1,
      hw2_eq] at hmE hw5_E hw6_E hw7_E hw26_E
    have hPassEq : win4Pass st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
        ([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat)
        ([p0, p1, p2, p3, p4, p5, p6, p7].map BitVec.toNat) 0 0 0 0 =
        w1.take 4 ++ w2 := by
      have h := win4Pass_append4 st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat
        st.regs.X4.toNat b0.toNat b1.toNat b2.toNat b3.toNat p0.toNat p1.toNat p2.toNat p3.toNat
        ([b4, b5, b6, b7].map BitVec.toNat) ([p4, p5, p6, p7].map BitVec.toNat) 0 0 0 0
      dsimp only [List.map] at hw1_eq hw2_eq h ⊢
      rw [h, hw1_eq, hw2_eq]
    have hw2_len : w2.length = 8 := by
      have hP1 :=
        win4Pass_correct st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
        ([b0, b1, b2, b3].map BitVec.toNat) ([p0, p1, p2, p3].map BitVec.toNat) 0 0 0 0
        st.regs.X8.isLt st.regs.X9.isLt st.regs.X3.isLt st.regs.X4.isLt
        (limbs32Bounded_map_toNat _) (limbs32Bounded_map_toNat _) rfl
        (by decide) (by decide) (by decide) (by decide)
      rw [hw1_eq] at hP1
      have hget : ∀ k, k < 8 → w1.getD k 0 < 2 ^ 32 := fun k hk => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hP1.2.1 _ (List.getElem_mem _)
      have hP2 :=
        win4Pass_correct st.regs.X8.toNat st.regs.X9.toNat st.regs.X3.toNat st.regs.X4.toNat
        ([b4, b5, b6, b7].map BitVec.toNat) ([p4, p5, p6, p7].map BitVec.toNat)
        (w1.getD 4 0) (w1.getD 5 0) (w1.getD 6 0) (w1.getD 7 0)
        st.regs.X8.isLt st.regs.X9.isLt st.regs.X3.isLt st.regs.X4.isLt
        (limbs32Bounded_map_toNat _) (limbs32Bounded_map_toNat _) rfl
        (hget 4 (by decide)) (hget 5 (by decide)) (hget 6 (by decide)) (hget 7 (by decide))
      rw [hw2_eq] at hP2
      simpa using hP2.1
    have hTake8 : ((w1.take 4 ++ w2).map (BitVec.ofNat 32)).take 8 =
        (w1.map (BitVec.ofNat 32)).take 4 ++ (w2.map (BitVec.ofNat 32)).take 4 := by
      simp [List.map_append, List.take_append, List.take_take, List.map_take, hw1_len]
    have hGetD : ∀ k, k < 4 →
        ((w1.take 4 ++ w2).map (BitVec.ofNat 32)).getD (8 + k) 0#32 =
        BitVec.ofNat 32 (w2.getD (4 + k) 0) := fun k hk => by
      have hL1 : ((w1.take 4).map (BitVec.ofNat 32)).length = 4 := by
        simp [List.length_map, List.length_take, hw1_len]
      rw [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hL1,
        show 8 + k - 4 = 4 + k by omega, List.getElem?_map,
        List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hPassEq]
    refine ⟨?_, hldE, hntE, hnpE, hpcE, hx2_E.trans hx2_1,
      by rw [hx11_E, BitVec.add_assoc]; rfl, by rw [hx12_E, BitVec.add_assoc]; rfl,
      ?_, ?_, ?_, ?_⟩
    · rw [hmE, hm1, hTake8, writeWords_append, hTake4Len]
    · rw [show (8 : Nat) = 8 + 0 from rfl, hGetD 0 (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, ← hw5_E, Nat.mod_eq_of_lt sE.regs.X5.isLt]
    · rw [show (9 : Nat) = 8 + 1 from rfl, hGetD 1 (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, ← hw6_E, Nat.mod_eq_of_lt sE.regs.X6.isLt]
    · rw [show (10 : Nat) = 8 + 2 from rfl, hGetD 2 (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, ← hw7_E, Nat.mod_eq_of_lt sE.regs.X7.isLt]
    · rw [show (11 : Nat) = 8 + 3 from rfl, hGetD 3 (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, ← hw26_E, Nat.mod_eq_of_lt sE.gpioMask.isLt]

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

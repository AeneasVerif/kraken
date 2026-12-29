/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrFeMulProd
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 1-Core P-256 ECDH: `fe_mul` 2-Pass Schoolbook Product (`0x3c2..0x518`)

Verifies the complete 2-pass BIO FIFO-buffered 256×256-bit schoolbook product front-end
of `fe_mul` (`0x3c2..0x518`) in `ImageDataP256.p256_ecdh_1core`:
- `feMul_iter_exec`: one 2-limb iteration (`0x3e4..0x4fc` or back to `0x3e4`) composing two
  `fstep_exec_half` steps + register swap + `a2 += 8` + `x27--` + loop branch.
- `feMul_pass_exec`: one 4-limb×8-limb pass (`0x3cc..0x508` or `0x516`) composing the 4-word
  load header (`0x3cc..0x3e4`) + 4 iterations + 3 FIFO1 pushes (`0x4fc..0x500`) + pass branch.
- `feMul_prod_exec`: full `fe_mul` front-end (`0x3c2..0x518`) producing exact `T : Fe16` with
  `T.val = a.val * b.val`, `FIFO0 = T.lo.toList`, `FIFO1 = [T.hi.l0..l6]`, and `t2 = T.hi.l7`,
  alias-safe for arbitrary `outPtr / aPtr / bPtr` via `Fe8Readable`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Stack Spill Frame & Alias-Safe Readability Helpers -/

/-- 12-byte stack spill frame written by `fe_mul` prologue at `sp0 - 16`, `sp0 - 12`, `sp0 - 8`. -/
noncomputable def feMulFrameAt (sp0 vRa vOut vA : BitVec 32) : Mem 32 → Prop :=
  Eq ((UInt32.ofBitVec vRa).At (sp0 - 16#32)) ⋆
  Eq ((UInt32.ofBitVec vOut).At (sp0 - 12#32)) ⋆
  Eq ((UInt32.ofBitVec vA).At (sp0 - 8#32))

theorem fe8Readable_congr_mem {dm1 dm2 : Mem 32} {a : BitVec 32} {x : Fe8}
    (h : dm1 = dm2) (hr : Fe8Readable dm1 a x) : Fe8Readable dm2 a x := by
  subst h
  exact hr

/-! ## 2. Public Trace Helpers -/

noncomputable def feMulIterTailOps1 : List (Nat × Operation) :=
  [(2, .ADD .a3 .x0 .t0), (2, .ADD .t0 .x0 .t2), (2, .ADD .t2 .x0 .a3),
   (2, .ADD .a3 .x0 .t1), (2, .ADD .t1 .x0 .x26), (2, .ADD .x26 .x0 .a3)]

noncomputable def feMulIterTailOps2 : List (Nat × Operation) :=
  [(2, .ADDI .a2 .a2 (.int64 8)), (4, .ANDI .a3 .x27 (.int64 3)),
   (2, .ADDI .x27 .x27 (.int64 (-1)))]

noncomputable def feMulIterTailLeak (loopBack : Bool) : LeakTrace 32 :=
  aluBlockLeak 0#32 0x4e4 feMulTailOps ++ [.fetch 0x4f8#32 4, .branch loopBack]

noncomputable def feMulPassHdrLeak (aHalfPtr : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x3cc#32 4, .load aHalfPtr .W32,
   .fetch 0x3d0#32 4, .load (aHalfPtr + 4#32) .W32,
   .fetch 0x3d4#32 4, .load (aHalfPtr + 8#32) .W32,
   .fetch 0x3d8#32 4, .load (aHalfPtr + 12#32) .W32] ++
  aluBlockLeak 0#32 0x3dc
    [(2, .ADDI .t0 .x0 (.int64 0)), (2, .ADDI .t1 .x0 (.int64 0)),
     (2, .ADDI .t2 .x0 (.int64 0)), (2, .ADDI .x26 .x0 (.int64 0))]

noncomputable def feMulPassEndLeak (pass2 : Bool) : LeakTrace 32 :=
  [.fetch 0x502#32 2, .fetch 0x504#32 4, .branch pass2]

noncomputable def feMulProLeak (sp0 : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x3c2#32 2,
   .fetch 0x3c4#32 2, .store (sp0 - 16#32) .W32,
   .fetch 0x3c6#32 2, .store (sp0 - 12#32) .W32,
   .fetch 0x3c8#32 2, .store (sp0 - 8#32) .W32,
   .fetch 0x3ca#32 2]

noncomputable def feMulBridgeLeak (sp0 : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x50a#32 2, .load (sp0 - 8#32) .W32,
   .fetch 0x50c#32 2, .fetch 0x50e#32 4, .fetch 0x512#32 2,
   .fetch 0x514#32 2, .jump]

/-! ## 3. One Iteration (`0x3e4..0x4fc`) -/

private theorem feMulIterTail_eval (rf : RegFile 32) :
    let rf1 := evalAluOps rf feMulIterTailOps1
    let rf2 := evalAluOps rf1 feMulIterTailOps2
    rf2.get .sp = rf.get .sp ∧ rf2.get .s0 = rf.get .s0 ∧ rf2.get .s1 = rf.get .s1 ∧
    rf2.get .gp = rf.get .gp ∧ rf2.get .tp = rf.get .tp ∧
    rf2.get .t0 = rf.get .t2 ∧ rf2.get .t1 = rf.get .x26 ∧
    rf2.get .t2 = rf.get .t0 ∧ rf2.get .x26 = rf.get .t1 ∧
    rf2.get .a2 = rf.get .a2 + 8#32 ∧ rf2.get .a3 = (rf.get .x27 &&& 3#32) ∧
    rf2.get .x27 = rf.get .x27 - 1#32 := by
  cases rf
  dsimp only [feMulIterTailOps1, feMulIterTailOps2, evalAluOps, evalAluOp32,
    RegFile.get, RegFile.set]
  refine ⟨rfl, rfl, rfl, rfl, rfl, by wnf_bv, by wnf_bv, by wnf_bv, by wnf_bv,
    by wnf_bv, by wnf_bv, by wnf_bv⟩

theorem feMul_iter_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {bPtr b0v b1v a0v a1v a2v a3v w0v w1v w2v w3v x27v : BitVec 32}
    {pass2 pushF0 loopBack : Bool} {f0l f1l : List (BitVec 32)}
    {p0 p1 : BitVec 32} {f1Tail : List (BitVec 32)}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x3e4) (hbAl : isAligned .W32 bPtr = true)
    (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hs0 : ks₀.data.regs.get .s0 = a0v) (hs1 : ks₀.data.regs.get .s1 = a1v)
    (hgp : ks₀.data.regs.get .gp = a2v) (htp : ks₀.data.regs.get .tp = a3v)
    (hx27 : ks₀.data.regs.get .x27 = x27v)
    (ht0 : ks₀.data.regs.get .t0 = w0v) (ht1 : ks₀.data.regs.get .t1 = w1v)
    (ht2 : ks₀.data.regs.get .t2 = w2v) (hx26 : ks₀.data.regs.get .x26 = w3v)
    (hpass : x27v.slt 0#32 = pass2)
    (hpush : ((x27v &&& 2#32) == 0#32) = !pushF0)
    (hloop : ((x27v &&& 3#32) == 0#32) = !loopBack)
    (hb0 : ∃ R, ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b0v).At bPtr) ⋆ R)
    (hb1 : ∃ R, ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec b1v).At (bPtr + 4#32)) ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = f0l) (hf1 : (sh₀.fifos.get 1).entries = f1l)
    (hf1Pop : pass2 = true → f1l = p0 :: p1 :: f1Tail)
    (hfLen : if pushF0 then f0l.length + 1 < bioFifoDepth
             else (if pass2 then f1Tail.length + 1 else f1l.length + 1) < bioFifoDepth) :
    let (pcs, obs) := feMulIterPcsObs bPtr pass2 pushF0 loopBack
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 (if loopBack then 0x3e4 else 0x4fc) ∧
      ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs.get .a2 = bPtr + 8#32 ∧ ks₁.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks₁.data.regs.get .s0 = a0v ∧ ks₁.data.regs.get .s1 = a1v ∧
      ks₁.data.regs.get .gp = a2v ∧ ks₁.data.regs.get .tp = a3v ∧
      ks₁.data.regs.get .x27 = x27v - 1#32 ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ o0 o1 : BitVec 32,
        o0.toNat + 2 ^ 32 * o1.toNat + 2 ^ 64 * val4
          (ks₁.data.regs.get .t0) (ks₁.data.regs.get .t1)
          (ks₁.data.regs.get .t2) (ks₁.data.regs.get .x26) =
        (if pass2 then p0.toNat + 2 ^ 32 * p1.toNat else 0) + val4 w0v w1v w2v w3v +
        val4 a0v a1v a2v a3v * (b0v.toNat + 2 ^ 32 * b1v.toNat) ∧
        (sh₁.fifos.get 0).entries = (if pushF0 then f0l ++ [o0, o1] else f0l) ∧
        (sh₁.fifos.get 1).entries =
          (let f1Mid := if pass2 then f1Tail else f1l
           if pushF0 then f1Mid else f1Mid ++ [o0, o1]) := by
  rcases hb0 with ⟨R0, hmem0⟩
  rcases hb1 with ⟨R1, hmem1⟩
  have hfLen0 : if pushF0 then f0l.length < bioFifoDepth
      else (if pass2 then (p1 :: f1Tail).length else f1l.length) < bioFifoDepth := by
    cases pushF0 <;> cases pass2 <;>
      simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte] at hfLen ⊢ <;> omega
  have hStep0 := fstep_exec_half (isH1 := false) (bPtr := bPtr) (bv := b0v)
    (a0v := a0v) (a1v := a1v) (a2v := a2v) (a3v := a3v)
    (w0v := w0v) (w1v := w1v) (w2v := w2v) (w3v := w3v) (x27v := x27v)
    (pass2 := pass2) (pushF0 := pushF0) (f0l := f0l) (f1l := f1l)
    (pHead := p0) (f1Tail := p1 :: f1Tail)
    hrel₀ hdom₀ him₀ hpc hbAl ha2 hs0 hs1 hgp htp hx27 ht0 ht1 ht2 hx26
    hpass hpush hmem0 hf0 hf1 hf1Pop hfLen0
  dsimp only [feMulIterPcsObs]
  rw [List.append_assoc, List.append_assoc]
  refine hStep0.trans fun c1 sh1 ks1 hrel1 hdom1 him1
      ⟨hpc1, hdm1, ha21, hsp1, hs01, hs11, hgp1, htp1, hx271, hf21, hf31,
       o0, heq0, hf01, hf11⟩ => ?_
  have hmem1' : ks1.data.dmem =⋆ Eq ((UInt32.ofBitVec b1v).At (bPtr + 4#32)) ⋆ R1 := by
    rw [hdm1]
    exact hmem1
  have hfLen1 : if pushF0 then (if pushF0 then f0l ++ [o0] else f0l).length < bioFifoDepth
      else (if pass2 then (if pushF0 then f1Tail else f1Tail ++ [o0]).length
            else (let f1Mid := if pass2 then p1 :: f1Tail else f1l
                  if pushF0 then f1Mid else f1Mid ++ [o0]).length) < bioFifoDepth := by
    cases pushF0 <;> cases pass2 <;>
      simp only [List.length_append, List.length_cons, List.length_nil,
        Bool.false_eq_true, ↓reduceIte] at hfLen ⊢ <;> omega
  have hf1Pop1 : pass2 = true →
      (let f1Mid := if pass2 then p1 :: f1Tail else f1l
       if pushF0 then f1Mid else f1Mid ++ [o0]) =
      p1 :: (if pushF0 then f1Tail else f1Tail ++ [o0]) := fun hp => by
    subst hp
    cases pushF0 <;> rfl
  have hStep1 := fstep_exec_half (isH1 := true) (bPtr := bPtr) (bv := b1v)
    (a0v := a0v) (a1v := a1v) (a2v := a2v) (a3v := a3v)
    (w0v := ks1.data.regs.get .t1) (w1v := ks1.data.regs.get .t2)
    (w2v := ks1.data.regs.get .x26) (w3v := ks1.data.regs.get .t0) (x27v := x27v)
    (pass2 := pass2) (pushF0 := pushF0)
    (f0l := if pushF0 then f0l ++ [o0] else f0l)
    (f1l := let f1Mid := if pass2 then p1 :: f1Tail else f1l
            if pushF0 then f1Mid else f1Mid ++ [o0])
    (pHead := p1) (f1Tail := if pushF0 then f1Tail else f1Tail ++ [o0])
    hrel1 hdom1 him1 hpc1 hbAl ha21 hs01 hs11 hgp1 htp1 hx271 rfl rfl rfl rfl
    hpass hpush hmem1' hf01 hf11 hf1Pop1 hfLen1
  refine hStep1.trans fun c2 sh2 ks2 hrel2 hdom2 him2
      ⟨hpc2, hdm2, ha22, hsp2, hs02, hs12, hgp2, htp2, hx272, hf22, hf32,
       o1, heq1, hf02, hf12⟩ => ?_
  have hpcC2 : c2.pc = 0x4e4#32 := EcdhRun.pc_eq_of_rel hrel2 hpc2
  have hEvT : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 (if loopBack then 0x3e4 else 0x4fc) ∧
        st.ms.data.dmem = ks2.data.dmem ∧
        st.ms.data.regs = evalAluOps (evalAluOps ks2.data.regs feMulIterTailOps1)
          feMulIterTailOps2) ∧ st.leak = [] ++ feMulIterTailLeak loopBack) ⟨ks2, []⟩ := by
    rcases ks2 with ⟨d2, pc2⟩
    dsimp only at hpc2 hx272
    subst hpc2
    dsimp only [↓reduceIte]
    refine ecdh_aluBlock_step (byteLen := 12) feMulIterTailOps1
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine ecdh_aluBlock_step (byteLen := 8) feMulIterTailOps2
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have hev := feMulIterTail_eval d2.regs
    have hbne : (((evalAluOps (evalAluOps d2.regs feMulIterTailOps1) feMulIterTailOps2).get .a3 !=
        (evalAluOps (evalAluOps d2.regs feMulIterTailOps1) feMulIterTailOps2).get .x0)) =
          loopBack := by
      rw [hev.2.2.2.2.2.2.2.2.2.2.1, RegFile.get_x0, hx272]
      cases loopBack <;> simp_all [bne]
    refine reloc_bne_step (off := 0x4f8) (sz := 4) (rs1 := .a3) (rs2 := .x0) (delta := -276)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only
    rw [hbne]
    refine .done _ ⟨⟨by dsimp only; cases loopBack <;> (unfold pcAt; decide), rfl, rfl⟩, ?_⟩
    dsimp only [feMulIterTailLeak, feMulTailOps, feMulIterTailOps1, feMulIterTailOps2,
      aluBlockLeak, blockByteSize]
    simp only [List.cons_append, List.nil_append, BitVec.zero_add]
    rfl
  have hOkT : EcdhPureLeakOk (feMulIterTailLeak loopBack) := by
    cases loopBack <;> exact ecdhPureLeakOk_of_noStore
      (by dsimp only [feMulIterTailLeak, feMulTailOps, aluBlockLeak, fetchPcsOfLeak]
          decide +kernel)
      (fun _ _ h => by
        dsimp only [feMulIterTailLeak, feMulTailOps, aluBlockLeak] at h
        simp only [List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false, reduceCtorEq] at h)
  refine (EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 (if loopBack then 0x3e4 else 0x4fc) ∧
      ms.data.dmem = ks2.data.dmem ∧
      ms.data.regs = evalAluOps (evalAluOps ks2.data.regs feMulIterTailOps1) feMulIterTailOps2)
    hrel2 hdom2 him2 (isValidEcdhPc_of_fast (by rw [hpcC2]; decide)) hEvT hOkT
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; cases loopBack <;> decide))).conseq
    fun ks3 sh3 ⟨⟨hp3, hd3, hrg3⟩, hff3⟩ => ?_
  have hev := feMulIterTail_eval ks2.data.regs
  dsimp only at hev
  rw [← hrg3] at hev
  refine ⟨hp3, hd3.trans (hdm2.trans hdm1),
    by rw [hev.2.2.2.2.2.2.2.2.2.1, ha22],
    by rw [hev.1, hsp2, hsp1],
    by rw [hev.2.1, hs02], by rw [hev.2.2.1, hs12],
    by rw [hev.2.2.2.1, hgp2], by rw [hev.2.2.2.2.1, htp2],
    by rw [hev.2.2.2.2.2.2.2.2.2.2.2, hx272],
    by rw [hff3, hf22, hf21], by rw [hff3, hf32, hf31],
    o0, o1, ?_, ?_, ?_⟩
  · rw [hev.2.2.2.2.2.1, hev.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.1]
    cases pass2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq0 heq1 ⊢ <;> grind
  · rw [hff3, hf02]
    cases pushF0 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.cons_append, List.nil_append]
  · rw [hff3, hf12]
    cases pushF0 <;> cases pass2 <;> simp only [Bool.false_eq_true, ↓reduceIte,
      List.append_assoc, List.cons_append, List.nil_append]

/-! ## 4. One 4×8 Pass (`0x3cc..0x508` / `0x516`) -/

private theorem feMulPassHdr_eval (rf : RegFile 32) (a0v a1v a2v a3v : BitVec 32) :
    let rf1 := (((rf.set .s0 a0v).set .s1 a1v).set .gp a2v).set .tp a3v
    let rf2 := evalAluOps rf1
      [(2, .ADDI .t0 .x0 (.int64 0)), (2, .ADDI .t1 .x0 (.int64 0)),
       (2, .ADDI .t2 .x0 (.int64 0)), (2, .ADDI .x26 .x0 (.int64 0))]
    rf2.get .sp = rf.get .sp ∧ rf2.get .a2 = rf.get .a2 ∧ rf2.get .x27 = rf.get .x27 ∧
    rf2.get .s0 = a0v ∧ rf2.get .s1 = a1v ∧ rf2.get .gp = a2v ∧ rf2.get .tp = a3v ∧
    rf2.get .t0 = 0#32 ∧ rf2.get .t1 = 0#32 ∧ rf2.get .t2 = 0#32 ∧ rf2.get .x26 = 0#32 := by
  cases rf
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One full 4-limb × 8-limb schoolbook pass (`0x3cc..0x508` for Pass 1, `0x3cc..0x516` for Pass 2).
In Pass 1 (`pass2 = false`, `x27 = 3`, `f0l = []`, `f1l = []`), outputs `P0..P3` to FIFO0,
`P4..P10` to FIFO1, and `P11` in `x26`.
In Pass 2 (`pass2 = true`, `x27 = -5`, `f0l = [T0..T3]`, `f1l = [P4..P11]`), outputs `T4..T7`
to FIFO0 (`[T0..T7]`), `T8..T14` to FIFO1, and `T15` in `x26`. -/
theorem feMul_pass_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {aPtr bPtr a0v a1v a2v a3v : BitVec 32} {b : Fe8} {pass2 : Bool}
    {f0l f1l : List (BitVec 32)} {p4 p5 p6 p7 p8 p9 p10 p11 : BitVec 32}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x3cc)
    (haAl : isAligned .W32 (if pass2 then aPtr + 16#32 else aPtr) = true)
    (hbAl : isAligned .W32 bPtr = true)
    (ha1 : ks₀.data.regs.get .a1 = if pass2 then aPtr + 16#32 else aPtr)
    (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hx27 : ks₀.data.regs.get .x27 = if pass2 then (-5#32) else 3#32)
    (ha0r : ∃ R,
      ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a0v).At (if pass2 then aPtr + 16#32 else aPtr)) ⋆ R)
    (ha1r : ∃ R,
      ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a1v).At ((if pass2 then aPtr + 16#32 else aPtr) +
        4#32)) ⋆ R)
    (ha2r : ∃ R,
      ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a2v).At ((if pass2 then aPtr + 16#32 else aPtr) +
        8#32)) ⋆ R)
    (ha3r : ∃ R,
      ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec a3v).At ((if pass2 then aPtr + 16#32 else aPtr) +
        12#32)) ⋆ R)
    (hbR : Fe8Readable ks₀.data.dmem bPtr b)
    (hf0 : (sh₀.fifos.get 0).entries = f0l) (hf1 : (sh₀.fifos.get 1).entries = f1l)
    (hf0Len : f0l.length ≤ 4)
    (hf1State : if pass2 then f1l = [p4, p5, p6, p7, p8, p9, p10, p11] else f1l = []) :
    let (pcs, obs) := feMulPassPcsObs aPtr bPtr pass2
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 (if pass2 then 0x516 else 0x508) ∧
      ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks₁.data.regs.get .a2 = bPtr + 32#32 ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 : BitVec 32,
        ks₁.data.regs.get .x26 = o11 ∧
        (sh₁.fifos.get 0).entries = f0l ++ [o0, o1, o2, o3] ∧
        (sh₁.fifos.get 1).entries = [o4, o5, o6, o7, o8, o9, o10] ∧
        o0.toNat + 2 ^ 32 * o1.toNat + 2 ^ 64 * o2.toNat + 2 ^ 96 * o3.toNat +
          2 ^ 128 * o4.toNat + 2 ^ 160 * o5.toNat + 2 ^ 192 * o6.toNat + 2 ^ 224 * o7.toNat +
          2 ^ 256 * o8.toNat + 2 ^ 288 * o9.toNat + 2 ^ 320 * o10.toNat + 2 ^ 352 * o11.toNat =
        (if pass2 then
          p4.toNat + 2 ^ 32 * p5.toNat + 2 ^ 64 * p6.toNat + 2 ^ 96 * p7.toNat +
          2 ^ 128 * p8.toNat + 2 ^ 160 * p9.toNat + 2 ^ 192 * p10.toNat + 2 ^ 224 * p11.toNat
         else 0) + val4 a0v a1v a2v a3v * b.val := by
  let aHalfPtr : BitVec 32 := if pass2 then aPtr + 16#32 else aPtr
  rcases ha0r with ⟨Ra0, hma0⟩
  rcases ha1r with ⟨Ra1, hma1⟩
  rcases ha2r with ⟨Ra2, hma2⟩
  rcases ha3r with ⟨Ra3, hma3⟩
  have hpcC0 : c₀.pc = 0x3cc#32 := EcdhRun.pc_eq_of_rel hrel₀ hpc
  let hdrOps : List (Nat × Operation) :=
    [(2, .ADDI .t0 .x0 (.int64 0)), (2, .ADDI .t1 .x0 (.int64 0)),
     (2, .ADDI .t2 .x0 (.int64 0)), (2, .ADDI .x26 .x0 (.int64 0))]
  have hEvHdr : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x3e4 ∧ st.ms.data.dmem = ks₀.data.dmem ∧
        st.ms.data.regs =
          evalAluOps ((((ks₀.data.regs.set .s0 a0v).set .s1 a1v).set .gp a2v).set .tp a3v)
          hdrOps) ∧ st.leak = [] ++ feMulPassHdrLeak aHalfPtr) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨d0, pc0⟩
    dsimp only at hpc ha1 hma0 hma1 hma2 hma3
    subst hpc
    refine reloc_lw_off (sz := 4) (off := 0) (rd := .s0) (rs1 := .a1) (v := a0v)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [ha1, BitVec.add_zero]; exact hma0) (by rw [ha1, BitVec.add_zero]; exact haAl) ?_
    have ha1_1 : (d0.regs.set .s0 a0v).get .a1 = aHalfPtr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha1]
    refine reloc_lw_off (sz := 4) (off := 4) (rd := .s1) (rs1 := .a1) (v := a1v)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [ha1_1]; exact hma1) (by rw [ha1_1]; exact isAligned32_add_const haAl 4 (by decide)) ?_
    have ha1_2 : ((d0.regs.set .s0 a0v).set .s1 a1v).get .a1 = aHalfPtr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha1_1]
    refine reloc_lw_off (sz := 4) (off := 8) (rd := .gp) (rs1 := .a1) (v := a2v)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [ha1_2]; exact hma2) (by rw [ha1_2]; exact isAligned32_add_const haAl 8 (by decide)) ?_
    have ha1_3 : (((d0.regs.set .s0 a0v).set .s1 a1v).set .gp a2v).get .a1 = aHalfPtr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha1_2]
    refine reloc_lw_off (sz := 4) (off := 12) (rd := .tp) (rs1 := .a1) (v := a3v)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [ha1_3]; exact hma3)
        (by rw [ha1_3]; exact isAligned32_add_const haAl 12 (by decide)) ?_
    refine ecdh_aluBlock_step (byteLen := 8) hdrOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine .done _ ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    rw [ha1, ha1_1, ha1_2, ha1_3, BitVec.add_zero]
    dsimp only [feMulPassHdrLeak, hdrOps, aluBlockLeak, blockByteSize]
    simp only [List.cons_append, List.nil_append, BitVec.zero_add]
    rfl
  have hOkHdr : EcdhPureLeakOk (feMulPassHdrLeak aHalfPtr) :=
    ecdhPureLeakOk_of_noStore
      (by simp only [feMulPassHdrLeak, aluBlockLeak, fetchPcsOfLeak,
            List.cons_append, List.nil_append]
          decide +kernel)
      (fun _ _ h => by
        dsimp only [feMulPassHdrLeak, aluBlockLeak] at h
        simp only [List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false, reduceCtorEq] at h)
  have hRunHdr := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x3e4 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs =
        evalAluOps ((((ks₀.data.regs.set .s0 a0v).set .s1 a1v).set .gp a2v).set .tp a3v)
        hdrOps)
    hrel₀ hdom₀ him₀ (isValidEcdhPc_of_fast (by rw [hpcC0]; decide)) hEvHdr hOkHdr
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  dsimp only [feMulPassPcsObs]
  simp only [List.append_assoc]
  refine hRunHdr.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, hdm1, hrf1⟩, hfif1⟩ => ?_
  have hr1 := feMulPassHdr_eval ks₀.data.regs a0v a1v a2v a3v
  dsimp only at hr1
  rw [← hrf1, ha2, hx27] at hr1
  have hbR1 := fe8Readable_congr_mem hdm1.symm hbR
  have hI0 := feMul_iter_exec (bPtr := bPtr) (b0v := b.l0) (b1v := b.l1)
    (a0v := a0v) (a1v := a1v) (a2v := a2v) (a3v := a3v)
    (w0v := 0#32) (w1v := 0#32) (w2v := 0#32) (w3v := 0#32)
    (x27v := if pass2 then (-5#32) else 3#32)
    (pass2 := pass2) (pushF0 := true) (loopBack := true)
    (f0l := f0l) (f1l := f1l) (p0 := p4) (p1 := p5) (f1Tail := [p6, p7, p8, p9, p10, p11])
    hrel1 hdom1 him1 hpc1 hbAl hr1.2.1 hr1.2.2.2.1 hr1.2.2.2.2.1 hr1.2.2.2.2.2.1
    hr1.2.2.2.2.2.2.1 hr1.2.2.1 hr1.2.2.2.2.2.2.2.1 hr1.2.2.2.2.2.2.2.2.1
    hr1.2.2.2.2.2.2.2.2.2.1 hr1.2.2.2.2.2.2.2.2.2.2
    (by cases pass2 <;> decide) (by cases pass2 <;> decide) (by cases pass2 <;> decide)
    hbR1.1 hbR1.2.1 (by rw [hfif1, hf0]) (by rw [hfif1, hf1])
    (fun hp => by subst hp; exact hf1State)
    (by simp only [↓reduceIte, bioFifoDepth]; omega)
  refine hI0.trans fun c2 sh2 ks2 hrel2 hdom2 him2
      ⟨hpc2, hdm2, ha22, hsp2, hs02, hs12, hgp2, htp2, hx272, hf22, hf32,
       o0, o1, heq0, hf02, hf12⟩ => ?_
  have hx27_2 : ks2.data.regs.get .x27 = if pass2 then (-6#32) else 2#32 := by
    rw [hx272]; cases pass2 <;> decide
  have hbAl8 : isAligned .W32 (bPtr + 8#32) = true := isAligned32_add_const hbAl 8 (by decide)
  have hbR2 := fe8Readable_congr_mem (hdm2.trans hdm1).symm hbR
  have hb2_2 : ∃ R, ks2.data.dmem =⋆ Eq ((UInt32.ofBitVec b.l2).At (bPtr + 8#32)) ⋆ R :=
    hbR2.2.2.1
  have hb3_2 : ∃ R, ks2.data.dmem =⋆ Eq ((UInt32.ofBitVec b.l3).At (bPtr + 8#32 + 4#32)) ⋆ R := by
    have : bPtr + 8#32 + 4#32 = bPtr + 12#32 := by wnf_bv
    rw [this]; exact hbR2.2.2.2.1
  have hI1 := feMul_iter_exec (bPtr := bPtr + 8#32) (b0v := b.l2) (b1v := b.l3)
    (a0v := a0v) (a1v := a1v) (a2v := a2v) (a3v := a3v)
    (w0v := ks2.data.regs.get .t0) (w1v := ks2.data.regs.get .t1)
    (w2v := ks2.data.regs.get .t2) (w3v := ks2.data.regs.get .x26)
    (x27v := if pass2 then (-6#32) else 2#32)
    (pass2 := pass2) (pushF0 := true) (loopBack := true)
    (f0l := f0l ++ [o0, o1]) (f1l := if pass2 then [p6, p7, p8, p9, p10, p11] else f1l)
    (p0 := p6) (p1 := p7) (f1Tail := [p8, p9, p10, p11])
    hrel2 hdom2 him2 hpc2 hbAl8 ha22 hs02 hs12 hgp2 htp2 hx27_2 rfl rfl rfl rfl
    (by cases pass2 <;> decide) (by cases pass2 <;> decide) (by cases pass2 <;> decide)
    hb2_2 hb3_2 hf02 hf12 (fun hp => by subst hp; rfl)
    (by simp only [List.length_append, List.length_cons, List.length_nil, ↓reduceIte,
          bioFifoDepth]; omega)
  refine hI1.trans fun c3 sh3 ks3 hrel3 hdom3 him3
      ⟨hpc3, hdm3, ha23, hsp3, hs03, hs13, hgp3, htp3, hx273, hf23, hf33,
       o2, o3, heq1, hf03, hf13⟩ => ?_
  have hx27_3 : ks3.data.regs.get .x27 = if pass2 then (-7#32) else 1#32 := by
    rw [hx273]; cases pass2 <;> decide
  have ha23' : ks3.data.regs.get .a2 = bPtr + 16#32 := by rw [ha23]; wnf_bv
  have hbAl16 : isAligned .W32 (bPtr + 16#32) = true := isAligned32_add_const hbAl 16 (by decide)
  have hbR3 := fe8Readable_congr_mem (hdm3.trans (hdm2.trans hdm1)).symm hbR
  have hb4_3 : ∃ R, ks3.data.dmem =⋆ Eq ((UInt32.ofBitVec b.l4).At (bPtr + 16#32)) ⋆ R :=
    hbR3.2.2.2.2.1
  have hb5_3 : ∃ R, ks3.data.dmem =⋆ Eq ((UInt32.ofBitVec b.l5).At (bPtr + 16#32 + 4#32)) ⋆ R := by
    have : bPtr + 16#32 + 4#32 = bPtr + 20#32 := by wnf_bv
    rw [this]; exact hbR3.2.2.2.2.2.1
  have hf13' : (sh3.fifos.get 1).entries = if pass2 then [p8, p9, p10, p11] else f1l := by
    rw [hf13]; cases pass2 <;> rfl
  have hI2 := feMul_iter_exec (bPtr := bPtr + 16#32) (b0v := b.l4) (b1v := b.l5)
    (a0v := a0v) (a1v := a1v) (a2v := a2v) (a3v := a3v)
    (w0v := ks3.data.regs.get .t0) (w1v := ks3.data.regs.get .t1)
    (w2v := ks3.data.regs.get .t2) (w3v := ks3.data.regs.get .x26)
    (x27v := if pass2 then (-7#32) else 1#32)
    (pass2 := pass2) (pushF0 := false) (loopBack := true)
    (f0l := f0l ++ [o0, o1] ++ [o2, o3]) (f1l := if pass2 then [p8, p9, p10, p11] else f1l)
    (p0 := p8) (p1 := p9) (f1Tail := [p10, p11])
    hrel3 hdom3 him3 hpc3 hbAl16 ha23' hs03 hs13 hgp3 htp3 hx27_3 rfl rfl rfl rfl
    (by cases pass2 <;> decide) (by cases pass2 <;> decide) (by cases pass2 <;> decide)
    hb4_3 hb5_3 hf03 hf13' (fun hp => by subst hp; rfl)
    (by cases pass2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf1State ⊢
        · rw [hf1State]; decide
        · simp only [List.length_cons, List.length_nil, bioFifoDepth]; omega)
  refine hI2.trans fun c4 sh4 ks4 hrel4 hdom4 him4
      ⟨hpc4, hdm4, ha24, hsp4, hs04, hs14, hgp4, htp4, hx274, hf24, hf34,
       o4, o5, heq2, hf04, hf14⟩ => ?_
  have hx27_4 : ks4.data.regs.get .x27 = if pass2 then (-8#32) else 0#32 := by
    rw [hx274]; cases pass2 <;> decide
  have ha24' : ks4.data.regs.get .a2 = bPtr + 24#32 := by rw [ha24]; wnf_bv
  have hbAl24 : isAligned .W32 (bPtr + 24#32) = true := isAligned32_add_const hbAl 24 (by decide)
  have hbR4 := fe8Readable_congr_mem (hdm4.trans (hdm3.trans (hdm2.trans hdm1))).symm hbR
  have hb6_4 : ∃ R, ks4.data.dmem =⋆ Eq ((UInt32.ofBitVec b.l6).At (bPtr + 24#32)) ⋆ R :=
    hbR4.2.2.2.2.2.2.1
  have hb7_4 : ∃ R, ks4.data.dmem =⋆ Eq ((UInt32.ofBitVec b.l7).At (bPtr + 24#32 + 4#32)) ⋆ R := by
    have : bPtr + 24#32 + 4#32 = bPtr + 28#32 := by wnf_bv
    rw [this]; exact hbR4.2.2.2.2.2.2.2
  have hf14' : (sh4.fifos.get 1).entries = if pass2 then [p10, p11, o4, o5] else [o4, o5] := by
    rw [hf14]
    cases pass2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf1State ⊢
    · rw [hf1State]; rfl
    · rfl
  have hI3 := feMul_iter_exec (bPtr := bPtr + 24#32) (b0v := b.l6) (b1v := b.l7)
    (a0v := a0v) (a1v := a1v) (a2v := a2v) (a3v := a3v)
    (w0v := ks4.data.regs.get .t0) (w1v := ks4.data.regs.get .t1)
    (w2v := ks4.data.regs.get .t2) (w3v := ks4.data.regs.get .x26)
    (x27v := if pass2 then (-8#32) else 0#32)
    (pass2 := pass2) (pushF0 := false) (loopBack := false)
    (f0l := f0l ++ [o0, o1] ++ [o2, o3])
    (f1l := if pass2 then [p10, p11, o4, o5] else [o4, o5])
    (p0 := p10) (p1 := p11) (f1Tail := [o4, o5])
    hrel4 hdom4 him4 hpc4 hbAl24 ha24' hs04 hs14 hgp4 htp4 hx27_4 rfl rfl rfl rfl
    (by cases pass2 <;> decide) (by cases pass2 <;> decide) (by cases pass2 <;> decide)
    hb6_4 hb7_4 hf04 hf14' (fun hp => by subst hp; rfl)
    (by cases pass2 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil, bioFifoDepth] <;> omega)
  refine hI3.trans fun c5 sh5 ks5 hrel5 hdom5 him5
      ⟨hpc5, hdm5, ha25, hsp5, hs05, hs15, hgp5, htp5, hx275, hf25, hf35,
       o6, o7, heq3, hf05, hf15⟩ => ?_
  have hf15' : (sh5.fifos.get 1).entries = [o4, o5, o6, o7] := by
    rw [hf15]; cases pass2 <;> rfl
  have hx27_5 : ks5.data.regs.get .x27 = if pass2 then (-9#32) else (-1#32) := by
    rw [hx275]; cases pass2 <;> decide
  have ha25' : ks5.data.regs.get .a2 = bPtr + 32#32 := by rw [ha25]; wnf_bv
  -- Push t0 (o8), t1 (o9), t2 (o10) to FIFO1 at 0x4fc, 0x4fe, 0x500
  let o8 := ks5.data.regs.get .t0
  let o9 := ks5.data.regs.get .t1
  let o10 := ks5.data.regs.get .t2
  let o11 := ks5.data.regs.get .x26
  have hpcC5 : c5.pc = 0x4fc#32 := EcdhRun.pc_eq_of_rel hrel5 hpc5
  have hP0 := ecdhRun_pushFifo_at (pc := 0x4fc#32) (fid := 1) (rs2 := .t0)
    hrel5 hdom5 him5 hpcC5 (by decide) (by decide) (by decide +kernel) (by decide)
    (by rw [hf15']; simp only [List.length_cons, List.length_nil, bioFifoDepth]; omega) (by decide)
  refine hP0.trans fun c6 sh6 ks6 hrel6 hdom6 him6 ⟨hks6, hsh6⟩ => ?_
  have hpcC6 : c6.pc = 0x4fe#32 :=
    EcdhRun.pc_eq_of_rel hrel6 (by rw [hks6]; dsimp only [pcAt]; decide)
  have hf16 : (sh6.fifos.get 1).entries = [o4, o5, o6, o7, o8] := by
    rw [hsh6, Vec4.get_set_same]; dsimp only; rw [hf15']; rfl
  have hP1 := ecdhRun_pushFifo_at (pc := 0x4fe#32) (fid := 1) (rs2 := .t1)
    hrel6 hdom6 him6 hpcC6 (by decide) (by decide) (by decide +kernel) (by decide)
    (by rw [hf16]; simp only [List.length_cons, List.length_nil, bioFifoDepth]; omega) (by decide)
  refine hP1.trans fun c7 sh7 ks7 hrel7 hdom7 him7 ⟨hks7, hsh7⟩ => ?_
  have hpcC7 : c7.pc = 0x500#32 :=
    EcdhRun.pc_eq_of_rel hrel7 (by rw [hks7, hks6]; dsimp only [pcAt]; decide)
  have hf17 : (sh7.fifos.get 1).entries = [o4, o5, o6, o7, o8, o9] := by
    rw [hsh7, Vec4.get_set_same]; dsimp only; rw [hf16, hks6]; rfl
  have hP2 := ecdhRun_pushFifo_at (pc := 0x500#32) (fid := 1) (rs2 := .t2)
    hrel7 hdom7 him7 hpcC7 (by decide) (by decide) (by decide +kernel) (by decide)
    (by rw [hf17]; simp only [List.length_cons, List.length_nil, bioFifoDepth]; omega) (by decide)
  refine hP2.trans fun c8 sh8 ks8 hrel8 hdom8 him8 ⟨hks8, hsh8⟩ => ?_
  have hpcC8 : c8.pc = 0x502#32 :=
    EcdhRun.pc_eq_of_rel hrel8 (by rw [hks8, hks7, hks6]; dsimp only [pcAt]; decide)
  have hEvEnd : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 (if pass2 then 0x516 else 0x508) ∧
        st.ms.data.dmem = ks5.data.dmem ∧
        st.ms.data.regs = ks5.data.regs.set .a3 (-1#32)) ∧
        st.leak = [] ++ feMulPassEndLeak pass2) ⟨ks8, []⟩ := by
    rw [hks8, hks7, hks6]
    dsimp only
    have hpc502 : Int64.ofBitVec ((0x500#32 + 2#32).zeroExtend 64) = pcAt 0#32 0x502 := by
      unfold pcAt; decide
    rw [hpc502]
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a3 .x0 (.int64 (-1)))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have hbne : ((evalAluOps ks5.data.regs [(2, .ADDI .a3 .x0 (.int64 (-1)))]).get .x27 !=
        (evalAluOps ks5.data.regs [(2, .ADDI .a3 .x0 (.int64 (-1)))]).get .a3) = pass2 := by
      dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_x0, hx27_5]
      cases pass2 <;> decide
    refine reloc_bne_step (off := 0x504) (sz := 4) (rs1 := .x27) (rs2 := .a3) (delta := 18)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only
    rw [hbne]
    refine .done _ ⟨⟨by dsimp only; cases pass2 <;> (unfold pcAt; decide), rfl,
      by dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_x0]; congr 1⟩, ?_⟩
    dsimp only [feMulPassEndLeak, aluBlockLeak, blockByteSize]
    simp only [List.cons_append, List.nil_append, BitVec.zero_add]
  have hOkEnd : EcdhPureLeakOk (feMulPassEndLeak pass2) := by
    cases pass2 <;> exact ecdhPureLeakOk_of_noStore
      (by dsimp only [feMulPassEndLeak, fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp [feMulPassEndLeak] at h)
  refine (EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 (if pass2 then 0x516 else 0x508) ∧
      ms.data.dmem = ks5.data.dmem ∧ ms.data.regs = ks5.data.regs.set .a3 (-1#32))
    hrel8 hdom8 him8 (isValidEcdhPc_of_fast (by rw [hpcC8]; decide)) hEvEnd hOkEnd
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; cases pass2 <;> decide))).conseq
    fun ks9 sh9 ⟨⟨hp9, hd9, hrg9⟩, hff9⟩ => ?_
  have hdmAll : ks9.data.dmem = ks₀.data.dmem :=
    hd9.trans (hdm5.trans (hdm4.trans (hdm3.trans (hdm2.trans hdm1))))
  have hf0All : (sh9.fifos.get 0).entries = f0l ++ [o0, o1, o2, o3] := by
    rw [hff9, hsh8, Vec4.get_set_of_ne _ (by decide), hsh7, Vec4.get_set_of_ne _ (by decide),
      hsh6, Vec4.get_set_of_ne _ (by decide), hf05]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  have hf1All : (sh9.fifos.get 1).entries = [o4, o5, o6, o7, o8, o9, o10] := by
    rw [hff9, hsh8, Vec4.get_set_same]; dsimp only
    rw [hf17, hks7, hks6]; rfl
  have hf2All : sh9.fifos.get 2 = sh₀.fifos.get 2 := by
    rw [hff9, hsh8, Vec4.get_set_of_ne _ (by decide), hsh7, Vec4.get_set_of_ne _ (by decide),
      hsh6, Vec4.get_set_of_ne _ (by decide), hf25, hf24, hf23, hf22, hfif1]
  have hf3All : sh9.fifos.get 3 = sh₀.fifos.get 3 := by
    rw [hff9, hsh8, Vec4.get_set_of_ne _ (by decide), hsh7, Vec4.get_set_of_ne _ (by decide),
      hsh6, Vec4.get_set_of_ne _ (by decide), hf35, hf34, hf33, hf32, hfif1]
  refine ⟨hp9, hdmAll,
    by rw [hrg9, RegFile.get_set_of_ne _ (by decide), hsp5, hsp4, hsp3, hsp2, hr1.1],
    by rw [hrg9, RegFile.get_set_of_ne _ (by decide), ha25'],
    hf2All, hf3All,
    o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11,
    by rw [hrg9, RegFile.get_set_of_ne _ (by decide)],
    hf0All, hf1All, ?_⟩
  have hv0 : val4 0#32 0#32 0#32 0#32 = 0 := by decide
  rw [hv0] at heq0
  have hcomb : ∀ (c0 c1 c2 c3 w1 w2 w3 q0 q1 q2 q3 : Nat),
      o0.toNat + 2 ^ 32 * o1.toNat + 2 ^ 64 * w1 = c0 + 0 + q0 →
      o2.toNat + 2 ^ 32 * o3.toNat + 2 ^ 64 * w2 = c1 + w1 + q1 →
      o4.toNat + 2 ^ 32 * o5.toNat + 2 ^ 64 * w3 = c2 + w2 + q2 →
      o6.toNat + 2 ^ 32 * o7.toNat + 2 ^ 64 *
        (o8.toNat + 2 ^ 32 * o9.toNat + 2 ^ 64 * o10.toNat + 2 ^ 96 * o11.toNat) =
        c3 + w3 + q3 →
      o0.toNat + 2 ^ 32 * o1.toNat + 2 ^ 64 * o2.toNat + 2 ^ 96 * o3.toNat +
        2 ^ 128 * o4.toNat + 2 ^ 160 * o5.toNat + 2 ^ 192 * o6.toNat + 2 ^ 224 * o7.toNat +
        2 ^ 256 * o8.toNat + 2 ^ 288 * o9.toNat + 2 ^ 320 * o10.toNat + 2 ^ 352 * o11.toNat =
      (c0 + 2 ^ 64 * c1 + 2 ^ 128 * c2 + 2 ^ 192 * c3) +
        (q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2 + 2 ^ 192 * q3) :=
          fun _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 => by
    omega
  have hmulB : val4 a0v a1v a2v a3v * b.val =
      val4 a0v a1v a2v a3v * (b.l0.toNat + 2 ^ 32 * b.l1.toNat) +
      2 ^ 64 * (val4 a0v a1v a2v a3v * (b.l2.toNat + 2 ^ 32 * b.l3.toNat)) +
      2 ^ 128 * (val4 a0v a1v a2v a3v * (b.l4.toNat + 2 ^ 32 * b.l5.toNat)) +
      2 ^ 192 * (val4 a0v a1v a2v a3v * (b.l6.toNat + 2 ^ 32 * b.l7.toNat)) := by
    dsimp only [Fe8.val]; grind
  rw [hmulB]
  have hres := hcomb _ _ _ _ _ _ _ _ _ _ _ heq0 heq1 heq2 heq3
  cases pass2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hres ⊢ <;> omega

/-! ## 5. Complete `fe_mul` 2-Pass Product Front-End (`0x3c2..0x518`) -/

/-- Full 2-pass BIO schoolbook product front-end (`0x3c2..0x518`):
spills `(ra, outPtr, aPtr)` to `[sp0 - 16, sp0 - 4)` and computes exact `T : Fe16` with
`T.val = a.val * b.val`, `FIFO0 = T.lo.toList`, `FIFO1 = [T.hi.l0..l6]`, and `t2 = T.hi.l7`. -/
theorem feMul_prod_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp0 oldRa oldOut oldA outPtr aPtr bPtr : BitVec 32} {a b : Fe8} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x3c2)
    (hspAl : isAligned .W32 sp0 = true)
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ (sp0 - 16#32).toNat + 12 ≤ 0x1000)
    (haAl : isAligned .W32 aPtr = true) (hbAl : isAligned .W32 bPtr = true)
    (hsp : ks₀.data.regs.get .sp = sp0)
    (ha0 : ks₀.data.regs.get .a0 = outPtr)
    (ha1 : ks₀.data.regs.get .a1 = aPtr)
    (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆ R)
    (haR : ∀ (F : Mem 32 → Prop) (dm' : Mem 32), (dm' =⋆ F ⋆ R) → Fe8Readable dm' aPtr a)
    (hbR : ∀ (F : Mem 32 → Prop) (dm' : Mem 32), (dm' =⋆ F ⋆ R) → Fe8Readable dm' bPtr b)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := feMulProdPcsObs sp0 aPtr bPtr
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x518 ∧
      ks₁.data.regs.get .sp = sp0 - 16#32 ∧
      (ks₁.data.dmem =⋆ feMulFrameAt sp0 (ks₀.data.regs.get .ra) outPtr aPtr ⋆ R) ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ T : Fe16, T.val = a.val * b.val ∧
        (sh₁.fifos.get 0).entries =
          [T.lo.l0, T.lo.l1, T.lo.l2, T.lo.l3, T.lo.l4, T.lo.l5, T.lo.l6, T.lo.l7] ∧
        (sh₁.fifos.get 1).entries =
          [T.hi.l0, T.hi.l1, T.hi.l2, T.hi.l3, T.hi.l4, T.hi.l5, T.hi.l6] ∧
        ks₁.data.regs.get .t2 = T.hi.l7 := by
  have hpcC0 : c₀.pc = 0x3c2#32 := EcdhRun.pc_eq_of_rel hrel₀ hpc
  have hsp16Al : isAligned .W32 (sp0 - 16#32) = true := by
    have h1 := isAligned32_add_const hspAl (2 ^ 32 - 16) (by decide)
    have heq : sp0 + BitVec.ofNat 32 (2 ^ 32 - 16) = sp0 - 16#32 := by wnf_bv
    rwa [heq] at h1
  have hsp12Eq : sp0 - 16#32 + 4#32 = sp0 - 12#32 := by wnf_bv
  have hsp8Eq : sp0 - 16#32 + 8#32 = sp0 - 8#32 := by wnf_bv
  -- Step 1: Prologue (0x3c2..0x3cc)
  have hEvPro : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x3cc ∧
        st.ms.data.regs = (ks₀.data.regs.set .sp (sp0 - 16#32)).set .x27 3#32 ∧
        st.ms.data.dmem =⋆ feMulFrameAt sp0 (ks₀.data.regs.get .ra) outPtr aPtr ⋆ R) ∧
        st.leak = [] ++ feMulProLeak sp0) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
    dsimp only at hpc hsp ha0 ha1 hmem
    subst hpc
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .sp .sp (.int64 (-16)))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have hsp' : (evalAluOps rf0 [(2, .ADDI .sp .sp (.int64 (-16)))]).get .sp = sp0 - 16#32 := by
      dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_same _ (by decide), hsp]
      wnf_bv
    have hra' : (evalAluOps rf0 [(2, .ADDI .sp .sp (.int64 (-16)))]).get .ra = rf0.get .ra := by
      dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_of_ne _ (by decide)]
    have ha0' : (evalAluOps rf0 [(2, .ADDI .sp .sp (.int64 (-16)))]).get .a0 = outPtr := by
      dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_of_ne _ (by decide), ha0]
    have ha1' : (evalAluOps rf0 [(2, .ADDI .sp .sp (.int64 (-16)))]).get .a1 = aPtr := by
      dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_of_ne _ (by decide), ha1]
    refine reloc_sw_off (sz := 2) (off := 0) (rs1 := .sp) (rs2 := .ra) (old := oldRa)
      (R := Eq ((UInt32.ofBitVec oldOut).At (sp0 - 12#32)) ⋆
            Eq ((UInt32.ofBitVec oldA).At (sp0 - 8#32)) ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp', BitVec.add_zero]; unfold feMulFrameAt at hmem; ecancel)
      (by rw [hsp', BitVec.add_zero]; exact hsp16Al) fun dm1 hdm1 => ?_
    rw [hra', hsp', BitVec.add_zero] at hdm1
    refine reloc_sw_off (sz := 2) (off := 4) (rs1 := .sp) (rs2 := .a0) (old := oldOut)
      (R := Eq ((UInt32.ofBitVec (rf0.get .ra)).At (sp0 - 16#32)) ⋆
            Eq ((UInt32.ofBitVec oldA).At (sp0 - 8#32)) ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp', hsp12Eq]; ecancel)
      (by rw [hsp']; exact isAligned32_add_const hsp16Al 4 (by decide)) fun dm2 hdm2 => ?_
    rw [ha0', hsp', hsp12Eq] at hdm2
    refine reloc_sw_off (sz := 2) (off := 8) (rs1 := .sp) (rs2 := .a1) (old := oldA)
      (R := Eq ((UInt32.ofBitVec (rf0.get .ra)).At (sp0 - 16#32)) ⋆
            Eq ((UInt32.ofBitVec outPtr).At (sp0 - 12#32)) ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp', hsp8Eq]; ecancel)
      (by rw [hsp']; exact isAligned32_add_const hsp16Al 8 (by decide)) fun dm3 hdm3 => ?_
    rw [ha1', hsp', hsp8Eq] at hdm3
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .x27 .x0 (.int64 3))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine .done _ ⟨⟨rfl, ?_, ?_⟩, ?_⟩
    · dsimp only [evalAluOps, evalAluOp32]
      rw [hsp, RegFile.get_x0]
      have h1 : sp0 + BitVec.setWidth 32 (-16 : Int64).toBitVec = sp0 - 16#32 := by wnf_bv
      have h2 : (0#32 : BitVec 32) + BitVec.setWidth 32 (3 : Int64).toBitVec = 3#32 := by decide
      rw [h1, h2]
    · unfold feMulFrameAt
      ecancel
    · rw [hsp', BitVec.add_zero, hsp12Eq, hsp8Eq]
      dsimp only [feMulProLeak, aluBlockLeak, blockByteSize]
      simp only [List.cons_append, List.nil_append, BitVec.zero_add]
  have hOkPro : EcdhPureLeakOk (feMulProLeak sp0) :=
    ecdhPureLeakOk_of_fetch_store
      (by dsimp only [feMulProLeak, fetchPcsOfLeak]; decide +kernel)
      fun addr _ h => by
        dsimp only [feMulProLeak] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · omega
        · have : (sp0 - 12#32).toNat = (sp0 - 16#32).toNat + 4 := by
            rw [← hsp12Eq, BitVec.toNat_add]
            simp only [BitVec.toNat_ofNat]
            omega
          omega
        · have : (sp0 - 8#32).toNat = (sp0 - 16#32).toNat + 8 := by
            rw [← hsp8Eq, BitVec.toNat_add]
            simp only [BitVec.toNat_ofNat]
            omega
          omega
  have hRunPro := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x3cc ∧
      ms.data.regs = (ks₀.data.regs.set .sp (sp0 - 16#32)).set .x27 3#32 ∧
      ms.data.dmem =⋆ feMulFrameAt sp0 (ks₀.data.regs.get .ra) outPtr aPtr ⋆ R)
    hrel₀ hdom₀ him₀ (isValidEcdhPc_of_fast (by rw [hpcC0]; decide)) hEvPro hOkPro
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  dsimp only [feMulProdPcsObs]
  simp only [List.append_assoc]
  refine hRunPro.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, hrf1, hdm1⟩, hfif1⟩ => ?_
  have haR1 := haR _ _ hdm1
  have hbR1 := hbR _ _ hdm1
  -- Step 2: Pass 1 (0x3cc..0x508)
  have hPass1 := feMul_pass_exec (aPtr := aPtr) (bPtr := bPtr)
    (a0v := a.l0) (a1v := a.l1) (a2v := a.l2) (a3v := a.l3) (b := b) (pass2 := false)
    (f0l := []) (f1l := []) (p4 := 0#32) (p5 := 0#32) (p6 := 0#32) (p7 := 0#32)
    (p8 := 0#32) (p9 := 0#32) (p10 := 0#32) (p11 := 0#32)
    hrel1 hdom1 him1 hpc1 haAl hbAl
    (by rw [hrf1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      ha1]; rfl)
    (by rw [hrf1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha2])
    (by rw [hrf1, RegFile.get_set_same _ (by decide)]; rfl)
    haR1.1 haR1.2.1 haR1.2.2.1 haR1.2.2.2.1 hbR1
    (by rw [hfif1, hf0]) (by rw [hfif1, hf1]) (by decide) rfl
  refine hPass1.trans fun c2 sh2 ks2 hrel2 hdom2 him2
      ⟨hpc2, hdm2, hsp2, ha22, hf22, hf32,
       p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, hx262, hf02, hf12, hEqP1⟩ => ?_
  have hsp2' : ks2.data.regs.get .sp = sp0 - 16#32 := by
    rw [hsp2, hrf1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  -- Step 3: Push p11 to FIFO1 at 0x508 + Bridge (0x50a..0x514 -> 0x3cc)
  have hpcC2 : c2.pc = 0x508#32 := EcdhRun.pc_eq_of_rel hrel2 hpc2
  have hPushP11 := ecdhRun_pushFifo_at (pc := 0x508#32) (fid := 1) (rs2 := .x26)
    hrel2 hdom2 him2 hpcC2 (by decide) (by decide) (by decide +kernel) (by decide)
    (by rw [hf12]; simp only [List.length_cons, List.length_nil, bioFifoDepth]; omega) (by decide)
  refine hPushP11.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨hks3, hsh3⟩ => ?_
  have hpcC3 : c3.pc = 0x50a#32 :=
    EcdhRun.pc_eq_of_rel hrel3 (by rw [hks3]; dsimp only [pcAt]; decide)
  have hdm2' : ks2.data.dmem =⋆ feMulFrameAt sp0 (ks₀.data.regs.get .ra) outPtr aPtr ⋆ R := by
    rw [hdm2]; exact hdm1
  let brOps : List (Nat × Operation) :=
    [(2, .ADDI .a1 .a1 (.int64 16)), (4, .ADDI .a2 .a2 (.int64 (-32))),
     (2, .ADDI .x27 .x0 (.int64 (-5)))]
  have hEvBr : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x3cc ∧ st.ms.data.dmem = ks2.data.dmem ∧
        st.ms.data.regs = evalAluOps (ks2.data.regs.set .a1 aPtr) brOps) ∧
        st.leak = [] ++ feMulBridgeLeak sp0) ⟨ks3, []⟩ := by
    rw [hks3]
    have hpc50a : Int64.ofBitVec ((0x508#32 + 2#32).zeroExtend 64) = pcAt 0#32 0x50a := by
      unfold pcAt; decide
    rw [hpc50a]
    refine reloc_lw_off (sz := 2) (off := 8) (rd := .a1) (rs1 := .sp) (v := aPtr)
      (R := Eq ((UInt32.ofBitVec (ks₀.data.regs.get .ra)).At (sp0 - 16#32)) ⋆
            Eq ((UInt32.ofBitVec outPtr).At (sp0 - 12#32)) ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp2', hsp8Eq]; unfold feMulFrameAt at hdm2'; ecancel)
      (by rw [hsp2']; exact isAligned32_add_const hsp16Al 8 (by decide)) ?_
    refine ecdh_aluBlock_step (byteLen := 8) brOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine reloc_jal_step (off := 0x514) (sz := 2) (rd := .x0) (delta := -328)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    rw [RegFile.set_x0]
    refine .done _ ⟨⟨by dsimp only [pcAt, brOps, blockByteSize]; decide, rfl, rfl⟩, ?_⟩
    rw [hsp2', hsp8Eq]
    dsimp only [feMulBridgeLeak, brOps, aluBlockLeak, blockByteSize]
    simp only [List.cons_append, List.nil_append, BitVec.zero_add]
  have hOkBr : EcdhPureLeakOk (feMulBridgeLeak sp0) :=
    ecdhPureLeakOk_of_noStore
      (by dsimp only [feMulBridgeLeak, fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp [feMulBridgeLeak] at h)
  have hRunBr := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x3cc ∧ ms.data.dmem = ks2.data.dmem ∧
      ms.data.regs = evalAluOps (ks2.data.regs.set .a1 aPtr) brOps)
    hrel3 hdom3 him3 (isValidEcdhPc_of_fast (by rw [hpcC3]; decide)) hEvBr hOkBr
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hRunBr.trans fun c4 sh4 ks4 hrel4 hdom4 him4 ⟨⟨hpc4, hdm4, hrf4⟩, hfif4⟩ => ?_
  have hbrRegs : ks4.data.regs.get .sp = sp0 - 16#32 ∧
      ks4.data.regs.get .a1 = aPtr + 16#32 ∧
      ks4.data.regs.get .a2 = bPtr ∧
      ks4.data.regs.get .x27 = -5#32 := by
    rw [hrf4]
    rcases ks2 with ⟨⟨rf2, _, _⟩, _⟩
    dsimp only at hsp2' ha22
    cases rf2
    dsimp only [brOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set] at *
    rw [hsp2', ha22]
    refine ⟨rfl, by wnf_bv, by wnf_bv, by decide⟩
  have hdm4' : ks4.data.dmem =⋆ feMulFrameAt sp0 (ks₀.data.regs.get .ra) outPtr aPtr ⋆ R := by
    rw [hdm4]; exact hdm2'
  have haR4 := haR _ _ hdm4'
  have hbR4 := hbR _ _ hdm4'
  have haHiAl : isAligned .W32 (aPtr + 16#32) = true := isAligned32_add_const haAl 16 (by decide)
  have ha4r : ∃ R', ks4.data.dmem =⋆ Eq ((UInt32.ofBitVec a.l4).At (aPtr + 16#32)) ⋆ R' :=
    haR4.2.2.2.2.1
  have ha5r : ∃ R', ks4.data.dmem =⋆ Eq ((UInt32.ofBitVec a.l5).At (aPtr + 16#32 + 4#32)) ⋆ R' := by
    have : aPtr + 16#32 + 4#32 = aPtr + 20#32 := by wnf_bv
    rw [this]; exact haR4.2.2.2.2.2.1
  have ha6r : ∃ R', ks4.data.dmem =⋆ Eq ((UInt32.ofBitVec a.l6).At (aPtr + 16#32 + 8#32)) ⋆ R' := by
    have : aPtr + 16#32 + 8#32 = aPtr + 24#32 := by wnf_bv
    rw [this]; exact haR4.2.2.2.2.2.2.1
  have ha7r : ∃ R', ks4.data.dmem =⋆ Eq ((UInt32.ofBitVec a.l7).At (aPtr + 16#32 + 12#32)) ⋆ R' :=
    by
    have : aPtr + 16#32 + 12#32 = aPtr + 28#32 := by wnf_bv
    rw [this]; exact haR4.2.2.2.2.2.2.2
  have hf04 : (sh4.fifos.get 0).entries = [p0, p1, p2, p3] := by
    rw [hfif4, hsh3, Vec4.get_set_of_ne _ (by decide), hf02]; rfl
  have hf14 : (sh4.fifos.get 1).entries = [p4, p5, p6, p7, p8, p9, p10, p11] := by
    rw [hfif4, hsh3, Vec4.get_set_same]; dsimp only; rw [hf12, hx262]; rfl
  -- Step 4: Pass 2 (0x3cc..0x516)
  have hPass2 := feMul_pass_exec (aPtr := aPtr) (bPtr := bPtr)
    (a0v := a.l4) (a1v := a.l5) (a2v := a.l6) (a3v := a.l7) (b := b) (pass2 := true)
    (f0l := [p0, p1, p2, p3]) (f1l := [p4, p5, p6, p7, p8, p9, p10, p11])
    (p4 := p4) (p5 := p5) (p6 := p6) (p7 := p7) (p8 := p8) (p9 := p9) (p10 := p10) (p11 := p11)
    hrel4 hdom4 him4 hpc4 haHiAl hbAl hbrRegs.2.1 hbrRegs.2.2.1 hbrRegs.2.2.2
    ha4r ha5r ha6r ha7r hbR4 hf04 hf14
    (by simp only [List.length_cons, List.length_nil]; omega) rfl
  refine hPass2.trans fun c5 sh5 ks5 hrel5 hdom5 him5
      ⟨hpc5, hdm5, hsp5, _, hf25, hf35,
       t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, hx265, hf05, hf15, hEqP2⟩ => ?_
  -- Step 5: Final `0x516: mv t2, x26` -> `0x518`
  have hpcC5 : c5.pc = 0x516#32 := EcdhRun.pc_eq_of_rel hrel5 hpc5
  have hEvFin : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x518 ∧ st.ms.data.dmem = ks5.data.dmem ∧
        st.ms.data.regs = ks5.data.regs.set .t2 t15) ∧ st.leak = [] ++ [.fetch 0x516#32 2])
      ⟨ks5, []⟩ := by
    rcases ks5 with ⟨d5, pc5⟩
    dsimp only at hpc5 hx265
    subst hpc5
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .t2 .x0 .x26)]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine .done _ ⟨⟨rfl, rfl,
      by dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_x0, hx265]; congr 1; wnf_bv⟩,
      by dsimp only [aluBlockLeak]; rfl⟩
  have hOkFin : EcdhPureLeakOk [.fetch 0x516#32 2] :=
    ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp at h)
  refine (EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x518 ∧ ms.data.dmem = ks5.data.dmem ∧
      ms.data.regs = ks5.data.regs.set .t2 t15)
    hrel5 hdom5 him5 (isValidEcdhPc_of_fast (by rw [hpcC5]; decide)) hEvFin hOkFin
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))).conseq
    fun ks6 sh6 ⟨⟨hp6, hd6, hrg6⟩, hff6⟩ => ?_
  let T : Fe16 := ⟨⟨p0, p1, p2, p3, t4, t5, t6, t7⟩, ⟨t8, t9, t10, t11, t12, t13, t14, t15⟩⟩
  refine ⟨hp6,
    by rw [hrg6, RegFile.get_set_of_ne _ (by decide), hsp5, hbrRegs.1],
    by rw [hd6, hdm5]; exact hdm4',
    by rw [hff6, hf25, hfif4, hsh3, Vec4.get_set_of_ne _ (by decide), hf22, hfif1],
    by rw [hff6, hf35, hfif4, hsh3, Vec4.get_set_of_ne _ (by decide), hf32, hfif1],
    T, ?_,
    by rw [hff6, hf05]; rfl,
    by rw [hff6, hf15],
    by rw [hrg6, RegFile.get_set_same _ (by decide)]⟩
  have hAB : a.val * b.val =
      val4 a.l0 a.l1 a.l2 a.l3 * b.val + 2 ^ 128 * (val4 a.l4 a.l5 a.l6 a.l7 * b.val) := by
    have hA : a.val = val4 a.l0 a.l1 a.l2 a.l3 + 2 ^ 128 * val4 a.l4 a.l5 a.l6 a.l7 := by
      dsimp only [Fe8.val, val4]; omega
    rw [hA, Nat.add_mul, Nat.mul_assoc]
  rw [hAB]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hEqP1 hEqP2
  generalize val4 a.l0 a.l1 a.l2 a.l3 * b.val = P1 at hEqP1 ⊢
  generalize val4 a.l4 a.l5 a.l6 a.l7 * b.val = P2 at hEqP2 ⊢
  dsimp only [T, Fe16.val, Fe8.val]
  omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

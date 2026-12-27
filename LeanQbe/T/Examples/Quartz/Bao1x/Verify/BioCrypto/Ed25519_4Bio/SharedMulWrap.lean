/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedMul
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Shared 4-Core `fe_mul`, `fe_sqr`, `fe_mul_a_fifo` (`Ed25519_4Bio.SharedMulWrap`)

Zero-Kraken-TCB end-to-end `CoreIoExec` specifications across **all 4 cores** for:
- `fe_mul_exec_all`: `out = reduce512_8 (win4Mul16 a b)` (in-place safe, all 4 cores),
- `fe_sqr_exec_all`: `out = reduce512_8 (win4Mul16 a a)` (in-place safe, all 4 cores),
- `fe_mul_a_fifo_exec_all`: pops `a[0..7]` from `MUL_A_FIFO`, signals `MUL_A_FIFO_EV`, writes
  `out = reduce512_8 (win4Mul16 a b)` (Cores 0, 1, 3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside getSReg setSReg)

@[expose] public section

/-! ## 1. Exact IO Traces for `fe_mul`, `fe_sqr`, `fe_mul_a_fifo` -/

/-- Base PC of `.Lmul_p1_go` (peeled `j = 0`) for core `cid`. -/
def p1J0Base (cid : CoreId) : Nat :=
  if cid = 2 then 0x0264 else feMulBase cid + 24

/-- Base PC of `.Lp1_done` for core `cid`. -/
def p1DoneBase (cid : CoreId) : Nat := p1Loop7Base cid + 396

/-- Peeled `j = 0` offsets (20 insns = 64 bytes; Core 2 adds `li a0, 2` at +64). -/
def p1J0Offsets : List Nat :=
  [0, 4, 8, 12, 16, 20, 22, 24, 28, 32, 36, 38, 40, 44, 48, 52, 54, 56, 60, 62]

/-- Exact pure-PC IO trace of `fe_mul` (`feMulBase cid -> ret`) for any core `cid`. -/
def feMulTr (cid : CoreId) : List (BitVec 32 × BioIoOp) :=
  let b := feMulBase cid
  let j0 := p1J0Base cid
  let d := p1DoneBase cid
  let pro := if cid = 2 then
      purePcs ([0, 2, 4, 6, 8, 10, 12, 16].map fun o => BitVec.ofNat 32 (b + o))
    else
      purePcs ([0, 2, 4, 6, 8, 10, 12, 14, 16, 20].map fun o => BitVec.ofNat 32 (b + o))
  let j0Tr := purePcs ((p1J0Offsets ++ if cid = 2 then [64] else []).map
    fun o => BitVec.ofNat 32 (j0 + o))
  let mid := if cid = 2 then
      purePcs ([0, 2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 26, 28, 30, 32, 34].map
        fun o => BitVec.ofNat 32 (d + o))
    else
      purePcs ([0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 24, 28, 30, 32, 34, 36, 38].map
        fun o => BitVec.ofNat 32 (d + o))
  pro ++ j0Tr ++ p1Loop7Tr (p1Loop7Base cid) ++ mid ++ p2Loop8Tr (p2Loop8Base cid) ++ red512Tr cid

/-- Exact pure-PC IO trace of `fe_sqr` (`feMulBase cid - 2 -> ret`) for any core `cid`. -/
def feSqrTr (cid : CoreId) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 (feMulBase cid - 2), .pure)] ++ feMulTr cid

/-- Exact IO trace of `fe_mul_a_fifo` (`feMulBase cid - 16 -> ret`) for Cores `0, 1, 3`. -/
def feMulAFifoTr (cid : CoreId) (a : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let b := feMulBase cid
    let j0 := p1J0Base cid
    let d := p1DoneBase cid
    let fid := mulAFifoId cid
    let ev := mulAFifoEv cid
    let p2 := b + 1148
    let evSz := if cid = 1 then 4 else 2
    let pro := purePcs ([b - 16, b - 14, b, b + 2, b + 4, b + 6, b + 8,
      b + 10].map (BitVec.ofNat 32)) ++
      [(BitVec.ofNat 32 (b - 12), .fifoPop fid a0), (BitVec.ofNat 32 (b - 10), .fifoPop fid a1),
       (BitVec.ofNat 32 (b - 8), .fifoPop fid a2), (BitVec.ofNat 32 (b - 6), .fifoPop fid a3),
       (BitVec.ofNat 32 (b - 4), .pure)]
    let j0Tr := purePcs (p1J0Offsets.map fun o => BitVec.ofNat 32 (j0 + o))
    let mid := purePcs ([0, 2, 4, 6, 8, 10, 12].map fun o => BitVec.ofNat 32 (d + o)) ++
      [(BitVec.ofNat 32 p2, .fifoPop fid a4), (BitVec.ofNat 32 (p2 + 2), .fifoPop fid a5),
       (BitVec.ofNat 32 (p2 + 4), .fifoPop fid a6), (BitVec.ofNat 32 (p2 + 6), .fifoPop fid a7),
       (BitVec.ofNat 32 (p2 + 8), .pure), (BitVec.ofNat 32 (p2 + 8 + evSz), .evSet ev),
       (BitVec.ofNat 32 (p2 + 10 + evSz), .pure)] ++
      purePcs ([28, 30, 32, 34, 36, 38].map fun o => BitVec.ofNat 32 (d + o))
    pro ++ j0Tr ++ p1Loop7Tr (p1Loop7Base cid) ++ mid ++ p2Loop8Tr (p2Loop8Base cid) ++ red512Tr cid
  | _ => []

theorem feMulAFifoTr_pcs (cid : CoreId) (a : List (BitVec 32)) (ha : a.length = 8) :
    (feMulAFifoTr cid a).map Prod.fst =
      (feMulAFifoTr cid (List.replicate 8 0#32)).map Prod.fst := by
  rcases a with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  simp only [feMulAFifoTr, purePcs, List.replicate, List.map_append, List.map_cons, List.map_nil]

end

/-! ## 2. Decode Certificates & Peeled `j = 0` Micro-Lemma -/

private theorem rvMulhu_eq_bv32Mulhu' (a b : BitVec 32) :
    Kraken.RISCV.rvMulhu a b = bv32Mulhu a b := rfl

private theorem fin4_cases'' (cid : CoreId) : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

private noncomputable def p1J0AOps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x27 .x12 0, 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .bin .mul .x6 .x9 .x27, 4),
   (pc + 16, .bin .mulhu .x14 .x9 .x27, 4), (pc + 20, .bin .add .x6 .x6 .x1, 2),
   (pc + 22, .sw .x13 .x2 0, 2), (pc + 24, .bin .sltu .x15 .x6 .x1, 4)]

private noncomputable def p1J0BOps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc + 28, .bin .mul .x7 .x3 .x27, 4), (pc + 32, .bin .mulhu .x1 .x3 .x27, 4),
   (pc + 36, .bin .add .x14 .x14 .x15, 2), (pc + 38, .bin .add .x7 .x7 .x14, 2),
   (pc + 40, .bin .sltu .x15 .x7 .x14, 4), (pc + 44, .bin .mul .x26 .x4 .x27, 4)]

private noncomputable def p1J0COps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc + 48, .bin .mulhu .x5 .x4 .x27, 4), (pc + 52, .bin .add .x1 .x1 .x15, 2),
   (pc + 54, .bin .add .x26 .x26 .x1, 2), (pc + 56, .bin .sltu .x15 .x26 .x1, 4),
   (pc + 60, .bin .add .x5 .x5 .x15, 2), (pc + 62, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def p1DoneStoreOps (d : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(d, .sw .x5 .x2 32, 2), (d + 2, .sw .x6 .x2 36, 2), (d + 4, .sw .x7 .x2 40, 2),
   (d + 6, .sw .x26 .x2 44, 2), (d + 8, .imm .addi .x12 .x12 (-16), 2), (d + 10, .lw .x11 .x2 56,
     2)]

private noncomputable def p2LoadAOps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x8 .x11 16, 2), (pc + 2, .lw .x9 .x11 20, 2),
   (pc + 4, .lw .x3 .x11 24, 4), (pc + 8, .lw .x4 .x11 28, 4)]

private noncomputable def p2ZeroOps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .imm .addi .x5 .x0 0, 2), (pc + 2, .imm .addi .x6 .x0 0, 2),
   (pc + 4, .imm .addi .x7 .x0 0, 2), (pc + 6, .imm .addi .x26 .x0 0, 2),
   (pc + 8, .imm .addi .x10 .x0 2, 2), (pc + 10, .imm .addi .x11 .x2 16, 2)]

private noncomputable def mulProSaveOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b, .imm .addi .x2 .x2 (-64), 2), (b + 2, .sw .x1 .x2 48, 2),
   (b + 4, .sw .x10 .x2 52, 2), (b + 6, .sw .x11 .x2 56, 2)]

private noncomputable def mulLoadA0Ops (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x8 .x11 0, 2), (pc + 2, .lw .x9 .x11 4, 2),
   (pc + 4, .lw .x3 .x11 8, 4), (pc + 8, .lw .x4 .x11 12, 4)]

set_option maxRecDepth 2000 in
private theorem mulShared_dec (cid : CoreId) :
    let b := feMulBase cid
    let j0 := p1J0Base cid
    let d := p1DoneBase cid
    decodeSLBlock4 cid (b - 2) 1 = some [(b - 2, .bin .add .x12 .x0 .x11, 2)] ∧
    decodeSLBlock4 cid b 4 = some (mulProSaveOps b) ∧
    decodeSLBlock4 cid j0 8 = some (p1J0AOps j0) ∧
    decodeSLBlock4 cid (j0 + 28) 6 = some (p1J0BOps j0) ∧
    decodeSLBlock4 cid (j0 + 48) 6 = some (p1J0COps j0) ∧
    decodeSLBlock4 cid d 6 = some (p1DoneStoreOps d) ∧
    decodeSLBlock4 cid (p2Loop8Base cid - 12) 6 = some (p2ZeroOps (p2Loop8Base cid - 12)) := by
  rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 2000 in
private theorem mulC2Extra_dec :
    decodeSLBlock4 2 0x258 4 = some (mulLoadA0Ops 0x258) ∧
    decodeSLBlock4 2 0x2a4 1 = some [(0x2a4, .imm .addi .x10 .x0 2, 4)] ∧
    decodeSLBlock4 2 0x440 4 = some (p2LoadAOps 0x440) :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 4000 in
private theorem mulFifoExtra_dec (cid : CoreId) (hne : cid ≠ 2) :
    let b := feMulBase cid
    let d := p1DoneBase cid
    let fid := mulAFifoId cid
    let p2 := b + 1148
    let evImm : Int64 := if cid = 0 then 16 else if cid = 1 then 32 else 8
    let evSz : Nat := if cid = 1 then 4 else 2
    let p2Back : Int64 := if cid = 1 then (-650) else (-648)
    decodeSLBlock4 cid (b - 16) 1 = some [(b - 16, .imm .addi .x11 .x0 0, 2)] ∧
    checkJal4At cid (b - 14) .x0 14 2 = true ∧
    decodeSLBlock4 cid (b - 12) 4 = some
      [(b - 12, .fifoPop .x8 fid, 2), (b - 10, .fifoPop .x9 fid, 2),
       (b - 8, .fifoPop .x3 fid, 2), (b - 6, .fifoPop .x4 fid, 2)] ∧
    checkJal4At cid (b - 4) .x0 28 2 = true ∧
    decodeSLBlock4 cid (b + 8) 1 = some [(b + 8, .imm .addi .x10 .x0 2, 2)] ∧
    checkBranch4At cid (b + 10) 0 .x11 .x0 (-22) 2 = true ∧
    decodeSLBlock4 cid (b + 12) 4 = some (mulLoadA0Ops (b + 12)) ∧
    checkBranch4At cid (d + 12) 0 .x11 .x0 652 4 = true ∧
    decodeSLBlock4 cid (d + 16) 4 = some (p2LoadAOps (d + 16)) ∧
    decodeSLBlock4 cid p2 6 = some
      [(p2, .fifoPop .x8 fid, 2), (p2 + 2, .fifoPop .x9 fid, 2),
       (p2 + 4, .fifoPop .x3 fid, 2), (p2 + 6, .fifoPop .x4 fid, 2),
       (p2 + 8, .imm .addi .x5 .x0 evImm, evSz), (p2 + 8 + evSz, .evSet .x5, 2)] ∧
    checkJal4At cid (p2 + 10 + evSz) .x0 p2Back 2 = true := by
  rcases fin4_cases'' cid with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd rfl hne
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Algebraic identity: peeled `j = 0` equals `bv32Win4Step a0 a1 a2 a3 b0 0 0 0 0 0`. -/
private theorem p1J0_eq_win4Step (a0 a1 a2 a3 b0 : BitVec 32) :
    let out := a0 * b0
    let c0 := bv32Mulhu a0 b0
    let u0 := a1 * b0 + c0
    let k0 : BitVec 32 := if u0.ult c0 then 1#32 else 0#32
    let c1 := bv32Mulhu a1 b0 + k0
    let u1 := a2 * b0 + c1
    let k1 : BitVec 32 := if u1.ult c1 then 1#32 else 0#32
    let c2 := bv32Mulhu a2 b0 + k1
    let u2 := a3 * b0 + c2
    let k2 : BitVec 32 := if u2.ult c2 then 1#32 else 0#32
    let u3 := bv32Mulhu a3 b0 + k2
    (out, u0, u1, u2, u3) = bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32 := by
  have hz : ∀ x y : BitVec 32, bv32WmacPP x y 0#32 0#32 = (x * y, bv32Mulhu x y) := fun x y => by
    unfold bv32WmacPP
    simp only [BitVec.add_zero, BitVec.zero_add, show (x * y).ult 0#32 = false from by
      simp [BitVec.ult], show (x * y).ult (x * y) = false from by simp [BitVec.ult],
      Bool.false_eq_true, ↓reduceIte]
  have hz2 : ∀ x y cin : BitVec 32,
      bv32WmacPP x y 0#32 cin =
        (x * y + cin, bv32Mulhu x y + (if (x * y + cin).ult cin then 1#32 else 0#32)) :=
          fun x y cin => by
    unfold bv32WmacPP
    simp only [BitVec.zero_add, show (x * y + cin).ult (x * y + cin) = false from by
      simp [BitVec.ult], Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
  unfold bv32Win4Step
  dsimp only
  rw [hz, hz2, hz2, hz2]

private theorem p1J0_exec (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (p1J0Base cid))
    (ha0 : cid ≠ 2 → c0.regs.X10 = 2#32)
    (hsp : isCoreStackAddr cid c0.regs.X2) (hb0 : isLocalWordAddr c0.regs.X12) :
    let j0 := p1J0Base cid
    let b0 := im0.readWord (c0.regs.X12.extractLsb' 2 10)
    let st := bv32Win4Step c0.regs.X8 c0.regs.X9 c0.regs.X3 c0.regs.X4 b0 0#32 0#32 0#32 0#32 0#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (purePcs ((p1J0Offsets ++ if cid = 2 then [64] else []).map
          fun o => BitVec.ofNat 32 (j0 + o)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord (c0.regs.X2.extractLsb' 2 10) st.1 ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (p1Loop7Base cid) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X4 = c0.regs.X4 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = 2#32 ∧
      c1.regs.X11 = c0.regs.X2 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X6 = st.2.1 ∧ c1.regs.X7 = st.2.2.1 ∧
      c1.gpioMask = st.2.2.2.1 ∧ c1.regs.X5 = st.2.2.2.2 := by
  rcases c0 with ⟨pc', ⟨x1, sp, a2, a3, x5, x6, x7, a0, a1, x10, x11, bPtr, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ha0 hsp hb0 ⊢
  subst tr; subst pw; subst pc'
  have hdec := mulShared_dec cid
  let j0 := p1J0Base cid
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h2_64 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have hA := coreIoExec_of_slBlock4 cid 8 j0 (p1J0AOps j0)
    ⟨BitVec.ofNat 32 j0, ⟨x1, sp, a2, a3, x5, x6, x7, a0, a1, x10, x11, bPtr, x13, x14, x15⟩,
     gm, em, false, none⟩ im0 [] hdec.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, p1J0AOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      simp only [h0_64, BitVec.add_zero]
      exact ⟨hb0, trivial, trivial, trivial, trivial, trivial, hsp, trivial, trivial⟩)
  dsimp only [evalSLBlock4, p1J0AOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hA
  rcases hA with ⟨hexA, hld1, _, _, _⟩
  have hpc28 : BitVec.ofNat 32 j0 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (j0 + 28) := by rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> decide
  simp only [hpc28, h0_64, BitVec.add_zero, rvMulhu_eq_bv32Mulhu'] at hexA hld1
  let b0 := im0.readWord (bPtr.extractLsb' 2 10)
  let out := a0 * b0
  let c0' := bv32Mulhu a0 b0
  let u0 := a1 * b0 + c0'
  let k0 : BitVec 32 := if u0.ult c0' then 1#32 else 0#32
  let im1 := im0.writeWord (sp.extractLsb' 2 10) out
  let cA : BioCoreState :=
    ⟨BitVec.ofNat 32 (j0 + 28), ⟨c0', sp, a2, a3, x5, u0, x7, a0, a1, x10, x11, bPtr, out,
      bv32Mulhu a1 b0, k0⟩, gm, b0, false, none⟩
  have hB := coreIoExec_of_slBlock4 cid 6 (j0 + 28) (p1J0BOps j0) cA im1 [] hdec.2.2.2.1 hld1
    rfl rfl rfl (by dsimp only [SLBlock4Pre, p1J0BOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, p1J0BOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, _, _, _, _⟩
  have hpc48 : BitVec.ofNat 32 (j0 + 28) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (j0 + 48) := by rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> decide
  simp only [hpc48, rvMulhu_eq_bv32Mulhu'] at hexB
  let c1' := bv32Mulhu a1 b0 + k0
  let u1 := a2 * b0 + c1'
  let k1 : BitVec 32 := if u1.ult c1' then 1#32 else 0#32
  let cB : BioCoreState :=
    ⟨BitVec.ofNat 32 (j0 + 48), ⟨bv32Mulhu a2 b0, sp, a2, a3, x5, u0, u1, a0, a1, x10, x11, bPtr,
      out, c1', k1⟩, a3 * b0, b0, false, none⟩
  have hC := coreIoExec_of_slBlock4 cid 6 (j0 + 48) (p1J0COps j0) cB im1 [] hdec.2.2.2.2.1 hld1
    rfl rfl rfl (by dsimp only [SLBlock4Pre, p1J0COps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, p1J0COps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cB] at hC
  rcases hC with ⟨hexC, _, _, _, _⟩
  have hpc64 : BitVec.ofNat 32 (j0 + 48) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (j0 + 64) := by rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> decide
  simp only [hpc64, BitVec.zero_add, rvMulhu_eq_bv32Mulhu'] at hexC
  let c2' := bv32Mulhu a2 b0 + k1
  let u2 := a3 * b0 + c2'
  let k2 : BitVec 32 := if u2.ult c2' then 1#32 else 0#32
  let u3 := bv32Mulhu a3 b0 + k2
  let cC : BioCoreState :=
    ⟨BitVec.ofNat 32 (j0 + 64), ⟨c2', sp, a2, a3, u3, u0, u1, a0, a1, x10, sp, bPtr, out, c1', k2⟩,
     u2, b0, false, none⟩
  have hstEq := p1J0_eq_win4Step a0 a1 a2 a3 b0
  have h01 : out = (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).1 :=
    congrArg Prod.fst hstEq
  have h02 : u0 = (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).2.1 :=
    congrArg (fun x => x.2.1) hstEq
  have h03 : u1 = (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).2.2.1 :=
    congrArg (fun x => x.2.2.1) hstEq
  have h04 : u2 = (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).2.2.2.1 :=
    congrArg (fun x => x.2.2.2.1) hstEq
  have h05 : u3 = (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).2.2.2.2 :=
    congrArg (fun x => x.2.2.2.2) hstEq
  have htrBase : [(BitVec.ofNat 32 j0, BioIoOp.pure), (BitVec.ofNat 32 (j0 + 4), .pure),
      (BitVec.ofNat 32 (j0 + 8), .pure), (BitVec.ofNat 32 (j0 + 12), .pure),
      (BitVec.ofNat 32 (j0 + 16), .pure), (BitVec.ofNat 32 (j0 + 20), .pure),
      (BitVec.ofNat 32 (j0 + 22), .pure), (BitVec.ofNat 32 (j0 + 24), .pure)] ++
    [(BitVec.ofNat 32 (j0 + 28), .pure), (BitVec.ofNat 32 (j0 + 32), .pure),
      (BitVec.ofNat 32 (j0 + 36), .pure), (BitVec.ofNat 32 (j0 + 38), .pure),
      (BitVec.ofNat 32 (j0 + 40), .pure), (BitVec.ofNat 32 (j0 + 44), .pure)] ++
    [(BitVec.ofNat 32 (j0 + 48), .pure), (BitVec.ofNat 32 (j0 + 52), .pure),
      (BitVec.ofNat 32 (j0 + 54), .pure), (BitVec.ofNat 32 (j0 + 56), .pure),
      (BitVec.ofNat 32 (j0 + 60), .pure), (BitVec.ofNat 32 (j0 + 62), .pure)] =
    purePcs (p1J0Offsets.map fun o => BitVec.ofNat 32 (j0 + o)) := by
    simp only [p1J0Offsets, purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      Nat.add_zero]
  have hABC := (hexA.trans hexB).trans hexC
  rw [htrBase] at hABC
  by_cases h2 : cid = 2
  · subst h2
    have hD := coreIoExec_of_slBlock4 2 1 0x2a4 [(0x2a4, .imm .addi .x10 .x0 2, 4)] cC im1 []
      mulC2Extra_dec.2.1 hld1 rfl rfl rfl (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
    dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
      cC] at hD
    rcases hD with ⟨hexD, _, _, _, _⟩
    simp only [h2_64, BitVec.zero_add] at hexD
    have hFull := hABC.trans hexD
    have htr2 : purePcs (p1J0Offsets.map fun o => BitVec.ofNat 32 (p1J0Base 2 + o)) ++
        [(0x2a4#32, BioIoOp.pure)] =
        purePcs ((p1J0Offsets ++ [64]).map fun o => BitVec.ofNat 32 (p1J0Base 2 + o)) := rfl
    rw [htr2] at hFull
    exact ⟨_, im1, by simpa using hFull,
      congrArg (fun v => im0.writeWord (sp.extractLsb' 2 10) v) h01,
      hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h02, h03, h04, h05⟩
  · have hpcL : BitVec.ofNat 32 (j0 + 64) = BitVec.ofNat 32 (p1Loop7Base cid) := by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h2 | decide
    exact ⟨cC, im1, by simpa [h2] using hABC,
      congrArg (fun v => im0.writeWord (sp.extractLsb' 2 10) v) h01,
      hld1, rfl, rfl, hpcL, rfl, rfl, rfl, rfl, rfl, ha0 h2, rfl, rfl, h02, h03, h04, h05⟩

private theorem p1DoneStore_exec (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (p1DoneBase cid))
    (hspLo : coreStackBase cid ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 64 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0) :
    let d := p1DoneBase cid
    let sp := c0.regs.X2
    let im1 := (((im0.writeWord ((sp + 32#32).extractLsb' 2 10) c0.regs.X5).writeWord
      ((sp + 36#32).extractLsb' 2 10) c0.regs.X6).writeWord
      ((sp + 40#32).extractLsb' 2 10) c0.regs.X7).writeWord
      ((sp + 44#32).extractLsb' 2 10) c0.gpioMask
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (d + o)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (d + 12) ∧ c1.regs.X2 = sp ∧
      c1.regs.X11 = im0.readWord ((sp + 56#32).extractLsb' 2 10) ∧
      c1.regs.X12 = c0.regs.X12 + 0xfffffff0#32 := by
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, w0, w1, w2, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    w3, em, tr, pw⟩
  dsimp only at hnt hnp hpc hspLo hspHi hspAl ⊢
  subst tr; subst pw; subst pc'
  have hdec := mulShared_dec cid
  let d := p1DoneBase cid
  have h32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h36 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  have h40 : (40 : Int64).toBitVec.setWidth 32 = 40#32 := by decide
  have h44 : (44 : Int64).toBitVec.setWidth 32 = 44#32 := by decide
  have h56 : (56 : Int64).toBitVec.setWidth 32 = 56#32 := by decide
  have hm16 : (-16 : Int64).toBitVec.setWidth 32 = 0xfffffff0#32 := by decide
  have hB := coreIoExec_of_slBlock4 cid 6 d (p1DoneStoreOps d)
    ⟨BitVec.ofNat 32 d, ⟨x1, sp, x3, x4, w0, w1, w2, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     w3, em, false, none⟩ im0 [] hdec.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, p1DoneStoreOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h32, h36, h40, h44, h56]
      exact ⟨isCoreStackAddr_add hspLo (by omega) hspAl (by decide),
        isCoreStackAddr_add hspLo (by omega) hspAl (by decide),
        isCoreStackAddr_add hspLo (by omega) hspAl (by decide),
        isCoreStackAddr_add hspLo (by omega) hspAl (by decide),
        trivial, isLocalWordAddr_add (by omega) hspAl (by decide), trivial⟩)
  dsimp only [evalSLBlock4, p1DoneStoreOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB
  rcases hB with ⟨hex, hld1, _, _, _⟩
  have hpc12 : BitVec.ofNat 32 d + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (d + 12) := by rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> decide
  have hne : ∀ i : Nat, i < 4 →
      (sp + BitVec.ofNat 32 (4 * (8 + i))).extractLsb' 2 10 ≠ (sp + 56#32).extractLsb' 2 10 :=
    fun i hi => writeWord_idx_ne (i := 8 + i) (j := 14) (by omega) hspAl (by omega) hspAl (by omega)
  have hr56 : ((((im0.writeWord ((sp + 32#32).extractLsb' 2 10) w0).writeWord
      ((sp + 36#32).extractLsb' 2 10) w1).writeWord
      ((sp + 40#32).extractLsb' 2 10) w2).writeWord
      ((sp + 44#32).extractLsb' 2 10) w3).readWord ((sp + 56#32).extractLsb' 2 10) =
      im0.readWord ((sp + 56#32).extractLsb' 2 10) := by
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hne 3 (by decide)).symm, beq_false_of_ne (hne 2 (by decide)).symm,
      beq_false_of_ne (hne 1 (by decide)).symm, beq_false_of_ne (hne 0 (by decide)).symm,
      Bool.false_eq_true, ↓reduceIte]
  simp only [hpc12, h32, h36, h40, h44, h56, hm16, hr56] at hex hld1
  have htr : [(BitVec.ofNat 32 d, BioIoOp.pure), (BitVec.ofNat 32 (d + 2), .pure),
      (BitVec.ofNat 32 (d + 4), .pure), (BitVec.ofNat 32 (d + 6), .pure),
      (BitVec.ofNat 32 (d + 8), .pure), (BitVec.ofNat 32 (d + 10), .pure)] =
      purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (d + o)) := by
    simp only [purePcs, List.map_cons, List.map_nil, Nat.add_zero]
  rw [htr] at hex
  exact ⟨_, hex, hld1, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem p2Zero_exec (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (p2Loop8Base cid - 12)) :
    let z := p2Loop8Base cid - 12
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (z + o)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (p2Loop8Base cid) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X4 = c0.regs.X4 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = 2#32 ∧
      c1.regs.X11 = c0.regs.X2 + 16#32 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X5 = 0#32 ∧ c1.regs.X6 = 0#32 ∧ c1.regs.X7 = 0#32 ∧ c1.gpioMask = 0#32 := by
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr; subst pw; subst pc'
  have hdec := mulShared_dec cid
  let z := p2Loop8Base cid - 12
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h2 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hB := coreIoExec_of_slBlock4 cid 6 z (p2ZeroOps z)
    ⟨BitVec.ofNat 32 z, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩ im0 [] hdec.2.2.2.2.2.2 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, p2ZeroOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, p2ZeroOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB
  rcases hB with ⟨hex, _, _, _, _⟩
  have hpcE : BitVec.ofNat 32 z + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (p2Loop8Base cid) := by
    rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> decide
  simp only [hpcE, h0, h2, h16, BitVec.zero_add] at hex
  have htr : [(BitVec.ofNat 32 z, BioIoOp.pure), (BitVec.ofNat 32 (z + 2), .pure),
      (BitVec.ofNat 32 (z + 4), .pure), (BitVec.ofNat 32 (z + 6), .pure),
      (BitVec.ofNat 32 (z + 8), .pure), (BitVec.ofNat 32 (z + 10), .pure)] =
      purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (z + o)) := by
    simp only [purePcs, List.map_cons, List.map_nil, Nat.add_zero]
  rw [htr] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem p2LoadA_exec (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (p1DoneBase cid + 12))
    (haPtr : c0.regs.X11 ≠ 0#32)
    (haHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (haAl : c0.regs.X11.toNat % 4 = 0) :
    let d := p1DoneBase cid
    let aP := c0.regs.X11
    let tr := if cid = 2 then
        purePcs ([12, 14, 16, 20].map fun o => BitVec.ofNat 32 (d + o))
      else
        purePcs ([12, 16, 18, 20, 24].map fun o => BitVec.ofNat 32 (d + o))
    ∃ c1 : BioCoreState,
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (p2Loop8Base cid - 12) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X8 = im0.readWord ((aP + 16#32).extractLsb' 2 10) ∧
      c1.regs.X9 = im0.readWord ((aP + 20#32).extractLsb' 2 10) ∧
      c1.regs.X3 = im0.readWord ((aP + 24#32).extractLsb' 2 10) ∧
      c1.regs.X4 = im0.readWord ((aP + 28#32).extractLsb' 2 10) := by
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, aP, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc haPtr haHi haAl ⊢
  subst tr; subst pw; subst pc'
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have h20 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
  have h24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  by_cases h2 : cid = 2
  · subst h2
    have hL := coreIoExec_of_slBlock4 2 4 0x440 (p2LoadAOps 0x440)
      ⟨0x440#32, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, aP, x12, x13, x14, x15⟩,
       gm, em, false, none⟩ im0 [] mulC2Extra_dec.2.2 hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, p2LoadAOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h16, h20, h24, h28]
        exact ⟨isLocalWordAddr_add (by omega) haAl (by decide),
          isLocalWordAddr_add (by omega) haAl (by decide),
          isLocalWordAddr_add (by omega) haAl (by decide),
          isLocalWordAddr_add (by omega) haAl (by decide), trivial⟩)
    dsimp only [evalSLBlock4, p2LoadAOps, execMini4, getSReg, setSReg, BioRegs.get,
      BioRegs.set] at hL
    rcases hL with ⟨hex, _, _, _, _⟩
    simp only [h16, h20, h24, h28,
      show (0x440#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 = 0x44c#32 from by decide] at hex
    exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hdec := mulFifoExtra_dec cid h2
    let d := p1DoneBase cid
    let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 (d + 12), ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, aP, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt cid (d + 12) 0 .x11 .x0 652 4
      (BitVec.ofNat 32 (feMulBase cid + 1148)) (BitVec.ofNat 32 (d + 16)) c0' im0
      hdec.2.2.2.2.2.2.2.1
      (by
        rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h2 | decide)
      (by
        rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h2 | decide)
      hload rfl rfl rfl
    have hne0 : (getSReg c0' .x11 == getSReg c0' .x0) = false := beq_false_of_ne haPtr
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hBr
    let c1' : BioCoreState := { c0' with pc := BitVec.ofNat 32 (d + 16) }
    have hL := coreIoExec_of_slBlock4 cid 4 (d + 16) (p2LoadAOps (d + 16)) c1' im0 []
      hdec.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, p2LoadAOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c1', c0']
        rw [h16, h20, h24, h28]
        exact ⟨isLocalWordAddr_add (by omega) haAl (by decide),
          isLocalWordAddr_add (by omega) haAl (by decide),
          isLocalWordAddr_add (by omega) haAl (by decide),
          isLocalWordAddr_add (by omega) haAl (by decide), trivial⟩)
    dsimp only [evalSLBlock4, p2LoadAOps, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set,
      c1', c0'] at hL
    rcases hL with ⟨hexL, _, _, _, _⟩
    have hpcE : BitVec.ofNat 32 (d + 16) + 2#32 + 2#32 + 4#32 + 4#32 =
        BitVec.ofNat 32 (p2Loop8Base cid - 12) := by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h2 | decide
    simp only [hpcE, h16, h20, h24, h28] at hexL
    have hcomp := hBr.trans hexL
    have htr : [(BitVec.ofNat 32 (d + 12), BioIoOp.pure)] ++
        [(BitVec.ofNat 32 (d + 16), .pure), (BitVec.ofNat 32 (d + 16 + 2), .pure),
         (BitVec.ofNat 32 (d + 16 + 4), .pure), (BitVec.ofNat 32 (d + 16 + 8), .pure)] =
        purePcs ([12, 16, 18, 20, 24].map fun o => BitVec.ofNat 32 (d + o)) := by
      simp only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Nat.add_assoc]
    rw [htr] at hcomp
    exact ⟨_, by simpa [h2] using hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem p2PopA_exec (cid : CoreId) (hne : cid ≠ 2) (c0 : BioCoreState) (im0 : Imem)
    (a4 a5 a6 a7 : BitVec 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (p1DoneBase cid + 12)) (ha0 : c0.regs.X11 = 0#32) :
    let d := p1DoneBase cid
    let fid := mulAFifoId cid
    let ev := mulAFifoEv cid
    let p2 := feMulBase cid + 1148
    let evSz := if cid = 1 then 4 else 2
    ∃ c1 : BioCoreState,
      CoreIoExec cid
        ([(BitVec.ofNat 32 (d + 12), .pure),
          (BitVec.ofNat 32 p2, .fifoPop fid a4), (BitVec.ofNat 32 (p2 + 2), .fifoPop fid a5),
          (BitVec.ofNat 32 (p2 + 4), .fifoPop fid a6), (BitVec.ofNat 32 (p2 + 6), .fifoPop fid a7),
          (BitVec.ofNat 32 (p2 + 8), .pure), (BitVec.ofNat 32 (p2 + 8 + evSz), .evSet ev),
          (BitVec.ofNat 32 (p2 + 10 + evSz), .pure)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (p2Loop8Base cid - 12) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X8 = a4 ∧ c1.regs.X9 = a5 ∧ c1.regs.X3 = a6 ∧ c1.regs.X4 = a7 := by
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, aP, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ha0 ⊢
  subst tr; subst pw; subst pc'; subst aP
  have hdec := mulFifoExtra_dec cid hne
  let d := p1DoneBase cid
  let p2 := feMulBase cid + 1148
  let evSz : Nat := if cid = 1 then 4 else 2
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 (d + 12), ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, 0#32, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hBr := coreIoExec_branch4_tgt cid (d + 12) 0 .x11 .x0 652 4
    (BitVec.ofNat 32 p2) (BitVec.ofNat 32 (d + 16)) c0' im0 hdec.2.2.2.2.2.2.2.1
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    hload rfl rfl rfl
  simp only [getSReg, BioRegs.get, c0', beq_self_eq_true, ↓reduceIte] at hBr
  let c1' : BioCoreState := { c0' with pc := BitVec.ofNat 32 p2 }
  have hP := coreIoExec_of_slBlock4 cid 6 p2 _ c1' im0 [a4, a5, a6, a7] hdec.2.2.2.2.2.2.2.2.2.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, Mini4Pre, execMini4, List.tail_cons]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
        List.cons_ne_nil _ _, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    List.headD_cons, List.tail_cons, c1', c0'] at hP
  rcases hP with ⟨hexP, _, _, _, _⟩
  have hEvEq : (0#32 + (if cid = 0 then (16 : Int64) else if cid =
    1 then 32 else 8).toBitVec.setWidth 32).extractLsb' 0 24 =
      mulAFifoEv cid := by
    rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
  have hpcJ : BitVec.ofNat 32 p2 + 2#32 + 2#32 + 2#32 + 2#32 +
      BitVec.ofNat 32 (if cid = 1 then 4 else 2) + 2#32 =
      BitVec.ofNat 32 (p2 + 10 + evSz) := by
    dsimp only [evSz, p2]
    rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
  simp only [hEvEq, hpcJ] at hexP
  let c2' : BioCoreState :=
    ⟨BitVec.ofNat 32 (p2 + 10 + evSz), ⟨x1, sp, a6, a7,
      0#32 + (if cid = 0 then (16 : Int64) else if cid = 1 then 32 else 8).toBitVec.setWidth 32,
      x6, x7, a4, a5, x10, 0#32, x12, x13, x14, x15⟩, gm, em, false, none⟩
  have hJ := coreIoExec_jal4_tgt cid (p2 + 10 + evSz) .x0 (if cid = 1 then (-650) else (-648)) 2
    (BitVec.ofNat 32 (p2 + 12 + evSz)) (BitVec.ofNat 32 (p2Loop8Base cid - 12)) c2' im0
    hdec.2.2.2.2.2.2.2.2.2.2
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    hload rfl rfl rfl
  dsimp only [setSReg, c2'] at hJ
  have hcomp := hBr.trans (hexP.trans hJ)
  exact ⟨_, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shared body from `.Lmul_p1_go` (`p1J0Base cid`) through `ret` for BOTH memory and FIFO `a`. -/
private theorem feMulBody_exec (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) (b : List (BitVec 32))
    (retAddr outPtr aPtr : BitVec 32) (midTr : List (BitVec 32 × BioIoOp))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (p1J0Base cid))
    (ha0 : cid ≠ 2 → c0.regs.X10 = 2#32)
    (ha03 : c0.regs.X8 = a0 ∧ c0.regs.X9 = a1 ∧ c0.regs.X3 = a2 ∧ c0.regs.X4 = a3)
    (hspLo : coreStackBase cid ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 64 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hbDisj : c0.regs.X2.toNat + 64 ≤ c0.regs.X12.toNat ∨ c0.regs.X12.toNat + 32 ≤ c0.regs.X2.toNat)
    (hOutLo : coreStackBase cid ≤ outPtr.toNat) (hOutHi : outPtr.toNat + 32 ≤ 0x1000)
    (hOutAl : outPtr.toNat % 4 = 0)
    (hOutDisj : c0.regs.X2.toNat + 64 ≤ outPtr.toNat ∨ outPtr.toNat + 32 ≤ c0.regs.X2.toNat)
    (hRet : im0.readWord ((c0.regs.X2 + 48#32).extractLsb' 2 10) = retAddr)
    (hOut : im0.readWord ((c0.regs.X2 + 52#32).extractLsb' 2 10) = outPtr)
    (hAp : im0.readWord ((c0.regs.X2 + 56#32).extractLsb' 2 10) = aPtr)
    (hB : readWords im0 c0.regs.X12 8 = b)
    (hLoadA47 : ∀ cM imM, coreImemLoaded cid imM → cM.trapped = false → cM.pendingWb = none →
      cM.pc = BitVec.ofNat 32 (p1DoneBase cid + 12) → cM.regs.X2 = c0.regs.X2 →
      cM.regs.X11 = aPtr → cM.regs.X12 = c0.regs.X12 →
      imemAgreeOutside im0 imM (c0.regs.X2.toNat / 4) (c0.regs.X2.toNat / 4 + 12) →
      ∃ cL : BioCoreState,
        CoreIoExec cid midTr (fun c im => c = cM ∧ im = imM) (fun c im => c = cL ∧ im = imM) ∧
        cL.trapped = false ∧ cL.pendingWb = none ∧ cL.pc = BitVec.ofNat 32 (p2Loop8Base cid - 12) ∧
        cL.regs.X2 = c0.regs.X2 ∧ cL.regs.X12 = c0.regs.X12 ∧
        cL.regs.X8 = a4 ∧ cL.regs.X9 = a5 ∧ cL.regs.X3 = a6 ∧ cL.regs.X4 = a7) :
    let j0 := p1J0Base cid
    let d := p1DoneBase cid
    let j0Tr := purePcs ((p1J0Offsets ++ if cid = 2 then [64] else []).map
      fun o => BitVec.ofNat 32 (j0 + o))
    let doneTr := purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (d + o)) ++
      midTr ++ purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (p2Loop8Base cid - 12 + o))
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec cid (j0Tr ++ p1Loop7Tr (p1Loop7Base cid) ++ doneTr ++
          p2Loop8Tr (p2Loop8Base cid) ++ red512Tr cid)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF outPtr 8 = reduce512_8 (win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] b) ∧
      imemAgreeOutside im0 imF (min (c0.regs.X2.toNat / 4) (outPtr.toNat / 4))
        (max (c0.regs.X2.toNat / 4 + 16) (outPtr.toNat / 4 + 8)) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < c0.regs.X2.toNat / 4 ∨ c0.regs.X2.toNat / 4 + 16 ≤ idx.toNat) →
        (idx.toNat < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ idx.toNat) →
        imF.readWord idx = im0.readWord idx) ∧
      coreImemLoaded cid imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = retAddr &&& ~~~1#32 ∧ cF.regs.X1 = retAddr ∧ cF.regs.X2 = c0.regs.X2 + 64#32 ∧
      cF.regs.X10 = outPtr := by
  have hbLen : b.length = 8 := by rw [← hB, readWords_length]
  rcases b with _ | ⟨b0, bRest⟩; · cases hbLen
  have hsp := c0.regs.X2
  -- 1. Peeled j = 0
  have hJ0 := p1J0_exec cid c0 im0 hload hnt hnp hpc ha0
    (by
      simpa [BitVec.add_zero] using isCoreStackAddr_add (p := c0.regs.X2) (k := 0) hspLo (by
        omega) hspAl (by decide))
    (by
      simpa [BitVec.add_zero] using isLocalWordAddr_add (p := c0.regs.X12) (k :=
        0) (by omega) hbAl (by decide))
  rcases hJ0 with ⟨c1, im1, heJ0, him1, hld1, hnt1, hnp1, hpc1, h1sp, h1x3, h1x4, h1x8, h1x9,
    h1x10, h1x11, h1x12, h1x6, h1x7, h1gm, h1x5⟩
  have hb0Eq : im0.readWord (c0.regs.X12.extractLsb' 2 10) = b0 := by
    simp only [readWords, List.cons.injEq] at hB; exact hB.1
  rw [ha03.1, ha03.2.1, ha03.2.2.1, ha03.2.2.2, hb0Eq] at him1 h1x6 h1x7 h1gm h1x5
  have hag01 : imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4) (c0.regs.X2.toNat / 4 + 1) := by
    rw [him1]
    have hi0 : (c0.regs.X2.extractLsb' 2 10).toNat = c0.regs.X2.toNat / 4 := by
      simpa [BitVec.add_zero] using bv32_idx_add_k c0.regs.X2 0 (by omega) hspAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  -- 2. Pass 1 loop (j = 1..7)
  have hB1 : readWords im1 c1.regs.X12 8 = b0 :: bRest := by
    rw [h1x12, readWords_eq_of_agreeOutside hag01 hbHi hbAl (by rcases hbDisj with h | h <;> omega)]
    exact hB
  have hP1 := p1Loop7_exec_all cid c1 im1 hld1 hnt1 hnp1 hpc1 h1x10
    (h1x12 ▸ hbHi) (h1x12 ▸ hbAl) (h1x11 ▸ hspLo) (h1x11 ▸ by omega) (h1x11 ▸ hspAl)
    (h1x11 ▸ h1x12 ▸ by rcases hbDisj with h | h; exact .inl (by omega); exact .inr (by omega))
  rcases hP1 with ⟨c2, im2, heP1, hld2, hag12, hrP1, hnt2, hnp2, hpc2, h2sp, _, h2x12, _, h2w⟩
  simp only [hB1, List.drop_succ_cons, List.drop_zero, h1x8, h1x9, h1x3, h1x4, ha03.1, ha03.2.1,
    ha03.2.2.1, ha03.2.2.2, h1x6, h1x7, h1gm, h1x5, h1x11] at hrP1 h2w
  have hag02 : imemAgreeOutside im0 im2 (c0.regs.X2.toNat / 4) (c0.regs.X2.toNat / 4 + 8) :=
    (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
      (imemAgreeOutside_mono (h1x11 ▸ hag12) (by omega) (Nat.le_refl _))
  -- 3. Store p1[8..11] + restore bPtr + load aPtr
  have hD := p1DoneStore_exec cid c2 im2 hld2 hnt2 hnp2 hpc2 (h2sp ▸ h1sp ▸ hspLo)
    (h2sp ▸ h1sp ▸ hspHi) (h2sp ▸ h1sp ▸ hspAl)
  rcases hD with ⟨c3, heD, hld3, hnt3, hnp3, hpc3, h3sp, h3x11, h3x12⟩
  let im3 := (((im2.writeWord ((c2.regs.X2 + 32#32).extractLsb' 2 10) c2.regs.X5).writeWord
    ((c2.regs.X2 + 36#32).extractLsb' 2 10) c2.regs.X6).writeWord
    ((c2.regs.X2 + 40#32).extractLsb' 2 10) c2.regs.X7).writeWord
    ((c2.regs.X2 + 44#32).extractLsb' 2 10) c2.gpioMask
  have h2spEq : c2.regs.X2 = c0.regs.X2 := h2sp.trans h1sp
  have h3spEq : c3.regs.X2 = c0.regs.X2 := h3sp.trans h2spEq
  have h3x12Eq : c3.regs.X12 = c0.regs.X12 := by
    rw [h3x12, h2x12, h1x12, BitVec.add_assoc,
      show (16#32 : BitVec 32) + 0xfffffff0#32 = 0#32 from by decide, BitVec.add_zero]
  have h3x11Eq : c3.regs.X11 = aPtr := by
    rw [h3x11, h2spEq, hag02 _ (.inr (by
      rw [bv32_idx_add_k c0.regs.X2 14 (by omega) hspAl]; omega))]
    exact hAp
  have hag23 : imemAgreeOutside im2 im3 (c0.regs.X2.toNat / 4 + 8) (c0.regs.X2.toNat / 4 + 12) := by
    intro idx hidx
    have hne : ∀ k < 4, idx ≠ (c0.regs.X2 + BitVec.ofNat 32 (4 * (8 + k))).extractLsb' 2 10 :=
      fun k hk heq => by
        have ht := congrArg BitVec.toNat heq
        rw [bv32_idx_add_k c0.regs.X2 (8 + k) (by omega) hspAl] at ht
        omega
    simp only [im3, h2spEq, readWord_writeWord_ite,
      beq_false_of_ne (hne 3 (by decide)), beq_false_of_ne (hne 2 (by decide)),
      beq_false_of_ne (hne 1 (by decide)), beq_false_of_ne (hne 0 (by decide)),
      Bool.false_eq_true, ↓reduceIte]
  have hag03 : imemAgreeOutside im0 im3 (c0.regs.X2.toNat / 4) (c0.regs.X2.toNat / 4 + 12) :=
    (imemAgreeOutside_mono hag02 (Nat.le_refl _) (by omega)).trans
      (imemAgreeOutside_mono hag23 (by omega) (Nat.le_refl _))
  -- 4. Load/pop a[4..7] + zero accumulators
  have ⟨c4, heL, hnt4, hnp4, hpc4, h4sp, h4x12, h4x8, h4x9, h4x3, h4x4⟩ :=
    hLoadA47 c3 im3 hld3 hnt3 hnp3 hpc3 h3spEq h3x11Eq h3x12Eq hag03
  have ⟨c5, heZ, hnt5, hnp5, hpc5, h5sp, h5x3, h5x4, h5x8, h5x9, h5x10, h5x11, h5x12,
    h5x5, h5x6, h5x7, h5gm⟩ := p2Zero_exec cid c4 im3 hld3 hnt4 hnp4 hpc4
  -- 5. Pass 2 loop (j = 0..7)
  have h5x11Eq : c5.regs.X11 = c0.regs.X2 + 16#32 := by rw [h5x11, h4sp]
  have h5x12Eq : c5.regs.X12 = c0.regs.X12 := h5x12.trans h4x12
  have hsp16 : (c0.regs.X2 + 16#32).toNat = c0.regs.X2.toNat + 16 := bv32_add_k_toNat _ 16 (by
    omega)
  have hP2 := p2Loop8_exec_all cid c5 im3 hld3 hnt5 hnp5 hpc5 h5x10 ⟨h5x5, h5x6, h5x7, h5gm⟩
    (h5x12Eq ▸ hbHi) (h5x12Eq ▸ hbAl) (h5x11Eq ▸ by omega) (h5x11Eq ▸ by omega) (h5x11Eq ▸ by omega)
    (h5x11Eq ▸ h5x12Eq ▸ by rcases hbDisj with h | h; exact .inl (by omega); exact .inr (by omega))
  rcases hP2 with ⟨c6, im4, heP2, hld4, hag34, hrP2, hnt6, hnp6, hpc6, h6sp, _, _, _, h6w⟩
  have h6spEq : c6.regs.X2 = c0.regs.X2 := h6sp.trans (h5sp.trans h4sp)
  have hag34' : imemAgreeOutside im3 im4 (c0.regs.X2.toNat / 4 + 4) (c0.regs.X2.toNat / 4 + 12) :=
    by
    simpa only [h5x11Eq, hsp16,
      show (c0.regs.X2.toNat + 16) / 4 = c0.regs.X2.toNat / 4 + 4 by omega,
      show c0.regs.X2.toNat / 4 + 4 + 8 = c0.regs.X2.toNat / 4 + 12 by omega] using hag34
  have hag04 : imemAgreeOutside im0 im4 (c0.regs.X2.toNat / 4) (c0.regs.X2.toNat / 4 + 12) :=
    hag03.trans (imemAgreeOutside_mono hag34' (by omega) (Nat.le_refl _))
  -- 6. Connect sp[0..11] ++ [c6.X5, X6, X7, gm] = win4Mul16 [a0..a7] (b0 :: bRest)
  let p1 := bv32Win4Pass a0 a1 a2 a3 (b0 :: bRest) (List.replicate 8 0#32) 0#32 0#32 0#32 0#32
  have hp1Def : p1 = (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).1 ::
      bv32Win4Pass a0 a1 a2 a3 bRest (List.replicate 7 0#32)
        (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).2.1
        (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).2.2.1
        (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).2.2.2.1
        (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).2.2.2.2 := rfl
  have hrSp0_8 : readWords im2 c0.regs.X2 8 = p1.take 8 := by
    have h0 : im2.readWord (c0.regs.X2.extractLsb' 2 10) =
        (bv32Win4Step a0 a1 a2 a3 b0 0#32 0#32 0#32 0#32 0#32).1 := by
      rw [hag12 _ (.inl (by
        rw [h1x11]; have :=
          bv32_idx_add_k c0.regs.X2 0 (by omega) hspAl; rw [BitVec.add_zero] at this; omega)),
        him1, readWord_writeWord_ite]
      simp only [beq_self_eq_true, ↓reduceIte]
    simp only [readWords, h0]
    change _ :: readWords im2 (c0.regs.X2 + 4#32) 7 = _
    rw [hrP1, hp1Def, List.take_succ_cons]
  have hrSp3_8_12 : readWords im3 (c0.regs.X2 + 32#32) 4 = p1.drop 8 := by
    have hne4 : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j →
        ((c0.regs.X2 + BitVec.ofNat 32 (4 * (8 + i))).extractLsb' 2 10 ==
          (c0.regs.X2 + BitVec.ofNat 32 (4 * (8 + j))).extractLsb' 2 10) = false :=
            fun i j hi hj hij =>
      beq_false_of_ne (writeWord_idx_ne (i := 8 + i) (j :=
        8 + j) (by omega) hspAl (by omega) hspAl (by omega))
    have hw : readWords im3 (c0.regs.X2 + 32#32) 4 = [c2.regs.X5, c2.regs.X6, c2.regs.X7,
      c2.gpioMask] := by
      simp only [readWords, BitVec.add_assoc, show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
        show (36#32 : BitVec 32) + 4#32 = 40#32 from rfl, show (40#32 : BitVec 32) + 4#32 =
          44#32 from rfl,
        im3, h2spEq, readWord_writeWord_ite, beq_self_eq_true,
        hne4 0 3 (by decide) (by decide) (by decide), hne4 0 2 (by decide) (by decide) (by decide),
        hne4 0 1 (by decide) (by decide) (by decide), hne4 1 3 (by decide) (by decide) (by decide),
        hne4 1 2 (by decide) (by decide) (by decide), hne4 2 3 (by decide) (by decide) (by decide),
        Bool.false_eq_true, ↓reduceIte]
    rw [hw, h2w, hp1Def, List.drop_succ_cons]
  have hrSp3_4_12 : readWords im3 (c0.regs.X2 + 16#32) 8 = p1.drop 4 := by
    have hap := X25519_1Bio.readWords_append im3 (c0.regs.X2 + 16#32) 4 4 (by omega)
    rw [show (c0.regs.X2 + 16#32) + BitVec.ofNat 32 (4 * 4) = c0.regs.X2 + 32#32 from by
      rw [BitVec.add_assoc]; rfl] at hap
    have h48 : readWords im3 (c0.regs.X2 + 16#32) 4 = readWords im2 (c0.regs.X2 + 16#32) 4 :=
      readWords_eq_of_agreeOutside hag23 (by omega) (by omega) (.inl (by omega))
    have h08 := X25519_1Bio.readWords_append im2 c0.regs.X2 4 4 (by omega)
    rw [hrSp0_8, show (4 * 4 : Nat) = 16 from rfl] at h08
    have hmid : readWords im2 (c0.regs.X2 + 16#32) 4 = (p1.take 8).drop 4 := by
      have h := congrArg (List.drop 4) h08
      have hl4 : (readWords im2 c0.regs.X2 4).length = 4 := readWords_length _ _ _
      rw [List.drop_append, hl4, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (as := readWords im2 c0.regs.X2 4) (by omega), List.nil_append] at h
      exact h.symm
    rw [hap, h48, hmid, hrSp3_8_12, List.drop_take, show 8 - 4 = 4 from rfl,
      show p1.drop 8 = (p1.drop 4).drop 4 by rw [List.drop_drop]]
    exact List.take_append_drop 4 (p1.drop 4)
  have hB3 : readWords im3 c5.regs.X12 8 = b0 :: bRest := by
    rw [h5x12Eq, readWords_eq_of_agreeOutside hag03 hbHi hbAl (by
      rcases hbDisj with h | h <;> omega)]
    exact hB
  have hrSp4_0_4 : readWords im4 c0.regs.X2 4 = p1.take 4 := by
    have h1 : readWords im4 c0.regs.X2 4 = readWords im3 c0.regs.X2 4 :=
      readWords_eq_of_agreeOutside hag34' (by omega) hspAl (.inl (by omega))
    have h2 : readWords im3 c0.regs.X2 4 = readWords im2 c0.regs.X2 4 :=
      readWords_eq_of_agreeOutside hag23 (by omega) hspAl (.inl (by omega))
    have h08 := X25519_1Bio.readWords_append im2 c0.regs.X2 4 4 (by omega)
    rw [hrSp0_8] at h08
    have h := congrArg (List.take 4) h08
    simp only [List.take_append_of_le_length (by
      rw [readWords_length]; omega : 4 ≤ (readWords im2 c0.regs.X2 4).length),
      List.take_of_length_le (by
        rw [readWords_length]; omega : (readWords im2 c0.regs.X2 4).length ≤ 4),
      List.take_take, Nat.min_eq_left (by decide : 4 ≤ 8)] at h
    rw [h1, h2, ← h]
  have hT16 : readWords im4 c6.regs.X2 12 ++ [c6.regs.X5, c6.regs.X6, c6.regs.X7, c6.gpioMask] =
      win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] (b0 :: bRest) := by
    rw [h6spEq]
    have h12 := X25519_1Bio.readWords_append im4 c0.regs.X2 4 8 (by omega)
    rw [show (4 * 4 : Nat) = 16 from rfl] at h12
    rw [h12, List.append_assoc, hrSp4_0_4]
    rw [h5x11Eq, hB3, hrSp3_4_12, h5x8, h5x9, h5x3, h5x4, h4x8, h4x9, h4x3, h4x4] at hrP2 h6w
    rw [hrP2, h6w, List.take_append_drop]
    rfl
  -- 7. .Lreduce512 .. ret
  have hpcRed : c6.pc = BitVec.ofNat 32 (redHeadBase cid) := by
    rw [hpc6]; rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> decide
  have hRet4 : im4.readWord ((c6.regs.X2 + 48#32).extractLsb' 2 10) = retAddr := by
    rw [h6spEq, hag04 _ (.inr (by rw [bv32_idx_add_k c0.regs.X2 12 (by omega) hspAl]; omega))]
    exact hRet
  have hOut4 : im4.readWord ((c6.regs.X2 + 52#32).extractLsb' 2 10) = outPtr := by
    rw [h6spEq, hag04 _ (.inr (by rw [bv32_idx_add_k c0.regs.X2 13 (by omega) hspAl]; omega))]
    exact hOut
  have ⟨cF, imF, heR, hrOut, hag4F, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩ :=
    red512_exec_all cid c6 im4 (win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] (b0 :: bRest))
      retAddr outPtr hld4 hnt6 hnp6 hpcRed (h6spEq ▸ hspLo) (h6spEq ▸ hspHi) (h6spEq ▸ hspAl)
      hOutLo hOutHi hOutAl (h6spEq ▸ hOutDisj) hRet4 hOut4 hT16
  have hFull := (((heJ0.trans heP1).trans ((heD.trans heL).trans heZ)).trans heP2).trans heR
  refine ⟨cF, imF, hFull, hrOut, ?_, ?_, hldF, hntF, hnpF, hpcF, hfx1, h6spEq ▸ hfx2, hfx10⟩
  · intro idx hidx
    rw [hag4F idx (by rcases hidx with h | h; exact .inl (by omega); exact .inr (by omega)),
      hag04 idx (by rcases hidx with h | h; exact .inl (by omega); exact .inr (by omega))]
  · intro idx hspOut houtOut
    rw [hag4F idx houtOut, hag04 idx (by
      rcases hspOut with h | h; exact .inl h; exact .inr (by omega))]

private theorem mulProSave_exec (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (feMulBase cid))
    (hspLo : coreStackBase cid + 64 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0) :
    let b := feMulBase cid
    let sp' := c0.regs.X2 + 0xffffffc0#32
    let im1 := ((im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
      ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10).writeWord
      ((sp' + 56#32).extractLsb' 2 10) c0.regs.X11
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs ([0, 2, 4, 6].map fun o => BitVec.ofNat 32 (b + o)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (b + 8) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = sp' ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 := by
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hspLo hspHi hspAl ⊢
  subst tr; subst pw; subst pc'
  have hdec := mulShared_dec cid
  let b := feMulBase cid
  have hm64 : (-64 : Int64).toBitVec.setWidth 32 = 0xffffffc0#32 := by decide
  have h48 : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52 : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  have h56 : (56 : Int64).toBitVec.setWidth 32 = 56#32 := by decide
  have hsp' : (sp + 0xffffffc0#32).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_add, show (0xffffffc0#32 : BitVec 32).toNat = 2 ^ 32 - 64 from rfl]; omega
  have hB := coreIoExec_of_slBlock4 cid 4 b (mulProSaveOps b)
    ⟨BitVec.ofNat 32 b, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩ im0 [] hdec.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, mulProSaveOps, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hm64, h48, h52, h56]
      exact ⟨trivial,
        isCoreStackAddr_add (by omega) (by omega) (by omega) (by decide),
        isCoreStackAddr_add (by omega) (by omega) (by omega) (by decide),
        isCoreStackAddr_add (by omega) (by omega) (by omega) (by decide), trivial⟩)
  dsimp only [evalSLBlock4, mulProSaveOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hB
  rcases hB with ⟨hex, hld1, _, _, _⟩
  have hpc8 : BitVec.ofNat 32 b + 2#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (b + 8) := by
    rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> decide
  simp only [hpc8, hm64, h48, h52, h56] at hex hld1
  have htr : [(BitVec.ofNat 32 b, BioIoOp.pure), (BitVec.ofNat 32 (b + 2), .pure),
      (BitVec.ofNat 32 (b + 4), .pure), (BitVec.ofNat 32 (b + 6), .pure)] =
      purePcs ([0, 2, 4, 6].map fun o => BitVec.ofNat 32 (b + o)) := by
    simp only [purePcs, List.map_cons, List.map_nil, Nat.add_zero]
  rw [htr] at hex
  exact ⟨_, hex, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Shared `fe_mul` (`feMulBase cid -> ret`, ALL 4 CORES `cid ∈ {0, 1, 2, 3}`):**
Computes `out = reduce512_8 (win4Mul16 a b)` (in-place safe for any aliasing among `out, a, b`!).
Preserves `ra (X1)`, `sp (X2)`, `a0 (X10)`, and all IMEM outside `[sp-64..sp) ∪ [out..out+32)`. -/
theorem fe_mul_exec_all (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (a b : List (BitVec 32))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (feMulBase cid))
    (hspLo : coreStackBase cid + 64 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hOutLo : coreStackBase cid ≤ c0.regs.X10.toNat) (hOutHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : c0.regs.X10.toNat % 4 = 0)
    (hOutDisj : c0.regs.X2.toNat ≤ c0.regs.X10.toNat ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X2.toNat - 64)
    (haNe0 : c0.regs.X11 ≠ 0#32)
    (haHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (haAl : c0.regs.X11.toNat % 4 = 0)
    (haDisj : c0.regs.X2.toNat ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X2.toNat - 64)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hbDisj : c0.regs.X2.toNat ≤ c0.regs.X12.toNat ∨ c0.regs.X12.toNat + 32 ≤ c0.regs.X2.toNat - 64)
    (hA : readWords im0 c0.regs.X11 8 = a) (hB : readWords im0 c0.regs.X12 8 = b) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec cid (feMulTr cid) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = reduce512_8 (win4Mul16 a b) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < c0.regs.X2.toNat / 4 - 16 ∨ c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ idx.toNat) →
        imF.readWord idx = im0.readWord idx) ∧
      coreImemLoaded cid imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have haLen : a.length = 8 := by rw [← hA, readWords_length]
  rcases a with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases haLen
  let sp' := c0.regs.X2 + 0xffffffc0#32
  have hsp'Nat : sp'.toNat = c0.regs.X2.toNat - 64 := by
    dsimp only [sp']; rw [BitVec.toNat_add,
      show (0xffffffc0#32 : BitVec 32).toNat = 2 ^ 32 - 64 from rfl]; omega
  have hsp'Back : sp' + 64#32 = c0.regs.X2 := by
    dsimp only [sp']; rw [BitVec.add_assoc,
      show (0xffffffc0#32 : BitVec 32) + 64#32 = 0#32 from by decide, BitVec.add_zero]
  have ⟨c1, heS, hld1, hnt1, hnp1, hpc1, h1x1, h1sp, h1x10, h1x11, h1x12⟩ :=
    mulProSave_exec cid c0 im0 hload hnt hnp hpc hspLo hspHi hspAl
  let im1 := ((im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
    ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10).writeWord
    ((sp' + 56#32).extractLsb' 2 10) c0.regs.X11
  have hag01 : imemAgreeOutside im0 im1 (sp'.toNat / 4) (sp'.toNat / 4 + 16) := by
    intro idx hidx
    have hne : ∀ k, 12 ≤ k → k ≤ 14 → idx ≠ (sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 :=
      fun k h1 h2 heq => by
        have ht := congrArg BitVec.toNat heq
        rw [bv32_idx_add_k sp' k (by omega) (by omega)] at ht; omega
    simp only [im1, readWord_writeWord_ite,
      beq_false_of_ne (hne 14 (by decide) (by decide)),
      beq_false_of_ne (hne 13 (by decide) (by decide)),
      beq_false_of_ne (hne 12 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
  have hA1 : readWords im1 c0.regs.X11 8 = [a0, a1, a2, a3, a4, a5, a6, a7] := by
    rw [readWords_eq_of_agreeOutside hag01 haHi haAl (by rcases haDisj with h | h <;> omega)]
    exact hA
  have hB1 : readWords im1 c0.regs.X12 8 = b := by
    rw [readWords_eq_of_agreeOutside hag01 hbHi hbAl (by rcases hbDisj with h | h <;> omega)]
    exact hB
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h2_64 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12_64 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  -- Load a[0..3] (Core 2 vs Cores 0/1/3)
  have hPro2 : ∃ c2 : BioCoreState,
      CoreIoExec cid (if cid = 2 then
          purePcs ([8, 10, 12, 16].map fun o => BitVec.ofNat 32 (feMulBase 2 + o))
        else purePcs ([8, 10, 12, 14, 16, 20].map fun o => BitVec.ofNat 32 (feMulBase cid + o)))
        (fun c im => c = c1 ∧ im = im1) (fun c im => c = c2 ∧ im = im1) ∧
      c2.trapped = false ∧ c2.pendingWb = none ∧ c2.pc = BitVec.ofNat 32 (p1J0Base cid) ∧
      (cid ≠ 2 → c2.regs.X10 = 2#32) ∧ c2.regs.X2 = sp' ∧ c2.regs.X12 = c0.regs.X12 ∧
      c2.regs.X8 = a0 ∧ c2.regs.X9 = a1 ∧ c2.regs.X3 = a2 ∧ c2.regs.X4 = a3 := by
    have hrA1 : ∀ k (hk : k <
      8), im1.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        [a0, a1, a2, a3, a4, a5, a6, a7][k]'(by simp; omega) :=
      fun k hk => readWord_of_readWords hA1 haHi haAl k hk
    by_cases h2 : cid = 2
    · subst h2
      have hL := coreIoExec_of_slBlock4 2 4 0x258 (mulLoadA0Ops 0x258) c1 im1 []
        mulC2Extra_dec.1 hld1 hnt1 hnp1 hpc1 (by
          dsimp only [SLBlock4Pre, mulLoadA0Ops, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set]
          rw [h0_64, h4_64, h8_64, h12_64, h1x11]
          exact ⟨isLocalWordAddr_add (by omega) haAl (by decide),
            isLocalWordAddr_add (by omega) haAl (by decide),
            isLocalWordAddr_add (by omega) haAl (by decide),
            isLocalWordAddr_add (by omega) haAl (by decide), trivial⟩)
      dsimp only [evalSLBlock4, mulLoadA0Ops, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set] at hL
      rcases hL with ⟨hexL, _, _, _, _⟩
      simp only [h0_64, h4_64, h8_64, h12_64, h1x11, hpc1] at hexL
      refine ⟨_, hexL, hnt1, hnp1, rfl, fun h => absurd rfl h, h1sp, h1x12, ?_, ?_, ?_, ?_⟩
      · exact hrA1 0 (by decide)
      · exact hrA1 1 (by decide)
      · exact hrA1 2 (by decide)
      · exact hrA1 3 (by decide)
    · have hdec := mulFifoExtra_dec cid h2
      let b := feMulBase cid
      have hLi := coreIoExec_of_slBlock4 cid 1 (b + 8) [(b + 8, .imm .addi .x10 .x0 2, 2)] c1 im1 []
        hdec.2.2.2.2.1 hld1 hnt1 hnp1 hpc1 (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
      dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get,
        BioRegs.set] at hLi
      rcases hLi with ⟨hexLi, _, _, _, _⟩
      have hpc10 : c1.pc + 2#32 = BitVec.ofNat 32 (b + 10) := by
        rw [hpc1]
        rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h2 | decide
      simp only [hpc10, h2_64, BitVec.zero_add] at hexLi
      let c1b : BioCoreState := { c1 with pc := BitVec.ofNat 32 (b + 10), regs :=
        { c1.regs with X10 := 2#32 } }
      have hBr := coreIoExec_branch4_tgt cid (b + 10) 0 .x11 .x0 (-22) 2
        (BitVec.ofNat 32 (b - 12)) (BitVec.ofNat 32 (b + 12)) c1b im1 hdec.2.2.2.2.2.1
        (by
          rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl h2 | decide)
        (by
          rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl h2 | decide)
        hld1 hnt1 hnp1 rfl
      have hne0 : (getSReg c1b .x11 == getSReg c1b .x0) = false := by
        change (c1.regs.X11 == 0#32) = false; rw [h1x11]; exact beq_false_of_ne haNe0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hBr
      let c1c : BioCoreState := { c1b with pc := BitVec.ofNat 32 (b + 12) }
      have hL := coreIoExec_of_slBlock4 cid 4 (b + 12) (mulLoadA0Ops (b + 12)) c1c im1 []
        hdec.2.2.2.2.2.2.1 hld1 hnt1 hnp1 rfl (by
          dsimp only [SLBlock4Pre, mulLoadA0Ops, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, c1c, c1b]
          rw [h0_64, h4_64, h8_64, h12_64, h1x11]
          exact ⟨isLocalWordAddr_add (by omega) haAl (by decide),
            isLocalWordAddr_add (by omega) haAl (by decide),
            isLocalWordAddr_add (by omega) haAl (by decide),
            isLocalWordAddr_add (by omega) haAl (by decide), trivial⟩)
      dsimp only [evalSLBlock4, mulLoadA0Ops, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set,
        c1c, c1b] at hL
      rcases hL with ⟨hexL, _, _, _, _⟩
      have hpc24 : BitVec.ofNat 32 (b + 12) + 2#32 + 2#32 + 4#32 + 4#32 =
        BitVec.ofNat 32 (p1J0Base cid) := by
        rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h2 | decide
      simp only [hpc24, h0_64, h4_64, h8_64, h12_64] at hexL
      have hcomp := (hexLi.trans hBr).trans hexL
      have htr : ([(BitVec.ofNat 32 (b + 8), BioIoOp.pure)] ++
        [(BitVec.ofNat 32 (b + 10), .pure)]) ++
          [(BitVec.ofNat 32 (b + 12), .pure), (BitVec.ofNat 32 (b + 12 + 2), .pure),
           (BitVec.ofNat 32 (b + 12 + 4), .pure), (BitVec.ofNat 32 (b + 12 + 8), .pure)] =
          purePcs ([8, 10, 12, 14, 16, 20].map fun o => BitVec.ofNat 32 (b + o)) := by
        simp only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          Nat.add_assoc]
      rw [htr] at hcomp
      let c2' : BioCoreState :=
        { c1b with
          pc := BitVec.ofNat 32 (p1J0Base cid)
          regs := { c1b.regs with
            X3 := im1.readWord ((c1.regs.X11 + 8#32).extractLsb' 2 10)
            X4 := im1.readWord ((c1.regs.X11 + 12#32).extractLsb' 2 10)
            X8 := im1.readWord ((c1.regs.X11 + 0#32).extractLsb' 2 10)
            X9 := im1.readWord ((c1.regs.X11 + 4#32).extractLsb' 2 10) } }
      refine ⟨c2', by simp only [h2, ↓reduceIte]; exact hcomp, hnt1, hnp1, rfl, fun _ => rfl, h1sp,
        h1x12, ?_, ?_, ?_, ?_⟩
      · change im1.readWord ((c1.regs.X11 + 0#32).extractLsb' 2 10) = a0; rw [h1x11]
        exact hrA1 0 (by decide)
      · change im1.readWord ((c1.regs.X11 + 4#32).extractLsb' 2 10) = a1; rw [h1x11]
        exact hrA1 1 (by decide)
      · change im1.readWord ((c1.regs.X11 + 8#32).extractLsb' 2 10) = a2; rw [h1x11]
        exact hrA1 2 (by decide)
      · change im1.readWord ((c1.regs.X11 + 12#32).extractLsb' 2 10) = a3; rw [h1x11]
        exact hrA1 3 (by decide)
  rcases hPro2 with ⟨c2, heP2, hnt2, hnp2, hpc2, ha02, h2sp, h2x12, h2a0, h2a1, h2a2, h2a3⟩
  have hRet1 : im1.readWord ((c2.regs.X2 + 48#32).extractLsb' 2 10) = c0.regs.X1 := by
    rw [h2sp]; simp only [im1, readWord_writeWord_ite,
      beq_false_of_ne (writeWord_idx_ne (i := 12) (j := 14) (by rw [hsp'Nat]; omega) (by
        rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega) (by omega)),
      beq_false_of_ne (writeWord_idx_ne (i := 12) (j := 13) (by rw [hsp'Nat]; omega) (by
        rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega) (by omega)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hOut1 : im1.readWord ((c2.regs.X2 + 52#32).extractLsb' 2 10) = c0.regs.X10 := by
    rw [h2sp]; simp only [im1, readWord_writeWord_ite,
      beq_false_of_ne (writeWord_idx_ne (i := 13) (j := 14) (by rw [hsp'Nat]; omega) (by
        rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega) (by omega)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hAp1 : im1.readWord ((c2.regs.X2 + 56#32).extractLsb' 2 10) = c0.regs.X11 := by
    rw [h2sp]; simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  have hBody := feMulBody_exec cid c2 im1 a0 a1 a2 a3 a4 a5 a6 a7 b c0.regs.X1 c0.regs.X10
    c0.regs.X11 (if cid = 2 then purePcs ([12, 14, 16, 20].map fun o =>
      BitVec.ofNat 32 (p1DoneBase 2 + o))
      else purePcs ([12, 16, 18, 20, 24].map fun o => BitVec.ofNat 32 (p1DoneBase cid + o)))
    hld1 hnt2 hnp2 hpc2 ha02 ⟨h2a0, h2a1, h2a2, h2a3⟩ (by rw [h2sp, hsp'Nat]; omega)
    (by rw [h2sp, hsp'Nat]; omega) (by rw [h2sp, hsp'Nat]; omega) (h2x12 ▸ hbHi) (h2x12 ▸ hbAl)
    (by rw [h2sp, h2x12, hsp'Nat]; omega) hOutLo hOutHi hOutAl (by rw [h2sp, hsp'Nat]; omega)
    hRet1 hOut1 hAp1 (h2x12 ▸ hB1) (fun cM imM hldM hntM hnpM hpcM hspM hx11M hx12M hag1M => by
      have ⟨cL, heL, hntL, hnpL, hpcL, hLsp, hLx12, hLx8, hLx9, hLx3, hLx4⟩ :=
        p2LoadA_exec cid cM imM hldM hntM hnpM hpcM (hx11M ▸ haNe0) (hx11M ▸ haHi) (hx11M ▸ haAl)
      have hAM : readWords imM c0.regs.X11 8 = [a0, a1, a2, a3, a4, a5, a6, a7] := by
        rw [readWords_eq_of_agreeOutside (hag01.trans (imemAgreeOutside_mono (h2sp ▸
          hag1M) (Nat.le_refl _) (by omega)))
          haHi haAl (by rcases haDisj with h | h <;> omega)]; exact hA
      have hrM : ∀ k (hk : k <
        8), imM.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
          [a0, a1, a2, a3, a4, a5, a6, a7][k]'(by simp; omega) :=
        fun k hk => readWord_of_readWords hAM haHi haAl k hk
      rw [hx11M] at hLx8 hLx9 hLx3 hLx4
      refine ⟨cL, ?_, hntL, hnpL, hpcL, hLsp.trans hspM, hLx12.trans hx12M,
        hLx8.trans (hrM 4 (by decide)), hLx9.trans (hrM 5 (by decide)),
        hLx3.trans (hrM 6 (by decide)), hLx4.trans (hrM 7 (by decide))⟩
      by_cases h2' : cid = 2
      · subst h2'; simpa using heL
      · simpa [h2'] using heL)
  rcases hBody with ⟨cF, imF, heB, hrOut, _, hAg, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩
  have hFull := (heS.trans heP2).trans heB
  have htr : ((purePcs ([0, 2, 4, 6].map fun o => BitVec.ofNat 32 (feMulBase cid + o)) ++
      (if cid = 2 then purePcs ([8, 10, 12, 16].map fun o => BitVec.ofNat 32 (feMulBase 2 + o))
       else purePcs ([8, 10, 12, 14, 16, 20].map fun o => BitVec.ofNat 32 (feMulBase cid + o)))) ++
      ((purePcs ((p1J0Offsets ++ if cid = 2 then [64] else []).map fun o =>
        BitVec.ofNat 32 (p1J0Base cid + o)) ++
        p1Loop7Tr (p1Loop7Base cid)) ++
        ((purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (p1DoneBase cid + o)) ++
          (if cid = 2 then purePcs ([12, 14, 16, 20].map fun o =>
            BitVec.ofNat 32 (p1DoneBase 2 + o))
           else purePcs ([12, 16, 18, 20,
             24].map fun o => BitVec.ofNat 32 (p1DoneBase cid + o)))) ++
          purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (p2Loop8Base cid - 12 + o))) ++
        p2Loop8Tr (p2Loop8Base cid) ++ red512Tr cid)) = feMulTr cid := by
    dsimp only [feMulTr]
    rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;>
      (generalize p1Loop7Tr _ = l1; generalize p2Loop8Tr _ = l2; generalize red512Tr _ = l3;
       generalize p1J0Offsets = j0o;
       simp only [purePcs, List.append_assoc, List.map_append, List.map_cons, List.map_nil,
         List.cons_append, List.nil_append, ↓reduceIte,
         feMulBase, p1DoneBase, p2Loop8Base, p1J0Base, p1Loop7Base];
       rfl)
  rw [htr] at hFull
  refine ⟨cF, imF, hFull, hrOut, fun idx hspOut houtOut => ?_, hldF, hntF, hnpF, hpcF, hfx1,
    by rw [hfx2, h2sp, hsp'Back], hfx10⟩
  rw [hAg idx (by
    rw [h2sp, hsp'Nat]; rcases hspOut with h | h; exact .inl (by omega); exact .inr (by omega))
      houtOut,
    hag01 idx (by
      rw [hsp'Nat]; rcases hspOut with h | h; exact .inl (by omega); exact .inr (by omega))]

/-- **Shared `fe_sqr` (`feMulBase cid - 2 -> ret`, ALL 4 CORES `cid ∈ {0, 1, 2, 3}`):**
Computes `out = reduce512_8 (win4Mul16 a a)` (in-place safe when `out = a`!). -/
theorem fe_sqr_exec_all (cid : CoreId) (c0 : BioCoreState) (im0 : Imem) (a : List (BitVec 32))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (feMulBase cid - 2))
    (hspLo : coreStackBase cid + 64 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hOutLo : coreStackBase cid ≤ c0.regs.X10.toNat) (hOutHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : c0.regs.X10.toNat % 4 = 0)
    (hOutDisj : c0.regs.X2.toNat ≤ c0.regs.X10.toNat ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X2.toNat - 64)
    (haNe0 : c0.regs.X11 ≠ 0#32)
    (haHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (haAl : c0.regs.X11.toNat % 4 = 0)
    (haDisj : c0.regs.X2.toNat ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X2.toNat - 64)
    (hA : readWords im0 c0.regs.X11 8 = a) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec cid (feSqrTr cid) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = reduce512_8 (win4Mul16 a a) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < c0.regs.X2.toNat / 4 - 16 ∨ c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ idx.toNat) →
        imF.readWord idx = im0.readWord idx) ∧
      coreImemLoaded cid imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have hdec := mulShared_dec cid
  have hMv := coreIoExec_of_slBlock4 cid 1 (feMulBase cid - 2)
    [(feMulBase cid - 2, .bin .add .x12 .x0 .x11, 2)] c0 im0 [] hdec.1 hload hnt hnp hpc
    (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, execMini4, evalBinOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set] at hMv
  rcases hMv with ⟨hexMv, _, _, _, _⟩
  have hpcM : c0.pc + 2#32 = BitVec.ofNat 32 (feMulBase cid) := by
    rw [hpc]; rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> decide
  simp only [hpcM, BitVec.zero_add] at hexMv
  let c1 : BioCoreState := { c0 with pc := BitVec.ofNat 32 (feMulBase cid), regs :=
    { c0.regs with X12 := c0.regs.X11 } }
  have ⟨cF, imF, heM, hrOut, hAg, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩ :=
    fe_mul_exec_all cid c1 im0 a a hload hnt hnp rfl hspLo hspHi hspAl hOutLo hOutHi hOutAl
      hOutDisj haNe0 haHi haAl haDisj haHi haAl haDisj hA hA
  exact ⟨cF, imF, hexMv.trans heM, hrOut, hAg, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩

/-- **Shared `fe_mul_a_fifo` (`feMulBase cid - 16 -> ret`, Cores `0, 1, 3`):**
Pops `a[0..7]` from `MUL_A_FIFO`, signals `evSet (mulAFifoEv cid)`, and writes
`out = reduce512_8 (win4Mul16 a b)` to `a0 (X10)`. -/
theorem fe_mul_a_fifo_exec_all (cid : CoreId) (hne : cid ≠ 2) (c0 : BioCoreState) (im0 : Imem)
    (a b : List (BitVec 32)) (haLen : a.length = 8)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (feMulBase cid - 16))
    (hspLo : coreStackBase cid + 64 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hOutLo : coreStackBase cid ≤ c0.regs.X10.toNat) (hOutHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : c0.regs.X10.toNat % 4 = 0)
    (hOutDisj : c0.regs.X2.toNat ≤ c0.regs.X10.toNat ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X2.toNat - 64)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hbDisj : c0.regs.X2.toNat ≤ c0.regs.X12.toNat ∨ c0.regs.X12.toNat + 32 ≤ c0.regs.X2.toNat - 64)
    (hB : readWords im0 c0.regs.X12 8 = b) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec cid (feMulAFifoTr cid a) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = reduce512_8 (win4Mul16 a b) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < c0.regs.X2.toNat / 4 - 16 ∨ c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ idx.toNat) →
        imF.readWord idx = im0.readWord idx) ∧
      coreImemLoaded cid imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  rcases a with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases haLen
  have hdec := mulFifoExtra_dec cid hne
  let bb := feMulBase cid
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h2_64 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  -- li a1, 0; j fe_mul
  have hLi0 := coreIoExec_of_slBlock4 cid 1 (bb - 16) [(bb - 16, .imm .addi .x11 .x0 0,
    2)] c0 im0 []
    hdec.1 hload hnt hnp hpc (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set] at hLi0
  rcases hLi0 with ⟨hexLi0, _, _, _, _⟩
  have hpc14 : c0.pc + 2#32 = BitVec.ofNat 32 (bb - 14) := by
    rw [hpc]
    rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
  simp only [hpc14, h0_64, BitVec.zero_add] at hexLi0
  let c0a : BioCoreState := { c0 with pc := BitVec.ofNat 32 (bb - 14), regs :=
    { c0.regs with X11 := 0#32 } }
  have hJ0 :=
    coreIoExec_jal4_tgt cid (bb - 14) .x0 14 2 (BitVec.ofNat 32 (bb - 12)) (BitVec.ofNat 32 bb)
    c0a im0 hdec.2.1
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    hload hnt hnp rfl
  dsimp only [setSReg] at hJ0
  let c0b : BioCoreState := { c0a with pc := BitVec.ofNat 32 bb }
  -- mulProSave
  let sp' := c0.regs.X2 + 0xffffffc0#32
  have hsp'Nat : sp'.toNat = c0.regs.X2.toNat - 64 := by
    dsimp only [sp']; rw [BitVec.toNat_add,
      show (0xffffffc0#32 : BitVec 32).toNat = 2 ^ 32 - 64 from rfl]; omega
  have hsp'Back : sp' + 64#32 = c0.regs.X2 := by
    dsimp only [sp']; rw [BitVec.add_assoc,
      show (0xffffffc0#32 : BitVec 32) + 64#32 = 0#32 from by decide, BitVec.add_zero]
  have ⟨c1, heS, hld1, hnt1, hnp1, hpc1, h1x1, h1sp, h1x10, h1x11, h1x12⟩ :=
    mulProSave_exec cid c0b im0 hload hnt hnp rfl hspLo hspHi hspAl
  dsimp only [c0b, c0a] at h1x1 h1sp h1x10 h1x11 h1x12
  let im1 := ((im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
    ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10).writeWord
    ((sp' + 56#32).extractLsb' 2 10) 0#32
  have hag01 : imemAgreeOutside im0 im1 (sp'.toNat / 4) (sp'.toNat / 4 + 16) := by
    intro idx hidx
    have hne' : ∀ k, 12 ≤ k → k ≤ 14 → idx ≠ (sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 :=
      fun k h1 h2 heq => by
        have ht := congrArg BitVec.toNat heq
        rw [bv32_idx_add_k sp' k (by omega) (by omega)] at ht; omega
    simp only [im1, readWord_writeWord_ite,
      beq_false_of_ne (hne' 14 (by decide) (by decide)),
      beq_false_of_ne (hne' 13 (by decide) (by decide)),
      beq_false_of_ne (hne' 12 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
  have hB1 : readWords im1 c0.regs.X12 8 = b := by
    rw [readWords_eq_of_agreeOutside hag01 hbHi hbAl (by rcases hbDisj with h | h <;> omega)]
    exact hB
  -- li a0, 2; beqz a1, .Lmul_pop1; pop a[0..3]; j .Lmul_p1_go
  have hLi2 := coreIoExec_of_slBlock4 cid 1 (bb + 8) [(bb + 8, .imm .addi .x10 .x0 2, 2)] c1 im1 []
    hdec.2.2.2.2.1 hld1 hnt1 hnp1 hpc1 (by dsimp only [SLBlock4Pre, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set] at hLi2
  rcases hLi2 with ⟨hexLi2, _, _, _, _⟩
  have hpc10 : c1.pc + 2#32 = BitVec.ofNat 32 (bb + 10) := by
    rw [hpc1]
    rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
  simp only [hpc10, h2_64, BitVec.zero_add] at hexLi2
  let c1b : BioCoreState := { c1 with pc := BitVec.ofNat 32 (bb + 10), regs :=
    { c1.regs with X10 := 2#32 } }
  have hBr := coreIoExec_branch4_tgt cid (bb + 10) 0 .x11 .x0 (-22) 2
    (BitVec.ofNat 32 (bb - 12)) (BitVec.ofNat 32 (bb + 12)) c1b im1 hdec.2.2.2.2.2.1
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    hld1 hnt1 hnp1 rfl
  have heq0 : (getSReg c1b .x11 == getSReg c1b .x0) = true := by
    change (c1.regs.X11 == 0#32) = true; rw [h1x11]; rfl
  simp only [heq0, ↓reduceIte] at hBr
  let c1c : BioCoreState := { c1b with pc := BitVec.ofNat 32 (bb - 12) }
  have hP1 := coreIoExec_of_slBlock4 cid 4 (bb - 12) _ c1c im1 [a0, a1, a2, a3] hdec.2.2.1
    hld1 hnt1 hnp1 rfl (by
      dsimp only [SLBlock4Pre, Mini4Pre, execMini4, List.tail_cons]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
        List.cons_ne_nil _ _, trivial⟩)
  dsimp only [evalSLBlock4, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    List.headD_cons, List.tail_cons, c1c, c1b] at hP1
  rcases hP1 with ⟨hexP1, _, _, _, _⟩
  have hpcM4 : BitVec.ofNat 32 (bb - 12) + 2#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (bb - 4) :=
    by
    rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
  simp only [hpcM4] at hexP1
  let c1d : BioCoreState :=
    { c1 with
      pc := BitVec.ofNat 32 (bb - 4)
      regs := { c1.regs with X3 := a2, X4 := a3, X8 := a0, X9 := a1, X10 := 2#32 } }
  have hJp1 := coreIoExec_jal4_tgt cid (bb - 4) .x0 28 2 (BitVec.ofNat 32 (bb - 2))
    (BitVec.ofNat 32 (p1J0Base cid)) c1d im1 hdec.2.2.2.1
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    (by
      rcases fin4_cases'' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    hld1 hnt1 hnp1 rfl
  dsimp only [setSReg] at hJp1
  let c2 : BioCoreState := { c1d with pc := BitVec.ofNat 32 (p1J0Base cid) }
  have hRet1 : im1.readWord ((c2.regs.X2 + 48#32).extractLsb' 2 10) = c0.regs.X1 := by
    change im1.readWord ((c1.regs.X2 + 48#32).extractLsb' 2 10) = _
    rw [h1sp]
    have hne14 : (sp' + 48#32).extractLsb' 2 10 ≠ (sp' + 56#32).extractLsb' 2 10 :=
      writeWord_idx_ne (i := 12) (j := 14) (by rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega)
        (by rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega) (by omega)
    have hne13 : (sp' + 48#32).extractLsb' 2 10 ≠ (sp' + 52#32).extractLsb' 2 10 :=
      writeWord_idx_ne (i := 12) (j := 13) (by rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega)
        (by rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega) (by omega)
    dsimp only [im1, sp'] at hne14 hne13 ⊢
    simp only [readWord_writeWord_ite, beq_false_of_ne hne14, beq_false_of_ne hne13,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hOut1 : im1.readWord ((c2.regs.X2 + 52#32).extractLsb' 2 10) = c0.regs.X10 := by
    change im1.readWord ((c1.regs.X2 + 52#32).extractLsb' 2 10) = _
    rw [h1sp]
    have hne14 : (sp' + 52#32).extractLsb' 2 10 ≠ (sp' + 56#32).extractLsb' 2 10 :=
      writeWord_idx_ne (i := 13) (j := 14) (by rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega)
        (by rw [hsp'Nat]; omega) (by rw [hsp'Nat]; omega) (by omega)
    dsimp only [im1, sp'] at hne14 ⊢
    simp only [readWord_writeWord_ite, beq_false_of_ne hne14, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]
  have hAp1 : im1.readWord ((c2.regs.X2 + 56#32).extractLsb' 2 10) = 0#32 := by
    change im1.readWord ((c1.regs.X2 + 56#32).extractLsb' 2 10) = _
    rw [h1sp]; dsimp only [im1, sp']
    simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  have hBody := feMulBody_exec cid c2 im1 a0 a1 a2 a3 a4 a5 a6 a7 b c0.regs.X1 c0.regs.X10 0#32 _
    hld1 hnt1 hnp1 rfl (fun _ => rfl) ⟨rfl, rfl, rfl, rfl⟩
    (by change coreStackBase cid ≤ c1.regs.X2.toNat; rw [h1sp, hsp'Nat]; omega)
    (by change c1.regs.X2.toNat + 64 ≤ 0x1000; rw [h1sp, hsp'Nat]; omega)
    (by change c1.regs.X2.toNat % 4 = 0; rw [h1sp, hsp'Nat]; omega)
    (by change c1.regs.X12.toNat + 32 ≤ 0x1000; rw [h1x12]; exact hbHi)
    (by change c1.regs.X12.toNat % 4 = 0; rw [h1x12]; exact hbAl)
    (by change c1.regs.X2.toNat + 64 ≤ c1.regs.X12.toNat ∨ c1.regs.X12.toNat + 32 ≤ c1.regs.X2.toNat
        rw [h1sp, h1x12, hsp'Nat]; rcases hbDisj with h | h <;> omega)
    hOutLo hOutHi hOutAl
    (by change c1.regs.X2.toNat + 64 ≤ c0.regs.X10.toNat ∨ c0.regs.X10.toNat + 32 ≤ c1.regs.X2.toNat
        rw [h1sp, hsp'Nat]; rcases hOutDisj with h | h <;> omega)
    hRet1 hOut1 hAp1 (by change readWords im1 c1.regs.X12 8 = b; rw [h1x12]; exact hB1)
    (fun cM imM hldM hntM hnpM hpcM hspM hx11M hx12M _ => by
      have ⟨cL, heL, hntL, hnpL, hpcL, hLsp, hLx12, hLx8, hLx9, hLx3, hLx4⟩ :=
        p2PopA_exec cid hne cM imM a4 a5 a6 a7 hldM hntM hnpM hpcM hx11M
      exact ⟨cL, heL, hntL, hnpL, hpcL, hLsp.trans hspM, hLx12.trans hx12M, hLx8, hLx9, hLx3, hLx4⟩)
  rcases hBody with ⟨cF, imF, heB, hrOut, _, hAg, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩
  have hFull :=
    ((((((hexLi0.trans hJ0).trans heS).trans hexLi2).trans hBr).trans hexP1).trans hJp1).trans heB
  have htr : ((((((([(BitVec.ofNat 32 (bb - 16), BioIoOp.pure)] ++ [(BitVec.ofNat 32 (bb - 14),
    .pure)]) ++
      purePcs ([0, 2, 4, 6].map fun o => BitVec.ofNat 32 (bb + o))) ++
      [(BitVec.ofNat 32 (bb + 8), .pure)]) ++ [(BitVec.ofNat 32 (bb + 10), .pure)]) ++
      [(BitVec.ofNat 32 (bb - 12), .fifoPop (mulAFifoId cid) a0),
       (BitVec.ofNat 32 (bb - 10), .fifoPop (mulAFifoId cid) a1),
       (BitVec.ofNat 32 (bb - 8), .fifoPop (mulAFifoId cid) a2),
       (BitVec.ofNat 32 (bb - 6), .fifoPop (mulAFifoId cid) a3)]) ++
      [(BitVec.ofNat 32 (bb - 4), .pure)]) ++
      ((purePcs ((p1J0Offsets ++ if cid = 2 then [64] else []).map fun o =>
        BitVec.ofNat 32 (p1J0Base cid + o)) ++
        p1Loop7Tr (p1Loop7Base cid)) ++
        ((purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (p1DoneBase cid + o)) ++
          [(BitVec.ofNat 32 (p1DoneBase cid + 12), .pure),
           (BitVec.ofNat 32 (bb + 1148), .fifoPop (mulAFifoId cid) a4),
           (BitVec.ofNat 32 (bb + 1148 + 2), .fifoPop (mulAFifoId cid) a5),
           (BitVec.ofNat 32 (bb + 1148 + 4), .fifoPop (mulAFifoId cid) a6),
           (BitVec.ofNat 32 (bb + 1148 + 6), .fifoPop (mulAFifoId cid) a7),
           (BitVec.ofNat 32 (bb + 1148 + 8), .pure),
           (BitVec.ofNat 32 (bb + 1148 + 8 + if cid = 1 then 4 else 2), .evSet (mulAFifoEv cid)),
           (BitVec.ofNat 32 (bb + 1148 + 10 + if cid = 1 then 4 else 2), .pure)]) ++
          purePcs ([0, 2, 4, 6, 8, 10].map fun o => BitVec.ofNat 32 (p2Loop8Base cid - 12 + o))) ++
        p2Loop8Tr (p2Loop8Base cid) ++
          red512Tr cid)) = feMulAFifoTr cid [a0, a1, a2, a3, a4, a5, a6, a7] := by
    dsimp only [feMulAFifoTr, bb]
    rcases fin4_cases'' cid with rfl | rfl | rfl | rfl
    · generalize p1Loop7Tr _ = l1; generalize p2Loop8Tr _ = l2; generalize red512Tr _ = l3
      generalize p1J0Offsets = j0o
      simp only [purePcs, List.append_assoc, List.map_append, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, feMulBase, p1DoneBase, p2Loop8Base, p1J0Base,
          p1Loop7Base]
      rfl
    · generalize p1Loop7Tr _ = l1; generalize p2Loop8Tr _ = l2; generalize red512Tr _ = l3
      generalize p1J0Offsets = j0o
      simp only [purePcs, List.append_assoc, List.map_append, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, ↓reduceIte, feMulBase, p1DoneBase, p2Loop8Base, p1J0Base,
        p1Loop7Base]
      rfl
    · exact absurd rfl hne
    · generalize p1Loop7Tr _ = l1; generalize p2Loop8Tr _ = l2; generalize red512Tr _ = l3
      generalize p1J0Offsets = j0o
      simp only [purePcs, List.append_assoc, List.map_append, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, feMulBase, p1DoneBase, p2Loop8Base, p1J0Base,
          p1Loop7Base]
      rfl
  rw [htr] at hFull
  refine ⟨cF, imF, hFull, hrOut, fun idx hspOut houtOut => ?_, hldF, hntF, hnpF, hpcF, hfx1,
    by rw [hfx2]; change c1.regs.X2 + 64#32 = _; rw [h1sp, hsp'Back], hfx10⟩
  have hsp1 : idx.toNat < c2.regs.X2.toNat / 4 ∨ c2.regs.X2.toNat / 4 + 16 ≤ idx.toNat := by
    change idx.toNat < c1.regs.X2.toNat / 4 ∨ c1.regs.X2.toNat / 4 + 16 ≤ idx.toNat
    rw [h1sp, hsp'Nat]
    rcases hspOut with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  rw [hAg idx hsp1 houtOut,
    hag01 idx (by
      rw [hsp'Nat]; rcases hspOut with h | h; exact .inl (by omega); exact .inr (by omega))]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

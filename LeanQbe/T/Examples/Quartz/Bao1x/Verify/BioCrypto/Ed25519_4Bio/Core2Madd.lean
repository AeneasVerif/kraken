/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core2Ops
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Core 2 `c2_madd` Subroutine (`Ed25519_4Bio.Core2Madd`)

Instruction-by-instruction `CoreIoExec 2` specification of `c2_madd` (`0x0bf4 -> ret`),
including optional `next_cmd` precomputation and RTL-cycle-balanced `bltz a4` dispatch.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside getSReg setSReg)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-- Encoded command word for `(h : Fin 2, j < 22)` extracted from `bs` (`9` words). -/
def c2CmdOfWords (bs : List (BitVec 32)) (h : Fin 2) (j : Nat) : BitVec 32 :=
  let dec := combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) h.val j)
  (if dec.1 then 0x80000000#32 else 0#32) ||| BitVec.ofNat 32 (32 * (32 * h.val + dec.2))

/-- Sign bit (`neg : Bool`) of comb command `(h, j)` from `bs`. -/
def c2CmdNeg (bs : List (BitVec 32)) (h : Fin 2) (j : Nat) : Bool :=
  (combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) h.val j)).1

end

/-! ## 2. Decoded Blocks, Certificates & `c2_madd_exec` -/

private noncomputable def c2MaddPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0xbf4, .sw .x1 .x2 196, 2), (0xbf6, .sw .x10 .x2 192, 2),
   (0xbf8, .sw .x11 .x2 184, 2), (0xbfa, .sw .x12 .x2 188, 2),
   (0xbfc, .imm .addi .x10 .x2 32, 2), (0xbfe, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def c2MaddNextLoadOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc04, .lw .x10 .x2 184, 4)]

private noncomputable def c2MaddNextHiOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc0c, .lw .x11 .x2 188, 4)]

private noncomputable def c2MaddNextStoreOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc12, .sw .x10 .x2 188, 2)]

private noncomputable def c2MaddPopCOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc14, .imm .addi .x10 .x2 68, 2)]

private noncomputable def c2MaddFPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc18, .lw .x14 .x2 192, 2), (0xc1a, .imm .addi .x10 .x2 104, 2),
   (0xc1c, .imm .addi .x11 .x2 32, 2), (0xc1e, .imm .addi .x12 .x2 68, 2)]

private noncomputable def c2MaddNop1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xc28, .nop, 2)]

private noncomputable def c2MaddFPostOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc34, .imm .addi .x10 .x0 4, 2), (0xc36, .evSet .x10, 2),
   (0xc38, .lw .x14 .x2 192, 2), (0xc3a, .imm .addi .x10 .x2 68, 2),
   (0xc3c, .imm .addi .x11 .x2 32, 2), (0xc3e, .imm .addi .x12 .x2 68, 2)]

private noncomputable def c2MaddNop2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xc48, .nop, 2)]

private noncomputable def c2MaddGPostOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc54, .imm .addi .x10 .x0 256, 4), (0xc58, .evSet .x10, 2),
   (0xc5a, .imm .addi .x10 .x2 0, 4), (0xc5e, .imm .addi .x11 .x2 104, 4),
   (0xc62, .imm .addi .x12 .x2 68, 4)]

private noncomputable def c2MaddW16Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xc6a, .imm .addi .x10 .x0 16, 2)]

private noncomputable def c2MaddW32Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xc6e, .imm .addi .x10 .x0 32, 4)]

private noncomputable def c2MaddHiChkOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc74, .lw .x14 .x2 192, 2), (0xc76, .imm .andi .x14 .x14 1024, 4)]

private noncomputable def c2MaddW8Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xc7c, .imm .addi .x10 .x0 8, 2)]

private noncomputable def c2MaddRetOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc80, .lw .x1 .x2 196, 2)]

set_option maxRecDepth 4000 in
private theorem c2Madd_dec :
    decodeSLBlock4 2 0xbf4 6 = some c2MaddPreOps ∧
    checkJal4At 2 0xc00 .x1 (-3064) 4 = true ∧
    decodeSLBlock4 2 0xc04 1 = some c2MaddNextLoadOps ∧
    checkBranch4At 2 0xc08 2 .x10 .x0 12 4 = true ∧
    decodeSLBlock4 2 0xc0c 1 = some c2MaddNextHiOps ∧
    checkJal4At 2 0xc10 .x1 (-104) 2 = true ∧
    decodeSLBlock4 2 0xc12 1 = some c2MaddNextStoreOps ∧
    decodeSLBlock4 2 0xc14 1 = some c2MaddPopCOps ∧
    checkJal4At 2 0xc16 .x1 (-342) 2 = true ∧
    decodeSLBlock4 2 0xc18 4 = some c2MaddFPreOps ∧
    checkBranch4At 2 0xc20 2 .x14 .x0 12 4 = true ∧
    checkJal4At 2 0xc24 .x1 (-2844) 4 = true ∧
    decodeSLBlock4 2 0xc28 1 = some c2MaddNop1Ops ∧
    checkJal4At 2 0xc2a .x0 8 2 = true ∧
    checkJal4At 2 0xc2c .x1 (-3032) 4 = true ∧
    checkJal4At 2 0xc30 .x0 2 2 = true ∧
    checkJal4At 2 0xc32 .x1 (-170) 2 = true ∧
    decodeSLBlock4 2 0xc34 6 = some c2MaddFPostOps ∧
    checkBranch4At 2 0xc40 2 .x14 .x0 12 4 = true ∧
    checkJal4At 2 0xc44 .x1 (-3056) 4 = true ∧
    decodeSLBlock4 2 0xc48 1 = some c2MaddNop2Ops ∧
    checkJal4At 2 0xc4a .x0 8 2 = true ∧
    checkJal4At 2 0xc4c .x1 (-2884) 4 = true ∧
    checkJal4At 2 0xc50 .x0 2 2 = true ∧
    checkJal4At 2 0xc52 .x1 (-186) 2 = true ∧
    decodeSLBlock4 2 0xc54 5 = some c2MaddGPostOps ∧
    checkJal4At 2 0xc66 .x1 (-2582) 4 = true ∧
    decodeSLBlock4 2 0xc6a 1 = some c2MaddW16Ops ∧
    checkJal4At 2 0xc6c .x1 (-380) 2 = true ∧
    decodeSLBlock4 2 0xc6e 1 = some c2MaddW32Ops ∧
    checkJal4At 2 0xc72 .x1 (-386) 2 = true ∧
    decodeSLBlock4 2 0xc74 2 = some c2MaddHiChkOps ∧
    checkBranch4At 2 0xc7a 0 .x14 .x0 6 2 = true ∧
    decodeSLBlock4 2 0xc7c 1 = some c2MaddW8Ops ∧
    checkJal4At 2 0xc7e .x1 (-398) 2 = true ∧
    decodeSLBlock4 2 0xc80 1 = some c2MaddRetOps ∧
    checkJalr4At 2 0xc82 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl⟩

public section

theorem coreIoExec_bind2 {tr : List (BitVec 32 × BioIoOp)}
    {P Q : BioCoreState → Imem → Prop}
    (h : ∀ c im, P c im → CoreIoExec 2 tr (fun c' im' => c' = c ∧ im' = im) Q) :
    CoreIoExec 2 tr P Q :=
  (coreIoExec_exists_left fun (x : { p : BioCoreState × Imem // P p.1 p.2 }) =>
    h x.1.1 x.1.2 x.2).conseq
    (fun c im hp => ⟨⟨(c, im), hp⟩, rfl, rfl⟩) (fun _ _ hq => hq)

theorem coreIoExec_cast2 {tr1 tr2 : List (BitVec 32 × BioIoOp)}
    {P Q : BioCoreState → Imem → Prop} (h : tr1 = tr2) (he : CoreIoExec 2 tr1 P Q) :
    CoreIoExec 2 tr2 P Q := by
  subst h; exact he

theorem c2_wait_call_exec (pc0 pcJal : Nat) (ofs : Int64) (sz0 : Nat) (mask : BitVec 32)
    (ops : List (Nat × MiniOp4 × Nat))
    (hDec : decodeSLBlock4 2 pc0 1 = some ops)
    (hOps : ops = [(pc0, .imm .addi .x10 .x0 (Int64.ofInt mask.toNat), sz0)])
    (hMaskEq : (Int64.ofInt mask.toNat).toBitVec.setWidth 32 = mask)
    (hMaskNe : mask ≠ 0#32)
    (hJal : checkJal4At 2 pcJal .x1 ofs 2 = true)
    (hPc1 : BitVec.ofNat 32 pc0 + BitVec.ofNat 32 sz0 = BitVec.ofNat 32 pcJal)
    (hPc2 : BitVec.ofNat 32 pcJal + 2#32 = BitVec.ofNat 32 (pcJal + 2))
    (hTgt : (BitVec.ofNat 32 pcJal + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0xaf0#32)
    (hEv : BitVec.ofNat 32 (pcJal + 2) &&& ~~~1#32 = BitVec.ofNat 32 (pcJal + 2))
    {Inv : BioCoreState → Imem → Prop}
    (hInv : ∀ c im v, Inv c im → Inv { c with
      pc := BitVec.ofNat 32 (pcJal + 2)
      regs := { c.regs with X1 := BitVec.ofNat 32 (pcJal + 2), X10 := mask, X11 := v }
      eventMask := mask } im) :
    CoreIoExec 2 ([(BitVec.ofNat 32 pc0, .pure), (BitVec.ofNat 32 pcJal, .pure)] ++
        c2WaitEvTr mask)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = BitVec.ofNat 32 pc0 ∧ Inv c im)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = BitVec.ofNat 32 (pcJal + 2) ∧ Inv c im) := by
  subst hOps
  refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hI⟩ => ?_
  have h1 := coreIoExec_of_slBlock4 2 1 pc0 _ c0 im0 [] hDec hload hnt hnp hpc
    (by simp only [SLBlock4Pre, Mini4Pre]; exact ⟨trivial, trivial⟩)
  have he1 := h1.1
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at he1
  simp only [hpc, BitVec.zero_add, hMaskEq, hPc1] at he1
  let c1 : BioCoreState := { c0 with
    pc := BitVec.ofNat 32 pcJal, regs := { c0.regs with X10 := mask } }
  have hJ := coreIoExec_jal4_tgt 2 pcJal .x1 ofs 2 (BitVec.ofNat 32 (pcJal + 2)) 0xaf0#32 c1 im0
    hJal hPc2 hTgt hload hnt hnp rfl
  let c2 : BioCoreState := { setSReg c1 .x1 (BitVec.ofNat 32 (pcJal + 2)) with pc := 0xaf0#32 }
  have hW := c2_wait_ev_exec c2 im0 hload hnt hnp rfl (by simpa [c2, setSReg, BioRegs.set, c1])
  exact ((he1.trans hJ).trans hW).conseq (fun _ _ h => h) (fun c im ⟨v, hc, him⟩ => by
    subst hc; subst him
    dsimp only [c2, setSReg, BioRegs.set, c1]
    rw [hEv]
    exact ⟨hload, hnt, hnp, rfl, hInv c0 im v hI⟩)

private def c2MaddNextCmdProp (nextSpec : Option (Nat × Fin 2)) (bs : List (BitVec 32))
    (im : Imem) : Prop :=
  match nextSpec with
  | some (nj, nh) =>
    im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = c2CmdOfWords bs nh nj
  | none => True

private def c2MaddMidInv (nextSpec : Option (Nat × Fin 2)) (zNext bs : List (BitVec 32))
    (iterW cmd raRet : BitVec 32) (c : BioCoreState) (im : Imem) : Prop :=
  c.regs.X2 = 0x0f38#32 ∧ readWords im 0x0f38#32 8 = zNext ∧
  readWords im (0x0f38#32 + 144#32) 9 = bs ∧
  im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = iterW ∧
  im.readWord ((0x0f38#32 + 192#32).extractLsb' 2 10) = cmd ∧
  im.readWord ((0x0f38#32 + 196#32).extractLsb' 2 10) = raRet ∧
  c2MaddNextCmdProp nextSpec bs im

private theorem c2_madd_partA1_exec (nextSpec : Option (Nat × Fin 2))
    (hNext : ∀ p, nextSpec = some p → p.1 < 22)
    (zVals cVals bs : List (BitVec 32)) (hcl : cVals.length = 8) (hbs : bs.length = 9)
    (cmd raRet iterW : BitVec 32) :
    let dVals := pfDbl8 zVals
    let hasNext := nextSpec.isSome
    let nextIsHi := match nextSpec with | some (_, nh) => nh.val = 1 | none => false
    let nextJWord : BitVec 32 := match nextSpec with
      | some (nj, _) => BitVec.ofNat 32 nj
      | none => 0xffffffff#32
    let nextHWord : BitVec 32 := match nextSpec with
      | some (_, nh) => BitVec.ofNat 32 nh.val
      | none => 1#32
    CoreIoExec 2
      (purePcs ([0xbf4, 0xbf6, 0xbf8, 0xbfa, 0xbfc, 0xbfe, 0xc00].map (BitVec.ofNat 32)) ++
       c2FeDblTr ++ purePcs ([0xc04, 0xc08].map (BitVec.ofNat 32)) ++
       (if hasNext then [(0xc0c#32, .pure), (0xc10#32, .pure)] ++ c2GetCmdTr nextIsHi ++
          [(0xc12#32, .pure)] else []) ++
       purePcs ([0xc14, 0xc16].map (BitVec.ofNat 32)) ++ c2PopX18Tr cVals)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xbf4#32 ∧ c.regs.X1 = raRet ∧ c.regs.X2 = 0x0f38#32 ∧
        c.regs.X10 = cmd ∧ c.regs.X11 = nextJWord ∧ c.regs.X12 = nextHWord ∧
        readWords im 0x0f38#32 8 = zVals ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = iterW)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc18#32 ∧ c.regs.X2 = 0x0f38#32 ∧
        readWords im (0x0f38#32 + 32#32) 8 = dVals ∧
        readWords im (0x0f38#32 + 68#32) 8 = cVals ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = iterW ∧
        im.readWord ((0x0f38#32 + 192#32).extractLsb' 2 10) = cmd ∧
        im.readWord ((0x0f38#32 + 196#32).extractLsb' 2 10) = raRet ∧
        c2MaddNextCmdProp nextSpec bs im) := by
  intro dVals hasNext nextIsHi nextJWord nextHWord
  let nextCmdProp := c2MaddNextCmdProp nextSpec bs
  refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hra, hsp, h10, h11, h12, hrZ, hrB,
    hit⟩ => ?_
  have hPre := coreIoExec_of_slBlock4 2 6 0xbf4 c2MaddPreOps c0 im0 [] c2Madd_dec.1
    hload hnt hnp hpc (by
      simp only [SLBlock4Pre, c2MaddPreOps, Mini4Pre, execMini4, getSReg,
        BioRegs.get, hsp, isCoreStackAddr, coreStackBase]
      exact ⟨by decide, by decide, by decide, by decide, trivial, trivial, trivial⟩)
  have hePre := hPre.1
  have hld1 := hPre.2.1
  dsimp only [evalSLBlock4, c2MaddPreOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hePre hld1
  simp only [hpc, hra, hsp, h10, h11, h12, BitVec.zero_add,
    show (196 : Int64).toBitVec.setWidth 32 = 196#32 from by decide,
    show (192 : Int64).toBitVec.setWidth 32 = 192#32 from by decide,
    show (184 : Int64).toBitVec.setWidth 32 = 184#32 from by decide,
    show (188 : Int64).toBitVec.setWidth 32 = 188#32 from by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
    show (0xbf4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0xc00#32
      from by decide] at hePre hld1
  let im1 := (((im0.writeWord ((0x0f38#32 + 196#32).extractLsb' 2 10) raRet).writeWord
    ((0x0f38#32 + 192#32).extractLsb' 2 10) cmd).writeWord
    ((0x0f38#32 + 184#32).extractLsb' 2 10) nextJWord).writeWord
    ((0x0f38#32 + 188#32).extractLsb' 2 10) nextHWord
  let c1 : BioCoreState := { c0 with pc := 0xc00#32, regs := { c0.regs with
    X1 := raRet, X2 := 0x0f38#32, X10 := 0x0f38#32 + 32#32, X11 := 0x0f38#32, X12 := nextHWord } }
  have hJDbl := coreIoExec_jal4_tgt 2 0xc00 .x1 (-3064) 4 0xc04#32 0x0008#32 c1 im1
    c2Madd_dec.2.1 (by decide) (by decide) hld1 hnt hnp rfl
  let c2 : BioCoreState := { setSReg c1 .x1 0xc04#32 with pc := 0x0008#32 }
  have hag01 : imemAgreeOutside im0 im1 (0x0f38 / 4 + 46) (0x0f38 / 4 + 50) :=
    (((imemAgreeOutside_writeWord (by decide) (by decide) _).trans
      (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
      (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
      (imemAgreeOutside_writeWord (by decide) (by decide) _)
  have hrZ1 : readWords im1 0x0f38#32 8 = zVals := by
    rw [readWords_eq_of_agreeOutside hag01 (by decide) (by decide) (.inl (by decide))]; exact hrZ
  have hrB1 : readWords im1 (0x0f38#32 + 144#32) 9 = bs := by
    rw [readWords_eq_of_agreeOutside hag01 (by decide) (by decide) (.inl (by decide))]; exact hrB
  obtain ⟨c3, im2, heDbl, hrD, hag12, hld2, hnt3, hnp3, hpc3, _, h3x2, _⟩ :=
    c2_fe_dbl_exec c2 im1 zVals hld1 hnt hnp rfl
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; exact .inr (.inr (by decide)))
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; exact hrZ1)
  dsimp only [c2, setSReg, BioRegs.set, c1] at hrD hag12 hpc3 h3x2
  have h3pc : c3.pc = 0xc04#32 := by rw [hpc3]; decide
  have h3sp : c3.regs.X2 = 0x0f38#32 := h3x2
  have hNL := coreIoExec_of_slBlock4 2 1 0xc04 c2MaddNextLoadOps c3 im2 []
    c2Madd_dec.2.2.1 hld2 hnt3 hnp3 h3pc (by
      simp only [SLBlock4Pre, c2MaddNextLoadOps, Mini4Pre, getSReg,
        BioRegs.get, h3sp, isLocalWordAddr]
      exact ⟨by decide, trivial⟩)
  have heNL := hNL.1
  dsimp only [evalSLBlock4, c2MaddNextLoadOps, execMini4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heNL
  have hnj2 : im2.readWord ((0x0f38#32 + 184#32).extractLsb' 2 10) = nextJWord := by
    rw [hag12 _ (.inr (by decide))]; simp only [im1, readWord_writeWord_ite]; rfl
  simp only [h3pc, h3sp, show (184 : Int64).toBitVec.setWidth 32 = 184#32 from by decide, hnj2,
    show (0xc04#32 : BitVec 32) + 4#32 = 0xc08#32 from by decide] at heNL
  let c4 : BioCoreState := { c3 with pc := 0xc08#32, regs := { c3.regs with
    X2 := 0x0f38#32, X10 := nextJWord } }
  have hBrN := coreIoExec_branch4_tgt 2 0xc08 2 .x10 .x0 12 4 0xc14#32 0xc0c#32 c4 im2
    c2Madd_dec.2.2.2.1 (by decide) (by decide) hld2 hnt3 hnp3 rfl
  -- Handle optional next_cmd precomputation (0xc08 -> 0xc14)
  have hOptNext : ∃ (c5 : BioCoreState) (im3 : Imem),
      CoreIoExec 2 ([(0xc08#32, .pure)] ++
        if hasNext then [(0xc0c#32, .pure), (0xc10#32, .pure)] ++ c2GetCmdTr nextIsHi ++
          [(0xc12#32, .pure)] else [])
        (fun c im => c = c4 ∧ im = im2) (fun c im => c = c5 ∧ im = im3) ∧
      imemAgreeOutside im2 im3 (0x0f38 / 4 + 47) (0x0f38 / 4 + 48) ∧
      nextCmdProp im3 ∧ coreImemLoaded 2 im3 ∧ c5.trapped = false ∧ c5.pendingWb = none ∧
      c5.pc = 0xc14#32 ∧ c5.regs.X2 = 0x0f38#32 := by
    cases nextSpec with
    | none =>
      have hlt : (nextJWord).slt 0#32 = true := by dsimp only [nextJWord]; decide
      simp only [getSReg, BioRegs.get, c4, hlt, ↓reduceIte] at hBrN
      exact ⟨{ c4 with pc := 0xc14#32 }, im2, by simpa [hasNext] using hBrN,
        fun _ _ => rfl, trivial, hld2, hnt3, hnp3, rfl, rfl⟩
    | some p =>
      rcases p with ⟨nj, nh⟩
      have hnj22 : nj < 22 := hNext (nj, nh) rfl
      have hlt : (nextJWord).slt 0#32 = false := by
        dsimp only [nextJWord]
        simp only [BitVec.slt, BitVec.toInt_zero]
        have htoInt : (BitVec.ofNat 32 nj).toInt = nj := by
          rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
        rw [htoInt]
        exact decide_eq_false (by omega)
      simp only [getSReg, BioRegs.get, c4, hlt, Bool.false_eq_true, ↓reduceIte] at hBrN
      let c4b : BioCoreState := { c4 with pc := 0xc0c#32 }
      have hNH := coreIoExec_of_slBlock4 2 1 0xc0c c2MaddNextHiOps c4b im2 []
        c2Madd_dec.2.2.2.2.1 hld2 hnt3 hnp3 rfl (by
          simp only [SLBlock4Pre, c2MaddNextHiOps, Mini4Pre, getSReg,
            BioRegs.get, c4b, c4, isLocalWordAddr]
          exact ⟨by decide, trivial⟩)
      have heNH := hNH.1
      dsimp only [evalSLBlock4, c2MaddNextHiOps, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c4b, c4] at heNH
      have hnh2 : im2.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = BitVec.ofNat 32 nh.val :=
        by
        rw [hag12 _ (.inr (by decide))]
        simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, nextHWord]
      let c4c : BioCoreState := { c4b with
        pc := 0xc10#32, regs := { c4b.regs with X11 := BitVec.ofNat 32 nh.val } }
      rw [show (188 : Int64).toBitVec.setWidth 32 = 188#32 from by decide,
        show (0xc0c#32 : BitVec 32) + 4#32 = 0xc10#32 from by decide] at heNH
      have heNH' : CoreIoExec 2 [(0xc0c#32, BioIoOp.pure)]
          (fun c im => c = c4b ∧ im = im2) (fun c im => c = c4c ∧ im = im2) := by
        simpa only [c4c, c4b, c4, hnh2] using heNH
      have hJCmd := coreIoExec_jal4_tgt 2 0xc10 .x1 (-104) 2 0xc12#32 0xba8#32 c4c im2
        c2Madd_dec.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt3 hnp3 rfl
      let c4d : BioCoreState := { setSReg c4c .x1 0xc12#32 with pc := 0xba8#32 }
      have hrB2 : readWords im2 (0x0f38#32 + 144#32) 9 = bs := by
        rw [readWords_eq_of_agreeOutside hag12 (by decide) (by decide) (.inr (by decide))]
        exact hrB1
      obtain ⟨c4e, heCmd, hnt4e, hnp4e, hpc4e, _, h4ex2, h4ex10⟩ :=
        c2_get_cmd_exec c4d im2 bs hbs nh nj hnj22 hld2 hnt3 hnp3 rfl
          (by dsimp only [c4d, setSReg, BioRegs.set, c4c, c4b, c4, nextJWord])
          (by dsimp only [c4d, setSReg, BioRegs.set, c4c])
          (by dsimp only [c4d, setSReg, BioRegs.set, c4c, c4b, c4]; decide)
          (by dsimp only [c4d, setSReg, BioRegs.set, c4c, c4b, c4]; decide)
          (by dsimp only [c4d, setSReg, BioRegs.set, c4c, c4b, c4]; exact hrB2)
      dsimp only [c4d, setSReg, BioRegs.set, c4c, c4b, c4] at hpc4e h4ex2
      have h4epc : c4e.pc = 0xc12#32 := by rw [hpc4e]; decide
      have h4esp : c4e.regs.X2 = 0x0f38#32 := h4ex2
      have hNS := coreIoExec_of_slBlock4 2 1 0xc12 c2MaddNextStoreOps c4e im2 []
        c2Madd_dec.2.2.2.2.2.2.1 hld2 hnt4e hnp4e h4epc (by
          simp only [SLBlock4Pre, c2MaddNextStoreOps, Mini4Pre, getSReg,
            BioRegs.get, h4esp, isCoreStackAddr, coreStackBase]
          exact ⟨by decide, trivial⟩)
      have heNS := hNS.1
      have hld3 := hNS.2.1
      dsimp only [evalSLBlock4, c2MaddNextStoreOps, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at heNS hld3
      simp only [h4epc, h4esp, h4ex10,
        show (188 : Int64).toBitVec.setWidth 32 = 188#32 from by decide,
        show (0xc12#32 : BitVec 32) + 2#32 = 0xc14#32 from by decide] at heNS hld3
      let im3 := im2.writeWord ((0x0f38#32 + 188#32).extractLsb' 2 10) (c2CmdOfWords bs nh nj)
      refine ⟨{ c4e with pc := 0xc14#32 }, im3, ?_,
        imemAgreeOutside_writeWord (by decide) (by decide) _,
        by simp only [nextCmdProp, c2MaddNextCmdProp, im3, readWord_writeWord_ite,
          beq_self_eq_true, ↓reduceIte],
        hld3, hnt4e, hnp4e, rfl, h4esp⟩
      have htrN : ((([(0xc08#32, BioIoOp.pure)] ++ [(0xc0c#32, .pure)]) ++ [(0xc10#32, .pure)]) ++
          c2GetCmdTr (nh.val = 1)) ++ [(0xc12#32, .pure)] =
          [(0xc08#32, .pure)] ++ (if hasNext then [(0xc0c#32, .pure), (0xc10#32, .pure)] ++
            c2GetCmdTr nextIsHi ++ [(0xc12#32, .pure)] else []) := by
        simp only [hasNext, nextIsHi, Option.isSome_some, ↓reduceIte, List.cons_append,
          List.nil_append]
      exact coreIoExec_cast2 htrN ((((hBrN.trans heNH').trans hJCmd).trans heCmd).trans heNS)
  obtain ⟨c5, im3, heOpt, hag23, hNext3, hld3, hnt5, hnp5, hpc5, h5sp⟩ := hOptNext
  -- Pop C <- FIFO2 -> 68(sp)
  have hPopC := coreIoExec_of_slBlock4 2 1 0xc14 c2MaddPopCOps c5 im3 []
    c2Madd_dec.2.2.2.2.2.2.2.1 hld3 hnt5 hnp5 hpc5
    (by dsimp only [SLBlock4Pre, c2MaddPopCOps, Mini4Pre, execMini4]; trivial)
  have hePopC := hPopC.1
  dsimp only [evalSLBlock4, c2MaddPopCOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hePopC
  simp only [hpc5, h5sp, show (68 : Int64).toBitVec.setWidth 32 = 68#32 from by decide,
    show (0xc14#32 : BitVec 32) + 2#32 = 0xc16#32 from by decide] at hePopC
  let c6 : BioCoreState := { c5 with pc := 0xc16#32, regs := { c5.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32 + 68#32 } }
  have hJPopC := coreIoExec_jal4_tgt 2 0xc16 .x1 (-342) 2 0xc18#32 0xac0#32 c6 im3
    c2Madd_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt5 hnp5 rfl
  let c7 : BioCoreState := { setSReg c6 .x1 0xc18#32 with pc := 0xac0#32 }
  obtain ⟨c8, im4, heC, hrC, hag34, hld4, hnt8, hnp8, hpc8, _, h8x2, _⟩ :=
    c2_pop_x18_exec c7 im3 cVals hcl hld3 hnt5 hnp5 rfl
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
  dsimp only [c7, setSReg, BioRegs.set, c6] at hrC hag34 hpc8 h8x2
  have h8pc : c8.pc = 0xc18#32 := by rw [hpc8]; decide
  have h8sp : c8.regs.X2 = 0x0f38#32 := h8x2
  have hFull1 := ((((hePre.trans hJDbl).trans heDbl).trans (heNL.trans heOpt)).trans
    ((hePopC.trans hJPopC).trans heC))
  exact (coreIoExec_cast2 (by
    generalize c2FeDblTr = t1
    generalize (if hasNext then [(0xc0c#32, BioIoOp.pure), (0xc10#32, .pure)] ++
      c2GetCmdTr nextIsHi ++ [(0xc12#32, .pure)] else []) = t2
    generalize c2PopX18Tr cVals = t3
    simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]) hFull1).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
    subst hc; subst him
    refine ⟨hld4, hnt8, hnp8, h8pc, h8sp, ?_, hrC, ?_, ?_, ?_, ?_, ?_⟩
    · rw [readWords_eq_of_agreeOutside hag34 (by decide) (by decide) (.inl (by decide)),
        readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (.inl (by decide))]
      exact hrD
    · rw [readWords_eq_of_agreeOutside hag34 (by decide) (by decide) (.inr (by decide)),
        readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (.inl (by decide)),
        readWords_eq_of_agreeOutside hag12 (by decide) (by decide) (.inr (by decide))]
      exact hrB1
    · rw [hag34 _ (.inr (by decide)), hag23 _ (.inl (by decide)),
        hag12 _ (.inr (by decide)), hag01 _ (.inl (by decide))]
      exact hit
    · rw [hag34 _ (.inr (by decide)), hag23 _ (.inr (by decide)), hag12 _ (.inr (by decide))]
      simp only [im1, readWord_writeWord_ite]; rfl
    · rw [hag34 _ (.inr (by decide)), hag23 _ (.inr (by decide)), hag12 _ (.inr (by decide))]
      simp only [im1, readWord_writeWord_ite]; rfl
    · cases nextSpec with
      | none => trivial
      | some p =>
        dsimp only [nextCmdProp, c2MaddNextCmdProp] at hNext3 ⊢
        rw [hag34 _ (.inr (by decide))]; exact hNext3)

private theorem c2_madd_partA2_exec (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (nextSpec : Option (Nat × Fin 2)) (dVals cVals bs : List (BitVec 32))
    (raRet iterW : BitVec 32) :
    let cmd := (if neg then 0x80000000#32 else 0#32) |||
      BitVec.ofNat 32 (32 * (32 * h.val + idx.val))
    let fEff := if neg then pfAdd8 dVals cVals else pfSub8 dVals cVals
    let gEff := if neg then pfSub8 dVals cVals else pfAdd8 dVals cVals
    let zNext := reduce512_8 (win4Mul16 fEff gEff)
    CoreIoExec 2
      (purePcs ([0xc18, 0xc1a, 0xc1c, 0xc1e, 0xc20].map (BitVec.ofNat 32)) ++
       (if neg then [(0xc2c#32, .pure)] ++ c2FeAddTr ++ [(0xc30#32, .pure)]
        else [(0xc24#32, .pure)] ++ c2FeSubTr ++ [(0xc28#32, .pure), (0xc2a#32, .pure)]) ++
       [(0xc32#32, .pure)] ++ c2PushFifoTr 2 fEff ++ [(0xc34#32, .pure), (0xc36#32, .evSet 4#24)] ++
       purePcs ([0xc38, 0xc3a, 0xc3c, 0xc3e, 0xc40].map (BitVec.ofNat 32)) ++
       (if neg then [(0xc4c#32, .pure)] ++ c2FeSubTr ++ [(0xc50#32, .pure)]
        else [(0xc44#32, .pure)] ++ c2FeAddTr ++ [(0xc48#32, .pure), (0xc4a#32, .pure)]) ++
       [(0xc52#32, .pure)] ++ c2PushFifoTr 3 gEff ++ [(0xc54#32, .pure),
         (0xc58#32, .evSet 256#24)] ++
       purePcs ([0xc5a, 0xc5e, 0xc62, 0xc66].map (BitVec.ofNat 32)) ++ feMulTr 2)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc18#32 ∧ c.regs.X2 = 0x0f38#32 ∧
        readWords im (0x0f38#32 + 32#32) 8 = dVals ∧
        readWords im (0x0f38#32 + 68#32) 8 = cVals ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = iterW ∧
        im.readWord ((0x0f38#32 + 192#32).extractLsb' 2 10) = cmd ∧
        im.readWord ((0x0f38#32 + 196#32).extractLsb' 2 10) = raRet ∧
        c2MaddNextCmdProp nextSpec bs im)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc6a#32 ∧ c2MaddMidInv nextSpec zNext bs iterW cmd raRet c im) := by
  intro cmd fEff gEff zNext
  refine coreIoExec_bind2 fun c8 im4
      ⟨hld4, hnt8, hnp8, h8pc, h8sp, hrD4, hrC, hrB4, hit4, hcmd4, hra4, hNext4⟩ => ?_
  -- Balanced F_eff (0xc18 -> 0xc32) + push F_eff -> FIFO2 + evSet 4
  have hcmdSlt : cmd.slt 0#32 = neg := by
    dsimp only [cmd]
    have hlo : (32 * (32 * h.val + idx.val)) < 2 ^ 31 := by
      have := h.isLt; have := idx.isLt; omega
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, BitVec.slt, BitVec.toInt_zero]
      rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
    · simp only [↓reduceIte, BitVec.slt, BitVec.toInt_zero]
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hms : (2 ^ 31 ≤ (2147483648 ||| 32 * (32 * h.val + idx.val) % 2 ^ 32)) := by
        have htb : (2147483648 ||| 32 * (32 * h.val + idx.val) % 2 ^ 32).testBit 31 = true := by
          rw [Nat.testBit_or, show (2147483648 : Nat).testBit 31 = true from by decide,
            Bool.true_or]
        exact Nat.le_of_not_lt fun hlt => by
          rw [Nat.testBit_lt_two_pow hlt] at htb; cases htb
      have hlt32 : (2147483648 ||| 32 * (32 * h.val + idx.val) % 2 ^ 32) < 2 ^ 32 :=
        Nat.or_lt_two_pow (by decide) (Nat.mod_lt _ (by decide))
      rw [Nat.mod_eq_of_lt (by decide : 2147483648 < 2 ^ 32)]
      have : ¬ (2 * (2147483648 ||| 32 * (32 * h.val + idx.val) % 2 ^ 32) < 2 ^ 32) := by omega
      simp [this]
      rw [show (4294967296 : Nat) = 2 ^ 32 from rfl]
      omega
  have hFPre := coreIoExec_of_slBlock4 2 4 0xc18 c2MaddFPreOps c8 im4 []
    c2Madd_dec.2.2.2.2.2.2.2.2.2.1 hld4 hnt8 hnp8 h8pc (by
      simp only [SLBlock4Pre, c2MaddFPreOps, Mini4Pre, getSReg, BioRegs.get, h8sp,
        isLocalWordAddr]
      exact ⟨by decide, trivial, trivial, trivial, trivial⟩)
  have heFPre := hFPre.1
  dsimp only [evalSLBlock4, c2MaddFPreOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heFPre
  simp only [h8pc, h8sp, hcmd4,
    show (192 : Int64).toBitVec.setWidth 32 = 192#32 from by decide,
    show (104 : Int64).toBitVec.setWidth 32 = 104#32 from by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
    show (68 : Int64).toBitVec.setWidth 32 = 68#32 from by decide,
    show (0xc18#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0xc20#32 from by decide] at heFPre
  let c9 : BioCoreState := { c8 with pc := 0xc20#32, regs := { c8.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32 + 104#32, X11 := 0x0f38#32 + 32#32,
    X12 := 0x0f38#32 + 68#32, X14 := cmd } }
  have hBrF := coreIoExec_branch4_tgt 2 0xc20 2 .x14 .x0 12 4 0xc2c#32 0xc24#32 c9 im4
    c2Madd_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt8 hnp8 rfl
  simp only [getSReg, BioRegs.get, c9, hcmdSlt] at hBrF
  have hFArm : ∃ (c10 : BioCoreState) (im5 : Imem),
      CoreIoExec 2 ([(0xc20#32, .pure)] ++
        if neg then [(0xc2c#32, .pure)] ++ c2FeAddTr ++ [(0xc30#32, .pure)]
        else [(0xc24#32, .pure)] ++ c2FeSubTr ++ [(0xc28#32, .pure), (0xc2a#32, .pure)])
        (fun c im => c = c9 ∧ im = im4) (fun c im => c = c10 ∧ im = im5) ∧
      readWords im5 (0x0f38#32 + 104#32) 8 = fEff ∧
      imemAgreeOutside im4 im5 (0x0f38 / 4 + 26) (0x0f38 / 4 + 34) ∧
      coreImemLoaded 2 im5 ∧ c10.trapped = false ∧ c10.pendingWb = none ∧
      c10.pc = 0xc32#32 ∧ c10.regs.X2 = 0x0f38#32 ∧ c10.regs.X10 = 0x0f38#32 + 104#32 := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hBrF ⊢
      have hJS := coreIoExec_jal4_tgt 2 0xc24 .x1 (-2844) 4 0xc28#32 0x0108#32
        { c9 with pc := 0xc24#32 } im4 c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hld4 hnt8 hnp8 rfl
      let c9s : BioCoreState :=
        { setSReg { c9 with pc := 0xc24#32 } .x1 0xc28#32 with pc := 0x0108#32 }
      obtain ⟨c9e, im5, heSub, hrF, hag45, hld5, hnt9e, hnp9e, hpc9e, _, h9ex2, h9ex10⟩ :=
        c2_fe_sub_exec c9s im4 dVals cVals hld4 hnt8 hnp8 rfl
          (by dsimp only [c9s, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9s, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9s, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9s, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9s, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9s, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9s, setSReg, BioRegs.set, c9]; decide)
          (.inr (.inr (by dsimp only [c9s, setSReg, BioRegs.set, c9]; decide)))
          (.inr (.inr (by dsimp only [c9s, setSReg, BioRegs.set, c9]; decide)))
          (by dsimp only [c9s, setSReg, BioRegs.set, c9]; exact hrD4)
          (by dsimp only [c9s, setSReg, BioRegs.set, c9]; exact hrC)
      dsimp only [c9s, setSReg, BioRegs.set, c9] at hrF hag45 hpc9e h9ex2 h9ex10
      have hNop := coreIoExec_of_slBlock4 2 1 0xc28 c2MaddNop1Ops c9e im5 []
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt9e hnp9e (by rw [hpc9e]; decide)
        (by dsimp only [SLBlock4Pre, c2MaddNop1Ops, Mini4Pre, execMini4]; trivial)
      have heNop := hNop.1
      simp only [show c9e.pc + 2#32 = 0xc2a#32 by rw [hpc9e]; decide] at heNop
      have hJ3 := coreIoExec_jal4_tgt 2 0xc2a .x0 8 2 0xc2c#32 0xc32#32
        { c9e with pc := 0xc2a#32 } im5 c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by decide) (by decide) hld5 hnt9e hnp9e rfl
      refine ⟨{ c9e with pc := 0xc32#32 }, im5, ?_, hrF, by simpa using hag45, hld5, hnt9e, hnp9e,
        rfl, h9ex2, h9ex10⟩
      exact coreIoExec_cast2 (by
          generalize c2FeSubTr = t
          simp only [List.append_assoc, List.cons_append, List.nil_append])
        ((((hBrF.trans hJS).trans heSub).trans heNop).trans hJ3)
    · simp only [↓reduceIte] at hBrF ⊢
      have hJA := coreIoExec_jal4_tgt 2 0xc2c .x1 (-3032) 4 0xc30#32 0x0054#32
        { c9 with pc := 0xc2c#32 } im4 c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
        (by decide) hld4 hnt8 hnp8 rfl
      let c9a : BioCoreState :=
        { setSReg { c9 with pc := 0xc2c#32 } .x1 0xc30#32 with pc := 0x0054#32 }
      obtain ⟨c9e, im5, heAdd, hrF, hag45, hld5, hnt9e, hnp9e, hpc9e, _, h9ex2, h9ex10⟩ :=
        c2_fe_add_exec c9a im4 dVals cVals hld4 hnt8 hnp8 rfl
          (by dsimp only [c9a, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9a, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9a, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9a, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9a, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9a, setSReg, BioRegs.set, c9]; decide)
          (by dsimp only [c9a, setSReg, BioRegs.set, c9]; decide)
          (.inr (.inr (by dsimp only [c9a, setSReg, BioRegs.set, c9]; decide)))
          (.inr (.inr (by dsimp only [c9a, setSReg, BioRegs.set, c9]; decide)))
          (by dsimp only [c9a, setSReg, BioRegs.set, c9]; exact hrD4)
          (by dsimp only [c9a, setSReg, BioRegs.set, c9]; exact hrC)
      dsimp only [c9a, setSReg, BioRegs.set, c9] at hrF hag45 hpc9e h9ex2 h9ex10
      have hJ3 := coreIoExec_jal4_tgt 2 0xc30 .x0 2 2 0xc32#32 0xc32#32 c9e im5
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt9e hnp9e
        (by rw [hpc9e]; decide)
      refine ⟨{ c9e with pc := 0xc32#32 }, im5, ?_, hrF, by simpa using hag45, hld5, hnt9e, hnp9e,
        rfl, h9ex2, h9ex10⟩
      exact coreIoExec_cast2 (by
          generalize c2FeAddTr = t; simp only [List.cons_append, List.nil_append])
        (((hBrF.trans hJA).trans heAdd).trans hJ3)
  obtain ⟨c10, im5, heFArm, hrF5, hag45, hld5, hnt10, hnp10, hpc10, h10sp, h10x10⟩ := hFArm
  -- Push F_eff -> FIFO2 (0xc32) + evSet 4 + G_eff pre (0xc34..0xc3e)
  have hJPF := coreIoExec_jal4_tgt 2 0xc32 .x1 (-170) 2 0xc34#32 0xb88#32 c10 im5
    c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt10 hnp10 hpc10
  let c11 : BioCoreState := { setSReg c10 .x1 0xc34#32 with pc := 0xb88#32 }
  obtain ⟨c12, hePF, hnt12, hnp12, hpc12, _, h12x2, _⟩ :=
    c2_push_fifo_exec 2 c11 im5 fEff hld5 hnt10 hnp10 rfl
      (by dsimp only [c11, setSReg, BioRegs.set]; rw [h10x10]; decide)
      (by dsimp only [c11, setSReg, BioRegs.set]; rw [h10x10]; decide)
      (by dsimp only [c11, setSReg, BioRegs.set]; rw [h10x10]; exact hrF5)
  dsimp only [c11, setSReg, BioRegs.set] at hpc12 h12x2
  have h12pc : c12.pc = 0xc34#32 := by rw [hpc12]; decide
  have h12sp : c12.regs.X2 = 0x0f38#32 := h12x2.trans h10sp
  have hcmd5 : im5.readWord ((0x0f38#32 + 192#32).extractLsb' 2 10) = cmd := by
    rw [hag45 _ (.inr (by decide))]; exact hcmd4
  have hFPost := coreIoExec_of_slBlock4 2 6 0xc34 c2MaddFPostOps c12 im5 []
    c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt12 hnp12 h12pc (by
      simp only [SLBlock4Pre, c2MaddFPostOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, h12sp, isLocalWordAddr]
      exact ⟨trivial, trivial, by decide, trivial, trivial, trivial, trivial⟩)
  have heFPost := hFPost.1
  dsimp only [evalSLBlock4, c2MaddFPostOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heFPost
  simp only [h12pc, h12sp, hcmd5, BitVec.zero_add,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from by decide,
    show (4#32 : BitVec 32).extractLsb' 0 24 = 4#24 from by decide,
    show (192 : Int64).toBitVec.setWidth 32 = 192#32 from by decide,
    show (68 : Int64).toBitVec.setWidth 32 = 68#32 from by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
    show (0xc34#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0xc40#32
      from by decide] at heFPost
  let c13 : BioCoreState := { c12 with pc := 0xc40#32, regs := { c12.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32 + 68#32, X11 := 0x0f38#32 + 32#32,
    X12 := 0x0f38#32 + 68#32, X14 := cmd } }
  have hBrG := coreIoExec_branch4_tgt 2 0xc40 2 .x14 .x0 12 4 0xc4c#32 0xc44#32 c13 im5
    c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt12 hnp12 rfl
  simp only [getSReg, BioRegs.get, c13, hcmdSlt] at hBrG
  have hrD5 : readWords im5 (0x0f38#32 + 32#32) 8 = dVals := by
    rw [readWords_eq_of_agreeOutside hag45 (by decide) (by decide) (.inl (by decide))]; exact hrD4
  have hrC5 : readWords im5 (0x0f38#32 + 68#32) 8 = cVals := by
    rw [readWords_eq_of_agreeOutside hag45 (by decide) (by decide) (.inl (by decide))]; exact hrC
  have hGArm : ∃ (c14 : BioCoreState) (im6 : Imem),
      CoreIoExec 2 ([(0xc40#32, .pure)] ++
        if neg then [(0xc4c#32, .pure)] ++ c2FeSubTr ++ [(0xc50#32, .pure)]
        else [(0xc44#32, .pure)] ++ c2FeAddTr ++ [(0xc48#32, .pure), (0xc4a#32, .pure)])
        (fun c im => c = c13 ∧ im = im5) (fun c im => c = c14 ∧ im = im6) ∧
      readWords im6 (0x0f38#32 + 68#32) 8 = gEff ∧
      imemAgreeOutside im5 im6 (0x0f38 / 4 + 17) (0x0f38 / 4 + 25) ∧
      coreImemLoaded 2 im6 ∧ c14.trapped = false ∧ c14.pendingWb = none ∧
      c14.pc = 0xc52#32 ∧ c14.regs.X2 = 0x0f38#32 ∧ c14.regs.X10 = 0x0f38#32 + 68#32 := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hBrG ⊢
      have hJA := coreIoExec_jal4_tgt 2 0xc44 .x1 (-3056) 4 0xc48#32 0x0054#32
        { c13 with pc := 0xc44#32 } im5
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hld5 hnt12 hnp12 rfl
      let c13a : BioCoreState :=
        { setSReg { c13 with pc := 0xc44#32 } .x1 0xc48#32 with pc := 0x0054#32 }
      obtain ⟨c13e, im6, heAdd, hrG, hag56, hld6, hnt13e, hnp13e, hpc13e, _, h13ex2, h13ex10⟩ :=
        c2_fe_add_exec c13a im5 dVals cVals hld5 hnt12 hnp12 rfl
          (by dsimp only [c13a, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13a, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13a, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13a, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13a, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13a, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13a, setSReg, BioRegs.set, c13]; decide)
          (.inr (.inr (by dsimp only [c13a, setSReg, BioRegs.set, c13]; decide)))
          (.inl rfl)
          (by dsimp only [c13a, setSReg, BioRegs.set, c13]; exact hrD5)
          (by dsimp only [c13a, setSReg, BioRegs.set, c13]; exact hrC5)
      dsimp only [c13a, setSReg, BioRegs.set, c13] at hrG hag56 hpc13e h13ex2 h13ex10
      have hNop := coreIoExec_of_slBlock4 2 1 0xc48 c2MaddNop2Ops c13e im6 []
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld6 hnt13e hnp13e
        (by rw [hpc13e]; decide) (by
          dsimp only [SLBlock4Pre, c2MaddNop2Ops, Mini4Pre, execMini4]
          trivial)
      have heNop := hNop.1
      simp only [show c13e.pc + 2#32 = 0xc4a#32 by rw [hpc13e]; decide] at heNop
      have hJ5 := coreIoExec_jal4_tgt 2 0xc4a .x0 8 2 0xc4c#32 0xc52#32
        { c13e with pc := 0xc4a#32 } im6
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hld6 hnt13e hnp13e rfl
      refine ⟨{ c13e with pc := 0xc52#32 }, im6, ?_, hrG, by simpa using hag56, hld6, hnt13e,
        hnp13e,
        rfl, h13ex2, h13ex10⟩
      exact coreIoExec_cast2 (by
          generalize c2FeAddTr = t
          simp only [List.append_assoc, List.cons_append, List.nil_append])
        ((((hBrG.trans hJA).trans heAdd).trans heNop).trans hJ5)
    · simp only [↓reduceIte] at hBrG ⊢
      have hJS := coreIoExec_jal4_tgt 2 0xc4c .x1 (-2884) 4 0xc50#32 0x0108#32
        { c13 with pc := 0xc4c#32 } im5
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hld5 hnt12 hnp12 rfl
      let c13s : BioCoreState :=
        { setSReg { c13 with pc := 0xc4c#32 } .x1 0xc50#32 with pc := 0x0108#32 }
      obtain ⟨c13e, im6, heSub, hrG, hag56, hld6, hnt13e, hnp13e, hpc13e, _, h13ex2, h13ex10⟩ :=
        c2_fe_sub_exec c13s im5 dVals cVals hld5 hnt12 hnp12 rfl
          (by dsimp only [c13s, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13s, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13s, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13s, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13s, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13s, setSReg, BioRegs.set, c13]; decide)
          (by dsimp only [c13s, setSReg, BioRegs.set, c13]; decide)
          (.inr (.inr (by dsimp only [c13s, setSReg, BioRegs.set, c13]; decide)))
          (.inl rfl)
          (by dsimp only [c13s, setSReg, BioRegs.set, c13]; exact hrD5)
          (by dsimp only [c13s, setSReg, BioRegs.set, c13]; exact hrC5)
      dsimp only [c13s, setSReg, BioRegs.set, c13] at hrG hag56 hpc13e h13ex2 h13ex10
      have hJ5 := coreIoExec_jal4_tgt 2 0xc50 .x0 2 2 0xc52#32 0xc52#32 c13e im6
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hld6 hnt13e hnp13e (by rw [hpc13e]; decide)
      refine ⟨{ c13e with pc := 0xc52#32 }, im6, ?_, hrG, by simpa using hag56, hld6, hnt13e,
        hnp13e,
        rfl, h13ex2, h13ex10⟩
      exact coreIoExec_cast2 (by
          generalize c2FeSubTr = t; simp only [List.cons_append, List.nil_append])
        (((hBrG.trans hJS).trans heSub).trans hJ5)
  obtain ⟨c14, im6, heGArm, hrG6, hag56, hld6, hnt14, hnp14, hpc14, h14sp, h14x10⟩ := hGArm
  -- Push G_eff -> FIFO3 (0xc52) + evSet 256 + fe_mul Z' = F_eff * G_eff
  have hJPG := coreIoExec_jal4_tgt 2 0xc52 .x1 (-186) 2 0xc54#32 0xb98#32 c14 im6
    c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    hld6 hnt14 hnp14 hpc14
  let c15 : BioCoreState := { setSReg c14 .x1 0xc54#32 with pc := 0xb98#32 }
  obtain ⟨c16, hePG, hnt16, hnp16, hpc16, _, h16x2, _⟩ :=
    c2_push_fifo_exec 3 c15 im6 gEff hld6 hnt14 hnp14 rfl
      (by dsimp only [c15, setSReg, BioRegs.set]; rw [h14x10]; decide)
      (by dsimp only [c15, setSReg, BioRegs.set]; rw [h14x10]; decide)
      (by dsimp only [c15, setSReg, BioRegs.set]; rw [h14x10]; exact hrG6)
  dsimp only [c15, setSReg, BioRegs.set] at hpc16 h16x2
  have h16pc : c16.pc = 0xc54#32 := by rw [hpc16]; decide
  have h16sp : c16.regs.X2 = 0x0f38#32 := h16x2.trans h14sp
  have hGPost := coreIoExec_of_slBlock4 2 5 0xc54 c2MaddGPostOps c16 im6 []
    c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld6 hnt16 hnp16 h16pc
    (by dsimp only [SLBlock4Pre, c2MaddGPostOps, Mini4Pre, execMini4]; trivial)
  have heGPost := hGPost.1
  dsimp only [evalSLBlock4, c2MaddGPostOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heGPost
  simp only [h16pc, h16sp, BitVec.zero_add, BitVec.add_zero,
    show (256 : Int64).toBitVec.setWidth 32 = 256#32 from by decide,
    show (256#32 : BitVec 32).extractLsb' 0 24 = 256#24 from by decide,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
    show (104 : Int64).toBitVec.setWidth 32 = 104#32 from by decide,
    show (68 : Int64).toBitVec.setWidth 32 = 68#32 from by decide,
    show (0xc54#32 : BitVec 32) + 4#32 + 2#32 + 4#32 + 4#32 + 4#32 =
      0xc66#32 from by decide] at heGPost
  let c17 : BioCoreState := { c16 with pc := 0xc66#32, regs := { c16.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32, X11 := 0x0f38#32 + 104#32, X12 := 0x0f38#32 + 68#32 } }
  have hJMul := coreIoExec_jal4_tgt 2 0xc66 .x1 (-2582) 4 0xc6a#32 0x0250#32 c17 im6
    c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    hld6 hnt16 hnp16 rfl
  let c18 : BioCoreState := { setSReg c17 .x1 0xc6a#32 with pc := 0x0250#32 }
  have hrF6 : readWords im6 (0x0f38#32 + 104#32) 8 = fEff := by
    rw [readWords_eq_of_agreeOutside hag56 (by decide) (by decide) (.inr (by decide))]; exact hrF5
  obtain ⟨c19, im7, heMul, hrZ7, hAg67, hld7, hnt19, hnp19, hpc19, _, h19x2, _⟩ :=
    fe_mul_exec_all 2 c18 im6 fEff gEff hld6 hnt16 hnp16
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; exact .inl (by decide))
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; exact .inl (by decide))
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; decide)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; exact .inl (by decide))
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; exact hrF6)
      (by dsimp only [c18, setSReg, BioRegs.set, c17]; exact hrG6)
  dsimp only [c18, setSReg, BioRegs.set, c17] at hrZ7 hAg67 hpc19 h19x2
  have hPres : ∀ w : BitVec 10, 0x0f38 / 4 + 36 ≤ w.toNat → w.toNat < 0x0f38 / 4 + 50 →
      im7.readWord w = im4.readWord w := fun w hlo hhi => by
    rw [hAg67 w (.inr (by simp only [BitVec.toNat_ofNat]; omega))
        (.inr (by simp only [BitVec.toNat_ofNat]; omega)),
      hag56 w (.inr (by omega)), hag45 w (.inr (by omega))]
  have hFull2 := ((heFPre.trans heFArm).trans ((hJPF.trans hePF).trans
    (heFPost.trans heGArm))).trans ((hJPG.trans hePG).trans ((heGPost.trans hJMul).trans heMul))
  exact (coreIoExec_cast2 (by
    generalize (if neg then [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++ [(0xc30#32, .pure)]
      else [(0xc24#32, .pure)] ++ c2FeSubTr ++ [(0xc28#32, .pure), (0xc2a#32, .pure)]) = t4
    generalize c2PushFifoTr 2 fEff = t5
    generalize (if neg then [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++ [(0xc50#32, .pure)]
      else [(0xc44#32, .pure)] ++ c2FeAddTr ++ [(0xc48#32, .pure), (0xc4a#32, .pure)]) = t6
    generalize c2PushFifoTr 3 gEff = t7
    generalize feMulTr 2 = t8
    simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]) hFull2).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
    subst hc; subst him
    refine ⟨hld7, hnt19, hnp19, by rw [hpc19]; decide, h19x2, hrZ7, ?_, ?_, ?_, ?_, ?_⟩
    · have hAgB : imemAgreeOutside im4 im (0x0f38 / 4 - 16) (0x0f38 / 4 + 34) := fun w hw => by
        rw [hAg67 w (hw.elim (fun h => .inl (by simp only [BitVec.toNat_ofNat]; omega))
              (fun h => .inr (by simp only [BitVec.toNat_ofNat]; omega)))
              (hw.elim (fun h => .inl (by simp only [BitVec.toNat_ofNat]; omega))
              (fun h => .inr (by simp only [BitVec.toNat_ofNat]; omega))),
          hag56 w (hw.elim (fun h => .inl (by omega)) (fun h => .inr (by omega))),
          hag45 w (hw.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))]
      rw [readWords_eq_of_agreeOutside hAgB (by decide) (by decide) (.inr (by decide))]
      exact hrB4
    · rw [hPres _ (by decide) (by decide)]; exact hit4
    · rw [hPres _ (by decide) (by decide)]; exact hcmd4
    · rw [hPres _ (by decide) (by decide)]; exact hra4
    · cases nextSpec with
      | none => trivial
      | some p =>
        dsimp only [c2MaddNextCmdProp] at hNext4 ⊢
        rw [hPres _ (by decide) (by decide)]; exact hNext4)

/-- **Core 2 `c2_madd` (`0x0bf4 -> ret`):** computes `D = 2*Z`, precomputes `next_cmd -> 188(sp)`
if `nextJ` is `some (nj, nh)`, pops `C <- FIFO2`, dispatches RTL-cycle-balanced `bltz a4` for
`F_eff -> FIFO2` (ev2) and `G_eff -> FIFO3` (ev8), multiplies `Z' = F_eff * G_eff -> 0(sp)`,
and waits `ev4, ev5` (plus `ev3` if `isHi`). Preserves `sp = 0x0f38`, `b[0..8]` at `144(sp)`,
and `iter` at `180(sp)`. -/
theorem c2_madd_exec (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (nextSpec : Option (Nat × Fin 2)) (hNext : ∀ p, nextSpec = some p → p.1 < 22)
    (zVals cVals bs : List (BitVec 32)) (hcl : cVals.length = 8) (hbs : bs.length = 9)
    (raRet : BitVec 32) (iterW : BitVec 32) :
    let cmd := (if neg then 0x80000000#32 else 0#32) |||
      BitVec.ofNat 32 (32 * (32 * h.val + idx.val))
    let dVals := pfDbl8 zVals
    let fEff := if neg then pfAdd8 dVals cVals else pfSub8 dVals cVals
    let gEff := if neg then pfSub8 dVals cVals else pfAdd8 dVals cVals
    let zNext := reduce512_8 (win4Mul16 fEff gEff)
    let hasNext := nextSpec.isSome
    let nextIsHi := match nextSpec with | some (_, nh) => nh.val = 1 | none => false
    let nextJWord : BitVec 32 := match nextSpec with
      | some (nj, _) => BitVec.ofNat 32 nj
      | none => 0xffffffff#32
    let nextHWord : BitVec 32 := match nextSpec with
      | some (_, nh) => BitVec.ofNat 32 nh.val
      | none => 1#32
    CoreIoExec 2 (c2MaddTr neg (h.val = 1) hasNext nextIsHi zVals cVals)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xbf4#32 ∧ c.regs.X1 = raRet ∧ c.regs.X2 = 0x0f38#32 ∧
        c.regs.X10 = cmd ∧ c.regs.X11 = nextJWord ∧ c.regs.X12 = nextHWord ∧
        readWords im 0x0f38#32 8 = zVals ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = iterW)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = raRet &&& ~~~1#32 ∧ c.regs.X1 = raRet ∧ c.regs.X2 = 0x0f38#32 ∧
        readWords im 0x0f38#32 8 = zNext ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = iterW ∧
        (match nextSpec with
         | some (nj, nh) =>
           im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = c2CmdOfWords bs nh nj
         | none => True)) := by
  intro cmd dVals fEff gEff zNext hasNext nextIsHi nextJWord nextHWord
  let nextCmdProp := c2MaddNextCmdProp nextSpec bs
  let midInv := c2MaddMidInv nextSpec zNext bs iterW cmd raRet
  have hPartA :=
    (c2_madd_partA1_exec nextSpec hNext zVals cVals bs hcl hbs cmd raRet iterW).trans
      (c2_madd_partA2_exec h idx neg nextSpec dVals cVals bs raRet iterW)
  -- Part B: barriers (wait ev4=16, wait ev5=32, optional wait ev3=8) + lw ra + ret
  have hW16 : CoreIoExec 2 ([(0xc6a#32, .pure), (0xc6c#32, .pure)] ++ c2WaitEvTr 16#32)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc6a#32 ∧ midInv c im)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc6e#32 ∧ midInv c im) :=
    c2_wait_call_exec 0xc6a 0xc6c (-380) 2 16#32 c2MaddW16Ops
      c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl (by decide) (by decide)
      c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide) (by decide) (by decide) (by decide) (fun _ _ _ h => h)
  have hW32 : CoreIoExec 2 ([(0xc6e#32, .pure), (0xc72#32, .pure)] ++ c2WaitEvTr 32#32)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc6e#32 ∧ midInv c im)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc74#32 ∧ midInv c im) :=
    c2_wait_call_exec 0xc6e 0xc72 (-386) 4 32#32 c2MaddW32Ops
      c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl (by decide)
      (by decide) c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide) (by decide) (by decide) (by decide) (fun _ _ _ h => h)
  have hHiWait : CoreIoExec 2
      (purePcs ([0xc74, 0xc76, 0xc7a].map (BitVec.ofNat 32)) ++
        if h.val = 1 then [(0xc7c#32, .pure), (0xc7e#32, .pure)] ++ c2WaitEvTr 8#32 else [])
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc74#32 ∧ midInv c im)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc80#32 ∧ midInv c im) := by
    have hChk : CoreIoExec 2 (purePcs ([0xc74, 0xc76, 0xc7a].map (BitVec.ofNat 32)))
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xc74#32 ∧ midInv c im)
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if h.val = 1 then 0xc7c#32 else 0xc80#32) ∧ midInv c im) := by
      refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hM⟩ => ?_
      have h1 := coreIoExec_of_slBlock4 2 2 0xc74 c2MaddHiChkOps c0 im0 []
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hload hnt hnp hpc (by
          simp only [SLBlock4Pre, c2MaddHiChkOps, Mini4Pre, getSReg, BioRegs.get, hM.1,
            isLocalWordAddr]
          exact ⟨by decide, trivial, trivial⟩)
      have he1 := h1.1
      dsimp only [evalSLBlock4, c2MaddHiChkOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at he1
      have hAnd : cmd &&& (1024 : Int64).toBitVec.setWidth 32 =
          if h.val = 1 then 1024#32 else 0#32 := by
        dsimp only [cmd]
        rw [show (1024 : Int64).toBitVec.setWidth 32 = 1024#32 from by decide,
          BitVec.and_or_distrib_right]
        have hHi0 : (if neg then 0x80000000#32 else 0#32) &&& 1024#32 = 0#32 := by
          cases neg <;> decide
        rw [hHi0, BitVec.zero_or]
        have hall : ∀ (hv : Fin 2) (iv : Fin 32),
            BitVec.ofNat 32 (32 * (32 * hv.val + iv.val)) &&& 1024#32 =
              if hv.val = 1 then 1024#32 else 0#32 := by decide
        exact hall h idx
      simp only [hpc, hM.1, show (192 : Int64).toBitVec.setWidth 32 = 192#32 from by decide,
        hM.2.2.2.2.1, hAnd, show (0xc74#32 : BitVec 32) + 2#32 + 4#32 =
          0xc7a#32 from by decide] at he1
      let c1 : BioCoreState := { c0 with pc := 0xc7a#32, regs := { c0.regs with
        X2 := 0x0f38#32, X14 := if h.val = 1 then 1024#32 else 0#32 } }
      have hBr := coreIoExec_branch4_tgt 2 0xc7a 0 .x14 .x0 6 2 0xc80#32 0xc7c#32 c1 im0
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by decide) (by decide) hload hnt hnp rfl
      exact (he1.trans hBr).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
        subst hc; subst him
        refine ⟨hload, hnt, hnp, ?_, ⟨rfl, hM.2⟩⟩
        rcases h with ⟨hv, hlt⟩
        have hv01 : hv = 0 ∨ hv = 1 := by omega
        rcases hv01 with rfl | rfl <;> simp [getSReg, BioRegs.get, c1])
    rcases h with ⟨hv, hlt⟩
    have hv01 : hv = 0 ∨ hv = 1 := by omega
    rcases hv01 with rfl | rfl
    · simpa using hChk
    · have hW8 := c2_wait_call_exec 0xc7c 0xc7e (-398) 2 8#32 c2MaddW8Ops
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
        (by decide) (by decide)
        c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by decide) (by decide) (by decide) (by decide) (Inv := midInv) (fun _ _ _ h => h)
      simpa using hChk.trans hW8
  have hRet : CoreIoExec 2 (purePcs ([0xc80, 0xc82].map (BitVec.ofNat 32)))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xc80#32 ∧ midInv c im)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = raRet &&& ~~~1#32 ∧ c.regs.X1 = raRet ∧ c.regs.X2 = 0x0f38#32 ∧
        readWords im 0x0f38#32 8 = zNext ∧ readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = iterW ∧ nextCmdProp im) := by
    refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hM⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 2 1 0xc80 c2MaddRetOps c0 im0 []
      c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hload hnt hnp hpc (by
        simp only [SLBlock4Pre, c2MaddRetOps, Mini4Pre, getSReg, BioRegs.get, hM.1, isLocalWordAddr]
        exact ⟨by decide, trivial⟩)
    have he1 := h1.1
    dsimp only [evalSLBlock4, c2MaddRetOps, execMini4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at he1
    simp only [hpc, hM.1, show (196 : Int64).toBitVec.setWidth 32 = 196#32 from by decide,
      hM.2.2.2.2.2.1, show (0xc80#32 : BitVec 32) + 2#32 = 0xc82#32 from by decide] at he1
    let c1 : BioCoreState := { c0 with pc := 0xc82#32, regs := { c0.regs with
      X1 := raRet, X2 := 0x0f38#32 } }
    have hR := coreIoExec_jalr4 2 0xc82 .x1 c1 im0
      c2Madd_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hload hnt hnp rfl
    exact (he1.trans hR).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
      subst hc; subst him
      exact ⟨hload, hnt, hnp, rfl, rfl, rfl, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.2.2⟩)
  have hAll := (((hPartA.trans hW16).trans hW32).trans hHiWait).trans hRet
  refine (coreIoExec_cast2 ?_ hAll).conseq
    (fun c im h => by cases nextSpec <;> exact h)
    (fun c im h => by cases nextSpec <;> exact h)
  dsimp only [c2MaddTr, dVals, fEff, gEff]
  generalize c2FeDblTr = t1
  generalize c2PopX18Tr cVals = t2
  generalize c2FeAddTr = t3
  generalize c2FeSubTr = t4
  generalize c2PushFifoTr 2
    (if neg then pfAdd8 (pfDbl8 zVals) cVals else pfSub8 (pfDbl8 zVals) cVals) = t5
  generalize c2PushFifoTr 3
    (if neg then pfSub8 (pfDbl8 zVals) cVals else pfAdd8 (pfDbl8 zVals) cVals) = t6
  generalize feMulTr 2 = t7
  generalize c2WaitEvTr 16#32 = t8
  generalize c2WaitEvTr 32#32 = t9
  generalize c2WaitEvTr 8#32 = t10
  simp only [List.append_assoc, decide_eq_true_eq]
  cases nextSpec <;> rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

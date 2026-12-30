/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSafeGcdMath
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Certified Core 2 `sg_update_de_p` (`Ecdh4Bio.SubrDePC2`)

Verified execution & exact modular arithmetic proofs for Core 2's `sg_update_de_p` (`0x0ca8`):
1. `jalX26S_exec` & `jrX26S_exec`: single-step rules for `jal x26, ofs` and `jr x26`.
2. `.Lde_mac8` (`c2@0x0c60`): alias-safe 8-limb signed MAC `out + 2^256 * Q = u*d + v*e`, `|Q| ≤
2^30`.
3. `.Lde_p_fold` (`c2@0x0cb8`): 8-limb P-256 reduction fold `out' + 2^256 * Q' = out + Q * (2^256 -
p256)`.
4. `sgUpdateDeP_c2_exec` (`c2@0x0ca8`): `.Lde_mac8` + 2× `.Lde_p_fold` -> `out' ∈ [0, 2^256)` with
   `(out'.val : Int) % p256 = (u.toInt * d.val + v.toInt * e.val) % p256`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_even_and_not1)

@[expose] public section



/-! ## 1. `jal x26` & `jr x26` Single-Step Rules -/

noncomputable def checkJrX26At (cid : CoreId) (pc sz : Nat) : Bool :=
  checkCtrlAt cid pc sz fun op =>
    match op with
    | .JALR rd rs1 (.int64 ofs) => rd == .x0 && rs1 == .x26 && ofs == 0
    | _ => false

private theorem stepClean_jrX26 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {sz : Nat} :
    stepCoreCleanOp cid c sh env (.JALR .x0 .x26 (.int64 0)) sz =
      ({ c with pc := c.gpioMask &&& ~~~1#32 }, sh, .stepped) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg1 c sh (op := .JALR .x0 .x26 (.int64 0)) rfl rfl
  have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .JALR .x0 .x26 (.int64 0)) rfl rfl
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
    opArchRd, bioDestReg, isFenceOp, Config.bits, Xlen.bits]
  simp only [hg1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  rfl

theorem coreObsIoExec_jrX26 {cid : CoreId} {pc sz : Nat}
    (hchk : checkJrX26At cid pc sz = true)
    {P Q : BioCoreState → Imem → Prop}
    (hpre : ∀ c im, P c im →
      coreImemLoaded cid im ∧ c.pc = BitVec.ofNat 32 pc ∧
      c.trapped = false ∧ c.pendingWb = none ∧
      Q { c with pc := c.gpioMask &&& ~~~1#32 } im) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)] P Q := by
  unfold checkJrX26At at hchk
  rcases ctrlDecoded_of_checkCtrlAt hchk with ⟨_, _, d, hwf, hng, hsz, hop, hdec⟩
  have hopEq : d.instr.op = .JALR .x0 .x26 (.int64 0) := by
    cases h : d.instr.op <;> rw [h] at hop <;> try cases hop
    rename_i r1 r2 ce
    cases ce with
    | int64 o =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hop
      rw [reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2]
    | _ => cases hop
  refine .step (fun c im sh hp him => ?_) (.nil fun _ _ h => h)
  rcases hpre c im hp with ⟨hload, hpc, hnt, hnp, hq⟩
  have ⟨hbd, hma0⟩ := hdec (him ▸ hload) hpc
  have hstep : ∀ env : BioCoreEnv,
      stepCore cid c sh env = ({ c with pc := c.gpioMask &&& ~~~1#32 }, sh, .stepped) :=
    fun env => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbd hwf, hopEq, hsz]
      exact stepClean_jrX26
  refine ⟨hpc, hnt, bioCoreMemAccess_none_of_spec hnt hma0,
    noQuantumAccess_of_stepped (hstep { quantum := false }),
    noGpioAccess_of_decoded hnt hnp hbd hng,
    fun env => ⟨{ c with pc := c.gpioMask &&& ~~~1#32 }, im, ?_, fun _ _ _ => by rw [him], hq⟩⟩
  have hsh : { sh with imems := sh.imems.set cid im } = sh := by
    rw [← him, vec4_set_get_self]
  rw [hstep env, hsh]

theorem jrX26S_exec {cid : CoreId} {pc sz : Nat}
    (hjr : checkJrX26At cid pc sz = true)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)]
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 => c0 = r.toCore (r.x26 &&& ~~~1#32) ∧ im0 = im) :=
  coreObsIoExec_jrX26 hjr fun c0 im0 ⟨hc, him⟩ => by
    subst hc him
    exact ⟨hload, rfl, rfl, rfl, rfl, rfl⟩

theorem jalX26S_exec {cid : CoreId} {pc : Nat} {ofs : Int64} {sz : Nat}
    (hjal : checkJalAt cid pc .x26 ofs sz = true)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im)
    {tgtPc : Nat}
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 tgtPc)
    (hlink : (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = BitVec.ofNat 32 (pc + sz)) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)]
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 =>
        c0 = ({ r with x26 := BitVec.ofNat 32 (pc + sz) }).toCore (BitVec.ofNat 32 tgtPc) ∧
        im0 = im) :=
  coreObsIoExec_jal hjal fun c0 im0 ⟨hc, him⟩ => by
    subst hc him
    refine ⟨hload, rfl, rfl, rfl, ?_, rfl⟩
    rw [htgt, hlink]
    simp only [show (Reg.x26 : Reg) ≠ .x0 by decide, ↓reduceIte]
    rfl

/-! ## 2. Binary Certificates & Traces for `.Lde_mac8`, `.Lde_p_fold`, `sg_update_de_p` -/

def deMacInitBlk : List (Nat × MiniOp4 × Nat) :=
  [(0x0c60, .imm .addi .t0 .x0 0, 2),
   (0x0c62, .imm .addi .t1 .x0 8, 2),
   (0x0c64, .imm .addi .t2 .a0 0, 4)]

noncomputable def deMacLpBlk1 : List (Nat × MiniOp4 × Nat) :=
  [(0x0c68, .lw .a3 .a1 0, 2),
   (0x0c6a, .lw .a4 .a2 0, 2),
   (0x0c6c, .bin .mul .a5 .s0 .a3, 4),
   (0x0c70, .bin .mulhsu .gp .s0 .a3, 4),
   (0x0c74, .bin .mul .a3 .s1 .a4, 4),
   (0x0c78, .bin .mulhsu .tp .s1 .a4, 4)]

def deMacLpBlk2 : List (Nat × MiniOp4 × Nat) :=
  [(0x0c7c, .bin .add .a5 .a5 .a3, 2),
   (0x0c7e, .imm .addi .a1 .a1 4, 2),
   (0x0c80, .bin .sltu .a3 .a5 .a3, 4),
   (0x0c84, .bin .add .a5 .a5 .t0, 2),
   (0x0c86, .imm .addi .a2 .a2 4, 2),
   (0x0c88, .bin .sltu .a4 .a5 .t0, 4),
   (0x0c8c, .imm .srai .t0 .t0 31, 4)]

noncomputable def deMacLpBlk3 : List (Nat × MiniOp4 × Nat) :=
  [(0x0c90, .bin .add .gp .gp .tp, 2),
   (0x0c92, .bin .add .t0 .t0 .gp, 2),
   (0x0c94, .bin .add .t0 .t0 .a3, 2),
   (0x0c96, .bin .add .t0 .t0 .a4, 2),
   (0x0c98, .sw .a5 .t2 0, 4),
   (0x0c9c, .imm .addi .t2 .t2 4, 2),
   (0x0c9e, .imm .addi .t1 .t1 (-1), 2)]

noncomputable def deFoldL0Blk : List (Nat × MiniOp4 × Nat) :=
  [(0x0cb8, .imm .srai .gp .t0 31, 4),
   (0x0cbc, .bin .sub .a5 .x0 .t0, 4),
   (0x0cc0, .imm .srai .tp .a5 31, 4),
   (0x0cc4, .lw .a3 .a0 0, 2),
   (0x0cc6, .bin .add .a3 .a3 .t0, 2),
   (0x0cc8, .bin .sltu .a4 .a3 .t0, 4),
   (0x0ccc, .bin .add .t1 .gp .a4, 4),
   (0x0cd0, .sw .a3 .a0 0, 4)]

noncomputable def deFoldPropBlk (pc : Nat) (off : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc,      .imm .srai .t2 .t1 31, 4),
   (pc + 4,  .lw .a3 .a0 off, 2),
   (pc + 6,  .bin .add .a3 .a3 .t1, 2),
   (pc + 8,  .bin .sltu .a4 .a3 .t1, 4),
   (pc + 12, .bin .add .t1 .t2 .a4, 4),
   (pc + 16, .sw .a3 .a0 off, 4)]

noncomputable def deFoldSubQBlk (pc : Nat) (off : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc,      .imm .srai .t2 .t1 31, 4),
   (pc + 4,  .lw .a3 .a0 off, 2),
   (pc + 6,  .bin .add .a3 .a3 .t1, 2),
   (pc + 8,  .bin .sltu .a4 .a3 .t1, 4),
   (pc + 12, .bin .add .t1 .t2 .a4, 4),
   (pc + 16, .bin .add .a3 .a3 .a5, 4),
   (pc + 20, .bin .sltu .a4 .a3 .a5, 4),
   (pc + 24, .bin .add .t1 .t1 .tp, 2),
   (pc + 26, .bin .add .t1 .t1 .a4, 2),
   (pc + 28, .sw .a3 .a0 off, 4)]

noncomputable def deFoldL7Blk : List (Nat × MiniOp4 × Nat) :=
  [(0x0d64, .imm .srai .t2 .t1 31, 4),
   (0x0d68, .lw .a3 .a0 28, 2),
   (0x0d6a, .bin .add .a3 .a3 .t1, 2),
   (0x0d6c, .bin .sltu .a4 .a3 .t1, 4),
   (0x0d70, .bin .add .t1 .t2 .a4, 4),
   (0x0d74, .bin .add .a3 .a3 .t0, 4),
   (0x0d78, .bin .sltu .a4 .a3 .t0, 4),
   (0x0d7c, .bin .add .t1 .t1 .gp, 4),
   (0x0d80, .bin .add .t0 .t1 .a4, 4),
   (0x0d84, .sw .a3 .a0 28, 4)]

noncomputable def checkDeMac8C2 : Bool :=
  (decodeSLBlock4 2 0x0c60 3 == some deMacInitBlk) &&
  (decodeSLBlock4 2 0x0c68 6 == some deMacLpBlk1) &&
  (decodeSLBlock4 2 0x0c7c 7 == some deMacLpBlk2) &&
  (decodeSLBlock4 2 0x0c90 7 == some deMacLpBlk3) &&
  checkBranchAt 2 0x0ca0 1 .t1 .x0 (-56) 4 &&
  checkJrX26At 2 0x0ca4 2

noncomputable def checkDePFoldC2 : Bool :=
  (decodeSLBlock4 2 0x0cb8 8 == some deFoldL0Blk) &&
  (decodeSLBlock4 2 0x0cd4 6 == some (deFoldPropBlk 0x0cd4 4)) &&
  (decodeSLBlock4 2 0x0ce8 6 == some (deFoldPropBlk 0x0ce8 8)) &&
  (decodeSLBlock4 2 0x0cfc 10 == some (deFoldSubQBlk 0x0cfc 12)) &&
  (decodeSLBlock4 2 0x0d1c 6 == some (deFoldPropBlk 0x0d1c 16)) &&
  (decodeSLBlock4 2 0x0d30 6 == some (deFoldPropBlk 0x0d30 20)) &&
  (decodeSLBlock4 2 0x0d44 10 == some (deFoldSubQBlk 0x0d44 24)) &&
  (decodeSLBlock4 2 0x0d64 10 == some deFoldL7Blk) &&
  checkJrX26At 2 0x0d88 2

noncomputable def checkSgUpdateDePC2 : Bool :=
  checkJalAt 2 0x0ca8 .x26 (-72) 4 &&
  checkJalAt 2 0x0cac .x26 12 4 &&
  checkJalAt 2 0x0cb0 .x26 8 4 &&
  checkRetAt 2 0x0cb4 2

theorem c2_deMac8_cert : checkDeMac8C2 = true := by decide +kernel
theorem c2_dePFold_cert : checkDePFoldC2 = true := by decide +kernel
theorem c2_sgUpdateDeP_cert : checkSgUpdateDePC2 = true := by decide +kernel

def deMacLpIterTrace (outPtr dPtr ePtr : BitVec 32) (k : Nat) : List CoreStepSpec :=
  [(0x0c68#32, some (false, dPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
   (0x0c6a#32, some (false, ePtr + BitVec.ofNat 32 (4 * k), 4), .pure),
   (0x0c6c#32, none, .pure), (0x0c70#32, none, .pure), (0x0c74#32, none, .pure),
   (0x0c78#32, none, .pure), (0x0c7c#32, none, .pure), (0x0c7e#32, none, .pure),
   (0x0c80#32, none, .pure), (0x0c84#32, none, .pure), (0x0c86#32, none, .pure),
   (0x0c88#32, none, .pure), (0x0c8c#32, none, .pure), (0x0c90#32, none, .pure),
   (0x0c92#32, none, .pure), (0x0c94#32, none, .pure), (0x0c96#32, none, .pure),
   (0x0c98#32, some (true, outPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
   (0x0c9c#32, none, .pure), (0x0c9e#32, none, .pure), (0x0ca0#32, none, .pure)]

def deMacLpTrace (outPtr dPtr ePtr : BitVec 32) (k : Nat) : Nat → List CoreStepSpec
  | 0 => []
  | rem + 1 => deMacLpIterTrace outPtr dPtr ePtr k ++ deMacLpTrace outPtr dPtr ePtr (k + 1) rem

def deMac8C2Trace (outPtr dPtr ePtr : BitVec 32) : List CoreStepSpec :=
  [(0x0c60#32, none, .pure), (0x0c62#32, none, .pure), (0x0c64#32, none, .pure)] ++
  deMacLpTrace outPtr dPtr ePtr 0 8 ++ [(0x0ca4#32, none, .pure)]

def deFoldPropTrace (pc : Nat) (a : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 pc, none, .pure),
   (BitVec.ofNat 32 (pc + 4), some (false, a, 4), .pure),
   (BitVec.ofNat 32 (pc + 6), none, .pure), (BitVec.ofNat 32 (pc + 8), none, .pure),
   (BitVec.ofNat 32 (pc + 12), none, .pure),
   (BitVec.ofNat 32 (pc + 16), some (true, a, 4), .pure)]

def deFoldSubQTrace (pc : Nat) (a : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 pc, none, .pure),
   (BitVec.ofNat 32 (pc + 4), some (false, a, 4), .pure),
   (BitVec.ofNat 32 (pc + 6), none, .pure), (BitVec.ofNat 32 (pc + 8), none, .pure),
   (BitVec.ofNat 32 (pc + 12), none, .pure), (BitVec.ofNat 32 (pc + 16), none, .pure),
   (BitVec.ofNat 32 (pc + 20), none, .pure), (BitVec.ofNat 32 (pc + 24), none, .pure),
   (BitVec.ofNat 32 (pc + 26), none, .pure),
   (BitVec.ofNat 32 (pc + 28), some (true, a, 4), .pure)]

def dePFoldC2Trace (outPtr : BitVec 32) : List CoreStepSpec :=
  [(0x0cb8#32, none, .pure), (0x0cbc#32, none, .pure), (0x0cc0#32, none, .pure),
   (0x0cc4#32, some (false, outPtr, 4), .pure), (0x0cc6#32, none, .pure),
   (0x0cc8#32, none, .pure), (0x0ccc#32, none, .pure),
   (0x0cd0#32, some (true, outPtr, 4), .pure)] ++
  deFoldPropTrace 0x0cd4 (outPtr + 4#32) ++
  deFoldPropTrace 0x0ce8 (outPtr + 8#32) ++
  deFoldSubQTrace 0x0cfc (outPtr + 12#32) ++
  deFoldPropTrace 0x0d1c (outPtr + 16#32) ++
  deFoldPropTrace 0x0d30 (outPtr + 20#32) ++
  deFoldSubQTrace 0x0d44 (outPtr + 24#32) ++
  [(0x0d64#32, none, .pure), (0x0d68#32, some (false, outPtr + 28#32, 4), .pure),
   (0x0d6a#32, none, .pure), (0x0d6c#32, none, .pure), (0x0d70#32, none, .pure),
   (0x0d74#32, none, .pure), (0x0d78#32, none, .pure), (0x0d7c#32, none, .pure),
   (0x0d80#32, none, .pure), (0x0d84#32, some (true, outPtr + 28#32, 4), .pure),
   (0x0d88#32, none, .pure)]

def sgUpdateDePC2Trace (outPtr dPtr ePtr : BitVec 32) : List CoreStepSpec :=
  [(0x0ca8#32, none, .pure)] ++ deMac8C2Trace outPtr dPtr ePtr ++
  [(0x0cac#32, none, .pure)] ++ dePFoldC2Trace outPtr ++
  [(0x0cb0#32, none, .pure)] ++ dePFoldC2Trace outPtr ++
  [(0x0cb4#32, none, .pure)]

/-! ## 3. Helper Lemmas for `.Lde_mac8` and `.Lde_p_fold` -/

private theorem fe8_val_eq_natLimbs8 (im : Imem) (ptr : BitVec 32) :
    (imemReadFe8 im ptr).val = imemReadNatLimbs im ptr 8 := by
  unfold imemReadFe8 Fe8.val
  simp only [imemReadNatLimbs, Nat.mul_zero, BitVec.add_zero, Nat.zero_add,
    Nat.pow_zero, Nat.one_mul]

private theorem bv32_signed_add1_arith (x c : BitVec 32) (hc : -4 ≤ c.toInt ∧ c.toInt ≤ 4) :
    let y := x + c
    let cout := c.sshiftRight 31 + (if y.ult c then 1#32 else 0#32)
    (y.toNat : Int) + 2 ^ 32 * cout.toInt = (x.toNat : Int) + c.toInt ∧
    (-1 ≤ cout.toInt ∧ cout.toInt ≤ 1) := by
  dsimp only
  have ha := bv32_add_carry_int x c
  have hs := bv32_srai31_int c
  have hx := x.isLt
  have hy := (x + c).isLt
  have hcn := c.isLt
  let k := if (x + c).ult c then 1#32 else 0#32
  have hk : k.toInt = (k.toNat : Int) ∧ (0 : Int) ≤ k.toNat ∧ (k.toNat : Int) ≤ 1 := by
    dsimp only [k]
    split <;> decide
  have hsB : -1 ≤ (c.sshiftRight 31).toInt ∧ (c.sshiftRight 31).toInt ≤ 0 := by omega
  have hadd := bv32_toInt_add_of_bounds (a := c.sshiftRight 31) (b := k) (by omega) (by omega)
  change ((x + c).toNat : Int) + 2 ^ 32 * (c.sshiftRight 31 + k).toInt = (x.toNat : Int) + c.toInt ∧
    (-1 ≤ (c.sshiftRight 31 + k).toInt ∧ (c.sshiftRight 31 + k).toInt ≤ 1)
  have ha' : ((x + c).toNat : Int) + 2 ^ 32 * (k.toNat : Int) = (x.toNat : Int) + (c.toNat : Int) :=
    ha
  rw [hadd, hk.1]
  omega

private theorem bv32_signed_add2_arith (x c q : BitVec 32)
    (hc : -4 ≤ c.toInt ∧ c.toInt ≤ 4) (hq : -(2 ^ 30 : Int) ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30) :
    let y1 := x + c
    let c1 := c.sshiftRight 31 + (if y1.ult c then 1#32 else 0#32)
    let y2 := y1 + q
    let c2 := c1 + q.sshiftRight 31 + (if y2.ult q then 1#32 else 0#32)
    (y2.toNat : Int) + 2 ^ 32 * c2.toInt = (x.toNat : Int) + c.toInt + q.toInt ∧
    (-2 ≤ c2.toInt ∧ c2.toInt ≤ 2) := by
  dsimp only
  have ⟨h1, hc1B⟩ := bv32_signed_add1_arith x c hc
  have ha2 := bv32_add_carry_int (x + c) q
  have hsq := bv32_srai31_int q
  have hx := x.isLt
  have hy2 := (x + c + q).isLt
  have hqn := q.isLt
  let k2 := if (x + c + q).ult q then 1#32 else 0#32
  have hk2 : k2.toInt = (k2.toNat : Int) ∧ (0 : Int) ≤ k2.toNat ∧ (k2.toNat : Int) ≤ 1 := by
    dsimp only [k2]
    split <;> decide
  have hsqB : -1 ≤ (q.sshiftRight 31).toInt ∧ (q.sshiftRight 31).toInt ≤ 0 := by omega
  let c1 := c.sshiftRight 31 + (if (x + c).ult c then 1#32 else 0#32)
  have hc1B' : -1 ≤ c1.toInt ∧ c1.toInt ≤ 1 := hc1B
  have h1' : ((x + c).toNat : Int) + 2 ^ 32 * c1.toInt = (x.toNat : Int) + c.toInt := h1
  have hadd1 := bv32_toInt_add_of_bounds (a := c1) (b := q.sshiftRight 31) (by omega) (by omega)
  have hadd2 := bv32_toInt_add_of_bounds (a := c1 + q.sshiftRight 31) (b :=
    k2) (by omega) (by omega)
  change ((x + c + q).toNat : Int) + 2 ^ 32 * (c1 + q.sshiftRight 31 + k2).toInt =
      (x.toNat : Int) + c.toInt + q.toInt ∧
    (-2 ≤ (c1 + q.sshiftRight 31 + k2).toInt ∧ (c1 + q.sshiftRight 31 + k2).toInt ≤ 2)
  rw [hadd2, hadd1, hk2.1]
  have ha2' : ((x + c + q).toNat : Int) + 2 ^ 32 * (k2.toNat : Int) = ((x + c).toNat : Int) +
    (q.toNat : Int) := ha2
  omega

private theorem bv32_neg_toInt_of_bound (q : BitVec 32)
    (hq : -(2 ^ 30 : Int) ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30) :
    (0#32 - q).toInt = -q.toInt := by
  rw [BitVec.toInt_sub, show (0#32 : BitVec 32).toInt = 0 from rfl, Int.zero_sub, Int.bmod_def]
  split <;> omega

private theorem le4_of_le1 {a : Int} (h : -1 ≤ a ∧ a ≤ 1) : -4 ≤ a ∧ a ≤ 4 := by omega
private theorem le4_of_le2 {a : Int} (h : -2 ≤ a ∧ a ≤ 2) : -4 ≤ a ∧ a ≤ 4 := by omega
private theorem neg_le30_of_natAbs {a : Int} (h : a.natAbs ≤ 2 ^ 30) :
    -(2 ^ 30 : Int) ≤ a ∧ a ≤ 2 ^ 30 := by omega
private theorem neg_le30_neg {a : Int} (h : a.natAbs ≤ 2 ^ 30) :
    -(2 ^ 30 : Int) ≤ -a ∧ -a ≤ 2 ^ 30 := by omega

private theorem dePFold_telescope_int {x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7
    c1 c2 c3 c4 c5 c6 c7 c8 q : Int}
    (e0 : y0 + 2 ^ 32 * c1 = x0 + q) (e1 : y1 + 2 ^ 32 * c2 = x1 + c1)
    (e2 : y2 + 2 ^ 32 * c3 = x2 + c2) (e3 : y3 + 2 ^ 32 * c4 = x3 + c3 - q)
    (e4 : y4 + 2 ^ 32 * c5 = x4 + c4) (e5 : y5 + 2 ^ 32 * c6 = x5 + c5)
    (e6 : y6 + 2 ^ 32 * c7 = x6 + c6 - q) (e7 : y7 + 2 ^ 32 * c8 = x7 + c7 + q) :
    (y0 + 2 ^ 32 * y1 + 2 ^ 64 * y2 + 2 ^ 96 * y3 + 2 ^ 128 * y4 + 2 ^ 160 * y5 +
      2 ^ 192 * y6 + 2 ^ 224 * y7) + 2 ^ 256 * c8 =
    (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 + 2 ^ 128 * x4 + 2 ^ 160 * x5 +
      2 ^ 192 * x6 + 2 ^ 224 * x7) + q * (1 - 2 ^ 96 - 2 ^ 192 + 2 ^ 224) := by
  omega

private theorem deMac_inv_step {outPrev a5 t0Prev t0' Dk Ek u dk v ek P : Int}
    (hInv : outPrev + P * t0Prev = u * Dk + v * Ek)
    (hMac : a5 + 2 ^ 32 * t0' = t0Prev + u * dk + v * ek) :
    (outPrev + P * a5) + P * 2 ^ 32 * t0' = u * (Dk + P * dk) + v * (Ek + P * ek) := by
  have h1 : P * (a5 + 2 ^ 32 * t0') = P * (t0Prev + u * dk + v * ek) := congrArg (P * ·) hMac
  rw [Int.mul_add, Int.mul_add, Int.mul_add, ← Int.mul_assoc P (2 ^ 32),
    show P * (u * dk) = u * (P * dk) by rw [← Int.mul_assoc, Int.mul_comm P u, Int.mul_assoc],
    show P * (v * ek) = v * (P * ek) by rw [← Int.mul_assoc, Int.mul_comm P v, Int.mul_assoc]] at h1
  rw [Int.mul_add, Int.mul_add]
  omega

/-- Certified execution of `.Lde_mac8` (`c2@0x0c60`, returning via `jr x26`). -/
private theorem deMac8_c2_exec {r₀ : SRegs} {im₀ : Imem} {outPtr dPtr ePtr u v : BitVec 32}
    (hload : coreImemLoaded 2 im₀)
    (ha0 : r₀.a0 = outPtr) (ha1 : r₀.a1 = dPtr) (ha2 : r₀.a2 = ePtr)
    (hs0 : r₀.s0 = u) (hs1 : r₀.s1 = v)
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hdLoc : isLocalWordAddr dPtr ∧ dPtr.toNat + 32 ≤ 0x1000)
    (heLoc : isLocalWordAddr ePtr ∧ ePtr.toNat + 32 ≤ 0x1000)
    (hdAlias : dPtr = outPtr ∨ dPtr.toNat + 32 ≤ outPtr.toNat ∨ outPtr.toNat + 32 ≤ dPtr.toNat)
    (heAlias : ePtr = outPtr ∨ ePtr.toNat + 32 ≤ outPtr.toNat ∨ outPtr.toNat + 32 ≤ ePtr.toNat)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    CoreObsIoExec 2 (deMac8C2Trace outPtr dPtr ePtr)
      (fun c im => c = r₀.toCore (BitVec.ofNat 32 0x0c60) ∧ im = im₀)
      (fun c' im' =>
        ∃ rF : SRegs, c' = rF.toCore (r₀.x26 &&& ~~~1#32) ∧
          coreImemLoaded 2 im' ∧
          rF.ra = r₀.ra ∧ rF.sp = r₀.sp ∧ rF.a0 = outPtr ∧
          rF.s0 = u ∧ rF.s1 = v ∧ rF.x26 = r₀.x26 ∧
          rF.t0.toInt.natAbs ≤ 2 ^ 30 ∧
          ((imemReadFe8 im' outPtr).val : Int) + 2 ^ 256 * rF.t0.toInt =
            u.toInt * ((imemReadFe8 im₀ dPtr).val : Int) +
            v.toInt * ((imemReadFe8 im₀ ePtr).val : Int) ∧
          imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  have hc := c2_deMac8_cert
  unfold checkDeMac8C2 at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hz64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
  have h31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  have hOutIdx : ∀ k : Nat, k < 8 →
      (outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
        BitVec.ofNat 10 (outPtr.toNat / 4 + k) := fun k hk => by
    have hal := hout.1.2.2
    have hfit := hout.2
    rw [sgFg_idx_eq hal (by omega), bv32_add_const_toNat (by omega)]
    congr 1
    omega
  have hWriteAgr : ∀ (im : Imem) (k : Nat) (v : BitVec 32), k < 8 →
      imemAgreeOutside im₀ im (outPtr.toNat / 4) (outPtr.toNat / 4 + k) →
      imemAgreeOutside im₀ (im.writeWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v)
        (outPtr.toNat / 4) (outPtr.toNat / 4 + (k + 1)) := by
    intro im k val hk hagr w hw1024 hwOut
    have hfit := hout.2
    rw [hOutIdx k hk]
    have hne : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 (outPtr.toNat / 4 + k) := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : w < 2 ^ 10),
        Nat.mod_eq_of_lt (by omega : outPtr.toNat / 4 + k < 2 ^ 10)] at h1
      omega
    rw [imemReadWord_writeWord_ne _ hne.symm _]
    exact hagr w hw1024 (by omega)
  have hReadSafe : ∀ (p : BitVec 32) (im : Imem) (k : Nat),
      p.toNat % 4 = 0 → p.toNat + 32 ≤ 0x1000 →
      (p = outPtr ∨ p.toNat + 32 ≤ outPtr.toNat ∨ outPtr.toNat + 32 ≤ p.toNat) →
      k < 8 →
      imemAgreeOutside im₀ im (outPtr.toNat / 4) (outPtr.toNat / 4 + k) →
      im.readWord ((p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im₀.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
    intro p im k hal hfit halias hk hagr
    rw [sgFg_idx_eq hal (by omega)]
    have hdiv : (p + BitVec.ofNat 32 (4 * k)).toNat / 4 = p.toNat / 4 + k := by
      rw [bv32_add_const_toNat (by omega)]
      omega
    rw [hdiv]
    have houtAl := hout.1.2.2
    have houtLt := hout.2
    refine hagr (p.toNat / 4 + k) (by omega) ?_
    rcases halias with rfl | hle | hge
    · right
      omega
    · left
      omega
    · right
      omega
  have hWriteLimbs : ∀ (im : Imem) (k : Nat) (v : BitVec 32), k < 8 →
      imemReadNatLimbs (im.writeWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v)
        outPtr (k + 1) =
      imemReadNatLimbs im outPtr k + 2 ^ (32 * k) * v.toNat := by
    intro im k val hk
    simp only [imemReadNatLimbs]
    have houtAl := hout.1.2.2
    have houtLt := hout.2
    have hidxK : BitVec.ofNat 10 ((outPtr + BitVec.ofNat 32 (4 * k)).toNat / 4) =
        (outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 :=
      (sgFg_idx_eq houtAl (by omega)).symm
    rw [hidxK, WordMem.readWord_writeWord_same]
    congr 1
    refine imemReadNatLimbs_congr fun j hj => ?_
    rw [hOutIdx k hk, bv32_add_const_toNat (by omega)]
    have hne : BitVec.ofNat 10 ((outPtr.toNat + 4 * j) / 4) ≠
        BitVec.ofNat 10 (outPtr.toNat / 4 + k) := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (outPtr.toNat + 4 * j) / 4 < 2 ^ 10),
        Nat.mod_eq_of_lt (by omega : outPtr.toNat / 4 + k < 2 ^ 10)] at h1
      omega
    exact imemReadWord_writeWord_ne _ hne.symm _
  let rI := { r₀ with t0 := 0#32, t1 := 8#32, t2 := outPtr }
  have hinit := slBlock4S_exec hc.1.1.1.1.1 (r := r₀) (r' := rI) (im := im₀) (im' := im₀)
    (pops := []) (pops' := [])
    (tr := [(0x0c60#32, none, .pure), (0x0c62#32, none, .pure), (0x0c64#32, none, .pure)]) hload
    ⟨trivial, trivial, trivial, trivial⟩
    (by
      dsimp only [deMacInitBlk, evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set, rI]
      simp only [ha0, hz64, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        BitVec.zero_add, BitVec.add_zero])
  have heI : slBlockEndPc 0x0c60 deMacInitBlk = 0x0c68 := rfl
  rw [heI] at hinit
  have hLoop : ∀ (rem k : Nat) (r : SRegs) (im : Imem),
      k + rem = 8 → 1 ≤ rem →
      coreImemLoaded 2 im →
      imemAgreeOutside im₀ im (outPtr.toNat / 4) (outPtr.toNat / 4 + k) →
      r.ra = r₀.ra → r.sp = r₀.sp → r.a0 = outPtr → r.s0 = u → r.s1 = v → r.x26 = r₀.x26 →
      r.t2 = outPtr + BitVec.ofNat 32 (4 * k) →
      r.a1 = dPtr + BitVec.ofNat 32 (4 * k) →
      r.a2 = ePtr + BitVec.ofNat 32 (4 * k) →
      r.t1 = BitVec.ofNat 32 rem →
      r.t0.toInt.natAbs ≤ 2 ^ 30 →
      (imemReadNatLimbs im outPtr k : Int) + (2 : Int) ^ (32 * k) * r.t0.toInt =
        u.toInt * (imemReadNatLimbs im₀ dPtr k : Int) +
        v.toInt * (imemReadNatLimbs im₀ ePtr k : Int) →
      CoreObsIoExec 2 (deMacLpTrace outPtr dPtr ePtr k rem)
        (fun c1 im1 => c1 = r.toCore (BitVec.ofNat 32 0x0c68) ∧ im1 = im)
        (fun c' im' =>
          ∃ rF : SRegs, c' = rF.toCore (BitVec.ofNat 32 0x0ca4) ∧
            coreImemLoaded 2 im' ∧
            rF.ra = r₀.ra ∧ rF.sp = r₀.sp ∧ rF.a0 = outPtr ∧
            rF.s0 = u ∧ rF.s1 = v ∧ rF.x26 = r₀.x26 ∧
            rF.t0.toInt.natAbs ≤ 2 ^ 30 ∧
            (imemReadNatLimbs im' outPtr 8 : Int) + (2 : Int) ^ 256 * rF.t0.toInt =
              u.toInt * (imemReadNatLimbs im₀ dPtr 8 : Int) +
              v.toInt * (imemReadNatLimbs im₀ ePtr 8 : Int) ∧
            imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ h0; omega
    | succ rem' ih =>
      intro k r im hkEq _ himL himAgr hraR hspR ha0R hs0R hs1R hx26R ht2R ha1R ha2R ht1R ht0B hInv
      let dk := im₀.readWord (BitVec.ofNat 10 ((dPtr + BitVec.ofNat 32 (4 * k)).toNat / 4))
      let ek := im₀.readWord (BitVec.ofNat 10 ((ePtr + BitVec.ofNat 32 (4 * k)).toNat / 4))
      have hdK : im.readWord ((dPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = dk :=
        hReadSafe dPtr im k hdLoc.1.2 hdLoc.2 hdAlias (by omega) himAgr
      have heK : im.readWord ((ePtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = ek :=
        hReadSafe ePtr im k heLoc.1.2 heLoc.2 heAlias (by omega) himAgr
      let r1 := { r with
        a3 := v * ek, a4 := ek, a5 := u * dk, gp := rvMulhsu u dk, tp := rvMulhsu v ek }
      have hb1Both : SLBlock4PreS 2 deMacLpBlk1 r im [] ∧
          evalSLBlock4S deMacLpBlk1 r im [] = (r1, im, [],
            [(0x0c68#32, some (false, dPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
             (0x0c6a#32, some (false, ePtr + BitVec.ofNat 32 (4 * k), 4), .pure),
             (0x0c6c#32, none, .pure), (0x0c70#32, none, .pure),
             (0x0c74#32, none, .pure), (0x0c78#32, none, .pure)]) := by
        let p1 := { r with a3 := dk }
        let p2 := { r with a3 := dk, a4 := ek }
        let p3 := { r with a3 := dk, a4 := ek, a5 := u * dk }
        let p4 := { r with a3 := dk, a4 := ek, a5 := u * dk, gp := rvMulhsu u dk }
        let p5 := { r with a3 := v * ek, a4 := ek, a5 := u * dk, gp := rvMulhsu u dk }
        unfold deMacLpBlk1
        refine slBlock4S_step_eval (by
          dsimp only [Mini4PreS, SRegs.get]; rw [ha1R, hz64,
            BitVec.add_zero]; exact isLocalWordAddr_off hdLoc.1 (k := k) (by omega))
          (r1 := p1) (by
            dsimp only [execMini4S, SRegs.get, SRegs.set, p1]; rw [ha1R, hz64,
              BitVec.add_zero, hdK]) ?_
        refine slBlock4S_step_eval (by
          dsimp only [Mini4PreS, SRegs.get, p1]; rw [ha2R, hz64,
            BitVec.add_zero]; exact isLocalWordAddr_off heLoc.1 (k := k) (by omega))
          (r1 := p2) (by
            dsimp only [execMini4S, SRegs.get, SRegs.set, p1, p2]; rw [ha2R, hz64,
              BitVec.add_zero, heK]) ?_
        refine slBlock4S_step_eval trivial (r1 := p3)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p2, p1, p3]; rw [hs0R]) ?_
        refine slBlock4S_step_eval trivial (r1 := p4)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p3, p2, p1,
              p4]; rw [hs0R]) ?_
        refine slBlock4S_step_eval trivial (r1 := p5)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p4, p3, p2, p1,
              p5]; rw [hs1R]) ?_
        refine slBlock4S_step_eval trivial (r1 := r1)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p5, p4, p3, p2, p1,
              r1]; rw [hs1R]) ?_
        exact ⟨trivial, rfl⟩
      have hb1 := slBlock4S_exec hc.1.1.1.1.2 himL hb1Both.1 hb1Both.2
      have heB1 : slBlockEndPc 0x0c68 deMacLpBlk1 = 0x0c7c := rfl
      rw [heB1] at hb1
      let a5_1 := u * dk + v * ek
      let c1 := if a5_1.ult (v * ek) then 1#32 else 0#32
      let a5_2 := a5_1 + r.t0
      let c2 := if a5_2.ult r.t0 then 1#32 else 0#32
      let r2 := { r with
        a5 := a5_2, a1 := dPtr + BitVec.ofNat 32 (4 * (k + 1)),
        a2 := ePtr + BitVec.ofNat 32 (4 * (k + 1)),
        a3 := c1, a4 := c2, gp := rvMulhsu u dk, tp := rvMulhsu v ek,
        t0 := r.t0.sshiftRight 31 }
      have hb2Both : SLBlock4PreS 2 deMacLpBlk2 r1 im [] ∧
          evalSLBlock4S deMacLpBlk2 r1 im [] = (r2, im, [],
            [(0x0c7c#32, none, .pure), (0x0c7e#32, none, .pure), (0x0c80#32, none, .pure),
             (0x0c84#32, none, .pure), (0x0c86#32, none, .pure), (0x0c88#32, none, .pure),
             (0x0c8c#32, none, .pure)]) := by
        let q1 := { r1 with a5 := a5_1 }
        let q2 := { r1 with a5 := a5_1, a1 := dPtr + BitVec.ofNat 32 (4 * (k + 1)) }
        let q3 := { r1 with a5 := a5_1, a1 := dPtr + BitVec.ofNat 32 (4 * (k + 1)), a3 := c1 }
        let q4 := { r1 with a5 := a5_2, a1 := dPtr + BitVec.ofNat 32 (4 * (k + 1)), a3 := c1 }
        let q5 :=
          { r1 with
            a5 := a5_2, a1 := dPtr + BitVec.ofNat 32 (4 * (k + 1)), a3 := c1,
            a2 := ePtr + BitVec.ofNat 32 (4 * (k + 1)) }
        let q6 :=
          { r1 with
            a5 := a5_2, a1 := dPtr + BitVec.ofNat 32 (4 * (k + 1)), a3 := c1,
            a2 := ePtr + BitVec.ofNat 32 (4 * (k + 1)), a4 := c2 }
        unfold deMacLpBlk2
        refine slBlock4S_step_eval trivial (r1 := q1)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, r1, q1, a5_1]) ?_
        refine slBlock4S_step_eval trivial (r1 := q2)
          (by
            dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, q1, r1, q2]; rw [ha1R, h4,
              sgFg_ptr_add]) ?_
        refine slBlock4S_step_eval trivial (r1 := q3)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q2, q1, r1, q3, c1]) ?_
        refine slBlock4S_step_eval trivial (r1 := q4)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q3, q2, q1, r1, q4,
              a5_2]) ?_
        refine slBlock4S_step_eval trivial (r1 := q5)
          (by
            dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, q4, q3, q2, q1, r1,
              q5]; rw [ha2R, h4, sgFg_ptr_add]) ?_
        refine slBlock4S_step_eval trivial (r1 := q6)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, q5, q4, q3, q2, q1, r1, q6,
              c2]) ?_
        refine slBlock4S_step_eval trivial (r1 := r2)
          (by
            dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, q6, q5, q4, q3, q2, q1, r1,
              r2]; rw [h31]) ?_
        exact ⟨trivial, rfl⟩
      have hb2 := slBlock4S_exec hc.1.1.1.2 himL hb2Both.1 hb2Both.2
      have heB2 : slBlockEndPc 0x0c7c deMacLpBlk2 = 0x0c90 := rfl
      rw [heB2] at hb2
      let t0' := r.t0.sshiftRight 31 + (rvMulhsu u dk + rvMulhsu v ek) + c1 + c2
      let im' := im.writeWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) a5_2
      let r3 := { r with
        a5 := a5_2, a1 := dPtr + BitVec.ofNat 32 (4 * (k + 1)),
        a2 := ePtr + BitVec.ofNat 32 (4 * (k + 1)),
        a3 := c1, a4 := c2, gp := rvMulhsu u dk + rvMulhsu v ek, tp := rvMulhsu v ek,
        t0 := t0', t2 := outPtr + BitVec.ofNat 32 (4 * (k + 1)), t1 := BitVec.ofNat 32 rem' }
      have ht1Sub : BitVec.ofNat 32 (rem' + 1) + 0xffffffff#32 = BitVec.ofNat 32 rem' := by
        rw [BitVec.ofNat_add, BitVec.add_assoc,
          show BitVec.ofNat 32 1 + 0xffffffff#32 = 0#32 from rfl, BitVec.add_zero]
      have hb3Both : SLBlock4PreS 2 deMacLpBlk3 r2 im [] ∧
          evalSLBlock4S deMacLpBlk3 r2 im [] = (r3, im', [],
            [(0x0c90#32, none, .pure), (0x0c92#32, none, .pure), (0x0c94#32, none, .pure),
             (0x0c96#32, none, .pure),
             (0x0c98#32, some (true, outPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
             (0x0c9c#32, none, .pure), (0x0c9e#32, none, .pure)]) := by
        let s1 := { r2 with gp := rvMulhsu u dk + rvMulhsu v ek }
        let s2 :=
          { r2 with
            gp := rvMulhsu u dk + rvMulhsu v ek,
            t0 := r.t0.sshiftRight 31 + (rvMulhsu u dk + rvMulhsu v ek) }
        let s3 :=
          { r2 with
            gp := rvMulhsu u dk + rvMulhsu v ek,
            t0 := r.t0.sshiftRight 31 + (rvMulhsu u dk + rvMulhsu v ek) + c1 }
        let s4 := { r2 with gp := rvMulhsu u dk + rvMulhsu v ek, t0 := t0' }
        let s6 :=
          { r2 with
            gp := rvMulhsu u dk + rvMulhsu v ek, t0 := t0',
            t2 := outPtr + BitVec.ofNat 32 (4 * (k + 1)) }
        unfold deMacLpBlk3
        refine slBlock4S_step_eval trivial (r1 := s1)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, r2, r1, s1]) ?_
        refine slBlock4S_step_eval trivial (r1 := s2)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s1, r2, r1, s2]) ?_
        refine slBlock4S_step_eval trivial (r1 := s3)
          (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s2, s1, r2, r1, s3]) ?_
        refine slBlock4S_step_eval trivial (r1 := s4)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, s3, s2, s1, r2, r1, s4,
              t0']) ?_
        refine slBlock4S_step_eval
          (by
            dsimp only [Mini4PreS, SRegs.get, s4, s3, s2, s1, r2, r1]; rw [ht2R, hz64,
              BitVec.add_zero]; exact isCoreStackAddr_off hout.1 (k := k) (by omega))
          (r1 := s4) (im1 := im')
          (by
            dsimp only [execMini4S, SRegs.get, s4, s3, s2, s1, r2, r1, im']; rw [ht2R, hz64,
              BitVec.add_zero]) ?_
        refine slBlock4S_step_eval trivial (r1 := s6)
          (by
            dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, s4, s3, s2, s1, r2, r1,
              s6]; rw [ht2R, h4, sgFg_ptr_add]) ?_
        refine slBlock4S_step_eval trivial (r1 := r3)
          (by
            dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, s6, s4, s3, s2, s1, r2, r1,
              r3]; rw [ht1R, hm1, ht1Sub]) ?_
        exact ⟨trivial, rfl⟩
      have hb3 := slBlock4S_exec hc.1.1.2 himL hb3Both.1 hb3Both.2
      have heB3 : slBlockEndPc 0x0c90 deMacLpBlk3 = 0x0ca0 := rfl
      rw [heB3] at hb3
      have ⟨hMac, ht0B'⟩ := sgFg_macU_arith u v dk ek r.t0 huv ht0B
      have hUpd := hWriteLimbs im k a5_2 (by omega)
      have hAgr' := hWriteAgr im k a5_2 (by omega) himAgr
      have hpow : (2 : Int) ^ (32 * (k + 1)) = (2 : Int) ^ (32 * k) * 2 ^ 32 := by
        rw [← Int.pow_add]
        rfl
      have hInv' : (imemReadNatLimbs im' outPtr (k + 1) : Int) + (2 : Int) ^ (32 * (k + 1)) *
        t0'.toInt =
          u.toInt * (imemReadNatLimbs im₀ dPtr (k + 1) : Int) +
          v.toInt * (imemReadNatLimbs im₀ ePtr (k + 1) : Int) := by
        rw [hUpd, hpow]
        simp only [imemReadNatLimbs, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
        exact deMac_inv_step hInv hMac
      cases rem' with
      | zero =>
        have hk7 : k + 1 = 8 := by omega
        have hbr := branchS_exec hc.1.2 r3 im' hb3.2 (taken := false) (nextPc := 0x0ca4)
          (by dsimp only [evalBrCond, SRegs.get, r3]; decide) (by decide)
        have hall := ((hb1.1.trans hb2.1).trans hb3.1).trans hbr
        refine hall.conseq (fun _ _ h => h) fun c' im1 ⟨hc', him1⟩ => ?_
        rw [hc', him1]
        rw [hk7] at hAgr' hInv'
        exact ⟨r3, rfl, hb3.2, hraR, hspR, ha0R, hs0R, hs1R, hx26R, ht0B', hInv', hAgr'⟩
      | succ rem'' =>
        have hbr := branchS_exec hc.1.2 r3 im' hb3.2 (taken := true) (nextPc := 0x0c68)
          (by
            dsimp only [evalBrCond, SRegs.get, r3]
            simp only [bne_iff_ne]
            intro heq
            have h1 := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at h1
            omega) (by decide)
        have hrest := ih (k + 1) r3 im' (by omega) (by omega) hb3.2 hAgr' hraR hspR ha0R hs0R hs1R
          hx26R rfl rfl rfl rfl ht0B' hInv'
        have hall := (((hb1.1.trans hb2.1).trans hb3.1).trans hbr).trans hrest
        have htr : ((([(0x0c68#32, some (false, dPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
            (0x0c6a#32, some (false, ePtr + BitVec.ofNat 32 (4 * k), 4), .pure),
            (0x0c6c#32, none, .pure), (0x0c70#32, none, .pure),
            (0x0c74#32, none, .pure), (0x0c78#32, none, .pure)] ++
            [(0x0c7c#32, none, .pure), (0x0c7e#32, none, .pure), (0x0c80#32, none, .pure),
             (0x0c84#32, none, .pure), (0x0c86#32, none, .pure), (0x0c88#32, none, .pure),
             (0x0c8c#32, none, .pure)]) ++
            [(0x0c90#32, none, .pure), (0x0c92#32, none, .pure), (0x0c94#32, none, .pure),
             (0x0c96#32, none, .pure),
             (0x0c98#32, some (true, outPtr + BitVec.ofNat 32 (4 * k), 4), .pure),
             (0x0c9c#32, none, .pure), (0x0c9e#32, none, .pure)]) ++
            [(0x0ca0#32, none, .pure)]) ++
            deMacLpTrace outPtr dPtr ePtr (k + 1) (rem'' + 1) =
            deMacLpTrace outPtr dPtr ePtr k (rem'' + 2) := by
          simp only [deMacLpTrace, deMacLpIterTrace, List.cons_append, List.nil_append]
        exact htr ▸ hall
  have hlp := hLoop 8 0 rI im₀ rfl (by decide) hload (imemAgreeOutside_refl _ _ _)
    rfl rfl ha0 hs0 hs1 rfl
    (by simp only [rI, Nat.mul_zero, BitVec.add_zero])
    (by simp only [rI, Nat.mul_zero, BitVec.add_zero]; exact ha1)
    (by simp only [rI, Nat.mul_zero, BitVec.add_zero]; exact ha2)
    rfl (by dsimp only [rI]; decide)
    (by simp only [imemReadNatLimbs, rI, show (0#32 : BitVec 32).toInt = 0 from rfl]; omega)
  have hjr := coreObsIoExec_pointwise (cid := 2) (tr := [(0x0ca4#32, none, .pure)])
    (P := fun c' im' =>
      ∃ rF : SRegs, c' = rF.toCore (BitVec.ofNat 32 0x0ca4) ∧ coreImemLoaded 2 im' ∧
        rF.ra = r₀.ra ∧ rF.sp = r₀.sp ∧ rF.a0 = outPtr ∧ rF.s0 = u ∧ rF.s1 = v ∧
        rF.x26 = r₀.x26 ∧ rF.t0.toInt.natAbs ≤ 2 ^ 30 ∧
        (imemReadNatLimbs im' outPtr 8 : Int) + (2 : Int) ^ 256 * rF.t0.toInt =
          u.toInt * (imemReadNatLimbs im₀ dPtr 8 : Int) +
          v.toInt * (imemReadNatLimbs im₀ ePtr 8 : Int) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8))
    (Q := fun c' im' =>
      ∃ rF : SRegs, c' = rF.toCore (r₀.x26 &&& ~~~1#32) ∧ coreImemLoaded 2 im' ∧
        rF.ra = r₀.ra ∧ rF.sp = r₀.sp ∧ rF.a0 = outPtr ∧ rF.s0 = u ∧ rF.s1 = v ∧
        rF.x26 = r₀.x26 ∧ rF.t0.toInt.natAbs ≤ 2 ^ 30 ∧
        ((imemReadFe8 im' outPtr).val : Int) + 2 ^ 256 * rF.t0.toInt =
          u.toInt * ((imemReadFe8 im₀ dPtr).val : Int) +
          v.toInt * ((imemReadFe8 im₀ ePtr).val : Int) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8))
    fun c₁ im₁ h_pt => by
      rcases h_pt with ⟨rF, hc1, hL1, hraF, hspF, ha0F, hs0F, hs1F, hx26F, ht0F, hInvF, hAgrF⟩
      exact (jrX26S_exec hc.2 rF im₁ hL1).conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc1, him'⟩)
        fun c' im' ⟨hc', him'⟩ => by
          rw [hc', him', hx26F]
          rw [fe8_val_eq_natLimbs8, fe8_val_eq_natLimbs8, fe8_val_eq_natLimbs8]
          exact ⟨rF, rfl, hL1, hraF, hspF, ha0F, hs0F, hs1F, hx26F, ht0F, hInvF, hAgrF⟩
  exact (hinit.1.trans hlp).trans hjr

/-- Reusable execution lemma for one `DE_PROP_C` limb (`L1, L2, L4, L5`). -/
private theorem deFoldProp_exec {pc k : Nat} {off : Int64}
    (hblk : decodeSLBlock4 2 pc 6 = some (deFoldPropBlk pc off))
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * k))
    (hk : k < 8) {outPtr x cIn y cOut : BitVec 32}
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded 2 im) (ha0 : r.a0 = outPtr)
    (ht1 : r.t1 = cIn)
    (hread : im.readWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = x)
    (hy : x + cIn = y)
    (hc : cIn.sshiftRight 31 + (if y.ult cIn then 1#32 else 0#32) = cOut) :
    let addr := outPtr + BitVec.ofNat 32 (4 * k)
    let im' := im.writeWord (addr.extractLsb' 2 10) y
    CoreObsIoExec 2 (deFoldPropTrace pc addr)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 =>
        ∃ r' : SRegs, c0 = r'.toCore (BitVec.ofNat 32 (pc + 20)) ∧ im0 = im' ∧
          coreImemLoaded 2 im' ∧
          r'.ra = r.ra ∧ r'.sp = r.sp ∧ r'.a0 = outPtr ∧ r'.s0 = r.s0 ∧ r'.s1 = r.s1 ∧
          r'.x26 = r.x26 ∧ r'.t0 = r.t0 ∧ r'.gp = r.gp ∧ r'.a5 = r.a5 ∧ r'.tp = r.tp ∧
          r'.t1 = cOut) := by
  dsimp only
  have h31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  let addr := outPtr + BitVec.ofNat 32 (4 * k)
  let k1 := if y.ult cIn then 1#32 else 0#32
  let im' := im.writeWord (addr.extractLsb' 2 10) y
  let r' := { r with t2 := cIn.sshiftRight 31, a3 := y, a4 := k1, t1 := cOut }
  have hBoth : SLBlock4PreS 2 (deFoldPropBlk pc off) r im [] ∧
      evalSLBlock4S (deFoldPropBlk pc off) r im [] = (r', im', [], deFoldPropTrace pc addr) := by
    let p1 := { r with t2 := cIn.sshiftRight 31 }
    let p2 := { r with t2 := cIn.sshiftRight 31, a3 := x }
    let p3 := { r with t2 := cIn.sshiftRight 31, a3 := y }
    let p4 := { r with t2 := cIn.sshiftRight 31, a3 := y, a4 := k1 }
    unfold deFoldPropBlk deFoldPropTrace
    refine slBlock4S_step_eval trivial (r1 := p1)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, p1]; rw [ht1, h31]) ?_
    refine slBlock4S_step_eval (by
      dsimp only [Mini4PreS, SRegs.get, p1]; rw [ha0,
        hoff]; exact isLocalWordAddr_off hout.1.2 (k := k) (by omega))
      (r1 := p2) (by
        dsimp only [execMini4S, SRegs.get, SRegs.set, p1, p2, addr]; rw [ha0, hoff,
          hread]) ?_
    refine slBlock4S_step_eval trivial (r1 := p3)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p2, p1, p3]; rw [ht1, hy]) ?_
    refine slBlock4S_step_eval trivial (r1 := p4)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p3, p2, p1, p4,
          k1]; rw [ht1]) ?_
    refine slBlock4S_step_eval trivial (r1 := r')
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p4, p3, p2, p1, r',
          k1]; rw [hc]) ?_
    refine slBlock4S_step_eval (by
      dsimp only [Mini4PreS, SRegs.get, r']; rw [ha0,
        hoff]; exact isCoreStackAddr_off hout.1 (k := k) (by omega))
      (r1 := r') (im1 := im') (by
        dsimp only [execMini4S, SRegs.get, r', im', addr]; rw [ha0,
          hoff]) ?_
    exact ⟨trivial, rfl⟩
  have hb := slBlock4S_exec hblk hload hBoth.1 hBoth.2
  have he : slBlockEndPc pc (deFoldPropBlk pc off) = pc + 20 := by
    simp only [deFoldPropBlk, slBlockEndPc]
  rw [he] at hb
  exact hb.1.conseq (fun _ _ h => h) fun c0 im0 ⟨hc0, him0⟩ =>
    ⟨r', hc0, him0, hb.2, rfl, rfl, ha0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reusable execution lemma for one `L3`/`L6` (`+ c - Q`) limb in `.Lde_p_fold`. -/
private theorem deFoldSubQ_exec {pc k : Nat} {off : Int64}
    (hblk : decodeSLBlock4 2 pc 10 = some (deFoldSubQBlk pc off))
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * k))
    (hk : k < 8) {outPtr x cIn negQ tpV y cOut : BitVec 32}
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded 2 im) (ha0 : r.a0 = outPtr)
    (ht1 : r.t1 = cIn) (ha5 : r.a5 = negQ) (htp : r.tp = tpV)
    (hread : im.readWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = x)
    (hy : x + cIn + negQ = y)
    (hc : cIn.sshiftRight 31 + (if (x + cIn).ult cIn then 1#32 else 0#32) + tpV +
      (if y.ult negQ then 1#32 else 0#32) = cOut) :
    let addr := outPtr + BitVec.ofNat 32 (4 * k)
    let im' := im.writeWord (addr.extractLsb' 2 10) y
    CoreObsIoExec 2 (deFoldSubQTrace pc addr)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 =>
        ∃ r' : SRegs, c0 = r'.toCore (BitVec.ofNat 32 (pc + 32)) ∧ im0 = im' ∧
          coreImemLoaded 2 im' ∧
          r'.ra = r.ra ∧ r'.sp = r.sp ∧ r'.a0 = outPtr ∧ r'.s0 = r.s0 ∧ r'.s1 = r.s1 ∧
          r'.x26 = r.x26 ∧ r'.t0 = r.t0 ∧ r'.gp = r.gp ∧ r'.a5 = negQ ∧ r'.tp = tpV ∧
          r'.t1 = cOut) := by
  dsimp only
  have h31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  let addr := outPtr + BitVec.ofNat 32 (4 * k)
  let y1 := x + cIn
  let k1 := if y1.ult cIn then 1#32 else 0#32
  let c1 := cIn.sshiftRight 31 + k1
  let k2 := if y.ult negQ then 1#32 else 0#32
  let im' := im.writeWord (addr.extractLsb' 2 10) y
  let r' := { r with t2 := cIn.sshiftRight 31, a3 := y, a4 := k2, t1 := cOut }
  have hBoth : SLBlock4PreS 2 (deFoldSubQBlk pc off) r im [] ∧
      evalSLBlock4S (deFoldSubQBlk pc off) r im [] = (r', im', [], deFoldSubQTrace pc addr) := by
    let p1 := { r with t2 := cIn.sshiftRight 31 }
    let p2 := { r with t2 := cIn.sshiftRight 31, a3 := x }
    let p3 := { r with t2 := cIn.sshiftRight 31, a3 := y1 }
    let p4 := { r with t2 := cIn.sshiftRight 31, a3 := y1, a4 := k1 }
    let p5 := { r with t2 := cIn.sshiftRight 31, a3 := y1, a4 := k1, t1 := c1 }
    let p6 := { r with t2 := cIn.sshiftRight 31, a3 := y, a4 := k1, t1 := c1 }
    let p7 := { r with t2 := cIn.sshiftRight 31, a3 := y, a4 := k2, t1 := c1 }
    let p8 := { r with t2 := cIn.sshiftRight 31, a3 := y, a4 := k2, t1 := c1 + tpV }
    unfold deFoldSubQBlk deFoldSubQTrace
    refine slBlock4S_step_eval trivial (r1 := p1)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, p1]; rw [ht1, h31]) ?_
    refine slBlock4S_step_eval (by
      dsimp only [Mini4PreS, SRegs.get, p1]; rw [ha0,
        hoff]; exact isLocalWordAddr_off hout.1.2 (k := k) (by omega))
      (r1 := p2) (by
        dsimp only [execMini4S, SRegs.get, SRegs.set, p1, p2, addr]; rw [ha0, hoff,
          hread]) ?_
    refine slBlock4S_step_eval trivial (r1 := p3)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p2, p1, p3, y1]; rw [ht1]) ?_
    refine slBlock4S_step_eval trivial (r1 := p4)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p3, p2, p1, p4,
          k1]; rw [ht1]) ?_
    refine slBlock4S_step_eval trivial (r1 := p5)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p4, p3, p2, p1, p5, c1]) ?_
    refine slBlock4S_step_eval trivial (r1 := p6)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p5, p4, p3, p2, p1, p6,
          y1]; rw [ha5, hy]) ?_
    refine slBlock4S_step_eval trivial (r1 := p7)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p6, p5, p4, p3, p2, p1, p7,
          k2]; rw [ha5]) ?_
    refine slBlock4S_step_eval trivial (r1 := p8)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p7, p6, p5, p4, p3, p2, p1,
          p8]; rw [htp]) ?_
    refine slBlock4S_step_eval trivial (r1 := r')
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p8, p7, p6, p5, p4, p3, p2, p1,
          r', c1, k1, k2, y1]; rw [hc]) ?_
    refine slBlock4S_step_eval (by
      dsimp only [Mini4PreS, SRegs.get, r']; rw [ha0,
        hoff]; exact isCoreStackAddr_off hout.1 (k := k) (by omega))
      (r1 := r') (im1 := im') (by
        dsimp only [execMini4S, SRegs.get, r', im', addr]; rw [ha0,
          hoff]) ?_
    exact ⟨trivial, rfl⟩
  have hb := slBlock4S_exec hblk hload hBoth.1 hBoth.2
  have he : slBlockEndPc pc (deFoldSubQBlk pc off) = pc + 32 := by
    simp only [deFoldSubQBlk, slBlockEndPc]
  rw [he] at hb
  exact hb.1.conseq (fun _ _ h => h) fun c0 im0 ⟨hc0, him0⟩ =>
    ⟨r', hc0, him0, hb.2, rfl, rfl, ha0, rfl, rfl, rfl, rfl, rfl, ha5, htp, rfl⟩

private theorem dePFold_idx {outPtr : BitVec 32}
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000) (k : Nat) (hk : k < 8) :
    (outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
      BitVec.ofNat 10 (outPtr.toNat / 4 + k) := by
  have hal := hout.1.2.2
  have hfit := hout.2
  rw [sgFg_idx_eq hal (by omega), bv32_add_const_toNat (by omega)]
  congr 1
  omega

private theorem dePFold_rw {outPtr : BitVec 32} (hfit : outPtr.toNat + 32 ≤ 0x1000)
    (imX : Imem) (i j : Nat) (val : BitVec 32) (hi : i < 8) (hj : j < 8) :
    (imX.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 + i)) val).readWord
      (BitVec.ofNat 10 (outPtr.toNat / 4 + j)) =
    if i = j then val else imX.readWord (BitVec.ofNat 10 (outPtr.toNat / 4 + j)) := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, WordMem.readWord_writeWord_same]
  · simp only [hij, ↓reduceIte]
    apply imemReadWord_writeWord_ne
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : outPtr.toNat / 4 + j < 2 ^ 10),
      Nat.mod_eq_of_lt (by omega : outPtr.toNat / 4 + i < 2 ^ 10)] at h1
    omega

private theorem dePFold_wrAgr {im₀ : Imem} {outPtr : BitVec 32}
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (imX : Imem) (k : Nat) (val : BitVec 32) (hk : k < 8)
    (hagr : imemAgreeOutside im₀ imX (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :
    imemAgreeOutside im₀
      (imX.writeWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) val)
      (outPtr.toNat / 4) (outPtr.toNat / 4 + 8) := by
  intro w hw1024 hwOut
  have hfit := hout.2
  rw [dePFold_idx hout k hk]
  have hne : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 (outPtr.toNat / 4 + k) := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : w < 2 ^ 10),
      Nat.mod_eq_of_lt (by omega : outPtr.toNat / 4 + k < 2 ^ 10)] at h1
    omega
  rw [imemReadWord_writeWord_ne _ hne.symm _]
  exact hagr w hw1024 hwOut

private theorem dePFold_limbs_arith {x : Fe8} {q y0 y1 y2 y3 y4 y5 y6 y7 c1 c2 c3 c4 c5 c6 c7 c8 :
    BitVec 32} (hqB : q.toInt.natAbs ≤ 2 ^ 30)
    (hy0Eq : x.l0 + q = y0)
    (hc1Eq : q.sshiftRight 31 + (if y0.ult q then 1#32 else 0#32) = c1)
    (hy1Eq : x.l1 + c1 = y1)
    (hc2Eq : c1.sshiftRight 31 + (if y1.ult c1 then 1#32 else 0#32) = c2)
    (hy2Eq : x.l2 + c2 = y2)
    (hc3Eq : c2.sshiftRight 31 + (if y2.ult c2 then 1#32 else 0#32) = c3)
    (hy3Eq : x.l3 + c3 + (0#32 - q) = y3)
    (hc4Eq : c3.sshiftRight 31 + (if (x.l3 + c3).ult c3 then 1#32 else 0#32) +
      (0#32 - q).sshiftRight 31 + (if y3.ult (0#32 - q) then 1#32 else 0#32) = c4)
    (hy4Eq : x.l4 + c4 = y4)
    (hc5Eq : c4.sshiftRight 31 + (if y4.ult c4 then 1#32 else 0#32) = c5)
    (hy5Eq : x.l5 + c5 = y5)
    (hc6Eq : c5.sshiftRight 31 + (if y5.ult c5 then 1#32 else 0#32) = c6)
    (hy6Eq : x.l6 + c6 + (0#32 - q) = y6)
    (hc7Eq : c6.sshiftRight 31 + (if (x.l6 + c6).ult c6 then 1#32 else 0#32) +
      (0#32 - q).sshiftRight 31 + (if y6.ult (0#32 - q) then 1#32 else 0#32) = c7)
    (hy7Eq : x.l7 + c7 + q = y7)
    (hc8Eq : c7.sshiftRight 31 + (if (x.l7 + c7).ult c7 then 1#32 else 0#32) +
      q.sshiftRight 31 + (if y7.ult q then 1#32 else 0#32) = c8) :
    (-2 ≤ c8.toInt ∧ c8.toInt ≤ 2) ∧
    ((Fe8.mk y0 y1 y2 y3 y4 y5 y6 y7).val : Int) + 2 ^ 256 * c8.toInt =
      (x.val : Int) + q.toInt * ((2 ^ 256 : Int) - (p256 : Int)) := by
  let gpV := q.sshiftRight 31
  let negQ := 0#32 - q
  let tpV := negQ.sshiftRight 31
  let k0 : BitVec 32 := if y0.ult q then 1#32 else 0#32
  have hnegQ : negQ.toInt = -q.toInt := bv32_neg_toInt_of_bound q (neg_le30_of_natAbs hqB)
  have ⟨e0, bc1⟩ : (y0.toNat : Int) + 2 ^ 32 * c1.toInt = (x.l0.toNat : Int) + q.toInt ∧
      (-1 ≤ c1.toInt ∧ c1.toInt ≤ 1) := by
    have ha := bv32_add_carry_int x.l0 q
    have hs := bv32_srai31_int q
    have hx := x.l0.isLt
    have hy := y0.isLt
    have hqn := q.isLt
    have hk : k0.toInt = (k0.toNat : Int) ∧ (0 : Int) ≤ k0.toNat ∧ (k0.toNat : Int) ≤ 1 := by
      dsimp only [k0]
      split <;> decide
    have hq2 := neg_le30_of_natAbs hqB
    have hgpB : -1 ≤ gpV.toInt ∧ gpV.toInt ≤ 0 := by
      have hs' : (q.toNat : Int) = q.toInt - 2 ^ 32 * gpV.toInt := by
        dsimp only [gpV]
        omega
      omega
    have hadd := bv32_toInt_add_of_bounds (a := gpV) (b := k0) (by omega) (by omega)
    rw [← hc1Eq, hadd, hk.1]
    rw [hy0Eq] at ha
    have ha' : (y0.toNat : Int) + 2 ^ 32 * (k0.toNat : Int) =
        (x.l0.toNat : Int) + (q.toNat : Int) := ha
    have hs' : (q.toNat : Int) = q.toInt - 2 ^ 32 * gpV.toInt := by
      dsimp only [gpV]
      omega
    omega
  have ⟨e1, bc2⟩ : (y1.toNat : Int) + 2 ^ 32 * c2.toInt = (x.l1.toNat : Int) + c1.toInt ∧
      (-1 ≤ c2.toInt ∧ c2.toInt ≤ 1) := by
    have h := bv32_signed_add1_arith x.l1 c1 (le4_of_le1 bc1)
    dsimp only at h
    rw [hy1Eq, hc2Eq] at h
    exact h
  have ⟨e2, bc3⟩ : (y2.toNat : Int) + 2 ^ 32 * c3.toInt = (x.l2.toNat : Int) + c2.toInt ∧
      (-1 ≤ c3.toInt ∧ c3.toInt ≤ 1) := by
    have h := bv32_signed_add1_arith x.l2 c2 (le4_of_le1 bc2)
    dsimp only at h
    rw [hy2Eq, hc3Eq] at h
    exact h
  have ⟨e3, bc4⟩ : (y3.toNat : Int) + 2 ^ 32 * c4.toInt =
      (x.l3.toNat : Int) + c3.toInt - q.toInt ∧ (-2 ≤ c4.toInt ∧ c4.toInt ≤ 2) := by
    have h := bv32_signed_add2_arith x.l3 c3 negQ (le4_of_le1 bc3) (hnegQ.symm ▸ neg_le30_neg hqB)
    dsimp only at h
    rw [hnegQ, hy3Eq, show negQ.sshiftRight 31 = tpV from rfl, hc4Eq, Int.add_neg_eq_sub] at h
    exact h
  have ⟨e4, bc5⟩ : (y4.toNat : Int) + 2 ^ 32 * c5.toInt = (x.l4.toNat : Int) + c4.toInt ∧
      (-1 ≤ c5.toInt ∧ c5.toInt ≤ 1) := by
    have h := bv32_signed_add1_arith x.l4 c4 (le4_of_le2 bc4)
    dsimp only at h
    rw [hy4Eq, hc5Eq] at h
    exact h
  have ⟨e5, bc6⟩ : (y5.toNat : Int) + 2 ^ 32 * c6.toInt = (x.l5.toNat : Int) + c5.toInt ∧
      (-1 ≤ c6.toInt ∧ c6.toInt ≤ 1) := by
    have h := bv32_signed_add1_arith x.l5 c5 (le4_of_le1 bc5)
    dsimp only at h
    rw [hy5Eq, hc6Eq] at h
    exact h
  have ⟨e6, bc7⟩ : (y6.toNat : Int) + 2 ^ 32 * c7.toInt =
      (x.l6.toNat : Int) + c6.toInt - q.toInt ∧ (-2 ≤ c7.toInt ∧ c7.toInt ≤ 2) := by
    have h := bv32_signed_add2_arith x.l6 c6 negQ (le4_of_le1 bc6) (hnegQ.symm ▸ neg_le30_neg hqB)
    dsimp only at h
    rw [hnegQ, hy6Eq, show negQ.sshiftRight 31 = tpV from rfl, hc7Eq, Int.add_neg_eq_sub] at h
    exact h
  have ⟨e7, bc8⟩ : (y7.toNat : Int) + 2 ^ 32 * c8.toInt =
      (x.l7.toNat : Int) + c7.toInt + q.toInt ∧ (-2 ≤ c8.toInt ∧ c8.toInt ≤ 2) := by
    have h := bv32_signed_add2_arith x.l7 c7 q (le4_of_le2 bc7) (neg_le30_of_natAbs hqB)
    dsimp only at h
    rw [hy7Eq, show q.sshiftRight 31 = gpV from rfl, hc8Eq] at h
    exact h
  refine ⟨bc8, ?_⟩
  have hpK : (2 ^ 256 : Int) - (p256 : Int) = 1 - 2 ^ 96 - 2 ^ 192 + 2 ^ 224 := by
    unfold p256
    decide
  rw [hpK]
  unfold Fe8.val
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  exact dePFold_telescope_int e0 e1 e2 e3 e4 e5 e6 e7

/-- Certified execution of `.Lde_p_fold` (`c2@0x0cb8`, returning via `jr x26`). -/
private theorem dePFold_c2_exec {r₀ : SRegs} {im₀ : Imem} {outPtr q : BitVec 32}
    (hload : coreImemLoaded 2 im₀) (ha0 : r₀.a0 = outPtr) (ht0 : r₀.t0 = q)
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hqB : q.toInt.natAbs ≤ 2 ^ 30) :
    CoreObsIoExec 2 (dePFoldC2Trace outPtr)
      (fun c im => c = r₀.toCore (BitVec.ofNat 32 0x0cb8) ∧ im = im₀)
      (fun c' im' =>
        ∃ rF : SRegs, c' = rF.toCore (r₀.x26 &&& ~~~1#32) ∧
          coreImemLoaded 2 im' ∧
          rF.ra = r₀.ra ∧ rF.sp = r₀.sp ∧ rF.a0 = outPtr ∧
          rF.s0 = r₀.s0 ∧ rF.s1 = r₀.s1 ∧ rF.x26 = r₀.x26 ∧
          (-2 ≤ rF.t0.toInt ∧ rF.t0.toInt ≤ 2) ∧
          ((imemReadFe8 im' outPtr).val : Int) + 2 ^ 256 * rF.t0.toInt =
            ((imemReadFe8 im₀ outPtr).val : Int) + q.toInt * ((2 ^ 256 : Int) - (p256 : Int)) ∧
          imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  have hc := c2_dePFold_cert
  unfold checkDePFoldC2 at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have h31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  have hz64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
  have hIdx := dePFold_idx hout
  have hIdx0 : outPtr.extractLsb' 2 10 = BitVec.ofNat 10 (outPtr.toNat / 4 + 0) := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using hIdx 0 (by decide)
  have hRw := dePFold_rw hout.2
  have hWrAgr := dePFold_wrAgr (im₀ := im₀) hout
  let x := imemReadFe8 im₀ outPtr
  have hRead0 : im₀.readWord (outPtr.extractLsb' 2 10) = x.l0 := by
    rw [hIdx0, Nat.add_zero]
    rfl
  -- Name every intermediate limb & carry opaquely (ZERO term duplication!)
  let gpV := q.sshiftRight 31
  let negQ := 0#32 - q
  let tpV := negQ.sshiftRight 31
  obtain ⟨y0, hy0Eq⟩ : ∃ v, x.l0 + q = v := ⟨_, rfl⟩
  obtain ⟨c1, hc1Eq⟩ : ∃ v, gpV + (if y0.ult q then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨y1, hy1Eq⟩ : ∃ v, x.l1 + c1 = v := ⟨_, rfl⟩
  obtain ⟨c2, hc2Eq⟩ : ∃ v, c1.sshiftRight 31 + (if y1.ult c1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨y2, hy2Eq⟩ : ∃ v, x.l2 + c2 = v := ⟨_, rfl⟩
  obtain ⟨c3, hc3Eq⟩ : ∃ v, c2.sshiftRight 31 + (if y2.ult c2 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨y3, hy3Eq⟩ : ∃ v, x.l3 + c3 + negQ = v := ⟨_, rfl⟩
  obtain ⟨c4, hc4Eq⟩ : ∃ v, c3.sshiftRight 31 + (if (x.l3 + c3).ult c3 then 1#32 else 0#32) + tpV +
      (if y3.ult negQ then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨y4, hy4Eq⟩ : ∃ v, x.l4 + c4 = v := ⟨_, rfl⟩
  obtain ⟨c5, hc5Eq⟩ : ∃ v, c4.sshiftRight 31 + (if y4.ult c4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨y5, hy5Eq⟩ : ∃ v, x.l5 + c5 = v := ⟨_, rfl⟩
  obtain ⟨c6, hc6Eq⟩ : ∃ v, c5.sshiftRight 31 + (if y5.ult c5 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨y6, hy6Eq⟩ : ∃ v, x.l6 + c6 + negQ = v := ⟨_, rfl⟩
  obtain ⟨c7, hc7Eq⟩ : ∃ v, c6.sshiftRight 31 + (if (x.l6 + c6).ult c6 then 1#32 else 0#32) + tpV +
      (if y6.ult negQ then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨y7, hy7Eq⟩ : ∃ v, x.l7 + c7 + q = v := ⟨_, rfl⟩
  obtain ⟨c8, hc8Eq⟩ : ∃ v, c7.sshiftRight 31 + (if (x.l7 + c7).ult c7 then 1#32 else 0#32) + gpV +
      (if y7.ult q then 1#32 else 0#32) = v := ⟨_, rfl⟩
  -- Build flat im1..im8
  let im1 := im₀.writeWord (outPtr.extractLsb' 2 10) y0
  let im2 := im1.writeWord ((outPtr + 4#32).extractLsb' 2 10) y1
  let im3 := im2.writeWord ((outPtr + 8#32).extractLsb' 2 10) y2
  let im4 := im3.writeWord ((outPtr + 12#32).extractLsb' 2 10) y3
  let im5 := im4.writeWord ((outPtr + 16#32).extractLsb' 2 10) y4
  let im6 := im5.writeWord ((outPtr + 20#32).extractLsb' 2 10) y5
  let im7 := im6.writeWord ((outPtr + 24#32).extractLsb' 2 10) y6
  let im8 := im7.writeWord ((outPtr + 28#32).extractLsb' 2 10) y7
  have hLRead : ∀ j : Nat, j < 8 →
      im₀.readWord (BitVec.ofNat 10 (outPtr.toNat / 4 + j)) =
      match j with | 0 => x.l0 | 1 => x.l1 | 2 => x.l2 | 3 => x.l3
                   | 4 => x.l4 | 5 => x.l5 | 6 => x.l6 | _ => x.l7 := by
    intro j hj
    have hal := hout.1.2.2
    have hfit := hout.2
    have hdiv : ∀ m : Nat,
      m < 8 → (outPtr + BitVec.ofNat 32 (4 * m)).toNat / 4 = outPtr.toNat / 4 + m :=
      fun m hm => by rw [bv32_add_const_toNat (by omega)]; omega
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [← hdiv 1 (by decide)]; rfl
    · rw [← hdiv 2 (by decide)]; rfl
    · rw [← hdiv 3 (by decide)]; rfl
    · rw [← hdiv 4 (by decide)]; rfl
    · rw [← hdiv 5 (by decide)]; rfl
    · rw [← hdiv 6 (by decide)]; rfl
    · rw [← hdiv 7 (by decide)]; rfl
  have hWrNe : ∀ (im : Imem) (k j : Nat) (y : BitVec 32), k < j → j < 8 →
      (im.writeWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) y).readWord
        (BitVec.ofNat 10 (outPtr.toNat / 4 + j)) =
      im.readWord (BitVec.ofNat 10 (outPtr.toNat / 4 + j)) := by
    intro im k j y hkj hj
    rw [hIdx k (by omega), hRw im k j y (by omega) hj, ite_eq_right (by omega)]
  have hWr0 : ∀ (j : Nat), 0 < j → j < 8 →
      im1.readWord (BitVec.ofNat 10 (outPtr.toNat / 4 + j)) =
      im₀.readWord (BitVec.ofNat 10 (outPtr.toNat / 4 + j)) := by
    intro j hj0 hj
    simpa only [im1, Nat.mul_zero, BitVec.add_zero] using hWrNe im₀ 0 j y0 hj0 hj
  have hr1x : im1.readWord ((outPtr + 4#32).extractLsb' 2 10) = x.l1 := by
    rw [hIdx 1 (by decide), hWr0 1 (by decide) (by decide)]
    exact hLRead 1 (by decide)
  have hr2x : im2.readWord ((outPtr + 8#32).extractLsb' 2 10) = x.l2 := by
    rw [hIdx 2 (by decide), hWrNe im1 1 2 y1 (by decide) (by decide),
      hWr0 2 (by decide) (by decide)]
    exact hLRead 2 (by decide)
  have hr3x : im3.readWord ((outPtr + 12#32).extractLsb' 2 10) = x.l3 := by
    rw [hIdx 3 (by decide), hWrNe im2 2 3 y2 (by decide) (by decide),
      hWrNe im1 1 3 y1 (by decide) (by decide), hWr0 3 (by decide) (by decide)]
    exact hLRead 3 (by decide)
  have hr4x : im4.readWord ((outPtr + 16#32).extractLsb' 2 10) = x.l4 := by
    rw [hIdx 4 (by decide), hWrNe im3 3 4 y3 (by decide) (by decide),
      hWrNe im2 2 4 y2 (by decide) (by decide), hWrNe im1 1 4 y1 (by decide) (by decide),
      hWr0 4 (by decide) (by decide)]
    exact hLRead 4 (by decide)
  have hr5x : im5.readWord ((outPtr + 20#32).extractLsb' 2 10) = x.l5 := by
    rw [hIdx 5 (by decide), hWrNe im4 4 5 y4 (by decide) (by decide),
      hWrNe im3 3 5 y3 (by decide) (by decide), hWrNe im2 2 5 y2 (by decide) (by decide),
      hWrNe im1 1 5 y1 (by decide) (by decide), hWr0 5 (by decide) (by decide)]
    exact hLRead 5 (by decide)
  have hr6x : im6.readWord ((outPtr + 24#32).extractLsb' 2 10) = x.l6 := by
    rw [hIdx 6 (by decide), hWrNe im5 5 6 y5 (by decide) (by decide),
      hWrNe im4 4 6 y4 (by decide) (by decide), hWrNe im3 3 6 y3 (by decide) (by decide),
      hWrNe im2 2 6 y2 (by decide) (by decide), hWrNe im1 1 6 y1 (by decide) (by decide),
      hWr0 6 (by decide) (by decide)]
    exact hLRead 6 (by decide)
  have hr7x : im7.readWord ((outPtr + 28#32).extractLsb' 2 10) = x.l7 := by
    rw [hIdx 7 (by decide), hWrNe im6 6 7 y6 (by decide) (by decide),
      hWrNe im5 5 7 y5 (by decide) (by decide), hWrNe im4 4 7 y4 (by decide) (by decide),
      hWrNe im3 3 7 y3 (by decide) (by decide), hWrNe im2 2 7 y2 (by decide) (by decide),
      hWrNe im1 1 7 y1 (by decide) (by decide), hWr0 7 (by decide) (by decide)]
    exact hLRead 7 (by decide)
  -- L0 (0x0cb8 -> 0x0cd4)
  let k0 := if y0.ult q then 1#32 else 0#32
  let r1 := { r₀ with gp := gpV, a5 := negQ, tp := tpV, a3 := y0, a4 := k0, t1 := c1 }
  have hl0Both : SLBlock4PreS 2 deFoldL0Blk r₀ im₀ [] ∧
      evalSLBlock4S deFoldL0Blk r₀ im₀ [] = (r1, im1, [],
        [(0x0cb8#32, none, .pure), (0x0cbc#32, none, .pure), (0x0cc0#32, none, .pure),
         (0x0cc4#32, some (false, outPtr, 4), .pure), (0x0cc6#32, none, .pure),
         (0x0cc8#32, none, .pure), (0x0ccc#32, none, .pure),
         (0x0cd0#32, some (true, outPtr, 4), .pure)]) := by
    let p1 := { r₀ with gp := gpV }
    let p2 := { r₀ with gp := gpV, a5 := negQ }
    let p3 := { r₀ with gp := gpV, a5 := negQ, tp := tpV }
    let p4 := { r₀ with gp := gpV, a5 := negQ, tp := tpV, a3 := x.l0 }
    let p5 := { r₀ with gp := gpV, a5 := negQ, tp := tpV, a3 := y0 }
    let p6 := { r₀ with gp := gpV, a5 := negQ, tp := tpV, a3 := y0, a4 := k0 }
    unfold deFoldL0Blk
    refine slBlock4S_step_eval trivial (r1 := p1)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, p1, gpV]; rw [ht0, h31]) ?_
    refine slBlock4S_step_eval trivial (r1 := p2)
      (by dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p1, p2, negQ]; rw [ht0]) ?_
    refine slBlock4S_step_eval trivial (r1 := p3)
      (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, p2, p1, p3, tpV]; rw [h31]) ?_
    refine slBlock4S_step_eval (by
      dsimp only [Mini4PreS, SRegs.get, p3, p2, p1]; rw [ha0, hz64,
        BitVec.add_zero]; exact hout.1.2)
      (r1 := p4) (by
        dsimp only [execMini4S, SRegs.get, SRegs.set, p3, p2, p1, p4]; rw [ha0, hz64,
          BitVec.add_zero, hRead0]) ?_
    refine slBlock4S_step_eval trivial (r1 := p5)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p4, p3, p2, p1, p5]; rw [ht0,
          hy0Eq]) ?_
    refine slBlock4S_step_eval trivial (r1 := p6)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p5, p4, p3, p2, p1, p6,
          k0]; rw [ht0]) ?_
    refine slBlock4S_step_eval trivial (r1 := r1)
      (by
        dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p6, p5, p4, p3, p2, p1, r1,
          k0]; rw [hc1Eq]) ?_
    refine slBlock4S_step_eval (by
      dsimp only [Mini4PreS, SRegs.get, r1]; rw [ha0, hz64,
        BitVec.add_zero]; exact hout.1)
      (r1 := r1) (im1 := im1) (by
        dsimp only [execMini4S, SRegs.get, r1, im1]; rw [ha0, hz64,
          BitVec.add_zero]) ?_
    exact ⟨trivial, rfl⟩
  have hl0 := slBlock4S_exec hc.1.1.1.1.1.1.1.1 hload hl0Both.1 hl0Both.2
  have heL0 : slBlockEndPc 0x0cb8 deFoldL0Blk = 0x0cd4 := rfl
  rw [heL0] at hl0
  -- Chain L1..L7 via opaque SRegs continuations (ZERO SRegs nesting!)
  let Inv (pc : Nat) (imX : Imem) (cCur : BitVec 32) (c : BioCoreState) (im : Imem) : Prop :=
    ∃ r : SRegs, c = r.toCore (BitVec.ofNat 32 pc) ∧ im = imX ∧ coreImemLoaded 2 imX ∧
      r.ra = r₀.ra ∧ r.sp = r₀.sp ∧ r.a0 = outPtr ∧ r.s0 = r₀.s0 ∧ r.s1 = r₀.s1 ∧
      r.x26 = r₀.x26 ∧ r.t0 = q ∧ r.gp = gpV ∧ r.a5 = negQ ∧ r.tp = tpV ∧ r.t1 = cCur
  have hL0' : CoreObsIoExec 2
      [(0x0cb8#32, none, .pure), (0x0cbc#32, none, .pure), (0x0cc0#32, none, .pure),
       (0x0cc4#32, some (false, outPtr, 4), .pure), (0x0cc6#32, none, .pure),
       (0x0cc8#32, none, .pure), (0x0ccc#32, none, .pure),
       (0x0cd0#32, some (true, outPtr, 4), .pure)]
      (fun c im => c = r₀.toCore (BitVec.ofNat 32 0x0cb8) ∧ im = im₀) (Inv 0x0cd4 im1 c1) :=
    hl0.1.conseq (fun _ _ h => h) fun _ _ ⟨hc1, him1⟩ =>
      ⟨r1, hc1, him1, hl0.2, rfl, rfl, ha0, rfl, rfl, rfl, ht0, rfl, rfl, rfl, rfl⟩
  have hStepProp : ∀ {pc k : Nat} {off : Int64} {imX : Imem} {xV cIn yV cOut : BitVec 32},
      decodeSLBlock4 2 pc 6 = some (deFoldPropBlk pc off) →
      off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * k) → k < 8 →
      imX.readWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = xV →
      xV + cIn = yV → cIn.sshiftRight 31 + (if yV.ult cIn then 1#32 else 0#32) = cOut →
      CoreObsIoExec 2 (deFoldPropTrace pc (outPtr + BitVec.ofNat 32 (4 * k)))
        (Inv pc imX cIn)
        (Inv (pc + 20) (imX.writeWord ((outPtr +
          BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) yV) cOut) := by
    intro pc k off imX xV cIn yV cOut hblk hoff hk hrd hy hc'
    exact coreObsIoExec_pointwise fun _ imC h_pt => by
        rcases h_pt with ⟨r, hcr, himr, hLr, hraR, hspR, ha0R, hs0R, hs1R, hx26R,
      ht0R, hgpR, ha5R, htpR, ht1R⟩
        subst hcr himr
        refine (deFoldProp_exec hblk hoff hk hout r imC hLr ha0R ht1R hrd hy hc').conseq
          (fun _ _ h => h)
          fun _ _ h_pt => by
            rcases h_pt with ⟨r', hcr', himr', hLr', hra', hsp', ha0', hs0', hs1', hx26', ht0',
              hgp', ha5',
            htp', ht1'⟩
            exact ⟨r', hcr', himr', hLr', hra'.trans hraR, hsp'.trans hspR, ha0', hs0'.trans hs0R,
              hs1'.trans hs1R, hx26'.trans hx26R, ht0'.trans ht0R, hgp'.trans hgpR, ha5'.trans ha5R,
              htp'.trans htpR, ht1'⟩
  have hStepSubQ : ∀ {pc k : Nat} {off : Int64} {imX : Imem} {xV cIn yV cOut : BitVec 32},
      decodeSLBlock4 2 pc 10 = some (deFoldSubQBlk pc off) →
      off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * k) → k < 8 →
      imX.readWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = xV →
      xV + cIn + negQ = yV →
      cIn.sshiftRight 31 + (if (xV + cIn).ult cIn then 1#32 else 0#32) + tpV +
        (if yV.ult negQ then 1#32 else 0#32) = cOut →
      CoreObsIoExec 2 (deFoldSubQTrace pc (outPtr + BitVec.ofNat 32 (4 * k)))
        (Inv pc imX cIn)
        (Inv (pc + 32) (imX.writeWord ((outPtr +
          BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) yV) cOut) := by
    intro pc k off imX xV cIn yV cOut hblk hoff hk hrd hy hc'
    exact coreObsIoExec_pointwise fun _ imC h_pt => by
        rcases h_pt with ⟨r, hcr, himr, hLr, hraR, hspR, ha0R, hs0R, hs1R, hx26R,
      ht0R, hgpR, ha5R, htpR, ht1R⟩
        subst hcr himr
        refine (deFoldSubQ_exec hblk hoff hk hout r imC hLr ha0R ht1R ha5R htpR hrd hy hc').conseq
          (fun _ _ h => h)
          fun _ _ h_pt => by
            rcases h_pt with ⟨r', hcr', himr', hLr', hra', hsp', ha0', hs0', hs1', hx26', ht0',
              hgp', ha5',
            htp', ht1'⟩
            exact ⟨r', hcr', himr', hLr', hra'.trans hraR, hsp'.trans hspR, ha0', hs0'.trans hs0R,
              hs1'.trans hs1R, hx26'.trans hx26R, ht0'.trans ht0R, hgp'.trans hgpR, ha5', htp',
                ht1'⟩
  have hL1 := hStepProp hc.1.1.1.1.1.1.1.2 (k := 1) rfl (by decide) hr1x hy1Eq hc2Eq
  have hL2 := hStepProp hc.1.1.1.1.1.1.2 (k := 2) rfl (by decide) hr2x hy2Eq hc3Eq
  have hL3 := hStepSubQ hc.1.1.1.1.1.2 (k := 3) rfl (by decide) hr3x hy3Eq hc4Eq
  have hL4 := hStepProp hc.1.1.1.1.2 (k := 4) rfl (by decide) hr4x hy4Eq hc5Eq
  have hL5 := hStepProp hc.1.1.1.2 (k := 5) rfl (by decide) hr5x hy5Eq hc6Eq
  have hL6 := hStepSubQ hc.1.1.2 (k := 6) rfl (by decide) hr6x hy6Eq hc7Eq
  have hL7 : CoreObsIoExec 2
      ([(0x0d64#32, none, .pure), (0x0d68#32, some (false, outPtr + 28#32, 4), .pure),
        (0x0d6a#32, none, .pure), (0x0d6c#32, none, .pure), (0x0d70#32, none, .pure),
        (0x0d74#32, none, .pure), (0x0d78#32, none, .pure), (0x0d7c#32, none, .pure),
        (0x0d80#32, none, .pure), (0x0d84#32, some (true, outPtr + 28#32, 4), .pure)] ++
       [(0x0d88#32, none, .pure)])
      (Inv 0x0d64 im7 c7)
      (fun c' im' =>
        ∃ rF : SRegs, c' = rF.toCore (r₀.x26 &&& ~~~1#32) ∧ im' = im8 ∧ coreImemLoaded 2 im8 ∧
          rF.ra = r₀.ra ∧ rF.sp = r₀.sp ∧ rF.a0 = outPtr ∧ rF.s0 = r₀.s0 ∧ rF.s1 = r₀.s1 ∧
          rF.x26 = r₀.x26 ∧ rF.t0 = c8) :=
    coreObsIoExec_pointwise fun _ _ h_pt => by
      rcases h_pt with ⟨r7, hcr7, himr7, hLr7, hra7, hsp7, ha07, hs07, hs17, hx267,
      ht07, hgp7, _, _, ht17⟩
      subst hcr7 himr7
      let y7_1 := x.l7 + c7
      let k7_1 := if y7_1.ult c7 then 1#32 else 0#32
      let c7_1 := c7.sshiftRight 31 + k7_1
      let k7_2 := if y7.ult q then 1#32 else 0#32
      let r8 :=
        { r7 with
          t2 := c7.sshiftRight 31, a3 := y7, a4 := k7_2, t1 := c7_1 + gpV,
          t0 := c8 }
      have hl7Both : SLBlock4PreS 2 deFoldL7Blk r7 im7 [] ∧
          evalSLBlock4S deFoldL7Blk r7 im7 [] = (r8, im8, [],
            [(0x0d64#32, none, .pure), (0x0d68#32, some (false, outPtr + 28#32, 4), .pure),
             (0x0d6a#32, none, .pure), (0x0d6c#32, none, .pure), (0x0d70#32, none, .pure),
             (0x0d74#32, none, .pure), (0x0d78#32, none, .pure), (0x0d7c#32, none, .pure),
             (0x0d80#32, none, .pure), (0x0d84#32, some (true, outPtr + 28#32, 4), .pure)]) := by
        let p1 := { r7 with t2 := c7.sshiftRight 31 }
        let p2 := { r7 with t2 := c7.sshiftRight 31, a3 := x.l7 }
        let p3 := { r7 with t2 := c7.sshiftRight 31, a3 := y7_1 }
        let p4 := { r7 with t2 := c7.sshiftRight 31, a3 := y7_1, a4 := k7_1 }
        let p5 := { r7 with t2 := c7.sshiftRight 31, a3 := y7_1, a4 := k7_1, t1 := c7_1 }
        let p6 := { r7 with t2 := c7.sshiftRight 31, a3 := y7, a4 := k7_1, t1 := c7_1 }
        let p7 := { r7 with t2 := c7.sshiftRight 31, a3 := y7, a4 := k7_2, t1 := c7_1 }
        let p8 := { r7 with t2 := c7.sshiftRight 31, a3 := y7, a4 := k7_2, t1 := c7_1 + gpV }
        unfold deFoldL7Blk
        refine slBlock4S_step_eval trivial (r1 := p1)
          (by dsimp only [execMini4S, evalImmOp4, SRegs.get, SRegs.set, p1]; rw [ht17, h31]) ?_
        refine slBlock4S_step_eval (by
          dsimp only [Mini4PreS, SRegs.get, p1]; rw [ha07,
            h28]; exact isLocalWordAddr_off hout.1.2 (k := 7) (by omega))
          (r1 := p2) (by
            dsimp only [execMini4S, SRegs.get, SRegs.set, p1, p2]; rw [ha07, h28,
              hr7x]) ?_
        refine slBlock4S_step_eval trivial (r1 := p3)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p2, p1, p3,
              y7_1]; rw [ht17]) ?_
        refine slBlock4S_step_eval trivial (r1 := p4)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p3, p2, p1, p4,
              k7_1]; rw [ht17]) ?_
        refine slBlock4S_step_eval trivial (r1 := p5)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p4, p3, p2, p1, p5,
              c7_1]) ?_
        refine slBlock4S_step_eval trivial (r1 := p6)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p5, p4, p3, p2, p1, p6,
              y7_1]; rw [ht07, hy7Eq]) ?_
        refine slBlock4S_step_eval trivial (r1 := p7)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p6, p5, p4, p3, p2, p1, p7,
              k7_2]; rw [ht07]) ?_
        refine slBlock4S_step_eval trivial (r1 := p8)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p7, p6, p5, p4, p3, p2, p1,
              p8]; rw [hgp7]) ?_
        refine slBlock4S_step_eval trivial (r1 := r8)
          (by
            dsimp only [execMini4S, evalBinOp4, SRegs.get, SRegs.set, p8, p7, p6, p5, p4, p3, p2,
              p1, r8, c7_1, k7_1, k7_2, y7_1]; rw [hc8Eq]) ?_
        refine slBlock4S_step_eval (by
          dsimp only [Mini4PreS, SRegs.get, r8]; rw [ha07,
            h28]; exact isCoreStackAddr_off hout.1 (k := 7) (by omega))
          (r1 := r8) (im1 := im8) (by
            dsimp only [execMini4S, SRegs.get, r8, im8]; rw [ha07,
              h28]) ?_
        exact ⟨trivial, rfl⟩
      have hl7 := slBlock4S_exec hc.1.2 hLr7 hl7Both.1 hl7Both.2
      have heL7 : slBlockEndPc 0x0d64 deFoldL7Blk = 0x0d88 := rfl
      rw [heL7] at hl7
      have hjr := jrX26S_exec hc.2 r8 im8 hl7.2
      refine (hl7.1.trans hjr).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => by
        rw [hc', him']
        exact ⟨r8, by rw [show r8.x26 = r₀.x26 from hx267], rfl, hl7.2, hra7, hsp7, ha07, hs07,
          hs17, hx267, rfl⟩
  have hall :=
    ((((((hL0'.trans hL1).trans hL2).trans hL3).trans hL4).trans hL5).trans hL6).trans hL7
  have htr : (((((([(0x0cb8#32, none, .pure), (0x0cbc#32, none, .pure), (0x0cc0#32, none, .pure),
      (0x0cc4#32, some (false, outPtr, 4), .pure), (0x0cc6#32, none, .pure),
      (0x0cc8#32, none, .pure), (0x0ccc#32, none, .pure),
      (0x0cd0#32, some (true, outPtr, 4), .pure)] ++
      deFoldPropTrace 0x0cd4 (outPtr + 4#32)) ++
      deFoldPropTrace 0x0ce8 (outPtr + 8#32)) ++
      deFoldSubQTrace 0x0cfc (outPtr + 12#32)) ++
      deFoldPropTrace 0x0d1c (outPtr + 16#32)) ++
      deFoldPropTrace 0x0d30 (outPtr + 20#32)) ++
      deFoldSubQTrace 0x0d44 (outPtr + 24#32)) ++
      ([(0x0d64#32, none, .pure), (0x0d68#32, some (false, outPtr + 28#32, 4), .pure),
        (0x0d6a#32, none, .pure), (0x0d6c#32, none, .pure), (0x0d70#32, none, .pure),
        (0x0d74#32, none, .pure), (0x0d78#32, none, .pure), (0x0d7c#32, none, .pure),
        (0x0d80#32, none, .pure), (0x0d84#32, some (true, outPtr + 28#32, 4), .pure)] ++
       [(0x0d88#32, none, .pure)]) = dePFoldC2Trace outPtr := by
    simp only [dePFoldC2Trace, List.append_assoc, List.cons_append, List.nil_append]
  rw [htr] at hall
  -- Read all 8 updated words from im8!
  have hIm8Eq : imemReadFe8 im8 outPtr = Fe8.mk y0 y1 y2 y3 y4 y5 y6 y7 := by
    have hdiv : ∀ m : Nat,
      m < 8 → (outPtr + BitVec.ofNat 32 (4 * m)).toNat / 4 = outPtr.toNat / 4 + m :=
      fun m hm =>
        by have hal := hout.1.2.2; have hfit := hout.2; rw [bv32_add_const_toNat (by omega)]; omega
    have hrd : ∀ j : Nat, j < 8 →
        im8.readWord (BitVec.ofNat 10 (outPtr.toNat / 4 + j)) =
        match j with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3
                     | 4 => y4 | 5 => y5 | 6 => y6 | _ => y7 := by
      intro j hj
      rw [show im8 = im7.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 +
        7)) y7 by rw [← hIdx 7 (by decide)],
        hRw _ 7 j _ (by decide) hj,
        show im7 = im6.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 +
          6)) y6 by rw [← hIdx 6 (by decide)],
        hRw _ 6 j _ (by decide) hj,
        show im6 = im5.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 +
          5)) y5 by rw [← hIdx 5 (by decide)],
        hRw _ 5 j _ (by decide) hj,
        show im5 = im4.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 +
          4)) y4 by rw [← hIdx 4 (by decide)],
        hRw _ 4 j _ (by decide) hj,
        show im4 = im3.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 +
          3)) y3 by rw [← hIdx 3 (by decide)],
        hRw _ 3 j _ (by decide) hj,
        show im3 = im2.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 +
          2)) y2 by rw [← hIdx 2 (by decide)],
        hRw _ 2 j _ (by decide) hj,
        show im2 = im1.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 +
          1)) y1 by rw [← hIdx 1 (by decide)],
        hRw _ 1 j _ (by decide) hj,
        show im1 = im₀.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 + 0)) y0 by rw [← hIdx0],
        hRw _ 0 j _ (by decide) hj]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold imemReadFe8
    have h0' : im8.readWord (BitVec.ofNat 10 (outPtr.toNat / 4)) = y0 := hrd 0 (by decide)
    rw [h0', hdiv 1 (by decide), hrd 1 (by decide), hdiv 2 (by decide), hrd 2 (by decide),
      hdiv 3 (by decide), hrd 3 (by decide), hdiv 4 (by decide), hrd 4 (by decide),
      hdiv 5 (by decide), hrd 5 (by decide), hdiv 6 (by decide), hrd 6 (by decide),
      hdiv 7 (by decide), hrd 7 (by decide)]
    rfl
  -- Telescope all 8 limb arithmetic equations!
  have ⟨bc8, hTelescope⟩ := dePFold_limbs_arith hqB hy0Eq hc1Eq hy1Eq hc2Eq hy2Eq hc3Eq
    hy3Eq hc4Eq hy4Eq hc5Eq hy5Eq hc6Eq hy6Eq hc7Eq hy7Eq hc8Eq
  have hAgr8 : imemAgreeOutside im₀ im8 (outPtr.toNat / 4) (outPtr.toNat / 4 + 8) :=
    hWrAgr _ 7 _ (by decide) (hWrAgr _ 6 _ (by decide) (hWrAgr _ 5 _ (by decide)
      (hWrAgr _ 4 _ (by decide) (hWrAgr _ 3 _ (by decide) (hWrAgr _ 2 _ (by decide)
        (hWrAgr _ 1 _ (by decide) (by
          simpa only [im1, Nat.mul_zero, BitVec.add_zero] using
            hWrAgr im₀ 0 y0 (by decide) (imemAgreeOutside_refl _ _ _))))))))
  refine hall.conseq (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨r8, hc', him', hL8, hra8, hsp8, ha08, hs08, hs18, hx268, ht08⟩
  rw [him', hIm8Eq]
  exact ⟨r8, hc', hL8, hra8, hsp8, ha08, hs08, hs18, hx268, by rw [ht08]; exact bc8,
    by rw [ht08]; exact hTelescope, hAgr8⟩

/-! ## 4. Top-Level Core 2 `sg_update_de_p` (`c2@0x0ca8`) -/

/-- Certified execution of Core 2 `sg_update_de_p` (`0x0ca8`).
Allows `outPtr` to equal `dPtr` or `ePtr` or be disjoint from them! -/
theorem sgUpdateDeP_c2_exec {c₀ : BioCoreState} {im₀ : Imem}
    {outPtr dPtr ePtr u v ra : BitVec 32}
    (hload : coreImemLoaded 2 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0ca8#32)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = dPtr)
    (ha2 : c₀.regs.get .a2 = ePtr) (hs0 : c₀.regs.get .s0 = u)
    (hs1 : c₀.regs.get .s1 = v) (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hdLoc : isLocalWordAddr dPtr ∧ dPtr.toNat + 32 ≤ 0x1000)
    (heLoc : isLocalWordAddr ePtr ∧ ePtr.toNat + 32 ≤ 0x1000)
    (hdAlias : dPtr = outPtr ∨ dPtr.toNat + 32 ≤ outPtr.toNat ∨ outPtr.toNat + 32 ≤ dPtr.toNat)
    (heAlias : ePtr = outPtr ∨ ePtr.toNat + 32 ≤ outPtr.toNat ∨ outPtr.toNat + 32 ≤ ePtr.toNat)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    CoreObsIoExec 2 (sgUpdateDePC2Trace outPtr dPtr ePtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .s0 = u ∧ c'.regs.get .s1 = v ∧
        ((imemReadFe8 im' outPtr).val : Int) % (p256 : Int) =
          (u.toInt * ((imemReadFe8 im₀ dPtr).val : Int) +
            v.toInt * ((imemReadFe8 im₀ ePtr).val : Int)) % (p256 : Int) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  have hc := c2_sgUpdateDeP_cert
  unfold checkSgUpdateDePC2 at hc
  simp only [Bool.and_eq_true] at hc
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 0x0ca8) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  let D : Int := ((imemReadFe8 im₀ dPtr).val : Int)
  let E : Int := ((imemReadFe8 im₀ ePtr).val : Int)
  let K : Int := (2 ^ 256 : Int) - (p256 : Int)
  have hKB : 0 ≤ K ∧ K < 2 ^ 224 := by
    dsimp only [K, p256]
    decide
  have hj1 := jalX26S_exec hc.1.1.1 r₀ im₀ hload (tgtPc := 0x0c60) (by decide) (by decide)
  have hmac := deMac8_c2_exec (r₀ := { r₀ with x26 := 0x0cac#32 }) (im₀ := im₀) hload
    ha0 ha1 ha2 hs0 hs1 hout hdLoc heLoc hdAlias heAlias huv
  have hfold1 := coreObsIoExec_pointwise (cid := 2)
    (tr := [(0x0cac#32, none, .pure)] ++ dePFoldC2Trace outPtr)
    (P := fun c₁ im₁ =>
      ∃ r₁ : SRegs, c₁ = r₁.toCore (BitVec.ofNat 32 0x0cac) ∧ coreImemLoaded 2 im₁ ∧
        r₁.ra = ra ∧ r₁.sp = c₀.regs.get .sp ∧ r₁.a0 = outPtr ∧ r₁.s0 = u ∧ r₁.s1 = v ∧
        r₁.t0.toInt.natAbs ≤ 2 ^ 30 ∧
        ((imemReadFe8 im₁ outPtr).val : Int) + 2 ^ 256 * r₁.t0.toInt = u.toInt * D + v.toInt * E ∧
        imemAgreeOutside im₀ im₁ (outPtr.toNat / 4) (outPtr.toNat / 4 + 8))
    (Q := fun c₂ im₂ =>
      ∃ r₂ : SRegs, c₂ = r₂.toCore (BitVec.ofNat 32 0x0cb0) ∧ coreImemLoaded 2 im₂ ∧
        r₂.ra = ra ∧ r₂.sp = c₀.regs.get .sp ∧ r₂.a0 = outPtr ∧ r₂.s0 = u ∧ r₂.s1 = v ∧
        r₂.t0.toInt.natAbs ≤ 1 ∧
        ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt =
          ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt ∧
        (-(2 ^ 254 : Int) < ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt ∧
         ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt < 2 ^ 256 + 2 ^ 254) ∧
        (((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt) % (p256 : Int) =
          (u.toInt * D + v.toInt * E) % (p256 : Int) ∧
        imemAgreeOutside im₀ im₂ (outPtr.toNat / 4) (outPtr.toNat / 4 + 8))
    fun c₁ im₁ h_pt => by
      rcases h_pt with ⟨r₁, hc1, hL1, hra1, hsp1, ha01, hs01, hs11, hq0B, hEq1, hAgr1⟩
      have hj2 := jalX26S_exec hc.1.1.2 r₁ im₁ hL1 (tgtPc := 0x0cb8) (by decide) (by decide)
      have hf1 := dePFold_c2_exec (r₀ := { r₁ with x26 := 0x0cb0#32 }) (im₀ := im₁)
        hL1 ha01 rfl hout hq0B
      refine (hj2.trans hf1).conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc1, him'⟩)
        fun c₂ im₂ h_pt => by
          rcases h_pt with ⟨r₂, hc2, hL2, hra2, hsp2, ha02, hs02, hs12, _, _, hF1Eq, hAgr2⟩
          have hx1Lt : ((imemReadFe8 im₁ outPtr).val : Int) < 2 ^ 256 := by
            have := (imemReadFe8 im₁ outPtr).val_lt
            omega
          have hx1Nn : (0 : Int) ≤ ((imemReadFe8 im₁ outPtr).val : Int) := Int.natCast_nonneg _
          have hx2Lt : ((imemReadFe8 im₂ outPtr).val : Int) < 2 ^ 256 := by
            have := (imemReadFe8 im₂ outPtr).val_lt
            omega
          have hx2Nn : (0 : Int) ≤ ((imemReadFe8 im₂ outPtr).val : Int) := Int.natCast_nonneg _
          have hqKLo : -(2 ^ 254 : Int) < r₁.t0.toInt * K := by
            have h1 := Int.mul_le_mul_of_nonneg_right
              (show -(2 ^ 30 : Int) ≤ r₁.t0.toInt by omega) hKB.1
            have h2 : -(2 ^ 254 : Int) < -(2 ^ 30 : Int) * K := by
              dsimp only [K, p256]
              decide
            omega
          have hqKHi : r₁.t0.toInt * K < 2 ^ 254 := by
            have h1 := Int.mul_le_mul_of_nonneg_right (show r₁.t0.toInt ≤ 2 ^ 30 by omega) hKB.1
            have h2 : (2 ^ 30 : Int) * K < 2 ^ 254 := by
              dsimp only [K, p256]
              decide
            omega
          have hRange : -(2 ^ 254 : Int) < ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 *
            r₂.t0.toInt ∧
              ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt < 2 ^ 256 + 2 ^ 254 := by
            have hF1' : ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt =
                ((imemReadFe8 im₁ outPtr).val : Int) + r₁.t0.toInt * K := hF1Eq
            rw [hF1']
            omega
          have hq1B : r₂.t0.toInt.natAbs ≤ 1 := by omega
          have hMod1 : (((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 *
            r₂.t0.toInt) % (p256 : Int) =
              (u.toInt * D + v.toInt * E) % (p256 : Int) := by
            rw [hF1Eq, ← hEq1]
            have hdiff : ((imemReadFe8 im₁ outPtr).val : Int) + r₁.t0.toInt * K =
                (((imemReadFe8 im₁ outPtr).val : Int) + 2 ^ 256 * r₁.t0.toInt) +
                (p256 : Int) * (-r₁.t0.toInt) := by
              have hKp : r₁.t0.toInt * K = 2 ^ 256 * r₁.t0.toInt + (p256 : Int) *
                (-r₁.t0.toInt) := by
                dsimp only [K]
                rw [Int.mul_sub, Int.mul_neg, Int.mul_comm r₁.t0.toInt, Int.mul_comm r₁.t0.toInt]
                omega
              omega
            rw [hdiff, Int.add_mul_emod_self_left]
          exact ⟨r₂, by dsimp only at hc2; rw [show (0x0cb0#32 : BitVec 32) &&& ~~~1#32 =
            0x0cb0#32 from rfl] at hc2; exact hc2,
            hL2, hra2.trans hra1, hsp2.trans hsp1, ha02,
            hs02.trans hs01, hs12.trans hs11, hq1B, rfl, hRange, hMod1,
            imemAgreeOutside_trans hAgr1 hAgr2⟩
  have hfold2 := coreObsIoExec_pointwise (cid := 2)
    (tr := [(0x0cb0#32, none, .pure)] ++ dePFoldC2Trace outPtr ++ [(0x0cb4#32, none, .pure)])
    (P := fun c₂ im₂ =>
      ∃ r₂ : SRegs, c₂ = r₂.toCore (BitVec.ofNat 32 0x0cb0) ∧ coreImemLoaded 2 im₂ ∧
        r₂.ra = ra ∧ r₂.sp = c₀.regs.get .sp ∧ r₂.a0 = outPtr ∧ r₂.s0 = u ∧ r₂.s1 = v ∧
        r₂.t0.toInt.natAbs ≤ 1 ∧
        ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt =
          ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt ∧
        (-(2 ^ 254 : Int) < ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt ∧
         ((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt < 2 ^ 256 + 2 ^ 254) ∧
        (((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt) % (p256 : Int) =
          (u.toInt * D + v.toInt * E) % (p256 : Int) ∧
        imemAgreeOutside im₀ im₂ (outPtr.toNat / 4) (outPtr.toNat / 4 + 8))
    (Q := fun c' im' =>
      coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧
      c'.regs.get .ra = ra ∧ c'.regs.get .a0 = outPtr ∧
      c'.regs.get .s0 = u ∧ c'.regs.get .s1 = v ∧
      ((imemReadFe8 im' outPtr).val : Int) % (p256 : Int) =
        (u.toInt * D + v.toInt * E) % (p256 : Int) ∧
      imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8))
    fun c₂ im₂ h_pt => by
      rcases h_pt with ⟨r₂, hc2, hL2, hra2, hsp2, ha02, hs02, hs12, hq1B, _, hRange2, hMod2, hAgr2⟩
      have hj3 := jalX26S_exec hc.1.2 r₂ im₂ hL2 (tgtPc := 0x0cb8) (by decide) (by decide)
      have hf2 := dePFold_c2_exec (r₀ := { r₂ with x26 := 0x0cb4#32 }) (im₀ := im₂)
        hL2 ha02 rfl hout (Nat.le_trans hq1B (by decide))
      have hret := coreObsIoExec_pointwise (cid := 2) (tr := [(0x0cb4#32, none, .pure)])
        (P := fun c₃ im₃ =>
          ∃ r₃ : SRegs, c₃ = r₃.toCore (BitVec.ofNat 32 0x0cb4) ∧ coreImemLoaded 2 im₃ ∧
            r₃.ra = ra ∧ r₃.sp = c₀.regs.get .sp ∧ r₃.a0 = outPtr ∧ r₃.s0 = u ∧ r₃.s1 = v ∧
            ((imemReadFe8 im₃ outPtr).val : Int) + 2 ^ 256 * r₃.t0.toInt =
              ((imemReadFe8 im₂ outPtr).val : Int) + r₂.t0.toInt * K ∧
            imemAgreeOutside im₂ im₃ (outPtr.toNat / 4) (outPtr.toNat / 4 + 8))
        (Q := fun c' im' =>
          coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧
          c'.regs.get .ra = ra ∧ c'.regs.get .a0 = outPtr ∧
          c'.regs.get .s0 = u ∧ c'.regs.get .s1 = v ∧
          ((imemReadFe8 im' outPtr).val : Int) % (p256 : Int) =
            (u.toInt * D + v.toInt * E) % (p256 : Int) ∧
          imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8))
        fun c₃ im₃ h_pt => by
          rcases h_pt with ⟨r₃, hc3, hL3, hra3, hsp3, ha03, hs03, hs13, hF2Eq, hAgr3⟩
          exact (retS_exec hc.2 r₃ im₃ hL3).conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc3, him'⟩)
            fun c' im' ⟨hc', him'⟩ => by
              rw [hc', him']
              have hx2Lt : ((imemReadFe8 im₂ outPtr).val : Int) < 2 ^ 256 := by
                have := (imemReadFe8 im₂ outPtr).val_lt
                omega
              have hx2Nn : (0 : Int) ≤ ((imemReadFe8 im₂ outPtr).val : Int) := Int.natCast_nonneg _
              have hx3Lt : ((imemReadFe8 im₃ outPtr).val : Int) < 2 ^ 256 := by
                have := (imemReadFe8 im₃ outPtr).val_lt
                omega
              have hx3Nn : (0 : Int) ≤ ((imemReadFe8 im₃ outPtr).val : Int) := Int.natCast_nonneg _
              -- Case split r₂.t0.toInt ∈ {-1, 0, 1} -> r₃.t0.toInt = 0!
              have hq2Z : r₃.t0.toInt = 0 := by
                have hKLt : 0 ≤ K ∧ K < 2 ^ 224 := hKB
                rcases (show r₂.t0.toInt = -1 ∨ r₂.t0.toInt = 0 ∨ r₂.t0.toInt = 1 by omega) with
                  hq | hq | hq <;> rw [hq] at hRange2 hF2Eq <;> omega
              have hMod3 : ((imemReadFe8 im₃ outPtr).val : Int) % (p256 : Int) =
                  (u.toInt * D + v.toInt * E) % (p256 : Int) := by
                rw [hq2Z, Int.mul_zero, Int.add_zero] at hF2Eq
                rw [hF2Eq, ← hMod2]
                have hdiff : ((imemReadFe8 im₂ outPtr).val : Int) + r₂.t0.toInt * K =
                    (((imemReadFe8 im₂ outPtr).val : Int) + 2 ^ 256 * r₂.t0.toInt) +
                    (p256 : Int) * (-r₂.t0.toInt) := by
                  have hKp : r₂.t0.toInt * K = 2 ^ 256 * r₂.t0.toInt + (p256 : Int) *
                    (-r₂.t0.toInt) := by
                    dsimp only [K]
                    rw [Int.mul_sub, Int.mul_neg, Int.mul_comm r₂.t0.toInt,
                      Int.mul_comm r₂.t0.toInt]
                    omega
                  omega
                rw [hdiff, Int.add_mul_emod_self_left]
              exact ⟨hL3, rfl, rfl, by rw [show r₃.ra = ra from hra3]; rfl,
                hsp3, hra3, ha03, hs03, hs13, hMod3, imemAgreeOutside_trans hAgr2 hAgr3⟩
      refine ((hj3.trans (hf2.conseq (fun _ _ h => h) fun _ _ h_pt => by
        rcases h_pt with ⟨r₃, hc3, hL3, hra3, hsp3, ha03, hs03,
        hs13, _, _, hF2Eq, hAgr3⟩
        exact ⟨r₃, by dsimp only at hc3; rw [show (0x0cb4#32 : BitVec 32) &&& ~~~1#32 =
          0x0cb4#32 from rfl] at hc3; exact hc3,
          hL3, hra3.trans hra2, hsp3.trans hsp2, ha03, hs03.trans hs02,
          hs13.trans hs12, hF2Eq, hAgr3⟩)).trans hret).conseq
        (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc2, him'⟩) (fun _ _ h => h)
  have hall := ((hj1.trans (hmac.conseq (fun _ _ h => h)
    fun _ _ h_pt => by
      rcases h_pt with ⟨r₁, hc1, hL1, hra1, hsp1, ha01, hs01, hs11, _, ht01, hEq1, hAgr1⟩
      exact ⟨r₁, by dsimp only at hc1; rw [show (0x0cac#32 : BitVec 32) &&& ~~~1#32 =
        0x0cac#32 from rfl] at hc1; exact hc1,
        hL1, hra1.trans hra, hsp1, ha01, hs01, hs11, ht01, hEq1, hAgr1⟩)).trans
    hfold1).trans hfold2
  have htr : ((([(0x0ca8#32, none, .pure)] ++ deMac8C2Trace outPtr dPtr ePtr) ++
      ([(0x0cac#32, none, .pure)] ++ dePFoldC2Trace outPtr)) ++
      ([(0x0cb0#32, none, .pure)] ++ dePFoldC2Trace outPtr ++ [(0x0cb4#32, none, .pure)])) =
      sgUpdateDePC2Trace outPtr dPtr ePtr := by
    simp only [sgUpdateDePC2Trace, List.append_assoc, List.cons_append, List.nil_append]
  rw [htr] at hall
  exact hall.conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc0Eq.symm, him'⟩) (fun _ _ h => h)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

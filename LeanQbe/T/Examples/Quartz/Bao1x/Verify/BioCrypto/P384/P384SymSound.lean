/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384SymKit

/-!
# Soundness of `P384SymKit` Symbolic Executor, Branches, & Loop Combinators (`P384SymSound`)

Strictly `<= std3`, zero `sorry`, zero `native_decide`, zero `bv_decide`:
1. **`p384SymTrace_sound`**: Every checked straight-line trace `tr` accepted by `p384SymTrace`
   induces a genuine panic-free `P384SafeSteps tr.length st0 st1` execution directly over
   `Kraken.RISCV.byteStep1 .rv32imacM p384Bytes P384_BASE`!
2. **Branch & Return Single-Step Rules**: `p384Step_beq`, `p384Step_bne`, `p384Step_bltu`,
   `p384Step_bgeu`, `p384Step_blt`, and `p384Step_ret`.
3. **General Loop Induction Combinator (`p384Loop_ind`)**: Composes arbitrary counted loops into
   `P384SafeSteps`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-! ## 1. Low-Level `execDecoded` & `byteStep1` Helpers -/

private theorem bv32_signExtend_self (x : BitVec 32) : x.signExtend 32 = x := by
  apply BitVec.eq_of_toInt_eq; simp

private theorem bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem p384Pc32_add_imm (cpc : BitVec 32) (imm : Int64) :
    (p384Pc64 cpc + imm).toBitVec.setWidth 32 = cpc + imm.toBitVec.setWidth 32 := by
  unfold p384Pc64
  rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans cpc.isLt (by decide))]
  have hd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod_mod]

private theorem p384BaseOf_eq_of_get {m : P384Mem} {tag : Nat} {r : P384Region}
    (h : m.get tag = some r) : m.baseOf tag = r.base := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    dsimp only [P384Mem.get] at h; injection h with heq; subst heq; rfl
  | _ + 6 => cases h

private theorem p384RegsAgree_setMem {m : P384Mem} {tag : Nat} {r r' : P384Region}
    {cr : CryptoRegsV2} {rf : RegFile 32}
    (hGet : m.get tag = some r) (hBase : r'.base = r.base)
    (hAg : p384RegsAgree m cr rf) :
    p384RegsAgree (m.set tag r') cr rf := by
  have hBaseEq : ∀ t, (m.set tag r').baseOf t = m.baseOf t := by
    intro t
    match tag, t with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 =>
      dsimp only [P384Mem.get] at hGet; injection hGet with hEq; subst hEq
      simpa [P384Mem.set, P384Mem.baseOf] using hBase
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, _ + 6
    | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, _ + 6
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, _ + 6
    | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, _ + 6
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, _ + 6
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, _ + 6 => rfl
    | _ + 6, _ => cases hGet
  intro reg
  obtain ⟨h1, h2⟩ := hAg reg
  refine ⟨h1, ?_⟩
  cases hR : cr.get reg with
  | val _ => trivial
  | ptr t b o =>
    rw [hR] at h2
    dsimp only [p384RValValid] at h2 ⊢
    rw [hBaseEq t]; exact h2

private theorem execDecoded_setReg {st : MachineState 32} {cpc : BitVec 32} {sz : Nat}
    {op : Operation} {rd : Reg} {val : BitVec 32}
    (hPc : st.pc = p384Pc64 cpc)
    (hOp : ∀ (kBr : Int64 → MachineData 32 → Effects 32),
      letI : Kraken.Labels := ⟨fun _ => none⟩
      op.interp .rv32imacM ⟨p384Pc64 cpc, p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩ st.data
        (fun d' => .done ⟨d', p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩) kBr =
        .done ⟨{ st.data with regs := st.data.regs.set rd val },
               p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩) :
    (execDecoded .rv32imacM st sz ⟨op⟩ .done).All
      (fun s => s = ⟨{ st.data with regs := st.data.regs.set rd val },
                      p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩) := by
  cases st with | mk d p =>
    dsimp only at hPc hOp ⊢
    subst hPc
    unfold execDecoded Instr.interp
    dsimp only [Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
    rw [show (p384Pc64 cpc).toBitVec.setWidth 32 = cpc from p384Pc32_p384Pc64 cpc]
    letI : Kraken.Labels := ⟨fun _ => none⟩
    change (Operation.interp .rv32imacM op ⟨p384Pc64 cpc, p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩ d
      (fun d' => .done ⟨d', p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩) _).All _
    rw [hOp]; rfl

private theorem p384Step_of_exec_gen (img : ByteArray) {pc : BitVec 32} {sz : Nat} {op : Operation}
    {st st' : MachineState 32}
    (hPc : st.pc = p384Pc64 pc) (hSafe : p384PcSafe pc)
    (hStepB : stepB .rv32imacM img P384_BASE ⟨st.data, p384Pc64 pc⟩ .done =
      execDecoded .rv32imacM ⟨st.data, p384Pc64 pc⟩ sz ⟨op⟩ .done)
    (hExec : (execDecoded .rv32imacM st sz ⟨op⟩ .done).All (fun s => s = st')) :
    P384SafeStepsGen img 1 st st' := by
  cases st with | mk d p =>
    dsimp only at hPc hStepB hExec ⊢
    subst hPc
    have hB : byteStep1 .rv32imacM img P384_BASE ⟨d, p384Pc64 pc⟩ (fun s => s = st') := by
      unfold byteStep1; rw [hStepB]; exact hExec
    exact .step rfl hSafe hB (.refl st')

private theorem p384Step_of_exec {pc : BitVec 32} {sz : Nat} {op : Operation}
    {st st' : MachineState 32}
    (hPc : st.pc = p384Pc64 pc) (hSafe : p384PcSafe pc)
    (hDec : p384FetchDecode pc = some (sz, ⟨op⟩))
    (hExec : (execDecoded .rv32imacM st sz ⟨op⟩ .done).All (fun s => s = st')) :
    P384SafeSteps 1 st st' :=
  p384Step_of_exec_gen p384Bytes hPc hSafe (stepB_of_p384FetchDecode hDec st.data) hExec

/-! ## 2. Soundness of `p384SymAlu` -/

private theorem p384SymAlu_sound {sz : Nat} {op : Operation} {cs cs' : P384SymState}
    {frame : Mem 32 → Prop} {st : MachineState 32}
    (hM : cs.Matches frame st) (hStep : p384SymAlu sz op cs = some cs') :
    ∃ st', (execDecoded .rv32imacM st sz ⟨op⟩ .done).All (fun s => s = st') ∧
      cs'.Matches frame st' := by
  rcases cs with ⟨cpc, regs, mem⟩
  rcases hM with ⟨hPc, hRegs, hMem⟩
  dsimp only at hPc hRegs hMem
  have hReg : ∀ (rd : Reg) (rv : RVal),
      cs' = ⟨cpc + BitVec.ofNat 32 sz, regs.set rd rv, mem⟩ → p384RValValid mem rv →
      (∀ (kBr : Int64 → MachineData 32 → Effects 32),
        letI : Kraken.Labels := ⟨fun _ => none⟩
        op.interp .rv32imacM ⟨p384Pc64 cpc, p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩ st.data
          (fun d' => .done ⟨d', p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩) kBr =
          .done ⟨{ st.data with regs := st.data.regs.set rd rv.eval },
                 p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩) →
      ∃ st', (execDecoded .rv32imacM st sz ⟨op⟩ .done).All (fun s => s = st') ∧
        cs'.Matches frame st' := by
    intro rd rv hEq hV hOp; subst hEq
    exact ⟨_, execDecoded_setReg hPc hOp, rfl, p384RegsAgree_set hRegs rd rv hV, hMem⟩
  cases op <;> (first | (dsimp only [p384SymAlu] at hStep; contradiction) | skip)
  case LUI rd imm =>
    cases imm <;> (first | (dsimp only [p384SymAlu] at hStep; contradiction) | skip)
    case int64 i =>
      dsimp only [p384SymAlu] at hStep; injection hStep with hEq
      refine hReg rd _ hEq.symm trivial (fun _ => ?_)
      dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!, Config.bits, Xlen.bits,
        Config.rv32imacM, RVal.eval]; rw [bv32_signExtend_self]
  case AUIPC rd imm =>
    cases imm <;> (first | (dsimp only [p384SymAlu] at hStep; contradiction) | skip)
    case int64 i =>
      dsimp only [p384SymAlu] at hStep; injection hStep with hEq
      refine hReg rd _ hEq.symm trivial (fun _ => ?_)
      dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!, Config.bits, Xlen.bits,
        Config.rv32imacM, RVal.eval]
      rw [show (p384Pc64 cpc).toBitVec.setWidth 32 = cpc from p384Pc32_p384Pc64 cpc,
        bv32_signExtend_self]
  case ADDI rd rs1 imm =>
    cases imm <;> (first | (dsimp only [p384SymAlu] at hStep; contradiction) | skip)
    case int64 i =>
      dsimp only [p384SymAlu] at hStep
      cases hR1 : regs.get rs1 with
      | ptr tag base off =>
        rw [hR1] at hStep; injection hStep with hEq
        refine hReg rd _ hEq.symm (by have hv := (hRegs rs1).2; rw [hR1] at hv; exact hv)
          (fun _ => ?_)
        dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!, Config.bits, Xlen.bits,
          Config.rv32imacM, RVal.eval]
        rw [(hRegs rs1).1, hR1]; dsimp only [RVal.eval]; rw [BitVec.add_assoc]
      | val v =>
        rw [hR1] at hStep; injection hStep with hEq
        refine hReg rd _ hEq.symm trivial (fun _ => ?_)
        dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!, Config.bits, Xlen.bits,
          Config.rv32imacM, RVal.eval]
        rw [(hRegs rs1).1, hR1]; rfl
  case SLTIU rd rs1 imm =>
    cases imm <;> (first | (dsimp only [p384SymAlu] at hStep; contradiction) | skip)
    case int64 i =>
      dsimp only [p384SymAlu] at hStep; injection hStep with hEq
      refine hReg rd _ hEq.symm trivial (fun _ => ?_)
      dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!, Config.bits, Xlen.bits,
        Config.rv32imacM]; rw [(hRegs rs1).1]; rfl
  case ANDI rd rs1 imm =>
    cases imm <;> (first | (dsimp only [p384SymAlu] at hStep; contradiction) | skip)
    case int64 i =>
      dsimp only [p384SymAlu] at hStep; injection hStep with hEq
      refine hReg rd _ hEq.symm trivial (fun _ => ?_)
      dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!, Config.bits, Xlen.bits,
        Config.rv32imacM]; rw [(hRegs rs1).1]; rfl
  case SLLI rd rs1 sh =>
    dsimp only [p384SymAlu] at hStep
    split at hStep
    · rename_i hSh; injection hStep with hEq
      have hShLt : sh < 32 := Nat.blt_eq.mp hSh
      refine hReg rd _ hEq.symm trivial (fun _ => ?_)
      dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM]
      rw [decide_eq_true hShLt, (hRegs rs1).1]; rfl
    · cases hStep
  case ADD rd rs1 rs2 =>
    dsimp only [p384SymAlu] at hStep
    cases hR1 : regs.get rs1 <;> cases hR2 : regs.get rs2 <;> rw [hR1, hR2] at hStep <;>
      dsimp only at hStep <;> injection hStep with hEq
    · refine hReg rd _ hEq.symm trivial (fun _ => ?_)
      dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM]
      rw [(hRegs rs1).1, (hRegs rs2).1, hR1, hR2]; rfl
    · refine hReg rd _ hEq.symm (by have hv := (hRegs rs2).2; rw [hR2] at hv; exact hv)
        (fun _ => ?_)
      dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM,
        RVal.eval]
      rw [(hRegs rs1).1, (hRegs rs2).1, hR1, hR2]; dsimp only [RVal.eval]
      rw [BitVec.add_comm, BitVec.add_assoc]
    · refine hReg rd _ hEq.symm (by have hv := (hRegs rs1).2; rw [hR1] at hv; exact hv)
        (fun _ => ?_)
      dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM,
        RVal.eval]
      rw [(hRegs rs1).1, (hRegs rs2).1, hR1, hR2]; dsimp only [RVal.eval]; rw [BitVec.add_assoc]
    · refine hReg rd _ hEq.symm trivial (fun _ => ?_)
      dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM]
      rw [(hRegs rs1).1, (hRegs rs2).1, hR1, hR2]; rfl
  case SUB rd rs1 rs2 =>
    dsimp only [p384SymAlu] at hStep; injection hStep with hEq
    refine hReg rd _ hEq.symm trivial (fun _ => ?_)
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM]
    rw [(hRegs rs1).1, (hRegs rs2).1]; rfl
  case SLTU rd rs1 rs2 =>
    dsimp only [p384SymAlu] at hStep; injection hStep with hEq
    refine hReg rd _ hEq.symm trivial (fun _ => ?_)
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM]
    rw [(hRegs rs1).1, (hRegs rs2).1]; rfl
  case SRL rd rs1 rs2 =>
    dsimp only [p384SymAlu] at hStep; injection hStep with hEq
    refine hReg rd _ hEq.symm trivial (fun _ => ?_)
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM]
    rw [(hRegs rs1).1, (hRegs rs2).1]; rfl
  case OR rd rs1 rs2 =>
    dsimp only [p384SymAlu] at hStep; injection hStep with hEq
    refine hReg rd _ hEq.symm trivial (fun _ => ?_)
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM]
    rw [(hRegs rs1).1, (hRegs rs2).1]; rfl
  case MUL rd rs1 rs2 =>
    dsimp only [p384SymAlu] at hStep; injection hStep with hEq
    refine hReg rd _ hEq.symm trivial (fun _ => ?_)
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM,
      Config.hasM]
    rw [(hRegs rs1).1, (hRegs rs2).1]; rfl
  case MULHU rd rs1 rs2 =>
    dsimp only [p384SymAlu] at hStep; injection hStep with hEq
    refine hReg rd _ hEq.symm trivial (fun _ => ?_)
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imacM,
      Config.hasM]
    rw [(hRegs rs1).1, (hRegs rs2).1]; rfl
  case JAL rd tgt =>
    cases tgt <;> (first | (dsimp only [p384SymAlu] at hStep; contradiction) | skip)
    case int64 imm =>
      dsimp only [p384SymAlu] at hStep
      split at hStep
      · rename_i hCond; injection hStep with hEq; subst hEq
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨hAl, _⟩, _⟩
        cases st with | mk d p =>
          dsimp only at hPc hRegs hMem ⊢; subst hPc
          refine ⟨⟨{ d with regs := d.regs.set rd (cpc + BitVec.ofNat 32 sz) },
            p384Pc64 (cpc + imm.toBitVec.setWidth 32)⟩, ?_, rfl,
            p384RegsAgree_set hRegs rd (.val (cpc + BitVec.ofNat 32 sz)) trivial, hMem⟩
          unfold execDecoded Instr.interp
          dsimp only [Operation.interp, MachineData.setReg, ConstExpr.evalBranchTarget,
            Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
          have hTgt : (p384Pc64 cpc + imm).toBitVec.setWidth 32 =
              cpc + imm.toBitVec.setWidth 32 := p384Pc32_add_imm cpc imm
          have hLink : (p384Pc64 (cpc + BitVec.ofNat 32 sz)).toBitVec.setWidth 32 =
              cpc + BitVec.ofNat 32 sz := p384Pc32_p384Pc64 _
          have hCpc : (p384Pc64 cpc).toBitVec.setWidth 32 = cpc := p384Pc32_p384Pc64 cpc
          change Kraken.Effects.All _ (if ((p384Pc64 cpc + imm).toBitVec.setWidth 32).toNat % 2 = 0
            then _ else _)
          rw [hTgt, ite_eq_left hAl]; dsimp only [Kraken.Effects.All]
          rw [hCpc]; change _ = _; rw [hLink]
      · cases hStep
  case JALR rd rs1 offset =>
    cases offset <;> (first | (dsimp only [p384SymAlu] at hStep; contradiction) | skip)
    case int64 imm =>
      dsimp only [p384SymAlu] at hStep
      split at hStep
      · rename_i hAl; injection hStep with hEq; subst hEq
        have hAl' :
            (((regs.get rs1).eval + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 :=
          beq_iff_eq.mp hAl
        cases st with | mk d p =>
          dsimp only at hPc hRegs hMem ⊢; subst hPc
          let dst := ((regs.get rs1).eval + imm.toBitVec.setWidth 32) &&& ~~~1#32
          refine ⟨⟨{ d with regs := d.regs.set rd (cpc + BitVec.ofNat 32 sz) },
            p384Pc64 dst⟩, ?_, rfl,
            p384RegsAgree_set hRegs rd (.val (cpc + BitVec.ofNat 32 sz)) trivial, hMem⟩
          unfold execDecoded Instr.interp
          dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!,
            Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
          have hCpc : (p384Pc64 cpc).toBitVec.setWidth 32 = cpc := p384Pc32_p384Pc64 cpc
          have hLink : (p384Pc64 (cpc + BitVec.ofNat 32 sz)).toBitVec.setWidth 32 =
              cpc + BitVec.ofNat 32 sz := p384Pc32_p384Pc64 _
          have hTgt : (p384Pc64 dst).toBitVec.setWidth 32 = dst := p384Pc32_p384Pc64 dst
          change Kraken.Effects.All _ (if ((p384Pc64
              ((d.regs.get rs1 + imm.toBitVec.setWidth 32) &&&
            ~~~1#32)).toBitVec.setWidth 32).toNat % 2 = 0 then _ else _)
          rw [(hRegs rs1).1]
          change Kraken.Effects.All _ (if ((p384Pc64 dst).toBitVec.setWidth 32).toNat % 2 = 0
            then _ else _)
          rw [hTgt, ite_eq_left hAl']; dsimp only [Kraken.Effects.All]
          rw [hCpc]; change _ = _; rw [hLink]
      · cases hStep

/-! ## 3. Soundness of `p384SymMem` -/

private theorem ofInt_ofBytes_toBytes32 (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v.toInt)) = v :=
  BitVec.ofInt_ofBytes_toBytes 32 4 rfl v

private theorem ofInt_ofBytes_u8 (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [Int.ofBytes]

private theorem toBytes_1_u8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
  unfold Int.toBytes
  change [UInt8.ofNat (v.toInt % 256).toNat] = [UInt8.ofBitVec v]
  congr 1
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hlt : v.toNat < 256 := v.isLt
  have hMod : v.toInt % 256 = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    · have hEq : (v.toNat : Int) - 256 = (v.toNat : Int) + (-1) * 256 := by omega
      have hPow : ((2 ^ 8 : Nat) : Int) = 256 := by decide
      rw [hPow, hEq, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  change (UInt8.ofNat (v.toInt % 256).toNat).toBitVec.toNat = v.toNat
  rw [hMod]
  simp

private theorem all_require_exec_access_done {r : Std.Rco Int64}
    {k : Std.Rco (Fin (2 ^ 32 + 1)) → (Unit → Effects 32) → Effects 32}
    {a n : BitVec 32} {st : MachineState 32}
    (hk : ∀ seg c, Kraken.Effects.All (fun s => s = st) (k seg c) ↔
      Kraken.Effects.All (fun s => s = st) (c ())) :
    Kraken.Effects.All (fun s => s = st)
      (require_exec_access r (fun _ => Kraken.require_access k a n (fun _ => .done st))) := by
  change Kraken.Effects.All (fun s => s = st) (Kraken.require_access k a n (fun _ => .done st))
  unfold Kraken.require_access
  dsimp only
  split
  · exact (hk _ _).mpr rfl
  · exact (hk _ _).mpr ((hk _ _).mpr rfl)

private theorem all_req_read_done {r : Std.Rco Int64} {a n : BitVec 32} {st : MachineState 32} :
    Kraken.Effects.All (fun s => s = st)
      (require_exec_access r
        (fun _ => Kraken.require_access .require_read_access a n (fun _ => .done st))) :=
  all_require_exec_access_done (fun _ _ => Iff.rfl)

private theorem all_req_write_done {r : Std.Rco Int64} {a n : BitVec 32} {st : MachineState 32} :
    Kraken.Effects.All (fun s => s = st)
      (require_exec_access r
        (fun _ => Kraken.require_access .require_write_access a n (fun _ => .done st))) :=
  all_require_exec_access_done (fun _ _ => Iff.rfl)

private theorem p384SymMem_sound {sz : Nat} {op : Operation} {cs cs' : P384SymState}
    {frame : Mem 32 → Prop} {st : MachineState 32}
    (hM : cs.Matches frame st) (hStep : p384SymMem sz op cs = some cs') :
    ∃ st', (execDecoded .rv32imacM st sz ⟨op⟩ .done).All (fun s => s = st') ∧
      cs'.Matches frame st' := by
  rcases cs with ⟨cpc, regs, mem⟩
  rcases hM with ⟨hPc, hRegs, hMem⟩
  dsimp only at hPc hRegs hMem
  have hCpc : (p384Pc64 cpc).toBitVec.setWidth 32 = cpc := p384Pc32_p384Pc64 cpc
  cases op <;> (first | (dsimp only [p384SymMem] at hStep; contradiction) | skip)
  case LW rd me =>
    rcases me with ⟨breg, offset⟩
    cases offset <;> (first | (dsimp only [p384SymMem] at hStep; contradiction) | skip)
    case int64 imm =>
      dsimp only [p384SymMem] at hStep
      cases hB : regs.get breg with
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep
          have hBaseEq : pbase = reg.base :=
            (hB ▸ (hRegs breg).2).trans (p384BaseOf_eq_of_get hG)
          cases reg with
          | empty | byte _ _ _ => cases hStep
          | word base nWords words =>
            dsimp only at hStep
            split at hStep
            · rename_i hCond; injection hStep with hEq; subst hEq
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
              rcases hCond with ⟨hAl, hBnd⟩
              obtain ⟨rest, ⟨hb4, hbWrap⟩, hSep, _⟩ :=
                p384Mem_focus mem tag _ frame st.data.dmem hG hMem
              have hIdx : (off + imm.toBitVec.setWidth 32).toNat / 4 < nWords := by omega
              have hMul : 4 * ((off + imm.toBitVec.setWidth 32).toNat / 4) =
                  (off + imm.toBitVec.setWidth 32).toNat := by omega
              have hSp := word_sep_split base nWords ((off + imm.toBitVec.setWidth 32).toNat / 4)
                words hIdx (by omega)
              dsimp only at hSp
              change (Eq (((List.range nWords).flatMap
                (fun i => Int.toBytes 4 (words i).toInt)).At base) ⋆ rest) st.data.dmem at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc, hMul, bv32_ofNat_toNat] at hSep
              have hAddrEq : st.data.regs.get breg + imm.toBitVec.setWidth 32 =
                  base + (off + imm.toBitVec.setWidth 32) := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              have hAlign : isAligned .W32 (base + (off + imm.toBitVec.setWidth 32)) = true :=
                isAligned_W32_of_mod4 (bv32_align4_add hb4 hAl)
              let wVal := words ((off + imm.toBitVec.setWidth 32).toNat / 4)
              cases st with | mk d p =>
                dsimp only at hPc hRegs hMem hSep hAddrEq ⊢; subst hPc
                refine ⟨⟨{ d with regs := d.regs.set rd wVal },
                  p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_, rfl,
                  p384RegsAgree_set hRegs rd _ trivial, hMem⟩
                unfold execDecoded Instr.interp
                dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
                  Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
                rw [hCpc, hAddrEq,
                  load_sep32 d _ .W32 _ _ _ hSep (Int.toBytes_length 4 _) hAlign,
                  ofInt_ofBytes_toBytes32, bv32_signExtend_self]
                exact all_req_read_done
            · cases hStep
      | val base =>
        rw [hB] at hStep; dsimp only at hStep
        split at hStep
        · rename_i hGe
          split at hStep
          · rename_i hCond; injection hStep with hEq; subst hEq
            simp only [Bool.and_eq_true, Nat.ble_eq] at hGe
            rcases hGe with ⟨hRo, hGe'⟩
            simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
            rcases hCond with ⟨hAl, hBnd⟩
            have hRoAl :
                ((base + imm.toBitVec.setWidth 32).toNat - P384_RODATA_BASE.toNat) % 4 = 0 := by
              have hb4 : P384_RODATA_BASE.toNat % 4 = 0 := by decide
              omega
            obtain ⟨rest, hSep⟩ := p384Mem_focus_rodata mem frame st.data.dmem hRo hMem
            obtain ⟨R, hRoSp⟩ := rodata_sep_split4 hRoAl hBnd
            rw [hRoSp, Std.ExtHashMap.sep_assoc] at hSep
            have hAddrRe : P384_RODATA_BASE +
                BitVec.ofNat 32 ((base + imm.toBitVec.setWidth 32).toNat - P384_RODATA_BASE.toNat) =
                base + imm.toBitVec.setWidth 32 := by
              apply BitVec.eq_of_toNat_eq
              have hlt : (base + imm.toBitVec.setWidth 32).toNat < 2 ^ 32 :=
                (base + imm.toBitVec.setWidth 32).isLt
              have hSub : (BitVec.ofNat 32 ((base + imm.toBitVec.setWidth 32).toNat -
                  P384_RODATA_BASE.toNat)).toNat =
                  (base + imm.toBitVec.setWidth 32).toNat - P384_RODATA_BASE.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_add, hSub, Nat.add_sub_cancel' hGe', Nat.mod_eq_of_lt hlt]
            rw [hAddrRe] at hSep
            have hAddrEq : st.data.regs.get breg + imm.toBitVec.setWidth 32 =
                base + imm.toBitVec.setWidth 32 := by
              rw [(hRegs breg).1, hB]; rfl
            have hAlign : isAligned .W32 (base + imm.toBitVec.setWidth 32) = true :=
              isAligned_W32_of_mod4 hAl
            let wVal := p384U32At (p384TextSize +
              ((base + imm.toBitVec.setWidth 32).toNat - P384_RODATA_BASE.toNat))
            cases st with | mk d p =>
              dsimp only at hPc hRegs hMem hSep hAddrEq ⊢; subst hPc
              refine ⟨⟨{ d with regs := d.regs.set rd wVal },
                p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_, rfl,
                p384RegsAgree_set hRegs rd _ trivial, hMem⟩
              unfold execDecoded Instr.interp
              dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
                Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
              rw [hCpc, hAddrEq,
                load_sep32 d _ .W32 _ _ _ hSep (Int.toBytes_length 4 _) hAlign,
                ofInt_ofBytes_toBytes32, bv32_signExtend_self]
              exact all_req_read_done
          · cases hStep
        · cases hStep
  case SW rs2 me =>
    rcases me with ⟨breg, offset⟩
    cases offset <;> (first | (dsimp only [p384SymMem] at hStep; contradiction) | skip)
    case int64 imm =>
      dsimp only [p384SymMem] at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep
          have hBaseEq : pbase = reg.base :=
            (hB ▸ (hRegs breg).2).trans (p384BaseOf_eq_of_get hG)
          cases reg with
          | empty | byte _ _ _ => cases hStep
          | word base nWords words =>
            dsimp only at hStep
            split at hStep
            · rename_i hCond; injection hStep with hEq; subst hEq
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
              rcases hCond with ⟨hAl, hBnd⟩
              obtain ⟨rest, ⟨hb4, hbWrap⟩, hSep, hRebuild⟩ :=
                p384Mem_focus mem tag _ frame st.data.dmem hG hMem
              let eff := off + imm.toBitVec.setWidth 32
              let idx := eff.toNat / 4
              let v := (regs.get rs2).eval
              have hIdx : idx < nWords := by dsimp only [idx, eff]; omega
              have hMul : 4 * idx = eff.toNat := by dsimp only [idx, eff]; omega
              have hSp := word_sep_split base nWords idx words hIdx (by omega)
              have hUp := word_update_eq base nWords idx words v hIdx (by omega)
              dsimp only at hSp hUp
              change (Eq (((List.range nWords).flatMap
                (fun i => Int.toBytes 4 (words i).toInt)).At base) ⋆ rest) st.data.dmem at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc, hMul, bv32_ofNat_toNat] at hSep
              have hAddrEq : st.data.regs.get breg + imm.toBitVec.setWidth 32 = base + eff := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              have hAlign : isAligned .W32 (base + eff) = true :=
                isAligned_W32_of_mod4 (bv32_align4_add hb4 hAl)
              have hValEq : (st.data.regs.get rs2).setWidth 32 = v := by
                rw [(hRegs rs2).1]; exact BitVec.setWidth_eq _
              have hMem' : Mem.storeInt st.data.dmem (base + eff) 4 v.toInt =⋆
                  Eq ((Int.toBytes 4 v.toInt).At (base + eff)) ⋆ _ :=
                Mem.storeInt_sep (base + eff) 4 (Int.toBytes 4 (words idx).toInt) _
                  st.data.dmem ⟨hSep, Int.toBytes_length 4 _⟩ v.toInt
              have hMem'' : Mem.storeInt st.data.dmem (base + eff) 4 v.toInt =⋆
                  (P384Region.word base nWords (fun j => if j == idx then v else words j)).asSep ⋆
                    rest := by
                change (Eq (((List.range nWords).flatMap
                  (fun i => Int.toBytes 4 (if i == idx then v else words i).toInt)).At base) ⋆
                  rest) _
                rw [hUp, Std.ExtHashMap.sep_assoc, hMul, bv32_ofNat_toNat]
                exact hMem'
              have hM' := hRebuild (.word base nWords (fun j => if j == idx then v else words j))
                (Mem.storeInt st.data.dmem (base + eff) 4 v.toInt) ⟨hb4, hbWrap⟩ hMem''
              cases st with | mk d p =>
                dsimp only at hPc hRegs hMem hSep hAddrEq hValEq hM' ⊢; subst hPc
                refine ⟨⟨{ d with dmem := Mem.storeInt d.dmem (base + eff) 4 v.toInt },
                  p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_, rfl,
                  p384RegsAgree_setMem hG rfl hRegs, hM'⟩
                unfold execDecoded Instr.interp
                dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
                  Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
                rw [hCpc, hAddrEq, hValEq,
                  store_sep32 d (base + eff) .W32 v _ _ _ hSep (Int.toBytes_length 4 _) hAlign]
                exact all_req_write_done
            · cases hStep
  case LBU rd me =>
    rcases me with ⟨breg, offset⟩
    cases offset <;> (first | (dsimp only [p384SymMem] at hStep; contradiction) | skip)
    case int64 imm =>
      dsimp only [p384SymMem] at hStep
      cases hB : regs.get breg with
      | val base =>
        rw [hB] at hStep; dsimp only at hStep
        split at hStep
        · rename_i hGe
          split at hStep
          · rename_i hBnd; injection hStep with hEq; subst hEq
            simp only [Bool.and_eq_true, Nat.ble_eq] at hGe
            rcases hGe with ⟨hRo, hGe'⟩
            have hIdx : (base + imm.toBitVec.setWidth 32).toNat - P384_RODATA_BASE.toNat <
                p384RodataSize := Nat.blt_eq.mp hBnd
            obtain ⟨rest, hSep⟩ := p384Mem_focus_rodata mem frame st.data.dmem hRo hMem
            obtain ⟨R, hRoSp⟩ := rodata_sep_split1 hIdx
            rw [hRoSp, Std.ExtHashMap.sep_assoc] at hSep
            have hAddrRe : P384_RODATA_BASE +
                BitVec.ofNat 32 ((base + imm.toBitVec.setWidth 32).toNat - P384_RODATA_BASE.toNat) =
                base + imm.toBitVec.setWidth 32 := by
              apply BitVec.eq_of_toNat_eq
              have hlt : (base + imm.toBitVec.setWidth 32).toNat < 2 ^ 32 :=
                (base + imm.toBitVec.setWidth 32).isLt
              have hSub : (BitVec.ofNat 32 ((base + imm.toBitVec.setWidth 32).toNat -
                  P384_RODATA_BASE.toNat)).toNat =
                  (base + imm.toBitVec.setWidth 32).toNat - P384_RODATA_BASE.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_add, hSub, Nat.add_sub_cancel' hGe', Nat.mod_eq_of_lt hlt]
            rw [hAddrRe] at hSep
            have hAddrEq : st.data.regs.get breg + imm.toBitVec.setWidth 32 =
                base + imm.toBitVec.setWidth 32 := by
              rw [(hRegs breg).1, hB]; rfl
            let bVal := (p384ByteAt (p384TextSize +
              ((base + imm.toBitVec.setWidth 32).toNat -
                P384_RODATA_BASE.toNat))).toBitVec.zeroExtend 32
            cases st with | mk d p =>
              dsimp only at hPc hRegs hMem hSep hAddrEq ⊢; subst hPc
              refine ⟨⟨{ d with regs := d.regs.set rd bVal },
                p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_, rfl,
                p384RegsAgree_set hRegs rd _ trivial, hMem⟩
              unfold execDecoded Instr.interp
              dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
                Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
              rw [hCpc, hAddrEq, load_sep_byte d _ _ _ _ hSep rfl, ofInt_ofBytes_u8]
              exact all_req_read_done
          · cases hStep
        · cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep
          have hBaseEq : pbase = reg.base :=
            (hB ▸ (hRegs breg).2).trans (p384BaseOf_eq_of_get hG)
          cases reg with
          | empty | word _ _ _ => cases hStep
          | byte base nBytes bytes =>
            dsimp only at hStep
            split at hStep
            · rename_i hBnd; injection hStep with hEq; subst hEq
              have hIdx : (off + imm.toBitVec.setWidth 32).toNat < nBytes := Nat.blt_eq.mp hBnd
              obtain ⟨rest, hbWrap, hSep, _⟩ :=
                p384Mem_focus mem tag _ frame st.data.dmem hG hMem
              have hSzB : nBytes ≤ 2 ^ 32 := Nat.le_trans (Nat.le_add_left nBytes base.toNat) hbWrap
              have hSp := byte_sep_split base nBytes (off + imm.toBitVec.setWidth 32).toNat
                bytes hIdx hSzB
              dsimp only at hSp
              change (Eq (((List.range nBytes).map bytes).At base) ⋆ rest) st.data.dmem at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc, bv32_ofNat_toNat] at hSep
              have hAddrEq : st.data.regs.get breg + imm.toBitVec.setWidth 32 =
                  base + (off + imm.toBitVec.setWidth 32) := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              let bVal := (bytes (off + imm.toBitVec.setWidth 32).toNat).toBitVec.zeroExtend 32
              cases st with | mk d p =>
                dsimp only at hPc hRegs hMem hSep hAddrEq ⊢; subst hPc
                refine ⟨⟨{ d with regs := d.regs.set rd bVal },
                  p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_, rfl,
                  p384RegsAgree_set hRegs rd _ trivial, hMem⟩
                unfold execDecoded Instr.interp
                dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
                  Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
                rw [hCpc, hAddrEq, load_sep_byte d _ _ _ _ hSep rfl, ofInt_ofBytes_u8]
                exact all_req_read_done
            · cases hStep
  case LB rd me =>
    rcases me with ⟨breg, offset⟩
    cases offset <;> (first | (dsimp only [p384SymMem] at hStep; contradiction) | skip)
    case int64 imm =>
      dsimp only [p384SymMem] at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep
          have hBaseEq : pbase = reg.base :=
            (hB ▸ (hRegs breg).2).trans (p384BaseOf_eq_of_get hG)
          cases reg with
          | empty | word _ _ _ => cases hStep
          | byte base nBytes bytes =>
            dsimp only at hStep
            split at hStep
            · rename_i hBnd; injection hStep with hEq; subst hEq
              have hIdx : (off + imm.toBitVec.setWidth 32).toNat < nBytes := Nat.blt_eq.mp hBnd
              obtain ⟨rest, hbWrap, hSep, _⟩ :=
                p384Mem_focus mem tag _ frame st.data.dmem hG hMem
              have hSzB : nBytes ≤ 2 ^ 32 := Nat.le_trans (Nat.le_add_left nBytes base.toNat) hbWrap
              have hSp := byte_sep_split base nBytes (off + imm.toBitVec.setWidth 32).toNat
                bytes hIdx hSzB
              dsimp only at hSp
              change (Eq (((List.range nBytes).map bytes).At base) ⋆ rest) st.data.dmem at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc, bv32_ofNat_toNat] at hSep
              have hAddrEq : st.data.regs.get breg + imm.toBitVec.setWidth 32 =
                  base + (off + imm.toBitVec.setWidth 32) := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              let bVal := (bytes (off + imm.toBitVec.setWidth 32).toNat).toBitVec.signExtend 32
              cases st with | mk d p =>
                dsimp only at hPc hRegs hMem hSep hAddrEq ⊢; subst hPc
                refine ⟨⟨{ d with regs := d.regs.set rd bVal },
                  p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_, rfl,
                  p384RegsAgree_set hRegs rd _ trivial, hMem⟩
                unfold execDecoded Instr.interp
                dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
                  Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
                rw [hCpc, hAddrEq, load_sep_byte d _ _ _ _ hSep rfl, ofInt_ofBytes_u8]
                exact all_req_read_done
            · cases hStep
  case SB rs2 me =>
    rcases me with ⟨breg, offset⟩
    cases offset <;> (first | (dsimp only [p384SymMem] at hStep; contradiction) | skip)
    case int64 imm =>
      dsimp only [p384SymMem] at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep
          have hBaseEq : pbase = reg.base :=
            (hB ▸ (hRegs breg).2).trans (p384BaseOf_eq_of_get hG)
          cases reg with
          | empty | word _ _ _ => cases hStep
          | byte base nBytes bytes =>
            dsimp only at hStep
            split at hStep
            · rename_i hBnd; injection hStep with hEq; subst hEq
              let eff := off + imm.toBitVec.setWidth 32
              let idx := eff.toNat
              let bv8 : BitVec 8 := (regs.get rs2).eval.setWidth 8
              let b : UInt8 := UInt8.ofBitVec bv8
              have hIdx : idx < nBytes := Nat.blt_eq.mp hBnd
              obtain ⟨rest, hbWrap, hSep, hRebuild⟩ :=
                p384Mem_focus mem tag _ frame st.data.dmem hG hMem
              have hSzB : nBytes ≤ 2 ^ 32 := Nat.le_trans (Nat.le_add_left nBytes base.toNat) hbWrap
              have hSp := byte_sep_split base nBytes idx bytes hIdx hSzB
              have hUp := byte_update_eq base nBytes idx bytes b hIdx hSzB
              dsimp only at hSp hUp
              change (Eq (((List.range nBytes).map bytes).At base) ⋆ rest) st.data.dmem at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc, bv32_ofNat_toNat] at hSep
              have hAddrEq : st.data.regs.get breg + imm.toBitVec.setWidth 32 = base + eff := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              have hValEq : (st.data.regs.get rs2).setWidth 8 = bv8 := by
                rw [(hRegs rs2).1]
              have hMem' := Mem.storeInt_sep (base + eff) 1 [bytes idx] _
                st.data.dmem ⟨hSep, rfl⟩ bv8.toInt
              rw [toBytes_1_u8 bv8] at hMem'
              have hMem'' : Mem.storeInt st.data.dmem (base + eff) 1 bv8.toInt =⋆
                  (P384Region.byte base nBytes (fun j => if j == idx then b else bytes j)).asSep ⋆
                    rest := by
                change (Eq (((List.range nBytes).map
                  (fun j => if j == idx then b else bytes j)).At base) ⋆ rest) _
                rw [hUp, Std.ExtHashMap.sep_assoc, bv32_ofNat_toNat]
                exact hMem'
              have hM' := hRebuild (.byte base nBytes (fun j => if j == idx then b else bytes j))
                (Mem.storeInt st.data.dmem (base + eff) 1 bv8.toInt) hbWrap hMem''
              cases st with | mk d p =>
                dsimp only at hPc hRegs hMem hSep hAddrEq hValEq hM' ⊢; subst hPc
                refine ⟨⟨{ d with dmem := Mem.storeInt d.dmem (base + eff) 1 bv8.toInt },
                  p384Pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_, rfl,
                  p384RegsAgree_setMem hG rfl hRegs, hM'⟩
                unfold execDecoded Instr.interp
                dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!,
                  Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
                rw [hCpc, hAddrEq, hValEq,
                  store_sep_byte d (base + eff) bv8 _ _ _ hSep rfl]
                exact all_req_write_done
            · cases hStep

/-- Main reflective straight-line execution soundness theorem for BaoWeb `p384_verify`! -/
theorem p384SymTrace_sound :
    ∀ (tr : List (BitVec 32 × Nat × Operation)), p384CheckTrace tr →
    ∀ {cs0 cs1 : P384SymState} {frame : Mem 32 → Prop} {st0 : MachineState 32},
      cs0.Matches frame st0 →
      p384SymTrace tr cs0 = some cs1 →
      ∃ st1 : MachineState 32, P384SafeSteps tr.length st0 st1 ∧ cs1.Matches frame st1
  | [], _, cs0, cs1, _, st0, hM, hRun => by
    dsimp only [p384SymTrace] at hRun
    injection hRun with hEq; subst hEq
    exact ⟨st0, .refl st0, hM⟩
  | (pc, sz, op) :: rest, ⟨hSafe, hDec, hChkRest⟩, cs0, cs2, frame, st0, hM, hRun => by
    dsimp only [p384SymTrace] at hRun
    split at hRun
    · rename_i hPcEq
      have hPc' : cs0.pc = pc := beq_iff_eq.mp hPcEq
      cases hOp : p384SymOp sz op cs0 with
      | none => rw [hOp] at hRun; cases hRun
      | some cs1 =>
        rw [hOp] at hRun
        have hStep1 : ∃ st1, (execDecoded .rv32imacM st0 sz ⟨op⟩ .done).All (fun s => s = st1) ∧
            cs1.Matches frame st1 := by
          unfold p384SymOp at hOp
          cases hA : p384SymAlu sz op cs0 with
          | some s =>
            rw [hA] at hOp; injection hOp with hs; subst hs
            exact p384SymAlu_sound hM hA
          | none =>
            rw [hA] at hOp
            exact p384SymMem_sound hM hOp
        obtain ⟨st1, hExec, hM1⟩ := hStep1
        have hS1 := p384Step_of_exec (hPc' ▸ hM.1) hSafe hDec hExec
        obtain ⟨st2, hRest, hM2⟩ := p384SymTrace_sound rest hChkRest hM1 hRun
        have hTot := hS1.trans hRest
        rw [Nat.add_comm 1 rest.length] at hTot
        exact ⟨st2, hTot, hM2⟩
    · cases hRun

/-- Direct fetch-decode-execute `n`-step soundness theorem for `p384SymRun` (ZERO hand-written
instruction traces required!). -/
theorem p384SymRun_sound :
    ∀ (n : Nat) {cs0 cs1 : P384SymState} {frame : Mem 32 → Prop} {st0 : MachineState 32},
      cs0.Matches frame st0 →
      p384SymRun n cs0 = some cs1 →
      ∃ st1 : MachineState 32, P384SafeSteps n st0 st1 ∧ cs1.Matches frame st1
  | 0, cs0, cs1, _, st0, hM, hRun => by
    dsimp only [p384SymRun] at hRun
    injection hRun with hEq; subst hEq
    exact ⟨st0, .refl st0, hM⟩
  | n + 1, cs0, cs2, frame, st0, hM, hRun => by
    dsimp only [p384SymRun] at hRun
    cases hSt : p384SymStep cs0 with
    | none => rw [hSt] at hRun; cases hRun
    | some cs1 =>
      rw [hSt] at hRun
      unfold p384SymStep at hSt
      split at hSt
      · rename_i hSafe
        cases hDec : p384FetchDecode cs0.pc with
        | none => rw [hDec] at hSt; cases hSt
        | some p =>
          rcases p with ⟨sz, ⟨op⟩⟩
          rw [hDec] at hSt
          dsimp only at hSt
          have hStep1 : ∃ st1, (execDecoded .rv32imacM st0 sz ⟨op⟩ .done).All (fun s => s = st1) ∧
              cs1.Matches frame st1 := by
            unfold p384SymOp at hSt
            cases hA : p384SymAlu sz op cs0 with
            | some s =>
              rw [hA] at hSt; dsimp only at hSt; injection hSt with hs; subst hs
              exact p384SymAlu_sound hM hA
            | none =>
              rw [hA] at hSt; dsimp only at hSt
              exact p384SymMem_sound hM hSt
          obtain ⟨st1, hExec, hM1⟩ := hStep1
          have hS1 := p384Step_of_exec hM.1 hSafe hDec hExec
          obtain ⟨st2, hRest, hM2⟩ := p384SymRun_sound n hM1 hRun
          have hTot := hS1.trans hRest
          rw [Nat.add_comm 1 n] at hTot
          exact ⟨st2, hTot, hM2⟩
      · cases hSt

/-! ## 4. Single-Step Branch, Return, & Loop Combinators -/

private theorem p384Step_branch_gen {st : MachineState 32} {pc : BitVec 32} {sz : Nat}
    {op : Operation} {imm : Int64} {cond : Bool}
    (hPc : st.pc = p384Pc64 pc) (hSafe : p384PcSafe pc)
    (hDec : p384FetchDecode pc = some (sz, ⟨op⟩))
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hOp : ∀ (next : MachineData 32 → Effects 32) (jmp : Int64 → MachineData 32 → Effects 32),
      letI : Kraken.Labels := ⟨fun _ => none⟩
      op.interp .rv32imacM ⟨p384Pc64 pc, p384Pc64 (pc + BitVec.ofNat 32 sz)⟩ st.data next jmp =
        if cond then jmp (p384Pc64 pc + imm) st.data else next st.data) :
    let nextPc := if cond then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ := by
  cases st with | mk d p =>
    dsimp only at hPc hOp ⊢; subst hPc
    apply p384Step_of_exec rfl hSafe hDec
    unfold execDecoded Instr.interp
    dsimp only [Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
    rw [show (p384Pc64 pc).toBitVec.setWidth 32 = pc from p384Pc32_p384Pc64 pc]
    letI : Kraken.Labels := ⟨fun _ => none⟩
    change (Operation.interp .rv32imacM op ⟨p384Pc64 pc, p384Pc64 (pc + BitVec.ofNat 32 sz)⟩ d
      (fun d' => .done ⟨d', p384Pc64 (pc + BitVec.ofNat 32 sz)⟩) _).All _
    rw [hOp]
    cases cond
    · rfl
    · change Kraken.Effects.All _ (if ((p384Pc64 pc + imm).toBitVec.setWidth 32).toNat % 2 = 0
        then _ else _)
      rw [p384Pc32_add_imm pc imm, ite_eq_left hTgtAl]; rfl

theorem p384Step_beq {st : MachineState 32} {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64}
    (hPc : st.pc = p384Pc64 pc) (hSafe : p384PcSafe pc)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩))
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if st.data.regs.get rs1 == st.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_branch_gen hPc hSafe hDec hTgtAl (fun _ _ => rfl)

theorem p384Step_bne {st : MachineState 32} {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64}
    (hPc : st.pc = p384Pc64 pc) (hSafe : p384PcSafe pc)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩))
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if st.data.regs.get rs1 != st.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_branch_gen hPc hSafe hDec hTgtAl (fun _ _ => rfl)

theorem p384Step_bltu {st : MachineState 32} {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64} (hPc : st.pc = p384Pc64 pc) (hSafe : p384PcSafe pc)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BLTU rs1 rs2 (.int64 imm)⟩))
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if (st.data.regs.get rs1).ult (st.data.regs.get rs2)
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_branch_gen hPc hSafe hDec hTgtAl (fun _ _ => rfl)

theorem p384Step_bgeu {st : MachineState 32} {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64} (hPc : st.pc = p384Pc64 pc) (hSafe : p384PcSafe pc)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BGEU rs1 rs2 (.int64 imm)⟩))
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if !(st.data.regs.get rs1).ult (st.data.regs.get rs2)
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_branch_gen hPc hSafe hDec hTgtAl (fun _ _ => rfl)

theorem p384Step_blt {st : MachineState 32} {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg}
    {imm : Int64} (hPc : st.pc = p384Pc64 pc) (hSafe : p384PcSafe pc)
    (hDec : p384FetchDecode pc = some (sz, ⟨.BLT rs1 rs2 (.int64 imm)⟩))
    (hTgtAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if (st.data.regs.get rs1).slt (st.data.regs.get rs2)
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    P384SafeSteps 1 st ⟨st.data, p384Pc64 nextPc⟩ :=
  p384Step_branch_gen hPc hSafe hDec hTgtAl (fun _ _ => rfl)

/-- Single-step `ret` (`JALR x0, ra, 0`) to any 2-byte-aligned return address `ra`. -/
theorem p384Step_ret {st : MachineState 32} {pc ra : BitVec 32} {sz : Nat}
    (hPc : st.pc = p384Pc64 pc) (hSafe : p384PcSafe pc)
    (hDec : p384FetchDecode pc = some (sz, ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hRa : st.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0) :
    P384SafeSteps 1 st ⟨st.data, p384Pc64 ra⟩ := by
  have hMask : (ra + 0#32) &&& ~~~1#32 = ra := by
    rw [BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    by_cases h0 : i = 0
    · subst h0
      have hLsb : ra.getLsbD 0 = false := by
        change ra.toNat.testBit 0 = false
        rw [Nat.testBit_zero]; simp [hRaAl]
      simp only [show (1#32 : BitVec 32).getLsbD 0 = true from rfl, Bool.not_true, Bool.and_false]
      exact hLsb.symm
    · have h1 : (1#32 : BitVec 32).getLsbD i = false := by
        change (1 : Nat).testBit i = false
        cases i with
        | zero => exact absurd rfl h0
        | succ k => simp [Nat.testBit_succ]
      simp [h1]
  cases st with | mk d p =>
    dsimp only at hPc hRa ⊢; subst hPc
    apply p384Step_of_exec rfl hSafe hDec
    unfold execDecoded Instr.interp
    dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!,
      Config.bits, Config.ialign, Xlen.bits, Config.rv32imacM]
    have hTgt : (p384Pc64 ra).toBitVec.setWidth 32 = ra := p384Pc32_p384Pc64 ra
    have hSetX0 : ∀ v, d.regs.set .x0 v = d.regs := fun v => by
      ext r; rw [RegFile.get_set]; simp
    have hOff0 : ((0 : Int64).toBitVec.setWidth 32) = 0#32 := rfl
    change Kraken.Effects.All _ (if ((p384Pc64 ((d.regs.get .ra + 0#32) &&&
      ~~~1#32)).toBitVec.setWidth 32).toNat % 2 = 0 then _ else _)
    rw [hRa, hMask, hTgt, ite_eq_left hRaAl]; dsimp only [Kraken.Effects.All]
    rw [hSetX0, hOff0, hMask]
    change ({ data := d, pc := p384Pc64 ((p384Pc64 ra).toBitVec.setWidth 32) } :
      MachineState 32) = _
    rw [hTgt]

/-- General counted loop induction combinator over `P384SafeSteps`. -/
theorem p384Loop_ind (I : Nat → MachineState 32 → Prop)
    (hStep : ∀ k s, I (k + 1) s → ∃ n s', P384SafeSteps n s s' ∧ I k s') :
    ∀ k s, I k s → ∃ n s', P384SafeSteps n s s' ∧ I 0 s'
  | 0, s, hI => ⟨0, s, .refl s, hI⟩
  | k + 1, s, hI => by
    obtain ⟨n1, s1, h1, hI1⟩ := hStep k s hI
    obtain ⟨n2, s2, h2, hI2⟩ := p384Loop_ind I hStep k s1 hI1
    exact ⟨n1 + n2, s2, h1.trans h2, hI2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

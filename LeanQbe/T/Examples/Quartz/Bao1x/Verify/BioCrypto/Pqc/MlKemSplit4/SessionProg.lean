/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4.StepRules
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean

/-!
# Parameterized 24-Binary Session Program & Symbolic Trace (`MlKemSplit4.SessionProg`)

Parameterizes the exact machine-code session (`_start → cmd_loop(barrier) → do_barrier →
cmd_loop(halt) → do_halt`) across ALL **24** SHA-256-pinned 4-Bio ML-KEM binaries
(`k4_row4_{512,768,1024}_c{0..3}` and `k4_split4_{512,768,1024}_c{0..3}`):

1. `mlkem4BioSessionProg_cert` (`by decide`, all 24 binaries): every instruction decodes
   identically to `mlkem4BioImg fam lvl cid`, is `bioWellFormedInstr`, GPIO-free,
   register-bounded, and agrees with `decodeMemAccessSpec`.
2. `mlkem4Bio_symTrace_cert` (`by decide`, all 24 binaries): symbolic execution reaches
   `trapped = true`, empty command queue, toggled barrier phase `sp[0] = 4`, `gp = 3329`,
   `sp[12] = 0x6ba8f301` (`MU_Q`), and emits the exact two-bank daisy-chain barrier IO trace
   (`c1 → c2 → c3 → c0 → broadcast`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Parameterized 24-Binary Session Program (`MiniStep`) & Decode Certificate -/

/-- Exact instruction classes executed during the 4-core ML-KEM session
(`_start → cmd_loop(barrier) → do_barrier → cmd_loop(halt) → do_halt`). -/
inductive MiniOp where
  | lui (rd : Reg) (imm : Int64)
  | auipc (rd : Reg) (imm : Int64)
  | addi (rd rs : Reg) (imm : Int64)
  | andi (rd rs : Reg) (imm : Int64)
  | xori (rd rs : Reg) (imm : Int64)
  | slli (rd rs : Reg) (sh : Nat)
  | srli (rd rs : Reg) (sh : Nat)
  | add (rd r1 r2 : Reg)
  | sll (rd r1 r2 : Reg)
  | lw (rd base : Reg) (off : Int64)
  | lhu (rd base : Reg) (off : Int64)
  | sw (rs base : Reg) (off : Int64)
  | jal (rd : Reg) (imm : Int64)
  | jalr (rs : Reg)
  | fifoPop (rd : Reg) (fid : FifoId)
  | setEvMask (rs : Reg) (isCmv : Bool)
  | evWait (rd : Reg)
  | evSet (rs : Reg) (isCmv : Bool)
  | evClr (rs : Reg)
  | halt
  deriving DecidableEq, Repr

/-- One decoded instruction step at byte address `pc` of byte width `sz`. -/
structure MiniStep where
  pc : Nat
  sz : Nat
  op : MiniOp
  deriving DecidableEq, Repr

/-- Expected `Kraken.RISCV.Operation` (`none` for `halt` trap `0x0000#16`). -/
def MiniOp.toBioOp? : MiniOp → Option Operation
  | .lui rd imm => some (.LUI rd imm)
  | .auipc rd imm => some (.AUIPC rd imm)
  | .addi rd rs imm => some (.ADDI rd rs imm)
  | .andi rd rs imm => some (.ANDI rd rs imm)
  | .xori rd rs imm => some (.XORI rd rs imm)
  | .slli rd rs sh => some (.SLLI rd rs sh)
  | .srli rd rs sh => some (.SRLI rd rs sh)
  | .add rd r1 r2 => some (.ADD rd r1 r2)
  | .sll rd r1 r2 => some (.SLL rd r1 r2)
  | .lw rd base off => some (.LW rd ⟨base, off⟩)
  | .lhu rd base off => some (.LHU rd ⟨base, off⟩)
  | .sw rs base off => some (.SW rs ⟨base, off⟩)
  | .jal rd imm => some (.JAL rd imm)
  | .jalr rs => some (.JALR .x0 rs (.int64 0))
  | .fifoPop rd fid => some (.ADDI rd (fifoReg fid) (.int64 0))
  | .setEvMask rs true => some (.ADD .x27 .x0 rs)
  | .setEvMask rs false => some (.ADDI .x27 rs (.int64 0))
  | .evWait rd => some (.ADD rd .x0 .x30)
  | .evSet rs true => some (.ADD .x28 .x0 rs)
  | .evSet rs false => some (.ADDI .x28 rs (.int64 0))
  | .evClr rs => some (.ADD .x29 .x0 rs)
  | .halt => none

/-- Expected `decodeMemAccessSpec` result for `MiniOp`. -/
def MiniOp.expectedMemSpec : MiniOp → Option (Bool × BitVec 5 × BitVec 32 × Nat)
  | .lw _ base off => some (false, BitVec.ofNat 5 base.toNat, off.toBitVec.setWidth 32, 4)
  | .lhu _ base off => some (false, BitVec.ofNat 5 base.toNat, off.toBitVec.setWidth 32, 2)
  | .sw _ base off => some (true, BitVec.ofNat 5 base.toNat, off.toBitVec.setWidth 32, 4)
  | _ => none

/-- Decidable check that `img` at `ms.pc` decodes to `ms.op` of size `ms.sz`, is well-formed,
GPIO-free, and agrees with `decodeMemAccessSpec`. -/
def checkMiniStep (img : BioCryptoImage) (ms : MiniStep) : Bool :=
  ms.pc % 2 == 0 && ms.pc + 4 ≤ img.imageBytes &&
  let lo := bioImgHalfAt img ms.pc
  let w := bioImgWord32At img ms.pc
  decodeMemAccessSpec lo w == ms.op.expectedMemSpec &&
  match ms.op.toBioOp? with
  | none =>
    match bioDecode lo w with
    | none => ms.sz == 2
    | some _ => false
  | some expOp =>
    match bioDecode lo w with
    | none => false
    | some d =>
      d.size == ms.sz && decide (d.instr.op = expOp) &&
      bioWellFormedInstr d && decNoGpio d

/-- Check `MiniStep` register/shift/size bounds. -/
def MiniStep.regsOk (ms : MiniStep) : Bool :=
  (ms.sz == 2 || ms.sz == 4) &&
  match ms.op with
  | .lui rd _ | .auipc rd _ => decide (rd ≠ .x0) && rd.toNat < 16
  | .addi rd rs _ | .andi rd rs _ | .xori rd rs _
  | .lw rd rs _ | .lhu rd rs _ => decide (rd ≠ .x0) && rd.toNat < 16 && rs.toNat < 16
  | .slli rd rs sh | .srli rd rs sh =>
    decide (rd ≠ .x0) && rd.toNat < 16 && rs.toNat < 16 && sh < 32
  | .add rd r1 r2 | .sll rd r1 r2 =>
    decide (rd ≠ .x0) && rd.toNat < 16 && r1.toNat < 16 && r2.toNat < 16
  | .sw rs base _ => rs.toNat < 16 && base.toNat < 16
  | .jal rd _ => rd.toNat < 16
  | .jalr rs => rs.toNat < 16
  | .fifoPop rd _ | .evWait rd => decide (rd ≠ .x0) && rd.toNat < 16
  | .setEvMask rs _ | .evSet rs _ | .evClr rs => rs.toNat < 16
  | .halt => true

/-- Compute `(hi, lo)` pair for `la rd, target` (`auipc rd, hi; addi rd, rd, lo`) at `pc`. -/
noncomputable def laHiLo (pc target : Nat) : Int64 × Int64 :=
  let d : Int := (target : Int) - (pc : Int)
  if d ≥ 2048 then (1, Int64.ofInt (d - 4096))
  else (0, Int64.ofInt d)

/-- Exact `_start` instruction sequence for `(fam, lvl, cid)` (`pc = 0` → `cmd_loop`). -/
noncomputable def startProg (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    List MiniStep :=
  let img := mlkem4BioImg fam lvl cid
  let stk : Int64 := Int64.ofInt (-(mlkem4BioStackBytes fam lvl : Int))
  let (rcHi, rcLo) := laHiLo 12 img.rodataBase
  match fam with
  | .row4 =>
    let (btHi, btLo) := laHiLo 28 (img.rodataBase + 68)
    [ ⟨0, 4, .lui .x2 1⟩, ⟨4, 4, .addi .x2 .x2 stk⟩,
      ⟨8, 2, .sw .x0 .x2 0⟩, ⟨10, 2, .sw .x0 .x2 8⟩,
      ⟨12, 4, .auipc .x5 rcHi⟩, ⟨16, 4, .addi .x5 .x5 rcLo⟩,
      ⟨20, 4, .lw .x6 .x5 0⟩, ⟨24, 4, .sw .x6 .x2 12⟩,
      ⟨28, 4, .auipc .x5 btHi⟩, ⟨32, 4, .addi .x5 .x5 btLo⟩,
      ⟨36, 2, .sw .x5 .x2 44⟩, ⟨38, 2, .lui .x3 1⟩, ⟨40, 4, .addi .x3 .x3 (-767)⟩ ]
  | .split4 =>
    [ ⟨0, 4, .lui .x2 1⟩, ⟨4, 4, .addi .x2 .x2 stk⟩,
      ⟨8, 2, .sw .x0 .x2 0⟩, ⟨10, 2, .sw .x0 .x2 8⟩,
      ⟨12, 4, .auipc .x5 rcHi⟩, ⟨16, 4, .addi .x5 .x5 rcLo⟩,
      ⟨20, 4, .sw .x5 .x2 44⟩, ⟨24, 4, .lw .x6 .x5 0⟩,
      ⟨28, 2, .lui .x3 1⟩, ⟨30, 2, .sw .x6 .x2 12⟩, ⟨32, 4, .addi .x3 .x3 (-767)⟩ ]

/-- Exact `cmd_loop` dispatch sequence for `(fam, lvl, cid)` (13 instructions). -/
noncomputable def cmdLoopProg (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    List MiniStep :=
  let cl := mlkem4BioCmdLoopOff fam
  let jt := mlkem4BioRoJtOff fam lvl cid
  let dh := mlkem4BioDoHaltOff fam
  let (jtHi, jtLo) := laHiLo (cl + 20) jt
  let (dhHi, dhLo) := laHiLo (cl + 36) dh
  [ ⟨cl, 4, .fifoPop .x5 cid⟩,
    ⟨cl + 4, 4, .andi .x6 .x5 255⟩,
    ⟨cl + 8, 4, .srli .x14 .x5 8⟩,
    ⟨cl + 12, 4, .andi .x14 .x14 255⟩,
    ⟨cl + 16, 4, .slli .x6 .x6 1⟩,
    ⟨cl + 20, 4, .auipc .x7 jtHi⟩,
    ⟨cl + 24, 4, .addi .x7 .x7 jtLo⟩,
    ⟨cl + 28, 4, .add .x7 .x7 .x6⟩,
    ⟨cl + 32, 4, .lhu .x7 .x7 0⟩,
    ⟨cl + 36, 4, .auipc .x5 dhHi⟩,
    ⟨cl + 40, 4, .addi .x5 .x5 dhLo⟩,
    ⟨cl + 44, 2, .add .x7 .x7 .x5⟩,
    ⟨cl + 46, 2, .jalr .x7⟩ ]

/-- Exact `do_barrier` (and `fn_barrier` for `split4`) execution sequence for `(fam, lvl, cid)`. -/
noncomputable def barrierProg (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    List MiniStep :=
  let db := mlkem4BioDoBarrierOff fam lvl cid
  let cl := mlkem4BioCmdLoopOff fam
  let jBack (atPc : Nat) : Int64 := Int64.ofInt ((cl : Int) - (atPc : Int))
  match fam, cid.val with
  | .row4, 0 =>
    [ ⟨db, 2, .lw .x5 .x2 0⟩, ⟨db + 2, 2, .addi .x6 .x0 4⟩,
      ⟨db + 4, 4, .sll .x6 .x6 .x5⟩, ⟨db + 8, 2, .setEvMask .x6 true⟩,
      ⟨db + 10, 2, .evWait .x7⟩, ⟨db + 12, 4, .xori .x7 .x5 4⟩,
      ⟨db + 16, 4, .addi .x6 .x0 15⟩, ⟨db + 20, 4, .sll .x6 .x6 .x7⟩,
      ⟨db + 24, 2, .evClr .x6⟩, ⟨db + 26, 2, .addi .x6 .x0 8⟩,
      ⟨db + 28, 4, .sll .x6 .x6 .x5⟩, ⟨db + 32, 2, .evSet .x6 true⟩,
      ⟨db + 34, 2, .sw .x7 .x2 0⟩, ⟨db + 36, 4, .jal .x0 (jBack (db + 36))⟩ ]
  | .row4, 1 =>
    [ ⟨db, 2, .lw .x5 .x2 0⟩, ⟨db + 2, 2, .addi .x6 .x0 1⟩,
      ⟨db + 4, 4, .sll .x6 .x6 .x5⟩, ⟨db + 8, 2, .evSet .x6 true⟩,
      ⟨db + 10, 2, .addi .x6 .x0 8⟩, ⟨db + 12, 4, .sll .x6 .x6 .x5⟩,
      ⟨db + 16, 2, .setEvMask .x6 true⟩, ⟨db + 18, 2, .evWait .x7⟩,
      ⟨db + 20, 4, .xori .x5 .x5 4⟩, ⟨db + 24, 4, .sw .x5 .x2 0⟩,
      ⟨db + 28, 4, .jal .x0 (jBack (db + 28))⟩ ]
  | .row4, 2 =>
    [ ⟨db, 2, .lw .x5 .x2 0⟩, ⟨db + 2, 2, .addi .x6 .x0 1⟩,
      ⟨db + 4, 4, .sll .x6 .x6 .x5⟩, ⟨db + 8, 4, .setEvMask .x6 false⟩,
      ⟨db + 12, 2, .evWait .x7⟩, ⟨db + 14, 2, .addi .x6 .x0 2⟩,
      ⟨db + 16, 4, .sll .x6 .x6 .x5⟩, ⟨db + 20, 2, .evSet .x6 true⟩,
      ⟨db + 22, 2, .addi .x6 .x0 8⟩, ⟨db + 24, 4, .sll .x6 .x6 .x5⟩,
      ⟨db + 28, 2, .setEvMask .x6 true⟩, ⟨db + 30, 2, .evWait .x7⟩,
      ⟨db + 32, 4, .xori .x5 .x5 4⟩, ⟨db + 36, 4, .sw .x5 .x2 0⟩,
      ⟨db + 40, 4, .jal .x0 (jBack (db + 40))⟩ ]
  | .row4, _ =>
    [ ⟨db, 2, .lw .x5 .x2 0⟩, ⟨db + 2, 2, .addi .x6 .x0 2⟩,
      ⟨db + 4, 4, .sll .x6 .x6 .x5⟩, ⟨db + 8, 4, .setEvMask .x6 false⟩,
      ⟨db + 12, 2, .evWait .x7⟩, ⟨db + 14, 2, .addi .x6 .x0 4⟩,
      ⟨db + 16, 4, .sll .x6 .x6 .x5⟩, ⟨db + 20, 2, .evSet .x6 true⟩,
      ⟨db + 22, 2, .addi .x6 .x0 8⟩, ⟨db + 24, 4, .sll .x6 .x6 .x5⟩,
      ⟨db + 28, 2, .setEvMask .x6 true⟩, ⟨db + 30, 2, .evWait .x7⟩,
      ⟨db + 32, 4, .xori .x5 .x5 4⟩, ⟨db + 36, 4, .sw .x5 .x2 0⟩,
      ⟨db + 40, 4, .jal .x0 (jBack (db + 40))⟩ ]
  | .split4, 0 =>
    [ ⟨db, 4, .jal .x1 8⟩,
      ⟨db + 8, 2, .lw .x5 .x2 0⟩, ⟨db + 10, 2, .addi .x6 .x0 4⟩,
      ⟨db + 12, 4, .sll .x6 .x6 .x5⟩, ⟨db + 16, 2, .setEvMask .x6 true⟩,
      ⟨db + 18, 2, .evWait .x7⟩, ⟨db + 20, 4, .xori .x7 .x5 4⟩,
      ⟨db + 24, 4, .addi .x6 .x0 15⟩, ⟨db + 28, 4, .sll .x6 .x6 .x7⟩,
      ⟨db + 32, 2, .evClr .x6⟩, ⟨db + 34, 2, .addi .x6 .x0 8⟩,
      ⟨db + 36, 4, .sll .x6 .x6 .x5⟩, ⟨db + 40, 4, .evSet .x6 false⟩,
      ⟨db + 44, 2, .sw .x7 .x2 0⟩, ⟨db + 46, 2, .jalr .x1⟩,
      ⟨db + 4, 4, .jal .x0 (jBack (db + 4))⟩ ]
  | .split4, 1 =>
    [ ⟨db, 4, .jal .x1 8⟩,
      ⟨db + 8, 2, .lw .x5 .x2 0⟩, ⟨db + 10, 2, .addi .x6 .x0 1⟩,
      ⟨db + 12, 4, .sll .x6 .x6 .x5⟩, ⟨db + 16, 2, .evSet .x6 true⟩,
      ⟨db + 18, 2, .addi .x6 .x0 8⟩, ⟨db + 20, 4, .sll .x6 .x6 .x5⟩,
      ⟨db + 24, 2, .setEvMask .x6 true⟩, ⟨db + 26, 2, .evWait .x7⟩,
      ⟨db + 28, 4, .xori .x5 .x5 4⟩, ⟨db + 32, 2, .sw .x5 .x2 0⟩,
      ⟨db + 34, 2, .jalr .x1⟩, ⟨db + 4, 4, .jal .x0 (jBack (db + 4))⟩ ]
  | .split4, 2 =>
    [ ⟨db, 4, .jal .x1 8⟩,
      ⟨db + 8, 2, .lw .x5 .x2 0⟩, ⟨db + 10, 2, .addi .x6 .x0 1⟩,
      ⟨db + 12, 4, .sll .x6 .x6 .x5⟩, ⟨db + 16, 4, .setEvMask .x6 false⟩,
      ⟨db + 20, 2, .evWait .x7⟩, ⟨db + 22, 2, .addi .x6 .x0 2⟩,
      ⟨db + 24, 4, .sll .x6 .x6 .x5⟩, ⟨db + 28, 2, .evSet .x6 true⟩,
      ⟨db + 30, 2, .addi .x6 .x0 8⟩, ⟨db + 32, 4, .sll .x6 .x6 .x5⟩,
      ⟨db + 36, 2, .setEvMask .x6 true⟩, ⟨db + 38, 2, .evWait .x7⟩,
      ⟨db + 40, 4, .xori .x5 .x5 4⟩, ⟨db + 44, 2, .sw .x5 .x2 0⟩,
      ⟨db + 46, 2, .jalr .x1⟩, ⟨db + 4, 4, .jal .x0 (jBack (db + 4))⟩ ]
  | .split4, _ =>
    [ ⟨db, 4, .jal .x1 8⟩,
      ⟨db + 8, 2, .lw .x5 .x2 0⟩, ⟨db + 10, 2, .addi .x6 .x0 2⟩,
      ⟨db + 12, 4, .sll .x6 .x6 .x5⟩, ⟨db + 16, 4, .setEvMask .x6 false⟩,
      ⟨db + 20, 2, .evWait .x7⟩, ⟨db + 22, 2, .addi .x6 .x0 4⟩,
      ⟨db + 24, 4, .sll .x6 .x6 .x5⟩, ⟨db + 28, 2, .evSet .x6 true⟩,
      ⟨db + 30, 2, .addi .x6 .x0 8⟩, ⟨db + 32, 4, .sll .x6 .x6 .x5⟩,
      ⟨db + 36, 2, .setEvMask .x6 true⟩, ⟨db + 38, 2, .evWait .x7⟩,
      ⟨db + 40, 4, .xori .x5 .x5 4⟩, ⟨db + 44, 2, .sw .x5 .x2 0⟩,
      ⟨db + 46, 2, .jalr .x1⟩, ⟨db + 4, 4, .jal .x0 (jBack (db + 4))⟩ ]

/-- Full per-core session program (`_start → cmd_loop(barrier) → do_barrier → cmd_loop(halt) →
do_halt`) for `(fam, lvl, cid)`. -/
noncomputable def mlkem4BioSessionProg (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    (cid : CoreId) : List MiniStep :=
  startProg fam lvl cid ++ cmdLoopProg fam lvl cid ++ barrierProg fam lvl cid ++
  cmdLoopProg fam lvl cid ++ [⟨mlkem4BioDoHaltOff fam, 2, .halt⟩]

private theorem mlkem4BioSessionProg_cert_row4 (lvl : MlKemSecLevel) (cid : CoreId) :
    (mlkem4BioSessionProg .row4 lvl cid).all
      (checkMiniStep (mlkem4BioImg .row4 lvl cid)) = true := by
  cases lvl <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide

private theorem mlkem4BioSessionProg_cert_split4 (lvl : MlKemSecLevel) (cid : CoreId) :
    (mlkem4BioSessionProg .split4 lvl cid).all
      (checkMiniStep (mlkem4BioImg .split4 lvl cid)) = true := by
  cases lvl <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide

/-- **Master 24-Binary Instruction Decode Certificate (`by decide`):**
Every single instruction in `mlkem4BioSessionProg` matches the exact SHA-256-pinned machine
code of `mlkem4BioImg fam lvl cid`, is `bioWellFormedInstr`, GPIO-free, register-bounded, and
agrees with `decodeMemAccessSpec` across ALL 24 binaries! -/
theorem mlkem4BioSessionProg_cert (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    (mlkem4BioSessionProg fam lvl cid).all (checkMiniStep (mlkem4BioImg fam lvl cid)) = true ∧
    (mlkem4BioSessionProg fam lvl cid).all MiniStep.regsOk = true ∧
    (mlkem4BioSessionProg fam lvl cid).length = mlkem4BioSessionLen fam cid :=
  ⟨by cases fam
      · exact mlkem4BioSessionProg_cert_row4 lvl cid
      · exact mlkem4BioSessionProg_cert_split4 lvl cid,
   by
     cases fam <;> cases lvl <;>
       rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide,
   by
     cases fam <;> cases lvl <;>
       rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide⟩

/-! ## 2. Symbolic Session Machine & Exact 24-Binary Trace Certificate -/

/-- Exact abstract control/register/stack-frame state tracked across `mlkem4BioSessionProg`. -/
structure SymCoreState where
  pc : Nat
  x1 : Option (BitVec 32)
  x2 : Option (BitVec 32)
  x3 : Option (BitVec 32)
  x5 : Option (BitVec 32)
  x6 : Option (BitVec 32)
  x7 : Option (BitVec 32)
  x14 : Option (BitVec 32)
  evMask : Option (BitVec 32)
  sp0 : Option (BitVec 32)
  sp8 : Option (BitVec 32)
  sp12 : Option (BitVec 32)
  sp44 : Option (BitVec 32)
  trapped : Bool
  deriving DecidableEq, Repr

/-- Initial abstract state at hardware reset (`pc = 0`, `trapped = false`, regs arbitrary). -/
def SymCoreState.init : SymCoreState :=
  { pc := 0, x1 := none, x2 := none, x3 := none, x5 := none, x6 := none, x7 := none,
    x14 := none, evMask := none, sp0 := none, sp8 := none, sp12 := none, sp44 := none,
    trapped := false }

def SymCoreState.getReg (s : SymCoreState) : Reg → Option (BitVec 32)
  | .x0 => some 0#32 | .x1 => s.x1 | .x2 => s.x2 | .x3 => s.x3
  | .x5 => s.x5 | .x6 => s.x6 | .x7 => s.x7 | .x14 => s.x14
  | _ => none

def SymCoreState.setReg (s : SymCoreState) (r : Reg) (v : Option (BitVec 32)) : SymCoreState :=
  match r with
  | .x1 => { s with x1 := v } | .x2 => { s with x2 := v } | .x3 => { s with x3 := v }
  | .x5 => { s with x5 := v } | .x6 => { s with x6 := v } | .x7 => { s with x7 := v }
  | .x14 => { s with x14 := v } | _ => s

/-- Concrete agreement between `BioCoreState`/`Imem` and `SymCoreState` for `(fam, lvl, cid)`. -/
def SymStateMatches (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    (s : SymCoreState) (c : BioCoreState) (im : Imem) : Prop :=
  let spW := (4096 - mlkem4BioStackBytes fam lvl) / 4
  ImemMatchesBioImg (mlkem4BioImg fam lvl cid) im ∧
  c.pc = BitVec.ofNat 32 s.pc ∧
  c.trapped = s.trapped ∧
  c.pendingWb = none ∧
  (∀ v, s.x1 = some v → c.regs.X1 = v) ∧
  (∀ v, s.x2 = some v → c.regs.X2 = v) ∧
  (∀ v, s.x3 = some v → c.regs.X3 = v) ∧
  (∀ v, s.x5 = some v → c.regs.X5 = v) ∧
  (∀ v, s.x6 = some v → c.regs.X6 = v) ∧
  (∀ v, s.x7 = some v → c.regs.X7 = v) ∧
  (∀ v, s.x14 = some v → c.regs.X14 = v) ∧
  (∀ v, s.evMask = some v → c.eventMask = v) ∧
  (∀ v, s.sp0 = some v → im.readWord (BitVec.ofNat 10 spW) = v) ∧
  (∀ v, s.sp8 = some v → im.readWord (BitVec.ofNat 10 (spW + 2)) = v) ∧
  (∀ v, s.sp12 = some v → im.readWord (BitVec.ofNat 10 (spW + 3)) = v) ∧
  (∀ v, s.sp44 = some v → im.readWord (BitVec.ofNat 10 (spW + 11)) = v)

/-- Pure classification of the shared-state IO effect at one `MiniStep`. -/
inductive SessionIoKind where
  | pure
  | fifoPop (fid : FifoId) (cmd : BitVec 32)
  | evSet (m24 : BitVec 24)
  | evClr (m24 : BitVec 24)
  | evWait (m32 : BitVec 32)
  | halt
  deriving DecidableEq, Repr

/-- Symbolic 1-step evaluator computing `(nextState, nextCmds, ioKind, obsStep)`. -/
def evalSymStep (img : BioCryptoImage) (sp0 : BitVec 32) (ms : MiniStep)
    (s : SymCoreState) (cmds : List (BitVec 32)) :
    Option (SymCoreState × List (BitVec 32) × SessionIoKind × BioObsStep) :=
  if s.trapped || s.pc != ms.pc then none
  else
    let nextPc := (ms.pc + ms.sz) % (2 ^ 32)
    let mkObs (ma : Option (Bool × BitVec 32 × Nat)) (st : StepStatus) : BioObsStep :=
      { pc := BitVec.ofNat 32 ms.pc, memAccess := ma, status := some st }
    match ms.op with
    | .lui rd imm =>
      let v := imm.toBitVec.setWidth 32 <<< 12
      some ({ s.setReg rd (some v) with pc := nextPc }, cmds, .pure, mkObs none .stepped)
    | .auipc rd imm =>
      let v := BitVec.ofNat 32 ms.pc + (imm.toBitVec.setWidth 32 <<< 12)
      some ({ s.setReg rd (some v) with pc := nextPc }, cmds, .pure, mkObs none .stepped)
    | .addi rd rs imm =>
      match s.getReg rs with
      | none => none
      | some a =>
        some ({ s.setReg rd (some (a + imm.toBitVec.setWidth 32)) with pc := nextPc },
          cmds, .pure, mkObs none .stepped)
    | .andi rd rs imm =>
      match s.getReg rs with
      | none => none
      | some a =>
        some ({ s.setReg rd (some (a &&& imm.toBitVec.setWidth 32)) with pc := nextPc },
          cmds, .pure, mkObs none .stepped)
    | .xori rd rs imm =>
      match s.getReg rs with
      | none => none
      | some a =>
        some ({ s.setReg rd (some (a ^^^ imm.toBitVec.setWidth 32)) with pc := nextPc },
          cmds, .pure, mkObs none .stepped)
    | .slli rd rs sh =>
      match s.getReg rs with
      | none => none
      | some a =>
        some ({ s.setReg rd (some (a <<< sh)) with pc := nextPc },
          cmds, .pure, mkObs none .stepped)
    | .srli rd rs sh =>
      match s.getReg rs with
      | none => none
      | some a =>
        some ({ s.setReg rd (some (a >>> sh)) with pc := nextPc },
          cmds, .pure, mkObs none .stepped)
    | .add rd r1 r2 =>
      match s.getReg r1, s.getReg r2 with
      | some a, some b =>
        some ({ s.setReg rd (some (a + b)) with pc := nextPc },
          cmds, .pure, mkObs none .stepped)
      | _, _ => none
    | .sll rd r1 r2 =>
      match s.getReg r1, s.getReg r2 with
      | some a, some b =>
        some ({ s.setReg rd (some (a <<< (b.toNat % 32))) with pc := nextPc },
          cmds, .pure, mkObs none .stepped)
      | _, _ => none
    | .lw rd base off =>
      match s.getReg base with
      | none => none
      | some b =>
        let addr := b + off.toBitVec.setWidth 32
        let val? : Option (BitVec 32) :=
          if addr == sp0 then s.sp0
          else if addr.toNat % 4 == 0 && addr.toNat + 4 ≤ img.imageBytes then
            some (bioImgWordAt img (addr.toNat / 4))
          else none
        match val? with
        | none => none
        | some v =>
          some ({ s.setReg rd (some v) with pc := nextPc }, cmds, .pure,
            mkObs (some (false, addr, 4)) .stepped)
    | .lhu rd base off =>
      match s.getReg base with
      | none => none
      | some b =>
        let addr := b + off.toBitVec.setWidth 32
        if addr.toNat % 2 == 0 && addr.toNat + 2 ≤ img.imageBytes then
          let v := (bioImgHalfAt img addr.toNat).zeroExtend 32
          some ({ s.setReg rd (some v) with pc := nextPc }, cmds, .pure,
            mkObs (some (false, addr, 2)) .stepped)
        else none
    | .sw rs base off =>
      match s.getReg rs, s.getReg base with
      | some v, some b =>
        let addr := b + off.toBitVec.setWidth 32
        let s'? : Option SymCoreState :=
          if addr == sp0 then some { s with sp0 := some v, pc := nextPc }
          else if addr == sp0 + 8#32 then some { s with sp8 := some v, pc := nextPc }
          else if addr == sp0 + 12#32 then some { s with sp12 := some v, pc := nextPc }
          else if addr == sp0 + 44#32 then some { s with sp44 := some v, pc := nextPc }
          else none
        match s'? with
        | none => none
        | some s' => some (s', cmds, .pure, mkObs (some (true, addr, 4)) .stepped)
      | _, _ => none
    | .jal rd imm =>
      let tgt := (BitVec.ofNat 32 ms.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
      let s1 := if rd == .x0 then s else s.setReg rd (some (BitVec.ofNat 32 nextPc))
      some ({ s1 with pc := tgt.toNat }, cmds, .pure, mkObs none .stepped)
    | .jalr rs =>
      match s.getReg rs with
      | none => none
      | some v =>
        let tgt := v &&& ~~~1#32
        some ({ s with pc := tgt.toNat }, cmds, .pure, mkObs none .stepped)
    | .fifoPop rd fid =>
      match cmds with
      | [] => none
      | cmd :: rest =>
        some ({ s.setReg rd (some cmd) with pc := nextPc }, rest,
          .fifoPop fid cmd, mkObs none .stepped)
    | .setEvMask rs _ =>
      match s.getReg rs with
      | none => none
      | some v =>
        some ({ s with evMask := some v, pc := nextPc }, cmds, .pure, mkObs none .stepped)
    | .evWait rd =>
      match s.evMask with
      | none => none
      | some m =>
        if m == 0#32 then none
        else some ({ s.setReg rd none with pc := nextPc }, cmds,
          .evWait m, mkObs none .stepped)
    | .evSet rs _ =>
      match s.getReg rs with
      | none => none
      | some v =>
        some ({ s with pc := nextPc }, cmds, .evSet (v.extractLsb' 0 24),
          mkObs none .stepped)
    | .evClr rs =>
      match s.getReg rs with
      | none => none
      | some v =>
        some ({ s with pc := nextPc }, cmds, .evClr (v.extractLsb' 0 24),
          mkObs none .stepped)
    | .halt =>
      some ({ s with trapped := true }, cmds, .halt, mkObs none .trapped)

/-- Run the symbolic evaluator over a prefix of length `k` of `mlkem4BioSessionProg`. -/
noncomputable def runSymPrefix (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    Nat → Option (SymCoreState × List (BitVec 32) × List (SessionIoKind × BioObsStep))
  | 0 => some (SymCoreState.init, mlkem4BioSessionCmds, [])
  | k + 1 =>
    match runSymPrefix fam lvl cid k with
    | none => none
    | some (s, cmds, tr) =>
      match (mlkem4BioSessionProg fam lvl cid)[k]? with
      | none => none
      | some ms =>
        match evalSymStep (mlkem4BioImg fam lvl cid) (mlkem4BioSp0 fam lvl) ms s cmds with
        | none => none
        | some (s', cmds', io, obs) => some (s', cmds', tr ++ [(io, obs)])

/-- Exact symbolic state at step `k` (`k ≤ mlkem4BioSessionLen fam cid`). -/
noncomputable def symStateAt (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    (k : Nat) : SymCoreState :=
  match runSymPrefix fam lvl cid k with
  | some (s, _, _) => s
  | none => SymCoreState.init

/-- Exact remaining private-FIFO commands at step `k`. -/
noncomputable def symCmdsAt (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    (k : Nat) : List (BitVec 32) :=
  match runSymPrefix fam lvl cid k with
  | some (_, cmds, _) => cmds
  | none => []

/-- Exact `(SessionIoKind, BioObsStep)` at step `k` (`k < mlkem4BioSessionLen fam cid`). -/
noncomputable def symStepInfoAt (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    (k : Nat) : SessionIoKind × BioObsStep :=
  match runSymPrefix fam lvl cid (k + 1) with
  | some (_, _, tr) => tr.getLast?.getD (.pure, { pc := 0#32, memAccess := none, status := none })
  | none => (.pure, { pc := 0#32, memAccess := none, status := none })

/-- Exact full-session `(pc, memAccess, status)` observation trace for `(fam, lvl, cid)`. -/
noncomputable def mlkem4BioFullObs (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    List BioObsStep :=
  match runSymPrefix fam lvl cid (mlkem4BioSessionLen fam cid) with
  | some (_, _, tr) => tr.map Prod.snd
  | none => []

/-- Exact full-session PC trace for `(fam, lvl, cid)`. -/
noncomputable def mlkem4BioFullPcs (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    List (BitVec 32) :=
  (mlkem4BioFullObs fam lvl cid).map BioObsStep.pc

/-- Extract the abstract event-barrier IO trace (`evSet`/`evClr`/`evWait` only) of `(fam, lvl,
cid)` across the full session. -/
noncomputable def symEventIoSeq (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    List SessionIoKind :=
  match runSymPrefix fam lvl cid (mlkem4BioSessionLen fam cid) with
  | some (_, _, tr) =>
    (tr.map Prod.fst).filter fun
      | .evSet _ | .evClr _ | .evWait _ => true
      | _ => false
  | none => []

/-- **24-Binary Symbolic Trace & Barrier-IO Soundness Certificate (`by decide`):**
For ALL 24 binaries `(fam, lvl, cid)`:
1. `runSymPrefix` succeeds through the entire session ending in `trapped = true`, `cmds = []`,
   `sp0 = some 4#32` (barrier phase toggled `0 → 4`), `gp = some 3329#32`, `sp12 = some 0x6ba8f301`,
2. Exact barrier event-IO trace:
   - Core 0: `[evWait 4#32, evClr 0xf0#24, evSet 8#24]`
   - Core 1: `[evSet 1#24, evWait 8#32]`
   - Core 2: `[evWait 1#32, evSet 2#24, evWait 8#32]`
   - Core 3: `[evWait 2#32, evSet 4#24, evWait 8#32]`. -/
theorem mlkem4Bio_symTrace_cert (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    let n := mlkem4BioSessionLen fam cid
    (runSymPrefix fam lvl cid n).isSome = true ∧
    (symStateAt fam lvl cid n).trapped = true ∧
    symCmdsAt fam lvl cid n = [] ∧
    (symStateAt fam lvl cid n).sp0 = some 4#32 ∧
    (symStateAt fam lvl cid n).x3 = some 3329#32 ∧
    (symStateAt fam lvl cid n).sp12 = some 0x6ba8f301#32 ∧
    (mlkem4BioFullObs fam lvl cid).length = n ∧
    symEventIoSeq fam lvl cid =
      match cid.val with
      | 0 => [.evWait 4#32, .evClr 0xf0#24, .evSet 8#24]
      | 1 => [.evSet 1#24, .evWait 8#32]
      | 2 => [.evWait 1#32, .evSet 2#24, .evWait 8#32]
      | _ => [.evWait 2#32, .evSet 4#24, .evWait 8#32] := by
  cases fam <;> cases lvl <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4

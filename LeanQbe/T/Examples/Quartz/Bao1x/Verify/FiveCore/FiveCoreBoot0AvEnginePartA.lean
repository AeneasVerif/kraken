/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Direct
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Parametric Pure-Crypto Avoidance Engine (`FiveCoreBoot0AvEngine`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) parametric stack/argument/callee-summary
abstract executor (`AvVal`, `AvEnv`, `AvSummary`, `AvState`, `avStep`, `avRun`, `avRun_sound`,
`av_prove_summary`) proving `Boot0StepsAvoids`, `st'.mmioLog = st.mmioLog`, `NonSramEq`,
`FiveCoreRealMemInv`, `sp`, and all 12 `rvCalleeSaved` registers for arbitrary `sp`, `ra`, and
pointer arguments.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 1. Parametric Pure-Crypto Abstract Executor (`AvExec`) -/

@[expose] public section

/-- Abstract 32-bit value for parametric pure-crypto control-flow & avoidance proofs. -/
inductive AvVal where
  | unk
  | lit (v : BitVec 32)
  | spOff (off : Nat)
  | argPtr (tag : Nat) (off : Nat)
  | mod4 (m : Nat)
  | symRa
  | symCal (r : Reg)
  deriving DecidableEq

instance : Inhabited AvVal := ⟨.unk⟩

/-- Callee summary for `AvExec`. Argument modes:
`0` unused, `1` ro-4al, `2` ro-byte, `3` rw-4al, `4` rw-byte, `5` pos-lit (`> 0`). -/
structure AvSummary where
  entryPc    : BitVec 32
  stkNeed    : Nat
  isMemcpyAl : Bool := false
  isMemsetAl : Bool := false
  a0Mode     : Nat := 0
  sz0        : Nat := 0
  a1Mode     : Nat := 0
  sz1        : Nat := 0
  a2Mode     : Nat := 0
  sz2        : Nat := 0
  deriving DecidableEq

structure AvEnv where
  spBase      : BitVec 32
  stkBytes    : Nat
  ra          : BitVec 32
  rf0         : RegFile 32
  argBase     : Nat → BitVec 32
  argSize     : Nat → Nat
  argWritable : Nat → Bool
  argAlign4   : Nat → Bool

def InBoot0RomSpan (base : BitVec 32) (len : Nat) : Prop :=
  0x6000_0000 ≤ base.toNat ∧ base.toNat + len ≤ 0x6000_0000 + 93296

def SpansDisj (b1 : BitVec 32) (n1 : Nat) (b2 : BitVec 32) (n2 : Nat) : Prop :=
  b1.toNat + n1 ≤ b2.toNat ∨ b2.toNat + n2 ≤ b1.toNat

def AvEnvValid (e : AvEnv) : Prop :=
  e.spBase.toNat % 4 = 0 ∧ e.stkBytes % 4 = 0 ∧ e.stkBytes ≤ 16384 ∧
  InSramSpan e.spBase e.stkBytes ∧
  e.ra.toNat % 2 = 0 ∧
  ∀ tag < 4, e.argSize tag > 0 →
    (e.argAlign4 tag = true → (e.argBase tag).toNat % 4 = 0) ∧
    (if e.argWritable tag then
      InSramSpan (e.argBase tag) (e.argSize tag) ∧
      SpansDisj (e.argBase tag) (e.argSize tag) e.spBase e.stkBytes
     else
      InSramSpan (e.argBase tag) (e.argSize tag) ∨
      InBoot0RomSpan (e.argBase tag) (e.argSize tag))

def AvVal.Matches (e : AvEnv) : AvVal → BitVec 32 → Prop
  | .unk, _ => True
  | .lit c, v => v = c
  | .spOff off, v => off ≤ e.stkBytes ∧ v = e.spBase + BitVec.ofNat 32 off
  | .argPtr tag off, v => tag < 4 ∧ off ≤ e.argSize tag ∧ v = e.argBase tag + BitVec.ofNat 32 off
  | .mod4 m, v => v.toNat % 4 = m % 4
  | .symRa, v => v = e.ra
  | .symCal r, v => v = e.rf0.get r

abbrev AvRegs := Tree4 AvVal
abbrev AvStk := Tree4 AvVal

def AvRegs.get (fr : AvRegs) (r : Reg) : AvVal :=
  let idx := r.toFin.val
  if idx == 0 then .lit 0#32 else Tree4.get 3 fr idx

def AvRegs.set (fr : AvRegs) (r : Reg) (v : AvVal) : AvRegs :=
  let idx := r.toFin.val
  if idx == 0 then fr else Tree4.set 3 fr idx v

def avRegsInit (spOff0 : Nat) (a0 a1 a2 : AvVal) : AvRegs :=
  let r : AvRegs := .leaf .unk
  let r := r.set .ra .symRa
  let r := r.set .sp (.spOff spOff0)
  let r := r.set .s0 (.symCal .s0); let r := r.set .s1 (.symCal .s1)
  let r := r.set .s2 (.symCal .s2); let r := r.set .s3 (.symCal .s3)
  let r := r.set .s4 (.symCal .s4); let r := r.set .s5 (.symCal .s5)
  let r := r.set .s6 (.symCal .s6); let r := r.set .s7 (.symCal .s7)
  let r := r.set .s8 (.symCal .s8); let r := r.set .s9 (.symCal .s9)
  let r := r.set .s10 (.symCal .s10); let r := r.set .s11 (.symCal .s11)
  ((r.set .a0 a0).set .a1 a1).set .a2 a2

def avRegsForgetCallerSaved (fr : AvRegs) : AvRegs :=
  let r : AvRegs := .leaf .unk
  let r := r.set .sp (fr.get .sp)
  let r := r.set .s0 (fr.get .s0); let r := r.set .s1 (fr.get .s1)
  let r := r.set .s2 (fr.get .s2); let r := r.set .s3 (fr.get .s3)
  let r := r.set .s4 (fr.get .s4); let r := r.set .s5 (fr.get .s5)
  let r := r.set .s6 (fr.get .s6); let r := r.set .s7 (fr.get .s7)
  let r := r.set .s8 (fr.get .s8); let r := r.set .s9 (fr.get .s9)
  (r.set .s10 (fr.get .s10)).set .s11 (fr.get .s11)

def avStkClearGo : Nat → Nat → Nat → AvStk → AvStk
  | 0, lo0, hi0, t0 => if lo0 == 0 && 0 < hi0 then .leaf .unk else t0
  | d + 1, lo0, hi0, t0 =>
    if hi0 ≤ lo0 || 4 ^ (d + 1) ≤ lo0 then t0
    else if lo0 == 0 && 4 ^ (d + 1) ≤ hi0 then .leaf .unk
    else
      let (c0, c1, c2, c3) := match t0 with
        | .leaf v => (.leaf v, .leaf v, .leaf v, .leaf v)
        | .node a b c d => (a, b, c, d)
      .node (avStkClearGo d (divCeil4Sub lo0 0) (divCeil4Sub hi0 0) c0)
            (avStkClearGo d (divCeil4Sub lo0 1) (divCeil4Sub hi0 1) c1)
            (avStkClearGo d (divCeil4Sub lo0 2) (divCeil4Sub hi0 2) c2)
            (avStkClearGo d (divCeil4Sub lo0 3) (divCeil4Sub hi0 3) c3)

def avStkClearRange (lo hi : Nat) (t : AvStk) : AvStk :=
  if hi ≤ lo then t else avStkClearGo 6 lo hi t

structure AvCfg where
  stkBytes    : Nat
  argSize     : Nat → Nat
  argWritable : Nat → Bool
  argAlign4   : Nat → Bool

structure AvState where
  pc   : BitVec 32
  done : Bool
  regs : AvRegs
  stk  : AvStk

def AvCfg.ofEnv (e : AvEnv) : AvCfg :=
  ⟨e.stkBytes, e.argSize, e.argWritable, e.argAlign4⟩

def avCheckArg (cfg : AvCfg) (spCur : Nat) (mode sz : Nat) (v : AvVal) :
    Option (Option (Nat × Nat)) :=
  match mode with
  | 0 => some none
  | 1 =>
    match v with
    | .spOff off =>
      if spCur ≤ off && off + sz ≤ cfg.stkBytes && off % 4 == 0 then some none else none
    | .argPtr tag off =>
      if tag < 4 && 0 < cfg.argSize tag && off + sz ≤ cfg.argSize tag &&
         cfg.argAlign4 tag && off % 4 == 0 then some none else none
    | .lit a =>
      if 0x6000_0000 ≤ a.toNat && a.toNat + sz ≤ 0x6000_0000 + 93296 && a.toNat % 4 == 0 then
        some none else none
    | _ => none
  | 2 =>
    match v with
    | .spOff off => if spCur ≤ off && off + sz ≤ cfg.stkBytes then some none else none
    | .argPtr tag off =>
      if tag < 4 && 0 < cfg.argSize tag && off + sz ≤ cfg.argSize tag then some none else none
    | .lit a =>
      if 0x6000_0000 ≤ a.toNat && a.toNat + sz ≤ 0x6000_0000 + 93296 then some none else none
    | _ => none
  | 3 =>
    match v with
    | .spOff off =>
      if spCur ≤ off && off + sz ≤ cfg.stkBytes && off % 4 == 0 then
        some (some (off / 4, (off + sz + 3) / 4)) else none
    | .argPtr tag off =>
      if tag < 4 && 0 < cfg.argSize tag && cfg.argWritable tag && cfg.argAlign4 tag &&
         off + sz ≤ cfg.argSize tag && off % 4 == 0 then some none else none
    | _ => none
  | 4 =>
    match v with
    | .spOff off =>
      if spCur ≤ off && off + sz ≤ cfg.stkBytes then
        some (some (off / 4, (off + sz + 3) / 4)) else none
    | .argPtr tag off =>
      if tag < 4 && 0 < cfg.argSize tag && cfg.argWritable tag && off + sz ≤ cfg.argSize tag then
        some none else none
    | _ => none
  | 5 =>
    match v with
    | .lit c => if 0 < c.toNat then some none else none
    | _ => none
  | _ => none

def avFindSummary : List AvSummary → BitVec 32 → Option AvSummary
  | [], _ => none
  | sm :: rest, pc => if sm.entryPc == pc then some sm else avFindSummary rest pc

def avTrySummary (cfg : AvCfg) (summs : List AvSummary) (s : AvState) : Option AvState :=
  match avFindSummary summs s.pc with
  | none => none
  | some sm =>
    match s.regs.get .sp with
    | .spOff spCur =>
      if !(sm.stkNeed ≤ spCur && spCur % 4 == 0 && sm.stkNeed % 4 == 0) then none
      else
        let chkOpt : Option (Option (Nat × Nat)) :=
          if sm.isMemcpyAl then
            match s.regs.get .a2 with
            | .lit lenBv =>
              let len := lenBv.toNat
              if 16 ≤ len && len % 4 == 0 then
                match avCheckArg cfg spCur 3 len (s.regs.get .a0),
                      avCheckArg cfg spCur 1 len (s.regs.get .a1) with
                | some c0, some _ => some c0
                | _, _ => none
              else none
            | _ => none
          else if sm.isMemsetAl then
            match s.regs.get .a2 with
            | .lit lenBv =>
              let len := lenBv.toNat
              if 4 ≤ len && len % 4 == 0 then avCheckArg cfg spCur 3 len (s.regs.get .a0)
              else none
            | _ => none
          else
            match avCheckArg cfg spCur sm.a0Mode sm.sz0 (s.regs.get .a0),
                  avCheckArg cfg spCur sm.a1Mode sm.sz1 (s.regs.get .a1),
                  avCheckArg cfg spCur sm.a2Mode sm.sz2 (s.regs.get .a2) with
            | some c0, some _, some _ => some c0
            | _, _, _ => none
        match chkOpt with
        | none => none
        | some c0 =>
          let stk1 := avStkClearRange ((spCur - sm.stkNeed) / 4) (spCur / 4) s.stk
          let stk2 := match c0 with
            | none => stk1
            | some (loW, hiW) => avStkClearRange loW hiW stk1
          let regs' := avRegsForgetCallerSaved s.regs
          match s.regs.get .ra with
          | .lit retPc =>
            if retPc.toNat % 2 == 0 then some ⟨retPc, false, regs', stk2⟩ else none
          | .symRa => some ⟨s.pc, true, regs', stk2⟩
          | _ => none
    | _ => none

def avAddImm (cfg : AvCfg) (v : AvVal) (imm : Int64) : AvVal :=
  match v with
  | .lit c => .lit (c + imm.toBitVec.setWidth 32)
  | .spOff off =>
    let o' := Int.ofNat off + imm.toInt
    if 0 ≤ o' && o' ≤ Int.ofNat cfg.stkBytes then .spOff o'.toNat else .unk
  | .argPtr tag off =>
    if tag < 4 then
      let o' := Int.ofNat off + imm.toInt
      if 0 ≤ o' && o' ≤ Int.ofNat (cfg.argSize tag) then .argPtr tag o'.toNat else .unk
    else .unk
  | _ => .unk

def avMod4Of (cfg : AvCfg) : AvVal → Option Nat
  | .lit c => some (c.toNat % 4)
  | .spOff off => some (off % 4)
  | .argPtr tag off =>
    if tag < 4 && 0 < cfg.argSize tag && cfg.argAlign4 tag then some (off % 4) else none
  | .mod4 m => some (m % 4)
  | _ => none

def avAddVals (cfg : AvCfg) (v1 v2 : AvVal) : AvVal :=
  match v1, v2 with
  | .lit a, .lit b => .lit (a + b)
  | .spOff off, .lit b => if off + b.toNat ≤ cfg.stkBytes then .spOff (off + b.toNat) else .unk
  | .lit a, .spOff off => if off + a.toNat ≤ cfg.stkBytes then .spOff (off + a.toNat) else .unk
  | .argPtr tag off, .lit b =>
    if tag < 4 && off + b.toNat ≤ cfg.argSize tag then .argPtr tag (off + b.toNat) else .unk
  | .lit a, .argPtr tag off =>
    if tag < 4 && off + a.toNat ≤ cfg.argSize tag then .argPtr tag (off + a.toNat) else .unk
  | _, _ => .unk

def avSubVals (cfg : AvCfg) (v1 v2 : AvVal) : AvVal :=
  match v1, v2 with
  | .lit a, .lit b => .lit (a - b)
  | .spOff off, .lit b => if b.toNat ≤ off then .spOff (off - b.toNat) else .unk
  | .argPtr tag off, .lit b =>
    if tag < 4 && b.toNat ≤ off then .argPtr tag (off - b.toNat) else .unk
  | .lit a, v =>
    if a == 0#32 then
      match avMod4Of cfg v with | some m => .mod4 ((4 - m % 4) % 4) | none => .unk
    else .unk
  | _, _ => .unk

def avOrVals (cfg : AvCfg) (v1 v2 : AvVal) : AvVal :=
  match v1, v2 with
  | .lit a, .lit b => .lit (a ||| b)
  | .spOff off, .lit b =>
    if off % 4 == 0 && b.toNat < 4 && off + b.toNat ≤ cfg.stkBytes then .spOff (off + b.toNat)
    else .unk
  | .lit a, .spOff off =>
    if off % 4 == 0 && a.toNat < 4 && off + a.toNat ≤ cfg.stkBytes then .spOff (off + a.toNat)
    else .unk
  | _, _ =>
    match avMod4Of cfg v1, avMod4Of cfg v2 with
    | some m1, some m2 => .mod4 ((m1 ||| m2) % 4)
    | _, _ => .unk

def avAndImm (cfg : AvCfg) (v : AvVal) (imm : Int64) : AvVal :=
  let iv := imm.toBitVec.setWidth 32
  match v with
  | .lit c => .lit (c &&& iv)
  | _ =>
    if iv == 3#32 then
      match avMod4Of cfg v with | some m => .lit (BitVec.ofNat 32 (m % 4)) | none => .unk
    else if iv == 1#32 then
      match avMod4Of cfg v with | some m => .lit (BitVec.ofNat 32 (m % 2)) | none => .unk
    else .unk

def avCmpEq : AvVal → AvVal → Option Bool
  | .lit a, .lit b => some (a == b)
  | .spOff o1, .spOff o2 => some (o1 == o2)
  | .argPtr t1 o1, .argPtr t2 o2 => if t1 == t2 then some (o1 == o2) else none
  | _, _ => none

def avCmpUlt : AvVal → AvVal → Option Bool
  | .lit a, .lit b => some (a.ult b)
  | .spOff o1, .spOff o2 => some (decide (o1 < o2))
  | .argPtr t1 o1, .argPtr t2 o2 => if t1 == t2 then some (decide (o1 < o2)) else none
  | _, _ => none

def avCmpSlt : AvVal → AvVal → Option Bool
  | .lit a, .lit b => some (a.slt b)
  | _, _ => none

def avLitUn (f : BitVec 32 → BitVec 32) : AvVal → AvVal
  | .lit a => .lit (f a)
  | _ => .unk

def avLitBin (f : BitVec 32 → BitVec 32 → BitVec 32) : AvVal → AvVal → AvVal
  | .lit a, .lit b => .lit (f a b)
  | _, _ => .unk

def avExecOp (cfg : AvCfg) (sz : Nat) (op : Operation) (s : AvState) : Option AvState :=
  let nextPc := s.pc + BitVec.ofNat 32 sz
  let r := s.regs
  let setR (rd : Reg) (v : AvVal) : Option AvState :=
    some { s with pc := nextPc, regs := r.set rd v }
  let litBin (rd r1 r2 : Reg) (f : BitVec 32 → BitVec 32 → BitVec 32) : Option AvState :=
    setR rd (avLitBin f (r.get r1) (r.get r2))
  let br (cond : Option Bool) (imm : Int64) : Option AvState :=
    match cond with
    | none => none
    | some b =>
      let dst := if b then s.pc + imm.toBitVec.setWidth 32 else nextPc
      if dst.toNat % 2 == 0 then some { s with pc := dst } else none
  let doLoad (rd breg : Reg) (imm : Int64) (mw : MemWidth) : Option AvState :=
    match avAddImm cfg (r.get breg) imm with
    | .spOff off =>
      if off + mw.bytes ≤ cfg.stkBytes && off % mw.bytes == 0 then
        setR rd (if mw == .W32 then s.stk.get 6 (off / 4) else .unk)
      else none
    | .argPtr tag off =>
      if tag < 4 && off + mw.bytes ≤ cfg.argSize tag &&
         (mw == .W8 || (cfg.argAlign4 tag && off % mw.bytes == 0)) then setR rd .unk
      else none
    | .lit a =>
      if 0x6000_0000 ≤ a.toNat && a.toNat + mw.bytes ≤ 0x6000_0000 + 93296 && isAligned mw a then
        setR rd .unk
      else none
    | _ => none
  let doStore (rs2 breg : Reg) (imm : Int64) (mw : MemWidth) : Option AvState :=
    match avAddImm cfg (r.get breg) imm with
    | .spOff off =>
      if off + mw.bytes ≤ cfg.stkBytes && off % mw.bytes == 0 then
        some
          { s with
            pc := nextPc,
            stk := s.stk.set 6 (off / 4) (if mw == .W32 then r.get rs2 else .unk) }
      else none
    | .argPtr tag off =>
      if tag < 4 && cfg.argWritable tag && off + mw.bytes ≤ cfg.argSize tag &&
         (mw == .W8 || (cfg.argAlign4 tag && off % mw.bytes == 0)) then some { s with pc := nextPc }
      else none
    | _ => none
  match op with
  | .ADDI rd r1 (.int64 imm) => setR rd (avAddImm cfg (r.get r1) imm)
  | .SLTI rd r1 (.int64 imm) =>
    setR rd (avLitUn (fun a => if a.slt (imm.toBitVec.setWidth 32) then 1#32 else 0#32) (r.get r1))
  | .SLTIU rd r1 (.int64 imm) =>
    setR rd (avLitUn (fun a => if a.ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32) (r.get r1))
  | .XORI rd r1 (.int64 imm) =>
    setR rd (avLitUn (fun a => a ^^^ imm.toBitVec.setWidth 32) (r.get r1))
  | .ORI rd r1 (.int64 imm) => setR rd (avOrVals cfg (r.get r1) (.lit (imm.toBitVec.setWidth 32)))
  | .ANDI rd r1 (.int64 imm) => setR rd (avAndImm cfg (r.get r1) imm)
  | .SLLI rd r1 sh =>
    if sh < 32 then setR rd (avLitUn (fun a => a <<< sh) (r.get r1)) else none
  | .SRLI rd r1 sh =>
    if sh < 32 then setR rd (avLitUn (fun a => a >>> sh) (r.get r1)) else none
  | .SRAI rd r1 sh =>
    if sh < 32 then setR rd (avLitUn (fun a => a.sshiftRight sh) (r.get r1)) else none
  | .ADD rd r1 r2 => setR rd (avAddVals cfg (r.get r1) (r.get r2))
  | .SUB rd r1 r2 => setR rd (avSubVals cfg (r.get r1) (r.get r2))
  | .OR rd r1 r2 => setR rd (avOrVals cfg (r.get r1) (r.get r2))
  | .MUL rd r1 r2 => litBin rd r1 r2 (· * ·)
  | .MULHU rd r1 r2 => litBin rd r1 r2 rvMulhu
  | .SLL rd r1 r2 => litBin rd r1 r2 (fun a b => a <<< (b.toNat % 32))
  | .SLT rd r1 r2 => litBin rd r1 r2 (fun a b => if a.slt b then 1#32 else 0#32)
  | .SLTU rd r1 r2 => litBin rd r1 r2 (fun a b => if a.ult b then 1#32 else 0#32)
  | .XOR rd r1 r2 => litBin rd r1 r2 (· ^^^ ·)
  | .SRL rd r1 r2 => litBin rd r1 r2 (fun a b => a >>> (b.toNat % 32))
  | .SRA rd r1 r2 => litBin rd r1 r2 (fun a b => a.sshiftRight (b.toNat % 32))
  | .AND rd r1 r2 => litBin rd r1 r2 (· &&& ·)
  | .LUI rd (.int64 imm) => setR rd (.lit (imm.toBitVec.setWidth 32 <<< 12))
  | .AUIPC rd (.int64 imm) => setR rd (.lit (s.pc + (imm.toBitVec.setWidth 32 <<< 12)))
  | .JAL rd (.int64 imm) =>
    let dst := s.pc + imm.toBitVec.setWidth 32
    if dst.toNat % 2 == 0 then some { s with pc := dst, regs := r.set rd (.lit nextPc) } else none
  | .JALR rd rs1 (.int64 imm) =>
    match r.get rs1 with
    | .lit base =>
      let dst := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32
      if dst.toNat % 2 == 0 then some { s with pc := dst, regs := r.set rd (.lit nextPc) } else none
    | .symRa => if rd == .x0 && imm == 0 then some { s with done := true } else none
    | _ => none
  | .BEQ r1 r2 (.int64 imm) => br (avCmpEq (r.get r1) (r.get r2)) imm
  | .BNE r1 r2 (.int64 imm) => br ((avCmpEq (r.get r1) (r.get r2)).map (!·)) imm
  | .BLT r1 r2 (.int64 imm) => br (avCmpSlt (r.get r1) (r.get r2)) imm
  | .BGE r1 r2 (.int64 imm) => br ((avCmpSlt (r.get r1) (r.get r2)).map (!·)) imm
  | .BLTU r1 r2 (.int64 imm) => br (avCmpUlt (r.get r1) (r.get r2)) imm
  | .BGEU r1 r2 (.int64 imm) => br ((avCmpUlt (r.get r1) (r.get r2)).map (!·)) imm
  | .LB rd ⟨b, .int64 imm⟩  => doLoad rd b imm .W8
  | .LH rd ⟨b, .int64 imm⟩  => doLoad rd b imm .W16
  | .LW rd ⟨b, .int64 imm⟩  => doLoad rd b imm .W32
  | .LBU rd ⟨b, .int64 imm⟩ => doLoad rd b imm .W8
  | .LHU rd ⟨b, .int64 imm⟩ => doLoad rd b imm .W16
  | .SB rs2 ⟨b, .int64 imm⟩ => doStore rs2 b imm .W8
  | .SH rs2 ⟨b, .int64 imm⟩ => doStore rs2 b imm .W16
  | .SW rs2 ⟨b, .int64 imm⟩ => doStore rs2 b imm .W32
  | _ => none

def avStep (cfg : AvCfg) (summs : List AvSummary) (avoidB : BitVec 32 → Bool)
    (s : AvState) : Option AvState :=
  if s.done then some s
  else match avTrySummary cfg summs s with
    | some s' => some s'
    | none =>
      let n := s.pc.toNat
      if !(avoidB s.pc && 0x6000_0000 ≤ n && n < 0x6000_0000 + 0x14004 && n % 2 == 0) then none
      else match boot0FetchDecodeFast s.pc with
        | none => none
        | some (sz, ins) => avExecOp cfg sz ins.op s

def avRun (cfg : AvCfg) (summs : List AvSummary) (avoidB : BitVec 32 → Bool) :
    Nat → AvState → Option AvState
  | 0, s => some s
  | n + 1, s =>
    match avStep cfg summs avoidB s with
    | none => none
    | some s1 => avRun cfg summs avoidB n s1

def AvRegsAgrees (e : AvEnv) (fr : AvRegs) (rf : RegFile 32) : Prop :=
  ∀ r : Reg, (fr.get r).Matches e (rf.get r)

def AvStkAgrees (e : AvEnv) (stk : AvStk) (dmem : Mem 32) : Prop :=
  ∀ wIdx : Nat, 4 * wIdx + 4 ≤ e.stkBytes →
    stk.get 6 wIdx ≠ .unk →
    ∃ w : BitVec 32,
      Mem.loadInt dmem (e.spBase + BitVec.ofNat 32 (4 * wIdx)) 4 = some (w.toNat : Int) ∧
      (stk.get 6 wIdx).Matches e w

def AvMemPreserved (e : AvEnv) (d0 d1 : Mem 32) : Prop :=
  ∀ a : BitVec 32,
    (a.toNat < e.spBase.toNat ∨ e.spBase.toNat + e.stkBytes ≤ a.toNat) →
    (∀ tag < 4, e.argWritable tag = true → e.argSize tag > 0 →
      a.toNat < (e.argBase tag).toNat ∨ (e.argBase tag).toNat + e.argSize tag ≤ a.toNat) →
    d1.get? a = d0.get? a

def AvStateMatches (e : AvEnv) (s : AvState) (st : MmioState 32) : Prop :=
  (if s.done then st.mach.pc = pc64 e.ra else st.mach.pc = pc64 s.pc) ∧
  AvRegsAgrees e s.regs st.mach.data.regs ∧
  AvStkAgrees e s.stk st.mach.data.dmem

def AvSummarySound (env : MmioEnv 32) (x : BitVec 32) (avoidP : BitVec 32 → Prop)
    (sm : AvSummary) : Prop :=
  ∀ (st : MmioState 32) (spBase ra : BitVec 32) (dstOpt : Option (BitVec 32 × Nat)),
    FiveCoreRealMemInv x st.mach.data.dmem →
    st.mach.pc = pc64 sm.entryPc →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 sm.stkNeed →
    spBase.toNat % 4 = 0 → sm.stkNeed % 4 = 0 → InSramSpan spBase sm.stkNeed →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    (if sm.isMemcpyAl then
      ∃ len : Nat, 16 ≤ len ∧ len % 4 = 0 ∧ st.mach.data.regs.get .a2 = BitVec.ofNat 32 len ∧
        let dst := st.mach.data.regs.get .a0; let src := st.mach.data.regs.get .a1
        dstOpt = some (dst, len) ∧ dst.toNat % 4 = 0 ∧ InSramSpan dst len ∧
        SpansDisj dst len spBase sm.stkNeed ∧ src.toNat % 4 = 0 ∧
        (InSramSpan src len ∨ InBoot0RomSpan src len)
     else if sm.isMemsetAl then
      ∃ len : Nat, 4 ≤ len ∧ len % 4 = 0 ∧ st.mach.data.regs.get .a2 = BitVec.ofNat 32 len ∧
        let dst := st.mach.data.regs.get .a0
        dstOpt = some (dst, len) ∧ dst.toNat % 4 = 0 ∧ InSramSpan dst len ∧
        SpansDisj dst len spBase sm.stkNeed
     else
      let chk (m sz : Nat) (v : BitVec 32) : Prop :=
        match m with
        | 0 => True
        | 1 => v.toNat % 4 = 0 ∧ (InSramSpan v sz ∨ InBoot0RomSpan v sz)
        | 2 => InSramSpan v sz ∨ InBoot0RomSpan v sz
        | 3 => v.toNat % 4 = 0 ∧ InSramSpan v sz ∧ SpansDisj v sz spBase sm.stkNeed
        | 4 => InSramSpan v sz ∧ SpansDisj v sz spBase sm.stkNeed
        | 5 => 0 < v.toNat
        | _ => False
      chk sm.a0Mode sm.sz0 (st.mach.data.regs.get .a0) ∧
      chk sm.a1Mode sm.sz1 (st.mach.data.regs.get .a1) ∧
      chk sm.a2Mode sm.sz2 (st.mach.data.regs.get .a2) ∧
      dstOpt = if sm.a0Mode == 3 || sm.a0Mode == 4 then
                 some (st.mach.data.regs.get .a0, sm.sz0) else none) →
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env avoidP n st st' ∧ st'.mmioLog = st.mmioLog ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 sm.stkNeed ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32,
        (a.toNat < spBase.toNat ∨ spBase.toNat + sm.stkNeed ≤ a.toNat) →
        (match dstOpt with
         | none => True | some (db, dl) => a.toNat < db.toNat ∨ db.toNat + dl ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a)

def avCheckReturn (spOff0 : Nat) (s : AvState) : Bool :=
  s.done && (s.regs.get .sp == .spOff spOff0) &&
  (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s1 == .symCal .s1) &&
  (s.regs.get .s2 == .symCal .s2) && (s.regs.get .s3 == .symCal .s3) &&
  (s.regs.get .s4 == .symCal .s4) && (s.regs.get .s5 == .symCal .s5) &&
  (s.regs.get .s6 == .symCal .s6) && (s.regs.get .s7 == .symCal .s7) &&
  (s.regs.get .s8 == .symCal .s8) && (s.regs.get .s9 == .symCal .s9) &&
  (s.regs.get .s10 == .symCal .s10) && (s.regs.get .s11 == .symCal .s11)

def avCfgOfSummary (sm : AvSummary) : AvCfg :=
  { stkBytes := sm.stkNeed
  , argSize := fun t =>
      if t == 0 then (if sm.a0Mode == 0 then 0 else sm.sz0)
      else if t == 1 then (if sm.a1Mode == 0 then 0 else sm.sz1)
      else if t == 2 then (if sm.a2Mode == 0 then 0 else sm.sz2) else 0
  , argWritable := fun t => if t == 0 then (sm.a0Mode == 3 || sm.a0Mode == 4) else false
  , argAlign4 := fun t =>
      if t == 0 then (sm.a0Mode == 1 || sm.a0Mode == 3)
      else if t == 1 then (sm.a1Mode == 1) else if t == 2 then (sm.a2Mode == 1) else false }

def avArgInit (mode tag : Nat) : AvVal :=
  match mode with | 1 | 2 | 3 | 4 => .argPtr tag 0 | _ => .unk

def avInitOfSummary (sm : AvSummary) : AvState :=
  ⟨sm.entryPc, false,
    avRegsInit sm.stkNeed (avArgInit sm.a0Mode 0) (avArgInit sm.a1Mode 1) (avArgInit sm.a2Mode 2),
    .leaf .unk⟩

end -- @[expose] public section

/-! ## 3. Soundness Proofs for `AvExec` (`avRun_sound` & `av_prove_summary`) -/
public theorem av_reg_toFin_inj {r1 r2 : Reg} (h : r1.toFin.val = r2.toFin.val) : r1 = r2 := by
  have hF : r1.toFin = r2.toFin := Fin.ext h
  cases r1 <;> cases r2 <;> first | rfl | cases hF
public theorem av_reg_toFin_lt (r : Reg) : r.toFin.val < 4 ^ 3 := by
  have := r.toFin.isLt; omega
public theorem av_bv32_add_ofNat {a : BitVec 32} {n : Nat} (h : a.toNat + n < 2 ^ 32) :
    (a + BitVec.ofNat 32 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt h]
private theorem av_sram_top_lt : SRAM_TOP.toNat < 2 ^ 32 := by decide
public theorem av_inSram_lt {b : BitVec 32} {n : Nat} (h : InSramSpan b n) :
    b.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt h.2 av_sram_top_lt
private theorem av_inRom_lt {b : BitVec 32} {n : Nat} (h : InBoot0RomSpan b n) :
    b.toNat + n < 2 ^ 32 := by have := h.2; omega
public theorem av_arg_lt {e : AvEnv} (hE : AvEnvValid e) {tag : Nat}
    (hTag : tag < 4) (hPos : 0 < e.argSize tag) :
    (e.argBase tag).toNat + e.argSize tag < 2 ^ 32 := by
  have hA := (hE.2.2.2.2.2 tag hTag hPos).2
  cases hw : e.argWritable tag with
  | true => rw [hw] at hA; exact av_inSram_lt hA.1
  | false => rw [hw] at hA; rcases hA with hS | hR; exact av_inSram_lt hS; exact av_inRom_lt hR
private theorem av_loadInt_of_bytes_some {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hAt : ∀ i < n, ∃ b : UInt8, dmem.get? (addr + BitVec.ofNat 32 i) = some b) :
    ∃ raw : Int, Mem.loadInt dmem addr n = some raw := by
  have hBytes : ∃ bs : List UInt8, Mem.loadBytes dmem addr n = some bs := by
    rw [LeanQbe.T.mem_loadBytes_def]
    suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
        ∃ bs : List UInt8,
          (l.map (fun i => dmem.get? (addr + BitVec.ofNat 32 i))).mapM id = some bs by
      exact this (List.range n) (fun i hi => List.mem_range.mp hi)
    intro l hl; induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a t ih =>
      obtain ⟨b, hb⟩ := hAt a (hl a (by simp))
      obtain ⟨bs, hbs⟩ := ih (fun i hi => hl i (by simp [hi]))
      refine ⟨b :: bs, ?_⟩
      simp only [List.map_cons, List.mapM_cons, id_eq, hb, hbs, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some]
  obtain ⟨bs, hbs⟩ := hBytes
  exact ⟨Int.ofBytes bs, by rw [LeanQbe.T.mem_loadInt_def, hbs]; rfl⟩
private theorem av_dmem_loadInt_sram {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hSram : SramMapped dmem) (hSpan : InSramSpan addr n) :
    ∃ raw : Int, Mem.loadInt dmem addr n = some raw :=
  av_loadInt_of_bytes_some (fun i hi => by
    have hNw := av_inSram_lt hSpan
    have hAt : (addr + BitVec.ofNat 32 i).toNat = addr.toNat + i := av_bv32_add_ofNat (by omega)
    exact hSram (addr + BitVec.ofNat 32 i) (by have := hSpan.1; omega) (by have := hSpan.2; omega))
private theorem av_dmem_loadInt_rom {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hInv : FiveCoreRealMemInv x dmem) (hSpan : InBoot0RomSpan addr n) :
    ∃ raw : Int, Mem.loadInt dmem addr n = some raw := by
  have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  refine av_loadInt_of_bytes_some (fun i hi => ?_)
  have hAt : (addr + BitVec.ofNat 32 i).toNat = addr.toNat + i :=
    av_bv32_add_ofNat (by have := hSpan.2; omega)
  let off := addr.toNat + i - 0x6000_0000
  have hOff : off < bao1xBoot0Size := by
    have := hSpan.1; have := hSpan.2; dsimp [bao1xBoot0Size]; omega
  have hEqA : BOOT0_START + BitVec.ofNat 32 off = addr + BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq; rw [av_bv32_add_ofNat (by omega), hAt]; have := hSpan.1; omega
  have hLd := hInv.1.2.1 off hOff
  rw [hEqA, LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hLd
  simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
    List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind] at hLd
  cases hg : dmem.get? (addr + BitVec.ofNat 32 i) with
  | none => rw [hg] at hLd; simp at hLd
  | some b => exact ⟨b, rfl⟩
private theorem av_storeInt_get?_out {dmem : Mem 32} {addr a : BitVec 32} {n : Nat} {v : Int}
    (hNw : addr.toNat + n < 2 ^ 32)
    (hOut : a.toNat < addr.toNat ∨ addr.toNat + n ≤ a.toNat) :
    (Mem.storeInt dmem addr n v).get? a = dmem.get? a := by
  rw [LeanQbe.T.mem_storeInt_def]
  exact storeBytes_get?_outside (by rw [Int.toBytes_length]; omega) (fun j hj hEq => by
    rw [Int.toBytes_length] at hj
    have hN := congrArg BitVec.toNat hEq
    rw [av_bv32_add_ofNat (by omega)] at hN; omega)
private theorem av_storeInt_nonSramEq {dmem : Mem 32} {addr : BitVec 32} {n : Nat} {v : Int}
    (hSpan : InSramSpan addr n) :
    NonSramEq dmem (Mem.storeInt dmem addr n v) := by
  intro a hOut
  have h1 := hSpan.1; have h2 := hSpan.2
  exact av_storeInt_get?_out (av_inSram_lt hSpan) (by omega)
private theorem av_storeInt_sramMapped {dmem : Mem 32} {addr : BitVec 32} {n : Nat} {v : Int}
    (hSram : SramMapped dmem) (hSpan : InSramSpan addr n) :
    SramMapped (Mem.storeInt dmem addr n v) := by
  intro a h1 h2
  have hNw := av_inSram_lt hSpan
  rw [LeanQbe.T.mem_storeInt_def]
  by_cases hIn : addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + n
  · have hEq : a = addr + BitVec.ofNat 32 (a.toNat - addr.toNat) := by
      apply BitVec.eq_of_toNat_eq; rw [av_bv32_add_ofNat (by omega)]; omega
    rw [hEq,
      storeBytes_get?_inside (by rw [Int.toBytes_length]; omega)
      (by rw [Int.toBytes_length]; omega)]
    exact ⟨_, rfl⟩
  · rw [storeBytes_get?_outside (by rw [Int.toBytes_length]; omega) (fun j hj hEq => by
      rw [Int.toBytes_length] at hj
      have hN := congrArg BitVec.toNat hEq; rw [av_bv32_add_ofNat (by omega)] at hN; omega)]
    exact hSram a h1 h2
private theorem av_storeInt_loadInt_same {dmem : Mem 32} {addr : BitVec 32} {w : BitVec 32}
    (_hNw : addr.toNat + 4 < 2 ^ 32) :
    Mem.loadInt (Mem.storeInt dmem addr 4 w.toInt) addr 4 = some (w.toNat : Int) := by
  rw [mem_loadInt_storeInt_self (by decide), ofBytes_toBytes]
  congr 1
  have hLt := w.isLt
  have hToInt : w.toInt = if 2 ^ 31 ≤ w.toNat then (w.toNat : Int) - 2 ^ 32 else (w.toNat : Int) :=
    by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hTake : w.toInt.take (8 * 4) = (w.toNat : Int) := by
    unfold Int.take; rw [hToInt]; split <;> omega
  exact hTake
public theorem av_loadInt_of_agree {d1 d2 : Mem 32} {addr : BitVec 32} {n : Nat}
    (hAg : ∀ i < n, d2.get? (addr + BitVec.ofNat 32 i) = d1.get? (addr + BitVec.ofNat 32 i)) :
    Mem.loadInt d2 addr n = Mem.loadInt d1 addr n := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
  rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
  apply List.map_congr_left; intro i hi; exact hAg i (List.mem_range.mp hi)
private theorem avRegs_set_agrees {e : AvEnv} {fr : AvRegs} {rf : RegFile 32}
    (hA : AvRegsAgrees e fr rf) (r : Reg) (av : AvVal) (v : BitVec 32)
    (hv : av.Matches e v) :
    AvRegsAgrees e (fr.set r av) (rf.set r v) := by
  intro r'; unfold AvRegs.get AvRegs.set; dsimp only
  by_cases h0 : r' = .x0
  · subst h0; have hz : (Reg.x0.toFin.val == 0) = true := rfl
    simp only [hz, ↓reduceIte]; exact regFile_get_x0 _
  · have h0b : (r'.toFin.val == 0) = false :=
      beq_false_of_ne (fun h => h0 (av_reg_toFin_inj h))
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hr0 : r = .x0
    · subst hr0; have hrz : (Reg.x0.toFin.val == 0) = true := rfl
      simp only [hrz, ↓reduceIte]; rw [regFile_set_x0]
      have hOld := hA r'; unfold AvRegs.get at hOld; dsimp only at hOld; rw [h0b] at hOld
      simp only [Bool.false_eq_true, ↓reduceIte] at hOld; exact hOld
    · have hrb : (r.toFin.val == 0) = false :=
        beq_false_of_ne (fun h => hr0 (av_reg_toFin_inj h))
      simp only [hrb, Bool.false_eq_true, ↓reduceIte]
      by_cases he : r' = r
      · subst he; rw [Tree4.get_set_same, regFile_get_set_same rf h0]; exact hv
      · rw [Tree4.get_set_ne 3 fr r.toFin.val r'.toFin.val av (av_reg_toFin_lt r)
          (av_reg_toFin_lt r') (fun h => he (av_reg_toFin_inj h).symm),
          regFile_get_set_of_ne rf (Ne.symm he)]
        have hOld := hA r'; unfold AvRegs.get at hOld; dsimp only at hOld; rw [h0b] at hOld
        simp only [Bool.false_eq_true, ↓reduceIte] at hOld; exact hOld
private theorem avStkClearGo_get : ∀ (d lo0 hi0 idx0 : Nat) (t0 : AvStk), idx0 < 4 ^ d →
    (avStkClearGo d lo0 hi0 t0).get d idx0 =
      if lo0 ≤ idx0 ∧ idx0 < hi0 then .unk else t0.get d idx0
  | 0, lo0, hi0, idx0, t0, hlt => by
    have h0 : idx0 = 0 := by simp at hlt; omega
    subst h0; unfold avStkClearGo
    by_cases hc : lo0 = 0 ∧ 0 < hi0
    · have hb : (lo0 == 0 && 0 < hi0) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact hc
      rw [ite_eq_left hb, ite_eq_left (by omega)]; rfl
    · have hb : (lo0 == 0 && 0 < hi0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hb]; decide), ite_eq_right (by omega)]
  | d + 1, lo0, hi0, idx0, t0, hlt => by
    unfold avStkClearGo
    by_cases h1 : hi0 ≤ lo0 ∨ 4 ^ (d + 1) ≤ lo0
    · have hb : (hi0 ≤ lo0 || 4 ^ (d + 1) ≤ lo0) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h1
      rw [ite_eq_left hb, ite_eq_right (by omega)]
    · have hb1 : (hi0 ≤ lo0 || 4 ^ (d + 1) ≤ lo0) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hb1]; decide)]
      by_cases h2 : lo0 = 0 ∧ 4 ^ (d + 1) ≤ hi0
      · have hb2 : (lo0 == 0 && 4 ^ (d + 1) ≤ hi0) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h2
        rw [ite_eq_left hb2, ite_eq_left (by omega)]; rfl
      · have hb2 : (lo0 == 0 && 4 ^ (d + 1) ≤ hi0) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
        rw [ite_eq_right (by rw [hb2]; decide)]
        have hDivLt : idx0 / 4 < 4 ^ d := by rw [Nat.pow_succ] at hlt; omega
        have hMod : idx0 % 4 = 0 ∨ idx0 % 4 = 1 ∨ idx0 % 4 = 2 ∨ idx0 % 4 = 3 := by omega
        have hIff : ∀ r < 4, idx0 % 4 = r →
            ((divCeil4Sub lo0 r ≤ idx0 / 4 ∧ idx0 / 4 < divCeil4Sub hi0 r) ↔
             (lo0 ≤ idx0 ∧ idx0 < hi0)) := fun r hr hm => by
          unfold divCeil4Sub; split <;> split <;> omega
        cases t0 with
        | leaf v =>
          rcases hMod with hm | hm | hm | hm
          all_goals
            simp [Tree4.get, hm]
            rw [avStkClearGo_get d _ _ _ _ hDivLt]
            have hEq := hIff _ (by omega) hm
            by_cases hc : lo0 ≤ idx0 ∧ idx0 < hi0
            · rw [ite_eq_left (hEq.mpr hc), ite_eq_left hc]
            · rw [ite_eq_right (fun h => hc (hEq.mp h)), ite_eq_right hc]; rfl
        | node c0 c1 c2 c3 =>
          rcases hMod with hm | hm | hm | hm
          all_goals
            simp [Tree4.get, hm]
            rw [avStkClearGo_get d _ _ _ _ hDivLt]
            have hEq := hIff _ (by omega) hm
            by_cases hc : lo0 ≤ idx0 ∧ idx0 < hi0
            · rw [ite_eq_left (hEq.mpr hc), ite_eq_left hc]
            · rw [ite_eq_right (fun h => hc (hEq.mp h)), ite_eq_right hc]
public theorem avStkClearRange_get (lo hi idx : Nat) (t : AvStk) (hIdx : idx < 4 ^ 6) :
    (avStkClearRange lo hi t).get 6 idx =
      if lo ≤ idx ∧ idx < hi then .unk else t.get 6 idx := by
  unfold avStkClearRange
  by_cases hEmp : hi ≤ lo
  · rw [ite_eq_left hEmp, ite_eq_right (by omega)]
  · rw [ite_eq_right hEmp]; exact avStkClearGo_get 6 lo hi idx t hIdx
private theorem av_imm_toNat (imm : Int64) :
    (imm.toBitVec.setWidth 32).toNat = (imm.toInt % (2 ^ 32 : Int)).toNat := by
  rw [BitVec.toNat_setWidth]
  have hI : imm.toInt = imm.toBitVec.toInt := rfl
  rw [hI, BitVec.toInt_eq_toNat_cond]
  have hLt := imm.toBitVec.isLt
  split <;> omega
private theorem avAddImm_sound {e : AvEnv} (hE : AvEnvValid e) {av : AvVal} {v : BitVec 32}
    (hm : av.Matches e v) (imm : Int64) :
    (avAddImm (AvCfg.ofEnv e) av imm).Matches e (v + imm.toBitVec.setWidth 32) := by
  unfold avAddImm AvCfg.ofEnv; dsimp only
  cases av with
  | unk | mod4 _ | symRa | symCal _ => trivial
  | lit c => exact congrArg (· + imm.toBitVec.setWidth 32) hm
  | spOff off =>
    dsimp only; rcases hm with ⟨hLe, hV⟩
    by_cases hc : 0 ≤ Int.ofNat off + imm.toInt ∧ Int.ofNat off + imm.toInt ≤ Int.ofNat e.stkBytes
    · have hcb : (0 ≤ Int.ofNat off + imm.toInt &&
          Int.ofNat off + imm.toInt ≤ Int.ofNat e.stkBytes) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc
      rw [ite_eq_left hcb]
      simp only [Int.ofNat_eq_natCast] at hc
      have hStkLt : e.stkBytes ≤ 16384 := hE.2.2.1
      refine ⟨by simp only [Int.ofNat_eq_natCast]; omega, ?_⟩
      rw [hV, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, av_imm_toNat]
      simp only [Int.ofNat_eq_natCast]; omega
    · have hcb : (0 ≤ Int.ofNat off + imm.toInt &&
          Int.ofNat off + imm.toInt ≤ Int.ofNat e.stkBytes) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hcb]; decide)]; trivial
  | argPtr tag off =>
    dsimp only; rcases hm with ⟨hTag, hLe, hV⟩
    have hSzLt : e.argSize tag < 2 ^ 32 := by
      by_cases h0 : e.argSize tag = 0
      · omega
      · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (av_arg_lt hE hTag (by omega))
    rw [ite_eq_left hTag]
    by_cases hc : 0 ≤ Int.ofNat off + imm.toInt ∧
        Int.ofNat off + imm.toInt ≤ Int.ofNat (e.argSize tag)
    · have hcb : (0 ≤ Int.ofNat off + imm.toInt &&
          Int.ofNat off + imm.toInt ≤ Int.ofNat (e.argSize tag)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc
      rw [ite_eq_left hcb]
      simp only [Int.ofNat_eq_natCast] at hc
      refine ⟨hTag, by simp only [Int.ofNat_eq_natCast]; omega, ?_⟩
      rw [hV, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, av_imm_toNat]
      simp only [Int.ofNat_eq_natCast]; omega
    · have hcb : (0 ≤ Int.ofNat off + imm.toInt &&
          Int.ofNat off + imm.toInt ≤ Int.ofNat (e.argSize tag)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hcb]; decide)]; trivial
private theorem avMod4Of_sound {e : AvEnv} (hE : AvEnvValid e) {av : AvVal} {v : BitVec 32}
    {m : Nat} (hm : av.Matches e v) (hM : avMod4Of (AvCfg.ofEnv e) av = some m) :
    v.toNat % 4 = m % 4 := by
  unfold avMod4Of AvCfg.ofEnv at hM; dsimp only at hM
  cases av with
  | unk | symRa | symCal _ => cases hM
  | lit c => have hEq := Option.some.inj hM; subst hEq; rw [hm]; omega
  | mod4 m0 => have hEq := Option.some.inj hM; subst hEq; rw [hm]; omega
  | spOff off =>
    have hEq := Option.some.inj hM; subst hEq
    rcases hm with ⟨hLe, hV⟩
    have hNw := av_inSram_lt hE.2.2.2.1
    rw [hV, av_bv32_add_ofNat (by omega)]; have := hE.1; omega
  | argPtr tag off =>
    dsimp only at hM; split at hM
    · rename_i hCond
      have hEq := Option.some.inj hM; subst hEq
      have hC : (tag < 4 ∧ 0 < e.argSize tag) ∧ e.argAlign4 tag = true := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hCond
      rcases hm with ⟨hTag, hLe, hV⟩
      have hAl := (hE.2.2.2.2.2 tag hTag hC.1.2).1 hC.2
      have hNw := av_arg_lt hE hTag hC.1.2
      rw [hV, av_bv32_add_ofNat (by omega)]; omega
    · cases hM
private theorem avAddVals_sound {e : AvEnv} {av1 av2 : AvVal} {v1 v2 : BitVec 32}
    (h1 : av1.Matches e v1) (h2 : av2.Matches e v2) :
    (avAddVals (AvCfg.ofEnv e) av1 av2).Matches e (v1 + v2) := by
  unfold avAddVals AvCfg.ofEnv; dsimp only
  cases av1 <;> cases av2 <;> try trivial
  · rw [show v1 = _ from h1, show v2 = _ from h2]; rfl
  · dsimp only; split
    · rename_i hc
      rcases h2 with ⟨_, hV2⟩; rw [h1, hV2, BitVec.add_comm, BitVec.add_assoc]
      refine ⟨hc, ?_⟩; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · trivial
  · dsimp only; split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases h2 with ⟨hT, _, hV2⟩; rw [h1, hV2, BitVec.add_comm, BitVec.add_assoc]
      refine ⟨hT, hc.2, ?_⟩; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · trivial
  · dsimp only; split
    · rename_i hc
      rcases h1 with ⟨_, hV1⟩; rw [hV1, h2, BitVec.add_assoc]
      refine ⟨hc, ?_⟩; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · trivial
  · dsimp only; split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases h1 with ⟨hT, _, hV1⟩; rw [hV1, h2, BitVec.add_assoc]
      refine ⟨hT, hc.2, ?_⟩; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · trivial
private theorem avSubVals_sound {e : AvEnv} (hE : AvEnvValid e) {av1 av2 : AvVal}
  {v1 v2 : BitVec 32}
    (h1 : av1.Matches e v1) (h2 : av2.Matches e v2) :
    (avSubVals (AvCfg.ofEnv e) av1 av2).Matches e (v1 - v2) := by
  have hSubZeroMod4 : ∀ (v : BitVec 32) (m : Nat), v.toNat % 4 = m % 4 →
      ((0#32 : BitVec 32) - v).toNat % 4 = (4 - m % 4) % 4 % 4 := by
    intro v m hm; have hLt := v.isLt
    have hSub : ((0#32 : BitVec 32) - v).toNat = (2 ^ 32 - v.toNat) % 2 ^ 32 := by
      rw [BitVec.toNat_sub]; simp
    rw [hSub]; omega
  unfold avSubVals
  cases av1 with
  | lit a =>
    cases av2 with
    | lit b => rw [show v1 = a from h1, show v2 = b from h2]; rfl
    | _ =>
      dsimp only; split
      · rename_i ha0; have ha : a = 0#32 := beq_iff_eq.mp ha0; subst ha
        cases hm : avMod4Of (AvCfg.ofEnv e) _ with
        | none => trivial
        | some m => rw [h1]; exact hSubZeroMod4 v2 m (avMod4Of_sound hE h2 hm)
      · trivial
  | spOff off =>
    cases av2 with
    | lit b =>
      dsimp only; split
      · rename_i hLe
        rcases h1 with ⟨hO, hV1⟩; have hStkLt : e.stkBytes ≤ 16384 := hE.2.2.1
        refine ⟨by omega, ?_⟩; rw [hV1, h2]
        apply BitVec.eq_of_toNat_eq; have := e.spBase.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        omega
      · trivial
    | _ => trivial
  | argPtr tag off =>
    cases av2 with
    | lit b =>
      dsimp only; split
      · rename_i hc; have hc' : tag < 4 ∧ b.toNat ≤ off := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc
        rcases h1 with ⟨hT, hO, hV1⟩
        have hSzLt : e.argSize tag < 2 ^ 32 := by
          by_cases h0 : e.argSize tag = 0
          · omega
          · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (av_arg_lt hE hT (by omega))
        refine ⟨hT, by omega, ?_⟩; rw [hV1, h2]
        apply BitVec.eq_of_toNat_eq; have := (e.argBase tag).isLt
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        omega
      · trivial
    | _ => trivial
  | _ => trivial
private theorem av_or_mod4_nat (a b : Nat) : (a ||| b) % 4 = (a % 4) ||| (b % 4) := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((a ||| b) % 2 ^ 2).testBit i = ((a % 2 ^ 2) ||| (b % 2 ^ 2)).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 2 <;> simp [hi]
private theorem av_or_mod4 (v1 v2 : BitVec 32) :
    (v1 ||| v2).toNat % 4 = (v1.toNat % 4) ||| (v2.toNat % 4) := by
  rw [BitVec.toNat_or]; exact av_or_mod4_nat v1.toNat v2.toNat
private theorem av_or_aligned4_add {a b : BitVec 32} (ha : a.toNat % 4 = 0) (hb : b.toNat < 4) :
    a ||| b = a + b := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, BitVec.toNat_add]
  have hLt := a.isLt; rw [Nat.mod_eq_of_lt (by omega)]
  have hDiv : a.toNat = (a.toNat / 4) <<< 2 := by rw [Nat.shiftLeft_eq]; omega
  rw [hDiv]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 2
  · have h0 : (decide (2 ≤ i) && (a.toNat / 4).testBit (i - 2)) = false := by
      simp [show ¬(2 ≤ i) by omega]
    rw [h0, Bool.false_or]
    match i, hi with
    | 0, _ => simp [Nat.testBit_zero, Nat.shiftLeft_eq]; omega
    | 1, _ =>
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_succ,
          Nat.shiftRight_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq]
      have hEq : (a.toNat / 4 * 4 + b.toNat) / 2 % 2 = b.toNat / 2 % 2 := by omega
      simp [hEq]
  · have hb0 : b.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
    rw [hb0, Bool.or_false, decide_eq_true (by omega), Bool.true_and]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    have hPow : 2 ^ i = 4 * 2 ^ (i - 2) := by
      have hS : i = 2 + (i - 2) := by omega
      conv => lhs; rw [hS]
      rw [Nat.pow_add]
    rw [hPow, ← Nat.div_div_eq_div_mul, show (a.toNat / 4 * 4 + b.toNat) / 4 = a.toNat / 4 by omega]
private theorem avOrVals_sound {e : AvEnv} (hE : AvEnvValid e) {av1 av2 : AvVal} {v1 v2 : BitVec 32}
    (h1 : av1.Matches e v1) (h2 : av2.Matches e v2) :
    (avOrVals (AvCfg.ofEnv e) av1 av2).Matches e (v1 ||| v2) := by
  have hFall : (match avMod4Of (AvCfg.ofEnv e) av1, avMod4Of (AvCfg.ofEnv e) av2 with
      | some m1, some m2 => AvVal.mod4 ((m1 ||| m2) % 4) | _, _ => .unk).Matches e (v1 ||| v2) := by
    cases hm1 : avMod4Of (AvCfg.ofEnv e) av1 with
    | none => trivial
    | some m1 =>
      cases hm2 : avMod4Of (AvCfg.ofEnv e) av2 with
      | none => trivial
      | some m2 =>
        dsimp only [AvVal.Matches]
        rw [av_or_mod4, avMod4Of_sound hE h1 hm1, avMod4Of_sound hE h2 hm2, ← av_or_mod4_nat,
          Nat.mod_mod]
  unfold avOrVals
  cases av1 with
  | lit a =>
    cases av2 with
    | lit b => rw [show v1 = a from h1, show v2 = b from h2]; rfl
    | spOff off =>
      dsimp only [AvCfg.ofEnv]; split
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases h2 with ⟨hO, hV2⟩; have hNw := av_inSram_lt hE.2.2.2.1
        have hAl2 : v2.toNat % 4 = 0 := by
          rw [hV2, av_bv32_add_ofNat (by omega)]; have := hE.1; omega
        rw [BitVec.or_comm, av_or_aligned4_add hAl2 (by rw [show v1 = a from h1]; exact hc.1.2)]
        refine ⟨of_decide_eq_true hc.2, ?_⟩; rw [hV2, show v1 = a from h1,
          BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · trivial
    | _ => exact hFall
  | spOff off =>
    cases av2 with
    | lit b =>
      dsimp only [AvCfg.ofEnv]; split
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases h1 with ⟨hO, hV1⟩; have hNw := av_inSram_lt hE.2.2.2.1
        have hAl1 : v1.toNat % 4 = 0 := by
          rw [hV1, av_bv32_add_ofNat (by omega)]; have := hE.1; omega
        rw [av_or_aligned4_add hAl1 (by rw [show v2 = b from h2]; exact hc.1.2)]
        refine ⟨of_decide_eq_true hc.2, ?_⟩; rw [hV1, show v2 = b from h2,
          BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · trivial
    | _ => exact hFall
  | _ => exact hFall
private theorem avAndImm_sound {e : AvEnv} (hE : AvEnvValid e) {av : AvVal} {v : BitVec 32}
    (hm : av.Matches e v) (imm : Int64) :
    (avAndImm (AvCfg.ofEnv e) av imm).Matches e (v &&& imm.toBitVec.setWidth 32) := by
  have hModCase : ∀ (av0 : AvVal), av0.Matches e v →
      (if (imm.toBitVec.setWidth 32 == 3#32) = true then
         match avMod4Of (AvCfg.ofEnv e) av0 with
         | some m => AvVal.lit (BitVec.ofNat 32 (m % 4))
         | none => .unk
       else if (imm.toBitVec.setWidth 32 == 1#32) = true then
         match avMod4Of (AvCfg.ofEnv e) av0 with
         | some m => AvVal.lit (BitVec.ofNat 32 (m % 2))
         | none => .unk
       else .unk).Matches e (v &&& imm.toBitVec.setWidth 32) := by
    intro av0 hm0
    by_cases h3 : (imm.toBitVec.setWidth 32 == 3#32) = true
    · rw [ite_eq_left h3]; have hIv : imm.toBitVec.setWidth 32 = 3#32 := beq_iff_eq.mp h3
      cases hM : avMod4Of (AvCfg.ofEnv e) av0 with
      | none => trivial
      | some m =>
        dsimp only [AvVal.Matches]; rw [hIv]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        change v.toNat &&& 3 = m % 4 % 2 ^ 32
        rw [Nat.and_two_pow_sub_one_eq_mod v.toNat 2, avMod4Of_sound hE hm0 hM]; omega
    · rw [ite_eq_right h3]
      by_cases h1 : (imm.toBitVec.setWidth 32 == 1#32) = true
      · rw [ite_eq_left h1]; have hIv : imm.toBitVec.setWidth 32 = 1#32 := beq_iff_eq.mp h1
        cases hM : avMod4Of (AvCfg.ofEnv e) av0 with
        | none => trivial
        | some m =>
          dsimp only [AvVal.Matches]; rw [hIv]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          change v.toNat &&& 1 = m % 2 % 2 ^ 32
          rw [Nat.and_one_is_mod]; have := avMod4Of_sound hE hm0 hM; omega
      · rw [ite_eq_right h1]; trivial
  unfold avAndImm; dsimp only
  cases av with
  | lit c => rw [show v = c from hm]; rfl
  | unk | spOff _ | argPtr _ _ | mod4 _ | symRa | symCal _ => exact hModCase _ hm
private theorem avCmpEq_sound {e : AvEnv} (hE : AvEnvValid e) {av1 av2 : AvVal} {v1 v2 : BitVec 32}
    {b : Bool} (h1 : av1.Matches e v1) (h2 : av2.Matches e v2) (hc : avCmpEq av1 av2 = some b) :
    (v1 == v2) = b := by
  unfold avCmpEq at hc
  cases av1 with
  | lit a =>
    cases av2 with
    | lit c => have hEq := Option.some.inj hc; rw [← hEq, show v1 = a from h1, show v2 = c from h2]
    | _ => cases hc
  | spOff o1 =>
    cases av2 with
    | spOff o2 =>
      have hEq := Option.some.inj hc; rw [← hEq]
      rcases h1 with ⟨ho1, hv1⟩; rcases h2 with ⟨ho2, hv2⟩; have hNw := av_inSram_lt hE.2.2.2.1
      rw [hv1, hv2]
      by_cases h : o1 = o2
      · subst h; simp
      · rw [beq_false_of_ne h]; apply beq_false_of_ne; intro hV
        have hN := congrArg BitVec.toNat hV
        rw [av_bv32_add_ofNat (by omega), av_bv32_add_ofNat (by omega)] at hN; omega
    | _ => cases hc
  | argPtr t1 o1 =>
    cases av2 with
    | argPtr t2 o2 =>
      dsimp only at hc; split at hc
      · rename_i ht; have ht' : t1 = t2 := beq_iff_eq.mp ht; subst ht'
        have hEq := Option.some.inj hc; rw [← hEq]
        rcases h1 with ⟨hT, ho1, hv1⟩; rcases h2 with ⟨_, ho2, hv2⟩; rw [hv1, hv2]
        by_cases h0 : e.argSize t1 = 0
        · have ho10 : o1 = 0 := by omega
          have ho20 : o2 = 0 := by omega
          subst ho10; subst ho20; simp
        · have hNw := av_arg_lt hE hT (by omega)
          by_cases h : o1 = o2
          · subst h; simp
          · rw [beq_false_of_ne h]; apply beq_false_of_ne; intro hV
            have hN := congrArg BitVec.toNat hV
            rw [av_bv32_add_ofNat (by omega), av_bv32_add_ofNat (by omega)] at hN; omega
      · cases hc
    | _ => cases hc
  | _ => cases hc
private theorem avCmpUlt_sound {e : AvEnv} (hE : AvEnvValid e) {av1 av2 : AvVal} {v1 v2 : BitVec 32}
    {b : Bool} (h1 : av1.Matches e v1) (h2 : av2.Matches e v2) (hc : avCmpUlt av1 av2 = some b) :
    v1.ult v2 = b := by
  unfold avCmpUlt at hc
  cases av1 with
  | lit a =>
    cases av2 with
    | lit c => have hEq := Option.some.inj hc; rw [← hEq, show v1 = a from h1, show v2 = c from h2]
    | _ => cases hc
  | spOff o1 =>
    cases av2 with
    | spOff o2 =>
      have hEq := Option.some.inj hc; rw [← hEq]
      rcases h1 with ⟨ho1, hv1⟩; rcases h2 with ⟨ho2, hv2⟩; have hNw := av_inSram_lt hE.2.2.2.1
      rw [hv1, hv2, BitVec.ult, av_bv32_add_ofNat (by omega), av_bv32_add_ofNat (by omega)]
      simp only [Nat.add_lt_add_iff_left]
    | _ => cases hc
  | argPtr t1 o1 =>
    cases av2 with
    | argPtr t2 o2 =>
      dsimp only at hc; split at hc
      · rename_i ht; have ht' : t1 = t2 := beq_iff_eq.mp ht; subst ht'
        have hEq := Option.some.inj hc; rw [← hEq]
        rcases h1 with ⟨hT, ho1, hv1⟩; rcases h2 with ⟨_, ho2, hv2⟩; rw [hv1, hv2, BitVec.ult]
        by_cases h0 : e.argSize t1 = 0
        · have ho10 : o1 = 0 := by omega
          have ho20 : o2 = 0 := by omega
          subst ho10; subst ho20; simp
        · have hNw := av_arg_lt hE hT (by omega)
          rw [av_bv32_add_ofNat (by omega), av_bv32_add_ofNat (by omega)]
          simp only [Nat.add_lt_add_iff_left]
      · cases hc
    | _ => cases hc
  | _ => cases hc
private theorem av_step_reg_only {env : MmioEnv 32} {e : AvEnv} {x : BitVec 32}
    {s : AvState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : AvStateMatches e s st) (hNotDone : s.done = false)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (rd : Reg) (v : BitVec 32) (av : AvVal) (hv : av.Matches e v)
    (hEv : ∀ uCause,
      evalEffectsMmio bao1xCfg.priv env
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
          pc64 s.pc⟩ st.tick st.mmioLog
        (execDecoded bao1xCfg
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 s.pc⟩ sz ⟨op⟩ .done) uCause =
        some (⟨{ st.mach.data with
                 regs := st.mach.data.regs.set rd v
                 csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
               pc64 (s.pc + BitVec.ofNat 32 sz)⟩, st.mmioLog)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧
      AvStateMatches e { s with pc := s.pc + BitVec.ofNat 32 sz, regs := s.regs.set rd av } st' :=
        by
  have hPc : st.mach.pc = pc64 s.pc := by have h := hM.1; rw [hNotDone] at h; exact h
  refine ⟨_, boot0Step_of_eval hPc hd hEv, rfl, hInv, nonSramEq_refl _, fun _ _ _ => rfl, ?_,
    avRegs_set_agrees hM.2.1 rd av v hv, hM.2.2⟩
  dsimp only; rw [hNotDone]; rfl
private theorem av_isAligned_of_mod {mw : MemWidth} {a : BitVec 32}
    (hMw : mw = .W8 ∨ mw = .W16 ∨ mw = .W32) (hMod : a.toNat % mw.bytes = 0) :
    isAligned mw a = true := by
  rcases hMw with rfl | rfl | rfl
  · rfl
  · unfold isAligned; dsimp only [MemWidth.bytes] at hMod
    have h0 : a.getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [show a.toNat % 2 = 0 by omega]
    simp only [h0, Bool.not_false]
  · unfold isAligned; dsimp only [MemWidth.bytes] at hMod
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat]; simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat]
    exact hMod
private theorem av_doLoad_sound {env : MmioEnv 32} {e : AvEnv} {x : BitVec 32}
    {s s' : AvState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hE : AvEnvValid e) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : AvStateMatches e s st) (hNotDone : s.done = false)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (rd breg : Reg) (imm : Int64) (mw : MemWidth) (signed : Bool)
    (hMw : mw = .W8 ∨ mw = .W16 ∨ mw = .W32)
    (hOp : op = match mw, signed with
      | .W8, true => .LB rd ⟨breg, .int64 imm⟩ | .W8, false => .LBU rd ⟨breg, .int64 imm⟩
      | .W16, true => .LH rd ⟨breg, .int64 imm⟩ | .W16, false => .LHU rd ⟨breg, .int64 imm⟩
      | _, _ => .LW rd ⟨breg, .int64 imm⟩)
    (hOk : (match avAddImm (AvCfg.ofEnv e) (s.regs.get breg) imm with
      | .spOff off =>
        if off + mw.bytes ≤ e.stkBytes && off % mw.bytes == 0 then
          some { s with pc := s.pc + BitVec.ofNat 32 sz,
                        regs := s.regs.set rd (if mw == .W32 then s.stk.get 6 (off / 4) else .unk) }
        else none
      | .argPtr tag off =>
        if tag < 4 && off + mw.bytes ≤ e.argSize tag &&
           (mw == .W8 || (e.argAlign4 tag && off % mw.bytes == 0)) then
          some { s with pc := s.pc + BitVec.ofNat 32 sz, regs := s.regs.set rd .unk }
        else none
      | .lit a =>
        if 0x6000_0000 ≤ a.toNat && a.toNat + mw.bytes ≤ 0x6000_0000 + 93296 && isAligned mw a then
          some { s with pc := s.pc + BitVec.ofNat 32 sz, regs := s.regs.set rd .unk }
        else none
      | _ => none) = some s') :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧ AvStateMatches e s' st' := by
  let addr := st.mach.data.regs.get breg + imm.toBitVec.setWidth 32
  have hAddrM := avAddImm_sound hE (hM.2.1 breg) imm
  have hStepLoad : ∀ (hAl : isAligned mw addr = true) (raw : Int)
      (hRaw : Mem.loadInt st.mach.data.dmem addr mw.bytes = some raw) (av : AvVal)
      (hAvM : av.Matches e (if signed then (BitVec.ofInt mw.bits raw).signExtend 32
                             else (BitVec.ofInt mw.bits raw).zeroExtend 32)),
      ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧
        AvStateMatches e { s with pc := s.pc + BitVec.ofNat 32 sz, regs := s.regs.set rd av } st' :=
          by
    intro hAl raw hRaw av hAvM
    refine av_step_reg_only hInv hM hNotDone hd rd _ av hAvM ?_
    intro uCause; subst hOp
    have hReq : ∀ (k : Unit → Effects 32) (a b : BitVec 32),
        evalEffectsMmio bao1xCfg.priv env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 s.pc⟩ st.tick st.mmioLog
          (Kraken.require_access Kraken.Effects.require_read_access a b k) uCause =
        evalEffectsMmio bao1xCfg.priv env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 s.pc⟩ st.tick st.mmioLog (k ()) uCause := by
      intro k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
    rcases hMw with rfl | rfl | rfl <;> cases signed
    all_goals
      unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
        MachineData.load
      dsimp only [Config.bits, bao1xCfg, MachineData.setReg, MemWidth.bytes, MemWidth.bits,
        Bool.false_eq_true, ↓reduceIte]
      change evalEffectsMmio bao1xCfg.priv env _ _ _ (if (!isAligned _ addr) =
        true then _ else _) _ = _
      rw [hAl]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hReq, hRaw]
      simp only [evalEffectsMmio, pc64_add_nat, BitVec.setWidth_eq, BitVec.signExtend_eq]; try rfl
  cases hA : avAddImm (AvCfg.ofEnv e) (s.regs.get breg) imm with
  | unk | mod4 _ | symRa | symCal _ => rw [hA] at hOk; cases hOk
  | spOff off =>
    rw [hA] at hOk hAddrM; dsimp only at hOk
    split at hOk
    · rename_i hc; have hEq := Option.some.inj hOk; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hAddrM with ⟨_, hAddrEq⟩; have hNw := av_inSram_lt hE.2.2.2.1
      have hTo : addr.toNat = e.spBase.toNat + off := by
        dsimp only [addr]; rw [hAddrEq, av_bv32_add_ofNat (by omega)]
      have hSpan : InSramSpan addr mw.bytes :=
        ⟨by have := hE.2.2.2.1.1; omega, by have := hE.2.2.2.1.2; omega⟩
      have hAl : isAligned mw addr = true := av_isAligned_of_mod hMw (by
        rw [hTo]; have := hE.1
        rcases hMw with rfl | rfl | rfl <;> dsimp [MemWidth.bytes] at hc ⊢ <;> omega)
      obtain ⟨raw, hRaw⟩ := av_dmem_loadInt_sram hInv.2.1 hSpan
      refine hStepLoad hAl raw hRaw _ ?_
      rcases hMw with rfl | rfl | rfl
      · trivial
      · trivial
      · have hW32T : (MemWidth.W32 == MemWidth.W32) = true := rfl
        rw [ite_eq_left hW32T]
        by_cases hUnk : s.stk.get 6 (off / 4) = .unk
        · rw [hUnk]; trivial
        · have hMod4 : off % 4 = 0 := hc.2
          have hOff4 : 4 * (off / 4) = off := by omega
          have hBound : 4 * (off / 4) + 4 ≤ e.stkBytes := by
            have h1 := hc.1; dsimp only [MemWidth.bytes] at h1; omega
          obtain ⟨w, hLd, hWM⟩ := hM.2.2 (off / 4) hBound hUnk
          rw [hOff4, ← hAddrEq] at hLd
          have hRawEq : raw = (w.toNat : Int) := Option.some.inj (hRaw.symm.trans hLd)
          subst hRawEq
          have hBv : BitVec.ofInt 32 (w.toNat : Int) = w := by
            apply BitVec.eq_of_toNat_eq; simp
          cases signed <;> simp [hBv, hWM, BitVec.signExtend_eq]
    · cases hOk
  | argPtr tag off =>
    rw [hA] at hOk hAddrM; dsimp only at hOk
    split at hOk
    · rename_i hc; have hEq := Option.some.inj hOk; subst hEq
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hAddrM with ⟨hT, _, hAddrEq⟩
      have hPos : 0 < e.argSize tag := by
        rcases hMw with rfl | rfl | rfl <;> dsimp [MemWidth.bytes] at hc <;> omega
      have hNw := av_arg_lt hE hT hPos
      have hTo : addr.toNat = (e.argBase tag).toNat + off := by
        dsimp only [addr]; rw [hAddrEq, av_bv32_add_ofNat (by omega)]
      have hAl : isAligned mw addr = true := by
        rcases hMw with rfl | rfl | rfl
        · rfl
        · rcases hc.2 with h8 | ⟨hA4, hMod⟩
          · cases h8
          · have hBAl := (hE.2.2.2.2.2 tag hT hPos).1 hA4
            exact av_isAligned_of_mod (Or.inr (Or.inl rfl))
              (by rw [hTo]; dsimp [MemWidth.bytes] at hMod ⊢; omega)
        · rcases hc.2 with h8 | ⟨hA4, hMod⟩
          · cases h8
          · have hBAl := (hE.2.2.2.2.2 tag hT hPos).1 hA4
            exact av_isAligned_of_mod (Or.inr (Or.inr rfl))
              (by rw [hTo]; dsimp [MemWidth.bytes] at hMod ⊢; omega)
      have hRd : ∃ raw, Mem.loadInt st.mach.data.dmem addr mw.bytes = some raw := by
        have hArg := (hE.2.2.2.2.2 tag hT hPos).2
        cases hw : e.argWritable tag with
        | true =>
          rw [hw] at hArg
          exact av_dmem_loadInt_sram hInv.2.1 ⟨by have := hArg.1.1; omega,
            by have := hArg.1.2; omega⟩
        | false =>
          rw [hw] at hArg
          rcases hArg with hSr | hRm
          · exact av_dmem_loadInt_sram hInv.2.1 ⟨by have := hSr.1; omega, by have := hSr.2; omega⟩
          · exact av_dmem_loadInt_rom hInv ⟨by have := hRm.1; omega, by have := hRm.2; omega⟩
      obtain ⟨raw, hRaw⟩ := hRd
      exact hStepLoad hAl raw hRaw .unk trivial
    · cases hOk
  | lit a =>
    rw [hA] at hOk hAddrM; simp only at hOk
    split at hOk
    · rename_i hc; have hEq := Option.some.inj hOk; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hAddrEq : addr = a := hAddrM
      obtain ⟨raw, hRaw⟩ := av_dmem_loadInt_rom hInv ⟨hc.1.1, hc.1.2⟩
      rw [← hAddrEq] at hRaw hc; exact hStepLoad hc.2 raw hRaw .unk trivial
    · cases hOk
private theorem av_doStore_sound {env : MmioEnv 32} {e : AvEnv} {x : BitVec 32}
    {s s' : AvState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hE : AvEnvValid e) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : AvStateMatches e s st) (hNotDone : s.done = false)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (rs2 breg : Reg) (imm : Int64) (mw : MemWidth)
    (hMw : mw = .W8 ∨ mw = .W16 ∨ mw = .W32)
    (hOp : op = match mw with
      | .W8 => .SB rs2 ⟨breg, .int64 imm⟩ | .W16 => .SH rs2 ⟨breg, .int64 imm⟩
      | _ => .SW rs2 ⟨breg, .int64 imm⟩)
    (hOk : (match avAddImm (AvCfg.ofEnv e) (s.regs.get breg) imm with
      | .spOff off =>
        if off + mw.bytes ≤ e.stkBytes && off % mw.bytes == 0 then
          some { s with pc := s.pc + BitVec.ofNat 32 sz,
                        stk := s.stk.set 6 (off / 4) (if mw == .W32 then s.regs.get rs2 else .unk) }
        else none
      | .argPtr tag off =>
        if tag < 4 && e.argWritable tag && off + mw.bytes ≤ e.argSize tag &&
           (mw == .W8 || (e.argAlign4 tag && off % mw.bytes == 0)) then
          some { s with pc := s.pc + BitVec.ofNat 32 sz }
        else none
      | _ => none) = some s') :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧ AvStateMatches e s' st' := by
  have hPc : st.mach.pc = pc64 s.pc := by have h := hM.1; rw [hNotDone] at h; exact h
  let addr := st.mach.data.regs.get breg + imm.toBitVec.setWidth 32
  have hAddrM := avAddImm_sound hE (hM.2.1 breg) imm
  let val := st.mach.data.regs.get rs2
  have hStepStore : ∀ (hAl : isAligned mw addr = true) (hSpan : InSramSpan addr mw.bytes),
      Boot0Step env st
        { mach := ⟨{ st.mach.data with
                     dmem :=
                       Mem.storeInt st.mach.data.dmem addr mw.bytes (val.setWidth mw.bits).toInt
                     csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                   pc64 (s.pc + BitVec.ofNat 32 sz)⟩
        , mmioLog := st.mmioLog, tick := st.tick + 1 } := by
    intro hAl hSpan
    obtain ⟨raw, hRaw⟩ := av_dmem_loadInt_sram hInv.2.1 hSpan
    apply boot0Step_of_eval hPc hd; intro uCause; subst hOp
    have hReq : ∀ (k : Unit → Effects 32) (a b : BitVec 32),
        evalEffectsMmio bao1xCfg.priv env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 s.pc⟩ st.tick st.mmioLog
          (Kraken.require_access Kraken.Effects.require_write_access a b k) uCause =
        evalEffectsMmio bao1xCfg.priv env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 s.pc⟩ st.tick st.mmioLog (k ()) uCause := by
      intro k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
    rcases hMw with rfl | rfl | rfl
    all_goals
      unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
        MachineData.store
      dsimp only [Config.bits, bao1xCfg, MemWidth.bytes, MemWidth.bits]
      change evalEffectsMmio bao1xCfg.priv env _ _ _ (if (!isAligned _ addr) =
        true then _ else _) _ = _
      rw [hAl]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hReq, hRaw]; simp only [evalEffectsMmio, pc64_add_nat]; try rfl
  cases hA : avAddImm (AvCfg.ofEnv e) (s.regs.get breg) imm with
  | unk | lit _ | mod4 _ | symRa | symCal _ => rw [hA] at hOk; cases hOk
  | spOff off =>
    rw [hA] at hOk hAddrM; dsimp only at hOk
    split at hOk
    · rename_i hc; have hEq := Option.some.inj hOk; subst hEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hAddrM with ⟨_, hAddrEq⟩; have hNw := av_inSram_lt hE.2.2.2.1
      have hTo : addr.toNat = e.spBase.toNat + off := by
        dsimp only [addr]; rw [hAddrEq, av_bv32_add_ofNat (by omega)]
      have hSpan : InSramSpan addr mw.bytes :=
        ⟨by have := hE.2.2.2.1.1; omega, by have := hE.2.2.2.1.2; omega⟩
      have hAl : isAligned mw addr = true := av_isAligned_of_mod hMw (by
        rw [hTo]; have := hE.1
        rcases hMw with rfl | rfl | rfl <;> dsimp [MemWidth.bytes] at hc ⊢ <;> omega)
      have hNs := av_storeInt_nonSramEq (dmem := st.mach.data.dmem)
        (v := (val.setWidth mw.bits).toInt) hSpan
      have hLay' := sram_storeInt_preserves_layout hInv.1 hSpan (val.setWidth mw.bits).toInt
      have hInv' :=
        nonSramEq_preserves_realMemInv hNs hLay' (av_storeInt_sramMapped hInv.2.1 hSpan) hInv
      refine ⟨_, hStepStore hAl hSpan, rfl, hInv', hNs,
        fun a hOutSp _ => av_storeInt_get?_out (av_inSram_lt hSpan) (by omega),
        by dsimp only; rw [hNotDone]; rfl, hM.2.1, ?_⟩
      intro wIdx hwIdx hNeUnk
      have hWIdxLt : wIdx < 4 ^ 6 := by have := hE.2.2.1; omega
      have hOff4Lt : off / 4 < 4 ^ 6 := by
        have := hE.2.2.1
        rcases hMw with rfl | rfl | rfl <;> dsimp [MemWidth.bytes] at hc <;> omega
      by_cases hSame : wIdx = off / 4
      · subst hSame; rw [Tree4.get_set_same] at hNeUnk ⊢
        rcases hMw with rfl | rfl | rfl
        · exact absurd rfl hNeUnk
        · exact absurd rfl hNeUnk
        · dsimp only [beq_self_eq_true, ↓reduceIte]
          have hOff4 : 4 * (off / 4) = off := by dsimp [MemWidth.bytes] at hc; omega
          refine ⟨val, ?_, hM.2.1 rs2⟩
          rw [hOff4, ← hAddrEq]; exact av_storeInt_loadInt_same (av_inSram_lt hSpan)
      · rw [Tree4.get_set_ne 6 s.stk (off / 4) wIdx _ hOff4Lt hWIdxLt (Ne.symm hSame)] at hNeUnk ⊢
        obtain ⟨w, hLd, hWM⟩ := hM.2.2 wIdx hwIdx hNeUnk
        refine ⟨w, ?_, hWM⟩
        rw [av_loadInt_of_agree (d1 := st.mach.data.dmem) (fun i hi => by
          apply av_storeInt_get?_out (av_inSram_lt hSpan)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, av_bv32_add_ofNat (by omega)]
          rcases hMw with rfl | rfl | rfl <;> dsimp [MemWidth.bytes] at hc ⊢ <;> omega)]
        exact hLd
    · cases hOk
  | argPtr tag off =>
    rw [hA] at hOk hAddrM; dsimp only at hOk
    split at hOk
    · rename_i hc; have hEq := Option.some.inj hOk; subst hEq
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hAddrM with ⟨hT, _, hAddrEq⟩
      have hPos : 0 < e.argSize tag := by
        rcases hMw with rfl | rfl | rfl <;> dsimp [MemWidth.bytes] at hc <;> omega
      have hArg := hE.2.2.2.2.2 tag hT hPos
      have hWr : e.argWritable tag = true := hc.1.1.2
      have hArgW := hArg.2; rw [hWr] at hArgW
      have hNw := av_inSram_lt hArgW.1
      have hTo : addr.toNat = (e.argBase tag).toNat + off := by
        dsimp only [addr]; rw [hAddrEq, av_bv32_add_ofNat (by omega)]
      have hSpan : InSramSpan addr mw.bytes :=
        ⟨by have := hArgW.1.1; omega, by have := hArgW.1.2; omega⟩
      have hAl : isAligned mw addr = true := by
        rcases hMw with rfl | rfl | rfl
        · rfl
        · rcases hc.2 with h8 | ⟨hA4, hMod⟩
          · cases h8
          · have hBAl := hArg.1 hA4
            exact av_isAligned_of_mod (Or.inr (Or.inl rfl))
              (by rw [hTo]; dsimp [MemWidth.bytes] at hMod ⊢; omega)
        · rcases hc.2 with h8 | ⟨hA4, hMod⟩
          · cases h8
          · have hBAl := hArg.1 hA4
            exact av_isAligned_of_mod (Or.inr (Or.inr rfl))
              (by rw [hTo]; dsimp [MemWidth.bytes] at hMod ⊢; omega)
      have hNs := av_storeInt_nonSramEq (dmem := st.mach.data.dmem)
        (v := (val.setWidth mw.bits).toInt) hSpan
      have hLay' := sram_storeInt_preserves_layout hInv.1 hSpan (val.setWidth mw.bits).toInt
      have hInv' :=
        nonSramEq_preserves_realMemInv hNs hLay' (av_storeInt_sramMapped hInv.2.1 hSpan) hInv
      refine ⟨_, hStepStore hAl hSpan, rfl, hInv', hNs,
        fun a _ hOutArg => av_storeInt_get?_out (av_inSram_lt hSpan) (by
          have hOut := hOutArg tag hT hWr hPos; omega),
        by dsimp only; rw [hNotDone]; rfl, hM.2.1, ?_⟩
      intro wIdx hwIdx hNeUnk
      obtain ⟨w, hLd, hWM⟩ := hM.2.2 wIdx hwIdx hNeUnk
      refine ⟨w, ?_, hWM⟩
      have hSpNw := av_inSram_lt hE.2.2.2.1
      rw [av_loadInt_of_agree (d1 := st.mach.data.dmem) (fun i hi => by
        apply av_storeInt_get?_out (av_inSram_lt hSpan)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, av_bv32_add_ofNat (by omega)]
        rcases hArgW.2 with hD | hD <;> omega)]
      exact hLd
    · cases hOk
private theorem av_litUn_matches {e : AvEnv} (f : BitVec 32 →
  BitVec 32) {av : AvVal} {v : BitVec 32}
    (hm : av.Matches e v) : (avLitUn f av).Matches e (f v) := by
  cases av with | lit a => exact congrArg f hm | _ => trivial
private theorem av_litBin_matches {e : AvEnv} (f : BitVec 32 → BitVec 32 → BitVec 32)
    {av1 av2 : AvVal} {v1 v2 : BitVec 32} (h1 : av1.Matches e v1) (h2 : av2.Matches e v2) :
    (avLitBin f av1 av2).Matches e (f v1 v2) := by
  cases av1 with
  | lit a =>
    cases av2 with
    | lit b => rw [show v1 = a from h1, show v2 = b from h2]; rfl
    | _ => trivial
  | _ => trivial
public theorem avExecOp_sound {env : MmioEnv 32} {e : AvEnv} {x : BitVec 32}
    {s s' : AvState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hE : AvEnvValid e) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : AvStateMatches e s st) (hNotDone : s.done = false)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (hEx : avExecOp (AvCfg.ofEnv e) sz op s = some s') :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧ AvStateMatches e s' st' := by
  have hPc : st.mach.pc = pc64 s.pc := by have h := hM.1; rw [hNotDone] at h; exact h
  have hBr : ∀ (cond : Bool) (imm : Int64)
      (hDst : (let dst := if cond then s.pc + imm.toBitVec.setWidth 32 else s.pc +
        BitVec.ofNat 32 sz
               if dst.toNat % 2 == 0 then some { s with pc := dst } else none) = some s')
      (hEv : (if cond then s.pc + imm.toBitVec.setWidth 32 else s.pc +
        BitVec.ofNat 32 sz).toNat % 2 = 0 →
        ∀ uCause,
        evalEffectsMmio bao1xCfg.priv env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 s.pc⟩ st.tick st.mmioLog
          (execDecoded bao1xCfg
            ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
              pc64 s.pc⟩ sz ⟨op⟩ .done) uCause =
          some (⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (if cond then s.pc + imm.toBitVec.setWidth 32 else s.pc +
                   BitVec.ofNat 32 sz)⟩,
                st.mmioLog)),
      ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧ AvStateMatches e s' st' := by
    intro cond imm hDst hEv; dsimp only at hDst
    let dst := if cond then s.pc + imm.toBitVec.setWidth 32 else s.pc + BitVec.ofNat 32 sz
    by_cases hAl : (dst.toNat % 2 == 0) = true
    · change (if (dst.toNat % 2 == 0) = true then some { s with pc := dst } else none) =
        some s' at hDst
      rw [ite_eq_left hAl] at hDst; have hEq := Option.some.inj hDst; subst hEq
      refine ⟨_, boot0Step_of_eval hPc hd (hEv (beq_iff_eq.mp hAl)), rfl, hInv, nonSramEq_refl _,
        fun _ _ _ => rfl, by dsimp only; rw [hNotDone]; rfl, hM.2.1, hM.2.2⟩
    · change (if (dst.toNat % 2 == 0) = true then some { s with pc := dst } else none) =
        some s' at hDst
      rw [ite_eq_right hAl] at hDst; cases hDst
  unfold avExecOp at hEx
  cases op with
  | ADDI rd r1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
      refine av_step_reg_only hInv hM hNotDone hd rd _ _ (avAddImm_sound hE (hM.2.1 r1) imm) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hEx
  | SLTI rd r1 imm | SLTIU rd r1 imm | XORI rd r1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
      refine av_step_reg_only hInv hM hNotDone hd rd _ _ (av_litUn_matches _ (hM.2.1 r1)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hEx
  | ORI rd r1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
      refine av_step_reg_only hInv hM hNotDone hd rd _ _
        (avOrVals_sound hE (hM.2.1 r1) (rfl : (AvVal.lit _).Matches e _)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hEx
  | ANDI rd r1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
      refine av_step_reg_only hInv hM hNotDone hd rd _ _ (avAndImm_sound hE (hM.2.1 r1) imm) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hEx
  | SLLI rd r1 sh | SRLI rd r1 sh | SRAI rd r1 sh =>
    dsimp only at hEx; split at hEx
    · rename_i hSh; have hEq := Option.some.inj hEx; subst hEq
      refine av_step_reg_only hInv hM hNotDone hd rd _ _ (av_litUn_matches _ (hM.2.1 r1)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, Xlen.bits,
        bao1xCfg]
      rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [pc64_add_nat]; try rfl
    · cases hEx
  | ADD rd r1 r2 =>
    dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
    refine av_step_reg_only hInv hM hNotDone hd rd _ _ (avAddVals_sound (hM.2.1 r1) (hM.2.1 r2)) ?_
    intro uCause; unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]; rw [pc64_add_nat]
  | SUB rd r1 r2 =>
    dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
    refine av_step_reg_only hInv hM hNotDone hd rd _ _
      (avSubVals_sound hE (hM.2.1 r1) (hM.2.1 r2)) ?_
    intro uCause; unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]; rw [pc64_add_nat]
  | OR rd r1 r2 =>
    dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
    refine av_step_reg_only hInv hM hNotDone hd rd _ _
      (avOrVals_sound hE (hM.2.1 r1) (hM.2.1 r2)) ?_
    intro uCause; unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]; rw [pc64_add_nat]
  | MUL rd r1 r2 | MULHU rd r1 r2 | SLL rd r1 r2 | SLT rd r1 r2 | SLTU rd r1 r2
  | XOR rd r1 r2 | SRL rd r1 r2 | SRA rd r1 r2 | AND rd r1 r2 =>
    dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
    refine av_step_reg_only hInv hM hNotDone hd rd _ _
      (av_litBin_matches _ (hM.2.1 r1) (hM.2.1 r2)) ?_
    intro uCause; unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, Xlen.bits,
      Config.hasM, Config.rv32imacM, bao1xCfg]
    simp only [pc64_add_nat]; try rfl
  | LUI rd imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
      refine av_step_reg_only hInv hM hNotDone hd rd _ _ rfl ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
      rw [BitVec.signExtend_eq, pc64_add_nat]
    | _ => cases hEx
  | AUIPC rd imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx; have hEq := Option.some.inj hEx; subst hEq
      refine av_step_reg_only hInv hM hNotDone hd rd _ _ rfl ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
      rw [pc64_add_nat, pc32_pc64, BitVec.signExtend_eq]
    | _ => cases hEx
  | JAL rd imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx; split at hEx
      · rename_i hAl; have hEq := Option.some.inj hEx; subst hEq
        refine ⟨_, boot0Step_jal hPc hd rfl (beq_iff_eq.mp hAl), rfl, hInv, nonSramEq_refl _,
          fun _ _ _ => rfl, by dsimp only; rw [hNotDone]; rfl,
          avRegs_set_agrees hM.2.1 rd _ _ rfl, hM.2.2⟩
      · cases hEx
    | _ => cases hEx
  | JALR rd rs1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx; have hM1 := hM.2.1 rs1
      cases h1 : s.regs.get rs1 with
      | lit base =>
        rw [h1] at hEx hM1; dsimp only at hEx; split at hEx
        · rename_i hAl; have hEq := Option.some.inj hEx; subst hEq
          obtain ⟨st', hSt, hPc', hD', hR', _, hL', _⟩ :=
            boot0Step_jalr_ex (env := env) (st := st) hPc hd
              (tgt := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32)
              (by rw [hM1]) (beq_iff_eq.mp hAl)
          exact ⟨st', hSt, hL', hD'.symm ▸ hInv, hD'.symm ▸ nonSramEq_refl _,
            fun _ _ _ => by rw [hD'], by dsimp only; rw [hNotDone]; exact hPc',
            hR'.symm ▸ avRegs_set_agrees hM.2.1 rd _ _ rfl, hD'.symm ▸ hM.2.2⟩
        · cases hEx
      | symRa =>
        rw [h1] at hEx hM1; dsimp only at hEx; split at hEx
        · rename_i hc; have hEq := Option.some.inj hEx; subst hEq
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hRd0 : rd = .x0 := by have h := hc.1; cases rd <;> first | rfl | cases h
          have hImm0 : imm = 0 := hc.2
          subst hRd0; subst hImm0
          have hRaEven : (e.ra &&& ~~~1#32) = e.ra := by
            have hEv := hE.2.2.2.2.1
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
            have hMask : (~~~(1#32 : BitVec 32)).toNat = 0xFFFF_FFFE := by decide
            rw [hMask]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
            by_cases hi : i = 0
            · subst hi; simp [Nat.testBit_zero]; omega
            · by_cases hi32 : i < 32
              · have ht : ∀ j : Fin 32, j.val ≠ 0 → (0xFFFF_FFFE : Nat).testBit j.val = true := by
                  decide
                rw [ht ⟨i, hi32⟩ hi, Bool.and_true]
              · have hl : e.ra.toNat.testBit i = false := Nat.testBit_lt_two_pow
                  (Nat.lt_of_lt_of_le e.ra.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
                rw [hl, Bool.false_and]
          obtain ⟨st', hSt, hPc', hD', hR', _, hL', _⟩ :=
            boot0Step_jalr_ex (env := env) (st := st) hPc hd (tgt := e.ra)
              (by
                rw [hM1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
                hRaEven])
              hE.2.2.2.2.1
          exact ⟨st', hSt, hL', hD'.symm ▸ hInv, hD'.symm ▸ nonSramEq_refl _,
            fun _ _ _ => by rw [hD'], by dsimp only; exact hPc',
            by rw [hR', regFile_set_x0]; exact hM.2.1, hD'.symm ▸ hM.2.2⟩
        · cases hEx
      | _ => rw [h1] at hEx; cases hEx
    | _ => cases hEx
  | BEQ r1 r2 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx
      cases hc : avCmpEq (s.regs.get r1) (s.regs.get r2) with
      | none => rw [hc] at hEx; cases hEx
      | some b =>
        rw [hc] at hEx; have hEqB := avCmpEq_sound hE (hM.2.1 r1) (hM.2.1 r2) hc
        refine hBr b imm hEx (fun hAl uCause => by
          unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.ialign, Config.rv32imacM,
            Xlen.bits, bao1xCfg]
          rw [hEqB]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat]; rfl
          · simp only [↓reduceIte] at hAl ⊢
            rw [pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte, pc64]; rfl)
    | _ => cases hEx
  | BNE r1 r2 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx
      cases hc : avCmpEq (s.regs.get r1) (s.regs.get r2) with
      | none => rw [hc] at hEx; cases hEx
      | some b =>
        rw [hc] at hEx
        have hEqB := avCmpEq_sound hE (hM.2.1 r1) (hM.2.1 r2) hc
        have hNe : (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) = !b := by
          simp [bne, hEqB]
        refine hBr (!b) imm hEx (fun hAl uCause => by
          unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.ialign, Config.rv32imacM,
            Xlen.bits, bao1xCfg]
          rw [hNe]
          cases b
          · simp only [Bool.not_false, ↓reduceIte] at hAl ⊢
            rw [pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte, pc64]; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pc64_add_nat]; rfl)
    | _ => cases hEx
  | BLTU r1 r2 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx
      cases hc : avCmpUlt (s.regs.get r1) (s.regs.get r2) with
      | none => rw [hc] at hEx; cases hEx
      | some b =>
        rw [hc] at hEx; have hUlt := avCmpUlt_sound hE (hM.2.1 r1) (hM.2.1 r2) hc
        refine hBr b imm hEx (fun hAl uCause => by
          unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.ialign, Config.rv32imacM,
            Xlen.bits, bao1xCfg]
          rw [hUlt]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat]; rfl
          · simp only [↓reduceIte] at hAl ⊢
            rw [pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte, pc64]; rfl)
    | _ => cases hEx
  | BGEU r1 r2 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx
      cases hc : avCmpUlt (s.regs.get r1) (s.regs.get r2) with
      | none => rw [hc] at hEx; cases hEx
      | some b =>
        rw [hc] at hEx
        have hUlt := avCmpUlt_sound hE (hM.2.1 r1) (hM.2.1 r2) hc
        refine hBr (!b) imm hEx (fun hAl uCause => by
          unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.ialign, Config.rv32imacM,
            Xlen.bits, bao1xCfg]
          rw [hUlt]
          cases b
          · simp only [Bool.not_false, ↓reduceIte] at hAl ⊢
            rw [pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte, pc64]; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pc64_add_nat]; rfl)
    | _ => cases hEx
  | BLT r1 r2 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx
      cases hc : avCmpSlt (s.regs.get r1) (s.regs.get r2) with
      | none => rw [hc] at hEx; cases hEx
      | some b =>
        rw [hc] at hEx
        have hSlt : (st.mach.data.regs.get r1).slt (st.mach.data.regs.get r2) = b := by
          unfold avCmpSlt at hc; have hm1 := hM.2.1 r1; have hm2 := hM.2.1 r2
          cases h1 : s.regs.get r1 with
          | lit a1 =>
            cases h2 : s.regs.get r2 with
            | lit a2 =>
              rw [h1, h2] at hc; rw [h1] at hm1; rw [h2] at hm2
              have hEq := Option.some.inj hc; rw [← hEq, hm1, hm2]
            | _ => rw [h1, h2] at hc; cases hc
          | _ => rw [h1] at hc; cases hc
        refine hBr b imm hEx (fun hAl uCause => by
          unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.ialign, Config.rv32imacM,
            Xlen.bits, bao1xCfg]
          rw [hSlt]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat]; rfl
          · simp only [↓reduceIte] at hAl ⊢
            rw [pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte, pc64]; rfl)
    | _ => cases hEx
  | BGE r1 r2 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hEx
      cases hc : avCmpSlt (s.regs.get r1) (s.regs.get r2) with
      | none => rw [hc] at hEx; cases hEx
      | some b =>
        rw [hc] at hEx
        have hSlt : (st.mach.data.regs.get r1).slt (st.mach.data.regs.get r2) = b := by
          unfold avCmpSlt at hc; have hm1 := hM.2.1 r1; have hm2 := hM.2.1 r2
          cases h1 : s.regs.get r1 with
          | lit a1 =>
            cases h2 : s.regs.get r2 with
            | lit a2 =>
              rw [h1, h2] at hc; rw [h1] at hm1; rw [h2] at hm2
              have hEq := Option.some.inj hc; rw [← hEq, hm1, hm2]
            | _ => rw [h1, h2] at hc; cases hc
          | _ => rw [h1] at hc; cases hc
        refine hBr (!b) imm hEx (fun hAl uCause => by
          unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.ialign, Config.rv32imacM,
            Xlen.bits, bao1xCfg]
          rw [hSlt]
          cases b
          · simp only [Bool.not_false, ↓reduceIte] at hAl ⊢
            rw [pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte, pc64]; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pc64_add_nat]; rfl)
    | _ => cases hEx
  | LB rd src =>
    rcases src with ⟨b, off⟩
    cases off with
    | int64 imm =>
      exact av_doLoad_sound hE hInv hM hNotDone hd rd b imm .W8 true (Or.inl rfl) rfl hEx
    | _ => cases hEx
  | LBU rd src =>
    rcases src with ⟨b, off⟩
    cases off with
    | int64 imm =>
      exact av_doLoad_sound hE hInv hM hNotDone hd rd b imm .W8 false (Or.inl rfl) rfl hEx
    | _ => cases hEx
  | LH rd src =>
    rcases src with ⟨b, off⟩
    cases off with
    | int64 imm =>
      exact av_doLoad_sound hE hInv hM hNotDone hd rd b imm .W16 true
        (Or.inr (Or.inl rfl)) rfl hEx
    | _ => cases hEx
  | LHU rd src =>
    rcases src with ⟨b, off⟩
    cases off with
    | int64 imm =>
      exact av_doLoad_sound hE hInv hM hNotDone hd rd b imm .W16 false
        (Or.inr (Or.inl rfl)) rfl hEx
    | _ => cases hEx
  | LW rd src =>
    rcases src with ⟨b, off⟩
    cases off with
    | int64 imm =>
      exact av_doLoad_sound hE hInv hM hNotDone hd rd b imm .W32 false
        (Or.inr (Or.inr rfl)) rfl hEx
    | _ => cases hEx
  | SB rs2 dst =>
    rcases dst with ⟨b, off⟩
    cases off with
    | int64 imm =>
      exact av_doStore_sound hE hInv hM hNotDone hd rs2 b imm .W8 (Or.inl rfl) rfl hEx
    | _ => cases hEx
  | SH rs2 dst =>
    rcases dst with ⟨b, off⟩
    cases off with
    | int64 imm =>
      exact av_doStore_sound hE hInv hM hNotDone hd rs2 b imm .W16
        (Or.inr (Or.inl rfl)) rfl hEx
    | _ => cases hEx
  | SW rs2 dst =>
    rcases dst with ⟨b, off⟩
    cases off with
    | int64 imm =>
      exact av_doStore_sound hE hInv hM hNotDone hd rs2 b imm .W32
        (Or.inr (Or.inr rfl)) rfl hEx
    | _ => cases hEx
  | _ => cases hEx

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

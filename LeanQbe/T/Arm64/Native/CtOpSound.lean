module

public import LeanQbe.T.Arm64.Native.CtEnv
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 Instruction-Level Constant-Time Transfer & Soundness (`Arm64.Native.CtOpSound`)

Per-instruction constant-time transfer function (`ctCheckOp` / `ctCheckInstr`) and lockstep
soundness theorem (`ctCheckOp_sound` / `ctCheckInstr_sound`) across all `94` constructors of
`Kraken.AArch64.Operation` (`<= std3`, factored over opcode-class combinators).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Kraken
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Operand & Pointer-Preserving Transfer Helpers -/

/-- Exact 64-bit signed immediate delta for `ADD_e`/`SUB_e` (`.S0` or `.S12`). -/
@[expose] public def immDelta (i : ImmExpr) : Option Int64 :=
  match i.imm, i.shift with
  | .int64 d, .S0 => some d
  | .int64 d, .S12 => some (Int64.ofBitVec (BitVec.ofInt 64 (d.toInt <<< 12)))
  | _, _ => none

@[expose] public def extOrImmTaint (env : CtEnv) : ExtOrImmReg → Taint
  | .imm _ => .pub
  | .ext e => (env.readRegOrZr e.reg.reg).toPubOrSec

@[expose] public def shiftRegTaint (env : CtEnv) {w : RegWidth} (s : ShiftRegExpr w) : Taint :=
  (env.readRegOrZr s.reg).toPubOrSec

@[expose] public def addDeltaTaint (t : Taint) (delta : Int64) (isSub : Bool) : Taint :=
  if delta == 0 then t
  else match t with
    | .spRel off => .spRel (if isSub then off - delta else off + delta)
    | .scrPtr idx off => .scrPtr idx (if isSub then off - delta else off + delta)
    | _ => t.toPubOrSec

/-- Specialized `ADD_e` / `SUB_e` handler preserving `spRel`, `scrPtr`, and `#0` moves (`MOV`). -/
@[expose] public def ctCheckAddSubE (env : CtEnv) (isSub : Bool) :
    {w : RegWidth} → RegOrSp w → RegOrSp w → ExtOrImmReg → InstrStepResult
  | .W64, dst, src1, .imm ie =>
    match immDelta ie with
    | some delta => .fall (env.writeRegOrSp dst (addDeltaTaint (env.readRegOrSp src1) delta isSub))
    | none => .fall (env.writeRegOrSp dst (env.readRegOrSp src1).toPubOrSec)
  | _, dst, src1, src2 =>
    .fall (env.writeRegOrSp dst (Taint.joinVal (env.readRegOrSp src1) (extOrImmTaint env src2)))

/-- Specialized `ORR_s` handler recognizing `MOV Xd, Xm` (`ORR Xd, XZR, Xm, LSL #0`). -/
@[expose] public def ctCheckOrrS (env : CtEnv) :
    {w : RegWidth} → RegOrZr w → RegOrZr w → ShiftRegExpr w → InstrStepResult
  | .W64, dst, src1, src2 =>
    if decide (src1 = .low .XZR .W64) && src2.amount == 0 && src2.shift == .LSL then
      .fall (env.writeRegOrZr dst (env.readRegOrZr src2.reg))
    else if decide (src2.reg = .low .XZR .W64) && src2.amount == 0 && src2.shift == .LSL then
      .fall (env.writeRegOrZr dst (env.readRegOrZr src1))
    else
      .fall (env.writeRegOrZr dst (Taint.joinVal (env.readRegOrZr src1) (shiftRegTaint env src2)))
  | .W32, dst, src1, src2 =>
    .fall (env.writeRegOrZr dst (Taint.joinVal (env.readRegOrZr src1) (shiftRegTaint env src2)))

@[expose] public def loadSlotTaint (env : CtEnv) (w : RegWidth) (addrT : Taint) : Taint :=
  match w, addrT with
  | .W64, .spRel off => env.lookupSlot off
  | _, _ => .sec

@[expose] public def isZeroShiftSelf {w : RegWidth} (src1 : RegOrZr w)
    (src2 : ShiftRegExpr w) : Bool :=
  decide (src1 = src2.reg) && (src2.amount == 0) && (src2.shift == .LSL)

/-- Single-instruction constant-time transfer function across all `94` AArch64 `Operation`s. -/
@[expose] public def ctCheckOp (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv)
    {w : RegWidth} (op : Operation w) : Option InstrStepResult :=
  match op with
  | .SDIV .. | .UDIV .. | .BLR .. | .BR .. | .NEON .. => none
  | .LDR dst (.lit (.addr _)) | .LDRSW dst (.lit (.addr _)) =>
    let _ := dst; none
  | .LDR dst (.lit (.pool _)) | .LDRSW dst (.lit (.pool _)) =>
    some (.fall (env.writeRegOrZr dst .pub))
  | .LDR dst (.addr a) => do
    let (addrT, envWb) ← checkAddr env a
    some (.fall (envWb.writeRegOrZr dst (loadSlotTaint env w addrT)))
  | .LDRB dst a | .LDRSB dst a | .LDRH dst a | .LDRSH dst a | .LDRSW dst (.addr a) => do
    let (_, envWb) ← checkAddr env a
    some (.fall (envWb.writeRegOrZr dst .sec))
  | .LDUR dst a => do
    let addrT ← checkUnscaledAddr env a
    some (.fall (env.writeRegOrZr dst (loadSlotTaint env w addrT)))
  | .LDURB dst a | .LDURSB dst a | .LDURH dst a | .LDURSH dst a | .LDURSW dst a => do
    let _ ← checkUnscaledAddr env a
    some (.fall (env.writeRegOrZr dst .sec))
  | .LDP dst1 dst2 a => do
    let (addrT, envWb) ← checkAddr env a
    let (t1, t2) := match w, addrT with
      | .W64, .spRel off => (env.lookupSlot off, env.lookupSlot (off + 8))
      | _, _ => (.sec, .sec)
    some (.fall ((envWb.writeRegOrZr dst1 t1).writeRegOrZr dst2 t2))
  | .LDPSW dst1 dst2 a => do
    let (_, envWb) ← checkAddr env a
    some (.fall ((envWb.writeRegOrZr dst1 .sec).writeRegOrZr dst2 .sec))
  | .STR src dst => do
    let (addrT, envWb) ← checkAddr env dst
    some (.fall (← checkStoreAt scrSizes frameBound envWb w addrT (env.readRegOrZr src)))
  | .STRB _ dst => do
    let (addrT, envWb) ← checkAddr env dst
    some (.fall (← checkStoreAt scrSizes frameBound envWb .W8 addrT .sec))
  | .STRH _ dst => do
    let (addrT, envWb) ← checkAddr env dst
    some (.fall (← checkStoreAt scrSizes frameBound envWb .W16 addrT .sec))
  | .STUR src dst => do
    let addrT ← checkUnscaledAddr env dst
    some (.fall (← checkStoreAt scrSizes frameBound env w addrT (env.readRegOrZr src)))
  | .STURB _ dst => do
    let addrT ← checkUnscaledAddr env dst
    some (.fall (← checkStoreAt scrSizes frameBound env .W8 addrT .sec))
  | .STURH _ dst => do
    let addrT ← checkUnscaledAddr env dst
    some (.fall (← checkStoreAt scrSizes frameBound env .W16 addrT .sec))
  | .STP src1 src2 dst => do
    let (addrT, envWb) ← checkAddr env dst
    let env1 ← checkStoreAt scrSizes frameBound envWb w addrT (env.readRegOrZr src1)
    let env2 ← checkStoreAt scrSizes frameBound env1 w
      (offsetTaint addrT (Int64.ofNat w.bytes)) (env.readRegOrZr src2)
    some (.fall env2)
  | .ADD_e dst src1 src2 => some (ctCheckAddSubE env false dst src1 src2)
  | .SUB_e dst src1 src2 => some (ctCheckAddSubE env true dst src1 src2)
  | .ADDS_e dst src1 src2 | .SUBS_e dst src1 src2 =>
    let j := Taint.joinVal (env.readRegOrSp src1) (extOrImmTaint env src2)
    some (.fall ({ env with flags := j }.writeRegOrZr dst j))
  | .ADD_s dst src1 src2 | .AND_s dst src1 src2 | .ORN_s dst src1 src2
  | .EON_s dst src1 src2 | .BIC_s dst src1 src2 =>
    let j := Taint.joinVal (env.readRegOrZr src1) (shiftRegTaint env src2)
    some (.fall (env.writeRegOrZr dst j))
  | .SUB_s dst src1 src2 | .EOR_s dst src1 src2 =>
    let j := if isZeroShiftSelf src1 src2 then .pub
      else Taint.joinVal (env.readRegOrZr src1) (shiftRegTaint env src2)
    some (.fall (env.writeRegOrZr dst j))
  | .ADDS_s dst src1 src2 | .ANDS_s dst src1 src2 | .BICS_s dst src1 src2 =>
    let j := Taint.joinVal (env.readRegOrZr src1) (shiftRegTaint env src2)
    some (.fall ({ env with flags := j }.writeRegOrZr dst j))
  | .SUBS_s dst src1 src2 =>
    let j := if isZeroShiftSelf src1 src2 then .pub
      else Taint.joinVal (env.readRegOrZr src1) (shiftRegTaint env src2)
    some (.fall ({ env with flags := j }.writeRegOrZr dst j))
  | .ORR_s dst src1 src2 => some (ctCheckOrrS env dst src1 src2)
  | .AND_i dst src1 _ | .ORR_i dst src1 _ | .EOR_i dst src1 _ =>
    some (.fall (env.writeRegOrSp dst (env.readRegOrZr src1).toPubOrSec))
  | .ANDS_i dst src1 _ =>
    let j := (env.readRegOrZr src1).toPubOrSec
    some (.fall ({ env with flags := j }.writeRegOrZr dst j))
  | .ADC dst src1 src2 | .SBC dst src1 src2 =>
    let j := Taint.joinVal (Taint.joinVal (env.readRegOrZr src1) (env.readRegOrZr src2)) env.flags
    some (.fall (env.writeRegOrZr dst j))
  | .ADCS dst src1 src2 | .SBCS dst src1 src2 =>
    let j := Taint.joinVal (Taint.joinVal (env.readRegOrZr src1) (env.readRegOrZr src2)) env.flags
    some (.fall ({ env with flags := j }.writeRegOrZr dst j))
  | .MADD dst s1 s2 s3 | .MSUB dst s1 s2 s3 =>
    let j := Taint.joinVal (Taint.joinVal (env.readRegOrZr s1) (env.readRegOrZr s2))
      (env.readRegOrZr s3)
    some (.fall (env.writeRegOrZr dst j))
  | .SMADDL dst s1 s2 s3 | .UMADDL dst s1 s2 s3 | .SMSUBL dst s1 s2 s3 | .UMSUBL dst s1 s2 s3 =>
    let j := Taint.joinVal (Taint.joinVal (env.readRegOrZr s1) (env.readRegOrZr s2))
      (env.readRegOrZr s3)
    some (.fall (env.writeRegOrZr dst j))
  | .SMULH dst s1 s2 | .UMULH dst s1 s2 | .EXTR dst s1 s2 _
  | .LSLV dst s1 s2 | .LSRV dst s1 s2 | .ASRV dst s1 s2 | .RORV dst s1 s2 =>
    let j := Taint.joinVal (env.readRegOrZr s1) (env.readRegOrZr s2)
    some (.fall (env.writeRegOrZr dst j))
  | .BFM dst src _ _ =>
    let j := Taint.joinVal (env.readRegOrZr dst) (env.readRegOrZr src)
    some (.fall (env.writeRegOrZr dst j))
  | .SBFM dst src _ _ | .UBFM dst src _ _ | .CLZ dst src | .CLS dst src
  | .RBIT dst src | .REV dst src | .REV16 dst src | .REV32 dst src =>
    some (.fall (env.writeRegOrZr dst (env.readRegOrZr src).toPubOrSec))
  | .MOVK dst _ _ => some (.fall (env.writeRegOrZr dst (env.readRegOrZr dst).toPubOrSec))
  | .MOVZ dst _ _ | .MOVN dst _ _ | .ADR dst _ | .ADRP dst _ =>
    some (.fall (env.writeRegOrZr dst .pub))
  | .CSEL dst s1 s2 _ =>
    let j := if env.flags.isPub then Taint.join (env.readRegOrZr s1) (env.readRegOrZr s2) else .sec
    some (.fall (env.writeRegOrZr dst j))
  | .CSINC dst s1 s2 _ | .CSINV dst s1 s2 _ | .CSNEG dst s1 s2 _ =>
    let j := if env.flags.isPub then Taint.joinVal (env.readRegOrZr s1) (env.readRegOrZr s2)
      else .sec
    some (.fall (env.writeRegOrZr dst j))
  | .CCMP_reg s1 s2 _ _ | .CCMN_reg s1 s2 _ _ =>
    let j := Taint.joinVal (Taint.joinVal (env.readRegOrZr s1) (env.readRegOrZr s2)) env.flags
    some (.fall { env with flags := j })
  | .CCMP_imm s1 _ _ _ | .CCMN_imm s1 _ _ _ =>
    some (.fall { env with flags := Taint.joinVal (env.readRegOrZr s1) env.flags })
  | .B target => do some (.jump (← branchTargetLabel target) env)
  | .B_cond _ target => do
    if env.flags.isPub then some (.branch (← branchTargetLabel target) env env) else none
  | .CBZ reg target | .CBNZ reg target | .TBZ reg _ target | .TBNZ reg _ target => do
    if (env.readRegOrZr reg).isPub then some (.branch (← branchTargetLabel target) env env)
    else none
  | .BL target => do
    let callee ← branchTargetLabel target
    match env.sp with
    | .spRel spOff =>
      if decide (-(frameBound : Int) ≤ spOff.toInt ∧ spOff.toInt ≤ 0) then
        some (.call callee spOff env)
      else none
    | _ => none
  | .RET target =>
    if env.sp == .spRel 0 && env.readRegOrZr target == .retAddr then some (.ret env) else none
  | .NOP => some (.fall env)
  | .PRFM _ a => do let _ ← checkAddr env a; some (.fall env)

/-- Single-instruction constant-time checker for AArch64 `Instr`. -/
@[expose] public def ctCheckInstr (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv)
    (ins : _root_.Instr) : Option InstrStepResult :=
  ctCheckOp scrSizes frameBound env ins.operation

/-! ## 2. Class Combinators & Per-Group Soundness Helpers -/

section OpSound
variable [Labels] {spTop sp₀ : BitVec 64} {depthOff : Int}
  {scrBufs : List (BitVec 64 × List UInt8)} {curRa : Int64} {frameBound : Nat}
  {env : CtEnv} {d₁ d₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}

private theorem immDelta_interp {ie : ImmExpr} {delta : Int64}
    (h : immDelta ie = some delta) (regs : Reg64s) (p : Std.Rco Int64) :
    (@ExtOrImmReg.interp _ .W64 (.imm ie) regs p) = delta.toBitVec := by
  unfold immDelta at h
  cases hi : ie.imm <;> cases hs : ie.shift <;> rw [hi, hs] at h <;>
    simp only [Option.some.injEq, reduceCtorEq] at h
  · subst h; simp [ExtOrImmReg.interp, hi, hs, ConstExpr.interp!]
  · subst h; simp [ExtOrImmReg.interp, hi, hs, ConstExpr.interp!]

private theorem extOrImm_eq_of_isPub {w : RegWidth} (src2 : ExtOrImmReg)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hp : (extOrImmTaint env src2).isPub = true) (p : Std.Rco Int64) :
    (@ExtOrImmReg.interp _ w src2 d₁.regs p) = (@ExtOrImmReg.interp _ w src2 d₂.regs p) := by
  cases src2 with
  | imm _ => rfl
  | ext e =>
    have hr64 := readRegOrZr_isPub_base (toPubOrSec_pub_iff.mp hp)
    have heq := (ctLowEq_readZr64 hlow e.reg.reg.base).eq_of_isPub hr64
    simp [ExtOrImmReg.interp, ExtRegExpr.interp, heq]

omit [Labels] in
private theorem shiftReg_eq_of_isPub {w : RegWidth} (src2 : ShiftRegExpr w)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hp : (shiftRegTaint env src2).isPub = true) (p : Std.Rco Int64) :
    src2.interp d₁.regs p = src2.interp d₂.regs p := by
  have heq := (ctLowEq_readRegOrZr hlow src2.reg).eq_of_isPub (toPubOrSec_pub_iff.mp hp)
  simp [ShiftRegExpr.interp, heq]

omit [Labels] in
private theorem zeroShiftSelf_eval {w : RegWidth} {s1 : RegOrZr w} {s2 : ShiftRegExpr w}
    (hz : isZeroShiftSelf s1 s2 = true) (regs : Reg64s) (p : Std.Rco Int64) :
    s2.interp regs p = regs.getRegOrZr s1 := by
  unfold isZeroShiftSelf at hz
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hz
  obtain ⟨⟨rfl, haeq⟩, hs⟩ := hz
  have hseq : s2.shift = .LSL := by cases h : s2.shift <;> rw [h] at hs <;> first | rfl | cases hs
  simp [ShiftRegExpr.interp, haeq, hseq]

private theorem ctCheckAddSubE_sound {w : RegWidth} {dst src1 : RegOrSp w} {src2 : ExtOrImmReg}
    (isSub : Bool)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (p : Std.Rco Int64) :
    let op := fun (a b : w.type) => if isSub then a - b else a + b
    let res := ctCheckAddSubE env isSub dst src1 src2
    arm64EffectsTrace tr₁ st₁'
      (d₁.setRegOrSp dst (op (d₁.regs.getRegOrSp src1) (src2.interp d₁.regs p))
        (fun d => .done ⟨d, p.upper⟩)) →
    arm64EffectsTrace tr₂ st₂'
      (d₂.setRegOrSp dst (op (d₂.regs.getRegOrSp src1) (src2.interp d₂.regs p))
        (fun d => .done ⟨d, p.upper⟩)) →
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  intro op res htr₁ htr₂
  have hgen : ∀ (s2 : ExtOrImmReg),
      arm64EffectsTrace tr₁ st₁'
        (d₁.setRegOrSp dst (op (d₁.regs.getRegOrSp src1) (s2.interp d₁.regs p))
          (fun d => .done ⟨d, p.upper⟩)) →
      arm64EffectsTrace tr₂ st₂'
        (d₂.setRegOrSp dst (op (d₂.regs.getRegOrSp src1) (s2.interp d₂.regs p))
          (fun d => .done ⟨d, p.upper⟩)) →
      tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
        (.fall (env.writeRegOrSp dst
          (Taint.joinVal (env.readRegOrSp src1) (extOrImmTaint env s2)))) := by
    intro s2 h1 h2
    refine step_done_fall (ctLowEq_writeRegOrSp hlow dst
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨hp1, hp2⟩ := joinVal_pub_iff.mp hp
        dsimp only [op]
        rw [(ctLowEq_readRegOrSp hlow src1).eq_of_isPub hp1, extOrImm_eq_of_isPub s2 hlow hp2 p]))
      (by rw [slots_writeRegOrSp]; exact hslotsIn) (CallerStackPres.refl _ _ _ _) h1 h2
  cases w with
  | W32 => exact hgen src2 htr₁ htr₂
  | W64 =>
    cases src2 with
    | ext _ => exact hgen _ htr₁ htr₂
    | imm ie =>
      dsimp only [res, ctCheckAddSubE]
      cases hid : immDelta ie with
      | none =>
        refine step_done_fall (ctLowEq_writeRegOrSp hlow dst
          (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec _) fun hp => by
            dsimp only [op, ExtOrImmReg.interp]
            rw [(ctLowEq_readRegOrSp hlow src1).eq_of_isPub (toPubOrSec_pub_iff.mp hp)]))
          (by rw [slots_writeRegOrSp]; exact hslotsIn) (CallerStackPres.refl _ _ _ _) htr₁ htr₂
      | some delta =>
        have hdel1 := immDelta_interp hid d₁.regs p
        have hdel2 := immDelta_interp hid d₂.regs p
        have hv1 : TaintVal sp₀ (scrBufs.map Prod.fst) curRa (env.readRegOrSp src1)
            (d₁.regs.getRegOrSp src1) (d₂.regs.getRegOrSp src1) := ctLowEq_readRegOrSp hlow src1
        refine step_done_fall (ctLowEq_writeRegOrSp hlow dst ?_)
          (by rw [slots_writeRegOrSp]; exact hslotsIn) (CallerStackPres.refl _ _ _ _) htr₁ htr₂
        dsimp only [TaintValW, op]; rw [hdel1, hdel2]
        unfold addDeltaTaint
        by_cases hd0 : (delta == 0) = true
        · simp only [hd0, ↓reduceIte]
          have hde := beq_iff_eq.mp hd0; subst hde
          cases isSub <;> simpa [Int64.toBitVec_zero] using hv1
        · simp only [hd0, Bool.false_eq_true, ↓reduceIte]
          cases ht : env.readRegOrSp src1 with
          | spRel off =>
            rw [ht] at hv1
            cases isSub
            · simp [TaintVal, hv1.1, hv1.2, BitVec.add_assoc]
            · simp [TaintVal, hv1.1, hv1.2, bv64_add_sub_assoc]
          | scrPtr idx off =>
            rw [ht] at hv1; simp only [TaintVal] at hv1 ⊢
            cases hsb : (scrBufs.map Prod.fst)[idx]? with
            | none => rw [hsb] at hv1; exact hv1.elim
            | some base =>
              rw [hsb] at hv1; dsimp only at hv1 ⊢
              cases isSub
              · simp [hv1.1, hv1.2, BitVec.add_assoc]
              · simp [hv1.1, hv1.2, bv64_add_sub_assoc]
          | pub | retAddr =>
            rw [ht] at hv1; simp [Taint.toPubOrSec, TaintVal, hv1.eq_of_isPub rfl]
          | sec => trivial

private theorem arm64_addr_load_sec_sound {w : RegWidth} {mw : MemWidth} {dst : RegOrZr w}
    {a : AddrExpr} {res : InstrStepResult}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : (do let (_, envWb) ← checkAddr env a; some (.fall (envWb.writeRegOrZr dst .sec))) =
      some res)
    (ext : mw.type → w.type) (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      (a.interpLoad (w := mw) d₁ p
        fun v s => s.setRegOrZr dst (ext v) (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      (a.interpLoad (w := mw) d₂ p
        fun v s => s.setRegOrZr dst (ext v) (fun d => .done ⟨d, p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
  obtain ⟨⟨_, envWb⟩, ha, rfl⟩ := hchk
  obtain ⟨_, haddrEq, hlowWb, hsinWb, hdm1, hdm2⟩ := checkAddr_sound hlow hslotsIn ha p
  have hk1 := addrExpr_checkSPAlignment_trace htr₁
  have hk2 := addrExpr_checkSPAlignment_trace htr₂
  dsimp only at hk1 hk2; rw [← haddrEq] at hk2
  obtain ⟨_, _, i1, i2, rfl, rfl, _, _, hd1, hd2⟩ := load_trace_lockstep hk1 hk2
  have hv : TaintValW sp₀ (scrBufs.map Prod.fst) curRa .sec
      (ext (.ofInt _ i1)) (ext (.ofInt _ i2)) := by
    cases w <;> simp [TaintValW, TaintVal, Taint.isPub]
  obtain ⟨heq, hpost⟩ :=
    step_done_fall (spTop := spTop) (depthOff := depthOff) (env := env) (d₁ := d₁) (d₂ := d₂)
      (ctLowEq_writeRegOrZr hlowWb dst hv) (by rw [slots_writeRegOrZr]; exact hsinWb)
      (by rw [← hdm1, ← hdm2]; exact CallerStackPres.refl _ _ _ _) hd1 hd2
  exact ⟨by rw [heq], hpost⟩

private theorem arm64_unscaled_load_sec_sound {w : RegWidth} {mw : MemWidth} {dst : RegOrZr w}
    {a : UnscaledAddrExpr} {res : InstrStepResult}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : (do let _ ← checkUnscaledAddr env a; some (.fall (env.writeRegOrZr dst .sec))) =
      some res)
    (ext : mw.type → w.type) (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁' (a.interpLoad (w := mw) d₁ p fun v s =>
      s.setRegOrZr dst (ext v) (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂' (a.interpLoad (w := mw) d₂ p fun v s =>
      s.setRegOrZr dst (ext v) (fun d => .done ⟨d, p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
  obtain ⟨_, ha, rfl⟩ := hchk
  obtain ⟨_, haddrEq⟩ := checkUnscaledAddr_sound hlow ha p
  have hk1 := unscaledAddrExpr_checkSPAlignment_trace htr₁
  have hk2 := unscaledAddrExpr_checkSPAlignment_trace htr₂
  dsimp only at hk1 hk2; rw [← haddrEq] at hk2
  obtain ⟨_, _, i1, i2, rfl, rfl, _, _, hd1, hd2⟩ := load_trace_lockstep hk1 hk2
  have hv : TaintValW sp₀ (scrBufs.map Prod.fst) curRa .sec
      (ext (.ofInt _ i1)) (ext (.ofInt _ i2)) := by
    cases w <;> simp [TaintValW, TaintVal, Taint.isPub]
  obtain ⟨heq, hpost⟩ :=
    step_done_fall (spTop := spTop) (depthOff := depthOff) (env := env) (d₁ := d₁) (d₂ := d₂)
      (ctLowEq_writeRegOrZr hlow dst hv) (by rw [slots_writeRegOrZr]; exact hslotsIn)
      (CallerStackPres.refl _ _ _ _) hd1 hd2
  exact ⟨by rw [heq], hpost⟩

private theorem arm64_addr_store_sound {mw : MemWidth} {dst : AddrExpr} {valT : Taint}
    {v₁ v₂ : mw.type} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hv64 : mw = .W64 →
      TaintVal sp₀ (scrBufs.map Prod.fst) curRa valT (v₁.setWidth 64) (v₂.setWidth 64))
    (hchk : (do
      let (addrT, envWb) ← checkAddr env dst
      some (.fall (← checkStoreAt (scrBufs.map (fun b => b.2.length)) frameBound envWb
        mw addrT valT))) = some res)
    (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      (dst.interpStore (w := mw) d₁ p v₁ (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      (dst.interpStore (w := mw) d₂ p v₂ (fun d => .done ⟨d, p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
  obtain ⟨⟨addrT, envWb⟩, ha, env', hst, rfl⟩ := hchk
  obtain ⟨haddrTv, haddrEq, hlowWb, hsinWb, hdm1, hdm2⟩ := checkAddr_sound hlow hslotsIn ha p
  have hk1 := addrExpr_checkSPAlignment_trace htr₁
  have hk2 := addrExpr_checkSPAlignment_trace htr₂
  dsimp only at hk1 hk2; rw [← haddrEq] at hk2 haddrTv
  obtain ⟨_, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
    checkStoreAt_sound hspEq hdepth hdisjScr hsinWb hlowWb haddrTv hv64 hst hk1 hk2
  rw [hdm1, hdm2] at hpres
  obtain ⟨heq, hpost⟩ :=
    step_done_fall (spTop := spTop) (depthOff := depthOff) (env := env) (d₁ := d₁) (d₂ := d₂)
      hlow' hsin' hpres hd1 hd2
  exact ⟨by rw [heq], hpost⟩

private theorem arm64_unscaled_store_sound {mw : MemWidth} {dst : UnscaledAddrExpr}
    {valT : Taint} {v₁ v₂ : mw.type} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hv64 : mw = .W64 →
      TaintVal sp₀ (scrBufs.map Prod.fst) curRa valT (v₁.setWidth 64) (v₂.setWidth 64))
    (hchk : (do
      let addrT ← checkUnscaledAddr env dst
      some (.fall (← checkStoreAt (scrBufs.map (fun b => b.2.length)) frameBound env
        mw addrT valT))) = some res)
    (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      (dst.interpStore (w := mw) d₁ p v₁ (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      (dst.interpStore (w := mw) d₂ p v₂ (fun d => .done ⟨d, p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
  obtain ⟨addrT, ha, env', hst, rfl⟩ := hchk
  obtain ⟨haddrTv, haddrEq⟩ := checkUnscaledAddr_sound hlow ha p
  have hk1 := unscaledAddrExpr_checkSPAlignment_trace htr₁
  have hk2 := unscaledAddrExpr_checkSPAlignment_trace htr₂
  dsimp only at hk1 hk2; rw [← haddrEq] at hk2 haddrTv
  obtain ⟨_, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
    checkStoreAt_sound hspEq hdepth hdisjScr hslotsIn hlow haddrTv hv64 hst hk1 hk2
  obtain ⟨heq, hpost⟩ :=
    step_done_fall (spTop := spTop) (depthOff := depthOff) (env := env) (d₁ := d₁) (d₂ := d₂)
      hlow' hsin' hpres hd1 hd2
  exact ⟨by rw [heq], hpost⟩

omit [Labels] in
private theorem slotVal_of_loadInt
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (w : RegWidth) (addrT : Taint) {addr : BitVec 64} {i₁ i₂ : Int}
    (haddr : TaintVal sp₀ (scrBufs.map Prod.fst) curRa addrT addr addr)
    (hl1 : Mem.loadInt d₁.dmem addr (w : MemWidth).bytes = some i₁)
    (hl2 : Mem.loadInt d₂.dmem addr (w : MemWidth).bytes = some i₂) :
    TaintValW sp₀ (scrBufs.map Prod.fst) curRa (loadSlotTaint env w addrT)
      (BitVec.ofInt w.bits i₁) (BitVec.ofInt w.bits i₂) := by
  unfold loadSlotTaint
  cases w with
  | W32 => intro hp; cases hp
  | W64 =>
    cases addrT with
    | spRel off =>
      dsimp only [TaintValW]
      cases hlu : env.lookupSlot off with
      | sec => trivial
      | _ =>
        obtain ⟨j1, j2, hj1, hj2, htv⟩ := hlow.2.2.2.2 off (by simp [hlu, Taint.isPub])
        rw [haddr.1] at hl1 hl2; rw [hl1] at hj1; cases hj1; rw [hl2] at hj2; cases hj2
        simpa [hlu] using htv
    | _ => trivial

private theorem arm64_branch_bool_sound {condOk : Bool} {target : ConstExpr}
    {res : InstrStepResult}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : (do
      if condOk then some (.branch (← branchTargetLabel target) env env) else none) = some res)
    {b₁ b₂ : Bool} (hbeq : condOk = true → b₁ = b₂) (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      (if b₁ then .done ⟨d₁, target.evalBranchTarget p⟩ else .done ⟨d₁, p.upper⟩))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      (if b₂ then .done ⟨d₂, target.evalBranchTarget p⟩ else .done ⟨d₂, p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  cases hc : condOk with
  | false => simp [hc] at hchk
  | true =>
    rw [hc] at hchk
    simp only [↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨lbl, hlbl, rfl⟩ := hchk
    rw [← hbeq hc] at htr₂
    rw [branchTargetLabel_eval hlbl] at htr₁ htr₂
    cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte, arm64EffectsTrace] at htr₁ htr₂
      rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inr ⟨rfl, rfl, hlow, hslotsIn⟩, CallerStackPres.refl _ _ _ _⟩
    · simp only [↓reduceIte, arm64EffectsTrace] at htr₁ htr₂
      rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inl ⟨rfl, rfl, hlow, hslotsIn⟩, CallerStackPres.refl _ _ _ _⟩

private theorem ctCheckLdp_sound {w : RegWidth} {dst1 dst2 : RegOrZr w} {a : AddrExpr}
    {res : InstrStepResult}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env (.LDP dst1 dst2 a) =
      some res)
    (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      ((Operation.LDP dst1 dst2 a).interp p d₁ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      ((Operation.LDP dst1 dst2 a).interp p d₂ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  dsimp only [Operation.interp] at htr₁ htr₂
  simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
  obtain ⟨⟨addrT, envWb⟩, ha, rfl⟩ := hchk
  obtain ⟨haddrTv, haddrEq, hlowWb, hsinWb, hdm1, hdm2⟩ := checkAddr_sound hlow hslotsIn ha p
  have hk1 := addrExpr_checkSPAlignment_trace htr₁
  have hk2 := addrExpr_checkSPAlignment_trace htr₂
  rw [← haddrEq] at hk2 haddrTv
  obtain ⟨_, _, i1, i2, rfl, rfl, hl1, hl2, hk1', hk2'⟩ := load_trace_lockstep hk1 hk2
  obtain ⟨_, _, j1, j2, rfl, rfl, hl1', hl2', hd1, hd2⟩ := load_trace_lockstep hk1' hk2'
  rw [hdm1] at hl1 hl1'; rw [hdm2] at hl2 hl2'
  have hv1 := slotVal_of_loadInt hlow w addrT haddrTv hl1 hl2
  have hv1' : TaintValW sp₀ (scrBufs.map Prod.fst) curRa
      (match w, addrT with
        | .W64, .spRel off => (env.lookupSlot off, env.lookupSlot (off + 8))
        | _, _ => (.sec, .sec)).1
      (BitVec.ofInt w.bits i1) (BitVec.ofInt w.bits i2) := by
    cases w <;> cases addrT <;> simpa [loadSlotTaint] using hv1
  have hv2' : TaintValW sp₀ (scrBufs.map Prod.fst) curRa
      (match w, addrT with
        | .W64, .spRel off => (env.lookupSlot off, env.lookupSlot (off + 8))
        | _, _ => (.sec, .sec)).2
      (BitVec.ofInt w.bits j1) (BitVec.ofInt w.bits j2) := by
    cases w with
    | W32 => intro hp; cases hp
    | W64 =>
      cases addrT with
      | spRel off =>
        have haddr2 : TaintVal sp₀ (scrBufs.map Prod.fst) curRa (.spRel (off + 8))
            ((a.eval d₁ p).1 + RegWidth.W64.bytesv) ((a.eval d₁ p).1 + RegWidth.W64.bytesv) := by
          simp only [TaintVal, haddrTv.1, BitVec.add_assoc, and_self]; rfl
        simpa [loadSlotTaint] using slotVal_of_loadInt hlow .W64 (.spRel (off + 8)) haddr2 hl1' hl2'
      | _ => trivial
  obtain ⟨heq, hpost⟩ :=
    step_done_fall (spTop := spTop) (depthOff := depthOff) (env := env) (d₁ := d₁) (d₂ := d₂)
      (ctLowEq_writeRegOrZr (ctLowEq_writeRegOrZr hlowWb dst1 hv1') dst2 hv2')
      (by rw [slots_writeRegOrZr, slots_writeRegOrZr]; exact hsinWb)
      (by rw [← hdm1, ← hdm2]; exact CallerStackPres.refl _ _ _ _) hd1 hd2
  exact ⟨by rw [heq], hpost⟩

private theorem ctCheckStp_sound {w : RegWidth} {src1 src2 : RegOrZr w} {dst : AddrExpr}
    {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env (.STP src1 src2 dst) =
      some res)
    (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      ((Operation.STP src1 src2 dst).interp p d₁ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      ((Operation.STP src1 src2 dst).interp p d₂ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  dsimp only [Operation.interp] at htr₁ htr₂
  simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
  obtain ⟨⟨addrT, envWb⟩, ha, env1, hst1, env2, hst2, rfl⟩ := hchk
  obtain ⟨haddrTv, haddrEq, hlowWb, hsinWb, hdm1, hdm2⟩ := checkAddr_sound hlow hslotsIn ha p
  have hatPub : addrT.isPub = true := by
    unfold checkStoreAt at hst1; cases addrT <;> first | rfl | cases hst1
  have hk1 := addrExpr_checkSPAlignment_trace htr₁
  have hk2 := addrExpr_checkSPAlignment_trace htr₂
  rw [← haddrEq] at hk2 haddrTv
  have hsw64 : ∀ x : BitVec 64, x.setWidth 64 = x := fun _ => BitVec.eq_of_toNat_eq (by simp)
  have hv1 : (w : MemWidth) = .W64 → TaintVal sp₀ (scrBufs.map Prod.fst) curRa
      (env.readRegOrZr src1) ((d₁.regs.getRegOrZr src1).setWidth 64)
      ((d₂.regs.getRegOrZr src1).setWidth 64) := fun hw => by
    cases w with
    | W32 => cases hw
    | W64 => simpa [TaintValW, hsw64] using ctLowEq_readRegOrZr hlow src1
  have hv2 : (w : MemWidth) = .W64 → TaintVal sp₀ (scrBufs.map Prod.fst) curRa
      (env.readRegOrZr src2) ((d₁.regs.getRegOrZr src2).setWidth 64)
      ((d₂.regs.getRegOrZr src2).setWidth 64) := fun hw => by
    cases w with
    | W32 => cases hw
    | W64 => simpa [TaintValW, hsw64] using ctLowEq_readRegOrZr hlow src2
  obtain ⟨_, _, _, _, rfl, rfl, hlow1, hsin1, hpres1, hk1', hk2'⟩ :=
    checkStoreAt_sound (w := w) hspEq hdepth hdisjScr hsinWb hlowWb haddrTv hv1 hst1 hk1 hk2
  have haddr2Eq : (dst.eval d₁ p).1 + w.bytesv =
      BitVec.ofInt 64 ((dst.eval d₁ p).1.signed + (Int64.ofNat w.bytes).toInt) := by
    cases w <;> simp [BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_toInt, RegWidth.bytes]
  have haddr2Tv : TaintVal sp₀ (scrBufs.map Prod.fst) curRa
      (offsetTaint addrT (Int64.ofNat w.bytes))
      ((dst.eval d₁ p).1 + w.bytesv) ((dst.eval d₁ p).1 + w.bytesv) := by
    rw [haddr2Eq]; exact (offsetTaint_sound (Int64.ofNat w.bytes) haddrTv hatPub).1
  obtain ⟨_, _, _, _, rfl, rfl, hlow2, hsin2, hpres2, hd1, hd2⟩ :=
    checkStoreAt_sound (w := w) hspEq hdepth hdisjScr hsin1 hlow1 haddr2Tv hv2 hst2 hk1' hk2'
  rw [hdm1, hdm2] at hpres1
  obtain ⟨heq, hpost⟩ :=
    step_done_fall (spTop := spTop) (depthOff := depthOff) (env := env) (d₁ := d₁) (d₂ := d₂)
      hlow2 hsin2 (callerStackPres_trans hpres1 hpres2) hd1 hd2
  exact ⟨by rw [heq], hpost⟩

private theorem ctCheckOrrS_sound {w : RegWidth} {dst src1 : RegOrZr w} {src2 : ShiftRegExpr w}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂) (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      ((Operation.ORR_s dst src1 src2).interp p d₁ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      ((Operation.ORR_s dst src1 src2).interp p d₂ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (ctCheckOrrS env dst src1 src2) := by
  dsimp only [Operation.interp] at htr₁ htr₂
  have hgen : ∀ (s1 : RegOrZr w) (s2 : ShiftRegExpr w),
      arm64EffectsTrace tr₁ st₁'
        (d₁.setRegOrZr dst (d₁.regs.getRegOrZr s1 ||| s2.interp d₁.regs p)
          (fun d => .done ⟨d, p.upper⟩)) →
      arm64EffectsTrace tr₂ st₂'
        (d₂.setRegOrZr dst (d₂.regs.getRegOrZr s1 ||| s2.interp d₂.regs p)
          (fun d => .done ⟨d, p.upper⟩)) →
      tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
        (.fall (env.writeRegOrZr dst
          (Taint.joinVal (env.readRegOrZr s1) (shiftRegTaint env s2)))) := fun s1 s2 h1 h2 =>
    arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨hp1, hp2⟩ := joinVal_pub_iff.mp hp
        rw [(ctLowEq_readRegOrZr hlow s1).eq_of_isPub hp1, shiftReg_eq_of_isPub s2 hlow hp2 p])
      ⟨rfl, rfl⟩ p h1 h2
  have hxzr0 : ∀ regs : Reg64s, regs.getRegOrZr (.low .XZR .W64) = 0#64 := fun _ =>
    BitVec.eq_of_toNat_eq
      (by simp [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.take])
  cases w with
  | W32 => exact hgen src1 src2 htr₁ htr₂
  | W64 =>
    dsimp only [ctCheckOrrS]
    by_cases hc1 : (decide (src1 = .low .XZR .W64) && src2.amount == 0 && src2.shift == .LSL) = true
    · simp only [hc1, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc1
      obtain ⟨⟨rfl, ha⟩, hs⟩ := hc1
      have hsh : src2.shift = .LSL := by
        cases h : src2.shift <;> rw [h] at hs <;> first | rfl | cases hs
      have hor : ∀ regs : Reg64s,
          regs.getRegOrZr (.low .XZR .W64) ||| src2.interp regs p =
            regs.getRegOrZr src2.reg := fun regs => by
        simp [hxzr0, ShiftRegExpr.interp, ha, hsh]
      rw [hor d₁.regs] at htr₁; rw [hor d₂.regs] at htr₂
      exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
        (ctLowEq_readRegOrZr hlow src2.reg) ⟨rfl, rfl⟩ p htr₁ htr₂
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      by_cases hc2 :
          (decide (src2.reg = .low .XZR .W64) && src2.amount == 0 && src2.shift == .LSL) = true
      · simp only [hc2, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2
        obtain ⟨⟨hr2, ha⟩, hs⟩ := hc2
        have hsh : src2.shift = .LSL := by
          cases h : src2.shift <;> rw [h] at hs <;> first | rfl | cases hs
        have hor : ∀ regs : Reg64s,
            regs.getRegOrZr src1 ||| src2.interp regs p = regs.getRegOrZr src1 := fun regs => by
          simp [ShiftRegExpr.interp, hr2, hxzr0, ha, hsh]
        rw [hor d₁.regs] at htr₁; rw [hor d₂.regs] at htr₂
        exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
          (ctLowEq_readRegOrZr hlow src1) ⟨rfl, rfl⟩ p htr₁ htr₂
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        exact hgen src1 src2 htr₁ htr₂

private theorem ctCheckBl_sound {target : ConstExpr} {res : InstrStepResult}
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env (.BL target) = some res)
    (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      ((Operation.BL target).interp p d₁ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      ((Operation.BL target).interp p d₂ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  dsimp only [Operation.interp, MachineData.setRegOrZr] at htr₁ htr₂
  simp only [ctCheckOp, bind, Option.bind] at hchk
  cases hl : branchTargetLabel target with
  | none => rw [hl] at hchk; cases hchk
  | some callee =>
    rw [hl] at hchk; dsimp only at hchk
    cases hsp : env.sp with
    | spRel spOff =>
      rw [hsp] at hchk; dsimp only at hchk
      by_cases hoff : -(frameBound : Int) ≤ spOff.toInt ∧ spOff.toInt ≤ 0
      · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        rw [branchTargetLabel_eval hl] at htr₁ htr₂
        rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
        have hspv := hlow.2.1; rw [hsp] at hspv
        have hlr : BitVec.ofInt 64 p.upper.toInt = p.upper.toBitVec :=
          (int64_toBitVec_eq_ofInt p.upper).symm
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hlow.2.2.1, rfl, rfl⟩
        · simpa [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, reg64s_SP_setXReg] using hspv.1
        · simpa [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, reg64s_SP_setXReg] using hspv.2
        · simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg, Reg64s.getXReg, hlr]
        · simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg, Reg64s.getXReg, hlr]
        · intro r hne
          simpa [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, reg64s_getXReg_setXReg,
            xreg_beq_false hne] using hlow.1 r
      · rw [decide_eq_false hoff] at hchk; cases hchk
    | _ => rw [hsp] at hchk; cases hchk

private theorem ctCheckRet_sound {target : RegOrZr .W64} {res : InstrStepResult}
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env (.RET target) = some res)
    (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      ((Operation.RET target).interp p d₁ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      ((Operation.RET target).interp p d₂ (fun d => .done ⟨d, p.upper⟩)
        (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  dsimp only [Operation.interp] at htr₁ htr₂; simp only [ctCheckOp] at hchk
  by_cases hr : (env.sp == .spRel 0 && env.readRegOrZr target == .retAddr) = true
  · simp only [hr, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨hsp, hret⟩ := hr
    have hspv := hlow.2.1; rw [hsp] at hspv
    simp only [TaintVal, Int64.toBitVec_zero, BitVec.add_zero] at hspv
    have htv : TaintVal sp₀ (scrBufs.map Prod.fst) curRa .retAddr
        (d₁.regs.getRegOrZr target) (d₂.regs.getRegOrZr target) := by
      have h0 := ctLowEq_readRegOrZr hlow target; rwa [hret] at h0
    have htoRa : ∀ v : BitVec 64, v = curRa.toBitVec → Int64.ofInt v.signed = curRa := by
      intro v hv; subst hv
      apply Int64.toBitVec_inj.mp
      simp [BitVec.signed]
    rw [htoRa _ htv.1] at htr₁; rw [htoRa _ htv.2] at htr₂
    rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, hspv.1, hspv.2, ⟨hlow.2.2.2.1, hlow.1, hlow.2.2.1⟩, rfl, rfl⟩
  · simp [show (env.sp == .spRel 0 && env.readRegOrZr target == .retAddr) = false by
      cases h : (env.sp == .spRel 0 && env.readRegOrZr target == .retAddr) <;> simp_all] at hchk

/-! ## 3. Main `ctCheckOp_sound` & `ctCheckInstr_sound` Theorems -/

public theorem ctCheckOp_sound {w : RegWidth} {op : Operation w} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env op = some res)
    (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      (op.interp p d₁ (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      (op.interp p d₂ (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  cases op with
  | SDIV _ _ _ | UDIV _ _ _ | BLR _ | BR _ | NEON _ => simp [ctCheckOp] at hchk
  | LDR dst src =>
    dsimp only [Operation.interp, AddrOrLit.interpLoad] at htr₁ htr₂
    cases src with
    | lit l =>
      cases l with
      | addr _ => simp [ctCheckOp] at hchk
      | pool _ =>
        simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
        dsimp only [Literal.interpLoad] at htr₁ htr₂
        exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
          (TaintValW.of_eq (Or.inl rfl) fun _ => rfl) ⟨rfl, rfl⟩ p htr₁ htr₂
    | addr a =>
      simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
      obtain ⟨⟨addrT, envWb⟩, ha, rfl⟩ := hchk
      obtain ⟨haddrTv, haddrEq, hlowWb, hsinWb, hdm1, hdm2⟩ := checkAddr_sound hlow hslotsIn ha p
      have hk1 := addrExpr_checkSPAlignment_trace htr₁
      have hk2 := addrExpr_checkSPAlignment_trace htr₂
      dsimp only at hk1 hk2; rw [← haddrEq] at hk2 haddrTv
      obtain ⟨_, _, i1, i2, rfl, rfl, hl1, hl2, hd1, hd2⟩ := load_trace_lockstep hk1 hk2
      rw [hdm1] at hl1; rw [hdm2] at hl2
      have hv := slotVal_of_loadInt hlow w addrT haddrTv hl1 hl2
      obtain ⟨heq, hpost⟩ :=
        step_done_fall (spTop := spTop) (depthOff := depthOff) (env := env) (d₁ := d₁) (d₂ := d₂)
          (ctLowEq_writeRegOrZr hlowWb dst hv) (by rw [slots_writeRegOrZr]; exact hsinWb)
          (by rw [← hdm1, ← hdm2]; exact CallerStackPres.refl _ _ _ _) hd1 hd2
      exact ⟨by rw [heq], hpost⟩
  | LDRSW dst src =>
    dsimp only [Operation.interp, AddrOrLit.interpLoad] at htr₁ htr₂
    cases src with
    | lit l =>
      cases l with
      | addr _ => simp [ctCheckOp] at hchk
      | pool _ =>
        simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
        dsimp only [Literal.interpLoad] at htr₁ htr₂
        exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
          (TaintValW.of_eq (Or.inl rfl) fun _ => rfl) ⟨rfl, rfl⟩ p htr₁ htr₂
    | addr _ =>
      exact arm64_addr_load_sec_sound hslotsIn hlow hchk (·.signExtend 64) p htr₁ htr₂
  | LDRB _ _ => exact arm64_addr_load_sec_sound hslotsIn hlow hchk (·.zeroExtend 32) p htr₁ htr₂
  | LDRSB _ _ =>
    exact arm64_addr_load_sec_sound hslotsIn hlow hchk (·.signExtend w.bits) p htr₁ htr₂
  | LDRH _ _ => exact arm64_addr_load_sec_sound hslotsIn hlow hchk (·.zeroExtend 32) p htr₁ htr₂
  | LDRSH _ _ =>
    exact arm64_addr_load_sec_sound hslotsIn hlow hchk (·.signExtend w.bits) p htr₁ htr₂
  | LDUR dst a =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨addrT, ha, rfl⟩ := hchk
    obtain ⟨haddrTv, haddrEq⟩ := checkUnscaledAddr_sound hlow ha p
    have hk1 := unscaledAddrExpr_checkSPAlignment_trace htr₁
    have hk2 := unscaledAddrExpr_checkSPAlignment_trace htr₂
    dsimp only at hk1 hk2; rw [← haddrEq] at hk2 haddrTv
    obtain ⟨_, _, i1, i2, rfl, rfl, hl1, hl2, hd1, hd2⟩ := load_trace_lockstep hk1 hk2
    have hv := slotVal_of_loadInt hlow w addrT haddrTv hl1 hl2
    obtain ⟨heq, hpost⟩ :=
      step_done_fall (spTop := spTop) (depthOff := depthOff) (env := env) (d₁ := d₁) (d₂ := d₂)
        (ctLowEq_writeRegOrZr hlow dst hv) (by rw [slots_writeRegOrZr]; exact hslotsIn)
        (CallerStackPres.refl _ _ _ _) hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | LDURB _ _ =>
    exact arm64_unscaled_load_sec_sound hslotsIn hlow hchk (·.zeroExtend 32) p htr₁ htr₂
  | LDURSB _ _ =>
    exact arm64_unscaled_load_sec_sound hslotsIn hlow hchk (·.signExtend w.bits) p htr₁ htr₂
  | LDURH _ _ =>
    exact arm64_unscaled_load_sec_sound hslotsIn hlow hchk (·.zeroExtend 32) p htr₁ htr₂
  | LDURSH _ _ =>
    exact arm64_unscaled_load_sec_sound hslotsIn hlow hchk (·.signExtend w.bits) p htr₁ htr₂
  | LDURSW _ _ =>
    exact arm64_unscaled_load_sec_sound hslotsIn hlow hchk (·.signExtend 64) p htr₁ htr₂
  | LDP _ _ _ => exact ctCheckLdp_sound hslotsIn hlow hchk p htr₁ htr₂
  | LDPSW dst1 dst2 a =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨⟨_, envWb⟩, ha, rfl⟩ := hchk
    obtain ⟨_, haddrEq, hlowWb, hsinWb, hdm1, hdm2⟩ := checkAddr_sound hlow hslotsIn ha p
    have hk1 := addrExpr_checkSPAlignment_trace htr₁
    have hk2 := addrExpr_checkSPAlignment_trace htr₂
    rw [← haddrEq] at hk2
    obtain ⟨_, _, _, _, rfl, rfl, _, _, hk1', hk2'⟩ := load_trace_lockstep hk1 hk2
    obtain ⟨_, _, _, _, rfl, rfl, _, _, hd1, hd2⟩ := load_trace_lockstep hk1' hk2'
    obtain ⟨heq, hpost⟩ :=
      step_done_fall (spTop := spTop) (depthOff := depthOff) (env := env) (d₁ := d₁) (d₂ := d₂)
        (ctLowEq_writeRegOrZr (ctLowEq_writeRegOrZr hlowWb dst1 (t := .sec) trivial)
          dst2 (t := .sec) trivial)
        (by rw [slots_writeRegOrZr, slots_writeRegOrZr]; exact hsinWb)
        (by rw [← hdm1, ← hdm2]; exact CallerStackPres.refl _ _ _ _) hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | STR src _ =>
    refine arm64_addr_store_sound (mw := w) hspEq hdepth hdisjScr hslotsIn hlow ?_ hchk p htr₁ htr₂
    intro hw
    cases w with
    | W32 => cases hw
    | W64 =>
      have hsw : ∀ x : BitVec 64, x.setWidth 64 = x := fun _ => BitVec.eq_of_toNat_eq (by simp)
      simpa [TaintValW, hsw] using ctLowEq_readRegOrZr hlow src
  | STRB _ _ =>
    exact arm64_addr_store_sound (mw := .W8) hspEq hdepth hdisjScr hslotsIn hlow
      (fun h => by cases h) hchk p htr₁ htr₂
  | STRH _ _ =>
    exact arm64_addr_store_sound (mw := .W16) hspEq hdepth hdisjScr hslotsIn hlow
      (fun h => by cases h) hchk p htr₁ htr₂
  | STUR src _ =>
    refine arm64_unscaled_store_sound (mw := w) hspEq hdepth hdisjScr hslotsIn hlow ?_
      hchk p htr₁ htr₂
    intro hw
    cases w with
    | W32 => cases hw
    | W64 =>
      have hsw : ∀ x : BitVec 64, x.setWidth 64 = x := fun _ => BitVec.eq_of_toNat_eq (by simp)
      simpa [TaintValW, hsw] using ctLowEq_readRegOrZr hlow src
  | STURB _ _ =>
    exact arm64_unscaled_store_sound (mw := .W8) hspEq hdepth hdisjScr hslotsIn hlow
      (fun h => by cases h) hchk p htr₁ htr₂
  | STURH _ _ =>
    exact arm64_unscaled_store_sound (mw := .W16) hspEq hdepth hdisjScr hslotsIn hlow
      (fun h => by cases h) hchk p htr₁ htr₂
  | STP _ _ _ => exact ctCheckStp_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p htr₁ htr₂
  | ADD_e _ _ _ =>
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact ctCheckAddSubE_sound false hslotsIn hlow p htr₁ htr₂
  | SUB_e _ _ _ =>
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact ctCheckAddSubE_sound true hslotsIn hlow p htr₁ htr₂
  | ADDS_e _ src1 src2 | SUBS_e _ src1 src2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    refine arm64_alu_zr_sound (fT := some _) hslotsIn hlow
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
        rw [(ctLowEq_readRegOrSp hlow src1).eq_of_isPub h1, extOrImm_eq_of_isPub src2 hlow h2 p])
      (fun hp => by
        obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
        rw [(ctLowEq_readRegOrSp hlow src1).eq_of_isPub h1, extOrImm_eq_of_isPub src2 hlow h2 p])
      p htr₁ htr₂
  | ADD_s _ src1 src2 | AND_s _ src1 src2 | ORN_s _ src1 src2
  | EON_s _ src1 src2 | BIC_s _ src1 src2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
        rw [(ctLowEq_readRegOrZr hlow src1).eq_of_isPub h1, shiftReg_eq_of_isPub src2 hlow h2 p])
      ⟨rfl, rfl⟩ p htr₁ htr₂
  | SUB_s _ src1 src2 | EOR_s _ src1 src2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    by_cases hz : isZeroShiftSelf src1 src2 = true
    · simp only [hz, ↓reduceIte]
      exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
        (TaintValW.of_eq (Or.inl rfl) fun _ => by
          rw [zeroShiftSelf_eval hz, zeroShiftSelf_eval hz]
          first | simp [BitVec.sub_self] | simp [BitVec.xor_self])
        ⟨rfl, rfl⟩ p htr₁ htr₂
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
        (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
          obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
          rw [(ctLowEq_readRegOrZr hlow src1).eq_of_isPub h1, shiftReg_eq_of_isPub src2 hlow h2 p])
        ⟨rfl, rfl⟩ p htr₁ htr₂
  | ADDS_s _ src1 src2 | ANDS_s _ src1 src2 | BICS_s _ src1 src2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := some _) hslotsIn hlow
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
        rw [(ctLowEq_readRegOrZr hlow src1).eq_of_isPub h1, shiftReg_eq_of_isPub src2 hlow h2 p])
      (fun hp => by
        obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
        rw [(ctLowEq_readRegOrZr hlow src1).eq_of_isPub h1, shiftReg_eq_of_isPub src2 hlow h2 p])
      p htr₁ htr₂
  | SUBS_s _ src1 src2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    by_cases hz : isZeroShiftSelf src1 src2 = true
    · simp only [hz, ↓reduceIte]
      exact arm64_alu_zr_sound (fT := some .pub) hslotsIn hlow
        (TaintValW.of_eq (Or.inl rfl) fun _ => by
          rw [zeroShiftSelf_eval hz, zeroShiftSelf_eval hz]; simp [BitVec.sub_self])
        (fun _ => by
          rw [zeroShiftSelf_eval hz, zeroShiftSelf_eval hz]
          simp [StatusFlags.subs, BitVec.sub_self, BitVec.unsigned, BitVec.signed])
        p htr₁ htr₂
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact arm64_alu_zr_sound (fT := some _) hslotsIn hlow
        (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
          obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
          rw [(ctLowEq_readRegOrZr hlow src1).eq_of_isPub h1, shiftReg_eq_of_isPub src2 hlow h2 p])
        (fun hp => by
          obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
          rw [(ctLowEq_readRegOrZr hlow src1).eq_of_isPub h1, shiftReg_eq_of_isPub src2 hlow h2 p])
        p htr₁ htr₂
  | ORR_s _ _ _ =>
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact ctCheckOrrS_sound hslotsIn hlow p htr₁ htr₂
  | AND_i dst src1 _ | ORR_i dst src1 _ | EOR_i dst src1 _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact step_done_fall (ctLowEq_writeRegOrSp hlow dst
      (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec _) fun hp => by
        rw [(ctLowEq_readRegOrZr hlow src1).eq_of_isPub (toPubOrSec_pub_iff.mp hp)]))
      (by rw [slots_writeRegOrSp]; exact hslotsIn) (CallerStackPres.refl _ _ _ _) htr₁ htr₂
  | ANDS_i _ src1 _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := some _) hslotsIn hlow
      (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec _) fun hp => by
        rw [(ctLowEq_readRegOrZr hlow src1).eq_of_isPub (toPubOrSec_pub_iff.mp hp)])
      (fun hp => by rw [(ctLowEq_readRegOrZr hlow src1).eq_of_isPub (toPubOrSec_pub_iff.mp hp)])
      p htr₁ htr₂
  | ADC _ s1 s2 | SBC _ s1 s2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨h12, hf⟩ := joinVal_pub_iff.mp hp; obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp h12
        rw [(ctLowEq_readRegOrZr hlow s1).eq_of_isPub h1,
            (ctLowEq_readRegOrZr hlow s2).eq_of_isPub h2, hlow.2.2.1 hf])
      ⟨rfl, rfl⟩ p htr₁ htr₂
  | ADCS _ s1 s2 | SBCS _ s1 s2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := some _) hslotsIn hlow
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨h12, hf⟩ := joinVal_pub_iff.mp hp; obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp h12
        rw [(ctLowEq_readRegOrZr hlow s1).eq_of_isPub h1,
            (ctLowEq_readRegOrZr hlow s2).eq_of_isPub h2, hlow.2.2.1 hf])
      (fun hp => by
        obtain ⟨h12, hf⟩ := joinVal_pub_iff.mp hp; obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp h12
        rw [(ctLowEq_readRegOrZr hlow s1).eq_of_isPub h1,
            (ctLowEq_readRegOrZr hlow s2).eq_of_isPub h2, hlow.2.2.1 hf])
      p htr₁ htr₂
  | MADD _ s1 s2 s3 | MSUB _ s1 s2 s3
  | SMADDL _ s1 s2 s3 | UMADDL _ s1 s2 s3 | SMSUBL _ s1 s2 s3 | UMSUBL _ s1 s2 s3 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨h12, h3⟩ := joinVal_pub_iff.mp hp; obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp h12
        rw [(ctLowEq_readRegOrZr hlow s1).eq_of_isPub h1,
            (ctLowEq_readRegOrZr hlow s2).eq_of_isPub h2,
            (ctLowEq_readRegOrZr hlow s3).eq_of_isPub h3])
      ⟨rfl, rfl⟩ p htr₁ htr₂
  | SMULH _ s1 s2 | UMULH _ s1 s2 | EXTR _ s1 s2 _
  | LSLV _ s1 s2 | LSRV _ s1 s2 | ASRV _ s1 s2 | RORV _ s1 s2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
        rw [(ctLowEq_readRegOrZr hlow s1).eq_of_isPub h1,
            (ctLowEq_readRegOrZr hlow s2).eq_of_isPub h2])
      ⟨rfl, rfl⟩ p htr₁ htr₂
  | BFM dst src _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
        rw [(ctLowEq_readRegOrZr hlow dst).eq_of_isPub h1,
            (ctLowEq_readRegOrZr hlow src).eq_of_isPub h2])
      ⟨rfl, rfl⟩ p htr₁ htr₂
  | SBFM _ src _ _ | UBFM _ src _ _ | CLZ _ src | CLS _ src
  | RBIT _ src | REV _ src | REV16 _ src | REV32 _ src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec _) fun hp => by
        rw [(ctLowEq_readRegOrZr hlow src).eq_of_isPub (toPubOrSec_pub_iff.mp hp)])
      ⟨rfl, rfl⟩ p htr₁ htr₂
  | MOVK dst _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec _) fun hp => by
        rw [(ctLowEq_readRegOrZr hlow dst).eq_of_isPub (toPubOrSec_pub_iff.mp hp)])
      ⟨rfl, rfl⟩ p htr₁ htr₂
  | MOVZ _ _ _ | MOVN _ _ _ | ADR _ _ | ADRP _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq (Or.inl rfl) fun _ => rfl) ⟨rfl, rfl⟩ p htr₁ htr₂
  | CSEL _ s1 s2 _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    refine arm64_alu_zr_sound (fT := none) hslotsIn hlow ?_ ⟨rfl, rfl⟩ p htr₁ htr₂
    by_cases hf : env.flags.isPub = true
    · simp only [hf, ↓reduceIte, hlow.2.2.1 hf]
      have hv1 := ctLowEq_readRegOrZr hlow s1; have hv2 := ctLowEq_readRegOrZr hlow s2
      split
      · cases w with
        | W64 => exact hv1.mono (taint_le_join_left _ _)
        | W32 => exact fun hp => hv1 (taint_isPub_join_left hp)
      · cases w with
        | W64 => exact hv2.mono (taint_le_join_right _ _)
        | W32 => exact fun hp => hv2 (taint_isPub_join_right hp)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      cases w <;> simp [TaintValW, TaintVal, Taint.isPub]
  | CSINC _ s1 s2 _ | CSINV _ s1 s2 _ | CSNEG _ s1 s2 _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    refine arm64_alu_zr_sound (fT := none) hslotsIn hlow
      (TaintValW.of_eq
        (by by_cases h : env.flags.isPub = true <;> simp [h, joinVal_eq_pub_or_sec])
        fun hp => ?_) ⟨rfl, rfl⟩ p htr₁ htr₂
    by_cases hf : env.flags.isPub = true
    · simp only [hf, ↓reduceIte] at hp
      obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp
      rw [hlow.2.2.1 hf, (ctLowEq_readRegOrZr hlow s1).eq_of_isPub h1,
          (ctLowEq_readRegOrZr hlow s2).eq_of_isPub h2]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
  | CCMP_reg s1 s2 _ _ | CCMN_reg s1 s2 _ _ =>
    dsimp only [Operation.interp, arm64EffectsTrace] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, rfl, ctLowEq_setFlags hlow _ fun hp => ?_,
      hslotsIn, CallerStackPres.refl _ _ _ _⟩
    obtain ⟨h12, hf⟩ := joinVal_pub_iff.mp hp; obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp h12
    rw [hlow.2.2.1 hf, (ctLowEq_readRegOrZr hlow s1).eq_of_isPub h1,
        (ctLowEq_readRegOrZr hlow s2).eq_of_isPub h2]
  | CCMP_imm s1 _ _ _ | CCMN_imm s1 _ _ _ =>
    dsimp only [Operation.interp, arm64EffectsTrace] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, rfl, ctLowEq_setFlags hlow _ fun hp => ?_,
      hslotsIn, CallerStackPres.refl _ _ _ _⟩
    obtain ⟨h1, hf⟩ := joinVal_pub_iff.mp hp
    rw [hlow.2.2.1 hf, (ctLowEq_readRegOrZr hlow s1).eq_of_isPub h1]
  | B target =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨lbl, hlbl, rfl⟩ := hchk
    rw [branchTargetLabel_eval hlbl] at htr₁ htr₂
    rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, hlow, hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | B_cond _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    exact arm64_branch_bool_sound hslotsIn hlow hchk
      (fun hf => by rw [hlow.2.2.1 hf]) p htr₁ htr₂
  | CBZ reg _ | CBNZ reg _ | TBZ reg _ _ | TBNZ reg _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    exact arm64_branch_bool_sound hslotsIn hlow hchk
      (fun hr => by rw [(ctLowEq_readRegOrZr hlow reg).eq_of_isPub hr]) p htr₁ htr₂
  | BL _ => exact ctCheckBl_sound hlow hchk p htr₁ htr₂
  | RET _ => exact ctCheckRet_sound hlow hchk p htr₁ htr₂
  | NOP =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact step_done_fall hlow hslotsIn (CallerStackPres.refl _ _ _ _) htr₁ htr₂
  | PRFM _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨_, _, rfl⟩ := hchk
    exact step_done_fall hlow hslotsIn (CallerStackPres.refl _ _ _ _) htr₁ htr₂

public theorem ctCheckInstr_sound {ins : _root_.Instr} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckInstr (scrBufs.map (fun b => b.2.length)) frameBound env ins = some res)
    (p : Std.Rco Int64)
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      (ins.interp d₁ p (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      (ins.interp d₂ p (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  simp only [Instr.interp, arm64EffectsTrace] at htr₁ htr₂
  rcases htr₁ with ⟨t1, rfl, hk1⟩; rcases htr₂ with ⟨t2, rfl, hk2⟩
  obtain ⟨heq, hpost⟩ := ctCheckOp_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p hk1 hk2
  exact ⟨by rw [heq], hpost⟩

end OpSound

end LeanQbe.T.Arm64.Native

module

public import LeanQbe.T.Amd64.Native.CtEnv
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Regular-Operation Constant-Time Transfer & Soundness (`Amd64.Native.CtOpSound`)

Per-instruction constant-time transfer function (`ctCheckOp`) and lockstep soundness proof
(`ctCheckOp_sound`) for all `Kraken.X64.Operation` constructors (`<= std3`, zero `opGroup`,
factored over `sound_unary_rm_dst`, `sound_binop_opd_rm`, `sound_binop_rm_opd`, `sound_shift_op`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open Kraken (Labels)
open Kraken.X64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. `Reg64` / `RegMm` `BEq` Helpers & Regular-Op Transfer Functions -/

public theorem reg64_beq_self (r : Reg64) : (r == r) = true := by cases r <;> rfl

public theorem reg64_beq_false {r1 r2 : Reg64} (h : r1 ≠ r2) : (r1 == r2) = false := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl h | rfl

public theorem regMm_beq_false {m1 m2 : RegMm} (h : m1 ≠ m2) : (m1 == m2) = false := by
  cases m1 <;> cases m2 <;> first | exact absurd rfl h | rfl

/-- Specialized `add` handler preserving `spRel` / `scrPtr` on 64-bit immediate offsets. -/
@[expose] public def ctCheckAdd (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv) :
    {w : Width} → Dst w → Operand w → Option InstrStepResult
  | .W64, .reg (.low r .W64), .imm (.int64 d) =>
    match env.gpr r with
    | .spRel off => some (.fall { env.setGpr r (.spRel (off + d)) with flags := .pub })
    | .scrPtr idx off => some (.fall { env.setGpr r (.scrPtr idx (off + d)) with flags := .pub })
    | t => let j := t.toPubOrSec; some (.fall { env.setGpr r j with flags := j })
  | w, dst, src => do
    let a ← checkReadOpd env w src; let b ← checkReadRm env w dst
    let j := Taint.joinVal a b
    let env' ← checkWriteDst scrSizes frameBound { env with flags := j } w dst j
    some (.fall env')

/-- Specialized `sub` handler preserving `spRel` / `scrPtr` offsets and `sub r, r` zeroing. -/
@[expose] public def ctCheckSub (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv) :
    {w : Width} → Dst w → Operand w → Option InstrStepResult
  | .W64, .reg (.low r .W64), .imm (.int64 d) =>
    match env.gpr r with
    | .spRel off => some (.fall { env.setGpr r (.spRel (off - d)) with flags := .pub })
    | .scrPtr idx off => some (.fall { env.setGpr r (.scrPtr idx (off - d)) with flags := .pub })
    | t => let j := t.toPubOrSec; some (.fall { env.setGpr r j with flags := j })
  | .W64, .reg (.low r1 .W64), .regOrMem (.reg (.low r2 .W64)) =>
    if r1 == r2 then some (.fall { env.setGpr r1 .pub with flags := .pub })
    else
      let j := Taint.joinVal (env.gpr r1) (env.gpr r2)
      some (.fall { env.setGpr r1 j with flags := j })
  | .W32, .reg (.low r1 .W32), .regOrMem (.reg (.low r2 .W32)) =>
    if r1 == r2 then some (.fall { env.setGpr r1 .pub with flags := .pub })
    else
      let j := Taint.joinVal (env.gpr r1) (env.gpr r2)
      some (.fall { env.setGpr r1 j with flags := j })
  | w, dst, src => do
    let a ← checkReadOpd env w src; let b ← checkReadRm env w dst
    let j := Taint.joinVal a b
    let env' ← checkWriteDst scrSizes frameBound { env with flags := j } w dst j
    some (.fall env')

/-- Specialized `xor` handler recognizing `xor r, r` constant-zero idioms. -/
@[expose] public def ctCheckXor (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv) :
    {w : Width} → Dst w → Operand w → Option InstrStepResult
  | .W64, .reg (.low r1 .W64), .regOrMem (.reg (.low r2 .W64)) =>
    if r1 == r2 then some (.fall { env.setGpr r1 .pub with flags := .pub })
    else
      let j := Taint.joinVal (env.gpr r1) (env.gpr r2)
      some (.fall { env.setGpr r1 j with flags := j })
  | .W32, .reg (.low r1 .W32), .regOrMem (.reg (.low r2 .W32)) =>
    if r1 == r2 then some (.fall { env.setGpr r1 .pub with flags := .pub })
    else
      let j := Taint.joinVal (env.gpr r1) (env.gpr r2)
      some (.fall { env.setGpr r1 j with flags := j })
  | w, dst, src => do
    let a ← checkReadRm env w dst; let b ← checkReadOpd env w src
    let j := Taint.joinVal a b
    let env' ← checkWriteDst scrSizes frameBound { env with flags := j } w dst j
    some (.fall env')

/-- Single-instruction constant-time transfer function for `Operation w`. -/
@[expose] public def ctCheckOp (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv)
    {w : Width} (op : Operation w) : Option InstrStepResult :=
  match op with
  | .cld | .std | .cbw | .cwd | .movs _ | .stos _ | .div _ | .idiv _
  | .movbe .. | .bsf .. | .bsr .. | .bt .. | .bts .. | .btr .. | .btc .. | .xchg ..
  | .andn .. | .bextr .. | .blsi .. | .blsmsk .. | .blsr .. | .bzhi ..
  | .pdep .. | .pext .. | .jrcxz .. | .loop .. => none
  | .mov dst src => do
    let t ← checkReadOpd env w src; some (.fall (← checkWriteDst scrSizes frameBound env w dst t))
  | .movsx (w' := w') dst src | .movzx (w' := w') dst src => do
    let t ← checkReadRm env w' src
    some (.fall (← checkWriteDst scrSizes frameBound env w dst t.toPubOrSec))
  | .push src => do
    if w != .W64 then none else
      let t ← checkReadOpd env w src
      match env.gpr .rsp with
      | .spRel off =>
        let off' := off - Int64.ofNat w.bytes
        if decide (-(frameBound : Int) ≤ off'.toInt ∧ off'.toInt + (w.bytes : Int) ≤ 0) then
          some (.fall ((env.setGpr .rsp (.spRel off')).writeStackSlot frameBound off' w t))
        else none
      | _ => none
  | .pop dst => do
    if w != .W64 then none else
      match env.gpr .rsp with
      | .spRel off =>
        let env1 := env.setGpr .rsp (.spRel (off + Int64.ofNat w.bytes))
        some (.fall (← checkWriteDst scrSizes frameBound env1 w dst (env.lookupSlot off)))
      | _ => none
  | .setcc _ dst => do
    some (.fall (← checkWriteDst scrSizes frameBound env w dst env.flags.toPubOrSec))
  | .cmovcc _ dst src => do
    let sT ← checkReadRm env w src
    let resT := if env.flags.isPub then Taint.join (env.readReg dst) sT else .sec
    some (.fall (env.writeReg dst resT))
  | .lea dst src =>
    let resT := match w, checkAddr env src with
      | .W64, some t => t | _, some _ => .pub | _, none => .sec
    some (.fall (env.writeReg dst resT))
  | .add dst src => ctCheckAdd scrSizes frameBound env dst src
  | .sub dst src => ctCheckSub scrSizes frameBound env dst src
  | .adc dst src | .sbb dst src => do
    let a ← checkReadOpd env w src; let b ← checkReadRm env w dst
    let j := Taint.joinVal (Taint.joinVal a b) env.flags
    some (.fall (← checkWriteDst scrSizes frameBound { env with flags := j } w dst j))
  | .adcx dst src | .adox dst src => do
    let a ← checkReadRm env w src
    let j := Taint.joinVal (Taint.joinVal a (env.readReg dst)) env.flags
    some (.fall { env.writeReg dst j with flags := j })
  | .inc dst | .dec dst | .neg dst => do
    let a ← checkReadRm env w dst; let j := a.toPubOrSec
    let e := { env with flags := Taint.joinVal j env.flags }
    some (.fall (← checkWriteDst scrSizes frameBound e w dst j))
  | .cmp a b | .test a b => do
    let ta ← checkReadRm env w a; let tb ← checkReadOpd env w b
    some (.fall { env with flags := Taint.joinVal ta tb })
  | .mul src | .imul1 src => do
    let b ← checkReadRm env w src; let j := Taint.joinVal (env.readReg (.low .rax w)) b
    let env1 := if w == .W8 then env.writeReg (.low .rax .W16) j
      else (env.writeReg (.low .rax w) j).writeReg (.low .rdx w) j
    some (.fall { env1 with flags := .sec })
  | .mulx rHi rLo src => do
    let a ← checkReadRm env w src; let j := Taint.joinVal a (env.readReg (.low .rdx w))
    some (.fall ((env.writeReg rLo j).writeReg rHi j))
  | .imul dstOpt src1 src2 => do
    let a ← checkReadRm env w src1; let b ← checkReadOpd env w src2
    let env' ← checkWriteDst scrSizes frameBound env w (dstOpt.getD src1) (Taint.joinVal a b)
    some (.fall { env' with flags := .sec })
  | .and dst src | .or dst src => do
    let a ← checkReadRm env w dst; let b ← checkReadOpd env w src; let j := Taint.joinVal a b
    some (.fall (← checkWriteDst scrSizes frameBound { env with flags := j } w dst j))
  | .xor dst src => ctCheckXor scrSizes frameBound env dst src
  | .not dst => do
    let a ← checkReadRm env w dst
    some (.fall (← checkWriteDst scrSizes frameBound env w dst a.toPubOrSec))
  | .shl dst cnt | .shr dst cnt | .sar dst cnt | .rol dst cnt | .ror dst cnt => do
    if !checkShiftCount env cnt then none else
      let a ← checkReadRm env w dst
      some (.fall (← checkWriteDst scrSizes frameBound
        { env with flags := .sec } w dst a.toPubOrSec))
  | .rcl dst cnt | .rcr dst cnt => do
    if !checkShiftCount env cnt then none else
      let a ← checkReadRm env w dst
      some (.fall (← checkWriteDst scrSizes frameBound
        { env with flags := .sec } w dst (Taint.joinVal a env.flags)))
  | .shld dst src cnt | .shrd dst src cnt => do
    if !checkShiftCount env cnt then none else
      let a ← checkReadRm env w dst
      let j := if w == .W8 || w == .W16 then .sec else Taint.joinVal a (env.readReg src)
      some (.fall (← checkWriteDst scrSizes frameBound { env with flags := .sec } w dst j))
  | .bswap dst =>
    let j := match w with | .W32 | .W64 => (env.readReg dst).toPubOrSec | _ => .sec
    some (.fall (env.writeReg dst j))
  | .lzcnt dst src | .tzcnt dst src => do
    let a ← checkReadRm env w src
    some (.fall { env.writeReg dst a.toPubOrSec with flags := .sec })
  | .popcnt dst src => do
    let a ← checkReadRm env w src; let j := a.toPubOrSec
    some (.fall { env.writeReg dst j with flags := j })
  | .shlx dst src1 src2 | .shrx dst src1 src2 | .sarx dst src1 src2 => do
    let a ← checkReadRm env w src1
    some (.fall (env.writeReg dst (Taint.joinVal a (env.readReg src2))))
  | .rorx dst src _ => do
    let a ← checkReadRm env w src
    some (.fall (env.writeReg dst a.toPubOrSec))
  | .jcc _ tgt => if env.flags.isPub then some (.branch tgt env env) else none
  | .jmp (.rel c) => do some (.jump (← relTargetLabel c) env)
  | .jmp (.reg _) | .jmp (.mem _) | .call (.mem _) => none
  | .call (.reg r) =>
    if !(env.readReg r).isPub then none
    else match env.gpr .rsp with
      | .spRel off =>
        let off' := off - 8
        if decide (-(frameBound : Int) ≤ off'.toInt ∧ off'.toInt + 8 ≤ 0) then
          some (.callInd off' env)
        else none
      | _ => none
  | .call (.rel c) => do
    let callee ← relTargetLabel c
    match env.gpr .rsp with
    | .spRel off =>
      let off' := off - 8
      if decide (-(frameBound : Int) ≤ off'.toInt ∧ off'.toInt + 8 ≤ 0) then
        some (.call callee off' env)
      else none
    | _ => none
  | .ret =>
    if env.gpr .rsp == .spRel 0 && env.lookupSlot 0 == .retAddr then some (.ret env) else none
  | .nop => some (.fall env)
  | .prefetch _ a => do let _ ← checkAddr env a; some (.fall env)

/-! ## 2. Per-Pattern Soundness Helpers (Zero `opGroup`) -/

private theorem nat_and_0x1f_lt (n : Nat) : n &&& 0x1f < 32 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem nat_and_0x3f_lt (n : Nat) : n &&& 0x3f < 64 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

section OpSound
variable [Labels] {spTop sp₀ : BitVec 64} {depthOff : Int}
  {scrBufs : List (BitVec 64 × List UInt8)} {curRa : Int64} {frameBound : Nat}
  {env : CtEnv} {d₁ d₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}

public theorem ctCheckAdd_sound {w : Width} {dst : Dst w} {src : Operand w} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckAdd (scrBufs.map (fun b => b.2.length)) frameBound env dst src = some res)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w (.add dst src) p d₁
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w (.add dst src) p d₂
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  have hgen : ∀ (dst : Dst w) (src : Operand w),
      (do let a ← checkReadOpd env w src; let b ← checkReadRm env w dst
          let j := Taint.joinVal a b
          let env' ← checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
            { env with flags := j } w dst j; some (.fall env')) = some res →
      x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w (.add dst src) p d₁
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w (.add dst src) p d₂
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      tr₁ = tr₂ ∧
        StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
    intro dst' src' hc h1 h2
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨ta, hs, tb, hd, env', hw, rfl⟩ := hc
    exact sound_binop_opd_rm hspEq hdepth hdisjScr hslotsIn hlow hs hd
      (joinVal_eq_pub_or_sec ta tb) hw
      (fun a b _ => (a + b, StatusFlags.from_result (a + b)
        { cf := (a + b).unsigned != a.unsigned + b.unsigned,
          af := ((a + b).take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned,
          of := (a + b).signed != a.signed + b.signed }))
      (fun _ _ _ _ _ _ ha hb _ hp =>
        ⟨by grind, by
          rw [ha.eq_of_isPub (by grind), hb.eq_of_isPub (by grind)]
          exact flagsLowEq_from_result rfl rfl rfl⟩) p h1 h2
  cases w with
  | W32 | W16 | W8 => exact hgen dst src hchk htr₁ htr₂
  | W64 =>
    cases dst with
    | mem _ => exact hgen _ src hchk htr₁ htr₂
    | reg rr => cases rr with | low r _ =>
      cases src with
      | regOrMem _ => exact hgen _ _ hchk htr₁ htr₂
      | imm c => cases c with
        | int64 d =>
          dsimp only [ctCheckAdd] at hchk
          dsimp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
            MachineData.setReg, Reg64s.set, ConstExpr.interp!] at htr₁ htr₂
          have htrun : d.toBitVec.truncate 64 = d.toBitVec := BitVec.eq_of_toNat_eq (by simp)
          rw [reg64s_get_low64, htrun] at htr₁ htr₂
          cases hg : env.gpr r with
          | spRel off =>
            rw [hg] at hchk; cases hchk; rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
            have hv := hlow.1 r; rw [hg] at hv
            refine ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg (r := .low r .W64)
              (t := .spRel (off + d)) hlow (v₁ := d.toBitVec + d₁.regs.get64 r)
              (v₂ := d.toBitVec + d₂.regs.get64 r) (by
                simp only [TaintValW, TaintVal, hv.1, hv.2, bv64_int64_add]
                constructor <;> rw [BitVec.add_comm d.toBitVec, BitVec.add_assoc]))
              .pub fun _ => by rw [hv.1, hv.2]; exact flagsLowEq_from_result rfl rfl rfl,
              hslotsIn, CallerStackPres.refl _ _ _ _⟩
          | scrPtr idx off =>
            rw [hg] at hchk; cases hchk; rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
            have hv := hlow.1 r; rw [hg] at hv
            have hvEq : d₁.regs.get64 r = d₂.regs.get64 r := TaintVal.eq_of_isPub rfl hv
            refine ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg (r := .low r .W64)
              (t := .scrPtr idx (off + d)) hlow (v₁ := d.toBitVec + d₁.regs.get64 r)
              (v₂ := d.toBitVec + d₂.regs.get64 r) (by
                simp only [TaintValW, TaintVal] at hv ⊢
                cases hsb : (scrBufs.map Prod.fst)[idx]? <;> rw [hsb] at hv
                · exact hv.elim
                · dsimp only at hv ⊢; simp only [hv.1, hv.2, bv64_int64_add]
                  constructor <;> rw [BitVec.add_comm d.toBitVec, BitVec.add_assoc]))
              .pub fun _ => by rw [hvEq]; exact flagsLowEq_from_result rfl rfl rfl,
              hslotsIn, CallerStackPres.refl _ _ _ _⟩
          | pub | retAddr | sec =>
            rw [hg] at hchk; cases hchk; rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
            have hreg := ctLowEq_writeReg (r := .low r .W64) (t := (env.gpr r).toPubOrSec) hlow
              (v₁ := d.toBitVec + d₁.regs.get64 r) (v₂ := d.toBitVec + d₂.regs.get64 r)
              (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec _) fun hp => by grind)
            refine ⟨rfl, rfl, rfl, ?_, hslotsIn, CallerStackPres.refl _ _ _ _⟩
            rw [← hg]
            exact ctLowEq_setFlags hreg (env.gpr r).toPubOrSec fun hp => by
              rw [(hlow.1 r).eq_of_isPub (by grind)]
              exact flagsLowEq_from_result rfl rfl rfl
        | _ => exact hgen _ _ hchk htr₁ htr₂

public theorem ctCheckSub_sound {w : Width} {dst : Dst w} {src : Operand w} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckSub (scrBufs.map (fun b => b.2.length)) frameBound env dst src = some res)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w (.sub dst src) p d₁
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w (.sub dst src) p d₂
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  have hgen : ∀ (dst : Dst w) (src : Operand w),
      (do let a ← checkReadOpd env w src; let b ← checkReadRm env w dst
          let j := Taint.joinVal a b
          let env' ← checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
            { env with flags := j } w dst j; some (.fall env')) = some res →
      x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w (.sub dst src) p d₁
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w (.sub dst src) p d₂
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      tr₁ = tr₂ ∧
        StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
    intro dst' src' hc h1 h2
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨ta, hs, tb, hd, env', hw, rfl⟩ := hc
    exact sound_binop_opd_rm hspEq hdepth hdisjScr hslotsIn hlow hs hd
      (joinVal_eq_pub_or_sec ta tb) hw
      (fun a b _ => (b - a, StatusFlags.from_result (b - a)
        { cf := (b - a).unsigned != b.unsigned - a.unsigned,
          af := ((b - a).take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned,
          of := (b - a).signed != b.signed - a.signed }))
      (fun _ _ _ _ _ _ ha hb _ hp =>
        ⟨by grind, by
          rw [ha.eq_of_isPub (by grind), hb.eq_of_isPub (by grind)]
          exact flagsLowEq_from_result rfl rfl rfl⟩) p h1 h2
  have hrrSub : ∀ {w0 : Width} (hw3264 : w0 = .W32 ∨ w0 = .W64) (r1 r2 : Reg64),
      (if r1 == r2 then some (.fall { env.setGpr r1 .pub with flags := .pub })
       else let j := Taint.joinVal (env.gpr r1) (env.gpr r2)
            some (.fall { env.setGpr r1 j with flags := j })) = some res →
      x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w0
        (.sub (.reg (.low r1 w0)) (.regOrMem (.reg (.low r2 w0)))) p d₁
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w0
        (.sub (.reg (.low r1 w0)) (.regOrMem (.reg (.low r2 w0)))) p d₂
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      tr₁ = tr₂ ∧
        StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
    intro w0 hw3264 r1 r2 hc h1 h2
    dsimp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
      MachineData.setReg, Reg64s.set] at h1 h2
    by_cases hrr : r1 = r2
    · subst hrr
      simp only [reg64_beq_self, ↓reduceIte, Option.some.injEq] at hc; subst hc
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, ?_, hslotsIn, CallerStackPres.refl _ _ _ _⟩
      have hreg := ctLowEq_writeReg (r := .low r1 w0) (t := .pub) hlow
        (v₁ := d₁.regs.get (.low r1 w0) - d₁.regs.get (.low r1 w0))
        (v₂ := d₂.regs.get (.low r1 w0) - d₂.regs.get (.low r1 w0))
        (TaintValW.of_eq (Or.inl rfl) fun _ => by simp [BitVec.sub_self])
      let sSub := fun (x y : w0.type) => StatusFlags.from_result (x - y)
        { cf := (x - y).unsigned != x.unsigned - y.unsigned,
          af := ((x - y).take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned,
          of := (x - y).signed != x.signed - y.signed }
      have hfl : FlagsLowEq
          (sSub (d₁.regs.get (.low r1 w0)) (d₁.regs.get (.low r1 w0)))
          (sSub (d₂.regs.get (.low r1 w0)) (d₂.regs.get (.low r1 w0))) := by
        dsimp only [sSub]; simp only [BitVec.sub_self]
        exact flagsLowEq_from_result rfl (by simp [BitVec.unsigned]) (by simp [BitVec.signed])
      rcases hw3264 with rfl | rfl
      · dsimp only [CtEnv.writeReg, Taint.toPubOrSec, MachineData.setReg, Reg64s.set]
        exact ctLowEq_setFlags hreg .pub fun _ => hfl
      · dsimp only [CtEnv.writeReg, MachineData.setReg, Reg64s.set]
        exact ctLowEq_setFlags hreg .pub fun _ => hfl
    · simp only [reg64_beq_false hrr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, ?_, hslotsIn, CallerStackPres.refl _ _ _ _⟩
      let j := Taint.joinVal (env.gpr r1) (env.gpr r2)
      have hreg := ctLowEq_writeReg (r := .low r1 w0) (t := j) hlow
        (v₁ := d₁.regs.get (.low r1 w0) - d₁.regs.get (.low r2 w0))
        (v₂ := d₂.regs.get (.low r1 w0) - d₂.regs.get (.low r2 w0))
        (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
          simp only [Reg64s.get, Reg.base]; grind)
      let sSub := fun (x y : w0.type) => StatusFlags.from_result (x - y)
        { cf := (x - y).unsigned != x.unsigned - y.unsigned,
          af := ((x - y).take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned,
          of := (x - y).signed != x.signed - y.signed }
      have hfl : j.isPub = true →
          FlagsLowEq (sSub (d₁.regs.get (.low r1 w0)) (d₁.regs.get (.low r2 w0)))
            (sSub (d₂.regs.get (.low r1 w0)) (d₂.regs.get (.low r2 w0))) := fun hp => by
        have e1 : d₁.regs.get (.low r1 w0) = d₂.regs.get (.low r1 w0) := by
          simp only [Reg64s.get, Reg.base]; grind
        have e2 : d₁.regs.get (.low r2 w0) = d₂.regs.get (.low r2 w0) := by
          simp only [Reg64s.get, Reg.base]; grind
        dsimp only [sSub]; rw [e1, e2]; exact flagsLowEq_from_result rfl rfl rfl
      rcases hw3264 with rfl | rfl
      · have hg := ctLowEq_setFlags hreg j hfl
        dsimp only [CtEnv.writeReg, MachineData.setReg, Reg64s.set] at hg ⊢
        rw [Taint.toPubOrSec_joinVal] at hg
        exact hg
      · dsimp only [CtEnv.writeReg, MachineData.setReg, Reg64s.set]
        exact ctLowEq_setFlags hreg j hfl
  cases w with
  | W16 | W8 => exact hgen dst src hchk htr₁ htr₂
  | W32 =>
    cases dst with
    | mem _ => exact hgen _ src hchk htr₁ htr₂
    | reg rr => cases rr with | low r1 _ =>
      cases src with
      | imm _ => exact hgen _ _ hchk htr₁ htr₂
      | regOrMem rm => cases rm with
        | mem _ => exact hgen _ _ hchk htr₁ htr₂
        | reg rr2 => cases rr2 with | low r2 _ =>
          exact hrrSub (Or.inl rfl) r1 r2 hchk htr₁ htr₂
  | W64 =>
    cases dst with
    | mem _ => exact hgen _ src hchk htr₁ htr₂
    | reg rr => cases rr with | low r _ =>
      cases src with
      | regOrMem rm => cases rm with
        | mem _ => exact hgen _ _ hchk htr₁ htr₂
        | reg rr2 => cases rr2 with | low r2 _ =>
          exact hrrSub (Or.inr rfl) r r2 hchk htr₁ htr₂
      | imm c => cases c with
        | int64 d =>
          dsimp only [ctCheckSub] at hchk
          dsimp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
            MachineData.setReg, Reg64s.set, ConstExpr.interp!] at htr₁ htr₂
          have htrun : d.toBitVec.truncate 64 = d.toBitVec := BitVec.eq_of_toNat_eq (by simp)
          rw [reg64s_get_low64, htrun] at htr₁ htr₂
          cases hg : env.gpr r with
          | spRel off =>
            rw [hg] at hchk; cases hchk; rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
            have hv := hlow.1 r; rw [hg] at hv
            refine ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg (r := .low r .W64)
              (t := .spRel (off - d)) hlow (v₁ := d₁.regs.get64 r - d.toBitVec)
              (v₂ := d₂.regs.get64 r - d.toBitVec) (by
                simp only [TaintValW, TaintVal, hv.1, hv.2, bv64_int64_sub]
                exact ⟨bv64_add_sub_assoc _ _ _, bv64_add_sub_assoc _ _ _⟩))
              .pub fun _ => by rw [hv.1, hv.2]; exact flagsLowEq_from_result rfl rfl rfl,
              hslotsIn, CallerStackPres.refl _ _ _ _⟩
          | scrPtr idx off =>
            rw [hg] at hchk; cases hchk; rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
            have hv := hlow.1 r; rw [hg] at hv
            have hvEq : d₁.regs.get64 r = d₂.regs.get64 r := TaintVal.eq_of_isPub rfl hv
            refine ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg (r := .low r .W64)
              (t := .scrPtr idx (off - d)) hlow (v₁ := d₁.regs.get64 r - d.toBitVec)
              (v₂ := d₂.regs.get64 r - d.toBitVec) (by
                simp only [TaintValW, TaintVal] at hv ⊢
                cases hsb : (scrBufs.map Prod.fst)[idx]? with
                | none => rw [hsb] at hv; exact hv.elim
                | some base =>
                  rw [hsb] at hv; dsimp only at hv ⊢; simp only [hv.1, hv.2, bv64_int64_sub]
                  exact ⟨bv64_add_sub_assoc _ _ _, bv64_add_sub_assoc _ _ _⟩))
              .pub fun _ => by rw [hvEq]; exact flagsLowEq_from_result rfl rfl rfl,
              hslotsIn, CallerStackPres.refl _ _ _ _⟩
          | pub | retAddr | sec =>
            rw [hg] at hchk; cases hchk; rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
            have hreg := ctLowEq_writeReg (r := .low r .W64) (t := (env.gpr r).toPubOrSec) hlow
              (v₁ := d₁.regs.get64 r - d.toBitVec) (v₂ := d₂.regs.get64 r - d.toBitVec)
              (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec _) fun hp => by grind)
            refine ⟨rfl, rfl, rfl, ?_, hslotsIn, CallerStackPres.refl _ _ _ _⟩
            rw [← hg]
            exact ctLowEq_setFlags hreg (env.gpr r).toPubOrSec fun hp => by
              rw [(hlow.1 r).eq_of_isPub (by grind)]
              exact flagsLowEq_from_result rfl rfl rfl
        | _ => exact hgen _ _ hchk htr₁ htr₂

public theorem ctCheckXor_sound {w : Width} {dst : Dst w} {src : Operand w} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckXor (scrBufs.map (fun b => b.2.length)) frameBound env dst src = some res)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w (.xor dst src) p d₁
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w (.xor dst src) p d₂
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  have hgen : ∀ (dst : Dst w) (src : Operand w),
      (do let a ← checkReadRm env w dst; let b ← checkReadOpd env w src
          let j := Taint.joinVal a b
          let env' ← checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
            { env with flags := j } w dst j; some (.fall env')) = some res →
      x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w (.xor dst src) p d₁
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w (.xor dst src) p d₂
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      tr₁ = tr₂ ∧
        StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
    intro dst' src' hc h1 h2
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨ta, hd, tb, hs, env', hw, rfl⟩ := hc
    exact sound_binop_rm_opd hspEq hdepth hdisjScr hslotsIn hlow hd hs hw (· ^^^ ·) p h1 h2
  have hrrXor : ∀ {w0 : Width} (hw3264 : w0 = .W32 ∨ w0 = .W64) (r1 r2 : Reg64),
      (if r1 == r2 then some (.fall { env.setGpr r1 .pub with flags := .pub })
       else let j := Taint.joinVal (env.gpr r1) (env.gpr r2)
            some (.fall { env.setGpr r1 j with flags := j })) = some res →
      x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w0
        (.xor (.reg (.low r1 w0)) (.regOrMem (.reg (.low r2 w0)))) p d₁
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w0
        (.xor (.reg (.low r1 w0)) (.regOrMem (.reg (.low r2 w0)))) p d₂
        (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)) →
      tr₁ = tr₂ ∧
        StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
    intro w0 hw3264 r1 r2 hc h1 h2
    dsimp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
      MachineData.setReg, Reg64s.set] at h1 h2
    rcases h1 with ⟨af1, h1⟩; rcases h2 with ⟨af2, h2⟩
    by_cases hrr : r1 = r2
    · subst hrr
      simp only [reg64_beq_self, ↓reduceIte, Option.some.injEq] at hc; subst hc
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, ?_, hslotsIn, CallerStackPres.refl _ _ _ _⟩
      have hreg := ctLowEq_writeReg (r := .low r1 w0) (t := .pub) hlow
        (v₁ := d₁.regs.get (.low r1 w0) ^^^ d₁.regs.get (.low r1 w0))
        (v₂ := d₂.regs.get (.low r1 w0) ^^^ d₂.regs.get (.low r1 w0))
        (TaintValW.of_eq (Or.inl rfl) fun _ => by simp [BitVec.xor_self])
      have hfl : FlagsLowEq
          (StatusFlags.from_result (d₁.regs.get (.low r1 w0) ^^^ d₁.regs.get (.low r1 w0))
            { cf := false, af := af1, of := false })
          (StatusFlags.from_result (d₂.regs.get (.low r1 w0) ^^^ d₂.regs.get (.low r1 w0))
            { cf := false, af := af2, of := false }) :=
        flagsLowEq_from_result (by simp [BitVec.xor_self]) rfl rfl
      rcases hw3264 with rfl | rfl
      · dsimp only [CtEnv.writeReg, Taint.toPubOrSec, MachineData.setReg, Reg64s.set]
        exact ctLowEq_setFlags hreg .pub fun _ => hfl
      · dsimp only [CtEnv.writeReg, MachineData.setReg, Reg64s.set]
        exact ctLowEq_setFlags hreg .pub fun _ => hfl
    · simp only [reg64_beq_false hrr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, ?_, hslotsIn, CallerStackPres.refl _ _ _ _⟩
      let j := Taint.joinVal (env.gpr r1) (env.gpr r2)
      have hreg := ctLowEq_writeReg (r := .low r1 w0) (t := j) hlow
        (v₁ := d₁.regs.get (.low r1 w0) ^^^ d₁.regs.get (.low r2 w0))
        (v₂ := d₂.regs.get (.low r1 w0) ^^^ d₂.regs.get (.low r2 w0))
        (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
          simp only [Reg64s.get, Reg.base]; grind)
      have hfl : j.isPub = true →
          FlagsLowEq
            (StatusFlags.from_result (d₁.regs.get (.low r1 w0) ^^^ d₁.regs.get (.low r2 w0))
              { cf := false, af := af1, of := false })
            (StatusFlags.from_result (d₂.regs.get (.low r1 w0) ^^^ d₂.regs.get (.low r2 w0))
              { cf := false, af := af2, of := false }) := fun hp =>
        flagsLowEq_from_result (by simp only [Reg64s.get, Reg.base]; grind) rfl rfl
      rcases hw3264 with rfl | rfl
      · have hg := ctLowEq_setFlags hreg j hfl
        dsimp only [CtEnv.writeReg, MachineData.setReg, Reg64s.set] at hg ⊢
        rw [Taint.toPubOrSec_joinVal] at hg
        exact hg
      · dsimp only [CtEnv.writeReg, MachineData.setReg, Reg64s.set]
        exact ctLowEq_setFlags hreg j hfl
  cases w with
  | W16 | W8 => exact hgen dst src hchk htr₁ htr₂
  | W32 =>
    cases dst with
    | mem _ => exact hgen _ src hchk htr₁ htr₂
    | reg rr => cases rr with | low r1 _ =>
      cases src with
      | imm _ => exact hgen _ _ hchk htr₁ htr₂
      | regOrMem rm => cases rm with
        | mem _ => exact hgen _ _ hchk htr₁ htr₂
        | reg rr2 => cases rr2 with | low r2 _ => exact hrrXor (Or.inl rfl) r1 r2 hchk htr₁ htr₂
  | W64 =>
    cases dst with
    | mem _ => exact hgen _ src hchk htr₁ htr₂
    | reg rr => cases rr with | low r1 _ =>
      cases src with
      | imm _ => exact hgen _ _ hchk htr₁ htr₂
      | regOrMem rm => cases rm with
        | mem _ => exact hgen _ _ hchk htr₁ htr₂
        | reg rr2 => cases rr2 with | low r2 _ => exact hrrXor (Or.inr rfl) r1 r2 hchk htr₁ htr₂

public theorem ctCheckPush_sound {w : Width} {src : Operand w} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env (.push src) = some res)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w (.push src) p d₁
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w (.push src) p d₂
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  dsimp only [Operation.interp] at htr₁ htr₂
  cases w with
  | W8 | W16 | W32 =>
    have hne : (Width.W8 != .W64) = true ∧ (Width.W16 != .W64) = true ∧
      (Width.W32 != .W64) = true := ⟨rfl, rfl, rfl⟩
    dsimp only [ctCheckOp] at hchk
    first | rw [hne.1] at hchk | rw [hne.2.1] at hchk | rw [hne.2.2] at hchk
    cases hchk
  | W64 =>
    have heqW : (Width.W64 != Width.W64) = false := rfl
    dsimp only [ctCheckOp] at hchk
    rw [heqW, ite_eq_right_of_eq_false (h := Bool.false_eq_true)] at hchk
    dsimp only [bind, Option.bind] at hchk
    cases hs : checkReadOpd env .W64 src with
    | none => rw [hs] at hchk; cases hchk
    | some t =>
      rw [hs] at hchk; dsimp only at hchk
      cases hsp : env.gpr .rsp with
      | spRel off =>
        rw [hsp] at hchk; dsimp only at hchk
        by_cases hoff : -(frameBound : Int) ≤ (off - Int64.ofNat Width.W64.bytes).toInt ∧
            (off - Int64.ofNat Width.W64.bytes).toInt + (Width.W64.bytes : Int) ≤ 0
        · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
          subst hchk
          obtain ⟨p1, _, _, v1, v2, rfl, rfl, hv, hk1, hk2⟩ :=
            checkReadOpd_sound hlow hs p htr₁ htr₂
          have hspv := hlow.1 .rsp; rw [hsp] at hspv
          rw [show d₁.regs.get64 .rsp - Width.W64.bytesv =
            sp₀ + (off - Int64.ofNat Width.W64.bytes).toBitVec from by
              rw [hspv.1, bv64_int64_sub]; exact bv64_add_sub_assoc _ _ _] at hk1
          rw [show d₂.regs.get64 .rsp - Width.W64.bytesv =
            sp₀ + (off - Int64.ofNat Width.W64.bytes).toBitVec from by
              rw [hspv.2, bv64_int64_sub]; exact bv64_add_sub_assoc _ _ _] at hk2
          obtain ⟨_, _, i1, i2, rfl, rfl, hl1, hl2, hd1, hd2⟩ := store_trace_lockstep hk1 hk2
          let spNew := sp₀ + (off - Int64.ofNat Width.W64.bytes).toBitVec
          have hlow1 : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
              (env.setGpr .rsp (.spRel (off - Int64.ofNat Width.W64.bytes)))
              { d₁ with regs := d₁.regs.set64 .rsp spNew }
              { d₂ with regs := d₂.regs.set64 .rsp spNew } :=
            ctLowEq_writeReg (r := .low .rsp .W64) hlow (by simp [TaintValW, TaintVal, spNew])
          obtain ⟨hlow', hsin', hpres⟩ := ctLowEq_writeStackSlot
            (env := env.setGpr .rsp (.spRel (off - Int64.ofNat Width.W64.bytes)))
            hspEq hdepth hslotsIn hlow1 hoff hv (by rw [hl1]; rfl) (by rw [hl2]; rfl)
          obtain ⟨heq, hpost⟩ :=
            step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
          exact ⟨by rw [heq], hpost⟩
        · rw [decide_eq_false hoff] at hchk; cases hchk
      | _ => rw [hsp] at hchk; cases hchk

public theorem ctCheckPop_sound {w : Width} {dst : Dst w} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env (.pop dst) = some res)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w (.pop dst) p d₁
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w (.pop dst) p d₂
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  dsimp only [Operation.interp] at htr₁ htr₂
  cases w with
  | W8 | W16 | W32 =>
    have hne : (Width.W8 != .W64) = true ∧ (Width.W16 != .W64) = true ∧
      (Width.W32 != .W64) = true := ⟨rfl, rfl, rfl⟩
    dsimp only [ctCheckOp] at hchk
    first | rw [hne.1] at hchk | rw [hne.2.1] at hchk | rw [hne.2.2] at hchk
    cases hchk
  | W64 =>
    have heqW : (Width.W64 != Width.W64) = false := rfl
    dsimp only [ctCheckOp] at hchk
    rw [heqW, ite_eq_right_of_eq_false (h := Bool.false_eq_true)] at hchk
    dsimp only [bind, Option.bind] at hchk
    cases hsp : env.gpr .rsp with
    | spRel off =>
      rw [hsp] at hchk; dsimp only at hchk
      cases hw : checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
          (env.setGpr .rsp (.spRel (off + Int64.ofNat Width.W64.bytes))) .W64 dst
          (env.lookupSlot off) with
      | none => rw [hw] at hchk; cases hchk
      | some env' =>
        rw [hw] at hchk; cases hchk
        have hspv := hlow.1 .rsp; rw [hsp] at hspv
        rw [hspv.1] at htr₁; rw [hspv.2] at htr₂
        obtain ⟨_, _, i1, i2, rfl, rfl, hl1, hl2, hk1, hk2⟩ := load_trace_lockstep htr₁ htr₂
        have hval : TaintValW sp₀ (scrBufs.map Prod.fst) curRa (env.lookupSlot off)
            (BitVec.ofInt 64 i1) (BitVec.ofInt 64 i2) := by
          cases hlu : env.lookupSlot off with
          | sec => trivial
          | _ =>
            obtain ⟨j1, j2, hj1, hj2, htv⟩ := hlow.2.2.2.2 off (by simp [hlu, Taint.isPub])
            rw [hl1] at hj1; cases hj1; rw [hl2] at hj2; cases hj2
            simpa [TaintValW, hlu] using htv
        rw [show sp₀ + off.toBitVec + Width.W64.bytesv =
          sp₀ + (off + Int64.ofNat Width.W64.bytes).toBitVec from by
            rw [bv64_int64_add, BitVec.add_assoc]; rfl] at hk1 hk2
        let spNew := sp₀ + (off + Int64.ofNat Width.W64.bytes).toBitVec
        have hlow1 : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
            (env.setGpr .rsp (.spRel (off + Int64.ofNat Width.W64.bytes)))
            { d₁ with regs := d₁.regs.set64 .rsp spNew }
            { d₂ with regs := d₂.regs.set64 .rsp spNew } :=
          ctLowEq_writeReg (r := .low .rsp .W64) hlow (by simp [TaintValW, TaintVal, spNew])
        obtain ⟨pw, _, _, d1', d2', rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
          checkWriteDst_sound (env := env.setGpr .rsp (.spRel (off + Int64.ofNat Width.W64.bytes)))
            hspEq hdepth hdisjScr hslotsIn hlow1 hw hval p hk1 hk2
        obtain ⟨heq, hpost⟩ :=
          step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
        exact ⟨by rw [heq], hpost⟩
    | _ => rw [hsp] at hchk; cases hchk

omit [Labels] in
private theorem ctCheckCall_push_core {off : Int64} {tgtPc : Int64}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hsp : env.gpr .rsp = .spRel off)
    (hoff : -(frameBound : Int) ≤ (off - 8).toInt ∧ (off - 8).toInt + 8 ≤ 0)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (
      let rsp := d₁.regs.get64 .rsp - Width.W64.bytesv
      { d₁ with regs := d₁.regs.set64 .rsp rsp }.store rsp (w := .W64) p.upper.toBitVec
        (fun d => .done ⟨d, tgtPc⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (
      let rsp := d₂.regs.get64 .rsp - Width.W64.bytesv
      { d₂ with regs := d₂.regs.set64 .rsp rsp }.store rsp (w := .W64) p.upper.toBitVec
        (fun d => .done ⟨d, tgtPc⟩))) :
    tr₁ = tr₂ ∧ st₁'.pc = tgtPc ∧ st₂'.pc = tgtPc ∧
    st₁'.data.regs.get64 .rsp = sp₀ + (off - 8).toBitVec ∧
    st₂'.data.regs.get64 .rsp = sp₀ + (off - 8).toBitVec ∧
    Mem.loadInt st₁'.data.dmem (sp₀ + (off - 8).toBitVec) 8 =
      some (Int.ofBytes (Int.toBytes 8 p.upper.toBitVec.toInt)) ∧
    Mem.loadInt st₂'.data.dmem (sp₀ + (off - 8).toBitVec) 8 =
      some (Int.ofBytes (Int.toBytes 8 p.upper.toBitVec.toInt)) ∧
    NonRspLowEq sp₀ (scrBufs.map Prod.fst) curRa env st₁'.data st₂'.data ∧
    CallerStackPres spTop depthOff d₁.dmem d₂.dmem st₁'.data.dmem st₂'.data.dmem ∧
    (∀ (sOff : Int64), (off - 8).toInt + 8 ≤ sOff.toInt →
      SlotEq sp₀ (scrBufs.map Prod.fst) curRa st₁'.data.dmem st₂'.data.dmem
        sOff (env.lookupSlot sOff)) := by
  have hspv := hlow.1 .rsp; rw [hsp] at hspv
  dsimp only at htr₁ htr₂
  rw [show d₁.regs.get64 .rsp - Width.W64.bytesv = sp₀ + (off - 8).toBitVec from by
    rw [hspv.1, bv64_int64_sub]; exact bv64_add_sub_assoc _ _ _] at htr₁
  rw [show d₂.regs.get64 .rsp - Width.W64.bytesv = sp₀ + (off - 8).toBitVec from by
    rw [hspv.2, bv64_int64_sub]; exact bv64_add_sub_assoc _ _ _] at htr₂
  obtain ⟨_, _, i1, i2, rfl, rfl, hl1, hl2, hd1, hd2⟩ := store_trace_lockstep htr₁ htr₂
  rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
  have hlow1 : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa (env.setGpr .rsp (.spRel (off - 8)))
      { d₁ with regs := d₁.regs.set64 .rsp (sp₀ + (off - 8).toBitVec) }
      { d₂ with regs := d₂.regs.set64 .rsp (sp₀ + (off - 8).toBitVec) } :=
    ctLowEq_writeReg (r := .low .rsp .W64) hlow (by simp [TaintValW, TaintVal])
  obtain ⟨hlow', _, hpres⟩ := ctLowEq_writeStackSlot
    (env := env.setGpr .rsp (.spRel (off - 8)))
    hspEq hdepth hslotsIn hlow1 (w := .W64) (valT := .pub) (v₁ := p.upper.toBitVec)
    (v₂ := p.upper.toBitVec) hoff (by simp [TaintValW, TaintVal])
    (by rw [hl1]; rfl) (by rw [hl2]; rfl)
  refine ⟨rfl, rfl, rfl, by simp, by simp,
    loadInt_storeInt_same d₁.dmem _ _, loadInt_storeInt_same d₂.dmem _ _,
    ⟨hlow'.2.2.2.1, fun r hne => by
      simpa [reg64s_get64_set64, reg64_beq_false hne] using hlow.1 r,
      hlow.2.1, hlow.2.2.1⟩, hpres, fun sOff hsOff hp => ?_⟩
  have hsin : CtEnv.slotInFrame frameBound sOff = true := by
    unfold CtEnv.lookupSlot at hp
    cases hf : env.slots.find? (fun q => q.1 == sOff) with
    | none => rw [hf] at hp; cases hp
    | some q =>
      have hpeq :=
        beq_iff_eq.mp (List.find?_some (p := fun z : Int64 × Taint => z.1 == sOff) hf)
      rw [← hpeq]; exact hslotsIn q (List.mem_of_find?_eq_some hf)
  simp only [CtEnv.slotInFrame, decide_eq_true_eq] at hsin
  have hdisj : ∀ i < 8, ∀ j < 8,
      sp₀ + sOff.toBitVec + BitVec.ofNat 64 i ≠
        sp₀ + (off - 8).toBitVec + BitVec.ofNat 64 j :=
    fun i hi j hj => bv64_stack_offset_ne (bound := frameBound)
      (by
        have hlt : maxNativeStack + 8 < 2 ^ 64 := by unfold maxNativeStack; decide
        omega)
      hsin.1 (by omega) hoff.1 (by omega) hi hj (by
        unfold rangesOverlap
        simp only [Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr hsOff)
  obtain ⟨j1, j2, hj1, hj2, htv⟩ := hlow.2.2.2.2 sOff hp
  dsimp only; rw [loadInt_storeInt_disj d₁.dmem _ _ 8 8 _ hdisj,
    loadInt_storeInt_disj d₂.dmem _ _ 8 8 _ hdisj]; exact ⟨j1, j2, hj1, hj2, htv⟩

public theorem ctCheckCall_sound {w : Width} {tgt : RelRegOrMem} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env
      (@Operation.call w tgt) = some res)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w (.call tgt) p d₁
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w (.call tgt) p d₂
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  dsimp only [Operation.interp] at htr₁ htr₂
  cases tgt with
  | mem _ => dsimp only [ctCheckOp] at hchk; cases hchk
  | reg r =>
    dsimp only [ctCheckOp] at hchk
    by_cases hpub : (env.readReg r).isPub = true
    · simp only [hpub, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hsp : env.gpr .rsp with
      | spRel off =>
        rw [hsp] at hchk; dsimp only at hchk
        by_cases hoff : -(frameBound : Int) ≤ (off - 8).toInt ∧ (off - 8).toInt + 8 ≤ 0
        · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
          subst hchk
          have hrEq : d₁.regs.get r = d₂.regs.get r := ctLowEq_readReg_eq hlow hpub
          simp only [RelRegOrMem.interp] at htr₁ htr₂
          rw [← hrEq] at htr₂
          obtain ⟨htr, hp1, hp2, hrest⟩ :=
            ctCheckCall_push_core hspEq hdepth hslotsIn hlow hsp hoff p htr₁ htr₂
          exact ⟨htr, rfl, hp1.trans hp2.symm, hrest⟩
        · rw [decide_eq_false hoff] at hchk; cases hchk
      | _ => rw [hsp] at hchk; cases hchk
    · rw [Bool.eq_false_iff.mpr hpub] at hchk; cases hchk
  | rel c =>
    dsimp only [ctCheckOp, bind, Option.bind] at hchk
    cases hl : relTargetLabel c with
    | none => rw [hl] at hchk; cases hchk
    | some callee =>
      rw [hl] at hchk; dsimp only at hchk
      cases hsp : env.gpr .rsp with
      | spRel off =>
        rw [hsp] at hchk; dsimp only at hchk
        by_cases hoff : -(frameBound : Int) ≤ (off - 8).toInt ∧ (off - 8).toInt + 8 ≤ 0
        · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
          subst hchk
          simp only [RelRegOrMem.interp, relTargetLabel_interp hl,
            Int64.ofBitVec_toBitVec] at htr₁ htr₂
          obtain ⟨htr, hrest⟩ :=
            ctCheckCall_push_core hspEq hdepth hslotsIn hlow hsp hoff p htr₁ htr₂
          exact ⟨htr, rfl, hrest⟩
        · rw [decide_eq_false hoff] at hchk; cases hchk
      | _ => rw [hsp] at hchk; cases hchk

public theorem ctCheckShift5_sound {w : Width} {dst : Dst w} {cnt : ShiftCountExpr}
    {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : (if !checkShiftCount env cnt then none else do
      let a ← checkReadRm env w dst
      some (.fall (← checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
        { env with flags := .sec } w dst a.toPubOrSec))) = some res)
    (body : w.type → MachineData → Effects) (p : Std.Rco Int64)
    (hbody : ∀ (ta : Taint) (a₁ a₂ : w.type) (t₁ t₂ : LeakTrace),
      cnt.interpMasked d₁ p w = cnt.interpMasked d₂ p w →
      TaintValW sp₀ (scrBufs.map Prod.fst) curRa ta a₁ a₂ →
      x64EffectsTrace t₁ st₁' (body a₁ d₁) → x64EffectsTrace t₂ st₂' (body a₂ d₂) →
      ∃ f₁ f₂ v₁ v₂, (ta.toPubOrSec.isPub = true → v₁ = v₂) ∧
        x64EffectsTrace t₁ st₁' (@MachineData.set w _ (.mk .W64)
          { d₁ with status := f₁ } dst v₁ p (fun d => .done ⟨d, p.upper⟩)) ∧
        x64EffectsTrace t₂ st₂' (@MachineData.set w _ (.mk .W64)
          { d₂ with status := f₂ } dst v₂ p (fun d => .done ⟨d, p.upper⟩)))
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) dst d₁ p body))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) dst d₂ p body)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  by_cases hsc : checkShiftCount env cnt = true
  · simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hd, env', hw, rfl⟩ := hchk
    exact sound_shift_op hspEq hdepth hdisjScr hslotsIn hlow hsc hd
      (toPubOrSec_eq_pub_or_sec ta) hw body p (fun a1 a2 t1 t2 hcnt ha =>
        hbody ta a1 a2 t1 t2 hcnt ha) htr₁ htr₂
  · rw [Bool.eq_false_iff.mpr hsc] at hchk
    change none = some res at hchk
    cases hchk

public theorem ctCheckRcl_sound {w : Width} {dst : Dst w} {cnt : ShiftCountExpr}
    {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : (if !checkShiftCount env cnt then none else do
      let a ← checkReadRm env w dst
      some (.fall (← checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
        { env with flags := .sec } w dst (Taint.joinVal a env.flags)))) = some res)
    (rot : BitVec (1 + w.bits) → Nat → BitVec (1 + w.bits)) (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) dst d₁ p fun a s =>
      let count := cnt.interpMasked s p w
      if count == 0 then @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else
        let t := rot (BitVec.ofBool s.status.cf ++ a) count
        let (cf, v) := (t.msb, t.take w.bits)
        (fun setof => if count == 1 then setof (v.msb != a.msb) else Kraken.Effects.undefined setof)
          (fun of => @MachineData.set w _ (.mk .W64)
            { s with status := { s.status with cf, of } } dst v p (fun d => .done ⟨d, p.upper⟩))))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) dst d₂ p fun a s =>
      let count := cnt.interpMasked s p w
      if count == 0 then @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else
        let t := rot (BitVec.ofBool s.status.cf ++ a) count
        let (cf, v) := (t.msb, t.take w.bits)
        (fun setof => if count == 1 then setof (v.msb != a.msb) else Kraken.Effects.undefined setof)
          (fun of => @MachineData.set w _ (.mk .W64)
            { s with status := { s.status with cf, of } } dst v p (fun d => .done ⟨d, p.upper⟩)))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  by_cases hsc : checkShiftCount env cnt = true
  · simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hd, env', hw, rfl⟩ := hchk
    refine sound_shift_op hspEq hdepth hdisjScr hslotsIn hlow hsc hd
      (joinVal_eq_pub_or_sec ta env.flags) hw _ p ?_ htr₁ htr₂
    intro a1 a2 t1 t2 hcnt ha hk1 hk2
    rw [← hcnt] at hk2; generalize cnt.interpMasked d₁ p w = c at hk1 hk2
    by_cases hc0 : (c == 0) = true
    · simp only [hc0, ↓reduceIte] at hk1 hk2
      exact ⟨d₁.status, d₂.status, a1, a2, fun hp => by grind, hk1, hk2⟩
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hk1 hk2
      by_cases h1c : (c == 1) = true <;>
        simp only [h1c, ↓reduceIte, Bool.false_eq_true] at hk1 hk2
      all_goals try (rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩)
      all_goals exact ⟨_, _, _, _, fun hp => by grind, hk1, hk2⟩
  · rw [Bool.eq_false_iff.mpr hsc] at hchk
    change none = some res at hchk
    cases hchk

public theorem ctCheckShld_sound {w : Width} {dst : Dst w} {src : Reg w} {cnt : ShiftCountExpr}
    {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : (if !checkShiftCount env cnt then none else do
      let a ← checkReadRm env w dst
      let j := if w == .W8 || w == .W16 then .sec else Taint.joinVal a (env.readReg src)
      some (.fall (← checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
        { env with flags := .sec } w dst j))) = some res)
    (mkV : w.type → w.type → Nat → w.type) (mkCf : w.type → Nat → Bool) (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) dst d₁ p fun a s =>
      let count := cnt.interpMasked s p w
      if count == 0 then @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else
        let v := mkV a (s.regs.get src) count
        (fun setstatus => if count > w.bits then Kraken.Effects.undefined setstatus else
          Kraken.Effects.undefined fun af =>
          (fun setof => if count == 1 then setof (v.msb !=
            a.msb) else Kraken.Effects.undefined setof)
            fun of => setstatus (.from_result v { cf := mkCf a count, af, of })) fun status =>
        (fun setv => if count > w.bits then Kraken.Effects.undefined setv else setv v) fun v =>
        @MachineData.set w _ (.mk .W64) { s with status } dst v p (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) dst d₂ p fun a s =>
      let count := cnt.interpMasked s p w
      if count == 0 then @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else
        let v := mkV a (s.regs.get src) count
        (fun setstatus => if count > w.bits then Kraken.Effects.undefined setstatus else
          Kraken.Effects.undefined fun af =>
          (fun setof => if count == 1 then setof (v.msb !=
            a.msb) else Kraken.Effects.undefined setof)
            fun of => setstatus (.from_result v { cf := mkCf a count, af, of })) fun status =>
        (fun setv => if count > w.bits then Kraken.Effects.undefined setv else setv v) fun v =>
        @MachineData.set w _ (.mk .W64) { s with status } dst v p (fun d => .done ⟨d, p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  by_cases hsc : checkShiftCount env cnt = true
  · simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hd, env', hw, rfl⟩ := hchk
    let j := if w == .W8 || w == .W16 then .sec else Taint.joinVal ta (env.readReg src)
    have hjps : j = .pub ∨ j = .sec := by
      unfold j; by_cases h : (w == .W8 || w == .W16) = true <;> simp [h, joinVal_eq_pub_or_sec]
    refine sound_shift_op hspEq hdepth hdisjScr hslotsIn hlow hsc hd hjps hw _ p ?_ htr₁ htr₂
    intro a1 a2 t1 t2 hcnt ha hk1 hk2
    rw [← hcnt] at hk2; generalize hce : cnt.interpMasked d₁ p w = c at hk1 hk2
    by_cases hc0 : (c == 0) = true
    · simp only [hc0, ↓reduceIte] at hk1 hk2
      exact ⟨d₁.status, d₂.status, a1, a2, fun hp => by dsimp only [j] at hp; grind, hk1, hk2⟩
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hk1 hk2
      by_cases hgt : c > w.bits
      · simp only [hgt, ↓reduceIte] at hk1 hk2
        rcases hk1 with ⟨f1, v1, hk1⟩; rcases hk2 with ⟨f2, v2, hk2⟩
        refine ⟨f1, f2, v1, v2, fun hp => ?_, hk1, hk2⟩
        cases w with
        | W8 | W16 => cases hp
        | W32 =>
          have := nat_and_0x1f_lt (cnt.interp d₁ p).toNat
          rw [← hce] at hgt; simp [ShiftCountExpr.interpMasked] at hgt; omega
        | W64 =>
          have := nat_and_0x3f_lt (cnt.interp d₁ p).toNat
          rw [← hce] at hgt; simp [ShiftCountExpr.interpMasked] at hgt; omega
      · simp only [hgt, ↓reduceIte] at hk1 hk2
        rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
        by_cases h1c : (c == 1) = true <;>
          simp only [h1c, ↓reduceIte, Bool.false_eq_true] at hk1 hk2
        all_goals try (rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩)
        all_goals exact ⟨_, _, _, _, fun hp => by dsimp only [j] at hp; grind, hk1, hk2⟩
  · rw [Bool.eq_false_iff.mpr hsc] at hchk
    change none = some res at hchk
    cases hchk

public theorem ctCheckRet_sound {w : Width} {res : InstrStepResult}
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env
      (@Operation.ret w) = some res)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w .ret p d₁
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w .ret p d₂
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  dsimp only [Operation.interp] at htr₁ htr₂
  dsimp only [ctCheckOp] at hchk
  by_cases hr : (env.gpr .rsp == .spRel 0 && env.lookupSlot 0 == .retAddr) = true
  · simp only [hr, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨hsp, hslot⟩ := hr
    have hspv := hlow.1 .rsp; rw [hsp] at hspv
    have hsp0 : sp₀ + (0 : Int64).toBitVec = sp₀ := by simp
    rw [hspv.1, hsp0] at htr₁; rw [hspv.2, hsp0] at htr₂
    obtain ⟨_, _, i1, i2, rfl, rfl, hl1, hl2, hd1, hd2⟩ := load_trace_lockstep htr₁ htr₂
    have hslotEq := hlow.2.2.2.2 0 (by rw [hslot]; rfl); rw [hslot] at hslotEq
    obtain ⟨j1, j2, hj1, hj2, htv⟩ := hslotEq
    rw [hsp0] at hj1 hj2; rw [hl1] at hj1; cases hj1; rw [hl2] at hj2; cases hj2
    simp only [TaintVal] at htv
    rw [htv.1, Int64.ofBitVec_toBitVec] at hd1; rw [htv.2, Int64.ofBitVec_toBitVec] at hd2
    rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, by simp, by simp,
      ⟨hlow.2.2.2.1, fun r hne => by
        simpa [reg64s_get64_set64, reg64_beq_false hne] using hlow.1 r,
        hlow.2.1, hlow.2.2.1⟩, rfl, rfl⟩
  · rw [ite_eq_right_of_eq_false (h := eq_false hr)] at hchk
    cases hchk

end OpSound

end LeanQbe.T.Amd64.Native

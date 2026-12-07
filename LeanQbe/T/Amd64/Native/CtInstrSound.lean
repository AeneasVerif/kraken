module

public import LeanQbe.T.Amd64.Native.CtOpSound
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Instruction-Level Constant-Time Transfer & Soundness (`Amd64.Native.CtInstrSound`)

Combines regular operations (`CtOpSound`) and AVX/SSE integer/SHA-NI operations into the unified
single-instruction constant-time checker `ctCheckInstr` and lockstep soundness theorem
`ctCheckInstr_sound` (`<= std3`, zero `opGroup`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Kraken
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. AVX Operand Checkers & Instruction Transfer Functions -/

/-- Check reading an `AvxRegOrMem w`, rejecting secret-tainted memory addresses. -/
@[expose] public def checkReadAvxRm {w : AvxWidth} (env : CtEnv) : AvxRegOrMem w → Option Taint
  | .avx r => some (env.zmm r.base).toPubOrSec
  | .mem a => do let _ ← checkAddr env a; some .sec

/-- Check writing an AVX value of taint `valT` to `AvxDst w`. -/
@[expose] public def checkWriteAvxDst (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv)
    (w : AvxWidth) (dst : AvxDst w) (valT : Taint) (legacy : Bool := false) : Option CtEnv :=
  match dst with
  | .avx r =>
    let t := if legacy then Taint.joinVal (env.zmm r.base) valT else valT.toPubOrSec
    some (env.setZmm r.base t)
  | .mem a => do
    match ← checkAddr env a with
    | .spRel off =>
      if decide (-(frameBound : Int) ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ 0)
      then some (env.killStackRange off w.bytes) else none
    | .scrPtr idx off =>
      match scrSizes[idx]? with
      | some sz =>
        if decide (0 ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ (sz : Int))
        then some env else none
      | none => none
    | .pub | .retAddr | .sec => none

/-- Single-instruction constant-time transfer function for `AvxOperation w`. -/
@[expose] public def ctCheckAvxOp (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv)
    {w : AvxWidth} (op : AvxOperation w) : Option InstrStepResult :=
  match op with
  | .addps .. | .subps .. => none
  | .movups dst src | .movaps dst src | .movdqu dst src | .movdqa dst src => do
    let t ← checkReadAvxRm env src
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst t (legacy := true)))
  | .vmovups dst src | .vmovdqu dst src | .vmovdqu32 dst src | .vmovdqa32 dst src => do
    let t ← checkReadAvxRm env src
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst t))
  | .paddd dst src | .pshufb dst src | .palignr dst src _ | .pblendw dst src _
  | .sha256msg1 dst src | .sha256msg2 dst src => do
    let a ← checkReadAvxRm env src; let b ← checkReadAvxRm env dst
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst
      (Taint.joinVal a b) (legacy := true)))
  | .sha256rnds2 dst src => do
    let a ← checkReadAvxRm env src; let b ← checkReadAvxRm env dst
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst
      (Taint.joinVal (Taint.joinVal a b) (env.zmm .mm0)) (legacy := true)))
  | .pshufd dst src _ => do
    let a ← checkReadAvxRm env src
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst a.toPubOrSec (legacy := true)))
  | .vprord dst src _ | .vpsrld dst src _ => do
    let a ← checkReadAvxRm env src
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst a.toPubOrSec))
  | .vmovIn n dst src => do
    let t ← checkReadRm env n src; some (.fall (env.setZmm dst.base t.toPubOrSec))
  | .vmovOut n dst src => do
    some (.fall (← checkWriteDst scrSizes frameBound env n dst (env.zmm src.base).toPubOrSec))
  | .vmovq dst src => some (.fall (env.setZmm dst.base (env.zmm src.base).toPubOrSec))
  | .vzeroupper => some (.fall { env with zmm := fun m => (env.zmm m).toPubOrSec })
  | .vpaddd dst src1 src2 => do
    let b ← checkReadAvxRm env src2; let a ← checkReadAvxRm env src1
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst (Taint.joinVal b a)))
  | .vpternlogd dst src2 src3 _ => do
    let c ← checkReadAvxRm env src3; let b ← checkReadAvxRm env src2
    let a ← checkReadAvxRm env dst
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst
      (Taint.joinVal (Taint.joinVal a b) c)))

/-- Single-instruction constant-time checker for `Kraken.X64.Instr` (requires `.W64` addr size). -/
@[expose] public def ctCheckInstr (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv) :
    _root_.Instr → Option InstrStepResult
  | .regular .W64 _ op => ctCheckOp scrSizes frameBound env op
  | .avx .W64 _ op => ctCheckAvxOp scrSizes frameBound env op
  | _ => none

/-! ## 2. AVX Operand & Instruction Soundness -/

section InstrSound
variable [Labels] {spTop sp₀ : BitVec 64} {depthOff : Int}
  {scrBases : List (BitVec 64)} {scrBufs : List (BitVec 64 × List UInt8)}
  {curRa : Int64} {frameBound : Nat} {env env' : CtEnv} {d₁ d₂ : MachineData}
  {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}

public theorem checkReadAvxRm_sound
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : AvxWidth} {rm : AvxRegOrMem w} {t : Taint}
    (hchk : checkReadAvxRm env rm = some t) (p : Std.Rco Int64) (ca : Bool := false)
    {ret₁ ret₂ : w.type → MachineData → Effects}
    (htr₁ : @AvxRegOrMem.interp w _ (.mk .W64) rm d₁ p ret₁ ca |> x64EffectsTrace tr₁ st₁')
    (htr₂ : @AvxRegOrMem.interp w _ (.mk .W64) rm d₂ p ret₂ ca |> x64EffectsTrace tr₂ st₂') :
    ∃ (pref tr₁' tr₂' : LeakTrace) (v₁ v₂ : w.type),
      tr₁ = pref ++ tr₁' ∧ tr₂ = pref ++ tr₂' ∧
      (t.isPub = true → v₁ = v₂) ∧
      x64EffectsTrace tr₁' st₁' (ret₁ v₁ d₁) ∧
      x64EffectsTrace tr₂' st₂' (ret₂ v₂ d₂) := by
  letI : AddressSize := .mk .W64
  cases rm with
  | avx r =>
    simp only [checkReadAvxRm, Option.some.injEq] at hchk; subst hchk
    refine ⟨[], tr₁, tr₂, d₁.zmms.get r, d₂.zmms.get r, rfl, rfl, fun hp => ?_, htr₁, htr₂⟩
    simp [RegZmms.get, hlow.2.1 r.base (toPubOrSec_pub_iff.mp hp)]
  | mem a =>
    simp only [checkReadAvxRm, bind, Option.bind] at hchk
    cases ha : checkAddr env a with
    | none => rw [ha] at hchk; cases hchk
    | some _ =>
      rw [ha] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨_, haddrEq⟩ := checkAddr_sound hlow ha p
      simp only [AvxRegOrMem.interp, BitVec.zeroExtend] at htr₁ htr₂
      change x64EffectsTrace tr₁ st₁' (d₁.loadAvx (a.interp d₁.regs p) w ret₁ ca) at htr₁
      change x64EffectsTrace tr₂ st₂' (d₂.loadAvx (a.interp d₂.regs p) w ret₂ ca) at htr₂
      rw [← haddrEq] at htr₂
      obtain ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hk1, hk2⟩ := loadAvx_trace_lockstep htr₁ htr₂
      exact ⟨accessEvents false (a.interp d₁.regs p) (UInt64.ofNat w.bytes), tr₁', tr₂',
        .ofInt _ i₁, .ofInt _ i₂, rfl, rfl, (fun hp => by cases hp), hk1, hk2⟩

public theorem checkWriteAvxDst_sound
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ p ∈ env.slots, CtEnv.slotInFrame frameBound p.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {w : AvxWidth} {dst : AvxDst w} {valT : Taint} {v₁ v₂ : w.type} (legacy : Bool)
    (hchk : checkWriteAvxDst (scrBufs.map (fun b => b.2.length)) frameBound env w dst valT legacy =
      some env')
    (hv : valT.isPub = true → v₁ = v₂)
    (p : Std.Rco Int64) (ca : Bool := false)
    {ret₁ ret₂ : MachineData → Effects}
    (htr₁ : x64EffectsTrace tr₁ st₁' (if legacy
      then @MachineData.setAvxLegacy w _ (.mk .W64) d₁ dst v₁ p ret₁ ca
      else @MachineData.setAvx w _ (.mk .W64) d₁ dst v₁ p ret₁ ca))
    (htr₂ : x64EffectsTrace tr₂ st₂' (if legacy
      then @MachineData.setAvxLegacy w _ (.mk .W64) d₂ dst v₂ p ret₂ ca
      else @MachineData.setAvx w _ (.mk .W64) d₂ dst v₂ p ret₂ ca)) :
    ∃ (pref tr₁' tr₂' : LeakTrace) (d₁' d₂' : MachineData),
      tr₁ = pref ++ tr₁' ∧ tr₂ = pref ++ tr₂' ∧
      CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env' d₁' d₂' ∧
      (∀ q ∈ env'.slots, CtEnv.slotInFrame frameBound q.1 = true) ∧
      CallerStackPres spTop depthOff d₁.dmem d₂.dmem d₁'.dmem d₂'.dmem ∧
      x64EffectsTrace tr₁' st₁' (ret₁ d₁') ∧
      x64EffectsTrace tr₂' st₂' (ret₂ d₂') := by
  letI : AddressSize := .mk .W64
  cases dst with
  | avx r =>
    simp only [checkWriteAvxDst, Option.some.injEq] at hchk; subst hchk
    cases legacy
    · simp only [Bool.false_eq_true, ↓reduceIte, MachineData.setAvx,
        MachineData.setAvxReg] at htr₁ htr₂
      refine ⟨[], tr₁, tr₂, { d₁ with zmms := d₁.zmms.set r v₁ },
        { d₂ with zmms := d₂.zmms.set r v₂ }, rfl, rfl, ?_, hslotsIn,
        CallerStackPres.refl _ _ _ _, htr₁, htr₂⟩
      cases r with
      | xmm m | ymm m | zmm m =>
        simpa [RegZmms.set, AvxReg.base] using ctLowEq_setZmm hlow m valT.toPubOrSec fun hp => by
          have heq := hv (toPubOrSec_pub_iff.mp hp); subst heq; rfl
    · simp only [↓reduceIte, MachineData.setAvxLegacy, MachineData.setAvxLegacyReg] at htr₁ htr₂
      refine ⟨[], tr₁, tr₂, { d₁ with zmms := d₁.zmms.setLegacy r v₁ },
        { d₂ with zmms := d₂.zmms.setLegacy r v₂ }, rfl, rfl, ?_, hslotsIn,
        CallerStackPres.refl _ _ _ _, htr₁, htr₂⟩
      cases r with
      | xmm m | ymm m =>
        simpa [RegZmms.setLegacy, AvxReg.base] using
          ctLowEq_setZmm hlow m (Taint.joinVal (env.zmm m) valT) fun hp => by
            obtain ⟨h1, h2⟩ := joinVal_pub_iff.mp hp; rw [hlow.2.1 m h1, hv h2]
      | zmm m =>
        simpa [RegZmms.setLegacy, AvxReg.base] using
          ctLowEq_setZmm hlow m (Taint.joinVal (env.zmm m) valT) fun hp =>
            hv (joinVal_pub_iff.mp hp).2
  | mem a =>
    simp only [checkWriteAvxDst, bind, Option.bind] at hchk
    cases ha : checkAddr env a with
    | none => rw [ha] at hchk; cases hchk
    | some addrT =>
      rw [ha] at hchk
      obtain ⟨haddrTv, haddrEq⟩ := checkAddr_sound hlow ha p
      have hst₁ : x64EffectsTrace tr₁ st₁' (d₁.storeAvx (a.interp d₁.regs p) v₁ ret₁ ca) := by
        cases legacy <;> simpa [MachineData.setAvx, MachineData.setAvxLegacy, BitVec.zeroExtend]
          using htr₁
      have hst₂ : x64EffectsTrace tr₂ st₂' (d₂.storeAvx (a.interp d₁.regs p) v₂ ret₂ ca) := by
        rw [haddrEq]; cases legacy <;>
          simpa [MachineData.setAvx, MachineData.setAvxLegacy, BitVec.zeroExtend] using htr₂
      obtain ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hl1, hl2, hk1, hk2⟩ := storeAvx_trace_lockstep hst₁ hst₂
      have hl1s : (Mem.loadInt d₁.dmem (a.interp d₁.regs p) w.bytes).isSome = true := by
        rw [hl1]; rfl
      have hl2s : (Mem.loadInt d₂.dmem (a.interp d₁.regs p) w.bytes).isSome = true := by
        rw [hl2]; rfl
      cases addrT with
      | spRel off =>
        dsimp only at hchk
        by_cases hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ 0
        · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
          subst hchk; rw [haddrTv.1] at hl1s hl2s hk1 hk2
          obtain ⟨hlow', hsin', hpres⟩ :=
            ctLowEq_killStackRange hspEq hdepth hslotsIn hlow hoff hl1s hl2s
          exact ⟨accessEvents true (a.interp d₁.regs p) (UInt64.ofNat w.bytes), tr₁', tr₂',
            _, _, rfl, rfl, hlow', hsin', hpres, hk1, hk2⟩
        · rw [decide_eq_false hoff] at hchk; cases hchk
      | scrPtr idx off =>
        obtain ⟨henv, hlow', hpres⟩ := checkWriteMem_scrPtr (v₁ := v₁.toInt) (v₂ := v₂.toInt)
          hspEq hdepth hdisjScr hslotsIn hlow (haddrEq ▸ haddrTv) hl1s hl2s hchk
        subst henv
        exact ⟨accessEvents true (a.interp d₁.regs p) (UInt64.ofNat w.bytes), tr₁', tr₂',
          _, _, rfl, rfl, hlow', hslotsIn, hpres, hk1, hk2⟩
      | pub | retAddr | sec => cases hchk

public theorem ctCheckAvxOp_sound {w : AvxWidth} {op : AvxOperation w} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckAvxOp (scrBufs.map (fun b => b.2.length)) frameBound env op = some res)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁'
      (@AvxOperation.interp _ (.mk .W64) w op p d₁ (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂'
      (@AvxOperation.interp _ (.mk .W64) w op p d₂ (fun d => .done ⟨d, p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  have h1 : ∀ (src : AvxRegOrMem w) (dst : AvxDst w) (legacy caR caW : Bool)
      (f : w.type → w.type) (usePub : Bool),
      (do let t ← checkReadAvxRm env src
          some (.fall (← checkWriteAvxDst (scrBufs.map (fun b => b.2.length)) frameBound env w dst
            (if usePub then t.toPubOrSec else t) legacy))) = some res →
      x64EffectsTrace tr₁ st₁' (src.interp d₁ p (checkAlign := caR) fun v d =>
        if legacy then
          d.setAvxLegacy dst (f v) p (checkAlign := caW) (fun d' => .done ⟨d', p.upper⟩)
        else d.setAvx dst (f v) p (checkAlign := caW) (fun d' => .done ⟨d', p.upper⟩)) →
      x64EffectsTrace tr₂ st₂' (src.interp d₂ p (checkAlign := caR) fun v d =>
        if legacy then
          d.setAvxLegacy dst (f v) p (checkAlign := caW) (fun d' => .done ⟨d', p.upper⟩)
        else d.setAvx dst (f v) p (checkAlign := caW) (fun d' => .done ⟨d', p.upper⟩)) →
      tr₁ = tr₂ ∧
        StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
    intro src dst legacy caR caW f usePub hc h1' h2'
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨t, hr, env', hw, rfl⟩ := hc
    obtain ⟨_, _, _, v1, v2, rfl, rfl, hv, hk1, hk2⟩ := checkReadAvxRm_sound hlow hr p caR h1' h2'
    have hfEq : (if usePub then t.toPubOrSec else t).isPub = true → f v1 = f v2 := fun hp => by
      rw [hv (by cases usePub <;> simpa [toPubOrSec_pub_iff] using hp)]
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteAvxDst_sound hspEq hdepth hdisjScr hslotsIn hlow legacy hw hfEq p caW hk1 hk2
    obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩
  have h2 : ∀ (src1 src2 : AvxRegOrMem w) (dst : AvxDst w) (legacy ca1 ca2 : Bool)
      (f : w.type → w.type → w.type),
      (do let a ← checkReadAvxRm env src1; let b ← checkReadAvxRm env src2
          some (.fall (← checkWriteAvxDst (scrBufs.map (fun b => b.2.length)) frameBound env w dst
            (Taint.joinVal a b) legacy))) = some res →
      x64EffectsTrace tr₁ st₁' (src1.interp d₁ p (checkAlign := ca1) fun a d =>
        src2.interp d p (checkAlign := ca2) fun b d =>
          if legacy then d.setAvxLegacy dst (f a b) p (fun d' => .done ⟨d', p.upper⟩)
          else d.setAvx dst (f a b) p (fun d' => .done ⟨d', p.upper⟩)) →
      x64EffectsTrace tr₂ st₂' (src1.interp d₂ p (checkAlign := ca1) fun a d =>
        src2.interp d p (checkAlign := ca2) fun b d =>
          if legacy then d.setAvxLegacy dst (f a b) p (fun d' => .done ⟨d', p.upper⟩)
          else d.setAvx dst (f a b) p (fun d' => .done ⟨d', p.upper⟩)) →
      tr₁ = tr₂ ∧
        StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
    intro src1 src2 dst legacy ca1 ca2 f hc h1' h2'
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨ta, hr1, tb, hr2, env', hw, rfl⟩ := hc
    obtain ⟨_, _, _, a1, a2, rfl, rfl, ha, hk1, hk2⟩ := checkReadAvxRm_sound hlow hr1 p ca1 h1' h2'
    obtain ⟨_, _, _, b1, b2, rfl, rfl, hb, hk1', hk2'⟩ :=
      checkReadAvxRm_sound hlow hr2 p ca2 hk1 hk2
    have hfEq : (Taint.joinVal ta tb).isPub = true → f a1 b1 = f a2 b2 := fun hp => by
      obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hp; rw [ha hpa, hb hpb]
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteAvxDst_sound hspEq hdepth hdisjScr hslotsIn hlow legacy hw hfEq p false hk1' hk2'
    obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩
  cases op with
  | addps _ _ | subps _ _ => simp [ctCheckAvxOp] at hchk
  | movups dst src | movdqu dst src => exact h1 src dst true false false id false hchk htr₁ htr₂
  | vmovups dst src | vmovdqu dst src | vmovdqu32 dst src =>
    exact h1 src dst false false false id false hchk htr₁ htr₂
  | movaps dst src | movdqa dst src => exact h1 src dst true true true id false hchk htr₁ htr₂
  | vmovdqa32 dst src => exact h1 src dst false true true id false hchk htr₁ htr₂
  | paddd dst src =>
    exact h2 src dst dst true true false
      (fun a b => BitVec.packedBinOp 32 (· + ·) b a) hchk htr₁ htr₂
  | pshufb dst src =>
    exact h2 src dst dst true true false (fun m a => a.shuffleBytes m) hchk htr₁ htr₂
  | palignr dst src imm =>
    exact h2 src dst dst true true false
      (fun lo hi => hi.alignBytes lo ((imm.interp! p).toBitVec.take 8)) hchk htr₁ htr₂
  | pblendw dst src imm =>
    exact h2 src dst dst true true false
      (fun b a => a.blendWords b ((imm.interp! p).toBitVec.take 8)) hchk htr₁ htr₂
  | sha256msg1 dst src =>
    exact h2 src dst dst true true false
      (fun w4 w0 => (Sha256.msg1 (w0.setWidth 128) (w4.setWidth 128)).setWidth _) hchk htr₁ htr₂
  | sha256msg2 dst src =>
    exact h2 src dst dst true true false
      (fun ww s => (Sha256.msg2 (s.setWidth 128) (ww.setWidth 128)).setWidth _) hchk htr₁ htr₂
  | pshufd dst src imm =>
    exact h1 src dst true true false
      (fun a => a.shuffleDwords ((imm.interp! p).toBitVec.take 8)) true hchk htr₁ htr₂
  | vprord dst src imm =>
    exact h1 src dst false false false
      (fun a => a.mapLanes 32 (·.rotateRight (((imm.interp! p).toBitVec.take 8).toNat % 32)))
      true hchk htr₁ htr₂
  | vpsrld dst src imm =>
    exact h1 src dst false false false
      (fun a => a.mapLanes 32 (fun x =>
        if ((imm.interp! p).toBitVec.take 8).toNat < 32 then
          x >>> ((imm.interp! p).toBitVec.take 8).toNat else 0#32)) true hchk htr₁ htr₂
  | vpaddd dst src1 src2 =>
    exact h2 src2 src1 dst false false false
      (fun b a => BitVec.packedBinOp 32 (· + ·) a b) hchk htr₁ htr₂
  | sha256rnds2 dst src =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    simp only [ctCheckAvxOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hr1, tb, hr2, env', hw, rfl⟩ := hchk
    obtain ⟨_, _, _, a1, a2, rfl, rfl, ha, hk1, hk2⟩ :=
      checkReadAvxRm_sound hlow hr1 p true htr₁ htr₂
    obtain ⟨_, _, _, b1, b2, rfl, rfl, hb, hk1', hk2'⟩ :=
      checkReadAvxRm_sound hlow hr2 p false hk1 hk2
    let v1 : w.type := (_root_.Sha256.rounds2
      (b1.setWidth 128) (a1.setWidth 128) (d₁.zmms.get (.xmm .mm0))).setWidth _
    let v2 : w.type := (_root_.Sha256.rounds2
      (b2.setWidth 128) (a2.setWidth 128) (d₂.zmms.get (.xmm .mm0))).setWidth _
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteAvxDst_sound (v₁ := v1) (v₂ := v2)
        (ret₁ := fun d => .done ⟨d, p.upper⟩) (ret₂ := fun d => .done ⟨d, p.upper⟩)
        hspEq hdepth hdisjScr hslotsIn hlow true hw
        (fun hp => by
          obtain ⟨hab, hk⟩ := joinVal_pub_iff.mp hp; obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hab
          simp [v1, v2, ha hpa, hb hpb, RegZmms.get, AvxReg.base, hlow.2.1 .mm0 hk])
        p false hk1' hk2'
    obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩
  | vmovIn n dst src =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    simp only [ctCheckAvxOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨t, hr, rfl⟩ := hchk
    obtain ⟨_, _, _, v1, v2, rfl, rfl, hv, hd1, hd2⟩ := checkReadRm_sound hlow hr p htr₁ htr₂
    have hlow' : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa (env.setZmm dst.base t.toPubOrSec)
        (d₁.setAvxReg dst (v1.zeroExtend _)) (d₂.setAvxReg dst (v2.zeroExtend _)) := by
      cases dst with
      | xmm m | ymm m | zmm m =>
        simpa [MachineData.setAvxReg, RegZmms.set, AvxReg.base] using
          ctLowEq_setZmm hlow m t.toPubOrSec fun hp => by
            rw [hv.eq_of_isPub (toPubOrSec_pub_iff.mp hp)]
    obtain ⟨heq, hpost⟩ := step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hslotsIn
      (CallerStackPres.refl _ _ _ _) hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | vmovOut n dst src =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    simp only [ctCheckAvxOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨env', hw, rfl⟩ := hchk
    have hv := TaintValW.of_eq (sp₀ := sp₀) (scrBases := scrBufs.map Prod.fst) (curRa := curRa)
      (v₁ := (d₁.zmms.get src).take n.bits) (v₂ := (d₂.zmms.get src).take n.bits)
      (toPubOrSec_eq_pub_or_sec (env.zmm src.base)) fun hp => by
        simp [RegZmms.get, hlow.2.1 src.base (toPubOrSec_pub_iff.mp hp)]
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteDst_sound hspEq hdepth hdisjScr hslotsIn hlow hw hv p htr₁ htr₂
    obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩
  | vmovq dst src =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    simp only [ctCheckAvxOp, Option.some.injEq] at hchk; subst hchk
    have hlow' : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
        (env.setZmm dst.base (env.zmm src.base).toPubOrSec)
        (d₁.setAvxReg dst (((d₁.zmms.get src).take 64).zeroExtend _))
        (d₂.setAvxReg dst (((d₂.zmms.get src).take 64).zeroExtend _)) := by
      cases dst with
      | xmm m | ymm m | zmm m =>
        simpa [MachineData.setAvxReg, RegZmms.set, AvxReg.base] using
          ctLowEq_setZmm hlow m (env.zmm src.base).toPubOrSec fun hp => by
            simp [RegZmms.get, hlow.2.1 src.base (toPubOrSec_pub_iff.mp hp)]
    exact step_done_fall hlow' hslotsIn (CallerStackPres.refl _ _ _ _) htr₁ htr₂
  | vzeroupper =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    simp only [ctCheckAvxOp, Option.some.injEq] at hchk; subst hchk
    have hlow' : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
        { env with zmm := fun m => (env.zmm m).toPubOrSec }
        { d₁ with zmms := d₁.zmms.zeroUpper } { d₂ with zmms := d₂.zmms.zeroUpper } := by
      refine ⟨hlow.1, fun m hp => ?_, hlow.2.2.1, hlow.2.2.2.1, hlow.2.2.2.2⟩
      have hzu : ∀ (rs : List RegMm) (z₁ z₂ : RegZmms), z₁.get512 m = z₂.get512 m →
          (rs.foldl (fun s r =>
            s.set512 r (((s.get512 r).take 128).zeroExtend 512)) z₁).get512 m =
          (rs.foldl (fun s r =>
            s.set512 r (((s.get512 r).take 128).zeroExtend 512)) z₂).get512 m := by
        intro rs; induction rs with
        | nil => intro _ _ hz; exact hz
        | cons r rest ih =>
          intro z₁ z₂ hz; apply ih; simp only [regZmms_get512_set512]
          by_cases hmr : m = r
          · subst hmr; simp [hz]
          · simp [regMm_beq_false hmr, hz]
      exact hzu _ d₁.zmms d₂.zmms (hlow.2.1 m (toPubOrSec_pub_iff.mp hp))
    exact step_done_fall hlow' hslotsIn (CallerStackPres.refl _ _ _ _) htr₁ htr₂
  | vpternlogd dst src2 src3 imm =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    simp only [ctCheckAvxOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨tc, hr3, tb, hr2, ta, hr1, env', hw, rfl⟩ := hchk
    obtain ⟨_, _, _, c1, c2, rfl, rfl, hc, hk1, hk2⟩ :=
      checkReadAvxRm_sound hlow hr3 p false htr₁ htr₂
    obtain ⟨_, _, _, b1, b2, rfl, rfl, hb, hk1', hk2'⟩ :=
      checkReadAvxRm_sound hlow hr2 p false hk1 hk2
    obtain ⟨_, _, _, a1, a2, rfl, rfl, ha, hk1'', hk2''⟩ :=
      checkReadAvxRm_sound hlow hr1 p false hk1' hk2'
    let v1 : w.type := BitVec.ternaryLogic a1 b1 c1 ((imm.interp! p).toBitVec.take 8)
    let v2 : w.type := BitVec.ternaryLogic a2 b2 c2 ((imm.interp! p).toBitVec.take 8)
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteAvxDst_sound (v₁ := v1) (v₂ := v2)
        (ret₁ := fun d => .done ⟨d, p.upper⟩) (ret₂ := fun d => .done ⟨d, p.upper⟩)
        hspEq hdepth hdisjScr hslotsIn hlow false hw
        (fun hp => by
          obtain ⟨hab, hpc⟩ := joinVal_pub_iff.mp hp; obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hab
          simp [v1, v2, ha hpa, hb hpb, hc hpc])
        p false hk1'' hk2''
    obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩

/-! ## 3. Regular-Operation Soundness Dispatcher (`ctCheckOp_sound`) -/

private theorem ctCheckMul1_sound {w : Width} {src : RegOrMem w} {res : InstrStepResult}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : (do
      let b ← checkReadRm env w src; let j := Taint.joinVal (env.readReg (.low .rax w)) b
      let env1 := if w == .W8 then env.writeReg (.low .rax .W16) j
        else (env.writeReg (.low .rax w) j).writeReg (.low .rdx w) j
      some (.fall { env1 with flags := .sec })) = some res)
    (p : Std.Rco Int64) (isSigned : Bool)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w
      (if isSigned then .imul1 src else .mul src) p d₁
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w
      (if isSigned then .imul1 src else .mul src) p d₂
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
  obtain ⟨tb, hs, rfl⟩ := hchk
  let j := Taint.joinVal (env.readReg (.low .rax w)) tb
  have hjps := joinVal_eq_pub_or_sec (env.readReg (.low .rax w)) tb
  cases isSigned <;> (
    dsimp only [Bool.false_eq_true, ↓reduceIte, Operation.interp] at htr₁ htr₂
    obtain ⟨_, _, _, _, _, rfl, rfl, hb, hk1, hk2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
    rcases hk1 with ⟨_, _, _, _, rfl, rfl⟩; rcases hk2 with ⟨_, _, _, _, rfl, rfl⟩
    cases w with
    | W8 =>
      have h8 : (Width.W8 == Width.W8) = true := rfl
      refine ⟨rfl, rfl, rfl, ?_, by simpa only [h8, ↓reduceIte, slots_writeReg] using hslotsIn,
        CallerStackPres.refl _ _ _ _⟩
      simp only [h8, ↓reduceIte]
      exact ctLowEq_setFlags (ctLowEq_writeReg hlow (.low .rax .W16) (t := j)
        (TaintValW.of_eq hjps fun hp => by
          obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hp
          rw [reg64s_get_eq_of_taint hlow (.low .rax .W8) hpa, hb.eq_of_isPub hpb]))
        .sec (fun h => by cases h)
    | W16 | W32 | W64 =>
      have hne : (Width.W16 == Width.W8) = false ∧ (Width.W32 == Width.W8) = false ∧
        (Width.W64 == Width.W8) = false := ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, ?_,
        by simpa only [hne, Bool.false_eq_true, ↓reduceIte, slots_writeReg] using hslotsIn,
        CallerStackPres.refl _ _ _ _⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ctLowEq_setFlags (ctLowEq_writeReg
        (ctLowEq_writeReg hlow (.low .rax _) (t := j)
          (TaintValW.of_eq hjps fun hp => by
            obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hp
            rw [reg64s_get_eq_of_taint hlow (.low .rax _) hpa, hb.eq_of_isPub hpb]))
        (.low .rdx _) (t := j)
          (TaintValW.of_eq hjps fun hp => by
            obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hp
            rw [reg64s_get_eq_of_taint hlow (.low .rax _) hpa, hb.eq_of_isPub hpb]))
        .sec (fun h => by cases h))

/-- Main regular-operation soundness dispatcher (`cases op`, zero `opGroup`). -/
public theorem ctCheckOp_sound {w : Width} {op : Operation w} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : ctCheckOp (scrBufs.map (fun b => b.2.length)) frameBound env op = some res)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operation.interp _ (.mk .W64) w op p d₁
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operation.interp _ (.mk .W64) w op p d₂
      (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  cases op with
  | cld | std | movs _ | stos _ | div _ | idiv _ => simp [ctCheckOp] at hchk
  | add _ _ => exact ctCheckAdd_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p htr₁ htr₂
  | sub _ _ => exact ctCheckSub_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p htr₁ htr₂
  | xor _ _ => exact ctCheckXor_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p htr₁ htr₂
  | push _ => exact ctCheckPush_sound hspEq hdepth hslotsIn hlow hchk p htr₁ htr₂
  | pop _ => exact ctCheckPop_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p htr₁ htr₂
  | call _ => exact ctCheckCall_sound hspEq hdepth hslotsIn hlow hchk p htr₁ htr₂
  | ret => exact ctCheckRet_sound hlow hchk p htr₁ htr₂
  | mul _ => exact ctCheckMul1_sound hslotsIn hlow hchk p false htr₁ htr₂
  | imul1 _ => exact ctCheckMul1_sound hslotsIn hlow hchk p true htr₁ htr₂
  | mov dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨t, hs, env', hw, rfl⟩ := hchk
    obtain ⟨_, _, _, _, _, rfl, rfl, hv, hk1, hk2⟩ := checkReadOpd_sound hlow hs p htr₁ htr₂
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteDst_sound hspEq hdepth hdisjScr hslotsIn hlow hw hv p hk1 hk2
    obtain ⟨heq, hpost⟩ :=
      step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | movsx dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨t, hs, env', hw, rfl⟩ := hchk
    exact sound_unary_rm_dst (fT := env.flags) hspEq hdepth hdisjScr hslotsIn hlow hs hw
      (fun v s => (v.signExtend w.bits, s)) (fun _ _ _ _ ha hfl =>
        ⟨TaintValW.of_eq (toPubOrSec_eq_pub_or_sec t) fun hp => by
          rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)], hfl⟩) p htr₁ htr₂
  | movzx dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨t, hs, env', hw, rfl⟩ := hchk
    exact sound_unary_rm_dst (fT := env.flags) hspEq hdepth hdisjScr hslotsIn hlow hs hw
      (fun v s => (v.zeroExtend w.bits, s)) (fun _ _ _ _ ha hfl =>
        ⟨TaintValW.of_eq (toPubOrSec_eq_pub_or_sec t) fun hp => by
          rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)], hfl⟩) p htr₁ htr₂
  | not dst =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hd, env', hw, rfl⟩ := hchk
    exact sound_unary_rm_dst (fT := env.flags) hspEq hdepth hdisjScr hslotsIn hlow hd hw
      (fun a s => (~~~a, s)) (fun _ _ _ _ ha hfl =>
        ⟨TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp => by
          rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)], hfl⟩) p htr₁ htr₂
  | inc dst =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hd, env', hw, rfl⟩ := hchk
    exact sound_unary_rm_dst hspEq hdepth hdisjScr hslotsIn hlow hd hw
      (fun a s => (a + 1, StatusFlags.from_result (a + 1)
        { cf := s.cf, af := ((a + 1).take 4).unsigned != (a.take 4).unsigned + 1,
          of := (a + 1).signed != a.signed + 1 }))
      (fun _ _ _ _ ha hfl => ⟨TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp => by
        rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)], fun hp => by
        obtain ⟨hpa, hpf⟩ := joinVal_pub_iff.mp hp
        rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hpa), (hfl hpf).1]
        exact flagsLowEq_from_result rfl rfl rfl⟩) p htr₁ htr₂
  | dec dst =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hd, env', hw, rfl⟩ := hchk
    exact sound_unary_rm_dst hspEq hdepth hdisjScr hslotsIn hlow hd hw
      (fun a s => (a - 1, StatusFlags.from_result (a - 1)
        { cf := s.cf, af := ((a - 1).take 4).unsigned != (a.take 4).unsigned - 1,
          of := (a - 1).signed != a.signed - 1 }))
      (fun _ _ _ _ ha hfl => ⟨TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp => by
        rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)], fun hp => by
        obtain ⟨hpa, hpf⟩ := joinVal_pub_iff.mp hp
        rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hpa), (hfl hpf).1]
        exact flagsLowEq_from_result rfl rfl rfl⟩) p htr₁ htr₂
  | neg dst =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hd, env', hw, rfl⟩ := hchk
    exact sound_unary_rm_dst hspEq hdepth hdisjScr hslotsIn hlow hd hw
      (fun a _ => (-a, StatusFlags.from_result (-a)
        { cf := a != 0, af := a.take 4 != 0, of := (-a).signed != -a.signed }))
      (fun _ _ _ _ ha _ => ⟨TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp => by
        rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)], fun hp => by
        obtain ⟨hpa, _⟩ := joinVal_pub_iff.mp hp
        rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hpa)]
        exact flagsLowEq_from_result rfl rfl rfl⟩) p htr₁ htr₂
  | setcc cc dst =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨env', hw, rfl⟩ := hchk
    have hv := TaintValW.of_eq (sp₀ := sp₀) (scrBases := scrBufs.map Prod.fst) (curRa := curRa)
      (v₁ := BitVec.ofNat w.bits (cc.interp d₁.status).toNat)
      (v₂ := BitVec.ofNat w.bits (cc.interp d₂.status).toNat) (toPubOrSec_eq_pub_or_sec _)
      fun hp => by rw [condCode_interp_eq_of_flagsLowEq (hlow.2.2.1 (toPubOrSec_pub_iff.mp hp)) cc]
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteDst_sound hspEq hdepth hdisjScr hslotsIn hlow hw hv p htr₁ htr₂
    obtain ⟨heq, hpost⟩ :=
      step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | cmovcc cc dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨sT, hs, rfl⟩ := hchk
    obtain ⟨_, _, _, v1, v2, rfl, rfl, hv, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
    have hres : TaintValW sp₀ (scrBufs.map Prod.fst) curRa
        (if env.flags.isPub then Taint.join (env.readReg dst) sT else .sec)
        (if cc.interp d₁.status then v1 else d₁.regs.get dst)
        (if cc.interp d₂.status then v2 else d₂.regs.get dst) := by
      by_cases hf : env.flags.isPub = true
      · simp only [hf, ↓reduceIte]; rw [condCode_interp_eq_of_flagsLowEq (hlow.2.2.1 hf) cc]
        have hdt := ctLowEq_readReg_taintValW hlow dst
        split
        · cases w with
          | W64 => exact hv.mono (taint_le_join_right _ _)
          | W32 | W16 | W8 => exact fun hp => hv (taint_isPub_join_right hp)
        · cases w with
          | W64 => exact hdt.mono (taint_le_join_left _ _)
          | W32 | W16 | W8 => exact fun hp => hdt (taint_isPub_join_left hp)
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        cases w <;> simp [TaintValW, TaintVal, Taint.isPub]
    obtain ⟨heq, hpost⟩ := step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂)
      (ctLowEq_writeReg hlow dst hres) (by rw [slots_writeReg]; exact hslotsIn)
      (CallerStackPres.refl _ _ _ _) hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | lea dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst ?_,
      by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
    match ha : checkAddr env src with
    | none => cases w <;> simp [TaintValW, TaintVal, Taint.isPub]
    | some addrT =>
      obtain ⟨htv, heq⟩ := checkAddr_sound hlow ha p
      cases w with
      | W64 =>
        have hz : ∀ x : BitVec 64, x.zeroExtend 64 = x :=
          fun _ => BitVec.eq_of_toNat_eq (by simp)
        simpa [TaintValW, hz] using htv
      | W32 | W16 | W8 => simp [TaintValW, heq]
  | adc dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hs, tb, hd, env', hw, rfl⟩ := hchk
    exact sound_binop_opd_rm hspEq hdepth hdisjScr hslotsIn hlow hs hd
      (joinVal_eq_pub_or_sec _ _) hw
      (fun a b s => let c := s.cf; let v := a + b + c
        (v, StatusFlags.from_result v {
          cf := v.unsigned != a.unsigned + b.unsigned + c,
          af := (v.take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned + c,
          of := v.signed != a.signed + b.signed + c }))
      (fun _ _ _ _ _ _ ha hb hfl hp => by
        obtain ⟨hab, hpf⟩ := joinVal_pub_iff.mp hp
        obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hab
        rw [ha.eq_of_isPub hpa, hb.eq_of_isPub hpb, (hfl hpf).1]
        exact ⟨rfl, flagsLowEq_from_result rfl rfl rfl⟩) p htr₁ htr₂
  | sbb dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hs, tb, hd, env', hw, rfl⟩ := hchk
    exact sound_binop_opd_rm hspEq hdepth hdisjScr hslotsIn hlow hs hd
      (joinVal_eq_pub_or_sec _ _) hw
      (fun a b s => let c := s.cf; let v := b - a - c
        (v, StatusFlags.from_result v {
          cf := v.unsigned != b.unsigned - a.unsigned - c,
          af := (v.take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned - c,
          of := v.signed != b.signed - a.signed - c }))
      (fun _ _ _ _ _ _ ha hb hfl hp => by
        obtain ⟨hab, hpf⟩ := joinVal_pub_iff.mp hp
        obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hab
        rw [ha.eq_of_isPub hpa, hb.eq_of_isPub hpb, (hfl hpf).1]
        exact ⟨rfl, flagsLowEq_from_result rfl rfl rfl⟩) p htr₁ htr₂
  | adcx dst src | adox dst src =>
    dsimp only [Operation.interp, Reg.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hs, rfl⟩ := hchk
    obtain ⟨_, _, _, _, _, rfl, rfl, ha, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
    rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
    let j := Taint.joinVal (Taint.joinVal ta (env.readReg dst)) env.flags
    refine ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg hlow dst (t := j)
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨hab, hpf⟩ := joinVal_pub_iff.mp hp; obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hab
        rcases hlow.2.2.1 hpf with ⟨hcf, _, _, _, hof⟩
        rw [ha.eq_of_isPub hpa, reg64s_get_eq_of_taint hlow dst hpb]
        first | rw [hcf] | rw [hof])) j fun hp => by
          obtain ⟨hab, hpf⟩ := joinVal_pub_iff.mp hp; obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hab
          rcases hlow.2.2.1 hpf with ⟨hcf, hpf', hzf, hsf, hof⟩
          rw [ha.eq_of_isPub hpa, reg64s_get_eq_of_taint hlow dst hpb]
          first | (rw [hcf]; exact ⟨rfl, hpf', hzf, hsf, hof⟩)
                | (rw [hof]; exact ⟨hcf, hpf', hzf, hsf, rfl⟩),
      by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | cmp a b | test a b =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, ha', tb, hb', rfl⟩ := hchk
    obtain ⟨_, _, _, _, _, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow ha' p htr₁ htr₂
    obtain ⟨_, _, _, _, _, rfl, rfl, hb, hd1, hd2⟩ := checkReadOpd_sound hlow hb' p hk1 hk2
    first | (rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩)
          | (rcases hd1 with ⟨_, rfl, rfl⟩; rcases hd2 with ⟨_, rfl, rfl⟩)
    refine ⟨rfl, rfl, rfl, ctLowEq_setFlags hlow (Taint.joinVal ta tb) fun hp => ?_,
      hslotsIn, CallerStackPres.refl _ _ _ _⟩
    obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hp
    rw [ha.eq_of_isPub hpa, hb.eq_of_isPub hpb]; exact flagsLowEq_from_result rfl rfl rfl
  | mulx rHi rLo src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hs, rfl⟩ := hchk
    obtain ⟨_, _, _, _, _, rfl, rfl, ha, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
    rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
    let j := Taint.joinVal ta (env.readReg (.low .rdx w))
    refine ⟨rfl, rfl, rfl, ctLowEq_writeReg (ctLowEq_writeReg hlow rLo (t := j)
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hp
        rw [ha.eq_of_isPub hpa, reg64s_get_eq_of_taint hlow (.low .rdx w) hpb])) rHi (t := j)
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hp
        rw [ha.eq_of_isPub hpa, reg64s_get_eq_of_taint hlow (.low .rdx w) hpb]),
      by rw [slots_writeReg, slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | imul dstOpt src1 src2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hs1, tb, hs2, env', hw, rfl⟩ := hchk
    obtain ⟨_, _, _, a1, a2, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow hs1 p htr₁ htr₂
    obtain ⟨_, _, _, b1, b2, rfl, rfl, hb, hk1', hk2'⟩ := checkReadOpd_sound hlow hs2 p hk1 hk2
    have hv := TaintValW.of_eq (sp₀ := sp₀) (scrBases := scrBufs.map Prod.fst)
      (curRa := curRa) (v₁ := a1 * b1) (v₂ := a2 * b2) (joinVal_eq_pub_or_sec ta tb) fun hp => by
        obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hp
        rw [ha.eq_of_isPub hpa, hb.eq_of_isPub hpb]
    cases dstOpt <;> (
      obtain ⟨_, _, _, _, _, rfl, rfl, hlow1, hsin', hpres, hu1, hu2⟩ :=
        checkWriteDst_sound hspEq hdepth hdisjScr hslotsIn hlow hw hv p hk1' hk2'
      rcases hu1 with ⟨_, _, _, _, rfl, rfl⟩; rcases hu2 with ⟨_, _, _, _, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_setFlags hlow1 .sec (fun h => by cases h), hsin', hpres⟩)
  | and dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hd, tb, hs, env', hw, rfl⟩ := hchk
    exact sound_binop_rm_opd hspEq hdepth hdisjScr hslotsIn hlow hd hs hw (· &&& ·) p htr₁ htr₂
  | or dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hd, tb, hs, env', hw, rfl⟩ := hchk
    exact sound_binop_rm_opd hspEq hdepth hdisjScr hslotsIn hlow hd hs hw (· ||| ·) p htr₁ htr₂
  | shl dst cnt | shr dst cnt | sar dst cnt | rol dst cnt | ror dst cnt =>
    dsimp only [Operation.interp] at htr₁ htr₂
    refine ctCheckShift5_sound hspEq hdepth hdisjScr hslotsIn hlow hchk _ p ?_ htr₁ htr₂
    intro ta a1 a2 t1 t2 hcnt ha hk1 hk2
    rw [← hcnt] at hk2; generalize cnt.interpMasked d₁ p w = c at hk1 hk2
    by_cases hc0 : (c == 0) = true
    · simp only [hc0, ↓reduceIte] at hk1 hk2
      exact ⟨d₁.status, d₂.status, a1, a2,
        fun hp => ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp), hk1, hk2⟩
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hk1 hk2
      first
        | (rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
           by_cases hlt : c < w.bits <;> by_cases h1c : (c == 1) = true <;>
             simp only [hlt, h1c, ↓reduceIte, Bool.false_eq_true] at hk1 hk2
           all_goals try (rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩)
           all_goals try (rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩)
           all_goals exact ⟨_, _, _, _, fun hp => by
             rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)], hk1, hk2⟩)
        | (by_cases h1c : (c == 1) = true <;>
             simp only [h1c, ↓reduceIte, Bool.false_eq_true] at hk1 hk2
           all_goals try (rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩)
           all_goals exact ⟨_, _, _, _, fun hp => by
             rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)], hk1, hk2⟩)
  | rcl dst cnt =>
    dsimp only [Operation.interp] at htr₁ htr₂
    exact ctCheckRcl_sound hspEq hdepth hdisjScr hslotsIn hlow hchk BitVec.rotateLeft p htr₁ htr₂
  | rcr dst cnt =>
    dsimp only [Operation.interp] at htr₁ htr₂
    exact ctCheckRcl_sound hspEq hdepth hdisjScr hslotsIn hlow hchk BitVec.rotateRight p htr₁ htr₂
  | shld dst src cnt =>
    dsimp only [Operation.interp, Reg.interp] at htr₁ htr₂
    exact ctCheckShld_sound hspEq hdepth hdisjScr hslotsIn hlow hchk
      (fun a b c => (((a.append b) <<< c).drop w.bits).setWidth _)
      (fun a c => (a <<< (c - 1)).msb) p htr₁ htr₂
  | shrd dst src cnt =>
    dsimp only [Operation.interp, Reg.interp] at htr₁ htr₂
    exact ctCheckShld_sound hspEq hdepth hdisjScr hslotsIn hlow hchk
      (fun a b c => (((b.append a) >>> c).take w.bits).setWidth _)
      (fun a c => a.getLsbD (c - 1)) p htr₁ htr₂
  | bswap dst =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    cases w with
    | W8 | W16 =>
      rcases htr₁ with ⟨_, rfl, rfl⟩; rcases htr₂ with ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (by simp [TaintValW, Taint.isPub]),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
    | W32 | W64 =>
      rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec _)
        fun hp => by rw [reg64s_get_eq_of_taint hlow dst (toPubOrSec_pub_iff.mp hp)]),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | lzcnt dst src | tzcnt dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hs, rfl⟩ := hchk
    cases w with
    | W8 =>
      rcases htr₁ with ⟨_, _, rfl, rfl⟩; rcases htr₂ with ⟨_, _, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg hlow dst (t := .sec)
        (by simp [TaintValW, Taint.isPub])) .sec (fun h => by cases h),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
    | W16 | W32 | W64 =>
      obtain ⟨_, _, _, _, _, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
      rcases hk1 with ⟨_, _, _, _, rfl, rfl⟩; rcases hk2 with ⟨_, _, _, _, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg hlow dst (t := ta.toPubOrSec)
        (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp => by
          rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)])) .sec (fun h => by cases h),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | popcnt dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hs, rfl⟩ := hchk
    cases w with
    | W8 =>
      rcases htr₁ with ⟨_, _, rfl, rfl⟩; rcases htr₂ with ⟨_, _, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg hlow dst (t := .sec)
        (by simp [TaintValW, Taint.isPub])) .sec (fun h => by cases h),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
    | W16 | W32 | W64 =>
      obtain ⟨_, _, _, _, _, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
      rcases hk1 with ⟨rfl, rfl⟩; rcases hk2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg hlow dst (t := ta.toPubOrSec)
        (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp => by
          rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)])) ta.toPubOrSec (fun hp => by
            rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | shlx dst src1 src2 | shrx dst src1 src2 | sarx dst src1 src2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hs, rfl⟩ := hchk
    cases w with
    | W8 | W16 =>
      rcases htr₁ with ⟨_, rfl, rfl⟩; rcases htr₂ with ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (by simp [TaintValW, Taint.isPub]),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
    | W32 | W64 =>
      obtain ⟨_, _, _, _, _, rfl, rfl, ha, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
      rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (t := Taint.joinVal ta (env.readReg src2))
        (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
          obtain ⟨hpa, hpb⟩ := joinVal_pub_iff.mp hp
          rw [ha.eq_of_isPub hpa, reg64s_get_eq_of_taint hlow src2 hpb]),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | rorx dst src _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
    obtain ⟨ta, hs, rfl⟩ := hchk
    cases w with
    | W8 | W16 =>
      rcases htr₁ with ⟨_, rfl, rfl⟩; rcases htr₂ with ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (by simp [TaintValW, Taint.isPub]),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
    | W32 | W64 =>
      obtain ⟨_, _, _, _, _, rfl, rfl, ha, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
      rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (t := ta.toPubOrSec)
        (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp => by
          rw [ha.eq_of_isPub (toPubOrSec_pub_iff.mp hp)]),
        by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | jcc cc tgt =>
    dsimp only [Operation.interp] at htr₁ htr₂; simp only [ctCheckOp] at hchk
    by_cases hf : env.flags.isPub = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
      rw [← condCode_interp_eq_of_flagsLowEq (hlow.2.2.1 hf) cc] at htr₂
      cases hc : cc.interp d₁.status
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at htr₁ htr₂
        rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
        exact ⟨rfl, Or.inr ⟨rfl, rfl, hlow, hslotsIn⟩, CallerStackPres.refl _ _ _ _⟩
      · simp only [hc, ↓reduceIte] at htr₁ htr₂
        rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
        exact ⟨rfl, Or.inl ⟨rfl, rfl, hlow, hslotsIn⟩, CallerStackPres.refl _ _ _ _⟩
    · simp [show env.flags.isPub = false by cases h : env.flags.isPub <;> simp_all] at hchk
  | jmp tgt =>
    dsimp only [Operation.interp] at htr₁ htr₂
    cases tgt with
    | reg _ | mem _ => simp [ctCheckOp] at hchk
    | rel c =>
      simp only [ctCheckOp, bind, Option.bind_eq_some_iff, Option.some.injEq] at hchk
      obtain ⟨lbl, hl, rfl⟩ := hchk
      simp only [RelRegOrMem.interp, relTargetLabel_interp hl,
        Int64.ofBitVec_toBitVec] at htr₁ htr₂
      rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, hlow, hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | nop _ | nopalign _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    simp only [ctCheckOp, Option.some.injEq] at hchk; subst hchk
    exact step_done_fall hlow hslotsIn (CallerStackPres.refl _ _ _ _) htr₁ htr₂
  | prefetch _ _ =>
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
    (htr₁ : x64EffectsTrace tr₁ st₁'
      (ins.interp d₁ p (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂'
      (ins.interp d₂ p (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  simp only [Instr.interp, x64EffectsTrace] at htr₁ htr₂
  rcases htr₁ with ⟨t1, rfl, hk1⟩; rcases htr₂ with ⟨t2, rfl, hk2⟩
  cases ins with
  | regular asz _ op =>
    cases asz with
    | W8 | W16 | W32 => simp [ctCheckInstr] at hchk
    | W64 =>
      obtain ⟨heq, hpost⟩ := ctCheckOp_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p hk1 hk2
      exact ⟨by rw [heq], hpost⟩
  | avx asz _ op =>
    cases asz with
    | W8 | W16 | W32 => simp [ctCheckInstr] at hchk
    | W64 =>
      obtain ⟨heq, hpost⟩ := ctCheckAvxOp_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p hk1 hk2
      exact ⟨by rw [heq], hpost⟩

end InstrSound

end LeanQbe.T.Amd64.Native

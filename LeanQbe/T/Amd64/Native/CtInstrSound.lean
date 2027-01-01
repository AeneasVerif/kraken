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

open Std
open Kraken (Labels)
open Kraken.X64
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
  | .addps .. | .subps ..
  | .vmovaps .. | .vmovdqa .. | .vpshufb .. | .vshufps ..
  | .movToAvx .. | .movFromAvx .. | .pcmpeq .. | .pand .. | .pandn ..
  | .por .. | .pxor .. | .psll .. | .psrl .. | .punpckl .. | .punpckh ..
  | .vperm .. | .vpermi2 .. | .vinserti64x4 ..
  | .vpandn .. | .vpor .. | .vpunpckl .. | .vpunpckh .. | .vperm2i128 ..
  | .pclmulqdq .. | .vpclmulqdq ..
  | .vaddsd .. | .vsubsd .. | .vmulsd .. | .vdivsd .. | .vsqrtsd ..
  | .vfmadd231sd .. | .vucomisd .. | .vcvtsi2sd .. | .vcvttsd2si ..
  | .vpand .. | .vpxor .. | .vpcmpeq .. | .vpsll ..
  | .vaddpd .. | .vsubpd .. | .vmulpd .. | .vfmadd231pd ..
  | .vbroadcastsd .. | .vcvtps2pd .. | .vunpcklpd .. | .vunpckhpd ..
  | .vinsertf128 .. | .vextractf128 ..
  | .vmovupd .. | .vpandq .. | .vpxorq .. | .vinsertf64x4 .. | .vextractf64x4 .. => none
  | .movups dst src | .movaps dst src | .movdqu dst src | .movdqa dst src => do
    let t ← checkReadAvxRm env src
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst t (legacy := true)))
  | .vmovups dst src | .vmovdqu dst src | .vmovdqu32 dst src | .vmovdqa32 dst src => do
    let t ← checkReadAvxRm env src
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst t))
  | .padd _ dst src | .pshufb dst src | .palignr dst src _ | .pblendw dst src _ => do
    let a ← checkReadAvxRm env src; let b ← checkReadAvxRm env dst
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst
      (Taint.joinVal a b) (legacy := true)))
  | .sha256msg1 dst src | .sha256msg2 dst src => do
    let a ← checkReadAvxRm env src; let b ← checkReadAvxRm env dst
    some (.fall (← checkWriteAvxDst scrSizes frameBound env .W128 dst
      (Taint.joinVal a b) (legacy := true)))
  | .sha256rnds2 dst src => do
    let a ← checkReadAvxRm env src; let b ← checkReadAvxRm env dst
    some (.fall (← checkWriteAvxDst scrSizes frameBound env .W128 dst
      (Taint.joinVal (Taint.joinVal a b) (env.zmm .mm0)) (legacy := true)))
  | .pshufd dst src _ => do
    let a ← checkReadAvxRm env src
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst a.toPubOrSec (legacy := true)))
  | .vpror _ dst src _ => do
    let a ← checkReadAvxRm env src
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst a.toPubOrSec))
  | .vpsrl .W32 dst src (.imm8 _) => do
    let a ← checkReadAvxRm env src
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst a.toPubOrSec))
  | .vpsrl .. => none
  | .vmovIn n dst src => do
    let t ← checkReadRm env n src; some (.fall (env.setZmm dst.base t.toPubOrSec))
  | .vmovOut n dst src => do
    some (.fall (← checkWriteDst scrSizes frameBound env n dst (env.zmm src.base).toPubOrSec))
  | .vmovq dst src => some (.fall (env.setZmm dst.base (env.zmm src.base).toPubOrSec))
  | .vzeroupper => some (.fall { env with zmm := fun m => (env.zmm m).toPubOrSec })
  | .vpadd _ dst src1 src2 => do
    let b ← checkReadAvxRm env src2; let a ← checkReadAvxRm env src1
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst (Taint.joinVal b a)))
  | .vpternlog _ dst src2 src3 _ => do
    let c ← checkReadAvxRm env src3; let b ← checkReadAvxRm env src2
    let a ← checkReadAvxRm env dst
    some (.fall (← checkWriteAvxDst scrSizes frameBound env w dst
      (Taint.joinVal (Taint.joinVal a b) c)))

/-- Single-instruction constant-time checker for `Kraken.X64.Instr` (requires `.W64` addr size). -/
@[expose] public def ctCheckInstr (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv) :
    Instr → Option InstrStepResult
  | .regular .W64 _ op => ctCheckOp scrSizes frameBound env op
  | .avx .W64 _ op => ctCheckAvxOp scrSizes frameBound env op
  | _ => none

/-! ## 2. AVX Operand & Instruction Soundness -/

private theorem isPub_of_toPubOrSec {a : Taint} (h : a.toPubOrSec.isPub = true) :
    a.isPub = true := by
  rw [Taint.isPub_toPubOrSec] at h; exact h

private theorem isPub_of_joinVal {a b : Taint} (h : (Taint.joinVal a b).isPub = true) :
    a.isPub = true ∧ b.isPub = true := by
  rw [Taint.isPub_joinVal, Bool.and_eq_true] at h; exact h

private theorem zeroExtend_64 (x : BitVec 64) : x.zeroExtend 64 = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt x.isLt)

private theorem zmms_get_eq_of_isPub {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {env : CtEnv} {d₁ d₂ : MachineData}
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : AvxWidth} (r : AvxReg w)
    (hp : (env.zmm r.base).isPub = true) : d₁.zmms.get r = d₂.zmms.get r :=
  congrArg (·.take w.bits) (hlow.2.1 r.base hp)

private theorem zmm_zeroUpper_get512_eq {m : RegMm} {z₁ z₂ : RegZmms}
    (hz : z₁.get512 m = z₂.get512 m) :
    z₁.zeroUpper.get512 m = z₂.zeroUpper.get512 m := by
  have hzu : ∀ (rs : List RegMm) (z₁ z₂ : RegZmms), z₁.get512 m = z₂.get512 m →
      (rs.foldl (fun s r =>
        s.set512 r (((s.get512 r).take 128).zeroExtend 512)) z₁).get512 m =
      (rs.foldl (fun s r =>
        s.set512 r (((s.get512 r).take 128).zeroExtend 512)) z₂).get512 m := by
    intro rs; induction rs with
    | nil => intro _ _ hz'; exact hz'
    | cons r rest ih =>
      intro z₁ z₂ hz'; apply ih; simp only [regZmms_get512_set512]
      by_cases hmr : m = r
      · subst hmr
        have hrr : (m == m) = true := by cases m <;> rfl
        simp only [hrr, ↓reduceIte, hz']
      · simp only [regMm_beq_false hmr, Bool.false_eq_true, ↓reduceIte, hz']
  exact hzu _ z₁ z₂ hz

private theorem width_beq_w8_false {w : Width} (h : w ≠ .W8) : (w == .W8) = false := by
  cases w <;> first | exact absurd rfl h | rfl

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
    dsimp only [checkReadAvxRm] at hchk
    rw [Option.some.injEq] at hchk; subst hchk
    exact ⟨[], tr₁, tr₂, d₁.zmms.get r, d₂.zmms.get r, rfl, rfl,
      fun hp => zmms_get_eq_of_isPub hlow r (isPub_of_toPubOrSec hp), htr₁, htr₂⟩
  | mem a =>
    dsimp only [checkReadAvxRm, bind, Option.bind] at hchk
    cases ha : checkAddr env a with
    | none => rw [ha] at hchk; cases hchk
    | some _ =>
      rw [ha] at hchk; rw [Option.some.injEq] at hchk; subst hchk
      obtain ⟨_, haddrEq⟩ := checkAddr_sound hlow ha p
      dsimp only [AvxRegOrMem.interp] at htr₁ htr₂
      rw [zeroExtend_64] at htr₁ htr₂
      change x64EffectsTrace tr₁ st₁' (d₁.loadAvx (a.interp d₁.regs p) w ret₁ ca) at htr₁
      change x64EffectsTrace tr₂ st₂' (d₂.loadAvx (a.interp d₂.regs p) w ret₂ ca) at htr₂
      rw [← haddrEq] at htr₂
      obtain ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hk1, hk2⟩ := loadAvx_trace_lockstep htr₁ htr₂
      exact ⟨accessEvents false (a.interp d₁.regs p) (BitVec.ofNat 64 w.bytes), tr₁', tr₂',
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
    dsimp only [checkWriteAvxDst] at hchk
    rw [Option.some.injEq] at hchk; subst hchk
    cases legacy
    · dsimp only [MachineData.setAvx, MachineData.setAvxReg] at htr₁ htr₂
      refine ⟨[], tr₁, tr₂, { d₁ with zmms := d₁.zmms.set r v₁ },
        { d₂ with zmms := d₂.zmms.set r v₂ }, rfl, rfl, ?_, hslotsIn,
        CallerStackPres.refl _ _ _ _, htr₁, htr₂⟩
      cases r with
      | xmm m | ymm m =>
        dsimp only [RegZmms.set, AvxReg.base]
        exact ctLowEq_setZmm hlow m valT.toPubOrSec fun hp =>
          congrArg (BitVec.zeroExtend 512) (hv (isPub_of_toPubOrSec hp))
      | zmm m =>
        dsimp only [RegZmms.set, AvxReg.base]
        exact ctLowEq_setZmm hlow m valT.toPubOrSec fun hp => hv (isPub_of_toPubOrSec hp)
    · dsimp only [MachineData.setAvxLegacy, MachineData.setAvxLegacyReg] at htr₁ htr₂
      refine ⟨[], tr₁, tr₂, { d₁ with zmms := d₁.zmms.setLegacy r v₁ },
        { d₂ with zmms := d₂.zmms.setLegacy r v₂ }, rfl, rfl, ?_, hslotsIn,
        CallerStackPres.refl _ _ _ _, htr₁, htr₂⟩
      cases r with
      | xmm m | ymm m =>
        dsimp only [RegZmms.setLegacy, AvxReg.base]
        exact ctLowEq_setZmm hlow m (Taint.joinVal (env.zmm m) valT) fun hp => by
          have hjp := isPub_of_joinVal hp
          rw [hlow.2.1 m hjp.1, hv hjp.2]
      | zmm m =>
        dsimp only [RegZmms.setLegacy, AvxReg.base]
        exact ctLowEq_setZmm hlow m (Taint.joinVal (env.zmm m) valT) fun hp =>
          hv (isPub_of_joinVal hp).2
  | mem a =>
    dsimp only [checkWriteAvxDst, bind, Option.bind] at hchk
    cases ha : checkAddr env a with
    | none => rw [ha] at hchk; cases hchk
    | some addrT =>
      rw [ha] at hchk
      obtain ⟨haddrTv, haddrEq⟩ := checkAddr_sound hlow ha p
      have hst₁ : x64EffectsTrace tr₁ st₁' (d₁.storeAvx (a.interp d₁.regs p) v₁ ret₁ ca) := by
        cases legacy <;> dsimp only [MachineData.setAvx, MachineData.setAvxLegacy] at htr₁ <;>
          rwa [zeroExtend_64] at htr₁
      have hst₂ : x64EffectsTrace tr₂ st₂' (d₂.storeAvx (a.interp d₁.regs p) v₂ ret₂ ca) := by
        rw [haddrEq]; cases legacy <;>
          dsimp only [MachineData.setAvx, MachineData.setAvxLegacy] at htr₂ <;>
          rwa [zeroExtend_64] at htr₂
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
          exact ⟨accessEvents true (a.interp d₁.regs p) (BitVec.ofNat 64 w.bytes), tr₁', tr₂',
            _, _, rfl, rfl, hlow', hsin', hpres, hk1, hk2⟩
        · rw [decide_eq_false hoff] at hchk; cases hchk
      | scrPtr idx off =>
        obtain ⟨henv, hlow', hpres⟩ := checkWriteMem_scrPtr (v₁ := v₁.toInt) (v₂ := v₂.toInt)
          hspEq hdepth hdisjScr hslotsIn hlow (haddrEq ▸ haddrTv) hl1s hl2s hchk
        subst henv
        exact ⟨accessEvents true (a.interp d₁.regs p) (BitVec.ofNat 64 w.bytes), tr₁', tr₂',
          _, _, rfl, rfl, hlow', hslotsIn, hpres, hk1, hk2⟩
      | pub | retAddr | sec => cases hchk

private theorem ctCheckAvx_un_sound {w : AvxWidth} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (p : Std.Rco Int64) (src : AvxRegOrMem w) (dst : AvxDst w) (legacy caR caW : Bool)
    (f : w.type → w.type) (usePub : Bool)
    (hc : Option.bind (checkReadAvxRm env src) (fun t =>
      Option.bind (checkWriteAvxDst (scrBufs.map (fun b => b.2.length)) frameBound env w dst
        (if usePub then t.toPubOrSec else t) legacy)
      (fun env' => some (.fall env'))) = some res)
    (h1' : x64EffectsTrace tr₁ st₁' (@AvxRegOrMem.interp w _ (.mk .W64) src d₁ p
      (fun v d => if legacy then
        @MachineData.setAvxLegacy w _ (.mk .W64) d dst (f v) p (fun d' => .done ⟨d', p.upper⟩) caW
      else @MachineData.setAvx w _ (.mk .W64) d dst (f v) p
        (fun d' => .done ⟨d', p.upper⟩) caW) caR))
    (h2' : x64EffectsTrace tr₂ st₂' (@AvxRegOrMem.interp w _ (.mk .W64) src d₂ p
      (fun v d => if legacy then
        @MachineData.setAvxLegacy w _ (.mk .W64) d dst (f v) p (fun d' => .done ⟨d', p.upper⟩) caW
      else @MachineData.setAvx w _ (.mk .W64) d dst (f v) p
        (fun d' => .done ⟨d', p.upper⟩) caW) caR)) :
    tr₁ = tr₂ ∧
      StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  rw [Option.bind_eq_some_iff] at hc; obtain ⟨t, hr, hc⟩ := hc
  rw [Option.bind_eq_some_iff] at hc; obtain ⟨env', hw, hc⟩ := hc
  rw [Option.some.injEq] at hc; subst hc
  obtain ⟨_, _, _, v1, v2, rfl, rfl, hv, hk1, hk2⟩ := checkReadAvxRm_sound hlow hr p caR h1' h2'
  have hfEq : (if usePub then t.toPubOrSec else t).isPub = true → f v1 = f v2 := fun hp =>
    congrArg f (hv (by cases usePub; exact hp; exact isPub_of_toPubOrSec hp))
  obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
    checkWriteAvxDst_sound hspEq hdepth hdisjScr hslotsIn hlow legacy hw hfEq p caW hk1 hk2
  obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩

private theorem ctCheckAvx_bin_sound {w : AvxWidth} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (p : Std.Rco Int64) (src1 src2 : AvxRegOrMem w) (dst : AvxDst w) (legacy ca1 ca2 : Bool)
    (f : w.type → w.type → w.type)
    (hc : Option.bind (checkReadAvxRm env src1) (fun a =>
      Option.bind (checkReadAvxRm env src2) (fun b =>
      Option.bind (checkWriteAvxDst (scrBufs.map (fun b => b.2.length)) frameBound env w dst
        (Taint.joinVal a b) legacy)
      (fun env' => some (.fall env')))) = some res)
    (h1' : x64EffectsTrace tr₁ st₁' (@AvxRegOrMem.interp w _ (.mk .W64) src1 d₁ p
      (fun a d => @AvxRegOrMem.interp w _ (.mk .W64) src2 d p (fun b d =>
        if legacy then @MachineData.setAvxLegacy w _ (.mk .W64) d dst (f a b) p
          (fun d' => .done ⟨d', p.upper⟩) false
        else @MachineData.setAvx w _ (.mk .W64) d dst (f a b) p
          (fun d' => .done ⟨d', p.upper⟩) false) ca2) ca1))
    (h2' : x64EffectsTrace tr₂ st₂' (@AvxRegOrMem.interp w _ (.mk .W64) src1 d₂ p
      (fun a d => @AvxRegOrMem.interp w _ (.mk .W64) src2 d p (fun b d =>
        if legacy then @MachineData.setAvxLegacy w _ (.mk .W64) d dst (f a b) p
          (fun d' => .done ⟨d', p.upper⟩) false
        else @MachineData.setAvx w _ (.mk .W64) d dst (f a b) p
          (fun d' => .done ⟨d', p.upper⟩) false) ca2) ca1)) :
    tr₁ = tr₂ ∧
      StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  rw [Option.bind_eq_some_iff] at hc; obtain ⟨ta, hr1, hc⟩ := hc
  rw [Option.bind_eq_some_iff] at hc; obtain ⟨tb, hr2, hc⟩ := hc
  rw [Option.bind_eq_some_iff] at hc; obtain ⟨env', hw, hc⟩ := hc
  rw [Option.some.injEq] at hc; subst hc
  obtain ⟨_, _, _, a1, a2, rfl, rfl, ha, hk1, hk2⟩ := checkReadAvxRm_sound hlow hr1 p ca1 h1' h2'
  obtain ⟨_, _, _, b1, b2, rfl, rfl, hb, hk1', hk2'⟩ :=
    checkReadAvxRm_sound hlow hr2 p ca2 hk1 hk2
  obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
    checkWriteAvxDst_sound hspEq hdepth hdisjScr hslotsIn hlow legacy hw
      (v₁ := f a1 b1) (v₂ := f a2 b2)
      (fun hp => by have hjp := isPub_of_joinVal hp; rw [ha hjp.1, hb hjp.2])
      p false hk1' hk2'
  obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩

private theorem ctCheckAvx_sha256rnds2_sound {dst : AvxDst .W128} {src : AvxRegOrMem .W128}
    {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (p : Std.Rco Int64)
    (f : AvxWidth.W128.type → AvxWidth.W128.type → AvxWidth.W128.type → AvxWidth.W128.type)
    (hchk : Option.bind (checkReadAvxRm env src) (fun a =>
      Option.bind (checkReadAvxRm env dst) (fun b =>
      Option.bind (checkWriteAvxDst (scrBufs.map (fun b => b.2.length)) frameBound env .W128 dst
        (Taint.joinVal (Taint.joinVal a b) (env.zmm .mm0)) true)
      (fun env' => some (.fall env')))) = some res)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@AvxRegOrMem.interp .W128 _ (.mk .W64) src d₁ p
      (fun a d => @AvxRegOrMem.interp .W128 _ (.mk .W64) dst d p (fun b d =>
        let wk := d.zmms.get (AvxReg.xmm .mm0)
        @MachineData.setAvxLegacy .W128 _ (.mk .W64) d dst (f b a wk) p
          (fun d' => .done ⟨d', p.upper⟩) false) false) true))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@AvxRegOrMem.interp .W128 _ (.mk .W64) src d₂ p
      (fun a d => @AvxRegOrMem.interp .W128 _ (.mk .W64) dst d p (fun b d =>
        let wk := d.zmms.get (AvxReg.xmm .mm0)
        @MachineData.setAvxLegacy .W128 _ (.mk .W64) d dst (f b a wk) p
          (fun d' => .done ⟨d', p.upper⟩) false) false) true)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hr1, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨tb, hr2, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨env', hw, hchk⟩ := hchk
  rw [Option.some.injEq] at hchk; subst hchk
  obtain ⟨_, _, _, a1, a2, rfl, rfl, ha, hk1, hk2⟩ := checkReadAvxRm_sound hlow hr1 p true htr₁ htr₂
  obtain ⟨_, _, _, b1, b2, rfl, rfl, hb, hk1', hk2'⟩ :=
    checkReadAvxRm_sound hlow hr2 p false hk1 hk2
  let v1 : AvxWidth.W128.type := f b1 a1 (d₁.zmms.get (.xmm .mm0))
  let v2 : AvxWidth.W128.type := f b2 a2 (d₂.zmms.get (.xmm .mm0))
  obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
    checkWriteAvxDst_sound (v₁ := v1) (v₂ := v2)
      (ret₁ := fun d => .done ⟨d, p.upper⟩) (ret₂ := fun d => .done ⟨d, p.upper⟩)
      hspEq hdepth hdisjScr hslotsIn hlow true hw
      (fun hp => by
        have h12 := isPub_of_joinVal hp
        have h1' := isPub_of_joinVal h12.1
        dsimp only [v1, v2]
        rw [hb h1'.2, ha h1'.1, zmms_get_eq_of_isPub hlow (.xmm .mm0) h12.2])
      p false hk1' hk2'
  obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩

private theorem ctCheckAvx_vpternlogd_sound {w : AvxWidth} {dst : AvxDst w}
    {src2 src3 : AvxRegOrMem w} {imm : ConstExpr} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (p : Std.Rco Int64)
    (hchk : Option.bind (checkReadAvxRm env src3) (fun c =>
      Option.bind (checkReadAvxRm env src2) (fun b =>
      Option.bind (checkReadAvxRm env dst) (fun a =>
      Option.bind (checkWriteAvxDst (scrBufs.map (fun b => b.2.length)) frameBound env w dst
        (Taint.joinVal (Taint.joinVal a b) c) false)
      (fun env' => some (.fall env'))))) = some res)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@AvxRegOrMem.interp w _ (.mk .W64) src3 d₁ p
      (fun c d => @AvxRegOrMem.interp w _ (.mk .W64) src2 d p (fun b d =>
        @AvxRegOrMem.interp w _ (.mk .W64) dst d p (fun a d =>
          let r := BitVec.ternaryLogic a b c ((imm.interp! p).toBitVec.take 8)
          @MachineData.setAvx w _ (.mk .W64) d dst r p
            (fun d' => .done ⟨d', p.upper⟩) false) false) false) false))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@AvxRegOrMem.interp w _ (.mk .W64) src3 d₂ p
      (fun c d => @AvxRegOrMem.interp w _ (.mk .W64) src2 d p (fun b d =>
        @AvxRegOrMem.interp w _ (.mk .W64) dst d p (fun a d =>
          let r := BitVec.ternaryLogic a b c ((imm.interp! p).toBitVec.take 8)
          @MachineData.setAvx w _ (.mk .W64) d dst r p
            (fun d' => .done ⟨d', p.upper⟩) false) false) false) false)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨tc, hr3, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨tb, hr2, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hr1, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨env', hw, hchk⟩ := hchk
  rw [Option.some.injEq] at hchk; subst hchk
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
        have h12 := isPub_of_joinVal hp
        have h1' := isPub_of_joinVal h12.1
        dsimp only [v1, v2]; rw [ha h1'.1, hb h1'.2, hc h12.2])
      p false hk1'' hk2''
  obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩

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
  have h1 := ctCheckAvx_un_sound (tr₁ := tr₁) (tr₂ := tr₂) (st₁' := st₁') (st₂' := st₂')
    (w := w) (res := res) hspEq hdepth hdisjScr hslotsIn hlow p
  have h2 := ctCheckAvx_bin_sound (tr₁ := tr₁) (tr₂ := tr₂) (st₁' := st₁') (st₂' := st₂')
    (w := w) (res := res) hspEq hdepth hdisjScr hslotsIn hlow p
  cases op with
  | addps _ _ | subps _ _
  | vmovaps _ _ | vmovdqa _ _ | vpshufb _ _ _ | vshufps _ _ _ _
  | movToAvx _ _ _ | movFromAvx _ _ _ | pcmpeq _ _ _ | pand _ _ | pandn _ _
  | por _ _ | pxor _ _ | psll _ _ _ | psrl _ _ _ | punpckl _ _ _ | punpckh _ _ _
  | vperm _ _ _ _ | vpermi2 _ _ _ _ | vinserti64x4 _ _ _ _
  | vpandn _ _ _ | vpor _ _ _ | vpunpckl _ _ _ _ | vpunpckh _ _ _ _ | vperm2i128 _ _ _ _
  | pclmulqdq _ _ _ | vpclmulqdq _ _ _ _
  | vaddsd _ _ _ | vsubsd _ _ _ | vmulsd _ _ _ | vdivsd _ _ _ | vsqrtsd _ _ _
  | vfmadd231sd _ _ _ | vucomisd _ _ | vcvtsi2sd _ _ _ _ | vcvttsd2si _ _ _
  | vpand _ _ _ | vpxor _ _ _ | vpcmpeq _ _ _ _ | vpsll _ _ _ _
  | vaddpd _ _ _ | vsubpd _ _ _ | vmulpd _ _ _ | vfmadd231pd _ _ _
  | vbroadcastsd _ _ | vcvtps2pd _ _ | vunpcklpd _ _ _ | vunpckhpd _ _ _
  | vinsertf128 _ _ _ _ | vextractf128 _ _ _
  | vmovupd _ _ | vpandq _ _ _ | vpxorq _ _ _ | vinsertf64x4 _ _ _ _ | vextractf64x4 _ _ _ =>
    dsimp only [ctCheckAvxOp] at hchk; cases hchk
  | movups dst src | movdqu dst src => exact h1 src dst true false false id false hchk htr₁ htr₂
  | vmovups dst src | vmovdqu dst src | vmovdqu32 dst src =>
    exact h1 src dst false false false id false hchk htr₁ htr₂
  | movaps dst src | movdqa dst src => exact h1 src dst true true true id false hchk htr₁ htr₂
  | vmovdqa32 dst src => exact h1 src dst false true true id false hchk htr₁ htr₂
  | padd n dst src =>
    exact h2 src dst dst true true false
      (fun a b => BitVec.packedBinOp n.toLaneWidth (· + ·) b a) hchk htr₁ htr₂
  | pshufb dst src =>
    exact h2 src dst dst true true false (fun m a => a.shuffleBytes m) hchk htr₁ htr₂
  | palignr dst src imm =>
    exact h2 src dst dst true true false
      (fun lo hi => hi.alignBytes lo ((imm.interp! p).toBitVec.take 8)) hchk htr₁ htr₂
  | pblendw dst src imm =>
    exact h2 src dst dst true true false
      (fun b a => a.blendWords b ((imm.interp! p).toBitVec.take 8)) hchk htr₁ htr₂
  | sha256msg1 dst src =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    dsimp only [ctCheckAvxOp, bind] at hchk
    exact ctCheckAvx_bin_sound (tr₁ := tr₁) (tr₂ := tr₂) (st₁' := st₁') (st₂' := st₂')
      (w := .W128) (res := res) hspEq hdepth hdisjScr hslotsIn hlow p
      src dst dst true true false (fun w4 w0 => Kraken.X64.Sha256.msg1 w0 w4) hchk htr₁ htr₂
  | sha256msg2 dst src =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    dsimp only [ctCheckAvxOp, bind] at hchk
    exact ctCheckAvx_bin_sound (tr₁ := tr₁) (tr₂ := tr₂) (st₁' := st₁') (st₂' := st₂')
      (w := .W128) (res := res) hspEq hdepth hdisjScr hslotsIn hlow p
      src dst dst true true false (fun ww s => Kraken.X64.Sha256.msg2 s ww) hchk htr₁ htr₂
  | pshufd dst src imm =>
    exact h1 src dst true true false
      (fun a => a.shuffleDwords ((imm.interp! p).toBitVec.take 8)) true hchk htr₁ htr₂
  | vpror n dst src imm =>
    exact h1 src dst false false false
      (fun a => a.mapLanes n.toLaneWidth
        (·.rotateRight (((imm.interp! p).toBitVec.take 8).toNat % n.bits)))
      true hchk htr₁ htr₂
  | vpsrl n dst src cnt =>
    cases n with
    | W8 | W16 | W64 => dsimp only [ctCheckAvxOp] at hchk; cases hchk
    | W32 =>
      cases cnt with
      | regOrMem _ => dsimp only [ctCheckAvxOp] at hchk; cases hchk
      | imm8 imm =>
        exact h1 src dst false false false
          (fun a => a.mapLanes .W32 (fun x =>
            if ((imm.interp! p).toBitVec.take 8).toNat < 32 then
              x >>> ((imm.interp! p).toBitVec.take 8).toNat else 0#32)) true hchk htr₁ htr₂
  | vpadd n dst src1 src2 =>
    exact h2 src2 src1 dst false false false
      (fun b a => BitVec.packedBinOp n.toLaneWidth (· + ·) a b) hchk htr₁ htr₂
  | sha256rnds2 _ _ =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    dsimp only [ctCheckAvxOp, bind] at hchk
    exact ctCheckAvx_sha256rnds2_sound hspEq hdepth hdisjScr hslotsIn hlow p
      Kraken.X64.Sha256.rounds2 hchk htr₁ htr₂
  | vmovIn n dst src =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    dsimp only [ctCheckAvxOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨t, hr, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    obtain ⟨_, _, _, v1, v2, rfl, rfl, hv, hd1, hd2⟩ := checkReadRm_sound hlow hr p htr₁ htr₂
    have hlow' : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa (env.setZmm dst.base t.toPubOrSec)
        (d₁.setAvxReg dst (v1.zeroExtend _)) (d₂.setAvxReg dst (v2.zeroExtend _)) := by
      cases dst with
      | xmm m | ymm m | zmm m =>
        dsimp only [MachineData.setAvxReg, RegZmms.set, AvxReg.base]
        exact ctLowEq_setZmm hlow m t.toPubOrSec fun hp => by
          rw [hv.eq_of_isPub (isPub_of_toPubOrSec hp)]
    obtain ⟨heq, hpost⟩ := step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hslotsIn
      (CallerStackPres.refl _ _ _ _) hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | vmovOut n dst src =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    dsimp only [ctCheckAvxOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨env', hw, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    have hv := TaintValW.of_eq (sp₀ := sp₀) (scrBases := scrBufs.map Prod.fst) (curRa := curRa)
      (v₁ := (d₁.zmms.get src).take n.bits) (v₂ := (d₂.zmms.get src).take n.bits)
      (toPubOrSec_eq_pub_or_sec (env.zmm src.base)) fun hp =>
        congrArg (·.take n.bits) (zmms_get_eq_of_isPub hlow src (isPub_of_toPubOrSec hp))
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteDst_sound hspEq hdepth hdisjScr hslotsIn hlow hw hv p htr₁ htr₂
    obtain ⟨heq, hpost⟩ := step_done_fall hlow' hsin' hpres hd1 hd2; exact ⟨by rw [heq], hpost⟩
  | vmovq dst src =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    dsimp only [ctCheckAvxOp] at hchk
    rw [Option.some.injEq] at hchk; subst hchk
    have hlow' : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
        (env.setZmm dst.base (env.zmm src.base).toPubOrSec)
        (d₁.setAvxReg dst (((d₁.zmms.get src).take 64).zeroExtend _))
        (d₂.setAvxReg dst (((d₂.zmms.get src).take 64).zeroExtend _)) := by
      cases dst with
      | xmm m | ymm m | zmm m =>
        dsimp only [MachineData.setAvxReg, RegZmms.set, AvxReg.base]
        exact ctLowEq_setZmm hlow m (env.zmm src.base).toPubOrSec fun hp => by
          rw [zmms_get_eq_of_isPub hlow src (isPub_of_toPubOrSec hp)]
    exact step_done_fall hlow' hslotsIn (CallerStackPres.refl _ _ _ _) htr₁ htr₂
  | vzeroupper =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    dsimp only [ctCheckAvxOp] at hchk
    rw [Option.some.injEq] at hchk; subst hchk
    have hlow' : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
        { env with zmm := fun m => (env.zmm m).toPubOrSec }
        { d₁ with zmms := d₁.zmms.zeroUpper } { d₂ with zmms := d₂.zmms.zeroUpper } :=
      ⟨hlow.1, fun m hp => zmm_zeroUpper_get512_eq (hlow.2.1 m (isPub_of_toPubOrSec hp)),
        hlow.2.2.1, hlow.2.2.2.1, hlow.2.2.2.2⟩
    exact step_done_fall hlow' hslotsIn (CallerStackPres.refl _ _ _ _) htr₁ htr₂
  | vpternlog _ _ _ _ _ =>
    dsimp only [AvxOperation.interp] at htr₁ htr₂
    dsimp only [ctCheckAvxOp, bind] at hchk
    exact ctCheckAvx_vpternlogd_sound hspEq hdepth hdisjScr hslotsIn hlow p hchk htr₁ htr₂

/-! ## 3. Regular-Operation Soundness Dispatcher (`ctCheckOp_sound`) -/

private theorem ctCheckMul1_w8_post {w : Width} {tb : Taint}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {v₁ v₂ : BitVec 16}
    (hv : (Taint.joinVal (env.readReg (.low .rax w)) tb).isPub = true → v₁ = v₂)
    {s₁ s₂ : StatusFlags} {p : Std.Rco Int64} :
    StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p
      ⟨{ d₁.setReg (.low .rax .W16) v₁ with status := s₁ }, p.upper⟩
      ⟨{ d₂.setReg (.low .rax .W16) v₂ with status := s₂ }, p.upper⟩
      (.fall { env.writeReg (.low .rax .W16)
        (Taint.joinVal (env.readReg (.low .rax w)) tb) with flags := .sec }) := by
  let j := Taint.joinVal (env.readReg (.low .rax w)) tb
  exact ⟨rfl, rfl,
    ctLowEq_setFlags (ctLowEq_writeReg hlow (.low .rax .W16) (t := j)
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) hv)) .sec (fun h => by cases h),
    by rw [slots_writeReg]; exact hslotsIn,
    CallerStackPres.refl _ _ _ _⟩

private theorem ctCheckMul1_wide_post {w : Width} {tb : Taint}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {lo₁ lo₂ hi₁ hi₂ : w.type}
    (hlo : (Taint.joinVal (env.readReg (.low .rax w)) tb).isPub = true → lo₁ = lo₂)
    (hhi : (Taint.joinVal (env.readReg (.low .rax w)) tb).isPub = true → hi₁ = hi₂)
    {s₁ s₂ : StatusFlags} {p : Std.Rco Int64} :
    StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p
      ⟨{ (d₁.setReg (.low .rax w) lo₁).setReg (.low .rdx w) hi₁ with status := s₁ }, p.upper⟩
      ⟨{ (d₂.setReg (.low .rax w) lo₂).setReg (.low .rdx w) hi₂ with status := s₂ }, p.upper⟩
      (.fall { (env.writeReg (.low .rax w) (Taint.joinVal (env.readReg (.low .rax w)) tb)).writeReg
        (.low .rdx w) (Taint.joinVal (env.readReg (.low .rax w)) tb) with flags := .sec }) := by
  let j := Taint.joinVal (env.readReg (.low .rax w)) tb
  have hjps := joinVal_eq_pub_or_sec (env.readReg (.low .rax w)) tb
  exact ⟨rfl, rfl,
    ctLowEq_setFlags (ctLowEq_writeReg
      (ctLowEq_writeReg hlow (.low .rax w) (t := j) (TaintValW.of_eq hjps hlo))
      (.low .rdx w) (t := j) (TaintValW.of_eq hjps hhi)) .sec (fun h => by cases h),
    by rw [slots_writeReg, slots_writeReg]; exact hslotsIn,
    CallerStackPres.refl _ _ _ _⟩

private theorem ctCheckMul1_core {w : Width} {src : RegOrMem w} {res : InstrStepResult}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : Option.bind (checkReadRm env w src) (fun b =>
      let j := Taint.joinVal (env.readReg (.low .rax w)) b
      let env1 := if w == .W8 then env.writeReg (.low .rax .W16) j
        else (env.writeReg (.low .rax w) j).writeReg (.low .rdx w) j
      some (.fall { env1 with flags := .sec })) = some res)
    (p : Std.Rco Int64)
    (w8Fn : w.type → w.type → BitVec 16)
    (loFn hiFn : w.type → w.type → w.type) (cfFn : w.type → w.type → Bool)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) src d₁ p fun b s =>
      let a := d₁.regs.get (.low .rax w)
      let s' := if w == .W8 then s.setReg (.low .rax .W16) (w8Fn a b)
        else (s.setReg (.low .rax w) (loFn a b)).setReg (.low .rdx w) (hiFn a b)
      Kraken.Effects.undefined fun sf => Kraken.Effects.undefined fun zf =>
      Kraken.Effects.undefined fun af => Kraken.Effects.undefined fun pf =>
      .done ⟨{ s' with status := { cf := cfFn a b, pf, af, zf, sf, of := cfFn a b } }, p.upper⟩))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) src d₂ p fun b s =>
      let a := d₂.regs.get (.low .rax w)
      let s' := if w == .W8 then s.setReg (.low .rax .W16) (w8Fn a b)
        else (s.setReg (.low .rax w) (loFn a b)).setReg (.low .rdx w) (hiFn a b)
      Kraken.Effects.undefined fun sf => Kraken.Effects.undefined fun zf =>
      Kraken.Effects.undefined fun af => Kraken.Effects.undefined fun pf =>
      .done ⟨{ s' with status := { cf := cfFn a b, pf, af, zf, sf, of := cfFn a b } }, p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨tb, hs, hchk⟩ := hchk
  rw [Option.some.injEq] at hchk; subst hchk
  have hrax : (env.readReg (.low .rax w)).isPub = true →
      d₁.regs.get (.low .rax w) = d₂.regs.get (.low .rax w) :=
    (ctLowEq_readReg_taintValW hlow (.low .rax w)).eq_of_isPub
  by_cases hw : w = .W8
  · subst hw
    have h8 : (Width.W8 == Width.W8) = true := rfl
    simp only [h8, ↓reduceIte] at htr₁ htr₂ ⊢
    obtain ⟨_, _, _, _, _, rfl, rfl, hb, hk1, hk2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
    rcases hk1 with ⟨_, _, _, _, rfl, rfl⟩; rcases hk2 with ⟨_, _, _, _, rfl, rfl⟩
    refine ⟨rfl, ctCheckMul1_w8_post hslotsIn hlow ?_⟩
    intro hp; have hjp := isPub_of_joinVal hp; rw [hrax hjp.1, hb.eq_of_isPub hjp.2]
  · have hne : (w == .W8) = false := width_beq_w8_false hw
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at htr₁ htr₂ ⊢
    obtain ⟨_, _, _, _, _, rfl, rfl, hb, hk1, hk2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
    rcases hk1 with ⟨_, _, _, _, rfl, rfl⟩; rcases hk2 with ⟨_, _, _, _, rfl, rfl⟩
    refine ⟨rfl, ctCheckMul1_wide_post hslotsIn hlow ?_ ?_⟩ <;>
      (intro hp; have hjp := isPub_of_joinVal hp; rw [hrax hjp.1, hb.eq_of_isPub hjp.2])

private theorem ctCheckUnaryRmDst_sound {wSrc wDst : Width}
    {src : RegOrMem wSrc} {dst : Dst wDst} {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (fT : Taint → Taint)
    (hchk : Option.bind (checkReadRm env wSrc src) (fun ta =>
      Option.bind (checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
        { env with flags := fT ta } wDst dst ta.toPubOrSec)
      (fun env' => some (.fall env'))) = some res)
    (f : wSrc.type → StatusFlags → wDst.type × StatusFlags)
    (hf : ∀ ta a₁ a₂ s₁ s₂,
      TaintValW sp₀ (scrBufs.map Prod.fst) curRa ta a₁ a₂ →
      (env.flags.isPub = true → FlagsLowEq s₁ s₂) →
      (ta.toPubOrSec.isPub = true → (f a₁ s₁).1 = (f a₂ s₂).1) ∧
      ((fT ta).isPub = true → FlagsLowEq (f a₁ s₁).2 (f a₂ s₂).2))
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp wSrc _ (.mk .W64) src d₁ p fun a d =>
      let r := f a d.status
      @MachineData.set wDst _ (.mk .W64) { d with status := r.2 } dst r.1 p
        (fun d' => .done ⟨d', p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp wSrc _ (.mk .W64) src d₂ p fun a d =>
      let r := f a d.status
      @MachineData.set wDst _ (.mk .W64) { d with status := r.2 } dst r.1 p
        (fun d' => .done ⟨d', p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨env', hw, hchk⟩ := hchk
  rw [Option.some.injEq] at hchk; subst hchk
  exact sound_unary_rm_dst hspEq hdepth hdisjScr hslotsIn hlow hs hw f
    (fun a₁ a₂ s₁ s₂ ha hfl =>
      let h := hf ta a₁ a₂ s₁ s₂ ha hfl
      ⟨TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) h.1, h.2⟩)
    p htr₁ htr₂

private theorem ctCheckBinOpdRm_sound {w : Width} {dst : Dst w} {src : Operand w}
    {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : Option.bind (checkReadOpd env w src) (fun a =>
      Option.bind (checkReadRm env w dst) (fun b =>
      let j := Taint.joinVal (Taint.joinVal a b) env.flags
      Option.bind (checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
        { env with flags := j } w dst j)
      (fun env' => some (.fall env')))) = some res)
    (valFn : w.type → w.type → Bool → w.type)
    (remFn : w.type → w.type → w.type → Bool → StatusFlags.from_result.Remaining)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operand.interp w _ (.mk .W64) src d₁ p fun a d =>
      @RegOrMem.interp w _ (.mk .W64) dst d p fun b d =>
        let v := valFn a b d.status.cf
        let r := (v, StatusFlags.from_result v (remFn a b v d.status.cf))
        @MachineData.set w _ (.mk .W64) { d with status := r.2 } dst r.1 p
          (fun d' => .done ⟨d', p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operand.interp w _ (.mk .W64) src d₂ p fun a d =>
      @RegOrMem.interp w _ (.mk .W64) dst d p fun b d =>
        let v := valFn a b d.status.cf
        let r := (v, StatusFlags.from_result v (remFn a b v d.status.cf))
        @MachineData.set w _ (.mk .W64) { d with status := r.2 } dst r.1 p
          (fun d' => .done ⟨d', p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨tb, hd, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨env', hw, hchk⟩ := hchk
  rw [Option.some.injEq] at hchk; subst hchk
  exact sound_binop_opd_rm hspEq hdepth hdisjScr hslotsIn hlow hs hd
    (joinVal_eq_pub_or_sec _ _) hw
    (fun a b s => let v := valFn a b s.cf; (v, StatusFlags.from_result v (remFn a b v s.cf)))
    (fun _ _ _ _ _ _ ha hb hfl hp => by
      have h1 := isPub_of_joinVal hp
      have h2 := isPub_of_joinVal h1.1
      rw [ha.eq_of_isPub h2.1, hb.eq_of_isPub h2.2, (hfl h1.2).1]
      exact ⟨rfl, flagsLowEq_from_result rfl rfl rfl⟩)
    p htr₁ htr₂

private theorem ctCheckBinRmOpd_sound {w : Width} {src1 : RegOrMem w} {src2 : Operand w}
    {res : InstrStepResult}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : Option.bind (checkReadRm env w src1) (fun a =>
      Option.bind (checkReadOpd env w src2) (fun b =>
      let j := Taint.joinVal a b
      Option.bind (checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
        { env with flags := j } w src1 j)
      (fun env' => some (.fall env')))) = some res)
    (op : w.type → w.type → w.type) (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) src1 d₁ p fun a d =>
      @Operand.interp w _ (.mk .W64) src2 d p fun b d =>
        Kraken.Effects.undefined fun af =>
          let v := op a b
          @MachineData.set w _ (.mk .W64)
            { d with status := StatusFlags.from_result v { cf := false, af := af, of := false } }
            src1 v p (fun d' => .done ⟨d', p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) src1 d₂ p fun a d =>
      @Operand.interp w _ (.mk .W64) src2 d p fun b d =>
        Kraken.Effects.undefined fun af =>
          let v := op a b
          @MachineData.set w _ (.mk .W64)
            { d with status := StatusFlags.from_result v { cf := false, af := af, of := false } }
            src1 v p (fun d' => .done ⟨d', p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hd, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨tb, hs, hchk⟩ := hchk
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨env', hw, hchk⟩ := hchk
  rw [Option.some.injEq] at hchk; subst hchk
  exact sound_binop_rm_opd hspEq hdepth hdisjScr hslotsIn hlow hd hs hw op p htr₁ htr₂

private theorem ctCheckAdcxAdox_sound {w : Width} {dst : Reg w} {src : RegOrMem w}
    {res : InstrStepResult}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hchk : Option.bind (checkReadRm env w src) (fun a =>
      let j := Taint.joinVal (Taint.joinVal a (env.readReg dst)) env.flags
      some (.fall { env.writeReg dst j with flags := j })) = some res)
    (p : Std.Rco Int64)
    (flagFn : StatusFlags → Bool) (updFlag : StatusFlags → Bool → StatusFlags)
    (hflagEq : ∀ st₁ st₂ c, FlagsLowEq st₁ st₂ →
      flagFn st₁ = flagFn st₂ ∧ FlagsLowEq (updFlag st₁ c) (updFlag st₂ c))
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) src d₁ p fun a s =>
      let b := s.regs.get dst
      let v := a + b + flagFn s.status
      let cf := v.unsigned != a.unsigned + b.unsigned + flagFn s.status
      .done ⟨{ s with regs := s.regs.set dst v, status := updFlag s.status cf }, p.upper⟩))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) src d₂ p fun a s =>
      let b := s.regs.get dst
      let v := a + b + flagFn s.status
      let cf := v.unsigned != a.unsigned + b.unsigned + flagFn s.status
      .done ⟨{ s with regs := s.regs.set dst v, status := updFlag s.status cf }, p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
  rw [Option.some.injEq] at hchk; subst hchk
  let j := Taint.joinVal (Taint.joinVal ta (env.readReg dst)) env.flags
  have hdst : (env.readReg dst).isPub = true → d₁.regs.get dst = d₂.regs.get dst :=
    (ctLowEq_readReg_taintValW hlow dst).eq_of_isPub
  obtain ⟨_, _, _, _, _, rfl, rfl, ha, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
  rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg hlow dst (t := j)
    (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
      have h1 := isPub_of_joinVal hp; have h2 := isPub_of_joinVal h1.1
      rw [ha.eq_of_isPub h2.1, hdst h2.2, (hflagEq _ _ false (hlow.2.2.1 h1.2)).1]))
    j fun hp => by
      have h1 := isPub_of_joinVal hp; have h2 := isPub_of_joinVal h1.1
      have hfl := hflagEq d₁.status d₂.status false (hlow.2.2.1 h1.2)
      rw [ha.eq_of_isPub h2.1, hdst h2.2, hfl.1]
      exact (hflagEq d₁.status d₂.status _ (hlow.2.2.1 h1.2)).2,
    by rw [slots_writeReg]; exact hslotsIn, CallerStackPres.refl _ _ _ _⟩

private theorem ctCheckShift_cf_of_sound {w : Width} {dst : Dst w} {cnt : ShiftCountExpr}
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
    (valFn : w.type → Nat → w.type) (cfFn : w.type → Nat → Bool)
    (ofFn : w.type → w.type → Bool) (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) dst d₁ p fun a s =>
      let count := cnt.interpMasked s p w
      if (count == 0) = true then
        @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else let v := valFn a count; Kraken.Effects.undefined fun af =>
        (fun setcf => if count < w.bits then setcf (cfFn a count)
          else Kraken.Effects.undefined setcf) fun cf =>
        (fun setof => if (count == 1) = true then setof (ofFn v a)
          else Kraken.Effects.undefined setof) fun of =>
        @MachineData.set w _ (.mk .W64)
          { s with status := StatusFlags.from_result v { s.status with cf, af, of } }
          dst v p (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) dst d₂ p fun a s =>
      let count := cnt.interpMasked s p w
      if (count == 0) = true then
        @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else let v := valFn a count; Kraken.Effects.undefined fun af =>
        (fun setcf => if count < w.bits then setcf (cfFn a count)
          else Kraken.Effects.undefined setcf) fun cf =>
        (fun setof => if (count == 1) = true then setof (ofFn v a)
          else Kraken.Effects.undefined setof) fun of =>
        @MachineData.set w _ (.mk .W64)
          { s with status := StatusFlags.from_result v { s.status with cf, af, of } }
          dst v p (fun d => .done ⟨d, p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  refine ctCheckShift5_sound hspEq hdepth hdisjScr hslotsIn hlow hchk _ p ?_ htr₁ htr₂
  intro ta a1 a2 t1 t2 hcnt ha hk1 hk2
  have haEq : ta.toPubOrSec.isPub = true → a1 = a2 :=
    fun hp => ha.eq_of_isPub (isPub_of_toPubOrSec hp)
  rw [← hcnt] at hk2; generalize cnt.interpMasked d₁ p w = c at hk1 hk2
  by_cases hc0 : (c == 0) = true
  · simp only [hc0, ↓reduceIte] at hk1 hk2
    exact ⟨d₁.status, d₂.status, a1, a2, haEq, hk1, hk2⟩
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hk1 hk2
    rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
    by_cases hlt : c < w.bits <;> by_cases h1c : (c == 1) = true <;>
      simp only [hlt, h1c, ↓reduceIte, Bool.false_eq_true] at hk1 hk2
    · exact ⟨_, _, _, _, fun hp => congrArg (valFn · c) (haEq hp), hk1, hk2⟩
    · rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
      exact ⟨_, _, _, _, fun hp => congrArg (valFn · c) (haEq hp), hk1, hk2⟩
    · rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
      exact ⟨_, _, _, _, fun hp => congrArg (valFn · c) (haEq hp), hk1, hk2⟩
    · rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
      rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
      exact ⟨_, _, _, _, fun hp => congrArg (valFn · c) (haEq hp), hk1, hk2⟩

private theorem ctCheckShift_of_sound {w : Width} {dst : Dst w} {cnt : ShiftCountExpr}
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
    (valFn : w.type → Nat → w.type) (cfFn : w.type → Nat → Bool)
    (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) dst d₁ p fun a s =>
      let count := cnt.interpMasked s p w
      if (count == 0) = true then
        @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else let v := valFn a count; let cf := cfFn a count; Kraken.Effects.undefined fun af =>
        (fun setof => if (count == 1) = true then setof false
          else Kraken.Effects.undefined setof) fun of =>
        @MachineData.set w _ (.mk .W64)
          { s with status := StatusFlags.from_result v { s.status with cf, af, of } }
          dst v p (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) dst d₂ p fun a s =>
      let count := cnt.interpMasked s p w
      if (count == 0) = true then
        @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else let v := valFn a count; let cf := cfFn a count; Kraken.Effects.undefined fun af =>
        (fun setof => if (count == 1) = true then setof false
          else Kraken.Effects.undefined setof) fun of =>
        @MachineData.set w _ (.mk .W64)
          { s with status := StatusFlags.from_result v { s.status with cf, af, of } }
          dst v p (fun d => .done ⟨d, p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  refine ctCheckShift5_sound hspEq hdepth hdisjScr hslotsIn hlow hchk _ p ?_ htr₁ htr₂
  intro ta a1 a2 t1 t2 hcnt ha hk1 hk2
  have haEq : ta.toPubOrSec.isPub = true → a1 = a2 :=
    fun hp => ha.eq_of_isPub (isPub_of_toPubOrSec hp)
  rw [← hcnt] at hk2; generalize cnt.interpMasked d₁ p w = c at hk1 hk2
  by_cases hc0 : (c == 0) = true
  · simp only [hc0, ↓reduceIte] at hk1 hk2
    exact ⟨d₁.status, d₂.status, a1, a2, haEq, hk1, hk2⟩
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hk1 hk2
    rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
    by_cases h1c : (c == 1) = true <;> simp only [h1c, ↓reduceIte, Bool.false_eq_true] at hk1 hk2
    · exact ⟨_, _, _, _, fun hp => congrArg (valFn · c) (haEq hp), hk1, hk2⟩
    · rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
      exact ⟨_, _, _, _, fun hp => congrArg (valFn · c) (haEq hp), hk1, hk2⟩

private theorem ctCheckRot_sound {w : Width} {dst : Dst w} {cnt : ShiftCountExpr}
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
    (valFn : w.type → Nat → w.type) (cfFn : w.type → Bool) (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) dst d₁ p fun a s =>
      let count := cnt.interpMasked s p w
      if (count == 0) = true then
        @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else let v := valFn a count; let cf := cfFn v;
        (fun setof => if (count == 1) = true then setof (v.msb != a.msb)
          else Kraken.Effects.undefined setof) fun of =>
        @MachineData.set w _ (.mk .W64) { s with status := { s.status with cf, of } }
          dst v p (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) dst d₂ p fun a s =>
      let count := cnt.interpMasked s p w
      if (count == 0) = true then
        @MachineData.set w _ (.mk .W64) s dst a p (fun d => .done ⟨d, p.upper⟩)
      else let v := valFn a count; let cf := cfFn v;
        (fun setof => if (count == 1) = true then setof (v.msb != a.msb)
          else Kraken.Effects.undefined setof) fun of =>
        @MachineData.set w _ (.mk .W64) { s with status := { s.status with cf, of } }
          dst v p (fun d => .done ⟨d, p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂' res := by
  letI : AddressSize := .mk .W64
  refine ctCheckShift5_sound hspEq hdepth hdisjScr hslotsIn hlow hchk _ p ?_ htr₁ htr₂
  intro ta a1 a2 t1 t2 hcnt ha hk1 hk2
  have haEq : ta.toPubOrSec.isPub = true → a1 = a2 :=
    fun hp => ha.eq_of_isPub (isPub_of_toPubOrSec hp)
  rw [← hcnt] at hk2; generalize cnt.interpMasked d₁ p w = c at hk1 hk2
  by_cases hc0 : (c == 0) = true
  · simp only [hc0, ↓reduceIte] at hk1 hk2
    exact ⟨d₁.status, d₂.status, a1, a2, haEq, hk1, hk2⟩
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hk1 hk2
    by_cases h1c : (c == 1) = true <;> simp only [h1c, ↓reduceIte, Bool.false_eq_true] at hk1 hk2
    · exact ⟨_, _, _, _, fun hp => congrArg (valFn · c) (haEq hp), hk1, hk2⟩
    · rcases hk1 with ⟨_, hk1⟩; rcases hk2 with ⟨_, hk2⟩
      exact ⟨_, _, _, _, fun hp => congrArg (valFn · c) (haEq hp), hk1, hk2⟩

private theorem ctCheckBitcnt_wide_post {w : Width} {dst : Reg w} {src : RegOrMem w}
    {ta : Taint}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hs : checkReadRm env w src = some ta) (p : Std.Rco Int64) (vFn : w.type → w.type)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) src d₁ p fun a s =>
      let v := vFn a
      Kraken.Effects.undefined fun (status : StatusFlags) => .done ⟨{ s.setReg dst v with
        status := { status with cf := a == 0, zf := v == 0 } }, p.upper⟩))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) src d₂ p fun a s =>
      let v := vFn a
      Kraken.Effects.undefined fun (status : StatusFlags) => .done ⟨{ s.setReg dst v with
        status := { status with cf := a == 0, zf := v == 0 } }, p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (.fall { env.writeReg dst ta.toPubOrSec with flags := .sec }) := by
  obtain ⟨_, _, _, _, _, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
  rcases hk1 with ⟨_, rfl, rfl⟩; rcases hk2 with ⟨_, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg hlow dst (t := ta.toPubOrSec)
    (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp =>
      congrArg vFn (ha.eq_of_isPub (isPub_of_toPubOrSec hp))))
    .sec (fun h => by cases h),
    slots_writeReg env dst _ ▸ hslotsIn, CallerStackPres.refl _ _ _ _⟩

private theorem ctCheckPopcnt_wide_post {w : Width} {dst : Reg w} {src : RegOrMem w}
    {ta : Taint}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hs : checkReadRm env w src = some ta) (p : Std.Rco Int64)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) src d₁ p fun a s =>
      .done ⟨{ s.setReg dst a.cpop with
        status :=
          { cf := false, pf := false, af := false, zf := a == 0, sf := false, of := false } },
        p.upper⟩))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) src d₂ p fun a s =>
      .done ⟨{ s.setReg dst a.cpop with
        status :=
          { cf := false, pf := false, af := false, zf := a == 0, sf := false, of := false } },
        p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (.fall { env.writeReg dst ta.toPubOrSec with flags := ta.toPubOrSec }) := by
  obtain ⟨_, _, _, _, _, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
  rcases hk1 with ⟨rfl, rfl⟩; rcases hk2 with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, ctLowEq_setFlags (ctLowEq_writeReg hlow dst (t := ta.toPubOrSec)
    (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp =>
      congrArg BitVec.cpop (ha.eq_of_isPub (isPub_of_toPubOrSec hp)))) ta.toPubOrSec
    (fun hp => by rw [ha.eq_of_isPub (isPub_of_toPubOrSec hp)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
    slots_writeReg env dst _ ▸ hslotsIn, CallerStackPres.refl _ _ _ _⟩

private theorem ctCheckBswap_wide_post {w : Width} {dst : Reg w}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {p : Std.Rco Int64} (fn : w.type → w.type)
    (htr₁ : x64EffectsTrace tr₁ st₁' (.done ⟨d₁.setReg dst (fn (d₁.regs.get dst)), p.upper⟩))
    (htr₂ : x64EffectsTrace tr₂ st₂' (.done ⟨d₂.setReg dst (fn (d₂.regs.get dst)), p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (.fall (env.writeReg dst (env.readReg dst).toPubOrSec)) := by
  rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
  have hdst := (ctLowEq_readReg_taintValW hlow dst).eq_of_isPub
  exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec _)
    fun hp => congrArg fn (hdst (isPub_of_toPubOrSec hp))),
    slots_writeReg env dst _ ▸ hslotsIn, CallerStackPres.refl _ _ _ _⟩

private theorem ctCheckRorx_w3264_post {w : Width} {dst : Reg w} {src : RegOrMem w} {ta : Taint}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hs : checkReadRm env w src = some ta) (p : Std.Rco Int64) (cnt : Nat)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) src d₁ p fun a s =>
      .done ⟨s.setReg dst (a.rotateRight cnt), p.upper⟩))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) src d₂ p fun a s =>
      .done ⟨s.setReg dst (a.rotateRight cnt), p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (.fall (env.writeReg dst ta.toPubOrSec)) := by
  obtain ⟨_, _, _, _, _, rfl, rfl, ha, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
  rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (t := ta.toPubOrSec)
    (TaintValW.of_eq (toPubOrSec_eq_pub_or_sec ta) fun hp =>
      congrArg (BitVec.rotateRight · cnt) (ha.eq_of_isPub (isPub_of_toPubOrSec hp))),
    slots_writeReg env dst _ ▸ hslotsIn, CallerStackPres.refl _ _ _ _⟩

private theorem ctCheckBmiShift_w816_post {w : Width} {dst : Reg w}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {p : Std.Rco Int64}
    (htr₁ : x64EffectsTrace tr₁ st₁' (Kraken.Effects.undefined fun v => .done ⟨d₁.setReg dst v,
      p.upper⟩))
    (htr₂ : x64EffectsTrace tr₂ st₂'
      (Kraken.Effects.undefined fun v => .done ⟨d₂.setReg dst v, p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (.fall (env.writeReg dst .sec)) := by
  rcases htr₁ with ⟨_, rfl, rfl⟩; rcases htr₂ with ⟨_, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (TaintValW.sec_trivial _ _),
    slots_writeReg env dst .sec ▸ hslotsIn, CallerStackPres.refl _ _ _ _⟩

private theorem ctCheckBmiShift_w3264_post {w : Width} {dst : Reg w} {src1 : RegOrMem w}
    {src2 : Reg w} {ta : Taint}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hs : checkReadRm env w src1 = some ta) (p : Std.Rco Int64) (mask : Nat)
    (fn : w.type → Nat → w.type)
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) src1 d₁ p fun a s =>
      .done ⟨s.setReg dst (fn a ((s.regs.get src2).toNat &&& mask)), p.upper⟩))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) src1 d₂ p fun a s =>
      .done ⟨s.setReg dst (fn a ((s.regs.get src2).toNat &&& mask)), p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (.fall (env.writeReg dst (Taint.joinVal ta (env.readReg src2)))) := by
  obtain ⟨_, _, _, _, _, rfl, rfl, ha, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
  rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
  have hsrc2 := (ctLowEq_readReg_taintValW hlow src2).eq_of_isPub
  exact ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst (t := Taint.joinVal ta (env.readReg src2))
    (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
      have hjp := isPub_of_joinVal hp; rw [ha.eq_of_isPub hjp.1, hsrc2 hjp.2]),
    slots_writeReg env dst _ ▸ hslotsIn, CallerStackPres.refl _ _ _ _⟩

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
  | cld | std | cbw | cwd | movs _ | stos _ | div _ | idiv _
  | movbe _ _ | bsf _ _ | bsr _ _ | bt _ _ | bts _ _ | btr _ _ | btc _ _ | xchg _ _
  | andn _ _ _ | bextr _ _ _ | blsi _ _ | blsmsk _ _ | blsr _ _ | bzhi _ _ _
  | pdep _ _ _ | pext _ _ _ | jrcxz _ | loop _ _ => dsimp only [ctCheckOp] at hchk; cases hchk
  | add _ _ => exact ctCheckAdd_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p htr₁ htr₂
  | sub _ _ => exact ctCheckSub_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p htr₁ htr₂
  | xor _ _ => exact ctCheckXor_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p htr₁ htr₂
  | push _ => exact ctCheckPush_sound hspEq hdepth hslotsIn hlow hchk p htr₁ htr₂
  | pop _ => exact ctCheckPop_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p htr₁ htr₂
  | call _ => exact ctCheckCall_sound hspEq hdepth hslotsIn hlow hchk p htr₁ htr₂
  | ret => exact ctCheckRet_sound hlow hchk p htr₁ htr₂
  | mul _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckMul1_core hslotsIn hlow hchk p
      (fun a b => BitVec.ofInt 16 (a.unsigned * b.unsigned))
      (· * ·) (fun a b => BitVec.ofInt w.bits ((a.unsigned * b.unsigned) >>> w.bits))
      (fun a b => (a * b).unsigned != a.unsigned * b.unsigned) htr₁ htr₂
  | imul1 _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckMul1_core hslotsIn hlow hchk p
      (fun a b => BitVec.ofInt 16 (a.toInt * b.toInt))
      (fun a b => (BitVec.ofInt (w.bits * 2) (a.toInt * b.toInt)).take w.bits)
      (fun a b => ((BitVec.ofInt (w.bits * 2) (a.toInt * b.toInt)).drop w.bits).setWidth _)
      (fun a b => a.toInt * b.toInt != (BitVec.ofInt w.bits (a.toInt * b.toInt)).toInt) htr₁ htr₂
  | mov dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨t, hs, hchk⟩ := hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨env', hw, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    obtain ⟨_, _, _, _, _, rfl, rfl, hv, hk1, hk2⟩ := checkReadOpd_sound hlow hs p htr₁ htr₂
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteDst_sound hspEq hdepth hdisjScr hslotsIn hlow hw hv p hk1 hk2
    obtain ⟨heq, hpost⟩ :=
      step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | movsx _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckUnaryRmDst_sound hspEq hdepth hdisjScr hslotsIn hlow (fun _ => env.flags) hchk
      (fun v s => (v.signExtend w.bits, s))
      (fun _ _ _ _ _ ha hfl =>
        ⟨fun hp => congrArg (·.signExtend w.bits) (ha.eq_of_isPub (isPub_of_toPubOrSec hp)), hfl⟩)
      p htr₁ htr₂
  | movzx _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckUnaryRmDst_sound hspEq hdepth hdisjScr hslotsIn hlow (fun _ => env.flags) hchk
      (fun v s => (v.zeroExtend w.bits, s))
      (fun _ _ _ _ _ ha hfl =>
        ⟨fun hp => congrArg (·.zeroExtend w.bits) (ha.eq_of_isPub (isPub_of_toPubOrSec hp)), hfl⟩)
      p htr₁ htr₂
  | not _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckUnaryRmDst_sound hspEq hdepth hdisjScr hslotsIn hlow (fun _ => env.flags) hchk
      (fun a s => (~~~a, s))
      (fun _ _ _ _ _ ha hfl =>
        ⟨fun hp => congrArg (~~~·) (ha.eq_of_isPub (isPub_of_toPubOrSec hp)), hfl⟩)
      p htr₁ htr₂
  | inc _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckUnaryRmDst_sound hspEq hdepth hdisjScr hslotsIn hlow
      (fun ta => Taint.joinVal ta.toPubOrSec env.flags) hchk
      (fun a s => (a + 1, StatusFlags.from_result (a + 1)
        { cf := s.cf, af := ((a + 1).take 4).unsigned != (a.take 4).unsigned + 1,
          of := (a + 1).signed != a.signed + 1 }))
      (fun _ _ _ _ _ ha hfl =>
        ⟨fun hp => congrArg (· + 1) (ha.eq_of_isPub (isPub_of_toPubOrSec hp)),
         fun hp => by
           have hjp := isPub_of_joinVal hp
           rw [ha.eq_of_isPub (isPub_of_toPubOrSec hjp.1), (hfl hjp.2).1]
           exact flagsLowEq_from_result rfl rfl rfl⟩)
      p htr₁ htr₂
  | dec _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckUnaryRmDst_sound hspEq hdepth hdisjScr hslotsIn hlow
      (fun ta => Taint.joinVal ta.toPubOrSec env.flags) hchk
      (fun a s => (a - 1, StatusFlags.from_result (a - 1)
        { cf := s.cf, af := ((a - 1).take 4).unsigned != (a.take 4).unsigned - 1,
          of := (a - 1).signed != a.signed - 1 }))
      (fun _ _ _ _ _ ha hfl =>
        ⟨fun hp => congrArg (· - 1) (ha.eq_of_isPub (isPub_of_toPubOrSec hp)),
         fun hp => by
           have hjp := isPub_of_joinVal hp
           rw [ha.eq_of_isPub (isPub_of_toPubOrSec hjp.1), (hfl hjp.2).1]
           exact flagsLowEq_from_result rfl rfl rfl⟩)
      p htr₁ htr₂
  | neg _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckUnaryRmDst_sound hspEq hdepth hdisjScr hslotsIn hlow
      (fun ta => Taint.joinVal ta.toPubOrSec env.flags) hchk
      (fun a _ => (-a, StatusFlags.from_result (-a)
        { cf := a != 0, af := a.take 4 != 0, of := (-a).signed != -a.signed }))
      (fun _ _ _ _ _ ha _ =>
        ⟨fun hp => congrArg (-·) (ha.eq_of_isPub (isPub_of_toPubOrSec hp)),
         fun hp => by
           have hjp := isPub_of_joinVal hp
           rw [ha.eq_of_isPub (isPub_of_toPubOrSec hjp.1)]
           exact flagsLowEq_from_result rfl rfl rfl⟩)
      p htr₁ htr₂
  | setcc cc dst =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨env', hw, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    have hv := TaintValW.of_eq (sp₀ := sp₀) (scrBases := scrBufs.map Prod.fst) (curRa := curRa)
      (v₁ := BitVec.ofNat w.bits (cc.interp d₁.status).toNat)
      (v₂ := BitVec.ofNat w.bits (cc.interp d₂.status).toNat) (toPubOrSec_eq_pub_or_sec env.flags)
      fun hp => by rw [condCode_interp_eq_of_flagsLowEq (hlow.2.2.1 (isPub_of_toPubOrSec hp)) cc]
    obtain ⟨_, _, _, _, _, rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
      checkWriteDst_sound hspEq hdepth hdisjScr hslotsIn hlow hw hv p htr₁ htr₂
    obtain ⟨heq, hpost⟩ :=
      step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | cmovcc cc dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨sT, hs, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    obtain ⟨_, _, _, v1, v2, rfl, rfl, hv, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
    have hres : TaintValW sp₀ (scrBufs.map Prod.fst) curRa
        (if env.flags.isPub then Taint.join (env.readReg dst) sT else .sec)
        (if cc.interp d₁.status then v1 else d₁.regs.get dst)
        (if cc.interp d₂.status then v2 else d₂.regs.get dst) := by
      by_cases hf : env.flags.isPub = true
      · simp only [hf, ↓reduceIte]; rw [condCode_interp_eq_of_flagsLowEq (hlow.2.2.1 hf) cc]
        have hdt := ctLowEq_readReg_taintValW hlow dst
        cases hc : cc.interp d₂.status
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases w with
          | W64 => exact hdt.mono (taint_le_join_left _ _)
          | W32 | W16 | W8 => exact fun hp => hdt (taint_isPub_join_left hp)
        · simp only [↓reduceIte]
          cases w with
          | W64 => exact hv.mono (taint_le_join_right _ _)
          | W32 | W16 | W8 => exact fun hp => hv (taint_isPub_join_right hp)
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact TaintValW.sec_trivial _ _
    obtain ⟨heq, hpost⟩ := step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂)
      (ctLowEq_writeReg hlow dst hres) (slots_writeReg env dst _ ▸ hslotsIn)
      (CallerStackPres.refl _ _ _ _) hd1 hd2
    exact ⟨by rw [heq], hpost⟩
  | lea dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp] at hchk; rw [Option.some.injEq] at hchk; subst hchk
    rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, rfl, ctLowEq_writeReg hlow dst ?_,
      slots_writeReg env dst _ ▸ hslotsIn, CallerStackPres.refl _ _ _ _⟩
    match ha : checkAddr env src with
    | none => cases w <;> exact TaintValW.sec_trivial _ _
    | some addrT =>
      obtain ⟨htv, heq⟩ := checkAddr_sound hlow ha p
      cases w with
      | W64 => rw [TaintValW, zeroExtend_64]; exact htv
      | W32 | W16 | W8 => exact fun _ => congrArg (BitVec.zeroExtend _) heq
  | adc _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckBinOpdRm_sound hspEq hdepth hdisjScr hslotsIn hlow hchk
      (fun a b c => a + b + c)
      (fun a b v c => {
        cf := v.unsigned != a.unsigned + b.unsigned + c,
        af := (v.take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned + c,
        of := v.signed != a.signed + b.signed + c })
      p htr₁ htr₂
  | sbb _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckBinOpdRm_sound hspEq hdepth hdisjScr hslotsIn hlow hchk
      (fun a b c => b - a - c)
      (fun a b v c => {
        cf := v.unsigned != b.unsigned - a.unsigned - c,
        af := (v.take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned - c,
        of := v.signed != b.signed - a.signed - c })
      p htr₁ htr₂
  | adcx _ _ =>
    dsimp only [Operation.interp, Reg.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckAdcxAdox_sound hslotsIn hlow hchk p
      StatusFlags.cf (fun st c => { st with cf := c })
      (fun _ _ _ h => ⟨h.1, rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩) htr₁ htr₂
  | adox _ _ =>
    dsimp only [Operation.interp, Reg.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckAdcxAdox_sound hslotsIn hlow hchk p
      StatusFlags.of (fun st c => { st with of := c })
      (fun _ _ _ h => ⟨h.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, rfl⟩) htr₁ htr₂
  | cmp a b | test a b =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, ha', hchk⟩ := hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨tb, hb', hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    obtain ⟨_, _, _, _, _, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow ha' p htr₁ htr₂
    obtain ⟨_, _, _, _, _, rfl, rfl, hb, hd1, hd2⟩ := checkReadOpd_sound hlow hb' p hk1 hk2
    first | (rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩)
          | (rcases hd1 with ⟨_, rfl, rfl⟩; rcases hd2 with ⟨_, rfl, rfl⟩)
    refine ⟨rfl, rfl, rfl, ctLowEq_setFlags hlow (Taint.joinVal ta tb) fun hp => ?_,
      hslotsIn, CallerStackPres.refl _ _ _ _⟩
    have hjp := isPub_of_joinVal hp
    rw [ha.eq_of_isPub hjp.1, hb.eq_of_isPub hjp.2]
    exact flagsLowEq_from_result rfl rfl rfl
  | mulx rHi rLo src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    obtain ⟨_, _, _, _, _, rfl, rfl, ha, hd1, hd2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
    rcases hd1 with ⟨rfl, rfl⟩; rcases hd2 with ⟨rfl, rfl⟩
    let j := Taint.joinVal ta (env.readReg (.low .rdx w))
    have hrdx := (ctLowEq_readReg_taintValW hlow (.low .rdx w)).eq_of_isPub
    refine ⟨rfl, rfl, rfl, ctLowEq_writeReg (ctLowEq_writeReg hlow rLo (t := j)
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        have hjp := isPub_of_joinVal hp; rw [ha.eq_of_isPub hjp.1, hrdx hjp.2]))
      rHi (t := j)
      (TaintValW.of_eq (joinVal_eq_pub_or_sec _ _) fun hp => by
        have hjp := isPub_of_joinVal hp; rw [ha.eq_of_isPub hjp.1, hrdx hjp.2]),
      by rw [slots_writeReg, slots_writeReg]; exact hslotsIn,
      CallerStackPres.refl _ _ _ _⟩
  | imul dstOpt src1 src2 =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs1, hchk⟩ := hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨tb, hs2, hchk⟩ := hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨env', hw, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    obtain ⟨_, _, _, a1, a2, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow hs1 p htr₁ htr₂
    obtain ⟨_, _, _, b1, b2, rfl, rfl, hb, hk1', hk2'⟩ := checkReadOpd_sound hlow hs2 p hk1 hk2
    have hv := TaintValW.of_eq (sp₀ := sp₀) (scrBases := scrBufs.map Prod.fst)
      (curRa := curRa) (v₁ := a1 * b1) (v₂ := a2 * b2) (joinVal_eq_pub_or_sec ta tb)
      fun hp => by have hjp := isPub_of_joinVal hp; rw [ha.eq_of_isPub hjp.1, hb.eq_of_isPub hjp.2]
    cases dstOpt <;> (
      obtain ⟨_, _, _, _, _, rfl, rfl, hlow1, hsin', hpres, hu1, hu2⟩ :=
        checkWriteDst_sound hspEq hdepth hdisjScr hslotsIn hlow hw hv p hk1' hk2'
      rcases hu1 with ⟨_, _, _, _, rfl, rfl⟩; rcases hu2 with ⟨_, _, _, _, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, ctLowEq_setFlags hlow1 .sec (fun h => by cases h), hsin', hpres⟩)
  | and _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckBinRmOpd_sound hspEq hdepth hdisjScr hslotsIn hlow hchk (· &&& ·) p htr₁ htr₂
  | or _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp, bind] at hchk
    exact ctCheckBinRmOpd_sound hspEq hdepth hdisjScr hslotsIn hlow hchk (· ||| ·) p htr₁ htr₂
  | shl _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp] at hchk
    exact ctCheckShift_cf_of_sound hspEq hdepth hdisjScr hslotsIn hlow hchk
      (· <<< ·) (fun a c => (a <<< (c - 1)).msb) (fun v a => v.msb != a.msb) p htr₁ htr₂
  | shr _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp] at hchk
    exact ctCheckShift_cf_of_sound hspEq hdepth hdisjScr hslotsIn hlow hchk
      BitVec.ushiftRight (fun a c => a.getLsbD (c - 1)) (fun _ a => a.msb) p htr₁ htr₂
  | sar _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp] at hchk
    exact ctCheckShift_of_sound hspEq hdepth hdisjScr hslotsIn hlow hchk
      BitVec.sshiftRight (fun a c => (a.sshiftRight (c - 1)).getLsbD 0) p htr₁ htr₂
  | rol _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp] at hchk
    exact ctCheckRot_sound hspEq hdepth hdisjScr hslotsIn hlow hchk
      BitVec.rotateLeft (fun v => v.getLsbD 0) p htr₁ htr₂
  | ror _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp] at hchk
    exact ctCheckRot_sound hspEq hdepth hdisjScr hslotsIn hlow hchk
      BitVec.rotateRight BitVec.msb p htr₁ htr₂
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
    dsimp only [ctCheckOp] at hchk; rw [Option.some.injEq] at hchk; subst hchk
    cases w with
    | W8 | W16 => exact ctCheckBmiShift_w816_post hslotsIn hlow htr₁ htr₂
    | W32 =>
      exact ctCheckBswap_wide_post hslotsIn hlow
        (fun a => (a.take 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.drop 24).setWidth _)
        htr₁ htr₂
    | W64 =>
      exact ctCheckBswap_wide_post hslotsIn hlow
        (fun a => (a.take 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8
          ++ a.extractLsb' 32 8 ++ a.extractLsb' 40 8
          ++ a.extractLsb' 48 8 ++ a.drop 56).setWidth _)
        htr₁ htr₂
  | lzcnt dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    exact ctCheckBitcnt_wide_post hslotsIn hlow hs p BitVec.clz htr₁ htr₂
  | tzcnt dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    exact ctCheckBitcnt_wide_post hslotsIn hlow hs p BitVec.ctz htr₁ htr₂
  | popcnt dst src =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    exact ctCheckPopcnt_wide_post hslotsIn hlow hs p htr₁ htr₂
  | shlx dst src1 src2 =>
    dsimp only [Operation.interp, Reg.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    cases w <;> exact ctCheckBmiShift_w3264_post hslotsIn hlow hs p _ (· <<< ·) htr₁ htr₂
  | shrx dst src1 src2 =>
    dsimp only [Operation.interp, Reg.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    cases w <;> exact ctCheckBmiShift_w3264_post hslotsIn hlow hs p _ BitVec.ushiftRight htr₁ htr₂
  | sarx dst src1 src2 =>
    dsimp only [Operation.interp, Reg.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    cases w <;> exact ctCheckBmiShift_w3264_post hslotsIn hlow hs p _ BitVec.sshiftRight htr₁ htr₂
  | rorx dst src imm =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨ta, hs, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    cases w
    · exact ctCheckRorx_w3264_post hslotsIn hlow hs p
        (((imm.interp! p).toBitVec.take 8).toNat &&& 31) htr₁ htr₂
    · exact ctCheckRorx_w3264_post hslotsIn hlow hs p
        (((imm.interp! p).toBitVec.take 8).toNat &&& 31) htr₁ htr₂
    · exact ctCheckRorx_w3264_post hslotsIn hlow hs p
        (((imm.interp! p).toBitVec.take 8).toNat &&& 31) htr₁ htr₂
    · exact ctCheckRorx_w3264_post hslotsIn hlow hs p
        (((imm.interp! p).toBitVec.take 8).toNat &&& 63) htr₁ htr₂
  | jcc cc tgt =>
    dsimp only [Operation.interp] at htr₁ htr₂; dsimp only [ctCheckOp] at hchk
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
    · rw [Bool.eq_false_iff.mpr hf] at hchk; cases hchk
  | jmp tgt =>
    dsimp only [Operation.interp] at htr₁ htr₂
    cases tgt with
    | reg _ | mem _ => dsimp only [ctCheckOp] at hchk; cases hchk
    | rel c =>
      dsimp only [ctCheckOp, bind] at hchk
      rw [Option.bind_eq_some_iff] at hchk; obtain ⟨lbl, hl, hchk⟩ := hchk
      rw [Option.some.injEq] at hchk; subst hchk
      simp only [RelRegOrMem.interp, relTargetLabel_interp hl,
        Int64.ofBitVec_toBitVec] at htr₁ htr₂
      rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, hlow, hslotsIn, CallerStackPres.refl _ _ _ _⟩
  | nop =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp] at hchk; rw [Option.some.injEq] at hchk; subst hchk
    exact step_done_fall hlow hslotsIn (CallerStackPres.refl _ _ _ _) htr₁ htr₂
  | prefetch _ _ =>
    dsimp only [Operation.interp] at htr₁ htr₂
    dsimp only [ctCheckOp, bind] at hchk
    rw [Option.bind_eq_some_iff] at hchk; obtain ⟨_, _, hchk⟩ := hchk
    rw [Option.some.injEq] at hchk; subst hchk
    exact step_done_fall hlow hslotsIn (CallerStackPres.refl _ _ _ _) htr₁ htr₂

public theorem ctCheckInstr_sound {ins : Instr} {res : InstrStepResult}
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
  dsimp only [Instr.interp] at htr₁ htr₂
  simp only [x64EffectsTrace] at htr₁ htr₂
  rcases htr₁ with ⟨t1, rfl, hk1⟩; rcases htr₂ with ⟨t2, rfl, hk2⟩
  cases ins with
  | regular asz _ op =>
    cases asz with
    | W8 | W16 | W32 => dsimp only [ctCheckInstr] at hchk; cases hchk
    | W64 =>
      obtain ⟨heq, hpost⟩ := ctCheckOp_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p hk1 hk2
      exact ⟨by rw [heq], hpost⟩
  | avx asz _ op =>
    cases asz with
    | W8 | W16 | W32 => dsimp only [ctCheckInstr] at hchk; cases hchk
    | W64 =>
      obtain ⟨heq, hpost⟩ := ctCheckAvxOp_sound hspEq hdepth hdisjScr hslotsIn hlow hchk p hk1 hk2
      exact ⟨by rw [heq], hpost⟩

end InstrSound

end LeanQbe.T.Amd64.Native

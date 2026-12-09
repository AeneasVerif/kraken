/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x SoC Clock-Domain Crossing Primitives (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc`)

Self-contained Quartz V2 CDC building blocks owning their internal `MultiReg` synchronizers
with explicit `rst : .bool` (Spec Decisions 13 & 19), matching `cram_axi` silicon bit-for-bit:
- `MultiRegState (w : Nat)` / `MultiReg1` / `MultiReg64` (`2 * w` FF): 2-stage synchronizer.
- `PulseSync` (`4` FF = `toggleI` + `sync : MultiReg1` + `toggleOR`): 1-way toggle-to-pulse sync.
- `BlindXfer` (`9` FF = `blind` + `fwd : PulseSync` + `ack : PulseSync`): acknowledged pulse
  transfer with blind-window lockout (`5` core + `4` MultiReg = `9` FF; `4 × 9 = 36` FF in
  `ticktimer`).
- `BusSync64` (`274` FF = `o` + `ibuffer` + `bufSync : MultiReg64` + `count` + `starter` +
  `pingO1` + `ping : PulseSync` + `pong : PulseSync`): atomic 64-bit ping-pong bus synchronizer
  (`142` core + `132` MultiReg = `274` FF; `2 × 274 = 548` FF in `ticktimer`).

Exact `ticktimer` + `multiregimpl0..15` CDC flop accounting:
`2 × MultiReg1 (4) + 4 × BlindXfer (36) + 2 × BusSync64 (548) = 588` FF
(`304` ticktimer CDC core + `284` `multiregimpl0..15`).

Strictly RTL + `.Wf` / `*_rel` parametricity proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

/-! ## 1. Self-Contained CDC State & I/O Types (`quartz_struct!`) -/

public section

quartz_struct! MultiReg1 where
  stage0 : BitVec 1
  stage1 : BitVec 1

quartz_struct! MultiReg64 where
  stage0 : BitVec 64
  stage1 : BitVec 64

quartz_struct! PulseSyncState where
  toggleI  : BitVec 1
  sync     : MultiReg1
  toggleOR : BitVec 1

quartz_struct! PulseSyncStepIn where
  rst : BitVec 1
  st  : PulseSyncState
  inp : BitVec 1

quartz_struct! PulseSyncStepOut where
  next     : PulseSyncState
  pulseOut : BitVec 1

quartz_struct! BlindXferState where
  blind : BitVec 1
  fwd   : PulseSyncState
  ack   : PulseSyncState

quartz_struct! BlindXferStepIn where
  rst : BitVec 1
  st  : BlindXferState
  inp : BitVec 1

quartz_struct! BlindXferStepOut where
  next     : BlindXferState
  pulseOut : BitVec 1

quartz_struct! BusSync64State where
  o       : BitVec 64
  ibuffer : BitVec 64
  bufSync : MultiReg64
  count   : BitVec 8
  starter : BitVec 1
  pingO1  : BitVec 1
  ping    : PulseSyncState
  pong    : PulseSyncState

quartz_struct! BusSync64StepIn where
  rst   : BitVec 1
  st    : BusSync64State
  inp64 : BitVec 64

quartz_struct! BusSync64StepOut where
  next  : BusSync64State
  o     : BitVec 64
  pongO : BitVec 1

end

@[expose] public section

/-- Parametric 2-stage CDC synchronizer state (`2 * w` FF, for arbitrary width `w`). -/
abbrev MultiRegState (w : Nat) : QType := .struct "MultiRegState"
  [ ("stage0", .bits w), ("stage1", .bits w) ]

/-- Exact bit-width & zero-padding checks matching `cram_axi` silicon 1:1. -/
theorem cdc_layout_checks :
    MultiReg1.qtype.size = 2 ∧ MultiReg1.qtype.hasNoPadding = true ∧
    MultiReg64.qtype.size = 128 ∧ MultiReg64.qtype.hasNoPadding = true ∧
    PulseSyncState.qtype.size = 4 ∧ PulseSyncState.qtype.hasNoPadding = true ∧
    BlindXferState.qtype.size = 9 ∧ BlindXferState.qtype.hasNoPadding = true ∧
    BusSync64State.qtype.size = 274 ∧ BusSync64State.qtype.hasNoPadding = true ∧
    2 * MultiReg1.qtype.size + 4 * BlindXferState.qtype.size + 2 * BusSync64State.qtype.size =
      588 := by
  decide

/-! ## 2. Tier-2 Combinators (`QEExpr`): `MultiReg`, `PulseSync`, `BlindXfer`, `BusSync64` -/

/-- Step a parametric 2-stage `MultiRegState w` (`stage0 ← din`, `stage1 ← stage0`). -/
def stepMultiReg {w : Nat} {var fn}
    (st : QExpr var fn (MultiRegState w)) (din : QExpr var fn (.bits w)) :
    QEExpr var fn (MultiRegState w) :=
  (quartz| { stage0 := $din, stage1 := ($st).stage0 : MultiRegState w })

/-- Step a 1-bit `MultiReg1` (`stage0 ← din`, `stage1 ← stage0`). -/
def stepMultiReg1 {var fn}
    (st : QExpr var fn MultiReg1.qtype) (din : QExpr var fn .bool) :
    QEExpr var fn MultiReg1.qtype :=
  (quartz| { stage0 := $din, stage1 := ($st).stage0 : MultiReg1.qtype })

/-- Step a 64-bit `MultiReg64` (`stage0 ← din`, `stage1 ← stage0`). -/
def stepMultiReg64 {var fn}
    (st : QExpr var fn MultiReg64.qtype) (din : QExpr var fn (.bits 64)) :
    QEExpr var fn MultiReg64.qtype :=
  (quartz| { stage0 := $din, stage1 := ($st).stage0 : MultiReg64.qtype })

/-- Step a self-contained 1-way `PulseSync` (`4` FF) with explicit `rst : .bool`. -/
def stepPulseSyncCore {var fn}
    (rst : QExpr var fn .bool) (st : QExpr var fn PulseSyncState.qtype) (inp : QExpr var fn .bool) :
    QEExpr var fn PulseSyncStepOut.qtype :=
  (quartz|
    let rst := $rst; let st := $st; let inp := $inp
    let syncOut := st.sync.stage1
    let pulseOut := syncOut ^^^ st.toggleOR
    let sync' := $(stepMultiReg1 (quartz| st.sync) (quartz| st.toggleI))
    let next : PulseSyncState.qtype := {
      toggleI  := if rst then false else st.toggleI ^^^ inp,
      sync     := sync',
      toggleOR := syncOut
    }
    { next := next, pulseOut := pulseOut : PulseSyncStepOut.qtype })

/-- Step a self-contained acknowledged `BlindXfer` (`9` FF) with explicit `rst : .bool`. -/
def stepBlindXferCore {var fn}
    (rst : QExpr var fn .bool) (st : QExpr var fn BlindXferState.qtype) (inp : QExpr var fn .bool) :
    QEExpr var fn BlindXferStepOut.qtype :=
  (quartz|
    let rst := $rst; let st := $st; let inp := $inp
    let fwdRes := $(stepPulseSyncCore (quartz| rst) (quartz| st.fwd) (quartz| inp && !st.blind))
    let ackRes := $(stepPulseSyncCore (quartz| rst) (quartz| st.ack) (quartz| fwdRes.pulseOut))
    let blind' :=
      if rst then false else if ackRes.pulseOut then false else if inp then true else st.blind
    let next : BlindXferState.qtype := { blind := blind', fwd := fwdRes.next, ack := ackRes.next }
    { next := next, pulseOut := fwdRes.pulseOut : BlindXferStepOut.qtype })

/-- Step a self-contained 64-bit `BusSync64` (`274` FF) with explicit `rst : .bool`. -/
def stepBusSync64Core {var fn}
    (rst : QExpr var fn .bool) (st : QExpr var fn BusSync64State.qtype) (inp64
      : QExpr var fn (.bits 64)) :
    QEExpr var fn BusSync64StepOut.qtype :=
  (quartz|
    let rst := $rst; let st := $st; let inp64 := $inp64
    let pingO0 := st.ping.sync.stage1 ^^^ st.ping.toggleOR
    let pongO  := st.pong.sync.stage1 ^^^ st.pong.toggleOR
    let done   := st.count == 0#8
    let pingI  := st.starter || pongO || done
    let cnt'   := if rst || pingI then 128#8 else if done then st.count else st.count - 1#8
    let pingRes := $(stepPulseSyncCore (quartz| rst) (quartz| st.ping) (quartz| pingI))
    let pongRes := $(stepPulseSyncCore (quartz| rst) (quartz| st.pong) (quartz| st.pingO1))
    let bufSync' := $(stepMultiReg64 (quartz| st.bufSync) (quartz| st.ibuffer))
    let next : BusSync64State.qtype := {
      o       := if st.pingO1 then st.bufSync.stage1 else st.o,
      ibuffer := if pongO then inp64 else st.ibuffer,
      bufSync := bufSync',
      count   := cnt',
      starter := rst,
      pingO1  := if rst then false else pingO0,
      ping    := pingRes.next,
      pong    := pongRes.next
    }
    { next := next, o := st.o, pongO := pongO : BusSync64StepOut.qtype })

/-! ## 3. Tier-3 `QFns` Kernels (`pulseSyncFn`, `blindXferFn`, `busSync64Fn`) -/

/-- Tier-3 `QFns` kernel for `PulseSync` (`4` FF). -/
def pulseSyncFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn PulseSyncStepIn.qtype PulseSyncStepOut.qtype :=
  (quartz|
    fn stepPulseSync (arg : PulseSyncStepIn.qtype) : PulseSyncStepOut.qtype :=
      $(stepPulseSyncCore (quartz| arg.rst) (quartz| arg.st) (quartz| arg.inp)))

/-- Tier-3 `QFns` kernel for `BlindXfer` (`9` FF). -/
def blindXferFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn BlindXferStepIn.qtype BlindXferStepOut.qtype :=
  (quartz|
    fn stepBlindXfer (arg : BlindXferStepIn.qtype) : BlindXferStepOut.qtype :=
      $(stepBlindXferCore (quartz| arg.rst) (quartz| arg.st) (quartz| arg.inp)))

/-- Tier-3 `QFns` kernel for `BusSync64` (`274` FF). -/
def busSync64Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn BusSync64StepIn.qtype BusSync64StepOut.qtype :=
  (quartz|
    fn stepBusSync64 (arg : BusSync64StepIn.qtype) : BusSync64StepOut.qtype :=
      $(stepBusSync64Core (quartz| arg.rst) (quartz| arg.st) (quartz| arg.inp64)))

/-! ## 4. Parametricity (`*_rel`) & `.Wf` Theorems (`<= std3`) -/

section RelLemmas
variable {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
variable {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}

theorem stepMultiReg_rel {w : Nat}
    {s1 : QExpr var1 fn1 (MultiRegState w)} {s2 : QExpr var2 fn2 (MultiRegState w)}
    {d1 : QExpr var1 fn1 (.bits w)} {d2 : QExpr var2 fn2 (.bits w)}
    (hs : QExprRel Γv Γf s1 s2) (hd : QExprRel Γv Γf d1 d2) :
    QEExprRel Γv Γf (stepMultiReg s1 d1) (stepMultiReg s2 d2) := by
  unfold stepMultiReg
  refine .bind _ (.upd _ (.const _) (.const _) hd) fun _ _ =>
    .upd _ (.const _) (.var (.head _)) (.get _ (hs.mono (fun _ h => .tail _ h) (fun _ h =>
      h)) (.const _))

theorem stepMultiReg1_rel
    {s1 : QExpr var1 fn1 MultiReg1.qtype} {s2 : QExpr var2 fn2 MultiReg1.qtype}
    {d1 : QExpr var1 fn1 .bool} {d2 : QExpr var2 fn2 .bool}
    (hs : QExprRel Γv Γf s1 s2) (hd : QExprRel Γv Γf d1 d2) :
    QEExprRel Γv Γf (stepMultiReg1 s1 d1) (stepMultiReg1 s2 d2) := by
  unfold stepMultiReg1
  refine .bind _ (.upd _ (.const _) (.const _) hd) fun _ _ =>
    .upd _ (.const _) (.var (.head _)) (.get _ (hs.mono (fun _ h => .tail _ h) (fun _ h =>
      h)) (.const _))

theorem stepMultiReg64_rel
    {s1 : QExpr var1 fn1 MultiReg64.qtype} {s2 : QExpr var2 fn2 MultiReg64.qtype}
    {d1 : QExpr var1 fn1 (.bits 64)} {d2 : QExpr var2 fn2 (.bits 64)}
    (hs : QExprRel Γv Γf s1 s2) (hd : QExprRel Γv Γf d1 d2) :
    QEExprRel Γv Γf (stepMultiReg64 s1 d1) (stepMultiReg64 s2 d2) := by
  unfold stepMultiReg64
  refine .bind _ (.upd _ (.const _) (.const _) hd) fun _ _ =>
    .upd _ (.const _) (.var (.head _)) (.get _ (hs.mono (fun _ h => .tail _ h) (fun _ h =>
      h)) (.const _))

theorem stepPulseSyncCore_rel
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {s1 : QExpr var1 fn1 PulseSyncState.qtype} {s2 : QExpr var2 fn2 PulseSyncState.qtype}
    {i1 : QExpr var1 fn1 .bool} {i2 : QExpr var2 fn2 .bool}
    (hr : QExprRel Γv Γf r1 r2) (hs : QExprRel Γv Γf s1 s2) (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (stepPulseSyncCore r1 s1 i1) (stepPulseSyncCore r2 s2 i2) := by
  unfold stepPulseSyncCore stepMultiReg1
  refine .letE _ hr fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hi.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ => ?_
  quartz_wf

theorem stepBlindXferCore_rel
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {s1 : QExpr var1 fn1 BlindXferState.qtype} {s2 : QExpr var2 fn2 BlindXferState.qtype}
    {i1 : QExpr var1 fn1 .bool} {i2 : QExpr var2 fn2 .bool}
    (hr : QExprRel Γv Γf r1 r2) (hs : QExprRel Γv Γf s1 s2) (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (stepBlindXferCore r1 s1 i1) (stepBlindXferCore r2 s2 i2) := by
  unfold stepBlindXferCore stepPulseSyncCore stepMultiReg1
  refine .letE _ hr fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hi.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ => ?_
  quartz_wf

theorem stepBusSync64Core_rel
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {s1 : QExpr var1 fn1 BusSync64State.qtype} {s2 : QExpr var2 fn2 BusSync64State.qtype}
    {i1 : QExpr var1 fn1 (.bits 64)} {i2 : QExpr var2 fn2 (.bits 64)}
    (hr : QExprRel Γv Γf r1 r2) (hs : QExprRel Γv Γf s1 s2) (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (stepBusSync64Core r1 s1 i1) (stepBusSync64Core r2 s2 i2) := by
  unfold stepBusSync64Core stepPulseSyncCore stepMultiReg1 stepMultiReg64
  refine .letE _ hr fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hi.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ => ?_
  quartz_wf

end RelLemmas

theorem pulseSyncFn_wf : QFns.Wf pulseSyncFn := by
  unfold pulseSyncFn stepPulseSyncCore stepMultiReg1; quartz_wf

theorem blindXferFn_wf : QFns.Wf blindXferFn := by
  unfold blindXferFn stepBlindXferCore stepPulseSyncCore stepMultiReg1; quartz_wf

theorem busSync64Fn_wf : QFns.Wf busSync64Fn := by
  unfold busSync64Fn stepBusSync64Core stepPulseSyncCore stepMultiReg1 stepMultiReg64; quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc

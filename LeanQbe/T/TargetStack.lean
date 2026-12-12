/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Target

/-!
# Additive Stack-Argument ABI Specification (`LeanQbe.T.TargetStack`)

Strictly additive, arch-free (`CoreHub`, `0` diff on `LeanQbe/Claims/*`, `<= std3`) target ABI
extensions for native `>6`-argument (x86-64 SysV) and `>8`-argument (AArch64 AAPCS64) stack-passed
arguments:

* `AbiLoc`: extends `AbiReg` with `.stack idx` for 8-byte stack parameter slots above `sp + raBytes`
  (SysV AMD64 ABI §3.2.2–3.2.3 & AAPCS64 §6.4.2, §6.8.2).
* `Isa.assignArgsStack` & `Isa.stackArgCount` & `Isa.inArgSlot`: sequential stack-slot assignment
  beyond `I.frame.argRegs.length`, plus unified incoming slot index `(F + raBytes) / 8 + j`.
* `StackArgCell` & `StackArgsMem`: owned-clobbered separation-logic contract leaving upper bits of
  `< 8`-byte stack arguments unspecified (matching Clang/BoringSSL C ABI).
* `Target.ArgsInStack`, `Target.EntryStack`, `Target.ExitStack`, `Target.FnSpecRoStack`,
  `FrameStackOk`: full SLRO + stack-argument behavioral contract with exact bridges
  `FnSpecRoStack.iff_fnSpecRo` (at `k_in = 0`) and `FnSpecRoStack.of_fnSpec`.
* `exprOutSlots` / `Fn.inferOutSlots`, `Hints.toLocalHints`, `Hints.shiftSpillSlots`,
  `Fn.backendOkStack`: frame-geometry and static-outSlots helpers.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open Std.ExtHashMap

section
@[expose] public section

/-! ## 1. Extended ABI Locations & Stack-Argument Assignment -/

/-- Extended ABI argument location: GPR register, vector register, or 8-byte stack argument slot
`idx` located at `sp + raBytes + 8 * idx` upon function entry. -/
inductive AbiLoc (Reg VReg : Type) : Ty → Type where
  | gpr   {t : Ty} (r : Reg)   : AbiLoc Reg VReg t
  | vec   {t : Ty} (v : VReg)  : AbiLoc Reg VReg t
  | stack {t : Ty} (idx : Nat) : AbiLoc Reg VReg t

/-- Embed a register-only `AbiReg` into `AbiLoc`. -/
def AbiReg.toAbiLoc {R V : Type} {t : Ty} : AbiReg R V t → AbiLoc R V t
  | .gpr r => .gpr r
  | .vec v => .vec v

/-- Lift a tuple of register-only `AbiReg`s into `AbiLoc`s. -/
def abiRegsToLocs {R V : Type} : {ts : List Ty} → Tup (AbiReg R V) ts → Tup (AbiLoc R V) ts
  | [], () => ()
  | _ :: _, (l, ls) => (l.toAbiLoc, abiRegsToLocs ls)

/-- Number of GPR-bank scalar parameters (`.bool` or `.bits _`) in a signature. -/
def Isa.gprArgCount : List Ty → Nat
  | [] => 0
  | .bool :: ts | .bits _ :: ts => Isa.gprArgCount ts + 1
  | .float _ :: ts | .pair _ _ :: ts => Isa.gprArgCount ts

/-- Assign GPR arguments to `gs`, spilling excess scalar arguments sequentially to `.stack si`,
`.stack (si + 1)`, … while assigning vector/float arguments to `vs`. -/
def Isa.assignSigStack (I : Isa) :
    (ts : List Ty) → List I.Reg → List I.VReg → Nat → Option (Tup (AbiLoc I.Reg I.VReg) ts)
  | [], _, _, _ => some ()
  | .bool :: ts, r :: gs, vs, si => (I.assignSigStack ts gs vs si).map (.gpr r, ·)
  | .bool :: ts, [], vs, si => (I.assignSigStack ts [] vs (si + 1)).map (.stack si, ·)
  | .bits n :: ts, r :: gs, vs, si =>
    if I.frame.bitWidths.contains n then (I.assignSigStack ts gs vs si).map (.gpr r, ·) else none
  | .bits n :: ts, [], vs, si =>
    if I.frame.bitWidths.contains n then (I.assignSigStack ts [] vs (si + 1)).map (.stack si, ·)
    else none
  | .float f :: ts, gs, v :: vs, si =>
    if I.vec.isAbiVec (.float f) then (I.assignSigStack ts gs vs si).map (.vec v, ·) else none
  | .pair a b :: ts, gs, v :: vs, si =>
    if I.vec.isAbiVec (.pair a b) then (I.assignSigStack ts gs vs si).map (.vec v, ·) else none
  | _, _, _, _ => none

/-- Assign incoming/outgoing argument locations allowing excess scalar arguments on the stack. -/
def Isa.assignArgsStack (I : Isa) (as : List Ty) : Option (Tup (AbiLoc I.Reg I.VReg) as) :=
  I.assignSigStack as I.frame.argRegs I.vec.vecArgRegs 0

/-- Number of 8-byte stack-passed scalar arguments in signature `as` for ISA `I`. -/
def Isa.stackArgCount (I : Isa) (as : List Ty) : Nat :=
  Isa.gprArgCount as - I.frame.argRegs.length

/-- Unified physical slot index (relative to post-prologue `sp' = sp0 - F`) of incoming stack
argument `j` (`0 ≤ j < k_in`): `(F + raBytes) / 8 + j`. -/
def Isa.inArgSlot (I : Isa) (h : I.Hints) (j : Nat) : Nat :=
  (I.frame.frameSize h.totalSlots + I.frame.raBytes) / 8 + j

/-- Count of `.stack _` entries in an `AbiLoc` tuple. -/
def abiLocStackCount {R V : Type} : {ts : List Ty} → Tup (AbiLoc R V) ts → Nat
  | [], () => 0
  | _ :: _, (.stack _, ls) => abiLocStackCount ls + 1
  | _ :: _, (.gpr _, ls) | _ :: _, (.vec _, ls) => abiLocStackCount ls

/-! ## 2. Frame-Geometry & Outgoing-Slot Hint Helpers -/

/-- Collapse `h.outSlots` into `h.nslots` (`h.nslots + h.outSlots`, `outSlots := 0`) while keeping
`slabBaseSlot`, `slabSlots`, `frameLocalSlots`, and `totalSlots` invariant. Reduces to `h` when
`h.outSlots = 0`. -/
def Hints.toLocalHints {R V C : Type} (h : Hints R V C) : Hints R V C :=
  { h with nslots := h.nslots + h.outSlots, outSlots := 0 }

/-- Shift a `Loc`'s slot index by `+ off` (`id` when `off = 0`). -/
def Loc.shiftSlot {R V C : Type} (off : Nat) : Loc R V C → Loc R V C
  | .slot i w => .slot (i + off) w
  | l => l

/-- Shift a `Move`'s slot index by `+ off` (`id` when `off = 0`). -/
def Move.shiftSlot {R V C : Type} (off : Nat) : Move R V C → Move R V C
  | .ld d i => .ld d (i + off)
  | .st i s => .st (i + off) s
  | .vld w d i => .vld w d (i + off)
  | .vst w i s => .vst w (i + off) s
  | mv => mv

/-- Shift a `PreStep`'s slot moves by `+ off`. -/
def PreStep.shiftSlot {R V C : Type} (off : Nat) (ps : PreStep R V C) : PreStep R V C :=
  { ps with moves := ps.moves.map (Move.shiftSlot off) }

/-- Shift an `Entry`'s slot locations by `+ off`. -/
def Entry.shiftSlot {R V C : Type} (off : Nat) (en : Entry R V C) : Entry R V C :=
  { en with
    live := en.live.map fun (sa, loc) => (sa, loc.shiftSlot off)
    ploc := en.ploc.map (Loc.shiftSlot off) }

/-- Map a function across all values stored in a `Trie`. -/
def Trie.mapVals {α β : Type} (f : α → β) : Trie α → Trie β
  | .empty => .empty
  | .node v e o => .node (v.map f) (e.mapVals f) (o.mapVals f)

/-- Shift all logical spill slot indices in `h.dest`, `h.entry`, and `h.pre` by `+ off`, setting
`outSlots := off` (no-op when `off = 0`). -/
def Hints.shiftSpillSlots {R V C : Type} (off : Nat) (h : Hints R V C) : Hints R V C :=
  if off == 0 then h
  else
    { h with
      dest := h.dest.mapVals (Loc.shiftSlot off)
      entry := h.entry.mapVals (Entry.shiftSlot off)
      pre := h.pre.mapVals (PreStep.shiftSlot off)
      outSlots := off }

mutual
/-- Maximum outgoing stack-argument slot count required across all `.call` and `.callTable` sites
in `e`. -/
def exprOutSlots (I : Isa) {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → Nat
  | .let_ _ k => exprOutSlots I (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k => exprOutSlots I (k ())
  | .load _ _ k => exprOutSlots I (k ())
  | .store _ _ k => exprOutSlots I k
  | .call _ (as := as) (bs := bs) _ k _ =>
    max (I.stackArgCount as) (exprOutSlots I (k (Tup.units bs)))
  | .callTable _ (as := as) (bs := bs) _ _ k =>
    max (I.stackArgCount as) (exprOutSlots I (k (Tup.units bs)))
  | .callInd _ (as := as) (bs := bs) _ k =>
    max (I.stackArgCount as) (exprOutSlots I (k (Tup.units bs)))
  | .stackalloc _ _ (ts := ts) body k =>
    max (exprOutSlots I (body () ())) (exprOutSlots I (k (Tup.units ts)))
  | .jnz _ t e => max (exprOutSlots I t) (exprOutSlots I e)
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group (sig := sig) bodies k =>
    max (blocksOutSlots I (bodies (Tup.units sig))) (exprOutSlots I (k (Tup.units sig)))

/-- Block-list companion of `exprOutSlots`. -/
def blocksOutSlots (I : Isa) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => max (exprOutSlots I (b (Tup.units _))) (blocksOutSlots I bs)
end

/-- Maximum outgoing stack-argument slots needed by `f` on ISA `I`. -/
def Fn.inferOutSlots (I : Isa) (f : Fn) : Nat :=
  exprOutSlots I (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))

mutual
/-- Stack-argument-aware `Expr.backendOk`: permits stack arguments on `.call` and `.callTable`
while restricting `.exit` tail-calls to register-only `assignArgs` (`k_exit = 0`). -/
def Expr.backendOkStack (I : Isa) {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ (ts := ts) op k =>
    I.supportsOp op.code op.args && (k (Tup.units ts)).backendOkStack I
  | .roAddr _ k => I.frame.roAddr?.isSome && I.isLegalTy i64 && (k ()).backendOkStack I
  | .fnAddr _ _ | .callInd _ _ _ => false
  | .load t _ k => I.isLegalTy i64 && I.isLegalTy t && (k ()).backendOkStack I
  | .store (t := t) _ _ k => I.isLegalTy i64 && I.isLegalTy t && k.backendOkStack I
  | .call _ (as := as) (bs := bs) _ k _ =>
    (I.assignArgsStack as).isSome && (I.assignRets bs).isSome &&
      (k (Tup.units bs)).backendOkStack I
  | .callTable _ (as := as) (bs := bs) _ _ k =>
    I.frame.callIdxReg?.isSome && I.isLegalTy i32 &&
      (I.assignArgsStack as).isSome && (I.assignRets bs).isSome &&
      (k (Tup.units bs)).backendOkStack I
  | .stackalloc size align (ts := ts) body k =>
    I.frame.spOff?.isSome && I.isLegalTy i64 && checkStackAllocOk size align &&
      ts.all I.isLegalTy && (body () ()).backendOkStack I && (k (Tup.units ts)).backendOkStack I
  | .jnz _ t e => I.isLegalTy .bool && t.backendOkStack I && e.backendOkStack I
  | .jump (ts := ts) _ _ => ts.all I.isLegalTy
  | .ret _ => (I.assignRets rs).isSome
  | .exit _ (as := as) _ => (I.assignArgs as).isSome
  | .hlt => true
  | .group (sig := sig) bodies k =>
    sig.all (·.all I.isLegalTy) &&
      (bodies (Tup.units sig)).backendOkStack I && (k (Tup.units sig)).backendOkStack I

/-- Block-list companion of `Expr.backendOkStack`. -/
def Blocks.backendOkStack (I : Isa) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs => (b (Tup.units ts)).backendOkStack I && bs.backendOkStack I
end

/-- Stack-argument-aware `Fn.backendOk`. -/
def Fn.backendOkStack (I : Isa) (fn : Fn) : Bool :=
  (I.assignArgsStack fn.as).isSome && (I.assignRets fn.rs).isSome &&
    (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).backendOkStack I

/-! ## 3. Separation-Logic Stack-Argument Contract & `Target.FnSpecRoStack` -/

/-- Single 8-byte stack-argument memory cell at address `a`, matching SysV AMD64 ABI §3.2.3 and
AAPCS64 §6.8.2 (upper bits of `< 8`-byte scalar stack arguments are left unspecified). -/
def StackArgCell (a : BitVec 64) {t : Ty} (v : Val t) (m : Mem 64) : Prop :=
  ∃ w : BitVec 64, GprHolds w t v ∧ cell64 a w m

/-- Consecutive ownership of all `.stack j` arguments at `base + 8 * j` (owned-clobbered by the
callee). Reduces definitionally to `emp` when no `.stack` locations appear. -/
def StackArgsMem {R V : Type} (base : BitVec 64) :
    {ts : List Ty} → Tup (AbiLoc R V) ts → Tup Val ts → Mem 64 → Prop
  | [], (), () => emp
  | _ :: _, (.gpr _, ls), (_, vs) => StackArgsMem base ls vs
  | _ :: _, (.vec _, ls), (_, vs) => StackArgsMem base ls vs
  | _ :: _, (.stack j, ls), (v, vs) =>
    StackArgCell (base + BitVec.ofNat 64 (8 * j)) v ⋆ StackArgsMem base ls vs

/-- Pointwise relation between a word list `ws` (starting at stack-slot index `si`) and all
`.stack` arguments in `(locs, args)`. -/
def StackWordsHold {R V : Type} :
    Nat → List (BitVec 64) → {ts : List Ty} → Tup (AbiLoc R V) ts → Tup Val ts → Prop
  | _, ws, [], (), () => ws = []
  | si, ws, _ :: _, (.gpr _, ls), (_, vs) => StackWordsHold si ws ls vs
  | si, ws, _ :: _, (.vec _, ls), (_, vs) => StackWordsHold si ws ls vs
  | si, ws, _ :: _, (.stack j, ls), (v, vs) =>
    match ws with
    | [] => False
    | w :: ws' => j = si ∧ GprHolds w _ v ∧ StackWordsHold (si + 1) ws' ls vs

/-- Register-side argument predicate for `AbiLoc`: `.gpr` and `.vec` satisfy `AbiGprHolds` /
`VecHolds`; `.stack` slots are carried in memory by `StackArgsMem`. -/
def Machine.AbiLocRegHolds {R V C D : Type} (M : Machine R V C D) (s : M.MData) :
    (t : Ty) → AbiLoc R V t → Val t → Prop
  | t, .gpr r, v => AbiGprHolds (M.getGpr s r) t v
  | t, .vec vr, v => VecHolds (M.getVec s vr) t v
  | _, .stack _, _ => True

/-- Target-level arithmetic requirement for unified `inArgSlot j := (F + raBytes) / 8 + j`:
`F + raBytes` is always an 8-byte multiple (`x64`: `F ≡ 8 (mod 16), raBytes = 8`;
`Arm64`: `F ≡ 0 (mod 16), raBytes = 0`). -/
def FrameStackOk (T : Target) : Prop :=
  ∀ ns : Nat, 8 ∣ (T.frame.frameSize ns + T.frame.raBytes)

namespace Target
variable (T : Target)

/-- Register-side incoming argument agreement for stack-argument-capable ABI `locs`. -/
def ArgsInStack {as : List Ty} (args : Tup Val as) (s : T.mach.MData)
    (locs : Tup (AbiLoc T.Reg T.VReg) as) : Prop :=
  T.toIsa.assignArgsStack as = some locs ∧ TRel (T.mach.AbiLocRegHolds s) locs args

/-- Stack-argument-aware function entry memory footprint: caller headroom + `RetAddr` + owned
incoming stack arguments `[sp + raBytes .. sp + raBytes + 8 * k_in)`. -/
def EntryStack (sp : BitVec 64) (ra : T.mach.Addr) (n : Nat) {as : List Ty}
    (locs : Tup (AbiLoc T.Reg T.VReg) as) (args : Tup Val as) : Mem 64 → Prop :=
  T.Entry sp ra n ⋆ StackArgsMem (sp + BitVec.ofNat 64 T.frame.raBytes) locs args

/-- Stack-argument-aware function exit memory footprint: caller headroom + `RetAddr` + clobbered
incoming stack argument slots `[sp - n .. sp + raBytes + 8 * k_in)`. -/
def ExitStack (sp : BitVec 64) (n k_in : Nat) : Mem 64 → Prop :=
  region (sp - BitVec.ofNat 64 n) (n + T.frame.raBytes + 8 * k_in)

/-- Per-call stack-argument step body parameterized by arbitrary entry PC `addr` and frame
predicate `Fframe` (`R` for `none`, `Eq ro.mem ⋆ R` for `some ro`). -/
@[reducible] def FnSpecStackAtStep (h : T.mach.Host) (addr : T.mach.Addr)
    {as bs : List Ty} (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost)
    (n nX : Nat) (locs : Tup (AbiLoc T.Reg T.VReg) as) (s : T.mach.MData) (ra : T.mach.Addr)
    (Fframe : Mem 64 → Prop) : Prop :=
  T.ArgsInStack args s locs →
  T.frameSpec.raReg s ra →
  T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
  (T.mach.mem s =⋆ Eq m ⋆
    T.EntryStack (T.mach.getGpr s T.frame.sp) ra n locs args ⋆ Fframe) →
  Eventually (T.mach.step h)
    (fun st =>
      (T.mach.pc st = ra ∧
        ∃ (rets : Tup Val bs) (m' : Mem 64),
          Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧ T.Restored s (T.mach.data st) ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆
              T.ExitStack (T.mach.getGpr s T.frame.sp) n (T.toIsa.stackArgCount as) ⋆ Fframe)) ∨
      (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
        X sym' cs xs m' ∧ T.Defined h sym' ∧ T.mach.pc st = T.mach.labelAddr h sym' ∧
        T.ArgsIn xs (T.mach.data st) ∧
        T.frameSpec.spEntry (T.mach.getGpr (T.mach.data st) T.frame.sp) ∧
        ∃ (ra' : T.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
          nX ≤ n' ∧ n' + T.frame.raBytes ≤ 2 ^ 64 ∧ T.frameSpec.raReg (T.mach.data st) ra' ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n' ⋆ F ⋆ Fframe)))
    (T.mach.mkState s addr)

/-- Unified SLRO + stack-argument behavioral contract over arbitrary entry PC `addr` and
optional immutable `.rodata`/`.data.rel.ro` frame `ro?`; specializes by `Iff.rfl` to
`FnSpecRoStack` at `(some ro, labelAddr h sym)`. -/
def FnSpecStackGen (h : T.mach.Host) (ro? : Option RoState) (addr : T.mach.Addr)
    {as bs : List Ty} (spec : Spec as bs) (n nX : Nat) : Prop :=
  match ro? with
  | none =>
    ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
    ∀ (locs : Tup (AbiLoc T.Reg T.VReg) as) (s : T.mach.MData) (ra : T.mach.Addr)
      (R : Mem 64 → Prop), T.FnSpecStackAtStep h addr args m Q X n nX locs s ra R
  | some ro =>
    ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
    ∀ (locs : Tup (AbiLoc T.Reg T.VReg) as) (s : T.mach.MData) (ra : T.mach.Addr)
      (R : Mem 64 → Prop), T.FnSpecStackAtStep h addr args m Q X n nX locs s ra (Eq ro.mem ⋆ R)

/-- SLRO + stack-argument behavioral contract (`0` diff on `Target.FnSpec` / `Target.FnSpecRo`).
Incoming stack arguments are owned-clobbered per SysV §3.2.2–3.2.3 & AAPCS64 §6.4.2/§6.8.2;
tail-call `.exit` targets remain register-only (`T.ArgsIn`, `k_exit = 0`). -/
@[reducible] def FnSpecRoStack (h : T.mach.Host) (ro : RoState) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) : Prop :=
  T.FnSpecStackGen h (some ro) (T.mach.labelAddr h sym) spec n nX

/-- Stack-argument + SLRO open-world indirect-call contract table over raw 64-bit code pointers. -/
def CodeSpecStackOk (h : T.mach.Host) (ro : RoState) (Ψ : CodeSpecEnv)
    (indBound nX : Nat) : Prop :=
  ∀ (p : BitVec 64) (as bs : List Ty),
    T.FnSpecStackGen h (some ro) (T.mach.ofBits p) (Ψ p as bs) indBound nX

end Target

end
end

/-! ## 4. Core Bridges & Structural Lemmas (`<= std3`, `0` proof-module imports) -/

theorem Hints.toLocalHints_slabBaseSlot {R V C : Type} (h : Hints R V C) :
    h.toLocalHints.slabBaseSlot = h.slabBaseSlot := by
  simp only [Hints.toLocalHints, Hints.slabBaseSlot, Nat.add_zero]

theorem Hints.toLocalHints_slabSlots {R V C : Type} (h : Hints R V C) :
    h.toLocalHints.slabSlots = h.slabSlots := rfl

theorem Hints.toLocalHints_frameLocalSlots {R V C : Type} (h : Hints R V C) :
    h.toLocalHints.frameLocalSlots = h.frameLocalSlots := by
  simp only [Hints.frameLocalSlots, Hints.toLocalHints_slabBaseSlot, Hints.toLocalHints_slabSlots]

theorem Hints.toLocalHints_totalSlots {R V C : Type} (h : Hints R V C) :
    h.toLocalHints.totalSlots = h.totalSlots := by
  simp only [Hints.totalSlots, Hints.toLocalHints_frameLocalSlots]
  rfl

theorem Hints.toLocalHints_of_zero {R V C : Type} {h : Hints R V C} (ho : h.outSlots = 0) :
    h.toLocalHints = h := by
  cases h; simp only [Hints.toLocalHints] at *; subst ho; rfl

theorem Hints.localSlots_le_slabBaseSlot {R V C : Type} (h : Hints R V C) :
    h.localSlots ≤ h.slabBaseSlot := by
  dsimp only [Hints.localSlots, Hints.slabBaseSlot]; generalize h.allocBytes = ab
  cases ab with
  | zero => exact Nat.le_refl _
  | succ _ => exact Nat.le_add_right _ _

theorem Hints.localSlots_le_frameLocalSlots {R V C : Type} (h : Hints R V C) :
    h.localSlots ≤ h.frameLocalSlots :=
  Nat.le_trans h.localSlots_le_slabBaseSlot (Nat.le_add_right _ _)

theorem Hints.localSlots_le_totalSlots {R V C : Type} (h : Hints R V C) :
    h.localSlots ≤ h.totalSlots :=
  Nat.le_trans h.localSlots_le_frameLocalSlots (Nat.le_add_right _ _)

theorem Isa.assignSigStack_of_assignSig (I : Isa) :
    ∀ {ts : List Ty} {gs : List I.Reg} {vs : List I.VReg} {locs : Tup (AbiReg I.Reg I.VReg) ts}
      (si : Nat),
      I.assignSig ts gs vs = some locs →
      I.assignSigStack ts gs vs si = some (abiRegsToLocs locs) ∧ Isa.gprArgCount ts ≤ gs.length
  | [], _, _, (), _, _ => ⟨rfl, Nat.zero_le _⟩
  | .bool :: ts, [], _, _, _, h => by simp [Isa.assignSig] at h
  | .bool :: ts, r :: gs, vs, (l, ls), si, h => by
    simp only [Isa.assignSig, Option.map_eq_some_iff] at h
    obtain ⟨ls', h', heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨ih1, ih2⟩ := Isa.assignSigStack_of_assignSig I si h'
    exact ⟨by simp [Isa.assignSigStack, ih1, abiRegsToLocs, AbiReg.toAbiLoc], by
      simp only [Isa.gprArgCount, List.length_cons]; omega⟩
  | .bits n :: ts, [], _, _, _, h => by simp [Isa.assignSig] at h
  | .bits n :: ts, r :: gs, vs, (l, ls), si, h => by
    simp only [Isa.assignSig] at h
    split at h
    · rename_i hbw
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨ih1, ih2⟩ := Isa.assignSigStack_of_assignSig I si h'
      refine ⟨?_, by simp only [Isa.gprArgCount, List.length_cons]; omega⟩
      simp only [Isa.assignSigStack, hbw, ↓reduceIte, ih1, Option.map_some]
      rfl
    · cases h
  | .float f :: ts, _, [], _, _, h => by simp [Isa.assignSig] at h
  | .float f :: ts, gs, v :: vs, (l, ls), si, h => by
    simp only [Isa.assignSig] at h
    split at h
    · rename_i hv
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨ih1, ih2⟩ := Isa.assignSigStack_of_assignSig I si h'
      refine ⟨?_, by simpa [Isa.gprArgCount] using ih2⟩
      simp only [Isa.assignSigStack, hv, ↓reduceIte, ih1, Option.map_some]
      rfl
    · cases h
  | .pair a b :: ts, _, [], _, _, h => by simp [Isa.assignSig] at h
  | .pair a b :: ts, gs, v :: vs, (l, ls), si, h => by
    simp only [Isa.assignSig] at h
    split at h
    · rename_i hv
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨ih1, ih2⟩ := Isa.assignSigStack_of_assignSig I si h'
      refine ⟨?_, by simpa [Isa.gprArgCount] using ih2⟩
      simp only [Isa.assignSigStack, hv, ↓reduceIte, ih1, Option.map_some]
      rfl
    · cases h

theorem Isa.assignSigStack_eq_of_le (I : Isa) :
    ∀ {ts : List Ty} {gs : List I.Reg} {vs : List I.VReg} (si : Nat),
      Isa.gprArgCount ts ≤ gs.length →
      I.assignSigStack ts gs vs si = (I.assignSig ts gs vs).map abiRegsToLocs
  | [], _, _, _, _ => rfl
  | .bool :: ts, [], _, _, hle => by simp [Isa.gprArgCount] at hle
  | .bool :: ts, r :: gs, vs, si, hle => by
    simp only [Isa.gprArgCount, List.length_cons] at hle
    have ih := Isa.assignSigStack_eq_of_le I (ts := ts) (gs := gs) (vs := vs) si (by omega)
    simp only [Isa.assignSigStack, Isa.assignSig, ih]
    cases I.assignSig ts gs vs <;> rfl
  | .bits n :: ts, [], _, _, hle => by simp [Isa.gprArgCount] at hle
  | .bits n :: ts, r :: gs, vs, si, hle => by
    simp only [Isa.gprArgCount, List.length_cons] at hle
    have ih := Isa.assignSigStack_eq_of_le I (ts := ts) (gs := gs) (vs := vs) si (by omega)
    simp only [Isa.assignSigStack, Isa.assignSig]
    split
    · rw [ih]; cases I.assignSig ts gs vs <;> rfl
    · rfl
  | .float f :: ts, _, [], _, _ => rfl
  | .float f :: ts, gs, v :: vs, si, hle => by
    simp only [Isa.gprArgCount] at hle
    have ih := Isa.assignSigStack_eq_of_le I (ts := ts) (gs := gs) (vs := vs) si hle
    simp only [Isa.assignSigStack, Isa.assignSig]
    split
    · rw [ih]; cases I.assignSig ts gs vs <;> rfl
    · rfl
  | .pair a b :: ts, _, [], _, _ => rfl
  | .pair a b :: ts, gs, v :: vs, si, hle => by
    simp only [Isa.gprArgCount] at hle
    have ih := Isa.assignSigStack_eq_of_le I (ts := ts) (gs := gs) (vs := vs) si hle
    simp only [Isa.assignSigStack, Isa.assignSig]
    split
    · rw [ih]; cases I.assignSig ts gs vs <;> rfl
    · rfl

theorem Isa.assignArgsStack_of_assignArgs (I : Isa) {as : List Ty}
    {locs : Tup (AbiReg I.Reg I.VReg) as} (h : I.assignArgs as = some locs) :
    I.assignArgsStack as = some (abiRegsToLocs locs) ∧ I.stackArgCount as = 0 := by
  obtain ⟨h1, h2⟩ := I.assignSigStack_of_assignSig 0 h
  exact ⟨h1, Nat.sub_eq_zero_of_le h2⟩

theorem Isa.assignArgsStack_eq_of_zero (I : Isa) {as : List Ty} (hz : I.stackArgCount as = 0) :
    I.assignArgsStack as = (I.assignArgs as).map abiRegsToLocs :=
  I.assignSigStack_eq_of_le 0 (Nat.le_of_sub_eq_zero hz)

theorem StackArgsMem_of_abiRegs {R V : Type} (base : BitVec 64) :
    ∀ {ts : List Ty} (locs : Tup (AbiReg R V) ts) (args : Tup Val ts),
      StackArgsMem base (abiRegsToLocs locs) args = emp
  | [], (), () => rfl
  | _ :: _, (.gpr _, ls), (_, vs) => StackArgsMem_of_abiRegs base ls vs
  | _ :: _, (.vec _, ls), (_, vs) => StackArgsMem_of_abiRegs base ls vs

theorem trel_abiLocRegHolds_of_abiRegs {R V C D : Type} (M : Machine R V C D) (s : M.MData) :
    ∀ {ts : List Ty} (locs : Tup (AbiReg R V) ts) (args : Tup Val ts),
      TRel (M.AbiLocRegHolds s) (abiRegsToLocs locs) args ↔ TRel (M.AbiHolds s) locs args
  | [], (), () => ⟨fun _ => .nil, fun _ => .nil⟩
  | _ :: _, (.gpr _, ls), (_, vs) => by
    constructor
    · intro h; cases h with | cons h1 h2 =>
      exact .cons h1 ((trel_abiLocRegHolds_of_abiRegs M s ls vs).mp h2)
    · intro h; cases h with | cons h1 h2 =>
      exact .cons h1 ((trel_abiLocRegHolds_of_abiRegs M s ls vs).mpr h2)
  | _ :: _, (.vec _, ls), (_, vs) => by
    constructor
    · intro h; cases h with | cons h1 h2 =>
      exact .cons h1 ((trel_abiLocRegHolds_of_abiRegs M s ls vs).mp h2)
    · intro h; cases h with | cons h1 h2 =>
      exact .cons h1 ((trel_abiLocRegHolds_of_abiRegs M s ls vs).mpr h2)

theorem StackWordsHold_length {R V : Type} :
    ∀ {ts : List Ty} {si : Nat} {ws : List (BitVec 64)}
      {locs : Tup (AbiLoc R V) ts} {args : Tup Val ts},
      StackWordsHold si ws locs args → ws.length = abiLocStackCount locs := by
  intro ts
  induction ts with
  | nil =>
    intro si ws locs args h
    subst h; rfl
  | cons t ts ih =>
    intro si ws locs args h
    rcases locs with ⟨loc, ls⟩
    rcases args with ⟨v, vs⟩
    cases loc with
    | gpr _ => exact ih h
    | vec _ => exact ih h
    | stack j =>
      cases ws with
      | nil => exact False.elim h
      | cons w ws =>
        obtain ⟨_, _, hrest⟩ := h
        simp only [List.length_cons, abiLocStackCount, ih hrest]

theorem abiLocStackCount_assignSigStack (I : Isa) :
    ∀ {ts : List Ty} {gs : List I.Reg} {vs : List I.VReg} {si : Nat}
      {locs : Tup (AbiLoc I.Reg I.VReg) ts},
      I.assignSigStack ts gs vs si = some locs →
      abiLocStackCount locs = Isa.gprArgCount ts - gs.length
  | [], _, _, _, (), _ => by simp [abiLocStackCount, Isa.gprArgCount]
  | .bool :: ts, r :: gs, vs, si, (l, ls), h => by
    simp only [Isa.assignSigStack, Option.map_eq_some_iff] at h
    obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have ih := abiLocStackCount_assignSigStack I h'
    simp only [abiLocStackCount, Isa.gprArgCount, List.length_cons] at ih ⊢; omega
  | .bool :: ts, [], vs, si, (l, ls), h => by
    simp only [Isa.assignSigStack, Option.map_eq_some_iff] at h
    obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have ih := abiLocStackCount_assignSigStack I h'
    simp only [abiLocStackCount, Isa.gprArgCount, List.length_nil, Nat.sub_zero] at ih ⊢; omega
  | .bits n :: ts, r :: gs, vs, si, (l, ls), h => by
    simp only [Isa.assignSigStack] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have ih := abiLocStackCount_assignSigStack I h'
      simp only [abiLocStackCount, Isa.gprArgCount, List.length_cons] at ih ⊢; omega
    · cases h
  | .bits n :: ts, [], vs, si, (l, ls), h => by
    simp only [Isa.assignSigStack] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have ih := abiLocStackCount_assignSigStack I h'
      simp only [abiLocStackCount, Isa.gprArgCount, List.length_nil, Nat.sub_zero] at ih ⊢; omega
    · cases h
  | .float f :: ts, gs, [], si, _, h => by simp [Isa.assignSigStack] at h
  | .float f :: ts, gs, v :: vs, si, (l, ls), h => by
    simp only [Isa.assignSigStack] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simpa [abiLocStackCount, Isa.gprArgCount] using abiLocStackCount_assignSigStack I h'
    · cases h
  | .pair a b :: ts, gs, [], si, _, h => by simp [Isa.assignSigStack] at h
  | .pair a b :: ts, gs, v :: vs, si, (l, ls), h => by
    simp only [Isa.assignSigStack] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simpa [abiLocStackCount, Isa.gprArgCount] using abiLocStackCount_assignSigStack I h'
    · cases h

private theorem bv64_base_8_succ (base : BitVec 64) (si : Nat) :
    base + BitVec.ofNat 64 (8 * si) + 8#64 = base + BitVec.ofNat 64 (8 * (si + 1)) := by
  bv_omega

/-- Build `StackArgsMem` from a contiguous `array64` of 64-bit stack words satisfying
`StackWordsHold`. (The reverse existential extraction lives in `RegaStackLemmas` via `MemLemmas`.)
-/
theorem stackArgsMem_of_array64 (I : Isa) (base : BitVec 64) :
    ∀ {ts : List Ty} {gs : List I.Reg} {vs : List I.VReg} {si : Nat}
      {locs : Tup (AbiLoc I.Reg I.VReg) ts} {args : Tup Val ts}
      {ws : List (BitVec 64)} {M : Mem 64},
      I.assignSigStack ts gs vs si = some locs →
      StackWordsHold si ws locs args →
      array64 (base + BitVec.ofNat 64 (8 * si)) ws M →
      StackArgsMem base locs args M
  | [], _, _, _, (), (), ws, _, _, hw, ha => by subst hw; exact ha
  | .bool :: ts, r :: gs, vs, si, (_, _), (_, args), ws, M, h, hw, ha => by
    simp only [Isa.assignSigStack, Option.map_eq_some_iff] at h
    obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact stackArgsMem_of_array64 I base (ts := ts) (args := args) h' hw ha
  | .bool :: ts, [], vs, si, (_, _), (_, args), ws, M, h, hw, ha => by
    simp only [Isa.assignSigStack, Option.map_eq_some_iff] at h
    obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    cases ws with
    | nil => exact False.elim hw
    | cons w ws =>
      obtain ⟨_, hgw, hws'⟩ := hw
      exact Std.ExtHashMap.sep_mono (fun _ hc => ⟨w, hgw, hc⟩) (fun _ hrest =>
        stackArgsMem_of_array64 I base (ts := ts) (args := args) h' hws'
          (by rwa [← bv64_base_8_succ])) ha
  | .bits n :: ts, r :: gs, vs, si, (_, _), (_, args), ws, M, h, hw, ha => by
    simp only [Isa.assignSigStack] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact stackArgsMem_of_array64 I base (ts := ts) (args := args) h' hw ha
    · cases h
  | .bits n :: ts, [], vs, si, (_, _), (_, args), ws, M, h, hw, ha => by
    simp only [Isa.assignSigStack] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      cases ws with
      | nil => exact False.elim hw
      | cons w ws =>
        obtain ⟨_, hgw, hws'⟩ := hw
        exact Std.ExtHashMap.sep_mono (fun _ hc => ⟨w, hgw, hc⟩) (fun _ hrest =>
          stackArgsMem_of_array64 I base (ts := ts) (args := args) h' hws'
            (by rwa [← bv64_base_8_succ])) ha
    · cases h
  | .float f :: ts, gs, [], si, _, _, _, _, h, _, _ => by simp [Isa.assignSigStack] at h
  | .float f :: ts, gs, v :: vs, si, (_, _), (_, args), ws, M, h, hw, ha => by
    simp only [Isa.assignSigStack] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact stackArgsMem_of_array64 I base (ts := ts) (args := args) h' hw ha
    · cases h
  | .pair a b :: ts, gs, [], si, _, _, _, _, h, _, _ => by simp [Isa.assignSigStack] at h
  | .pair a b :: ts, gs, v :: vs, si, (_, _), (_, args), ws, M, h, hw, ha => by
    simp only [Isa.assignSigStack] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls', h', heq⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact stackArgsMem_of_array64 I base (ts := ts) (args := args) h' hw ha
    · cases h

private theorem Target.FnSpecStackAtStep.iff_fnSpecAtStep (T : Target) {h : T.mach.Host}
    {addr : T.mach.Addr} {as bs : List Ty} {args : Tup Val as} {m : Mem 64}
    {Q : Post bs} {X : XPost} {n nX : Nat} {s : T.mach.MData} {ra : T.mach.Addr}
    {Fframe : Mem 64 → Prop} (hk : T.toIsa.stackArgCount as = 0) :
    (∀ locs, T.FnSpecStackAtStep h addr args m Q X n nX locs s ra Fframe) ↔
      T.FnSpecAtStep h addr args m Q X n nX s ra Fframe := by
  constructor
  · intro hst ⟨locs0, hal0, htr0⟩ hra hsp hmem
    obtain ⟨halS, _⟩ := T.toIsa.assignArgsStack_of_assignArgs hal0
    have hargsS : T.ArgsInStack args s (abiRegsToLocs locs0) :=
      ⟨halS, (trel_abiLocRegHolds_of_abiRegs T.mach s locs0 args).mpr htr0⟩
    have hmemS : T.mach.mem s =⋆ Eq m ⋆
        T.EntryStack (T.mach.getGpr s T.frame.sp) ra n (abiRegsToLocs locs0) args ⋆ Fframe := by
      unfold Target.EntryStack; rw [StackArgsMem_of_abiRegs, sep_emp]; exact hmem
    have hev := hst (abiRegsToLocs locs0) hargsS hra hsp hmemS
    simpa only [Target.ExitStack, Target.Exit, hk, Nat.mul_zero, Nat.add_zero] using hev
  · intro hro locs ⟨halS, htrS⟩ hra hsp hmem
    rw [T.toIsa.assignArgsStack_eq_of_zero hk] at halS
    cases hal0 : T.toIsa.assignArgs as with
    | none => rw [hal0] at halS; cases halS
    | some locs0 =>
      rw [hal0] at halS
      simp only [Option.map_some, Option.some.injEq] at halS
      subst halS
      have hargs0 : T.ArgsIn args s :=
        ⟨locs0, hal0, (trel_abiLocRegHolds_of_abiRegs T.mach s locs0 args).mp htrS⟩
      have hmem0 : T.mach.mem s =⋆ Eq m ⋆
          T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆ Fframe := by
        unfold Target.EntryStack at hmem; rwa [StackArgsMem_of_abiRegs, sep_emp] at hmem
      have hev := hro hargs0 hra hsp hmem0
      simpa only [Target.ExitStack, Target.Exit, hk, Nat.mul_zero, Nat.add_zero] using hev

/-- At `stackArgCount as = 0`, `Target.FnSpecStackGen` is logically equivalent to
`Target.FnSpecGen` for arbitrary entry PC `addr` and optional SLRO state `ro?`. -/
theorem Target.FnSpecStackGen.iff_fnSpecGen (T : Target) {h : T.mach.Host} {ro? : Option RoState}
    {addr : T.mach.Addr} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hk : T.toIsa.stackArgCount as = 0) :
    T.FnSpecStackGen h ro? addr spec n nX ↔ T.FnSpecGen h ro? addr spec n nX := by
  cases ro? with
  | none =>
    exact ⟨fun hst args m Q X hs s ra R =>
        (Target.FnSpecStackAtStep.iff_fnSpecAtStep T hk).mp (fun l => hst args m Q X hs l s ra R),
      fun hro args m Q X hs l s ra R =>
        (Target.FnSpecStackAtStep.iff_fnSpecAtStep T hk).mpr (hro args m Q X hs s ra R) l⟩
  | some ro =>
    exact ⟨fun hst args m Q X hs s ra R =>
        (Target.FnSpecStackAtStep.iff_fnSpecAtStep T hk).mp (fun l => hst args m Q X hs l s ra R),
      fun hro args m Q X hs l s ra R =>
        (Target.FnSpecStackAtStep.iff_fnSpecAtStep T hk).mpr (hro args m Q X hs s ra R) l⟩

/-- At `stackArgCount as = 0`, `Target.FnSpecRoStack` is logically equivalent to
`Target.FnSpecRo`. -/
theorem Target.FnSpecRoStack.iff_fnSpecRo (T : Target) {h : T.mach.Host} {ro : RoState}
    {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hk : T.toIsa.stackArgCount as = 0) :
    T.FnSpecRoStack h ro sym spec n nX ↔ T.FnSpecRo h ro sym spec n nX :=
  Target.FnSpecStackGen.iff_fnSpecGen T hk

/-- Lift any legacy `Target.FnSpec` (whose signature takes `0` stack args) into
`Target.FnSpecRoStack` for arbitrary `.rodata` state `ro`. -/
theorem Target.FnSpecRoStack.of_fnSpec (T : Target) {h : T.mach.Host} {ro : RoState}
    {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hk : T.toIsa.stackArgCount as = 0) (hf : T.FnSpec h sym spec n nX) :
    T.FnSpecRoStack h ro sym spec n nX :=
  (Target.FnSpecRoStack.iff_fnSpecRo T hk).mpr (Target.FnSpecRo.of_fnSpec T hf)

/-- Lift any legacy `Target.FnSpec` whose signature passes `assignArgs` directly into
`Target.FnSpecRoStack`. -/
theorem Target.FnSpecRoStack.of_fnSpec_assignArgs (T : Target) {h : T.mach.Host} {ro : RoState}
    {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (has : (T.toIsa.assignArgs as).isSome = true) (hf : T.FnSpec h sym spec n nX) :
    T.FnSpecRoStack h ro sym spec n nX := by
  obtain ⟨_, hal⟩ := Option.isSome_iff_exists.mp has
  exact Target.FnSpecRoStack.of_fnSpec T (T.toIsa.assignArgsStack_of_assignArgs hal).2 hf

end LeanQbe.T

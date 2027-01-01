module

public import LeanQbe.T.Arm64.Base
public import LeanQbe.T.CleanCode

/-!
# AArch64 Flag-Reuse and Branch-Inversion `GprIsa` Hooks (`Arm64.IselFlagHooks`)

Implements the 5 `GprIsa` flag-reuse and `.gpr` branch-inversion hooks wired into
`LeanQbe.T.Arm64.armGpr` without introducing cyclic imports between `Arm64.Isel` and proof modules:

* `armJnzGprInv` / `armJnzGpr`: bit-0 `TBZ`/`TBNZ` branch on `.bool` GPR (routing `.SP` via `.X16`)
  preserving NZCV (`maskNone`).
* `armCmpCond`: total `CmpOp → ArmCond` mapping after `SUBS`.
* `armCmpFlagsOut`: exact operand-order oracle (`some true` for lhs-rhs `SUBS`, `some false` for
  swapped rhs-lhs `SUBS`/`ADDS`, `none` when `armZeroCmpIns?` handles the compare without full
  NZCV flags or when 8/16-bit zero-extension breaks signed comparisons).
* `armBoolFlagOut`: `.copy .bool` and `.not .bool` flag-source preservation across flag-preserving
  `CSET`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-! ## 1. Shared Low-Level Builders and Compare Primitives -/

/-- Low-level AArch64 `Instr` constructor matching `ins`. -/
abbrev armIselInsI {w : RegWidth} (op : Operation w) : Instr :=
  { operation_size := w, operation := op }

/-- Move `s : Reg` (possibly `.SP`) to `d : XReg` (`Instr`). -/
abbrev armIselMovToXI (d : XReg) (s : Reg) : Instr :=
  armIselInsI (.ADD_e (.low (.reg d) .W64) (.low s .W64) imm0)

/-- Register width (`W64` for 64-bit operations, `W32` for 8/16/32-bit operations). -/
abbrev armWidthOf (n : Nat) : RegWidth :=
  if n == 64 then .W64 else .W32

/-- Materialize condition `c` as `0/1` into `x_d` without clobbering flags (`Instr`). -/
abbrev armCset64I (d : XReg) (c : ArmCond) : Instr :=
  armIselInsI (.CSINC (zr d .W64) (xzr .W64) (xzr .W64) (armNegCond c).toKraken)

/-- 12-bit unsigned arithmetic immediate (`S0` or `S12`). -/
@[expose] def armImm12? {n : Nat} (c : BitVec n) : Option ExtOrImmReg :=
  if Nat.blt c.toNat 4096 then
    some (.imm { imm := .int64 (Int64.ofNat c.toNat), shift := .S0 })
  else if Nat.blt c.toNat 16777216 && (c.toNat % 4096 == 0) then
    some (.imm { imm := .int64 (Int64.ofNat (c.toNat / 4096)), shift := .S12 })
  else none

/-- `ArmCond` corresponding to integer comparison `o` after `cmp a, b` (`SUBS`). -/
@[expose] def armCmpCond (o : CmpOp) : ArmCond :=
  CmpOp.casesOn o .eq .ne .cc .ls .hi .cs .lt .le .gt .ge

/-- True iff `o` is a signed integer comparison (`slt`/`sle`/`sgt`/`sge`). -/
@[expose] def armIsSignedCmp (o : CmpOp) : Bool :=
  CmpOp.casesOn o false false false false false false true true true true

/-- Immediate `cmp`/`cmn` instruction on `rx` vs `imm` (`SUBS_e` for 12-bit `imm`,
`ADDS_e` (`CMN`) for non-zero negated 12-bit immediates, or `none` if literal load is needed). -/
@[expose] def armCmpImmIns? {m : Nat} (w : RegWidth) (rx : XReg) (imm : BitVec m) :
    Option (List Instr) :=
  Option.casesOn (armImm12? imm)
    (if imm == 0#m then none
     else Option.casesOn (armImm12? (-imm)) none fun ei =>
       some [armIselInsI (.ADDS_e (xzr w) (.low (.reg rx) w) ei)])
    fun ei => some [armIselInsI (.SUBS_e (xzr w) (.low (.reg rx) w) ei)]

/-- Specialized compare-against-zero lowering for `o` on `rx : XReg` (`UBFM` sign-bit test for
`.slt`/`.sge` into `.gpr`, and 1-insn `ANDS_i` `#0xFF`/`#0xFFFF` for narrow `8`/`16`-bit equality
or `.gpr` `.ule`/`.ugt`). -/
@[expose] def armZeroCmpIns? (o : CmpOp) (n : Nat) (rx : XReg)
    (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  let w := armWidthOf n
  let onGpr (f : XReg → Option (List Instr × FlagMask)) :=
    PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dst
      (fun r => XRegOrSp.casesOn r f none) (fun _ => none) (fun _ => none)
  let onEqNe : Option (List Instr × FlagMask) :=
    if n == 8 || n == 16 then
      let ands := armIselInsI (.ANDS_i (xzr .W32) (zr rx .W32)
        (.int64 (if n == 8 then 0xFF else 0xFFFF)))
      let cond := armCmpCond o
      match dst with
      | .flag cf => if cf == cond then some ([ands], maskNZCV) else none
      | .gpr (.reg d) => some ([ands, armCset64I d cond], maskNZCV)
      | .gpr .SP | .vec _ => none
    else none
  let onUleUgt (c : ArmCond) := onGpr fun d =>
    if n == 8 || n == 16 then
      let ands := armIselInsI (.ANDS_i (xzr .W32) (zr rx .W32)
        (.int64 (if n == 8 then 0xFF else 0xFFFF)))
      some ([ands, armCset64I d c], maskNZCV)
    else none
  let onSlt := onGpr fun d =>
    some ([armIselInsI (.UBFM (zr d w) (zr rx w) (n - 1) (n - 1))], maskNone)
  let onSge := onGpr fun d =>
    if n == 8 || n == 16 then
      some ([armIselInsI (.UBFM (zr d .W32) (zr rx .W32) (n - 1) (n - 1)),
             armIselInsI (.EOR_i (.low (.reg d) .W32) (zr d .W32) (.int64 1))], maskNone)
    else none
  CmpOp.casesOn o onEqNe onEqNe none (onUleUgt .eq) (onUleUgt .ne) none onSlt none none onSge

/-! ## 2. Exported `GprIsa` Flag-Reuse & `jnzGprInv?` Hooks -/

/-- Bit-0 branch instruction `TBZ`/`TBNZ w_x, #0, l`. -/
abbrev armJnzBit0I (inv : Bool) (x : XReg) (l : Sym) : Instr :=
  Bool.casesOn inv
    (armIselInsI (w := .W32) (.TBNZ (zr x .W32) 0 (.label l)))
    (armIselInsI (w := .W32) (.TBZ (zr x .W32) 0 (.label l)))

/-- Test low bit `0` of `.bool` register `r` via `tbz` (`inv = true`) or `tbnz` (`inv = false`),
routing `.SP` via `.X16` (`Instr` builder). -/
abbrev armJnzGprInvIns (r : Reg) (inv : Bool) (l : Sym) : List Instr × FlagMask :=
  XRegOrSp.casesOn r (fun x => ([armJnzBit0I inv x l], maskNone))
    ([armIselMovToXI .X16 .SP, armJnzBit0I inv .X16 l], maskNone)

/-- Test low bit `0` of `.bool` register `r` via `tbz`/`tbnz` (routing `.SP` via `.X16`),
preserving flags. -/
@[expose] def armJnzGprInv (r : Reg) (inv : Bool) (l : Sym) : List Directive × FlagMask :=
  let p := armJnzGprInvIns r inv l
  (emitClean p.1, p.2)

/-- Non-inverted `armJnzGprIns` (`TBNZ w_r, #0, l`). -/
abbrev armJnzGprIns (r : Reg) (l : Sym) : List Instr × FlagMask :=
  armJnzGprInvIns r false l

/-- Non-inverted `armJnzGpr` (`TBNZ w_r, #0, l`), preserving flags. -/
@[expose] def armJnzGpr (r : Reg) (l : Sym) : List Directive × FlagMask :=
  let p := armJnzGprIns r l
  (emitClean p.1, p.2)

/-- Flag condition preserved in NZCV after flag-preserving boolean `.copy`/`.not` from `.flag`. -/
@[expose] def armBoolFlagOut {sig : List Ty} (code : OpCode sig [.bool])
    (pas : Tup (PArg Reg Empty ArmCond) sig)
    (pd : PDst Reg Empty ArmCond .bool) : Option ArmCond :=
  PDst.casesOn (motive := fun _ _ => Option ArmCond) pd
    (fun r => XRegOrSp.casesOn r (fun _ =>
      let onCopy (t : Ty) : Tup (PArg Reg Empty ArmCond) [t] → Option ArmCond :=
        Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t] → Option ArmCond) t
          (fun p => PArg.casesOn (motive := fun _ _ => Option ArmCond) p.1
            (fun _ => none) (fun _ => none) some (fun _ => none))
          (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      let onNot (t : Ty) : Tup (PArg Reg Empty ArmCond) [t] → Option ArmCond :=
        Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t] → Option ArmCond) t
          (fun p => PArg.casesOn (motive := fun _ _ => Option ArmCond) p.1
            (fun _ => none) (fun _ => none) (fun c => some (armNegCond c)) (fun _ => none))
          (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      let n0 {γ : Type} (_ : γ) : Option ArmCond := none
      let n1 {α : Type} {γ : α → Type} (a : α) (_ : γ a) : Option ArmCond := none
      let n2 {α β : Type} {γ : α → β → Type} (a : α) (b : β) (_ : γ a b) : Option ArmCond := none
      let n3 {α β δ : Type} {γ : α → β → δ → Type} (a : α) (b : β) (c : δ) (_ : γ a b c) :
          Option ArmCond := none
      @OpCode.casesOn (fun s _ _ => Tup (PArg Reg Empty ArmCond) s → Option ArmCond)
        sig [.bool] code
        onCopy n1 n1 n1 n1 n1 n1 n1 onNot n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1
        (fun _ _ _ _ => n0) n1 (fun _ _ _ => n0) n2 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1
        n2 n2 (fun _ _ _ => n0) n2 n1 n2 n2 n0 n0 n0 n2 n1 n2 n3 n3 n2 n2
        n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0) n2 n2 n2 n2 n2 n2 n1 n1 pas)
      none)
    (fun _ => none) (fun _ => none)

/-- `some k` (`0 < k < n`) when `c == 1#n <<< k` (non-unit power of two). -/
@[expose] def armCmpPow2? {n : Nat} (c : BitVec n) : Option Nat :=
  (List.range n).tail.find? fun k => c == 1#n <<< k

/-- `some (k, wantZero)` when unsigned comparison `o` of `va` against `cb` reduces to testing
`(va &&& ~~~((1#n <<< k) - 1#n)) ==/!= 0` (`wantZero = true` for `== 0`, `false` for `!= 0`). -/
@[expose] def armCmpRangeMask? (o : CmpOp) {n : Nat} (cb : BitVec n) : Option (Nat × Bool) :=
  let onP1 (wz : Bool) := if cb == ~~~0#n then none else (armCmpPow2? (cb + 1#n)).map (·, wz)
  CmpOp.casesOn o none none ((armCmpPow2? cb).map (·, true)) (onP1 true) (onP1 false)
    ((armCmpPow2? cb).map (·, false)) none none none none

/-- `true` when `o` against `cb` at `n ∈ {32, 64}` uses a specialized non-`SUBS` lowering
(1-insn `ADDS_s xzr, ra, ra` / `UBFM` for `ult`/`uge` vs `2^(n-1)`, or `ANDS_i + CSET` for
`dst = .gpr _` unsigned power-of-2 range test). -/
@[expose] def armCmpPow2Special (o : CmpOp) (n : Nat) (cb : BitVec n)
    (dst : PDst Reg Empty ArmCond .bool) : Bool :=
  if !(n == 32 || n == 64) then false
  else if (armCmpImmIns? (armWidthOf n) .X16 cb).isSome then false
  else
    ((o == .ult || o == .uge) && cb == (1#n <<< (n - 1))) ||
    PDst.casesOn (motive := fun _ _ => Bool) dst
      (fun r => XRegOrSp.casesOn r (fun _ => (armCmpRangeMask? o cb).isSome) false)
      (fun _ => false) (fun _ => false)

/-- Comparison operand order (`some true` = `va - vb`, `some false` = `vb - va`, `none` = full
comparison flags not guaranteed) matching `armCmpOpIns` unconditionally. -/
@[expose] def armCmpFlagsOut (o : CmpOp) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n))
    (pd : PDst Reg Empty ArmCond .bool) : Option Bool :=
  if ![8, 16, 32, 64].contains n then none
  else if (n == 8 || n == 16) && !armIsSignedCmp o then none
  else
    let lf? : Option Bool :=
      PArg.casesOn (motive := fun t _ => (Val t → Option Bool) → Option Bool) pa
        (fun r _ => XRegOrSp.casesOn r (fun ra =>
          PArg.casesOn (motive := fun t _ => (Val t → Option Bool) → Option Bool) pb
            (fun r2 _ => XRegOrSp.casesOn r2 (fun _ => some true) none)
            (fun _ _ => none) (fun _ _ => none) (fun cb k => k cb) fun cb =>
              if cb == 0#n && (!(n == 32 || n == 64) || (armZeroCmpIns? o n ra pd).isSome) then none
              else if cb != 0#n && armCmpPow2Special o n cb pd then none
              else some true) none)
        (fun _ _ => none) (fun _ _ => none) (fun ca k => k ca) fun ca =>
          PArg.casesOn (motive := fun _ _ => Option Bool) pb
            (fun r2 => XRegOrSp.casesOn r2 (fun rb =>
              if ca == 0#n then
                if !(n == 32 || n == 64) || (armZeroCmpIns? o.swap n rb pd).isSome then none
                else some false
              else if n == 32 || n == 64 then some (!(armCmpImmIns? (armWidthOf n) rb ca).isSome)
              else some false) none)
            (fun _ => none) (fun _ => none) (fun _ => none)
    lf?.bind fun lf =>
      PDst.casesOn (motive := fun _ _ => Option Bool) pd
        (fun r => XRegOrSp.casesOn r (fun _ => some lf) none)
        (fun _ => none)
        (fun cf => if cf == armCmpCond (if lf then o else o.swap) then some lf else none)

end LeanQbe.T.Arm64

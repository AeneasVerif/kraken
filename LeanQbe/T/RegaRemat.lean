module

public import LeanQbe.T.RegaDefs

/-!
# Verified `Base + ConstDisp` Rematerialization Helpers (`T.RegaRemat`)

Shared by `LeanQbe.T.Rega`, `LeanQbe.T.RegaLemmas1`, `LeanQbe.T.RegaLemmas3b`, and
`LeanQbe.T.RegaLemmasRemat`:
* `rematAddImm64`: single-instruction, flag-preserving `rd := rb + disp` via existing
  `I.gpr.op (.add i64)` with `VariantHint.disp` (`leaq disp(%rb), %rd` on x86-64;
  `add/sub xd, xrb, #imm` on AArch64).
* `ShufMove`: internal move language for `Rega.shuffle` adding `rematAdd` alongside
  `Target.Move` (zero edits to `Target.lean`).
* `tryRematDirect`, `tryRematAdd64SameDst`, `tryRematCmpEqImm`, `rematPreStep`:
  on-demand `Base + ConstDisp` rematerialization in `Rega.lowerOp`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false

namespace LeanQbe.T
namespace Rega

@[expose] public section

/-- Flag-preserving 64-bit `rd := rb + disp` rematerialization via existing `I.gpr.op`. -/
def rematAddImm64 (I : Isa) (rb rd : I.Reg) (disp : BitVec 64) : Option (List I.Directive) :=
  Option.casesOn
    (I.gpr.op (.add (.bits 64)) (.gpr rb, .imm disp, ()) (.gpr rd, ())
      (.disp (Int64.ofBitVec disp)))
    none fun p => if p.2 == FlagMask.none then some p.1 else none

/-- Internal move language for `Rega.shuffle`: extends `I.Move` with `Base + ConstDisp`
rematerialization without altering `Target.Move`. -/
inductive ShufMove (Reg VReg Cond : Type) where
  | base (mv : Move Reg VReg Cond)
  | rematAdd (x base : Nat) (disp : BitVec 64) (d : Reg)

/-- Lookup a rematerializable `.addImm64 base disp` definition for `x` whose `base` currently
resides in a non-scratch GPR `rb` and whose `I.gpr.op` rematerialization is flag-preserving. -/
def rematBaseOf? (I : Isa) (st : SymState I) (x : Nat) : Option (Nat × BitVec 64 × I.Reg) :=
  let R := Option (Nat × BitVec 64 × I.Reg)
  Option.casesOn (st.defs.find? x) none fun df =>
    let onAdd (base : Nat) (disp : BitVec 64) : R :=
      (findGprFor I true st.regs (.var base)).map fun rb => (base, disp, rb)
    let f2 : Nat → Nat → R := fun _ _ => none
    let f3 : Nat → Nat → Nat → R := fun _ _ _ => none
    let fb : Nat → Nat → BitVec 64 → R := fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => R) df onAdd fb (fun _ _ _ _ => none) (fun _ => none)
      f3 fb (fun _ _ _ _ => none) (fun _ _ _ _ => none) f3 f3 f3 (fun _ _ _ => none)
      (fun _ _ _ _ => none) f3 (fun _ _ _ _ => none) f2 f3 fb f2 (fun _ _ => none)
      (fun _ _ _ _ _ => none)

/-- Find the first `i64` variable argument in `args` that is missing from non-scratch GPRs
in `st.regs` and has a live `.addImm64 base disp` base in a non-scratch GPR. -/
def findMissingRematArg (I : Isa) (st : SymState I) :
    {sig : List Ty} → Tup (Arg VNat) sig → Option (Nat × Nat × BitVec 64 × I.Reg)
  | [], () => none
  | t :: _, (a, as) =>
    match t, a with
    | .bits 64, .var x =>
      if (findGprFor I true st.regs (.var x)).isNone then
        match rematBaseOf? I st x with
        | some (base, disp, rb) => some (x, base, disp, rb)
        | none => findMissingRematArg I st as
      else findMissingRematArg I st as
    | _, _ => findMissingRematArg I st as

/-- Compatibility `Prop` stubs (0 IR/C cost) for `delta` lists in `RegaLemmasRemat`. -/
def tryRematDirect._sparseCasesOn_1 : Prop := True
def tryRematDirect.match_1 : Prop := True
def tryRematCmpEqImm._sparseCasesOn_4 : Prop := True
def tryRematCmpEqImm.match_4 : Prop := True
def tryRematAdd64SameDst._sparseCasesOn_5 : Prop := True
def tryRematAdd64SameDst.match_5 : Prop := True

/-- Direct 1-instruction `Base + ConstDisp` lowering when an `i64` op (`copy`, `add imm`,
`sub imm`) yields `recordDef = some (.addImm64 base disp)` into `.gpr rd`. -/
def tryRematDirect (I : Isa) (st : SymState I) (df? : Option DefFact) {ts : List Ty}
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) : Option (List I.Directive × FlagMask) :=
  let R := Option (List I.Directive × FlagMask)
  let D := PDst I.Reg I.VReg I.Cond
  List.casesOn (motive := fun ts => Tup D ts → R) ts (fun _ => none)
    (fun t0 ts0 ds =>
      Ty.casesOn (motive := fun t0 => Tup D (t0 :: ts0) → R) t0 (fun _ => none)
        (fun w ds =>
          if hw : w = 64 then
            List.casesOn (motive := fun ts0 => Tup D (.bits 64 :: ts0) → R) ts0
              (fun ds =>
                @PDst.casesOn I.Reg I.VReg I.Cond (fun _ _ => R) (.bits 64) ds.1
                  (fun rd =>
                    Option.casesOn df? none fun df =>
                      let onAdd (base : Nat) (disp : BitVec 64) : R :=
                        (findGprFor I true st.regs (.var base)).bind fun rb =>
                          (rematAddImm64 I rb rd disp).map (·, FlagMask.none)
                      let f2 : Nat → Nat → R := fun _ _ => none
                      let f3 : Nat → Nat → Nat → R := fun _ _ _ => none
                      let fb : Nat → Nat → BitVec 64 → R := fun _ _ _ => none
                      DefFact.casesOn (motive := fun _ => R) df onAdd fb (fun _ _ _ _ => none)
                        (fun _ => none) f3 fb (fun _ _ _ _ => none) (fun _ _ _ _ => none) f3 f3 f3
                        (fun _ _ _ => none) (fun _ _ _ _ => none) f3 (fun _ _ _ _ => none) f2 f3 fb
                        f2 (fun _ _ => none) (fun _ _ _ _ _ => none))
                  (fun _ => none) (fun _ => none))
              (fun _ _ _ => none) (hw ▸ ds)
          else none)
        (fun _ _ => none) (fun _ _ _ => none) ds)
    dsts

/-- Two-instruction 64-bit `(base + disp) + y` / `y + (base + disp)` lowering into `.gpr rd`
with zero extra registers (even when `rd == ry`), using `rd := rb + ry; rd := rd + disp`. -/
def tryRematAdd64SameDst (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) : Option (List I.Directive × FlagMask) :=
  let R := Option (List I.Directive × FlagMask)
  let D := PDst I.Reg I.VReg I.Cond
  let onAdd (t : Ty) : Tup (Arg VNat) [t, t] → Tup D [t] → R :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Tup D [t] → R) t (fun _ _ => none)
      (fun w as ds =>
        if hw : w = 64 then
          let as64 : Tup (Arg VNat) [.bits 64, .bits 64] := hw ▸ as
          let ds64 : Tup D [.bits 64] := hw ▸ ds
          Arg.casesOn as64.1
            (fun x =>
              Arg.casesOn as64.2.1
                (fun y =>
                  @PDst.casesOn I.Reg I.VReg I.Cond (fun _ _ => R) (.bits 64) ds64.1
                    (fun rd =>
                      let run (remVar otherVar : Nat) : R :=
                        if (findGprFor I true st.regs (.var remVar)).isSome then none
                        else (rematBaseOf? I st remVar).bind fun p =>
                          (findGprFor I true st.regs (.var otherVar)).bind fun ry =>
                            (I.gpr.op (.add (.bits 64)) (.gpr p.2.2, .gpr ry, ()) (.gpr rd, ())
                                .default).bind fun q =>
                              (rematAddImm64 I rd rd p.2.1).map fun c2 => (q.1 ++ c2, q.2)
                      run x y <|> run y x)
                    (fun _ => none) (fun _ => none))
                (fun _ => none))
            (fun _ => none)
        else none)
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let u1 (t : Ty) : Tup (Arg VNat) [t] → Tup D [t] → R := fun _ _ => none
  let u2 (t : Ty) : Tup (Arg VNat) [t, t] → Tup D [t] → R := fun _ _ => none
  let b1 (n : Nat) : Tup (Arg VNat) [.bits n] → Tup D [.bits n] → R := fun _ _ => none
  let b2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → Tup D [.bits n] → R := fun _ _ => none
  let b2w (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → Tup D [.bits n, .bits n] → R :=
    fun _ _ => none
  let z2 (m n : Nat) : Tup (Arg VNat) [.bits m] → Tup D [.bits n] → R := fun _ _ => none
  let tb2 (t : Ty) (_ : BitVec 8) : Tup (Arg VNat) [t, t] → Tup D [t] → R := fun _ _ => none
  let f3 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bits n] → Tup D [.bits n] → R :=
    fun _ _ => none
  let c2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bool] → Tup D [.bits n, .bool] → R :=
    fun _ _ => none
  let fi (f : Fmt) (n : Nat) : Tup (Arg VNat) [.float f] → Tup D [.bits n] → R := fun _ _ => none
  let if_ (n : Nat) (f : Fmt) : Tup (Arg VNat) [.bits n] → Tup D [.float f] → R := fun _ _ => none
  let s2 : Tup (Arg VNat) [v4i32, v4i32] → Tup D [v4i32] → R := fun _ _ => none
  @OpCode.casesOn (fun sig ts _ => Tup (Arg VNat) sig → Tup D ts → R) _ _ code u1 onAdd u2 u2
    u1 u2 u2 u2 u1 (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1
    (fun _ _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ _ => none) z2 z2 z2
    (fun _ _ _ => none) c2 c2 b2w b2w b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) u2 tb2 tb2 (fun _ _ => none)
    s2 s2 (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) tb2 (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1
    (fun _ _ _ _ _ _ => none) fi fi if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) u1 args dsts

/-- Fold 64-bit equality/inequality `(base + disp) ==/!= imm` into `base ==/!= (imm - disp)`
without allocating any temporary register. -/
def tryRematCmpEqImm (I : Isa) (st : SymState I) (vh : VariantHint) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) : Option (List I.Directive × FlagMask) :=
  let R := Option (List I.Directive × FlagMask)
  let D := PDst I.Reg I.VReg I.Cond
  let onCmp (co : CmpOp) (t m : Ty) (_ : m = t.mask) : Tup (Arg VNat) [t, t] → Tup D [m] → R :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Tup D [m] → R) t (fun _ _ => none)
      (fun w as ds =>
        if hw : w = 64 then
          Ty.casesOn (motive := fun m => Tup D [m] → R) m
            (fun ds =>
              if !(co == .eq || co == .ne) then none
              else
                let as64 : Tup (Arg VNat) [.bits 64, .bits 64] := hw ▸ as
                let run (x : Nat) (c : BitVec 64) : R :=
                  if (findGprFor I true st.regs (.var x)).isSome then none
                  else (rematBaseOf? I st x).bind fun (_, disp, rb) =>
                    I.gpr.op (.cmp co (.bits 64)) (.gpr rb, .imm (c - disp), ()) (ds.1, ()) vh
                match as64.1, as64.2.1 with
                | .var x, .imm c | .imm c, .var x => run x c
                | _, _ => none)
            (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) ds
        else none)
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let u1 (t : Ty) : Tup (Arg VNat) [t] → Tup D [t] → R := fun _ _ => none
  let u2 (t : Ty) : Tup (Arg VNat) [t, t] → Tup D [t] → R := fun _ _ => none
  let b1 (n : Nat) : Tup (Arg VNat) [.bits n] → Tup D [.bits n] → R := fun _ _ => none
  let b2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → Tup D [.bits n] → R := fun _ _ => none
  let b2w (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → Tup D [.bits n, .bits n] → R :=
    fun _ _ => none
  let z2 (m n : Nat) : Tup (Arg VNat) [.bits m] → Tup D [.bits n] → R := fun _ _ => none
  let tb2 (t : Ty) (_ : BitVec 8) : Tup (Arg VNat) [t, t] → Tup D [t] → R := fun _ _ => none
  let f3 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bits n] → Tup D [.bits n] → R :=
    fun _ _ => none
  let c2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bool] → Tup D [.bits n, .bool] → R :=
    fun _ _ => none
  let fi (f : Fmt) (n : Nat) : Tup (Arg VNat) [.float f] → Tup D [.bits n] → R := fun _ _ => none
  let if_ (n : Nat) (f : Fmt) : Tup (Arg VNat) [.bits n] → Tup D [.float f] → R := fun _ _ => none
  let s2 : Tup (Arg VNat) [v4i32, v4i32] → Tup D [v4i32] → R := fun _ _ => none
  @OpCode.casesOn (fun sig ts _ => Tup (Arg VNat) sig → Tup D ts → R) _ _ code u1 u2 u2 u2
    u1 u2 u2 u2 u1 (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1
    onCmp (fun _ _ _ => none) (fun _ _ _ _ _ => none) z2 z2 z2
    (fun _ _ _ => none) c2 c2 b2w b2w b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) u2 tb2 tb2 (fun _ _ => none)
    s2 s2 (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) tb2 (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1
    (fun _ _ _ _ _ _ => none) fi fi if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) u1 args dsts

/-- Check whether `r` has no binding at all in `st.regs`. -/
def regUnusedIn (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (r : I.Reg) : Bool :=
  R.all fun p => !regLocMatchesGpr p.2 r

/-- Pick a non-scratch allocatable register to materialize a missing `addImm64` operand of `op`:
either its sole `.gpr rd` destination or a register completely unused in `st.regs`. -/
def rematTempCands (I : Isa) (saved : List I.Reg) (st : SymState I) {ts : List Ty}
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) : List I.Reg :=
  let D := PDst I.Reg I.VReg I.Cond
  let dstCands : List I.Reg :=
    List.casesOn (motive := fun ts => Tup D ts → List I.Reg) ts (fun _ => [])
      (fun t0 ts0 ds =>
        List.casesOn (motive := fun ts0 => Tup D (t0 :: ts0) → List I.Reg) ts0
          (fun ds =>
            @PDst.casesOn I.Reg I.VReg I.Cond (fun _ _ => List I.Reg) t0 ds.1
              (fun rd => [rd]) (fun _ => []) (fun _ => []))
          (fun _ _ _ => []) ds)
      dsts
  let freeCands : List I.Reg :=
    (I.frame.allocatable ++ saved).filter fun r =>
      !(I.frame.scratch.contains r) && regUnusedIn I st.regs r
  dstCands ++ freeCands

end

public section

deriving instance DecidableEq, Repr for ShufMove

end

end Rega
end LeanQbe.T

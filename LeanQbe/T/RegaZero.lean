module

public import LeanQbe.T.RegaDefs

/-!
# Flag-Liveness Gate and Zero-Idiom Lowering Helpers (`T.RegaZero`)

Shared by `LeanQbe.T.Rega`, `LeanQbe.T.RegaLemmas0`, and `LeanQbe.T.RegaLemmasZero`:
* `stHasFlagReg` and `flagsDeadAt`: combine sound in-state flag deadness with the untrusted
  `Hints.deadFlags` oracle.
* `execMovi`: flag-liveness-gated `movi` lowering hook (`I.gpr.moviDeadFlags?`), preserving
  exact `I.gpr.movi` fallback when `moviDeadFlags? = none` or flags may be live.
* `tryMoviZero`: `OpCode` zero-constant lowering via `I.gpr.moviDeadFlags?` when flags are
  dead, applying `clob` (`maskAll` on x64 `xorl %ed, %ed`) so invalid hints fail closed.
-/

set_option autoImplicit false
set_option compiler.extract_closed false

@[expose] public section

namespace LeanQbe.T
namespace Rega

/-- `true` iff symbolic register map `R` currently holds any live `.flag` binding. -/
def stHasFlagReg {I : Isa} (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) : Bool :=
  R.any fun p => RegLoc.casesOn p.2 (fun _ => false) (fun _ => false) (fun _ => false)
    (fun _ => true)

/-- `true` when flags are dead in `st` (either neither `st.flags` nor `.flag` regs hold a
flag, or the untrusted `Hints.deadFlags` oracle marks `ip?` dead). Always paired with the hook's
returned `FlagMask` so an invalid hint drops any live flag fact and fails closed. -/
def flagsDeadAt (I : Isa) (h : I.Hints) (ip? : Option Nat) (st : SymState I) : Bool :=
  (st.flags.isNone && !stHasFlagReg st.regs) || (ip?.map (h.deadFlags.getD · false)).getD false

/-- Select `I.gpr.moviDeadFlags?` when flags are dead in `st` or `deadHint = true`, falling
back to `I.gpr.movi` (`FlagMask.none`) otherwise. -/
def execMovi (I : Isa) (st : SymState I) (deadHint : Bool) (d : I.Reg) (c : BitVec 64) :
    List I.Directive × FlagMask :=
  Option.casesOn I.gpr.moviDeadFlags? (I.gpr.movi d c, FlagMask.none) fun fn =>
    if (st.flags.isNone && !stHasFlagReg st.regs) || deadHint then fn d c
    else (I.gpr.movi d c, FlagMask.none)

/-- Lower a zero-constant scalar op via `I.gpr.moviDeadFlags?` when `flagsDeadAt` holds. -/
def tryMoviZero (I : Isa) (h : I.Hints) (ip : Nat) (st : SymState I)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool) :=
  if !flagsDeadAt I h (some ip) st then none
  else
    Option.casesOn I.gpr.moviDeadFlags? none fun fn =>
      let R := Option (List I.Directive × FlagMask × Bool)
      let emit (n : Nat) (rd : I.Reg) : R :=
        let p := fn rd 0#64
        some (p.1, p.2, Nat.beq n 32 && I.frame.bitWidths.contains 32)
      let onCopy (t : Ty) : Tup (Arg VNat) [t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R :=
        Ty.casesOn
          (motive := fun t => Tup (Arg VNat) [t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R) t
          (fun as ds =>
            Arg.casesOn as.1 (fun _ => none) fun b =>
              Bool.casesOn b
                (@PDst.casesOn I.Reg I.VReg I.Cond (fun _ _ => R) .bool ds.1
                  (fun rd => emit 0 rd) (fun _ => none) (fun _ => none))
                none)
          (fun n as ds =>
            Arg.casesOn as.1 (fun _ => none) fun c =>
              @PDst.casesOn I.Reg I.VReg I.Cond (fun _ _ => R) (.bits n) ds.1
                (fun rd =>
                  if Nat.ble n 64 && I.frame.bitWidths.contains n && c == 0#n then emit n rd
                  else none)
                (fun _ => none) (fun _ => none))
          (fun _ _ _ => none) (fun _ _ _ _ => none)
      let onOfBool (n : Nat) (as : Tup (Arg VNat) [.bool])
          (ds : Tup (PDst I.Reg I.VReg I.Cond) [.bits n]) : R :=
        Arg.casesOn as.1 (fun _ => none) fun b =>
          Bool.casesOn b
            (@PDst.casesOn I.Reg I.VReg I.Cond (fun _ _ => R) (.bits n) ds.1
              (fun rd =>
                if Nat.ble n 64 && I.frame.bitWidths.contains n then emit n rd else none)
              (fun _ => none) (fun _ => none))
            none
      let onBitcast (t u : Ty) (_ : t.size = u.size) :
          Tup (Arg VNat) [t] → Tup (PDst I.Reg I.VReg I.Cond) [u] → R :=
        Ty.casesOn
          (motive := fun t => Tup (Arg VNat) [t] → Tup (PDst I.Reg I.VReg I.Cond) [u] → R) t
          (fun _ _ => none)
          (fun m =>
            Ty.casesOn
              (motive := fun u =>
                Tup (Arg VNat) [.bits m] → Tup (PDst I.Reg I.VReg I.Cond) [u] → R) u
              (fun _ _ => none)
              (fun n as ds =>
                Arg.casesOn as.1 (fun _ => none) fun c =>
                  @PDst.casesOn I.Reg I.VReg I.Cond (fun _ _ => R) (.bits n) ds.1
                    (fun rd =>
                      if Nat.ble m 64 && Nat.ble n 64 && I.frame.bitWidths.contains m &&
                          I.frame.bitWidths.contains n && c == 0#m then emit n rd
                      else none)
                    (fun _ => none) (fun _ => none))
              (fun _ _ _ => none) (fun _ _ _ _ => none))
          (fun _ _ _ => none) (fun _ _ _ _ => none)
      let D := PDst I.Reg I.VReg I.Cond
      let u1 (t : Ty) : Tup (Arg VNat) [t] → Tup D [t] → R := fun _ _ => none
      let u2 (t : Ty) : Tup (Arg VNat) [t, t] → Tup D [t] → R := fun _ _ => none
      let b1 (n : Nat) : Tup (Arg VNat) [.bits n] → Tup D [.bits n] → R := fun _ _ => none
      let b2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → Tup D [.bits n] → R :=
        fun _ _ => none
      let b2w (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → Tup D [.bits n, .bits n] → R :=
        fun _ _ => none
      let z2 (m n : Nat) : Tup (Arg VNat) [.bits m] → Tup D [.bits n] → R := fun _ _ => none
      let tb2 (t : Ty) (_ : BitVec 8) : Tup (Arg VNat) [t, t] → Tup D [t] → R := fun _ _ => none
      let f3 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bits n] → Tup D [.bits n] → R :=
        fun _ _ => none
      let c2 (n : Nat) :
          Tup (Arg VNat) [.bits n, .bits n, .bool] → Tup D [.bits n, .bool] → R :=
        fun _ _ => none
      let fi (f : Fmt) (n : Nat) : Tup (Arg VNat) [.float f] → Tup D [.bits n] → R :=
        fun _ _ => none
      let if_ (n : Nat) (f : Fmt) : Tup (Arg VNat) [.bits n] → Tup D [.float f] → R :=
        fun _ _ => none
      let s2 : Tup (Arg VNat) [v4i32, v4i32] → Tup D [v4i32] → R := fun _ _ => none
      @OpCode.casesOn (fun sig ts _ => Tup (Arg VNat) sig → Tup D ts → R) _ _ code onCopy u2 u2 u2
        u1 u2 u2 u2 u1 (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1
        (fun _ _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ _ => none) z2 z2 z2 onOfBool
        c2 c2 b2w b2w b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none)
        onBitcast (fun _ _ _ _ => none) u2 tb2 tb2 (fun _ _ => none) s2 s2
        (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
        (fun _ _ _ _ _ => none) tb2 (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1
        (fun _ _ _ _ _ _ => none) fi fi if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none)
        (fun _ _ _ => none) u1 args dsts

end Rega
end LeanQbe.T

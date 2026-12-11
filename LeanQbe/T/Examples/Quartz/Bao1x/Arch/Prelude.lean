/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Backend.AriscaBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Quartz.Backend.QuartzRModule
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.EnumElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import Lean.Meta.Tactic.Simp.RegisterCommand
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x Clean Architectural Quartz Prelude (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude`)

Shared, zero-duplication Quartz hardware types, generic combinators, and `.Wf` proof helpers
used across all `LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.*` and
`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.*` architectural modules.
-/

set_option autoImplicit false

public section
/-- Simp attribute for Quartz denotational evaluation and `BitVec 1` normalization. -/
register_simp_attr quartz_simp
end

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab

@[expose] public section

/-! ## 1. Shared Parametric SRAM Port Types -/

/-- Synchronous SRAM read port `(rd_en, rd_addr)`. -/
abbrev RamReadPort (addrW : Nat) : QType := .struct "RamReadPort"
  [ ("rd_en", .bool), ("rd_addr", .bits addrW) ]

/-- Synchronous SRAM write port `(wr_en, wr_mask, wr_addr, wr_data)`. -/
abbrev RamWritePort (addrW dataW maskW : Nat) : QType := .struct "RamWritePort"
  [ ("wr_en", .bool), ("wr_mask", .bits maskW), ("wr_addr", .bits addrW), ("wr_data", .bits dataW) ]

/-- Unified 1W1RS SRAM command bundle shared across ICache, DCache, Mailbox, and SRAM wrappers. -/
abbrev Ram1w1rsCmd (addrW dataW maskW : Nat) : QType := .struct "Ram1w1rsCmd"
  [ ("wr", RamWritePort addrW dataW maskW), ("rd", RamReadPort addrW) ]

abbrev BankRamCmd : QType := Ram1w1rsCmd 9 64 0   -- 4× ICache 512×64 banks
abbrev TagRamCmd  : QType := Ram1w1rsCmd 7 22 0   -- 4× ICache + 4× DCache 128×22 tags
abbrev DataRamCmd : QType := Ram1w1rsCmd 10 32 4  -- 4× DCache 1024×32 masked data
abbrev MboxRamCmd : QType := Ram1w1rsCmd 10 32 0  -- 2× Mailbox 1024×32 unmasked data

/-! ## 2. Module Constructors -/

/-- Build a combinational `QCombModule` from a pure `QExpr` body. -/
def mkComb {In Out : QType} (name : String)
    (body : ∀ {var fn}, var In → QExpr var fn Out) : QCombModule In Out where
  name := name
  body := fun _ _ => .retFn name "inp" fun inp => .ret (body inp)

/-- Build a combinational `QCombModule` from an extended `QEExpr` body. -/
def mkCombE {In Out : QType} (name : String)
    (body : ∀ {var fn}, var In → QEExpr var fn Out) : QCombModule In Out where
  name := name
  body := fun _ _ => .retFn name "inp" body

/-- Build a sequential `QSeqModule` with `.undef State` reset. -/
def mkSeq {In State Out : QType} (name : String)
    (step : ∀ {var fn}, QFns var fn (.pair State In) (.pair State Out)) :
    QSeqModule In State Out where
  name := name
  initState := .undef State
  step := fun _ _ => step

/-- Evaluate a closed `QFns` denotationally under `QType.interp`. -/
abbrev evalQFns {In Out : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In Out)
    (x : In.interp) : Out.interp :=
  (f QType.interp QType.interpFn).interp x

/-! ## 3. Shared `(quartz|...)` Hardware Combinators -/

section Combinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- 4-way balanced mux (`sel: bits 2`). -/
@[reducible] def qMux4 {t : QType} (sel : QExpr var fn (.bits 2))
    (v0 v1 v2 v3 : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $sel[1] then (if $sel[0] then $v3 else $v2)
                      else (if $sel[0] then $v1 else $v0))

/-- 3-way mux (`sel = 2` or `3` selects `v2`). -/
@[reducible] def qMux3 {t : QType} (sel : QExpr var fn (.bits 2))
    (v0 v1 v2 : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $sel[1] then $v2 else (if $sel[0] then $v1 else $v0))

/-- Expand a 4-bit byte-write mask into a 32-bit bit-write mask (`m[i]` repeated 8×). -/
@[reducible] def qByteExpand4 (m : QExpr var fn (.bits 4)) : QExpr var fn (.bits 32) :=
  let b (i : Nat) : QExpr var fn (.bits 8) := (quartz| if $m[$i] then 0xff#8 else 0x00#8)
  (quartz| $(b 3) ++ $(b 2) ++ $(b 1) ++ $(b 0))

/-- Set-dominant synchronous SR latch with synchronous reset. -/
@[reducible] def qStepSrLatch (rst set clr cur : QExpr var fn .bool) : QExpr var fn .bool :=
  (quartz| if $rst then false else if $set then true else if $clr then false else $cur)

/-- Synchronous up/down counter step (`inc && !dec` increments, `!inc && dec` decrements). -/
@[reducible] def qStepUpDown {w : Nat} (cnt : QExpr var fn (.bits w))
    (inc dec : QExpr var fn .bool) : QExpr var fn (.bits w) :=
  (quartz| if $inc && !$dec then $cnt + 1#w else if !$inc && $dec then $cnt - 1#w else $cnt)

/-- Synchronous active-high clock-enable register update. -/
@[reducible] def qClockGate {t : QType} (tick : QExpr var fn .bool)
    (cur nxt : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $tick then $nxt else $cur)

/-- Disjunction of a list of boolean `QExpr`s. -/
@[reducible] def qOrs : List (QExpr var fn .bool) → QExpr var fn .bool
  | [] => (quartz| false)
  | [x] => x
  | x :: y :: xs => (quartz| $x || $(qOrs (y :: xs)))

/-- Conjunction of a list of boolean `QExpr`s. -/
@[reducible] def qAnds : List (QExpr var fn .bool) → QExpr var fn .bool
  | [] => (quartz| true)
  | [x] => x
  | x :: y :: xs => (quartz| $x && $(qAnds (y :: xs)))

/-- Masked bitvector match `(x &&& mask) == pat`. -/
@[reducible] def qMask {w : Nat} (x : QExpr var fn (.bits w)) (mask pat : BitVec w) :
    QExpr var fn .bool :=
  (quartz| ($x &&& $mask) == $pat)

/-- Disjunction of masked bitvector implicants. -/
@[reducible] def qMaskAny {w : Nat} (x : QExpr var fn (.bits w))
    (cases : List (BitVec w × BitVec w)) : QExpr var fn .bool :=
  qOrs (cases.map fun (m, p) => qMask x m p)

/-- Zero-gate recursive wire bit-reversal of `w` bits starting at bit offset `off`. -/
@[reducible] def qRevSlice {n : Nat} (off : Nat) :
    (w : Nat) → QExpr var fn (.bits n) → QExpr var fn (.bits w)
  | 0, _ => .const 0#0
  | w + 1, x => .binop .app (qRevSlice (off + 1) w x) (.unop (.slice off 1) x)

/-- Zero-gate 32-bit wire reversal. -/
@[reducible] def qRev32 (x : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  qRevSlice 0 32 x

/-- Index bit-width needed to address an array of length `len` (`≥ 1`). -/
@[reducible] def arrayIdxWidth (len : Nat) : Nat :=
  if len ≤ 1 then 1 else Nat.log2 (len - 1) + 1

/-- Recursive helper for `qMapArray`: updates indices `0..k-1` using `arrayIdxWidth len`-bit
constant indices. -/
def qMapArrayGo {t : QType} {len : Nat}
    (updElem : Nat → QExpr var fn t → QEExpr var fn t) :
    Nat → QExpr var fn (.array t len) → QEExpr var fn (.array t len)
  | 0, arr => .ret arr
  | k + 1, arr =>
    let idxW := arrayIdxWidth len
    let idx : QExpr var fn (.bits idxW) := .const (BitVec.ofNat idxW k)
    (quartz|
      let cur := $arr[$idx]
      let nxt := $(updElem k (quartz| cur))
      let arr' := $arr[$idx := nxt]
      $(qMapArrayGo updElem k (quartz| arr')))

/-- Apply a per-element update function to every index `0..len-1` of a `QType.array`,
automatically deriving both index bit-width (`arrayIdxWidth len`) and bound (`len`). -/
@[reducible] def qMapArray {t : QType} {len : Nat}
    (updElem : Nat → QExpr var fn t → QEExpr var fn t)
    (arr : QExpr var fn (.array t len)) : QEExpr var fn (.array t len) :=
  qMapArrayGo updElem len arr

end Combinators

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch

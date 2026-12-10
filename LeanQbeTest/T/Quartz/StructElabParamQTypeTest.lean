/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Transform
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.Elab.Notation
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.EnumElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
import LeanQbe.T.Examples.Quartz.Elab.PackageElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Parametric `QType` Field & Parameterized `quartz_struct!` Tests

Regression test suite for `StructElab` (and `QuartzTermElab` / `Notation`) covering:
1. Direct `QType`-valued fields inside `quartz_struct! ... where` (parametric `QType` abbrevs,
   `.array` `QType` abbrevs, `QVec` of `QType`, nested `QVec`, `Prod`/`×` and `Sum`/`⊕` mixing
   `QType`/`Type`, dot-notation `QType` fields, multi-ident explicit binders, docstrings/defaults,
   qualified sub-namespace types, explicit `QType.interp`, and `abbrev` aliases).
2. Parameterized `quartz_struct!` with `(w : Nat)`, `(addrW dataW maskW : Nat)`, `(t : QType)`,
   custom structure parameters `(g : TestGeom)`, and mixed multi-parameter telescopes, including
   parametric `S.qtype_wf`.
3. Nesting both `QType`-valued fields, `quartz_enum!` fields (bijective and non-bijective), and
   parameterized `quartz_struct!` fields inside another `quartz_struct!`, with `ofQ_toQ`,
   `toQ_ofQ`, `qtype_wf`, `hasNoPadding = true`, and `path_*`.
4. `(quartz| ...)` surface syntax (nested field reads, array indexing into `QVec` of `QType` and
   parameterized structs, struct construction/update including type aliases, spliced field reads,
   parametric circuits, `quartz_package!` function + sequential module, and `.Wf`).
5. `qget` / `qupd` denotational projections and updates reducing by `rfl`.
6. Clean error reporting on invalid field types / invalid binders and kernel `<= std3` audit.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.StructElabParamQTypeTest

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab

/-! ## 1. Shared Parametric `QType` Abbrevs, Geometry & Sub-Namespace -/

structure TestGeom where
  addrW : Nat
  dataW : Nat
  maskW : Nat

def geom512x64 : TestGeom := { addrW := 9, dataW := 64, maskW := 0 }
def geom1024x32m4 : TestGeom := { addrW := 10, dataW := 32, maskW := 4 }

abbrev TestPulseReg (w : Nat) : QType := .struct "TestPulseReg"
  [ ("storage", .bits w), ("re", .bool) ]

abbrev TestRamCmd (addrW dataW maskW : Nat) : QType := .struct "TestRamCmd"
  [ ("wr_en", .bool), ("wr_mask", .bits maskW), ("wr_addr", .bits addrW)
  , ("wr_data", .bits dataW) ]

abbrev TestRamOut (g : TestGeom) : QType := .struct "TestRamOut"
  [ ("rdData", .bits g.dataW), ("tag", .bits g.addrW) ]

abbrev TestPulseVal32 := (TestPulseReg 32).interp

namespace SubMod
abbrev SubBanksOut : QType := .array (TestRamCmd 9 64 0) 4

quartz_struct! SubLeafRec where
  code : BitVec 4
  ok   : BitVec 1
end SubMod

/-! ## 2. Direct `QType`-Valued Fields Inside `quartz_struct!` -/

quartz_struct! MboxEndCsrState where
  wdata     : TestPulseReg 32
  pendingWr : TestPulseReg 4
  enable    : BitVec 4

quartz_struct! VexCacheSramsOut where
  icacheBanks : QVec (TestRamOut geom512x64) 4
  dcacheData  : QVec (TestRamOut geom1024x32m4) 4

quartz_struct! CacheSramCmdOut where
  icacheBanks : SubMod.SubBanksOut
  leafRec     : SubMod.SubLeafRec
  leafQType   : SubMod.SubLeafRec.qtype
  extra       : TestPulseVal32

quartz_struct! DotAndCompound where
  flag    : .bool
  word    : .bits 16
  arrDot  : QVec (.bits 8) 4
  arr2d   : QVec (QVec (TestPulseReg 8) 2) 2
  arrPair : QVec (TestPulseReg 8 × TestPulseReg 4) 2
  pairF   : TestPulseReg 8 × BitVec 4
  prodF   : Prod (TestPulseReg 8) (BitVec 4)
  sumF    : TestPulseReg 8 ⊕ BitVec 9
  sumAppF : Sum (TestPulseReg 8) (BitVec 9)
  (a b    : TestPulseReg 4)

quartz_struct! DocumentedWithDefaults where
  /-- Pulse register field. -/
  wdata : TestPulseReg 32
  /-- Vector of RAM outputs. -/
  banks : QVec (TestRamOut geom512x64) 2
  /-- Plain bitvector with default value. -/
  en    : BitVec 1 := 0#1

quartz_struct! ExplicitInterpCompat (t : QType) where
  a : QType.interp t
  b : t.interp
  c : QVec (QType.interp (TestRamOut geom512x64)) 2
  d : QVec (TestRamOut geom512x64).interp 2

example : MboxEndCsrState.qtype = .struct "MboxEndCsrState"
    [ ("wdata", TestPulseReg 32), ("pendingWr", TestPulseReg 4), ("enable", .bits 4) ] := rfl
example : MboxEndCsrState.qtype.size = 42 := rfl
example : MboxEndCsrState.qtype.hasNoPadding = true := rfl
example : MboxEndCsrState.qtype.wf = true := MboxEndCsrState.qtype_wf

example : VexCacheSramsOut.qtype = .struct "VexCacheSramsOut"
    [ ("icacheBanks", .array (TestRamOut geom512x64) 4)
    , ("dcacheData", .array (TestRamOut geom1024x32m4) 4) ] := rfl
example : VexCacheSramsOut.qtype.size = (73 * 4 + 42 * 4) := rfl
example : VexCacheSramsOut.qtype.hasNoPadding = true := rfl
example : VexCacheSramsOut.qtype.wf = true := VexCacheSramsOut.qtype_wf

example : CacheSramCmdOut.qtype = .struct "CacheSramCmdOut"
    [ ("icacheBanks", SubMod.SubBanksOut), ("leafRec", SubMod.SubLeafRec.qtype)
    , ("leafQType", SubMod.SubLeafRec.qtype), ("extra", TestPulseReg 32) ] := rfl
example : CacheSramCmdOut.qtype.size = (74 * 4 + 5 + 5 + 33) := rfl
example : CacheSramCmdOut.qtype.hasNoPadding = true := rfl
example : CacheSramCmdOut.qtype.wf = true := CacheSramCmdOut.qtype_wf

example : DotAndCompound.qtype.hasNoPadding = true := rfl
example : DotAndCompound.qtype.wf = true := DotAndCompound.qtype_wf

example : DocumentedWithDefaults.qtype.wf = true := DocumentedWithDefaults.qtype_wf
example : DocumentedWithDefaults.qtype.hasNoPadding = true := rfl

example (t : QType) : ExplicitInterpCompat.qtype t = .struct "ExplicitInterpCompat"
    [ ("a", t), ("b", t)
    , ("c", .array (TestRamOut geom512x64) 2)
    , ("d", .array (TestRamOut geom512x64) 2) ] := rfl

private def sampleMbox : MboxEndCsrState :=
  { wdata := (0xdeadbeef#32, (1#1, ()))
    pendingWr := (0x5#4, (0#1, ()))
    enable := 0xa#4 }

example : MboxEndCsrState.ofQ (MboxEndCsrState.toQ sampleMbox) = sampleMbox :=
  MboxEndCsrState.ofQ_toQ sampleMbox

example : MboxEndCsrState.toQ (MboxEndCsrState.ofQ (MboxEndCsrState.toQ sampleMbox)) =
    MboxEndCsrState.toQ sampleMbox :=
  MboxEndCsrState.toQ_ofQ (MboxEndCsrState.toQ sampleMbox)

/-! ## 3. Parameterized `quartz_struct!` (`Nat`, Multi-Param, `QType`, `TestGeom`, Enums) -/

quartz_enum! (width := 2) Mode4 where
  | idle := 0
  | run  := 1
  | halt := 2
  | err  := 3

quartz_enum! (width := 2) Mode3 where
  | idle := 0
  | run  := 1
  | halt := 2

quartz_struct! MyPulseReg (w : Nat) where
  storage : BitVec w
  re      : BitVec 1

quartz_struct! MyRamWritePort (addrW dataW maskW : Nat) where
  wr_en   : BitVec 1
  wr_mask : BitVec maskW
  wr_addr : BitVec addrW
  wr_data : BitVec dataW

quartz_struct! MyRamOut (g : TestGeom) where
  rdData : BitVec g.dataW

quartz_struct! MyRamIn (g : TestGeom) where
  cmd    : TestRamCmd g.addrW g.dataW g.maskW
  wrPort : MyRamWritePort g.addrW g.dataW g.maskW
  din    : BitVec g.dataW

quartz_struct! MyPolyBox (t : QType) where
  valid   : BitVec 1
  payload : t
  arr     : QVec t 2

quartz_struct! MyWayArray (g : TestGeom) (ways : Nat) where
  rawWays   : QVec (TestRamOut g) ways
  paramWays : QVec (MyRamOut g) ways

quartz_struct! MultiParamMixed (g : TestGeom) (w : Nat) (t : QType) where
  raw  : TestRamOut g
  reg  : TestPulseReg w
  poly : t
  arr  : QVec t 2

quartz_struct! MixedWithBijectiveEnum (w : Nat) where
  mode  : Mode4
  raw   : TestPulseReg w
  param : MyPulseReg w

quartz_struct! MixedWithNonBijEnum (w : Nat) where
  mode : Mode3
  raw  : TestPulseReg w

abbrev MyPulseAlias32 := MyPulseReg 32

quartz_struct! MyContainer where
  reg        : MyPulseReg 32
  regAlias   : MyPulseAlias32
  arr        : QVec (MyRamOut geom512x64) 4
  rawReg     : TestPulseReg 16
  rawArr     : QVec (TestRamOut geom512x64) 4
  box        : MyPolyBox (TestPulseReg 8)

example (w : Nat) : (MyPulseReg.qtype w).wf = true := MyPulseReg.qtype_wf w
example (w : Nat) : (MyPulseReg.qtype w).hasNoPadding = true := rfl
example : (MyPulseReg.qtype 32).size = 33 := rfl

example (a d m : Nat) : (MyRamWritePort.qtype a d m).wf = true := MyRamWritePort.qtype_wf a d m
example : (MyRamWritePort.qtype 9 64 0).size = 74 := rfl
example : (MyRamWritePort.qtype 10 32 4).size = 47 := rfl

example (g : TestGeom) : (MyRamOut.qtype g).wf = true := MyRamOut.qtype_wf g
example (g : TestGeom) : (MyRamOut.qtype g).hasNoPadding = true := rfl
example : (MyRamOut.qtype geom512x64).size = 64 := rfl

example (g : TestGeom) : (MyRamIn.qtype g).wf = true := MyRamIn.qtype_wf g
example (g : TestGeom) : (MyRamIn.qtype g).hasNoPadding = true := rfl
example : (MyRamIn.qtype geom512x64).size = (74 + 74 + 64) := rfl

example (g : TestGeom) (ways : Nat) : (MyWayArray.qtype g ways).wf = true :=
  MyWayArray.qtype_wf g ways
example (g : TestGeom) (ways : Nat) : (MyWayArray.qtype g ways).hasNoPadding = true := rfl

example (w : Nat) : (MixedWithBijectiveEnum.qtype w).wf = true :=
  MixedWithBijectiveEnum.qtype_wf w
example (w : Nat) : (MixedWithNonBijEnum.qtype w).wf = true :=
  MixedWithNonBijEnum.qtype_wf w

example : MyPolyBox.qtype (.bits 8) = .struct "MyPolyBox"
    [ ("valid", .bits 1), ("payload", .bits 8), ("arr", .array (.bits 8) 2) ] := rfl
example : (MyPolyBox.qtype (TestPulseReg 8)).wf = true := rfl
example : (MyPolyBox.qtype (TestPulseReg 8)).hasNoPadding = true := rfl

example : MyContainer.qtype.wf = true := MyContainer.qtype_wf
example : MyContainer.qtype.hasNoPadding = true := rfl

private def sampleContainer : MyContainer :=
  { reg := { storage := 0x11223344#32, re := 1#1 }
    regAlias := { storage := 0x55667788#32, re := 0#1 }
    arr := .cons ⟨1#64⟩ (.cons ⟨2#64⟩ (.cons ⟨3#64⟩ (.cons ⟨4#64⟩ .nil)))
    rawReg := (0xabcd#16, (1#1, ()))
    rawArr := .cons (10#64, (1#9, ()))
      (.cons (20#64, (2#9, ())) (.cons (30#64, (3#9, ())) (.cons (40#64, (4#9, ())) .nil)))
    box := { valid := 1#1, payload := (0x42#8, (1#1, ())),
             arr := .cons (0x11#8, (0#1, ())) (.cons (0x22#8, (1#1, ())) .nil) } }

example : MyContainer.ofQ (MyContainer.toQ sampleContainer) = sampleContainer :=
  MyContainer.ofQ_toQ sampleContainer

example : MyContainer.toQ (MyContainer.ofQ (MyContainer.toQ sampleContainer)) =
    MyContainer.toQ sampleContainer :=
  MyContainer.toQ_ofQ (MyContainer.toQ sampleContainer)

/-! ## 4. `(quartz| ...)` Surface Syntax, Parametric Circuits, `quartz_package!` & `.Wf` -/

-- Nested field reads and updates on direct `QType`-valued fields
private def mboxStepFn {var : QType → Type} :
    QFn var (.pair MboxEndCsrState.qtype (.bits 32)) MboxEndCsrState.qtype :=
  (quartz| fun p =>
    let (st, din) := p
    let nextData := if st.wdata.re then st.wdata.storage + din else din
    { st with wdata.storage := nextData, wdata.re := true, pendingWr.re := !st.pendingWr.re })

quartz_package! mbox_step_pkg from mboxStepFn

example :
    let out := MboxEndCsrState.ofQ
      ((mbox_step_pkg QType.interp QType.interpFn).interp (MboxEndCsrState.toQ sampleMbox, 1#32))
    out.wdata.1 = (0xdeadbeef#32 + 1#32) ∧ out.wdata.2.1 = 1#1 ∧
    out.pendingWr.2.1 = 1#1 ∧ out.enable = 0xa#4 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Array indexing into `QVec (TestRamOut geom512x64) 4` and `.array`-valued `SubBanksOut`
private def readSramWaysFn {var : QType → Type} :
    QFn var (.pair VexCacheSramsOut.qtype (.pair CacheSramCmdOut.qtype (.bits 2))) (.bits 64) :=
  (quartz| fun p =>
    let (srams, (cmds, wayIdx)) := p
    let staticRd := srams.icacheBanks[0].rdData
    let dynRd    := srams.icacheBanks[wayIdx].rdData
    let cmdData  := cmds.icacheBanks[0].wr_data
    let extraW   := zext(64, cmds.extra.storage)
    (staticRd ^^^ dynRd) + cmdData + extraW)

quartz_package! read_sram_ways_pkg from readSramWaysFn

-- Struct construction (including type aliases) for `MboxEndCsrState` and `MyPulseAlias32`
private def buildMboxFn {var : QType → Type} :
    QFn var (.bits 32) MboxEndCsrState.qtype :=
  (quartz| fun d =>
    let w : TestPulseReg 32 := { storage := d, re := true }
    let p : TestPulseReg 4 := { storage := d[3:0], re := false }
    { wdata := w, pendingWr := p, enable := 0xf#4 : MboxEndCsrState })

quartz_package! build_mbox_pkg from buildMboxFn

example :
    let out := MboxEndCsrState.ofQ
      ((build_mbox_pkg QType.interp QType.interpFn).interp 0x12345678#32)
    out.wdata.1 = 0x12345678#32 ∧ out.wdata.2.1 = 1#1 ∧
    out.pendingWr.1 = 0x8#4 ∧ out.enable = 0xf#4 :=
  ⟨rfl, rfl, rfl, rfl⟩

private def buildAliasPulseFn {var : QType → Type} :
    QFn var (.bits 32) (MyPulseReg.qtype 32) :=
  (quartz| fun d => { storage := d + 1#32, re := true : MyPulseAlias32 })

quartz_package! build_alias_pulse_pkg from buildAliasPulseFn

example :
    MyPulseReg.ofQ 32 ((build_alias_pulse_pkg QType.interp QType.interpFn).interp 41#32) =
    { storage := 42#32, re := 1#1 } := rfl

-- Parameterized `quartz_struct!` inside `(quartz| ...)`: construction, update, nested indexing
private def containerStepFn {var : QType → Type} :
    QFn var (.pair MyContainer.qtype (.bits 2)) (.pair MyContainer.qtype (.bits 64)) :=
  (quartz| fun p =>
    let (c, idx) := p
    let s0 := c.reg.storage + c.regAlias.storage
    let r0 := c.arr[0].rdData
    let rd := c.arr[idx].rdData
    let raw0 := c.rawArr[1].rdData
    let boxSum := zext(64, c.box.payload.storage + c.box.arr[0].storage)
    let newBank0 : MyRamOut geom512x64 := { rdData := r0 + rd + raw0 }
    let c' := { c with
      reg.storage := s0,
      rawReg.re := !c.rawReg.re,
      arr := c.arr[0 := newBank0] }
    (c', r0 + rd + raw0 + boxSum))

quartz_package! container_step_pkg from containerStepFn

example :
    let res := (container_step_pkg QType.interp QType.interpFn).interp
      (MyContainer.toQ sampleContainer, 2#2)
    let c' := MyContainer.ofQ res.1
    c'.reg.storage = (0x11223344#32 + 0x55667788#32) ∧
    c'.rawReg.2.1 = 0#1 ∧
    (c'.arr.getD ⟨0#64⟩ 0).rdData = 24#64 ∧
    res.2 = (24#64 + 0x53#64) :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Parametric first-order circuit over `(g : TestGeom)` using both `TestRamCmd` and `MyRamOut g`
private def paramRamStep (g : TestGeom) {var fn} :
    QFns var fn (MyRamIn.qtype g) (MyRamOut.qtype g) :=
  (quartz| fn paramRamStep(inp : MyRamIn g) : MyRamOut g :=
    let w := if inp.cmd.wr_en then inp.cmd.wr_data else inp.wrPort.wr_data
    { rdData := w ^^^ inp.din : MyRamOut g })

theorem paramRamStep_wf (g : TestGeom) : QFns.Wf (fun _ _ => paramRamStep g) := by
  intro v1 v2 f1 f2
  unfold paramRamStep
  quartz_wf

-- Parametric sequential `QSeqModule` using mixed `QType`-valued + parameterized `quartz_struct!`
quartz_struct! ParamSeqState (w : Nat) where
  pulse : TestPulseReg w
  reg   : MyPulseReg w

private def paramSeqStepFn (w : Nat) {var : QType → Type} :
    QFn var (.pair (ParamSeqState.qtype w) (.bits w))
      (.pair (ParamSeqState.qtype w) (.bits w)) :=
  (quartz| fun si =>
    let (st, d) := si
    let nxt := st.pulse.storage + st.reg.storage + d
    let st' := { st with pulse.storage := nxt, pulse.re := true, reg.storage := st.pulse.storage }
    (st', nxt))

quartz_package! module ParamSeqMod (w : Nat) where
  | init := QResetTree.allZero (ParamSeqState.qtype w)
  | step := paramSeqStepFn w

example :
    ((ParamSeqMod 8).runTrace (ParamSeqMod 8).initState.defaultState [10#8, 5#8, 1#8]).2 =
    [10#8, 15#8, 26#8] := rfl

-- Spliced `$s.wdata.storage`, `$v.icacheBanks[0].rdData`, and parametric `$r.cmd.wr_data`
private def spliceFieldRead {var fn}
    (m : QExpr var fn MboxEndCsrState.qtype)
    (v : QExpr var fn VexCacheSramsOut.qtype) : QExpr var fn (.bits 64) :=
  (quartz| zext(64, $m.wdata.storage) + $v.icacheBanks[0].rdData)

private def spliceParamRead (g : TestGeom) {var fn}
    (r : QExpr var fn (MyRamIn.qtype g)) : QExpr var fn (.bits g.dataW) :=
  (quartz| $r.cmd.wr_data ^^^ $r.wrPort.wr_data ^^^ $r.din)

example :
    let v : VexCacheSramsOut :=
      { icacheBanks := .cons (100#64, (0#9, ()))
          (.cons (0#64, (0#9, ())) (.cons (0#64, (0#9, ())) (.cons (0#64, (0#9, ())) .nil)))
        dcacheData := .cons (0#32, (0#10, ()))
          (.cons (0#32, (0#10, ())) (.cons (0#32, (0#10, ())) (.cons (0#32, (0#10, ())) .nil))) }
    (spliceFieldRead (var := QType.interp) (fn := QType.interpFn)
      (.const (MboxEndCsrState.toQ sampleMbox)) (.const (VexCacheSramsOut.toQ v))).interp =
    (BitVec.setWidth 64 0xdeadbeef#32 + 100#64) := rfl

example :
    let inp : MyRamIn geom512x64 :=
      { cmd := (1#1, (0#0, (0#9, (0x0f#64, ()))))
        wrPort := { wr_en := 1#1, wr_mask := 0#0, wr_addr := 0#9, wr_data := 0xf0#64 }
        din := 0x01#64 }
    (spliceParamRead geom512x64 (var := QType.interp) (fn := QType.interpFn)
      (.const (MyRamIn.toQ geom512x64 inp))).interp = 0xfe#64 := rfl

/-! ## 5. `qget` / `qupd` Denotational Projections & Updates (`rfl`) -/

example :
    let _q := MboxEndCsrState.toQ sampleMbox
    qget(_q.wdata.storage) = 0xdeadbeef#32 ∧ qget(_q.wdata.re) = 1#1 ∧
    qget(sampleMbox.wdata.storage) = 0xdeadbeef#32 :=
  ⟨rfl, rfl, rfl⟩

example :
    let q := MboxEndCsrState.toQ sampleMbox
    let _q' := qupd(q with wdata.storage := 0x1234#32, enable := 0x7#4)
    qget(_q'.wdata.storage) = 0x1234#32 ∧ qget(_q'.enable) = 0x7#4 ∧
    qget(_q'.pendingWr.storage) = 0x5#4 :=
  ⟨rfl, rfl, rfl⟩

example :
    let q := MyContainer.toQ sampleContainer
    let _q' := qupd(q with reg.storage := 0x9999#32, rawReg.re := 0#1)
    let _elem2 := qget(q.rawArr).getD (QType.default _) 2
    qget(_q'.reg.storage) = 0x9999#32 ∧ qget(_q'.rawReg.re) = 0#1 ∧
    qget(_elem2.rdData) = 30#64 :=
  ⟨rfl, rfl, rfl⟩

example :
    let r := MyRamOut.toQ geom512x64 ⟨0x55#64⟩
    let _r' := qupd(r with rdData := 0xaa#64)
    qget(r.rdData) = 0x55#64 ∧ qget(_r'.rdData) = 0xaa#64 :=
  ⟨rfl, rfl⟩

/-! ## 6. Negative Error-Reporting Checks (`#guard_msgs`) -/

/--
error: Unknown identifier `NonExistentQType`

Note: It is not possible to treat `NonExistentQType` as an implicitly bound variable here
because the `autoImplicit` option is set to `false`.
-/
#guard_msgs (whitespace := lax) in
quartz_struct! BadUnknownField where
  x : NonExistentQType

/--
error: Application type mismatch: The argument
  TestPulseReg
has type
  Nat → QType
of sort `Type` but is expected to have type
  Type
of sort `Type 1` in the application
  QVec TestPulseReg
-/
#guard_msgs in
quartz_struct! BadUnappliedQVec where
  arr : QVec TestPulseReg 4

/--
error: Unknown identifier `NonExistentGeom`

Note: It is not possible to treat `NonExistentGeom` as an implicitly bound variable here
because the `autoImplicit` option is set to `false`.
-/
#guard_msgs (whitespace := lax) in
quartz_struct! BadBinder (g : NonExistentGeom) where
  x : BitVec 8

/-! ## 7. Kernel `<= std3` Axiom Footprint Verification -/

#assert_std3 LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MboxEndCsrState.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MboxEndCsrState.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MboxEndCsrState.qtype_wf
#assert_std3 LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyPulseReg.qtype_wf
#assert_std3 LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamOut.qtype_wf
#assert_std3 LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyContainer.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyContainer.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.StructElabParamQTypeTest.paramRamStep_wf
#assert_std3 LeanQbeTest.T.Quartz.StructElabParamQTypeTest.ParamSeqMod_wf

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MboxEndCsrState.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MboxEndCsrState.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MboxEndCsrState.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.VexCacheSramsOut.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.VexCacheSramsOut.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.VexCacheSramsOut.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.CacheSramCmdOut.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.CacheSramCmdOut.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.CacheSramCmdOut.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.DotAndCompound.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.DotAndCompound.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.DotAndCompound.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.DocumentedWithDefaults.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.DocumentedWithDefaults.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.DocumentedWithDefaults.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.ExplicitInterpCompat.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.ExplicitInterpCompat.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyPulseReg.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyPulseReg.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyPulseReg.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamWritePort.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamWritePort.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamWritePort.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamOut.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamOut.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamOut.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamIn.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamIn.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyRamIn.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyPolyBox.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyPolyBox.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyWayArray.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyWayArray.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyWayArray.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MultiParamMixed.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MultiParamMixed.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MixedWithBijectiveEnum.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MixedWithBijectiveEnum.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MixedWithBijectiveEnum.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MixedWithNonBijEnum.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MixedWithNonBijEnum.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyContainer.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyContainer.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.MyContainer.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.ParamSeqState.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.ParamSeqState.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.ParamSeqState.qtype_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.mbox_step_pkg_interp,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.mbox_step_pkg_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.read_sram_ways_pkg_interp,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.read_sram_ways_pkg_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.build_mbox_pkg_interp,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.build_mbox_pkg_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.build_alias_pulse_pkg_interp,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.build_alias_pulse_pkg_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.container_step_pkg_interp,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.container_step_pkg_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.paramRamStep_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.ParamSeqMod_step_interp,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.ParamSeqMod_step_wf,
  ``LeanQbeTest.T.Quartz.StructElabParamQTypeTest.ParamSeqMod_wf]

end LeanQbeTest.T.Quartz.StructElabParamQTypeTest

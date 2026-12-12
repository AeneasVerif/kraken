/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

/-!
# Baochip-1x BIO APB SFR Primitives (`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr`)

Quartz architectural models of the APB Special Function Register (SFR) primitives used by
`bio_bdma` (`github.com/baochip/baochip-1x` @ `86d5293`, CERN-OHL-W-2.0):
- APB slave request/response records mirroring `apbif` (`lib/amba_interface_def.sv`, `PAW = 12`,
  `DW = 32`; unused `pstrb`/`pprot`/`apbactive` signals are tied low at every SFR instance in
  silicon) and `apbs_common` (`lib/apb_sfr.sv`).
- `sfrdatrev` (`lib/apb_sfr.sv`): parameterized bit (`REVX`) and word (`REVY`) reversal wire
  permutation.
- `apb_sfrop2` (`lib/apb_sfr.sv`): combinational single-address APB read/write decode.
- `apb_sfr2` (`lib/apb_sfr.sv`): parameterized control/status/flag register primitive with
  asynchronous active-low reset `resetn` (`theregfull` macro from `lib/template.sv`).
  - Full RTL model (`stepApbSfr2FullWord` / `qApbSfr2FullWord`, `2 * DW` FF: `sfrdatarr` +
    `sfrdatasr`) supporting arbitrary `FRMASK` (including `apb_fr`).
  - Silicon-exact `FRMASK = 0` model (`stepApbSfr2Word` / `qApbSfr2Word`, `DW` FF: `sfrdatarr`
    only; plus multi-word `stepApbSfr2Multi` / `qApbSfr2Multi`, `SFRCNT * DW` FF). In fabricated
    `bio_bdma` silicon, every `apb_sfr2` instance has `FRMASK = 0`, so synthesis removed
    `sfrdatasr` everywhere while retaining all `sfrdatarr` flip-flops — including inside `apb_sr`
    and `apb_asr` instances where `SRMASK = 0xffff_ffff`. Theorem
    `qApbSfr2FullWord_frmask_zero_equiv` proves exact behavioral equivalence when `FRMASK = 0`.
- Library wrappers from `lib/apb_sfr.sv`: `apb_cr`, `apb_sr`, `apb_fr`, `apb_ar`.
- BIO-local variants from `bio_bdma.sv` (lines 2267-2463): `apb_acr` (write-pulse action + control),
  `apb_ac2r` (sticky `[3:0]` + self-clearing `[11:4]` + write-pulse `ar`, reading `[3:0]` only),
  and `apb_asr` (read-pulse action + status).

### Clock and Reset Style
Every sequential primitive in this module operates in the single `pclk↑` clock domain with
**asynchronous active-low reset** (`resetn = 0` clears every flip-flop to its `IV` / `0` reset
value, mirroring `` `theregfull(pclk, resetn, ..., IV) `` and the netlist `SDFCN*` /
`MB*SRLSDFCNQD` active-low async-clear cells). Multi-clock composition applies the async-reset
overlay whenever `resetn = 0` regardless of `pclk`.

Strictly RTL definitions, `.Wf` certificates, and foundational primitive lemmas (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

public section

/-! ## 1. APB Interface & SFR Parameter / State / I/O Schemas (`quartz_struct!`) -/

-- APB slave request signals (`apbif.slavein`, `PAW = 12`, `DW = 32`).
-- Unused `pstrb`, `pprot`, `apbactive` are tied to `0` at every SFR instance in silicon.
quartz_struct! ApbSlaveIn where
  psel    : BitVec 1
  paddr   : BitVec 12
  penable : BitVec 1
  pwrite  : BitVec 1
  pwdata  : BitVec 32

-- APB slave response signals (`apbif.slave`, `DW = 32`).
quartz_struct! ApbSlaveOut where
  prdata  : BitVec 32
  pready  : BitVec 1
  pslverr : BitVec 1

/-- Parameter bundle mirroring `apb_sfr2` / `apb_cr` / `apb_sr` / `apb_fr` / `apb_acr` / `apb_asr`.
`addr` is the 12-bit base byte offset `A`; `rmask`, `frmask`, `srmask`, `iv` are truncated to
`dw` bits exactly as in SystemVerilog. -/
structure ApbSfr2Params where
  addr   : Nat  := 0
  dw     : Nat  := 32
  iv     : Nat  := 0
  sfrcnt : Nat  := 1
  rmask  : Nat  := 0xffffffff
  frmask : Nat  := 0
  srmask : Nat  := 0
  revX   : Bool := false
  revY   : Bool := false
  deriving DecidableEq, Repr

-- Combinational input bundle for `apb_sfrop2` (`AW = 12`).
quartz_struct! ApbSfrop2In where
  apbslave : ApbSlaveIn
  sfrlock  : BitVec 1
  sfrpaddr : BitVec 12

-- Combinational output bundle for `apb_sfrop2`.
quartz_struct! ApbSfrop2Out where
  apbrd : BitVec 1
  apbwr : BitVec 1

-- Single-word `apb_sfr2` silicon-exact state (`FRMASK = 0`: `sfrdatarr` only, `dw` FF).
quartz_struct! ApbSfr2WordState (dw : Nat) where
  sfrdatarr : BitVec dw

-- Single-word `apb_sfr2` full RTL state (`sfrdatarr` + `sfrdatasr`, `2 * dw` FF).
quartz_struct! ApbSfr2FullWordState (dw : Nat) where
  sfrdatarr : BitVec dw
  sfrdatasr : BitVec dw

-- Single-word `apb_sfr2` input bundle (`AW = 12`, width `dw`).
quartz_struct! ApbSfr2WordIn (dw : Nat) where
  resetn   : BitVec 1
  apbslave : ApbSlaveIn
  sfrlock  : BitVec 1
  sfrpaddr : BitVec 12
  sfrsr    : BitVec dw
  sfrfr    : BitVec dw

-- Single-word `apb_sfr2` output bundle (`sfrprdata`, `sfrdata`).
quartz_struct! ApbSfr2WordOut (dw : Nat) where
  sfrprdata : BitVec dw
  sfrdata   : BitVec dw

-- Multi-word `apb_sfr2` silicon-exact state (`FRMASK = 0`, `sfrcnt * dw` FF).
-- Index `i` corresponds to byte address `sfrpaddr + 4 * i`, matching `logic [0:SFRCNT-1][DW-1:0]`.
quartz_struct! ApbSfr2MultiState (dw sfrcnt : Nat) where
  sfrdatarr : QVec (BitVec dw) sfrcnt

-- Multi-word `apb_sfr2` input bundle (`AW = 12`, width `dw`, `sfrcnt` words).
quartz_struct! ApbSfr2MultiIn (dw sfrcnt : Nat) where
  resetn   : BitVec 1
  apbslave : ApbSlaveIn
  sfrlock  : BitVec 1
  sfrpaddr : BitVec 12
  sfrsr    : QVec (BitVec dw) sfrcnt
  sfrfr    : QVec (BitVec dw) sfrcnt

-- Multi-word `apb_sfr2` output bundle (`sfrprdata`, `sfrdata`).
quartz_struct! ApbSfr2MultiOut (dw sfrcnt : Nat) where
  sfrprdata : BitVec dw
  sfrdata   : QVec (BitVec dw) sfrcnt

-- Input bundle for `apb_cr` and `apb_acr` (`resetn`, `apbs`, `sfrlock`).
quartz_struct! ApbCrIn where
  resetn  : BitVec 1
  apbs    : ApbSlaveIn
  sfrlock : BitVec 1

-- Output bundle for single-word `apb_cr` (`prdata32`, `cr`).
quartz_struct! ApbCrOut (dw : Nat) where
  prdata32 : BitVec 32
  cr       : BitVec dw

-- Output bundle for multi-word `apb_cr` (`prdata32`, `cr`).
quartz_struct! ApbCrMultiOut (dw sfrcnt : Nat) where
  prdata32 : BitVec 32
  cr       : QVec (BitVec dw) sfrcnt

-- Input bundle for single-word `apb_sr` and `apb_asr`.
quartz_struct! ApbSrIn (dw : Nat) where
  resetn  : BitVec 1
  apbs    : ApbSlaveIn
  sfrlock : BitVec 1
  sr      : BitVec dw

-- Input bundle for multi-word `apb_sr`.
quartz_struct! ApbSrMultiIn (dw sfrcnt : Nat) where
  resetn  : BitVec 1
  apbs    : ApbSlaveIn
  sfrlock : BitVec 1
  sr      : QVec (BitVec dw) sfrcnt

-- Input bundle for single-word `apb_fr`.
quartz_struct! ApbFrIn (dw : Nat) where
  resetn  : BitVec 1
  apbs    : ApbSlaveIn
  sfrlock : BitVec 1
  fr      : BitVec dw

-- State of `apb_ar` (`1` FF: `ar`).
quartz_struct! ApbArState where
  ar : BitVec 1

-- State of BIO-local `apb_acr` (`dw + 1` FF: `sfrdatarr` + `ar`).
quartz_struct! ApbAcrState (dw : Nat) where
  sfrdatarr : BitVec dw
  ar        : BitVec 1

-- Output bundle of BIO-local `apb_acr` (`prdata32`, `cr`, `ar`).
quartz_struct! ApbAcrOut (dw : Nat) where
  prdata32 : BitVec 32
  cr       : BitVec dw
  ar       : BitVec 1

-- Input bundle of BIO-local `apb_ac2r` (`sfr_ctrl`).
quartz_struct! ApbAc2rIn where
  resetn    : BitVec 1
  apbs      : ApbSlaveIn
  sfrlock   : BitVec 1
  selfClear : BitVec 1

-- State of BIO-local `apb_ac2r` (`21` FF: `12` `regularBits` + `8` `selfClearBits` + `1` `ar`).
quartz_struct! ApbAc2rState where
  regularBits   : BitVec 12
  selfClearBits : BitVec 8
  ar            : BitVec 1

-- Output bundle of BIO-local `apb_ac2r` (`prdata32`, `cr`, `ar`).
quartz_struct! ApbAc2rOut where
  prdata32 : BitVec 32
  cr       : BitVec 12
  ar       : BitVec 1

-- State of BIO-local `apb_asr` (`dw + 1` FF: `sfrdatarr` + `ar`).
-- `sfrdatarr` is preserved in fabricated silicon even though `SRMASK = 0xffff_ffff`.
quartz_struct! ApbAsrState (dw : Nat) where
  sfrdatarr : BitVec dw
  ar        : BitVec 1

-- Output bundle of BIO-local `apb_asr` (`prdata32`, `ar`).
quartz_struct! ApbAsrOut where
  prdata32 : BitVec 32
  ar       : BitVec 1

/-- Layout and zero-padding checks for the core APB/SFR schemas. -/
theorem apbSfr_layout_checks :
    ApbSlaveIn.qtype.size = 47 ∧ ApbSlaveIn.qtype.hasNoPadding = true ∧
    ApbSlaveOut.qtype.size = 34 ∧ ApbSlaveOut.qtype.hasNoPadding = true ∧
    ApbSfrop2Out.qtype.size = 2 ∧ ApbSfrop2Out.qtype.hasNoPadding = true ∧
    ApbArState.qtype.size = 1 ∧ ApbArState.qtype.hasNoPadding = true ∧
    ApbAc2rState.qtype.size = 21 ∧ ApbAc2rState.qtype.hasNoPadding = true ∧
    (ApbAcrState.qtype 32).size = 33 ∧ (ApbAcrState.qtype 32).hasNoPadding = true ∧
    (ApbAsrState.qtype 32).size = 33 ∧ (ApbAsrState.qtype 32).hasNoPadding = true ∧
    (ApbSfr2MultiState.qtype 32 6).size = 192 ∧
    (ApbSfr2MultiState.qtype 32 6).hasNoPadding = true := by
  decide

/-! ## 2. Shared APB & `sfrdatrev` Combinators -/

section Helpers
variable {var : QType → Type} {fn : QType → QType → Type}

/-- APB read access strobe (`psel & penable & ~pwrite`, matching `apbs_common`). -/
@[expose, reducible] def qApbRd (apbs : QExpr var fn ApbSlaveIn.qtype) : QExpr var fn .bool :=
  (quartz| ($apbs).psel && ($apbs).penable && !($apbs).pwrite)

/-- APB write access strobe gated by `~sfrlock` (`~sfrlock & psel & penable & pwrite`). -/
@[expose, reducible] def qApbWr (apbs : QExpr var fn ApbSlaveIn.qtype)
    (sfrlock : QExpr var fn .bool) : QExpr var fn .bool :=
  (quartz| !$sfrlock && ($apbs).psel && ($apbs).penable && ($apbs).pwrite)

/-- Standard zero-wait-state, error-free APB slave response (`pready = 1`, `pslverr = 0`). -/
@[expose, reducible] def qApbSlaveOut (prdata : QExpr var fn (.bits 32)) :
    QEExpr var fn ApbSlaveOut.qtype :=
  (quartz| { prdata := $prdata, pready := true, pslverr := false : ApbSlaveOut })

/-- Low `dw` bits of `32`-bit write data (`apbslave.pwdata[dw-1:0]`). -/
@[expose, reducible] def qPwdataLo (dw : Nat) (apbs : QExpr var fn ApbSlaveIn.qtype) :
    QExpr var fn (.bits dw) :=
  .unop (.slice 0 dw) (quartz| ($apbs).pwdata)

/-- Zero-extend `dw`-bit read data to `32` bits (`assign prdata32 = prdata | 32'h0`). -/
@[expose, reducible] def qZext32 {dw : Nat} (x : QExpr var fn (.bits dw)) :
    QExpr var fn (.bits 32) :=
  .unop (.resize false) x

/-- Per-word bit reversal (`REVX = 1` reverses bit order within each `dw`-bit word). -/
@[expose, reducible] def qSfrDatRevWord {dw : Nat} (revX : Bool)
    (w : QExpr var fn (.bits dw)) : QExpr var fn (.bits dw) :=
  if revX then qRevSlice 0 dw w else w

/-- Recursive array builder for `sfrdatrev` (`REVX` bit-reversal and `REVY` word-reversal). -/
@[expose] def qSfrDatRevGo {dw sfrcnt : Nat} (revX revY : Bool)
    (din : QExpr var fn (.array (.bits dw) sfrcnt)) :
    Nat → QExpr var fn (.array (.bits dw) sfrcnt) → QEExpr var fn (.array (.bits dw) sfrcnt)
  | 0, acc => .ret acc
  | k + 1, acc =>
    let idxW := arrayIdxWidth sfrcnt
    let dstIdx : QExpr var fn (.bits idxW) := .const (BitVec.ofNat idxW k)
    let srcNat := if revY then sfrcnt - 1 - k else k
    let srcIdx : QExpr var fn (.bits idxW) := .const (BitVec.ofNat idxW srcNat)
    let word := qSfrDatRevWord revX (quartz| ($din)[$srcIdx])
    (quartz|
      let acc' := $acc[$dstIdx := $word]
      $(qSfrDatRevGo revX revY din k (quartz| acc')))

/-- Parameterized `sfrdatrev` (`lib/apb_sfr.sv` lines 48-72).
When `revX = false` and `revY = false` (all `bio_bdma` instances), reduces to identity. -/
@[expose] def qSfrDatRev {dw sfrcnt : Nat} (revX revY : Bool)
    (din : QExpr var fn (.array (.bits dw) sfrcnt)) : QEExpr var fn (.array (.bits dw) sfrcnt) :=
  if !revX && !revY then .ret din
  else qSfrDatRevGo revX revY din sfrcnt din

/-- Combinational `sfrdatrev` module. -/
@[expose] def qSfrDatRevComb (dw sfrcnt : Nat) (revX revY : Bool) :
    QCombModule (.array (.bits dw) sfrcnt) (.array (.bits dw) sfrcnt) :=
  mkCombE s!"sfrdatrev_dw{dw}_cnt{sfrcnt}" fun din => qSfrDatRev revX revY (.var din)

/-! ## 3. `apb_sfrop2` (`lib/apb_sfr.sv` lines 364-380) -/

/-- Combinational decode of `apb_sfrop2` (`apbrd`, `apbwr` for a single 12-bit address). -/
@[expose] def stepApbSfrop2 (inp : QExpr var fn ApbSfrop2In.qtype) :
    QEExpr var fn ApbSfrop2Out.qtype :=
  (quartz|
    let inp := $inp
    let sel := inp.apbslave.paddr == inp.sfrpaddr
    let rd := $(qApbRd (quartz| inp.apbslave)) && sel
    let wr := $(qApbWr (quartz| inp.apbslave) (quartz| inp.sfrlock)) && sel
    { apbrd := rd, apbwr := wr : ApbSfrop2Out })

/-- Standalone combinational `QCombModule` for `apb_sfrop2` (`AW = 12`). -/
@[expose] def qApbSfrop2 : QCombModule ApbSfrop2In.qtype ApbSfrop2Out.qtype :=
  mkCombE "apb_sfrop2" fun inp => stepApbSfrop2 (.var inp)

/-! ## 4. `apb_sfr2` (`lib/apb_sfr.sv` lines 305-361) -/

/-- Single-word silicon-exact `apb_sfr2` (`FRMASK = 0`: `sfrdatarr` only, `dw` FF).
Updates `sfrdatarr` on `sfrsel && apbwr`, clears to `iv` on `!resetn`, and computes
`sfrprdata = apbrd && sfrsel ? ((sfrdatarr & ~srmask | sfrsr & srmask) & rmask) : 0`. -/
@[expose] def stepApbSfr2Word (dw iv rmask srmask : Nat)
    (st : QExpr var fn (ApbSfr2WordState.qtype dw))
    (inp : QExpr var fn (ApbSfr2WordIn.qtype dw)) :
    QEExpr var fn (.pair (ApbSfr2WordState.qtype dw) (ApbSfr2WordOut.qtype dw)) :=
  (quartz|
    let st := $st; let inp := $inp
    let apbs := inp.apbslave
    let sel := apbs.paddr == inp.sfrpaddr
    let rd := $(qApbRd (quartz| apbs))
    let wr := $(qApbWr (quartz| apbs) (quartz| inp.sfrlock))
    let cur := st.sfrdatarr
    let nxt : .bits dw :=
      if !inp.resetn then $(iv)#dw
      else if sel && wr then $(qPwdataLo dw (quartz| apbs))
      else cur
    let srm : .bits dw := $(srmask)#dw
    let rm  : .bits dw := $(rmask)#dw
    let prdata0 : .bits dw := (cur &&& ~~~srm) ||| (inp.sfrsr &&& srm)
    let prdata  : .bits dw := if rd && sel then prdata0 &&& rm else 0#dw
    ({ sfrdatarr := nxt : ApbSfr2WordState dw },
     { sfrprdata := prdata, sfrdata := cur : ApbSfr2WordOut dw }))

/-- Single-word full-RTL `apb_sfr2` (arbitrary `FRMASK`: `sfrdatarr` + `sfrdatasr`, `2 * dw` FF).
Models `apb_sfr.sv` lines 339-345 verbatim, including W1C flag-register storage `sfrdatasr`. -/
@[expose] def stepApbSfr2FullWord (dw iv rmask frmask srmask : Nat)
    (st : QExpr var fn (ApbSfr2FullWordState.qtype dw))
    (inp : QExpr var fn (ApbSfr2WordIn.qtype dw)) :
    QEExpr var fn (.pair (ApbSfr2FullWordState.qtype dw) (ApbSfr2WordOut.qtype dw)) :=
  (quartz|
    let st := $st; let inp := $inp
    let apbs := inp.apbslave
    let sel := apbs.paddr == inp.sfrpaddr
    let rd := $(qApbRd (quartz| apbs))
    let wr := $(qApbWr (quartz| apbs) (quartz| inp.sfrlock))
    let wdat : .bits dw := $(qPwdataLo dw (quartz| apbs))
    let curRr := st.sfrdatarr
    let curSr := st.sfrdatasr
    let nxtRr : .bits dw :=
      if !inp.resetn then $(iv)#dw
      else if sel && wr then wdat
      else curRr
    let nxtSr : .bits dw :=
      if !inp.resetn then 0#dw
      else if sel && wr then ~~~wdat &&& curSr
      else curSr ||| inp.sfrfr
    let frm : .bits dw := $(frmask)#dw
    let srm : .bits dw := $(srmask)#dw
    let rm  : .bits dw := $(rmask)#dw
    let sdata   : .bits dw := (~~~frm &&& curRr) ||| (frm &&& curSr)
    let prdata0 : .bits dw := (sdata &&& ~~~srm) ||| (inp.sfrsr &&& srm)
    let prdata  : .bits dw := if rd && sel then prdata0 &&& rm else 0#dw
    ({ sfrdatarr := nxtRr, sfrdatasr := nxtSr : ApbSfr2FullWordState dw },
     { sfrprdata := prdata, sfrdata := sdata : ApbSfr2WordOut dw }))

/-- Recursive per-word step for multi-word `apb_sfr2` (`FRMASK = 0`, words `0..k-1`).
Word `i` matches `apbs.paddr == sfrpaddr + (4 * i)#12` and OR-accumulates its `sfrprdatas[i]`. -/
@[expose] def stepApbSfr2MultiGo (dw iv rmask srmask sfrcnt : Nat)
    (resetn : QExpr var fn .bool) (apbs : QExpr var fn ApbSlaveIn.qtype)
    (sfrlock : QExpr var fn .bool) (sfrpaddr : QExpr var fn (.bits 12))
    (sfrsr : QExpr var fn (.array (.bits dw) sfrcnt))
    (curArr : QExpr var fn (.array (.bits dw) sfrcnt)) :
    Nat → QExpr var fn (.array (.bits dw) sfrcnt) → QExpr var fn (.bits dw) →
    QEExpr var fn (.pair (.array (.bits dw) sfrcnt) (.bits dw))
  | 0, nxtArr, prAcc => .ret (quartz| ($nxtArr, $prAcc))
  | k + 1, nxtArr, prAcc =>
    let idxW := arrayIdxWidth sfrcnt
    let idx : QExpr var fn (.bits idxW) := .const (BitVec.ofNat idxW k)
    let off : QExpr var fn (.bits 12) := .const (BitVec.ofNat 12 (4 * k))
    (quartz|
      let sel := ($apbs).paddr == ($sfrpaddr + $off)
      let rd := $(qApbRd apbs)
      let wr := $(qApbWr apbs sfrlock)
      let cur := ($curArr)[$idx]
      let nxt : .bits dw :=
        if !$resetn then $(iv)#dw
        else if sel && wr then $(qPwdataLo dw apbs)
        else cur
      let srm : .bits dw := $(srmask)#dw
      let rm  : .bits dw := $(rmask)#dw
      let pr0 : .bits dw := (cur &&& ~~~srm) ||| ((($sfrsr)[$idx]) &&& srm)
      let prk : .bits dw := if rd && sel then pr0 &&& rm else 0#dw
      let nxtArr' := $nxtArr[$idx := nxt]
      let prAcc' : .bits dw := $prAcc ||| prk
      $(stepApbSfr2MultiGo dw iv rmask srmask sfrcnt resetn apbs sfrlock sfrpaddr sfrsr curArr
          k (quartz| nxtArr') (quartz| prAcc')))

/-- Multi-word silicon-exact `apb_sfr2` (`FRMASK = 0`, `sfrcnt * dw` FF). -/
@[expose] def stepApbSfr2Multi (dw iv rmask srmask sfrcnt : Nat)
    (st : QExpr var fn (ApbSfr2MultiState.qtype dw sfrcnt))
    (inp : QExpr var fn (ApbSfr2MultiIn.qtype dw sfrcnt)) :
    QEExpr var fn (.pair (ApbSfr2MultiState.qtype dw sfrcnt) (ApbSfr2MultiOut.qtype dw sfrcnt)) :=
  (quartz|
    let st := $st; let inp := $inp
    let curArr := st.sfrdatarr
    let (nxtArr, prOut) := $(stepApbSfr2MultiGo dw iv rmask srmask sfrcnt
      (quartz| inp.resetn) (quartz| inp.apbslave) (quartz| inp.sfrlock)
      (quartz| inp.sfrpaddr) (quartz| inp.sfrsr) (quartz| curArr)
      sfrcnt (quartz| curArr) (quartz| 0#dw))
    ({ sfrdatarr := nxtArr : ApbSfr2MultiState dw sfrcnt },
     { sfrprdata := prOut, sfrdata := curArr : ApbSfr2MultiOut dw sfrcnt }))

/-! ## 5. Library Wrappers (`apb_cr`, `apb_sr`, `apb_fr`, `apb_ar`) & BIO Variants
(`apb_acr`, `apb_ac2r`, `apb_asr`) -/

/-- Single-word `apb_cr` step (`lib/apb_sfr.sv` lines 74-124, `dw` FF). -/
@[expose] def stepApbCr (p : ApbSfr2Params)
    (st : QExpr var fn (ApbSfr2WordState.qtype p.dw))
    (inp : QExpr var fn ApbCrIn.qtype) :
    QEExpr var fn (.pair (ApbSfr2WordState.qtype p.dw) (ApbCrOut.qtype p.dw)) :=
  (quartz|
    let st := $st; let inp := $inp
    let sfrIn : ApbSfr2WordIn p.dw := {
      resetn := inp.resetn, apbslave := inp.apbs, sfrlock := inp.sfrlock,
      sfrpaddr := $(p.addr)#12, sfrsr := 0#(p.dw), sfrfr := 0#(p.dw)
    }
    let (sfrSt', sfrOut) := $(stepApbSfr2Word p.dw p.iv p.rmask 0 (quartz| st) (quartz| sfrIn))
    let crOut : .bits p.dw := $(qSfrDatRevWord p.revX (quartz| sfrOut.sfrdata))
    (sfrSt', { prdata32 := $(qZext32 (quartz| sfrOut.sfrprdata)), cr := crOut : ApbCrOut p.dw }))

/-- Multi-word `apb_cr` step (`lib/apb_sfr.sv` lines 74-124, `sfrcnt * dw` FF). -/
@[expose] def stepApbCrMulti (p : ApbSfr2Params)
    (st : QExpr var fn (ApbSfr2MultiState.qtype p.dw p.sfrcnt))
    (inp : QExpr var fn ApbCrIn.qtype) :
    QEExpr var fn (.pair (ApbSfr2MultiState.qtype p.dw p.sfrcnt)
                         (ApbCrMultiOut.qtype p.dw p.sfrcnt)) :=
  (quartz|
    let st := $st; let inp := $inp
    let sfrIn : ApbSfr2MultiIn p.dw p.sfrcnt := {
      resetn := inp.resetn, apbslave := inp.apbs, sfrlock := inp.sfrlock,
      sfrpaddr := $(p.addr)#12,
      sfrsr := default(.array (.bits p.dw) p.sfrcnt),
      sfrfr := default(.array (.bits p.dw) p.sfrcnt)
    }
    let (sfrSt', sfrOut) :=
      $(stepApbSfr2Multi p.dw p.iv p.rmask 0 p.sfrcnt (quartz| st) (quartz| sfrIn))
    let crOut := $(qSfrDatRev p.revX p.revY (quartz| sfrOut.sfrdata))
    (sfrSt', { prdata32 := $(qZext32 (quartz| sfrOut.sfrprdata)),
               cr := crOut : ApbCrMultiOut p.dw p.sfrcnt }))

/-- Single-word `apb_sr` step (`lib/apb_sfr.sv` lines 126-177, `dw` FF).
Retains silicon's `sfrdatarr` flip-flops while reading external `sr` (`SRMASK = p.srmask`). -/
@[expose] def stepApbSr (p : ApbSfr2Params)
    (st : QExpr var fn (ApbSfr2WordState.qtype p.dw))
    (inp : QExpr var fn (ApbSrIn.qtype p.dw)) :
    QEExpr var fn (.pair (ApbSfr2WordState.qtype p.dw) (.bits 32)) :=
  (quartz|
    let st := $st; let inp := $inp
    let sr0 : .bits p.dw := $(qSfrDatRevWord p.revX (quartz| inp.sr))
    let sfrIn : ApbSfr2WordIn p.dw := {
      resetn := inp.resetn, apbslave := inp.apbs, sfrlock := inp.sfrlock,
      sfrpaddr := $(p.addr)#12, sfrsr := sr0, sfrfr := 0#(p.dw)
    }
    let (sfrSt', sfrOut) :=
      $(stepApbSfr2Word p.dw 0 p.rmask p.srmask (quartz| st) (quartz| sfrIn))
    (sfrSt', $(qZext32 (quartz| sfrOut.sfrprdata))))

/-- Multi-word `apb_sr` step (`lib/apb_sfr.sv` lines 126-177, `sfrcnt * dw` FF). -/
@[expose] def stepApbSrMulti (p : ApbSfr2Params)
    (st : QExpr var fn (ApbSfr2MultiState.qtype p.dw p.sfrcnt))
    (inp : QExpr var fn (ApbSrMultiIn.qtype p.dw p.sfrcnt)) :
    QEExpr var fn (.pair (ApbSfr2MultiState.qtype p.dw p.sfrcnt) (.bits 32)) :=
  (quartz|
    let st := $st; let inp := $inp
    let sr0 := $(qSfrDatRev p.revX p.revY (quartz| inp.sr))
    let sfrIn : ApbSfr2MultiIn p.dw p.sfrcnt := {
      resetn := inp.resetn, apbslave := inp.apbs, sfrlock := inp.sfrlock,
      sfrpaddr := $(p.addr)#12, sfrsr := sr0,
      sfrfr := default(.array (.bits p.dw) p.sfrcnt)
    }
    let (sfrSt', sfrOut) :=
      $(stepApbSfr2Multi p.dw 0 p.rmask p.srmask p.sfrcnt (quartz| st) (quartz| sfrIn))
    (sfrSt', $(qZext32 (quartz| sfrOut.sfrprdata))))

/-- Single-word `apb_fr` step (`lib/apb_sfr.sv` lines 180-231, `2 * dw` FF: write-1-to-clear flag
register). Not instantiated in `bio_bdma`, modelled for completeness of `lib/apb_sfr.sv`. -/
@[expose] def stepApbFr (p : ApbSfr2Params)
    (st : QExpr var fn (ApbSfr2FullWordState.qtype p.dw))
    (inp : QExpr var fn (ApbFrIn.qtype p.dw)) :
    QEExpr var fn (.pair (ApbSfr2FullWordState.qtype p.dw) (.bits 32)) :=
  (quartz|
    let st := $st; let inp := $inp
    let fr0 : .bits p.dw := $(qSfrDatRevWord p.revX (quartz| inp.fr))
    let sfrIn : ApbSfr2WordIn p.dw := {
      resetn := inp.resetn, apbslave := inp.apbs, sfrlock := inp.sfrlock,
      sfrpaddr := $(p.addr)#12, sfrsr := 0#(p.dw), sfrfr := fr0
    }
    let (sfrSt', sfrOut) :=
      $(stepApbSfr2FullWord p.dw 0 p.rmask p.frmask 0 (quartz| st) (quartz| sfrIn))
    (sfrSt', $(qZext32 (quartz| sfrOut.sfrprdata))))

/-- `apb_ar` step (`lib/apb_sfr.sv` lines 234-261, `1` FF: fires a 1-cycle pulse on `ar` when
`pwdata == arVal` is written to `addr`). Not instantiated in `bio_bdma`. -/
@[expose] def stepApbAr (addr arVal : Nat)
    (st : QExpr var fn ApbArState.qtype)
    (inp : QExpr var fn ApbCrIn.qtype) :
    QEExpr var fn (.pair ApbArState.qtype .bool) :=
  (quartz|
    let st := $st; let inp := $inp
    let opIn : ApbSfrop2In := {
      apbslave := inp.apbs, sfrlock := inp.sfrlock, sfrpaddr := $(addr)#12
    }
    let op := $(stepApbSfrop2 (quartz| opIn))
    let arNxt := if !inp.resetn then false else op.apbwr && (inp.apbs.pwdata == $(arVal)#32)
    ({ ar := arNxt : ApbArState }, st.ar))

/-- BIO-local `apb_acr` step (`bio_bdma.sv` lines 2267-2325, `dw + 1` FF).
Any APB write to `addr` updates `sfrdatarr` and asserts `ar` on the following `pclk` cycle. -/
@[expose] def stepApbAcr (p : ApbSfr2Params)
    (st : QExpr var fn (ApbAcrState.qtype p.dw))
    (inp : QExpr var fn ApbCrIn.qtype) :
    QEExpr var fn (.pair (ApbAcrState.qtype p.dw) (ApbAcrOut.qtype p.dw)) :=
  (quartz|
    let st := $st; let inp := $inp
    let sfrSt : ApbSfr2WordState p.dw := { sfrdatarr := st.sfrdatarr }
    let sfrIn : ApbSfr2WordIn p.dw := {
      resetn := inp.resetn, apbslave := inp.apbs, sfrlock := inp.sfrlock,
      sfrpaddr := $(p.addr)#12, sfrsr := 0#(p.dw), sfrfr := 0#(p.dw)
    }
    let (sfrSt', sfrOut) :=
      $(stepApbSfr2Word p.dw p.iv p.rmask 0 (quartz| sfrSt) (quartz| sfrIn))
    let opIn : ApbSfrop2In := {
      apbslave := inp.apbs, sfrlock := inp.sfrlock, sfrpaddr := $(p.addr)#12
    }
    let op := $(stepApbSfrop2 (quartz| opIn))
    let arNxt := if !inp.resetn then false else op.apbwr
    ({ sfrdatarr := sfrSt'.sfrdatarr, ar := arNxt : ApbAcrState p.dw },
     { prdata32 := $(qZext32 (quartz| sfrOut.sfrprdata)),
       cr := sfrOut.sfrdata, ar := st.ar : ApbAcrOut p.dw }))

/-- BIO-local `apb_ac2r` step (`bio_bdma.sv` lines 2331-2408, `21` FF: `sfr_ctrl`).
- `regularBits` (`12` FF) latches `pwdata[11:0]` on APB write to `addr`.
- `ar` (`1` FF) pulses for 1 cycle after an APB write to `addr`.
- `selfClearBits` (`8` FF) clears to `0` when `selfClear = 1` (highest priority), else loads
  `regularBits[11:4]` when `ar = 1`, else holds its value.
- `cr = {selfClearBits[7:0], regularBits[3:0]}` (`{clkdiv_restart, restart, en}`).
- `prdata32 = zext32(prdata[3:0])` — **only bits `[3:0]` read back** (bits `[11:4]` read as `0`). -/
@[expose] def stepApbAc2r (addr : Nat) (iv : Nat := 0) (rmask : Nat := 0xfff)
    (st : QExpr var fn ApbAc2rState.qtype)
    (inp : QExpr var fn ApbAc2rIn.qtype) :
    QEExpr var fn (.pair ApbAc2rState.qtype ApbAc2rOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let sfrSt : ApbSfr2WordState 12 := { sfrdatarr := st.regularBits }
    let sfrIn : ApbSfr2WordIn 12 := {
      resetn := inp.resetn, apbslave := inp.apbs, sfrlock := inp.sfrlock,
      sfrpaddr := $(addr)#12, sfrsr := 0#12, sfrfr := 0#12
    }
    let (sfrSt', sfrOut) :=
      $(stepApbSfr2Word 12 iv rmask 0 (quartz| sfrSt) (quartz| sfrIn))
    let opIn : ApbSfrop2In := {
      apbslave := inp.apbs, sfrlock := inp.sfrlock, sfrpaddr := $(addr)#12
    }
    let op := $(stepApbSfrop2 (quartz| opIn))
    let arNxt := if !inp.resetn then false else op.apbwr
    let scNxt : .bits 8 :=
      if !inp.resetn then 0#8
      else if inp.selfClear then 0#8
      else if st.ar then st.regularBits[11:4]
      else st.selfClearBits
    let pr4 : .bits 4 := sfrOut.sfrprdata[3:0]
    let crOut : .bits 12 := st.selfClearBits ++ st.regularBits[3:0]
    ({ regularBits := sfrSt'.sfrdatarr, selfClearBits := scNxt, ar := arNxt : ApbAc2rState },
     { prdata32 := $(qZext32 (quartz| pr4)), cr := crOut, ar := st.ar : ApbAc2rOut }))

/-- BIO-local `apb_asr` step (`bio_bdma.sv` lines 2412-2463, `dw + 1` FF).
Any APB read of `addr` returns `sr` (masked by `rmask`) and asserts `ar` on the following `pclk`
cycle. Retains silicon's `sfrdatarr` flip-flops (`dw` FF, latched on write but never read). -/
@[expose] def stepApbAsr (p : ApbSfr2Params)
    (st : QExpr var fn (ApbAsrState.qtype p.dw))
    (inp : QExpr var fn (ApbSrIn.qtype p.dw)) :
    QEExpr var fn (.pair (ApbAsrState.qtype p.dw) ApbAsrOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let sfrSt : ApbSfr2WordState p.dw := { sfrdatarr := st.sfrdatarr }
    let sfrIn : ApbSfr2WordIn p.dw := {
      resetn := inp.resetn, apbslave := inp.apbs, sfrlock := inp.sfrlock,
      sfrpaddr := $(p.addr)#12, sfrsr := inp.sr, sfrfr := 0#(p.dw)
    }
    let (sfrSt', sfrOut) :=
      $(stepApbSfr2Word p.dw 0 p.rmask p.srmask (quartz| sfrSt) (quartz| sfrIn))
    let opIn : ApbSfrop2In := {
      apbslave := inp.apbs, sfrlock := inp.sfrlock, sfrpaddr := $(p.addr)#12
    }
    let op := $(stepApbSfrop2 (quartz| opIn))
    let arNxt := if !inp.resetn then false else op.apbrd
    ({ sfrdatarr := sfrSt'.sfrdatarr, ar := arNxt : ApbAsrState p.dw },
     { prdata32 := $(qZext32 (quartz| sfrOut.sfrprdata)), ar := st.ar : ApbAsrOut }))

end Helpers

/-! ## 6. Standalone Parameterized `QSeqModule` Definitions -/

/-- Standalone `apb_sfr2` (`FRMASK = 0`, single-word, `dw` FF). -/
@[expose] def qApbSfr2Word (dw iv rmask srmask : Nat) :
    QSeqModule (ApbSfr2WordIn.qtype dw) (ApbSfr2WordState.qtype dw) (ApbSfr2WordOut.qtype dw) :=
  mkSeq s!"apb_sfr2_w{dw}" (quartz|
    fn step_apb_sfr2 (arg : .pair (ApbSfr2WordState.qtype dw) (ApbSfr2WordIn.qtype dw)) :
        .pair (ApbSfr2WordState.qtype dw) (ApbSfr2WordOut.qtype dw) :=
      $(stepApbSfr2Word dw iv rmask srmask (quartz| arg.1) (quartz| arg.2)))

/-- Standalone full-RTL `apb_sfr2` (arbitrary `FRMASK`, single-word, `2 * dw` FF). -/
@[expose] def qApbSfr2FullWord (dw iv rmask frmask srmask : Nat) :
    QSeqModule (ApbSfr2WordIn.qtype dw) (ApbSfr2FullWordState.qtype dw)
      (ApbSfr2WordOut.qtype dw) :=
  mkSeq s!"apb_sfr2_full_w{dw}" (quartz|
    fn step_apb_sfr2_full (arg : .pair (ApbSfr2FullWordState.qtype dw) (ApbSfr2WordIn.qtype dw)) :
        .pair (ApbSfr2FullWordState.qtype dw) (ApbSfr2WordOut.qtype dw) :=
      $(stepApbSfr2FullWord dw iv rmask frmask srmask (quartz| arg.1) (quartz| arg.2)))

/-- Standalone multi-word `apb_sfr2` (`FRMASK = 0`, `sfrcnt * dw` FF). -/
@[expose] def qApbSfr2Multi (dw iv rmask srmask sfrcnt : Nat) :
    QSeqModule (ApbSfr2MultiIn.qtype dw sfrcnt) (ApbSfr2MultiState.qtype dw sfrcnt)
      (ApbSfr2MultiOut.qtype dw sfrcnt) :=
  mkSeq s!"apb_sfr2_w{dw}_c{sfrcnt}" (quartz|
    fn step_apb_sfr2_m (arg : .pair (ApbSfr2MultiState.qtype dw sfrcnt)
                                    (ApbSfr2MultiIn.qtype dw sfrcnt)) :
        .pair (ApbSfr2MultiState.qtype dw sfrcnt) (ApbSfr2MultiOut.qtype dw sfrcnt) :=
      $(stepApbSfr2Multi dw iv rmask srmask sfrcnt (quartz| arg.1) (quartz| arg.2)))

/-- Standalone single-word `apb_cr` (`p.dw` FF). -/
@[expose] def qApbCr (p : ApbSfr2Params) :
    QSeqModule ApbCrIn.qtype (ApbSfr2WordState.qtype p.dw) (ApbCrOut.qtype p.dw) :=
  mkSeq s!"apb_cr_{p.addr}_{p.dw}" (quartz|
    fn step_apb_cr (arg : .pair (ApbSfr2WordState.qtype p.dw) ApbCrIn.qtype) :
        .pair (ApbSfr2WordState.qtype p.dw) (ApbCrOut.qtype p.dw) :=
      $(stepApbCr p (quartz| arg.1) (quartz| arg.2)))

/-- Standalone multi-word `apb_cr` (`p.sfrcnt * p.dw` FF). -/
@[expose] def qApbCrMulti (p : ApbSfr2Params) :
    QSeqModule ApbCrIn.qtype (ApbSfr2MultiState.qtype p.dw p.sfrcnt)
      (ApbCrMultiOut.qtype p.dw p.sfrcnt) :=
  mkSeq s!"apb_cr_{p.addr}_{p.dw}_c{p.sfrcnt}" (quartz|
    fn step_apb_cr_m (arg : .pair (ApbSfr2MultiState.qtype p.dw p.sfrcnt) ApbCrIn.qtype) :
        .pair (ApbSfr2MultiState.qtype p.dw p.sfrcnt) (ApbCrMultiOut.qtype p.dw p.sfrcnt) :=
      $(stepApbCrMulti p (quartz| arg.1) (quartz| arg.2)))

/-- Standalone single-word `apb_sr` (`p.dw` FF). -/
@[expose] def qApbSr (p : ApbSfr2Params) :
    QSeqModule (ApbSrIn.qtype p.dw) (ApbSfr2WordState.qtype p.dw) (.bits 32) :=
  mkSeq s!"apb_sr_{p.addr}_{p.dw}" (quartz|
    fn step_apb_sr (arg : .pair (ApbSfr2WordState.qtype p.dw) (ApbSrIn.qtype p.dw)) :
        .pair (ApbSfr2WordState.qtype p.dw) (.bits 32) :=
      $(stepApbSr p (quartz| arg.1) (quartz| arg.2)))

/-- Standalone multi-word `apb_sr` (`p.sfrcnt * p.dw` FF). -/
@[expose] def qApbSrMulti (p : ApbSfr2Params) :
    QSeqModule (ApbSrMultiIn.qtype p.dw p.sfrcnt) (ApbSfr2MultiState.qtype p.dw p.sfrcnt)
      (.bits 32) :=
  mkSeq s!"apb_sr_{p.addr}_{p.dw}_c{p.sfrcnt}" (quartz|
    fn step_apb_sr_m (arg : .pair (ApbSfr2MultiState.qtype p.dw p.sfrcnt)
                                  (ApbSrMultiIn.qtype p.dw p.sfrcnt)) :
        .pair (ApbSfr2MultiState.qtype p.dw p.sfrcnt) (.bits 32) :=
      $(stepApbSrMulti p (quartz| arg.1) (quartz| arg.2)))

/-- Standalone single-word `apb_fr` (`2 * p.dw` FF). -/
@[expose] def qApbFr (p : ApbSfr2Params) :
    QSeqModule (ApbFrIn.qtype p.dw) (ApbSfr2FullWordState.qtype p.dw) (.bits 32) :=
  mkSeq s!"apb_fr_{p.addr}_{p.dw}" (quartz|
    fn step_apb_fr (arg : .pair (ApbSfr2FullWordState.qtype p.dw) (ApbFrIn.qtype p.dw)) :
        .pair (ApbSfr2FullWordState.qtype p.dw) (.bits 32) :=
      $(stepApbFr p (quartz| arg.1) (quartz| arg.2)))

/-- Standalone `apb_ar` (`1` FF). -/
@[expose] def qApbAr (addr arVal : Nat) :
    QSeqModule ApbCrIn.qtype ApbArState.qtype .bool :=
  mkSeq s!"apb_ar_{addr}" (quartz|
    fn step_apb_ar (arg : .pair ApbArState.qtype ApbCrIn.qtype) :
        .pair ApbArState.qtype .bool :=
      $(stepApbAr addr arVal (quartz| arg.1) (quartz| arg.2)))

/-- Standalone BIO-local `apb_acr` (`p.dw + 1` FF). -/
@[expose] def qApbAcr (p : ApbSfr2Params) :
    QSeqModule ApbCrIn.qtype (ApbAcrState.qtype p.dw) (ApbAcrOut.qtype p.dw) :=
  mkSeq s!"apb_acr_{p.addr}_{p.dw}" (quartz|
    fn step_apb_acr (arg : .pair (ApbAcrState.qtype p.dw) ApbCrIn.qtype) :
        .pair (ApbAcrState.qtype p.dw) (ApbAcrOut.qtype p.dw) :=
      $(stepApbAcr p (quartz| arg.1) (quartz| arg.2)))

/-- Standalone BIO-local `apb_ac2r` (`21` FF). -/
@[expose] def qApbAc2r (addr : Nat) (iv : Nat := 0) (rmask : Nat := 0xfff) :
    QSeqModule ApbAc2rIn.qtype ApbAc2rState.qtype ApbAc2rOut.qtype :=
  mkSeq s!"apb_ac2r_{addr}" (quartz|
    fn step_apb_ac2r (arg : .pair ApbAc2rState.qtype ApbAc2rIn.qtype) :
        .pair ApbAc2rState.qtype ApbAc2rOut.qtype :=
      $(stepApbAc2r addr iv rmask (quartz| arg.1) (quartz| arg.2)))

/-- Standalone BIO-local `apb_asr` (`p.dw + 1` FF). -/
@[expose] def qApbAsr (p : ApbSfr2Params) :
    QSeqModule (ApbSrIn.qtype p.dw) (ApbAsrState.qtype p.dw) ApbAsrOut.qtype :=
  mkSeq s!"apb_asr_{p.addr}_{p.dw}" (quartz|
    fn step_apb_asr (arg : .pair (ApbAsrState.qtype p.dw) (ApbSrIn.qtype p.dw)) :
        .pair (ApbAsrState.qtype p.dw) ApbAsrOut.qtype :=
      $(stepApbAsr p (quartz| arg.1) (quartz| arg.2)))

/-! ## 7. Well-Formedness Proofs for All Primitives (`<= std3`) -/

theorem qApbSfrop2_wf : qApbSfrop2.Wf := by
  intro var1 var2 fn1 fn2
  dsimp only [qApbSfrop2, mkCombE, stepApbSfrop2, qApbRd, qApbWr]
  fast_quartz_wf

theorem qApbSfr2Word_wf (dw iv rmask srmask : Nat) :
    (qApbSfr2Word dw iv rmask srmask).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbSfr2Word, mkSeq, stepApbSfr2Word, qApbRd, qApbWr, qPwdataLo]
  quartz_wf

theorem qApbSfr2FullWord_wf (dw iv rmask frmask srmask : Nat) :
    (qApbSfr2FullWord dw iv rmask frmask srmask).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbSfr2FullWord, mkSeq, stepApbSfr2FullWord, qApbRd, qApbWr, qPwdataLo]
  quartz_wf

theorem qApbAr_wf (addr arVal : Nat) : (qApbAr addr arVal).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbAr, mkSeq, stepApbAr, stepApbSfrop2, qApbRd, qApbWr]
  quartz_wf

theorem qApbAcr_wf (p : ApbSfr2Params) : (qApbAcr p).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbAcr, mkSeq, stepApbAcr, stepApbSfr2Word, stepApbSfrop2,
    qApbRd, qApbWr, qPwdataLo, qZext32]
  quartz_wf

theorem qApbAc2r_wf (addr iv rmask : Nat) : (qApbAc2r addr iv rmask).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbAc2r, mkSeq, stepApbAc2r, stepApbSfr2Word, stepApbSfrop2,
    qApbRd, qApbWr, qPwdataLo, qZext32]
  quartz_wf

theorem qApbAsr_wf (p : ApbSfr2Params) : (qApbAsr p).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbAsr, mkSeq, stepApbAsr, stepApbSfr2Word, stepApbSfrop2,
    qApbRd, qApbWr, qPwdataLo, qZext32]
  quartz_wf

theorem qApbCr_wf_noRev (p : ApbSfr2Params) (hRev : p.revX = false) :
    (qApbCr p).Wf := by
  rcases p with ⟨addr, dw, iv, sfrcnt, rmask, frmask, srmask, revX, revY⟩
  dsimp only at hRev
  subst hRev
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbCr, mkSeq, stepApbCr, stepApbSfr2Word, qSfrDatRevWord,
    qApbRd, qApbWr, qPwdataLo, qZext32, Bool.false_eq_true, ite_false]
  quartz_wf

theorem qApbSr_wf_noRev (p : ApbSfr2Params) (hRev : p.revX = false) :
    (qApbSr p).Wf := by
  rcases p with ⟨addr, dw, iv, sfrcnt, rmask, frmask, srmask, revX, revY⟩
  dsimp only at hRev
  subst hRev
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbSr, mkSeq, stepApbSr, stepApbSfr2Word, qSfrDatRevWord,
    qApbRd, qApbWr, qPwdataLo, qZext32, Bool.false_eq_true, ite_false]
  quartz_wf

theorem qApbFr_wf_noRev (p : ApbSfr2Params) (hRev : p.revX = false) :
    (qApbFr p).Wf := by
  rcases p with ⟨addr, dw, iv, sfrcnt, rmask, frmask, srmask, revX, revY⟩
  dsimp only at hRev
  subst hRev
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbFr, mkSeq, stepApbFr, stepApbSfr2FullWord, qSfrDatRevWord,
    qApbRd, qApbWr, qPwdataLo, qZext32, Bool.false_eq_true, ite_false]
  quartz_wf

/-- Concrete `.Wf` for 6-word `apb_sfr2` (used by `sfr_dmareq_map` and `sfr_dmareq_stat`). -/
theorem qApbSfr2Multi6_wf (iv rmask srmask : Nat) :
    (qApbSfr2Multi 32 iv rmask srmask 6).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbSfr2Multi, mkSeq, stepApbSfr2Multi, stepApbSfr2MultiGo,
    arrayIdxWidth, qApbRd, qApbWr, qPwdataLo]
  quartz_wf

/-- Concrete `.Wf` for 6-word `apb_cr` (`REVX = REVY = false`). -/
theorem qApbCrMulti6_wf (addr iv rmask : Nat) :
    (qApbCrMulti { addr := addr, dw := 32, iv := iv, sfrcnt := 6, rmask := rmask }).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbCrMulti, mkSeq, stepApbCrMulti, stepApbSfr2Multi, stepApbSfr2MultiGo,
    qSfrDatRev, arrayIdxWidth, qApbRd, qApbWr, qPwdataLo, qZext32]
  quartz_wf

/-- Concrete `.Wf` for 6-word `apb_sr` (`REVX = REVY = false`). -/
theorem qApbSrMulti6_wf (addr rmask srmask : Nat) :
    (qApbSrMulti { addr := addr, dw := 32, sfrcnt := 6, rmask := rmask, srmask := srmask }).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qApbSrMulti, mkSeq, stepApbSrMulti, stepApbSfr2Multi, stepApbSfr2MultiGo,
    qSfrDatRev, arrayIdxWidth, qApbRd, qApbWr, qPwdataLo, qZext32]
  quartz_wf

/-! ## 8. Foundational Primitive Theorems (`FRMASK = 0` Equivalence) -/

/-- Exact behavioral equivalence justifying silicon's removal of `sfrdatasr` when `FRMASK = 0`:
for any `dw`, `iv`, `rmask`, `srmask`, state `(rr, sr)`, and input `inp`, `qApbSfr2FullWord` with
`frmask = 0` produces the identical next `sfrdatarr` and identical `(sfrprdata, sfrdata)` outputs
as the silicon-exact `qApbSfr2Word`. -/
theorem qApbSfr2FullWord_frmask_zero_equiv (dw iv rmask srmask : Nat)
    (rr sr : BitVec dw) (inp : (ApbSfr2WordIn.qtype dw).interp) :
    let fullRes := (qApbSfr2FullWord dw iv rmask 0 srmask).stepFn (rr, sr, ()) inp
    let slimRes := (qApbSfr2Word dw iv rmask srmask).stepFn (rr, ()) inp
    fullRes.1.1 = slimRes.1.1 ∧ fullRes.2 = slimRes.2 := by
  dsimp only [QSeqModule.stepFn, qApbSfr2FullWord, qApbSfr2Word, mkSeq,
    stepApbSfr2FullWord, stepApbSfr2Word, qApbRd, qApbWr, qPwdataLo,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  have hnot0 : ~~~(0#dw) = BitVec.allOnes dw := by
    ext i
    simp
  refine ⟨rfl, ?_⟩
  simp only [hnot0, BitVec.allOnes_and, BitVec.zero_and, BitVec.or_zero]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr

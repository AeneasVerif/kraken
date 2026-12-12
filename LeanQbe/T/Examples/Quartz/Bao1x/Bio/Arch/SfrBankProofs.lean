/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Baochip-1x BIO APB SFR Bank Proofs (`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs`)

Kernel-checked (`<= std3`, zero `sorry`) specification and protocol theorems for the `bio_bdma`
APB SFR primitives (`ApbSfr`) and the complete 5-port host-visible SFR bank (`SfrBank`, 2,278 FF):

1. **Primitive functional laws (`ApbSfr`):**
   - Exact closed-form evaluation of `qApbSfrop2`, `qApbSfr2Word`, `qApbSfr2FullWord`, `qApbCr`,
     `qApbSr`, `qApbFr` (write-1-to-clear & sticky set), `qApbAr` (magic-value 1-cycle pulse),
     `qApbAcr` (write-pulse), `qApbAc2r` (sticky `[3:0]` + self-clearing `[11:4]` + 4-bit read),
     and `qApbAsr` (read-pulse).
2. **Exact Quartz-to-pure bridge (`qBioMainSfrBank_stepFn_eq`, `qBioAliasSfrBank_stepFn_eq`,
   `qBioSfrBank_stepFn_eq`):**
   - Compositional denotational characterization of all 3 main register groups, the 4 alias
     pages, and the combined 5-port 2,278-FF bank `qBioSfrBank`.
3. **Checked register-map, read-back, read-only, side-effect, & `sfr_cfginfo` theorems:**
   - `sfr_cfginfo` (`0x004`) always reads as `{16'd4096, 8'd4, 8'd8} = 0x10000408`.
   - Write-then-read readback (masked to register width `DW`) for every readable control register
     (all 24 single-word RW registers + all 6 words of `sfr_dmareq_map` `0x0B0..0x0C4`), plus
     4-bit readback for `sfr_ctrl` (`0x000`) and write-only updates + zero readback for the 10
     `prdata`-omitted `apb_cr` registers (`0x0A0`, `0x0A4`, `0x0E0..0x0FC`).
   - Read-only-ness of every status register (`apb_sr` / `apb_asr`): an APB write to any status
     register leaves every control register, every action pulse, and every subsequent readback
     value completely invariant (while preserving silicon's dead `sfrdatarr` flops).
   - Exact action & FIFO side effects: 1-cycle `push[0..3]` / `pull[0..3]` / `pclkEventSetValid` /
     `pclkEventClrValid` / `doFifoClr` pulses, and `sfr_ctrl` (`apb_ac2r`) 2-cycle self-clear
     load + `ctlActionSyncAck` clear priority.
4. **Address decoding, non-aliasing, alias-page equivalence, & port isolation:**
   - Unmapped (and `prdata`-omitted) reads return `0#32`, `pready = 1`, `pslverr = 0`; unmapped
     writes modify zero storage registers and assert zero action pulses; distinct control
     registers do not alias.
   - Per-core alias pages `pages[p]` (`p ∈ Fin 4`) alias `flevel` (`0x00C`), `rxf[p]`
     (`0x020 + 4*p`), and `event_status` (`0x040`) exactly and reject all other addresses
     (including other cores' FIFO addresses).
5. **APB setup+access protocol-level theorems (over `QSeqModule.stateAt` / `outAt`):**
   - Starting after any arbitrary prior bus activity over cycles `0 .. k-1`, a 2-cycle APB
     setup+access write/read pair has the exact specified effect regardless of prior bus history.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. APB Bus Transaction Constructors & Core Pure Primitives -/

/-- APB idle bus cycle (`psel = 0, penable = 0`). -/
@[expose] def apbIdleRec : ApbSlaveIn :=
  { psel := 0#1, paddr := 0#12, penable := 0#1, pwrite := 0#1, pwdata := 0#32 }

/-- APB setup-phase cycle (`psel = 1, penable = 0`). -/
@[expose] def apbSetupRec (addr : BitVec 12) (write : Bool) (wdata : BitVec 32) : ApbSlaveIn :=
  { psel := 1#1, paddr := addr, penable := 0#1, pwrite := BitVec.ofBool write, pwdata := wdata }

/-- APB access-phase cycle (`psel = 1, penable = 1`). -/
@[expose] def apbAccessRec (addr : BitVec 12) (write : Bool) (wdata : BitVec 32) : ApbSlaveIn :=
  { psel := 1#1, paddr := addr, penable := 1#1, pwrite := BitVec.ofBool write, pwdata := wdata }

/-- APB write setup-phase cycle (`psel = 1, penable = 0, pwrite = 1`). -/
abbrev apbWriteSetupRec (addr : BitVec 12) (wdata : BitVec 32) : ApbSlaveIn :=
  apbSetupRec addr true wdata

/-- APB write access-phase cycle (`psel = 1, penable = 1, pwrite = 1`). -/
abbrev apbWriteAccessRec (addr : BitVec 12) (wdata : BitVec 32) : ApbSlaveIn :=
  apbAccessRec addr true wdata

/-- APB read setup-phase cycle (`psel = 1, penable = 0, pwrite = 0`). -/
abbrev apbReadSetupRec (addr : BitVec 12) : ApbSlaveIn :=
  apbSetupRec addr false 0#32

/-- APB read access-phase cycle (`psel = 1, penable = 1, pwrite = 0`). -/
abbrev apbReadAccessRec (addr : BitVec 12) : ApbSlaveIn :=
  apbAccessRec addr false 0#32

/-- Pure Boolean APB read strobe matching `qApbRd`. -/
@[expose] def isApbRd (a : ApbSlaveIn) : Bool :=
  a.psel == 1#1 && a.penable == 1#1 && a.pwrite == 0#1

/-- Pure Boolean APB write strobe matching `qApbWr` with `sfrlock`. -/
@[expose] def isApbWr (a : ApbSlaveIn) (sfrlock : BitVec 1) : Bool :=
  sfrlock == 0#1 && a.psel == 1#1 && a.penable == 1#1 && a.pwrite == 1#1

/-- Pure single-word register update (`IV = 0`, async active-low `resetn`). -/
@[expose] def updReg {w : Nat} (resetn : BitVec 1) (wr : Bool)
    (paddr addr : BitVec 12) (pwdata : BitVec 32) (cur : BitVec w) : BitVec w :=
  if resetn == 0#1 then 0#w
  else if (paddr == addr) && wr then pwdata.extractLsb' 0 w
  else cur

/-- Pure single-word zero-extended APB read contribution (`RMASK = 0xffffffff`). -/
@[expose] def rdReg {w : Nat} (rd : Bool) (paddr addr : BitVec 12) (v : BitVec w) : BitVec 32 :=
  if rd && (paddr == addr) then v.setWidth 32 else 0#32

/-- Pure `apb_acr` state update (`IV = 0`). -/
@[expose] def updAcr {w : Nat} (resetn : BitVec 1) (wr : Bool)
    (paddr addr : BitVec 12) (pwdata : BitVec 32) (cur : ApbAcrState w) : ApbAcrState w :=
  { sfrdatarr := updReg resetn wr paddr addr pwdata cur.sfrdatarr,
    ar := if resetn == 0#1 then 0#1 else BitVec.ofBool (wr && (paddr == addr)) }

/-- Pure `apb_asr` state update (`IV = 0`, preserving silicon's `sfrdatarr`). -/
@[expose] def updAsr {w : Nat} (resetn : BitVec 1) (rd wr : Bool)
    (paddr addr : BitVec 12) (pwdata : BitVec 32) (cur : ApbAsrState w) : ApbAsrState w :=
  { sfrdatarr := updReg resetn wr paddr addr pwdata cur.sfrdatarr,
    ar := if resetn == 0#1 then 0#1 else BitVec.ofBool (rd && (paddr == addr)) }

/-- Pure `apb_ac2r` (`sfr_ctrl`) state update (`IV = 0`). -/
@[expose] def updAc2r (resetn : BitVec 1) (wr : Bool)
    (paddr addr : BitVec 12) (pwdata : BitVec 32) (selfClear : BitVec 1)
    (cur : ApbAc2rState) : ApbAc2rState :=
  { regularBits := updReg resetn wr paddr addr pwdata cur.regularBits,
    selfClearBits :=
      if resetn == 0#1 then 0#8
      else if selfClear == 1#1 then 0#8
      else if cur.ar == 1#1 then cur.regularBits.extractLsb' 4 8
      else cur.selfClearBits,
    ar := if resetn == 0#1 then 0#1 else BitVec.ofBool (wr && (paddr == addr)) }

private theorem bv1_and_eq_one_bool (a b : BitVec 1) :
    ((a &&& b) == 1#1) = ((a == 1#1) && (b == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> rfl

private theorem bv1_and_ne_zero_bool (a b : BitVec 1) :
    ((a &&& b) != 0#1) = ((a == 1#1) && (b == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> rfl

private theorem testBit_ffffffff (i : Nat) (hi : i < 32) :
    Nat.testBit 0xffffffff i = true := by
  revert i; decide

private theorem bv_ofNat_ffffffff_eq_allOnes (dw : Nat) (h : dw ≤ 32) :
    BitVec.ofNat dw 0xffffffff = BitVec.allOnes dw := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  exact testBit_ffffffff i (Nat.lt_of_lt_of_le hi h)

private theorem bv_and_allOnes_ofNat (dw : Nat) (h : dw ≤ 32) (x : BitVec dw) :
    x &&& BitVec.ofNat dw 0xffffffff = x := by
  rw [bv_ofNat_ffffffff_eq_allOnes dw h, BitVec.and_allOnes]

private theorem bv_not_allOnes_ofNat (dw : Nat) (h : dw ≤ 32) :
    ~~~(BitVec.ofNat dw 0xffffffff) = 0#dw := by
  rw [bv_ofNat_ffffffff_eq_allOnes dw h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [hi]

private theorem bv_not_zero (dw : Nat) : ~~~(BitVec.ofNat dw 0) = BitVec.allOnes dw := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [hi]

private theorem bv1_and_rd (psel penable pwrite : BitVec 1) (sel : Bool) :
    (psel &&& (penable &&& BitVec.ofBool (pwrite == 0#1))) &&& BitVec.ofBool sel =
    BitVec.ofBool (((psel == 1#1 && penable == 1#1) && pwrite == 0#1) && sel) := by
  rcases bv1_cases psel with rfl | rfl <;>
  rcases bv1_cases penable with rfl | rfl <;>
  rcases bv1_cases pwrite with rfl | rfl <;>
  cases sel <;> rfl

private theorem bv1_and_wr (sfrlock psel penable pwrite : BitVec 1) (sel : Bool) :
    BitVec.ofBool (sfrlock == 0#1) &&& (psel &&& (penable &&& pwrite)) &&& BitVec.ofBool sel =
    BitVec.ofBool
      ((((sfrlock == 0#1 && psel == 1#1) && penable == 1#1) && pwrite == 1#1) && sel) := by
  rcases bv1_cases sfrlock with rfl | rfl <;>
  rcases bv1_cases psel with rfl | rfl <;>
  rcases bv1_cases penable with rfl | rfl <;>
  rcases bv1_cases pwrite with rfl | rfl <;>
  cases sel <;> rfl

private theorem bv1_and_ofBool_eq (a b : Bool) :
    BitVec.ofBool a &&& BitVec.ofBool b = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

private theorem bv_zext_ite {dw : Nat} (c : Bool) (v : BitVec dw) :
    (if c = true then v else 0#dw).setWidth 32 = if c = true then v.setWidth 32 else 0#32 := by
  cases c <;> simp

private theorem bv_extract4_zext_ite (c : Bool) (v : BitVec 12) :
    ((if c = true then v else 0#12).extractLsb' 0 4).setWidth 32 =
    if c = true then (v.extractLsb' 0 4).setWidth 32 else 0#32 := by
  cases c <;> simp

private theorem bv_and_fff (x : BitVec 12) : x &&& BitVec.ofNat 12 0xfff = x := by
  have h : BitVec.ofNat 12 0xfff = BitVec.allOnes 12 := by decide
  rw [h, BitVec.and_allOnes]

private theorem bv2_toNat_0 : (0#2).toNat = 0 := rfl
private theorem bv2_toNat_1 : (1#2).toNat = 1 := rfl
private theorem bv2_toNat_2 : (2#2).toNat = 2 := rfl
private theorem bv2_toNat_3 : (3#2).toNat = 3 := rfl
private theorem bv3_toNat_0 : (0#3).toNat = 0 := rfl
private theorem bv3_toNat_1 : (1#3).toNat = 1 := rfl
private theorem bv3_toNat_2 : (2#3).toNat = 2 := rfl
private theorem bv3_toNat_3 : (3#3).toNat = 3 := rfl
private theorem bv3_toNat_4 : (4#3).toNat = 4 := rfl
private theorem bv3_toNat_5 : (5#3).toNat = 5 := rfl

private theorem bv_ofNat12_add (a b : Nat) :
    BitVec.ofNat 12 a + BitVec.ofNat 12 b = BitVec.ofNat 12 (a + b) :=
  (BitVec.ofNat_add a b).symm

/-! ## 2. Closed-Form Evaluation & Functional Theorems for `ApbSfr` Primitives -/

/-- Exact closed-form evaluation of `qApbSfrop2`. -/
theorem qApbSfrop2_eval (apbs : ApbSlaveIn) (sfrlock : BitVec 1) (sfrpaddr : BitVec 12) :
    ApbSfrop2Out.ofQ
      (qApbSfrop2.eval (ApbSfrop2In.toQ
        { apbslave := apbs, sfrlock := sfrlock, sfrpaddr := sfrpaddr })) =
    { apbrd := BitVec.ofBool (isApbRd apbs && (apbs.paddr == sfrpaddr)),
      apbwr := BitVec.ofBool (isApbWr apbs sfrlock && (apbs.paddr == sfrpaddr)) } := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [QCombModule.eval, qApbSfrop2, mkCombE, stepApbSfrop2, qApbRd, qApbWr,
    ApbSfrop2In.toQ, ApbSfrop2Out.ofQ, ApbSlaveIn.toQ, ApbSfrop2Out.qtype, ApbSfrop2In.qtype,
    ApbSlaveIn.qtype, isApbRd, isApbWr, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rw [bv1_and_rd, bv1_and_wr]

private theorem stepApbSfrop2_var (apbs : ApbSlaveIn) (sfrlock : BitVec 1) (sfrpaddr : BitVec 12) :
    (stepApbSfrop2 (var := QType.interp) (fn := QType.interpFn)
      (.var (ApbSfrop2In.toQ
        { apbslave := apbs, sfrlock := sfrlock, sfrpaddr := sfrpaddr }))).interp =
    (BitVec.ofBool (isApbRd apbs && (apbs.paddr == sfrpaddr)),
     BitVec.ofBool (isApbWr apbs sfrlock && (apbs.paddr == sfrpaddr)), ()) := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbSfrop2, qApbRd, qApbWr, ApbSfrop2In.toQ, ApbSlaveIn.toQ,
    ApbSfrop2Out.qtype, ApbSfrop2In.qtype, ApbSlaveIn.qtype, isApbRd, isApbWr,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  rw [bv1_and_rd, bv1_and_wr]; rfl

private theorem stepApbSfr2Word_cr_var (dw : Nat) (hdw : dw ≤ 32) (st : BitVec dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1)
    (sfrpaddr : BitVec 12) (sfrsr sfrfr : BitVec dw) :
    (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn) dw 0 0xffffffff 0
      (.var (st, ()))
      (.var (resetn, ApbSlaveIn.toQ apbs, sfrlock, sfrpaddr, sfrsr, sfrfr, ()))).interp =
    ((updReg resetn (isApbWr apbs sfrlock) apbs.paddr sfrpaddr apbs.pwdata st, ()),
     (if isApbRd apbs && (apbs.paddr == sfrpaddr) then st else 0#dw, st, ())) := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbSfr2Word, qApbRd, qApbWr, qPwdataLo, ApbSlaveIn.toQ,
    ApbSfr2WordState.qtype, ApbSfr2WordIn.qtype, ApbSfr2WordOut.qtype, ApbSlaveIn.qtype,
    updReg, isApbRd, isApbWr, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QType.interp]
  simp only [bv1_and_ne_zero_bool, bv1_and_eq_one_bool, bv1_ofBool_ne_zero, bv1_ofBool_eq_one,
    bv_not_zero, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero,
    bv_and_allOnes_ofNat dw hdw, Bool.and_assoc]; rfl

private theorem stepApbSfr2Word_sr_var (dw : Nat) (hdw : dw ≤ 32) (st : BitVec dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1)
    (sfrpaddr : BitVec 12) (sfrsr sfrfr : BitVec dw) :
    (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn) dw 0 0xffffffff 0xffffffff
      (.var (st, ()))
      (.var (resetn, ApbSlaveIn.toQ apbs, sfrlock, sfrpaddr, sfrsr, sfrfr, ()))).interp =
    ((updReg resetn (isApbWr apbs sfrlock) apbs.paddr sfrpaddr apbs.pwdata st, ()),
     (if isApbRd apbs && (apbs.paddr == sfrpaddr) then sfrsr else 0#dw, st, ())) := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbSfr2Word, qApbRd, qApbWr, qPwdataLo, ApbSlaveIn.toQ,
    ApbSfr2WordState.qtype, ApbSfr2WordIn.qtype, ApbSfr2WordOut.qtype, ApbSlaveIn.qtype,
    updReg, isApbRd, isApbWr, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QType.interp]
  simp only [bv1_and_ne_zero_bool, bv1_and_eq_one_bool, bv1_ofBool_ne_zero, bv1_ofBool_eq_one,
    bv_not_allOnes_ofNat dw hdw, BitVec.and_zero, BitVec.zero_or,
    bv_and_allOnes_ofNat dw hdw, Bool.and_assoc]; rfl

private theorem stepApbCr_var_gen (addr dw iv : Nat) (hdw : dw ≤ 32) (st : BitVec dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) :
    (stepApbCr (var := QType.interp) (fn := QType.interpFn) { addr := addr, dw := dw, iv := iv }
      (.var (st, ())) (.var (resetn, ApbSlaveIn.toQ apbs, sfrlock, ()))).interp =
    ((if resetn == 0#1 then BitVec.ofNat dw iv
      else if (apbs.paddr == BitVec.ofNat 12 addr) && isApbWr apbs sfrlock
           then apbs.pwdata.extractLsb' 0 dw else st, ()),
     (rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) st, st, ())) := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbCr, stepApbSfr2Word, qSfrDatRevWord, qApbRd, qApbWr, qPwdataLo, qZext32,
    ApbSlaveIn.toQ, ApbSfr2WordState.qtype, ApbSfr2WordIn.qtype, ApbSfr2WordOut.qtype,
    ApbCrIn.qtype, ApbCrOut.qtype, ApbSlaveIn.qtype, rdReg, isApbRd, isApbWr,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp,
    Bool.false_eq_true, ite_false]
  simp only [bv1_and_ne_zero_bool, bv1_and_eq_one_bool, bv1_ofBool_ne_zero, bv1_ofBool_eq_one,
    bv_not_zero, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero,
    bv_and_allOnes_ofNat dw hdw, bv_zext_ite, Bool.and_assoc]; rfl

/-- Exact closed-form evaluation of `qApbCr` (`REVX = false`, `RMASK = 0xffffffff`, `dw ≤ 32`). -/
theorem qApbCr_step_eval (addr dw iv : Nat) (hdw : dw ≤ 32) (st : BitVec dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) :
    let p : ApbSfr2Params := { addr := addr, dw := dw, iv := iv }
    let res := (qApbCr p).stepFn (st, ())
      (ApbCrIn.toQ { resetn := resetn, apbs := apbs, sfrlock := sfrlock })
    let sel := apbs.paddr == BitVec.ofNat 12 addr
    let nxt := if resetn == 0#1 then BitVec.ofNat dw iv
               else if sel && isApbWr apbs sfrlock then apbs.pwdata.extractLsb' 0 dw
               else st
    let pr := rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) st
    res = ((nxt, ()), (pr, st, ())) := by
  exact stepApbCr_var_gen addr dw iv hdw st resetn apbs sfrlock

/-- Control register write-then-read lemma for `qApbCr` (`RMASK = 0xffffffff`, `dw ≤ 32`). -/
theorem qApbCr_write_then_read (addr dw iv : Nat) (hdw : dw ≤ 32)
    (st : BitVec dw) (wdata : BitVec 32) :
    let p : ApbSfr2Params := { addr := addr, dw := dw, iv := iv }
    let wrIn := ApbCrIn.toQ
      { resetn := 1#1, apbs := apbWriteAccessRec (BitVec.ofNat 12 addr) wdata, sfrlock := 0#1 }
    let rdIn := ApbCrIn.toQ
      { resetn := 1#1, apbs := apbReadAccessRec (BitVec.ofNat 12 addr), sfrlock := 0#1 }
    let st1 := ((qApbCr p).stepFn (st, ()) wrIn).1
    let rdOut := ApbCrOut.ofQ dw ((qApbCr p).stepFn st1 rdIn).2
    rdOut.prdata32 = (wdata.extractLsb' 0 dw).setWidth 32 ∧
    rdOut.cr = wdata.extractLsb' 0 dw := by
  intro p wrIn rdIn st1 rdOut
  have h1 := qApbCr_step_eval addr dw iv hdw st 1#1
    (apbWriteAccessRec (BitVec.ofNat 12 addr) wdata) 0#1
  have hst1 : st1 = (wdata.extractLsb' 0 dw, ()) := by
    change ((qApbCr p).stepFn (st, ()) wrIn).1 = _
    rw [show wrIn = _ from rfl, h1]
    simp [apbWriteAccessRec, apbAccessRec, isApbWr]
    rfl
  have h2 := qApbCr_step_eval addr dw iv hdw (wdata.extractLsb' 0 dw) 1#1
    (apbReadAccessRec (BitVec.ofNat 12 addr)) 0#1
  dsimp only [rdOut]
  rw [hst1, show rdIn = _ from rfl, h2]
  simp [apbReadAccessRec, apbAccessRec, ApbCrOut.ofQ, rdReg, isApbRd]

private theorem stepApbSr_var_gen (addr dw : Nat) (hdw : dw ≤ 32) (st : BitVec dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) (sr : BitVec dw) :
    (stepApbSr (var := QType.interp) (fn := QType.interpFn)
      { addr := addr, dw := dw, srmask := 0xffffffff }
      (.var (st, ())) (.var (resetn, ApbSlaveIn.toQ apbs, sfrlock, sr, ()))).interp =
    ((updReg resetn (isApbWr apbs sfrlock) apbs.paddr (BitVec.ofNat 12 addr) apbs.pwdata st, ()),
     rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) sr) := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbSr, stepApbSfr2Word, qSfrDatRevWord, qApbRd, qApbWr, qPwdataLo, qZext32,
    ApbSlaveIn.toQ, ApbSfr2WordState.qtype, ApbSfr2WordIn.qtype, ApbSfr2WordOut.qtype,
    ApbSrIn.qtype, ApbSlaveIn.qtype, updReg, rdReg, isApbRd, isApbWr,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp,
    Bool.false_eq_true, ite_false]
  simp only [bv1_and_ne_zero_bool, bv1_and_eq_one_bool, bv1_ofBool_ne_zero, bv1_ofBool_eq_one,
    bv_not_allOnes_ofNat dw hdw, BitVec.and_zero, BitVec.zero_or,
    bv_and_allOnes_ofNat dw hdw, bv_zext_ite, Bool.and_assoc]; rfl

/-- Exact closed-form evaluation of `qApbSr` (`REVX = false`, `RMASK = SRMASK = 0xffffffff`,
`dw ≤ 32`). -/
theorem qApbSr_step_eval (addr dw : Nat) (hdw : dw ≤ 32) (st : BitVec dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) (sr : BitVec dw) :
    let p : ApbSfr2Params := { addr := addr, dw := dw, srmask := 0xffffffff }
    let res := (qApbSr p).stepFn (st, ())
      (ApbSrIn.toQ dw { resetn := resetn, apbs := apbs, sfrlock := sfrlock, sr := sr })
    let nxt := updReg resetn (isApbWr apbs sfrlock) apbs.paddr (BitVec.ofNat 12 addr) apbs.pwdata st
    let pr := rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) sr
    res = ((nxt, ()), pr) := by
  exact stepApbSr_var_gen addr dw hdw st resetn apbs sfrlock sr

/-- Status register read-only-ness for `qApbSr`: an APB write to `addr` does not change the
value returned by a subsequent read (which always reflects `sr`). -/
theorem qApbSr_write_does_not_affect_read (addr dw : Nat) (hdw : dw ≤ 32)
    (st : BitVec dw) (wdata : BitVec 32) (sr1 sr2 : BitVec dw) :
    let p : ApbSfr2Params := { addr := addr, dw := dw, srmask := 0xffffffff }
    let wrIn := ApbSrIn.toQ dw
      { resetn := 1#1, apbs := apbWriteAccessRec (BitVec.ofNat 12 addr) wdata,
        sfrlock := 0#1, sr := sr1 }
    let rdIn := ApbSrIn.toQ dw
      { resetn := 1#1, apbs := apbReadAccessRec (BitVec.ofNat 12 addr),
        sfrlock := 0#1, sr := sr2 }
    let st1 := ((qApbSr p).stepFn (st, ()) wrIn).1
    ((qApbSr p).stepFn st1 rdIn).2 = sr2.setWidth 32 := by
  intro p wrIn rdIn st1
  have h1 := qApbSr_step_eval addr dw hdw st 1#1
    (apbWriteAccessRec (BitVec.ofNat 12 addr) wdata) 0#1 sr1
  have hst1 : st1 = (wdata.extractLsb' 0 dw, ()) := by
    change ((qApbSr p).stepFn (st, ()) wrIn).1 = _
    rw [show wrIn = _ from rfl, h1]
    simp [apbWriteAccessRec, apbAccessRec, updReg, isApbWr]
    rfl
  have h2 := qApbSr_step_eval addr dw hdw (wdata.extractLsb' 0 dw) 1#1
    (apbReadAccessRec (BitVec.ofNat 12 addr)) 0#1 sr2
  rw [hst1, show rdIn = _ from rfl, h2]
  simp [apbReadAccessRec, apbAccessRec, rdReg, isApbRd]

/-- Flag register (`qApbFr`, `FRMASK = RMASK = 0xffffffff`, `dw ≤ 32`) write-1-to-clear and sticky
flag semantics. -/
theorem qApbFr_step_eval (addr dw : Nat) (hdw : dw ≤ 32) (rr sr : BitVec dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) (fr : BitVec dw) :
    let p : ApbSfr2Params := { addr := addr, dw := dw, frmask := 0xffffffff }
    let res := (qApbFr p).stepFn (rr, sr, ())
      (ApbFrIn.toQ dw { resetn := resetn, apbs := apbs, sfrlock := sfrlock, fr := fr })
    let sel := apbs.paddr == BitVec.ofNat 12 addr
    let wr := isApbWr apbs sfrlock
    let nxtSr := if resetn == 0#1 then 0#dw
                 else if sel && wr then ~~~(apbs.pwdata.extractLsb' 0 dw) &&& sr
                 else sr ||| fr
    let pr := rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) sr
    res.1.2.1 = nxtSr ∧ res.2 = pr := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [QSeqModule.stepFn, qApbFr, mkSeq, stepApbFr, stepApbSfr2FullWord, qSfrDatRevWord,
    qApbRd, qApbWr, qPwdataLo, qZext32, ApbFrIn.toQ, ApbSlaveIn.toQ,
    ApbSfr2FullWordState.qtype, ApbSfr2WordIn.qtype, ApbSfr2WordOut.qtype, ApbFrIn.qtype,
    ApbSlaveIn.qtype, rdReg, isApbRd, isApbWr,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QType.interp, Bool.false_eq_true, ite_false]
  simp only [bv1_and_ne_zero_bool, bv1_and_eq_one_bool, bv1_ofBool_ne_zero, bv1_ofBool_eq_one,
    bv_not_allOnes_ofNat dw hdw, bv_not_zero, BitVec.zero_and, BitVec.and_zero, BitVec.zero_or,
    BitVec.or_zero, BitVec.and_allOnes, bv_and_allOnes_ofNat dw hdw, bv_zext_ite, Bool.and_assoc]
  have hsr : BitVec.ofNat dw 0xffffffff &&& sr = sr := by
    rw [bv_ofNat_ffffffff_eq_allOnes dw hdw, BitVec.allOnes_and]
  rw [hsr]
  exact ⟨rfl, rfl⟩

/-- Action register (`qApbAr`) semantics: writing the exact magic value `arVal` to `addr` asserts
`ar` for one cycle; any other cycle clears `ar`. -/
theorem qApbAr_step_eval (addr arVal : Nat) (ar : BitVec 1)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) :
    let res := (qApbAr addr arVal).stepFn (ar, ())
      (ApbCrIn.toQ { resetn := resetn, apbs := apbs, sfrlock := sfrlock })
    let fire := isApbWr apbs sfrlock && (apbs.paddr == BitVec.ofNat 12 addr) &&
                (apbs.pwdata == BitVec.ofNat 32 arVal)
    res = ((if resetn == 0#1 then 0#1 else BitVec.ofBool fire, ()), ar) := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [QSeqModule.stepFn, qApbAr, mkSeq, stepApbAr, stepApbSfrop2, qApbRd, qApbWr,
    ApbCrIn.toQ, ApbSlaveIn.toQ, ApbArState.qtype, ApbSfrop2In.qtype, ApbSfrop2Out.qtype,
    ApbCrIn.qtype, ApbSlaveIn.qtype, isApbWr, QFns.interp, QEExpr.interp, QExpr.interp,
    QExpr.bfalse, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt,
    QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp only [bv1_ofBool_ne_zero, bv1_and_wr, bv1_and_ofBool_eq]; rfl

private theorem stepApbAcr_var_gen (addr dw : Nat) (hdw : dw ≤ 32) (st : ApbAcrState dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) :
    (stepApbAcr (var := QType.interp) (fn := QType.interpFn) { addr := addr, dw := dw }
      (.var (ApbAcrState.toQ dw st))
      (.var (resetn, ApbSlaveIn.toQ apbs, sfrlock, ()))).interp =
    (ApbAcrState.toQ dw
      (updAcr resetn (isApbWr apbs sfrlock) apbs.paddr (BitVec.ofNat 12 addr) apbs.pwdata st),
     (rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) st.sfrdatarr,
      st.sfrdatarr, st.ar, ())) := by
  rcases st with ⟨cur, ar⟩
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbAcr, stepApbSfr2Word, stepApbSfrop2, qApbRd, qApbWr, qPwdataLo, qZext32,
    ApbAcrState.toQ, ApbSlaveIn.toQ, ApbAcrState.qtype, ApbAcrOut.qtype, ApbSfr2WordState.qtype,
    ApbSfr2WordIn.qtype, ApbSfr2WordOut.qtype, ApbSfrop2In.qtype, ApbSfrop2Out.qtype,
    ApbCrIn.qtype, ApbSlaveIn.qtype, updAcr, updReg, rdReg, isApbRd, isApbWr,
    QEExpr.interp, QExpr.interp, QExpr.bfalse, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp only [bv1_and_ne_zero_bool, bv1_and_eq_one_bool, bv1_ofBool_ne_zero, bv1_ofBool_eq_one,
    bv_not_zero, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero,
    bv_and_allOnes_ofNat dw hdw, bv_zext_ite, bv1_and_wr, Bool.and_assoc]; rfl

/-- Exact closed-form evaluation of BIO-local `qApbAcr` (`RMASK = 0xffffffff`, `dw ≤ 32`). -/
theorem qApbAcr_step_eval (addr dw : Nat) (hdw : dw ≤ 32) (st : ApbAcrState dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) :
    let p : ApbSfr2Params := { addr := addr, dw := dw }
    let res := (qApbAcr p).stepFn (ApbAcrState.toQ dw st)
      (ApbCrIn.toQ { resetn := resetn, apbs := apbs, sfrlock := sfrlock })
    let st' := updAcr resetn (isApbWr apbs sfrlock) apbs.paddr (BitVec.ofNat 12 addr)
                 apbs.pwdata st
    let pr := rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) st.sfrdatarr
    res = (ApbAcrState.toQ dw st', (pr, st.sfrdatarr, st.ar, ())) := by
  exact stepApbAcr_var_gen addr dw hdw st resetn apbs sfrlock

private theorem stepApbAsr_var_gen (addr dw : Nat) (hdw : dw ≤ 32) (st : ApbAsrState dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) (sr : BitVec dw) :
    (stepApbAsr (var := QType.interp) (fn := QType.interpFn)
      { addr := addr, dw := dw, srmask := 0xffffffff }
      (.var (ApbAsrState.toQ dw st))
      (.var (resetn, ApbSlaveIn.toQ apbs, sfrlock, sr, ()))).interp =
    (ApbAsrState.toQ dw
      (updAsr resetn (isApbRd apbs) (isApbWr apbs sfrlock) apbs.paddr
        (BitVec.ofNat 12 addr) apbs.pwdata st),
     (rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) sr, st.ar, ())) := by
  rcases st with ⟨cur, ar⟩
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbAsr, stepApbSfr2Word, stepApbSfrop2, qApbRd, qApbWr, qPwdataLo, qZext32,
    ApbAsrState.toQ, ApbSlaveIn.toQ, ApbAsrState.qtype, ApbAsrOut.qtype, ApbSfr2WordState.qtype,
    ApbSfr2WordIn.qtype, ApbSfr2WordOut.qtype, ApbSfrop2In.qtype, ApbSfrop2Out.qtype,
    ApbSrIn.qtype, ApbSlaveIn.qtype, updAsr, updReg, rdReg, isApbRd, isApbWr,
    QEExpr.interp, QExpr.interp, QExpr.bfalse, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp only [bv1_and_ne_zero_bool, bv1_and_eq_one_bool, bv1_ofBool_ne_zero, bv1_ofBool_eq_one,
    bv_not_allOnes_ofNat dw hdw, BitVec.and_zero, BitVec.zero_or,
    bv_and_allOnes_ofNat dw hdw, bv_zext_ite, bv1_and_rd, Bool.and_assoc]; rfl

/-- Exact closed-form evaluation of BIO-local `qApbAsr` (`RMASK = SRMASK = 0xffffffff`, `dw ≤ 32`).
-/
theorem qApbAsr_step_eval (addr dw : Nat) (hdw : dw ≤ 32) (st : ApbAsrState dw)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock : BitVec 1) (sr : BitVec dw) :
    let p : ApbSfr2Params := { addr := addr, dw := dw, srmask := 0xffffffff }
    let res := (qApbAsr p).stepFn (ApbAsrState.toQ dw st)
      (ApbSrIn.toQ dw { resetn := resetn, apbs := apbs, sfrlock := sfrlock, sr := sr })
    let st' := updAsr resetn (isApbRd apbs) (isApbWr apbs sfrlock) apbs.paddr
                 (BitVec.ofNat 12 addr) apbs.pwdata st
    let pr := rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) sr
    res = (ApbAsrState.toQ dw st', (pr, st.ar, ())) := by
  exact stepApbAsr_var_gen addr dw hdw st resetn apbs sfrlock sr

private theorem stepApbAc2r_var_gen (addr : Nat) (st : ApbAc2rState)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock selfClear : BitVec 1) :
    (stepApbAc2r (var := QType.interp) (fn := QType.interpFn) addr 0 0xfff
      (.var (ApbAc2rState.toQ st))
      (.var (resetn, ApbSlaveIn.toQ apbs, sfrlock, selfClear, ()))).interp =
    (ApbAc2rState.toQ
      (updAc2r resetn (isApbWr apbs sfrlock) apbs.paddr (BitVec.ofNat 12 addr)
        apbs.pwdata selfClear st),
     (rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) (st.regularBits.extractLsb' 0 4),
      st.selfClearBits ++ st.regularBits.extractLsb' 0 4, st.ar, ())) := by
  rcases st with ⟨reg, sc, ar⟩
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbAc2r, stepApbSfr2Word, stepApbSfrop2, qApbRd, qApbWr, qPwdataLo, qZext32,
    ApbAc2rState.toQ, ApbSlaveIn.toQ, ApbAc2rState.qtype, ApbAc2rOut.qtype,
    ApbSfr2WordState.qtype, ApbSfr2WordIn.qtype, ApbSfr2WordOut.qtype, ApbSfrop2In.qtype,
    ApbSfrop2Out.qtype, ApbAc2rIn.qtype, ApbSlaveIn.qtype, updAc2r, updReg, rdReg, isApbRd,
    isApbWr, QEExpr.interp, QExpr.interp, QExpr.bfalse, QUnop.interp, QBinop.interp, QPath.get,
    QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QType.interp]
  simp only [bv1_and_eq_one_bool, bv1_ofBool_eq_one, bv1_ne_zero_eq_beq1,
    bv_not_zero, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero,
    bv_and_fff, bv_extract4_zext_ite, bv1_and_wr, Bool.and_assoc, BitVec.cast_eq]; rfl

/-- Exact closed-form evaluation of BIO-local `qApbAc2r` (`addr`, `iv = 0`, `rmask = 0xfff`). -/
theorem qApbAc2r_step_eval (addr : Nat) (st : ApbAc2rState)
    (resetn : BitVec 1) (apbs : ApbSlaveIn) (sfrlock selfClear : BitVec 1) :
    let res := (qApbAc2r addr 0 0xfff).stepFn (ApbAc2rState.toQ st)
      (ApbAc2rIn.toQ { resetn := resetn, apbs := apbs, sfrlock := sfrlock,
                       selfClear := selfClear })
    let st' := updAc2r resetn (isApbWr apbs sfrlock) apbs.paddr (BitVec.ofNat 12 addr)
                 apbs.pwdata selfClear st
    let pr := rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr)
                (st.regularBits.extractLsb' 0 4)
    let cr := st.selfClearBits ++ st.regularBits.extractLsb' 0 4
    res = (ApbAc2rState.toQ st', (pr, cr, st.ar, ())) := by
  exact stepApbAc2r_var_gen addr st resetn apbs sfrlock selfClear

/-! ## 3. Pure Reference Step Functions for the 3 Main Groups, Alias Page, & Combined Bank -/

/-- Pure reference step for Group 1 (`0x000..0x048`, 19 SFRs, `510` FF). -/
@[expose] def pureMainCoreFifoStep (st : MainCoreFifoState) (inp : MainCoreFifoIn) :
    MainCoreFifoState × MainCoreFifoOut :=
  let rd := isApbRd inp.apbs
  let wr := isApbWr inp.apbs 0#1
  let pa := inp.apbs.paddr
  let wd := inp.apbs.pwdata
  let rn := inp.resetn
  let txf0 := st.txf.getD (ApbAcrState.mk 0#32 0#1) 0
  let txf1 := st.txf.getD (ApbAcrState.mk 0#32 0#1) 1
  let txf2 := st.txf.getD (ApbAcrState.mk 0#32 0#1) 2
  let txf3 := st.txf.getD (ApbAcrState.mk 0#32 0#1) 3
  let rxf0 := st.rxf.getD (ApbAsrState.mk 0#32 0#1) 0
  let rxf1 := st.rxf.getD (ApbAsrState.mk 0#32 0#1) 1
  let rxf2 := st.rxf.getD (ApbAsrState.mk 0#32 0#1) 2
  let rxf3 := st.rxf.getD (ApbAsrState.mk 0#32 0#1) 3
  let fl0 := inp.pclkRegfifoLevel.getD 0#4 0
  let fl1 := inp.pclkRegfifoLevel.getD 0#4 1
  let fl2 := inp.pclkRegfifoLevel.getD 0#4 2
  let fl3 := inp.pclkRegfifoLevel.getD 0#4 3
  let flevelSr : BitVec 16 := fl3 ++ (fl2 ++ (fl1 ++ fl0))
  let fd0 := inp.fdout.getD 0#32 0
  let fd1 := inp.fdout.getD 0#32 1
  let fd2 := inp.fdout.getD 0#32 2
  let fd3 := inp.fdout.getD 0#32 3
  let ctrl' := updAc2r rn wr pa (BitVec.ofNat 12 addrCtrl) wd inp.ctlActionSyncAck st.ctrl
  let cfginfo' := updReg rn wr pa (BitVec.ofNat 12 addrCfginfo) wd st.cfginfo
  let config' := updReg rn wr pa (BitVec.ofNat 12 addrConfig) wd st.config
  let flevel' := updReg rn wr pa (BitVec.ofNat 12 addrFlevel) wd st.flevel
  let txf0' := updAcr rn wr pa (BitVec.ofNat 12 addrTxf0) wd txf0
  let txf1' := updAcr rn wr pa (BitVec.ofNat 12 addrTxf1) wd txf1
  let txf2' := updAcr rn wr pa (BitVec.ofNat 12 addrTxf2) wd txf2
  let txf3' := updAcr rn wr pa (BitVec.ofNat 12 addrTxf3) wd txf3
  let rxf0' := updAsr rn rd wr pa (BitVec.ofNat 12 addrRxf0) wd rxf0
  let rxf1' := updAsr rn rd wr pa (BitVec.ofNat 12 addrRxf1) wd rxf1
  let rxf2' := updAsr rn rd wr pa (BitVec.ofNat 12 addrRxf2) wd rxf2
  let rxf3' := updAsr rn rd wr pa (BitVec.ofNat 12 addrRxf3) wd rxf3
  let elevel' := updReg rn wr pa (BitVec.ofNat 12 addrElevel) wd st.elevel
  let etype' := updReg rn wr pa (BitVec.ofNat 12 addrEtype) wd st.etype
  let evSet' := updAcr rn wr pa (BitVec.ofNat 12 addrEventSet) wd st.eventSet
  let evClr' := updAcr rn wr pa (BitVec.ofNat 12 addrEventClr) wd st.eventClr
  let evStat' := updReg rn wr pa (BitVec.ofNat 12 addrEventStatus) wd st.eventStatus
  let extclk' := updReg rn wr pa (BitVec.ofNat 12 addrExtclock) wd st.extclock
  let fclr' := updAcr rn wr pa (BitVec.ofNat 12 addrFifoClr) wd st.fifoClr
  let prA := (rdReg rd pa (BitVec.ofNat 12 addrCtrl) (st.ctrl.regularBits.extractLsb' 0 4) |||
              rdReg rd pa (BitVec.ofNat 12 addrCfginfo) cfginfoConstBv) |||
             (rdReg rd pa (BitVec.ofNat 12 addrConfig) st.config |||
              rdReg rd pa (BitVec.ofNat 12 addrFlevel) flevelSr)
  let prB := (rdReg rd pa (BitVec.ofNat 12 addrTxf0) txf0.sfrdatarr |||
              rdReg rd pa (BitVec.ofNat 12 addrTxf1) txf1.sfrdatarr) |||
             (rdReg rd pa (BitVec.ofNat 12 addrTxf2) txf2.sfrdatarr |||
              rdReg rd pa (BitVec.ofNat 12 addrTxf3) txf3.sfrdatarr)
  let prC := (rdReg rd pa (BitVec.ofNat 12 addrRxf0) fd0 |||
              rdReg rd pa (BitVec.ofNat 12 addrRxf1) fd1) |||
             (rdReg rd pa (BitVec.ofNat 12 addrRxf2) fd2 |||
              rdReg rd pa (BitVec.ofNat 12 addrRxf3) fd3)
  let prD := (rdReg rd pa (BitVec.ofNat 12 addrElevel) st.elevel |||
              rdReg rd pa (BitVec.ofNat 12 addrEtype) st.etype) |||
             (rdReg rd pa (BitVec.ofNat 12 addrEventSet) st.eventSet.sfrdatarr |||
              rdReg rd pa (BitVec.ofNat 12 addrEventClr) st.eventClr.sfrdatarr)
  let prE := rdReg rd pa (BitVec.ofNat 12 addrEventStatus) inp.pclkEventStatus |||
             (rdReg rd pa (BitVec.ofNat 12 addrExtclock) st.extclock |||
              rdReg rd pa (BitVec.ofNat 12 addrFifoClr) st.fifoClr.sfrdatarr)
  let prGrp := (prA ||| prB) ||| ((prC ||| prD) ||| prE)
  let cCr : BitVec 12 := st.ctrl.selfClearBits ++ st.ctrl.regularBits.extractLsb' 0 4
  let st' : MainCoreFifoState := {
    ctrl := ctrl', cfginfo := cfginfo', config := config', flevel := flevel',
    txf := .cons txf0' (.cons txf1' (.cons txf2' (.cons txf3' .nil))),
    rxf := .cons rxf0' (.cons rxf1' (.cons rxf2' (.cons rxf3' .nil))),
    elevel := elevel', etype := etype', eventSet := evSet', eventClr := evClr',
    eventStatus := evStat', extclock := extclk', fifoClr := fclr'
  }
  let out : MainCoreFifoOut := {
    prdata := prGrp,
    en := cCr.extractLsb' 0 4, restart := cCr.extractLsb' 4 4,
    clkdivRestart := cCr.extractLsb' 8 4, ctlAction := st.ctrl.ar,
    snapOutputToWhich := st.config.extractLsb' 0 2,
    snapOutputToQuantum := st.config.extractLsb' 2 1,
    snapInputToWhich := st.config.extractLsb' 3 2,
    snapInputToQuantum := st.config.extractLsb' 5 1,
    disableFilterPeri := st.config.extractLsb' 6 1,
    disableFilterMem := st.config.extractLsb' 7 1,
    clockingMode := st.config.extractLsb' 8 2,
    fdin := .cons txf0.sfrdatarr (.cons txf1.sfrdatarr
            (.cons txf2.sfrdatarr (.cons txf3.sfrdatarr .nil))),
    push := txf3.ar ++ (txf2.ar ++ (txf1.ar ++ txf0.ar)),
    pull := rxf3.ar ++ (rxf2.ar ++ (rxf1.ar ++ rxf0.ar)),
    fifoEventLevel := .cons (st.elevel.extractLsb' 0 4) (.cons (st.elevel.extractLsb' 4 4)
      (.cons (st.elevel.extractLsb' 8 4) (.cons (st.elevel.extractLsb' 12 4)
      (.cons (st.elevel.extractLsb' 16 4) (.cons (st.elevel.extractLsb' 20 4)
      (.cons (st.elevel.extractLsb' 24 4) (.cons (st.elevel.extractLsb' 28 4) .nil))))))),
    fifoEventLtMask := st.etype.extractLsb' 0 8,
    fifoEventEqMask := st.etype.extractLsb' 8 8,
    fifoEventGtMask := st.etype.extractLsb' 16 8,
    pclkEventSet := st.eventSet.sfrdatarr, pclkEventSetValid := st.eventSet.ar,
    pclkEventClr := st.eventClr.sfrdatarr, pclkEventClrValid := st.eventClr.ar,
    useExtclk := st.extclock.extractLsb' 0 4,
    extclkGpio := .cons (st.extclock.extractLsb' 4 5) (.cons (st.extclock.extractLsb' 9 5)
      (.cons (st.extclock.extractLsb' 14 5) (.cons (st.extclock.extractLsb' 19 5) .nil))),
    fifoToReset := st.fifoClr.sfrdatarr, doFifoClr := st.fifoClr.ar
  }
  (st', out)

/-- Pure reference step for Group 2 (`0x050..0x09C`, 19 SFRs, `504` FF). -/
@[expose] def pureMainQdivIoIrqStep (st : MainQdivIoIrqState) (inp : MainQdivIoIrqIn) :
    MainQdivIoIrqState × MainQdivIoIrqOut :=
  let rd := isApbRd inp.apbs
  let wr := isApbWr inp.apbs 0#1
  let pa := inp.apbs.paddr
  let wd := inp.apbs.pwdata
  let rn := inp.resetn
  let q0 := st.qdiv.getD 0#32 0; let q1 := st.qdiv.getD 0#32 1
  let q2 := st.qdiv.getD 0#32 2; let q3 := st.qdiv.getD 0#32 3
  let m0 := st.irqmask.getD 0#32 0; let m1 := st.irqmask.getD 0#32 1
  let m2 := st.irqmask.getD 0#32 2; let m3 := st.irqmask.getD 0#32 3
  let d0 := st.dbg.getD 0#13 0; let d1 := st.dbg.getD 0#13 1
  let d2 := st.dbg.getD 0#13 2; let d3 := st.dbg.getD 0#13 3
  let dbgSr0 : BitVec 13 := inp.trap.extractLsb' 0 1 ++ inp.dbgPc.getD 0#12 0
  let dbgSr1 : BitVec 13 := inp.trap.extractLsb' 1 1 ++ inp.dbgPc.getD 0#12 1
  let dbgSr2 : BitVec 13 := inp.trap.extractLsb' 2 1 ++ inp.dbgPc.getD 0#12 2
  let dbgSr3 : BitVec 13 := inp.trap.extractLsb' 3 1 ++ inp.dbgPc.getD 0#12 3
  let prA := (rdReg rd pa (BitVec.ofNat 12 addrQdiv0) q0 |||
              rdReg rd pa (BitVec.ofNat 12 addrQdiv1) q1) |||
             (rdReg rd pa (BitVec.ofNat 12 addrQdiv2) q2 |||
              rdReg rd pa (BitVec.ofNat 12 addrQdiv3) q3)
  let prB := (rdReg rd pa (BitVec.ofNat 12 addrSyncBypass) st.syncBypass |||
              rdReg rd pa (BitVec.ofNat 12 addrIoOeInv) st.ioOeInv) |||
             (rdReg rd pa (BitVec.ofNat 12 addrIoOInv) st.ioOInv |||
              rdReg rd pa (BitVec.ofNat 12 addrIoIInv) st.ioIInv)
  let prC := (rdReg rd pa (BitVec.ofNat 12 addrIrqmask0) m0 |||
              rdReg rd pa (BitVec.ofNat 12 addrIrqmask1) m1) |||
             (rdReg rd pa (BitVec.ofNat 12 addrIrqmask2) m2 |||
              rdReg rd pa (BitVec.ofNat 12 addrIrqmask3) m3)
  let prD := rdReg rd pa (BitVec.ofNat 12 addrIrqEdge) st.irqEdge |||
             ((rdReg rd pa (BitVec.ofNat 12 addrDbg0) dbgSr0 |||
               rdReg rd pa (BitVec.ofNat 12 addrDbg1) dbgSr1) |||
              (rdReg rd pa (BitVec.ofNat 12 addrDbg2) dbgSr2 |||
               rdReg rd pa (BitVec.ofNat 12 addrDbg3) dbgSr3))
  let prGrp := (prA ||| prB) ||| (prC ||| prD)
  let st' : MainQdivIoIrqState := {
    qdiv := .cons (updReg rn wr pa (BitVec.ofNat 12 addrQdiv0) wd q0)
            (.cons (updReg rn wr pa (BitVec.ofNat 12 addrQdiv1) wd q1)
            (.cons (updReg rn wr pa (BitVec.ofNat 12 addrQdiv2) wd q2)
            (.cons (updReg rn wr pa (BitVec.ofNat 12 addrQdiv3) wd q3) .nil))),
    syncBypass := updReg rn wr pa (BitVec.ofNat 12 addrSyncBypass) wd st.syncBypass,
    ioOeInv := updReg rn wr pa (BitVec.ofNat 12 addrIoOeInv) wd st.ioOeInv,
    ioOInv := updReg rn wr pa (BitVec.ofNat 12 addrIoOInv) wd st.ioOInv,
    ioIInv := updReg rn wr pa (BitVec.ofNat 12 addrIoIInv) wd st.ioIInv,
    irqmask := .cons (updReg rn wr pa (BitVec.ofNat 12 addrIrqmask0) wd m0)
               (.cons (updReg rn wr pa (BitVec.ofNat 12 addrIrqmask1) wd m1)
               (.cons (updReg rn wr pa (BitVec.ofNat 12 addrIrqmask2) wd m2)
               (.cons (updReg rn wr pa (BitVec.ofNat 12 addrIrqmask3) wd m3) .nil))),
    irqEdge := updReg rn wr pa (BitVec.ofNat 12 addrIrqEdge) wd st.irqEdge,
    dbgPadout := updReg rn wr pa (BitVec.ofNat 12 addrDbgPadout) wd st.dbgPadout,
    dbgPadoe := updReg rn wr pa (BitVec.ofNat 12 addrDbgPadoe) wd st.dbgPadoe,
    dbg := .cons (updReg rn wr pa (BitVec.ofNat 12 addrDbg0) wd d0)
           (.cons (updReg rn wr pa (BitVec.ofNat 12 addrDbg1) wd d1)
           (.cons (updReg rn wr pa (BitVec.ofNat 12 addrDbg2) wd d2)
           (.cons (updReg rn wr pa (BitVec.ofNat 12 addrDbg3) wd d3) .nil)))
  }
  let out : MainQdivIoIrqOut := {
    prdata := prGrp,
    divInt := .cons (q0.extractLsb' 16 16) (.cons (q1.extractLsb' 16 16)
              (.cons (q2.extractLsb' 16 16) (.cons (q3.extractLsb' 16 16) .nil))),
    divFrac := .cons (q0.extractLsb' 8 8) (.cons (q1.extractLsb' 8 8)
               (.cons (q2.extractLsb' 8 8) (.cons (q3.extractLsb' 8 8) .nil))),
    unusedDiv := .cons (q0.extractLsb' 0 8) (.cons (q1.extractLsb' 0 8)
                 (.cons (q2.extractLsb' 0 8) (.cons (q3.extractLsb' 0 8) .nil))),
    syncBypass := st.syncBypass, oeInvert := st.ioOeInv,
    outInvert := st.ioOInv, inInvert := st.ioIInv,
    irqmask := .cons m0 (.cons m1 (.cons m2 (.cons m3 .nil))),
    irqEdge := st.irqEdge
  }
  (st', out)

/-- Pure reference step for Group 3 (`0x0A0..0x0FC`, 12 SFRs, `608` FF). -/
@[expose] def pureMainDmaFilterStep (st : MainDmaFilterState) (inp : MainDmaFilterIn) :
    MainDmaFilterState × MainDmaFilterOut :=
  let rd := isApbRd inp.apbs
  let wr := isApbWr inp.apbs 0#1
  let pa := inp.apbs.paddr
  let wd := inp.apbs.pwdata
  let rn := inp.resetn
  let dm0 := st.dmareqMap.getD 0#32 0; let dm1 := st.dmareqMap.getD 0#32 1
  let dm2 := st.dmareqMap.getD 0#32 2; let dm3 := st.dmareqMap.getD 0#32 3
  let dm4 := st.dmareqMap.getD 0#32 4; let dm5 := st.dmareqMap.getD 0#32 5
  let ds0 := st.dmareqStat.getD 0#32 0; let ds1 := st.dmareqStat.getD 0#32 1
  let ds2 := st.dmareqStat.getD 0#32 2; let ds3 := st.dmareqStat.getD 0#32 3
  let ds4 := st.dmareqStat.getD 0#32 4; let ds5 := st.dmareqStat.getD 0#32 5
  let es0 := inp.srEvstat.getD 0#32 0; let es1 := inp.srEvstat.getD 0#32 1
  let es2 := inp.srEvstat.getD 0#32 2; let es3 := inp.srEvstat.getD 0#32 3
  let es4 := inp.srEvstat.getD 0#32 4; let es5 := inp.srEvstat.getD 0#32 5
  let fb0 := st.filterBase.getD 0#20 0; let fb1 := st.filterBase.getD 0#20 1
  let fb2 := st.filterBase.getD 0#20 2; let fb3 := st.filterBase.getD 0#20 3
  let fn0 := st.filterBounds.getD 0#20 0; let fn1 := st.filterBounds.getD 0#20 1
  let fn2 := st.filterBounds.getD 0#20 2; let fn3 := st.filterBounds.getD 0#20 3
  let prMap :=
    (((((0#32 ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqMap + 20)) dm5)
          ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqMap + 16)) dm4)
          ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqMap + 12)) dm3)
          ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqMap + 8)) dm2)
          ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqMap + 4)) dm1)
          ||| rdReg rd pa (BitVec.ofNat 12 addrDmareqMap) dm0
  let prStat :=
    (((((0#32 ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqStat + 20)) es5)
          ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqStat + 16)) es4)
          ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqStat + 12)) es3)
          ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqStat + 8)) es2)
          ||| rdReg rd pa (BitVec.ofNat 12 (addrDmareqStat + 4)) es1)
          ||| rdReg rd pa (BitVec.ofNat 12 addrDmareqStat) es0
  let st' : MainDmaFilterState := {
    memGutter := updReg rn wr pa (BitVec.ofNat 12 addrMemGutter) wd st.memGutter,
    periGutter := updReg rn wr pa (BitVec.ofNat 12 addrPeriGutter) wd st.periGutter,
    dmareqMap :=
      .cons (updReg rn wr pa (BitVec.ofNat 12 addrDmareqMap) wd dm0)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqMap + 4)) wd dm1)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqMap + 8)) wd dm2)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqMap + 12)) wd dm3)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqMap + 16)) wd dm4)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqMap + 20)) wd dm5) .nil))))),
    dmareqStat :=
      .cons (updReg rn wr pa (BitVec.ofNat 12 addrDmareqStat) wd ds0)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqStat + 4)) wd ds1)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqStat + 8)) wd ds2)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqStat + 12)) wd ds3)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqStat + 16)) wd ds4)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addrDmareqStat + 20)) wd ds5) .nil))))),
    filterBase :=
      .cons (updReg rn wr pa (BitVec.ofNat 12 addrFilterBase0) wd fb0)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 addrFilterBase1) wd fb1)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 addrFilterBase2) wd fb2)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 addrFilterBase3) wd fb3) .nil))),
    filterBounds :=
      .cons (updReg rn wr pa (BitVec.ofNat 12 addrFilterBounds0) wd fn0)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 addrFilterBounds1) wd fn1)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 addrFilterBounds2) wd fn2)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 addrFilterBounds3) wd fn3) .nil)))
  }
  let out : MainDmaFilterOut := {
    prdata := prMap ||| prStat,
    memGutter := st.memGutter, periGutter := st.periGutter,
    crEvmap := st.dmareqMap,
    filterBase := .cons fb0 (.cons fb1 (.cons fb2 (.cons fb3 .nil))),
    filterBounds := .cons fn0 (.cons fn1 (.cons fn2 (.cons fn3 .nil)))
  }
  (st', out)

/-- Pure reference step for the complete main APB bank (`1,622` FF). -/
@[expose] def pureMainSfrStep (st : MainSfrState) (inp : MainSfrIn) :
    MainSfrState × MainSfrOut :=
  let (g1', g1Out) := pureMainCoreFifoStep st.coreFifo
    { resetn := inp.resetn, apbs := inp.apbs, ctlActionSyncAck := inp.ctlActionSyncAck,
      pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout,
      pclkEventStatus := inp.pclkEventStatus }
  let (g2', g2Out) := pureMainQdivIoIrqStep st.qdivIoIrq
    { resetn := inp.resetn, apbs := inp.apbs, gpioOut := inp.gpioOut,
      gpioDir := inp.gpioDir, trap := inp.trap, dbgPc := inp.dbgPc }
  let (g3', g3Out) := pureMainDmaFilterStep st.dmaFilter
    { resetn := inp.resetn, apbs := inp.apbs, srEvstat := inp.srEvstat }
  let prdata := (g1Out.prdata ||| g2Out.prdata) ||| g3Out.prdata
  ({ coreFifo := g1', qdivIoIrq := g2', dmaFilter := g3' },
   { apbx := { prdata := prdata, pready := 1#1, pslverr := 0#1 },
     en := g1Out.en, restart := g1Out.restart, clkdivRestart := g1Out.clkdivRestart,
     ctlAction := g1Out.ctlAction,
     snapOutputToWhich := g1Out.snapOutputToWhich,
     snapOutputToQuantum := g1Out.snapOutputToQuantum,
     snapInputToWhich := g1Out.snapInputToWhich,
     snapInputToQuantum := g1Out.snapInputToQuantum,
     disableFilterPeri := g1Out.disableFilterPeri,
     disableFilterMem := g1Out.disableFilterMem,
     clockingMode := g1Out.clockingMode,
     fdin := g1Out.fdin, push := g1Out.push, pull := g1Out.pull,
     fifoEventLevel := g1Out.fifoEventLevel,
     fifoEventLtMask := g1Out.fifoEventLtMask,
     fifoEventEqMask := g1Out.fifoEventEqMask,
     fifoEventGtMask := g1Out.fifoEventGtMask,
     pclkEventSet := g1Out.pclkEventSet,
     pclkEventSetValid := g1Out.pclkEventSetValid,
     pclkEventClr := g1Out.pclkEventClr,
     pclkEventClrValid := g1Out.pclkEventClrValid,
     useExtclk := g1Out.useExtclk, extclkGpio := g1Out.extclkGpio,
     fifoToReset := g1Out.fifoToReset, doFifoClr := g1Out.doFifoClr,
     divInt := g2Out.divInt, divFrac := g2Out.divFrac, unusedDiv := g2Out.unusedDiv,
     syncBypass := g2Out.syncBypass, oeInvert := g2Out.oeInvert,
     outInvert := g2Out.outInvert, inInvert := g2Out.inInvert,
     irqmask := g2Out.irqmask, irqEdge := g2Out.irqEdge,
     memGutter := g3Out.memGutter, periGutter := g3Out.periGutter,
     crEvmap := g3Out.crEvmap,
     filterBase := g3Out.filterBase, filterBounds := g3Out.filterBounds })

/-- Pure reference step for one per-core alias APB page (`164` FF). -/
@[expose] def pureAliasSfrStep (page : BitVec 2) (st : AliasSfrState) (inp : AliasSfrIn) :
    AliasSfrState × AliasSfrOut :=
  let rd := isApbRd inp.apbsFifo
  let wr := isApbWr inp.apbsFifo 0#1
  let pa := inp.apbsFifo.paddr
  let wd := inp.apbsFifo.pwdata
  let rn := inp.resetn
  let pageOff : BitVec 12 := 0#8 ++ (page ++ 0#2)
  let txfAddr : BitVec 12 := BitVec.ofNat 12 addrTxf0 + pageOff
  let rxfAddr : BitVec 12 := BitVec.ofNat 12 addrRxf0 + pageOff
  let fl0 := inp.pclkRegfifoLevel.getD 0#4 0
  let fl1 := inp.pclkRegfifoLevel.getD 0#4 1
  let fl2 := inp.pclkRegfifoLevel.getD 0#4 2
  let fl3 := inp.pclkRegfifoLevel.getD 0#4 3
  let flevelSr : BitVec 16 := fl3 ++ (fl2 ++ (fl1 ++ fl0))
  let fl' := updReg rn wr pa (BitVec.ofNat 12 addrFlevel) wd st.flevelAlias
  let txf' := updAcr rn wr pa txfAddr wd st.txfAlias
  let rxf' := updAsr rn rd wr pa rxfAddr wd st.rxfAlias
  let evSet' := updAcr rn wr pa (BitVec.ofNat 12 addrEventSet) wd st.eventSetAlias
  let evClr' := updAcr rn wr pa (BitVec.ofNat 12 addrEventClr) wd st.eventClrAlias
  let evStat' := updReg rn wr pa (BitVec.ofNat 12 addrEventStatus) wd st.eventStatusAlias
  let prAll :=
    (rdReg rd pa (BitVec.ofNat 12 addrFlevel) flevelSr |||
     rdReg rd pa txfAddr st.txfAlias.sfrdatarr) |||
    ((rdReg rd pa rxfAddr inp.fdout |||
      rdReg rd pa (BitVec.ofNat 12 addrEventSet) st.eventSetAlias.sfrdatarr) |||
     (rdReg rd pa (BitVec.ofNat 12 addrEventClr) st.eventClrAlias.sfrdatarr |||
      rdReg rd pa (BitVec.ofNat 12 addrEventStatus) inp.pclkEventStatus))
  ({ flevelAlias := fl', txfAlias := txf', rxfAlias := rxf',
     eventSetAlias := evSet', eventClrAlias := evClr', eventStatusAlias := evStat' },
   { apbxFifo := { prdata := prAll, pready := 1#1, pslverr := 0#1 },
     fdinAlias := st.txfAlias.sfrdatarr, pushAlias := st.txfAlias.ar,
     pullAlias := st.rxfAlias.ar,
     pclkEventSetAlias := st.eventSetAlias.sfrdatarr,
     pclkEventSetValidAlias := st.eventSetAlias.ar,
     pclkEventClrAlias := st.eventClrAlias.sfrdatarr,
     pclkEventClrValidAlias := st.eventClrAlias.ar })

/-- Pure reference step for the combined 5-port BIO SFR bank (`2,278` FF). -/
@[expose] def pureBioSfrBankStep (st : BioSfrBankState) (inp : BioSfrBankIn) :
    BioSfrBankState × BioSfrBankOut :=
  let (main', mainOut) := pureMainSfrStep st.main
    { resetn := inp.resetn, apbs := inp.apbs, ctlActionSyncAck := inp.ctlActionSyncAck,
      pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout,
      pclkEventStatus := inp.pclkEventStatus, gpioOut := inp.gpioOut,
      gpioDir := inp.gpioDir, trap := inp.trap, dbgPc := inp.dbgPc, srEvstat := inp.srEvstat }
  let dAlias : AliasSfrState := AliasSfrState.ofQ (QType.default AliasSfrState.qtype)
  let p0St := st.pages.getD dAlias 0
  let p1St := st.pages.getD dAlias 1
  let p2St := st.pages.getD dAlias 2
  let p3St := st.pages.getD dAlias 3
  let (p0', p0Out) := pureAliasSfrStep 0#2 p0St
    { resetn := inp.resetn, apbsFifo := inp.apbsFifo.getD apbIdleRec 0,
      pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout.getD 0#32 0,
      pclkEventStatus := inp.pclkEventStatus }
  let (p1', p1Out) := pureAliasSfrStep 1#2 p1St
    { resetn := inp.resetn, apbsFifo := inp.apbsFifo.getD apbIdleRec 1,
      pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout.getD 0#32 1,
      pclkEventStatus := inp.pclkEventStatus }
  let (p2', p2Out) := pureAliasSfrStep 2#2 p2St
    { resetn := inp.resetn, apbsFifo := inp.apbsFifo.getD apbIdleRec 2,
      pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout.getD 0#32 2,
      pclkEventStatus := inp.pclkEventStatus }
  let (p3', p3Out) := pureAliasSfrStep 3#2 p3St
    { resetn := inp.resetn, apbsFifo := inp.apbsFifo.getD apbIdleRec 3,
      pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout.getD 0#32 3,
      pclkEventStatus := inp.pclkEventStatus }
  ({ main := main', pages := .cons p0' (.cons p1' (.cons p2' (.cons p3' .nil))) },
   { main := mainOut, pages := .cons p0Out (.cons p1Out (.cons p2Out (.cons p3Out .nil))) })

/-! ## 4. Exact Quartz-to-Pure Step Bridge Theorems (`<= std3`) -/

private theorem qvec4_cases {α : Type} (v : QVec α 4) :
    ∃ a0 a1 a2 a3, v = .cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))) := by
  cases v with
  | cons a0 t1 => cases t1 with
    | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with
        | cons a3 t4 => cases t4 with
          | nil => exact ⟨a0, a1, a2, a3, rfl⟩

private theorem qvec6_cases {α : Type} (v : QVec α 6) :
    ∃ a0 a1 a2 a3 a4 a5,
      v = .cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil))))) := by
  cases v with
  | cons a0 t1 => cases t1 with
    | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with
        | cons a3 t4 => cases t4 with
          | cons a4 t5 => cases t5 with
            | cons a5 t6 => cases t6 with
              | nil => exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩

private theorem idx6_toNat_0 : (BitVec.ofNat (arrayIdxWidth 6) 0).toNat = 0 := by decide
private theorem idx6_toNat_1 : (BitVec.ofNat (arrayIdxWidth 6) 1).toNat = 1 := by decide
private theorem idx6_toNat_2 : (BitVec.ofNat (arrayIdxWidth 6) 2).toNat = 2 := by decide
private theorem idx6_toNat_3 : (BitVec.ofNat (arrayIdxWidth 6) 3).toNat = 3 := by decide
private theorem idx6_toNat_4 : (BitVec.ofNat (arrayIdxWidth 6) 4).toNat = 4 := by decide
private theorem idx6_toNat_5 : (BitVec.ofNat (arrayIdxWidth 6) 5).toNat = 5 := by decide

private theorem stepApbCr_expr (addr dw : Nat) (hdw : dw ≤ 32)
    (sE : QExpr QType.interp QType.interpFn (ApbSfr2WordState.qtype dw))
    (iE : QExpr QType.interp QType.interpFn ApbCrIn.qtype) :
    let st := sE.interp.1
    let rn := iE.interp.1
    let apbs := ApbSlaveIn.ofQ iE.interp.2.1
    let lock := iE.interp.2.2.1
    (stepApbCr (var := QType.interp) (fn := QType.interpFn) { addr := addr, dw := dw }
      sE iE).interp =
    ((updReg rn (isApbWr apbs lock) apbs.paddr (BitVec.ofNat 12 addr) apbs.pwdata st, ()),
     (rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) st, st, ())) := by
  rcases hS : sE.interp with ⟨st, ⟨⟩⟩
  rcases hI : iE.interp with ⟨rn, ⟨ps, pa, pe, pw, wd, ⟨⟩⟩, lock, ⟨⟩⟩
  change (stepApbCr { addr := addr, dw := dw } (.var sE.interp) (.var iE.interp)).interp = _
  rw [hS, hI]
  exact stepApbCr_var_gen addr dw 0 hdw st rn ⟨ps, pa, pe, pw, wd⟩ lock

private theorem stepApbSr_expr (addr dw : Nat) (hdw : dw ≤ 32)
    (sE : QExpr QType.interp QType.interpFn (ApbSfr2WordState.qtype dw))
    (iE : QExpr QType.interp QType.interpFn (ApbSrIn.qtype dw)) :
    let st := sE.interp.1
    let rn := iE.interp.1
    let apbs := ApbSlaveIn.ofQ iE.interp.2.1
    let lock := iE.interp.2.2.1
    let sr := iE.interp.2.2.2.1
    (stepApbSr (var := QType.interp) (fn := QType.interpFn)
      { addr := addr, dw := dw, srmask := 0xffffffff } sE iE).interp =
    ((updReg rn (isApbWr apbs lock) apbs.paddr (BitVec.ofNat 12 addr) apbs.pwdata st, ()),
     rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) sr) := by
  rcases hS : sE.interp with ⟨st, ⟨⟩⟩
  rcases hI : iE.interp with ⟨rn, ⟨ps, pa, pe, pw, wd, ⟨⟩⟩, lock, sr, ⟨⟩⟩
  change (stepApbSr { addr := addr, dw := dw, srmask := 0xffffffff }
    (.var sE.interp) (.var iE.interp)).interp = _
  rw [hS, hI]
  exact stepApbSr_var_gen addr dw hdw st rn ⟨ps, pa, pe, pw, wd⟩ lock sr

private theorem stepApbAcr_expr (addr dw : Nat) (hdw : dw ≤ 32)
    (sE : QExpr QType.interp QType.interpFn (ApbAcrState.qtype dw))
    (iE : QExpr QType.interp QType.interpFn ApbCrIn.qtype) :
    let st := ApbAcrState.ofQ dw sE.interp
    let rn := iE.interp.1
    let apbs := ApbSlaveIn.ofQ iE.interp.2.1
    let lock := iE.interp.2.2.1
    (stepApbAcr (var := QType.interp) (fn := QType.interpFn) { addr := addr, dw := dw }
      sE iE).interp =
    (ApbAcrState.toQ dw
      (updAcr rn (isApbWr apbs lock) apbs.paddr (BitVec.ofNat 12 addr) apbs.pwdata st),
     (rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) st.sfrdatarr,
      st.sfrdatarr, st.ar, ())) := by
  rcases hS : sE.interp with ⟨cur, ar, ⟨⟩⟩
  rcases hI : iE.interp with ⟨rn, ⟨ps, pa, pe, pw, wd, ⟨⟩⟩, lock, ⟨⟩⟩
  change (stepApbAcr { addr := addr, dw := dw } (.var sE.interp) (.var iE.interp)).interp = _
  rw [hS, hI]
  exact stepApbAcr_var_gen addr dw hdw ⟨cur, ar⟩ rn ⟨ps, pa, pe, pw, wd⟩ lock

private theorem stepApbAsr_expr (addr dw : Nat) (hdw : dw ≤ 32)
    (sE : QExpr QType.interp QType.interpFn (ApbAsrState.qtype dw))
    (iE : QExpr QType.interp QType.interpFn (ApbSrIn.qtype dw)) :
    let st := ApbAsrState.ofQ dw sE.interp
    let rn := iE.interp.1
    let apbs := ApbSlaveIn.ofQ iE.interp.2.1
    let lock := iE.interp.2.2.1
    let sr := iE.interp.2.2.2.1
    (stepApbAsr (var := QType.interp) (fn := QType.interpFn)
      { addr := addr, dw := dw, srmask := 0xffffffff } sE iE).interp =
    (ApbAsrState.toQ dw
      (updAsr rn (isApbRd apbs) (isApbWr apbs lock) apbs.paddr
        (BitVec.ofNat 12 addr) apbs.pwdata st),
     (rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) sr, st.ar, ())) := by
  rcases hS : sE.interp with ⟨cur, ar, ⟨⟩⟩
  rcases hI : iE.interp with ⟨rn, ⟨ps, pa, pe, pw, wd, ⟨⟩⟩, lock, sr, ⟨⟩⟩
  change (stepApbAsr { addr := addr, dw := dw, srmask := 0xffffffff }
    (.var sE.interp) (.var iE.interp)).interp = _
  rw [hS, hI]
  exact stepApbAsr_var_gen addr dw hdw ⟨cur, ar⟩ rn ⟨ps, pa, pe, pw, wd⟩ lock sr

private theorem stepApbAc2r_expr (addr : Nat)
    (sE : QExpr QType.interp QType.interpFn ApbAc2rState.qtype)
    (iE : QExpr QType.interp QType.interpFn ApbAc2rIn.qtype) :
    let st := ApbAc2rState.ofQ sE.interp
    let rn := iE.interp.1
    let apbs := ApbSlaveIn.ofQ iE.interp.2.1
    let lock := iE.interp.2.2.1
    let sc := iE.interp.2.2.2.1
    (stepApbAc2r (var := QType.interp) (fn := QType.interpFn) addr 0 0xfff sE iE).interp =
    (ApbAc2rState.toQ
      (updAc2r rn (isApbWr apbs lock) apbs.paddr (BitVec.ofNat 12 addr) apbs.pwdata sc st),
     (rdReg (isApbRd apbs) apbs.paddr (BitVec.ofNat 12 addr) (st.regularBits.extractLsb' 0 4),
      st.selfClearBits ++ st.regularBits.extractLsb' 0 4, st.ar, ())) := by
  rcases hS : sE.interp with ⟨reg, scb, ar, ⟨⟩⟩
  rcases hI : iE.interp with ⟨rn, ⟨ps, pa, pe, pw, wd, ⟨⟩⟩, lock, sc, ⟨⟩⟩
  change (stepApbAc2r addr 0 0xfff (.var sE.interp) (.var iE.interp)).interp = _
  rw [hS, hI]
  exact stepApbAc2r_var_gen addr ⟨reg, scb, ar⟩ rn ⟨ps, pa, pe, pw, wd⟩ lock sc

private theorem mul4_0 : 4 * 0 = 0 := rfl
private theorem mul4_1 : 4 * 1 = 4 := rfl
private theorem mul4_2 : 4 * 2 = 8 := rfl
private theorem mul4_3 : 4 * 3 = 12 := rfl
private theorem mul4_4 : 4 * 4 = 16 := rfl
private theorem mul4_5 : 4 * 5 = 20 := rfl

private theorem stepApbCrMulti6_var (addr : Nat)
    (w0 w1 w2 w3 w4 w5 : BitVec 32) (resetn : BitVec 1) (apbs : ApbSlaveIn) :
    let arr : QVec (BitVec 32) 6 :=
      .cons w0 (.cons w1 (.cons w2 (.cons w3 (.cons w4 (.cons w5 .nil)))))
    let rd := isApbRd apbs
    let wr := isApbWr apbs 0#1
    let pa := apbs.paddr
    let wd := apbs.pwdata
    let arr' : QVec (BitVec 32) 6 :=
      .cons (updReg resetn wr pa (BitVec.ofNat 12 addr) wd w0)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 4)) wd w1)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 8)) wd w2)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 12)) wd w3)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 16)) wd w4)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 20)) wd w5) .nil)))))
    let pr :=
      (((((0#32 ||| rdReg rd pa (BitVec.ofNat 12 (addr + 20)) w5)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 16)) w4)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 12)) w3)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 8)) w2)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 4)) w1)
            ||| rdReg rd pa (BitVec.ofNat 12 addr) w0
    (stepApbCrMulti (var := QType.interp) (fn := QType.interpFn)
      { addr := addr, dw := 32, sfrcnt := 6 }
      (.var (arr, ())) (.var (resetn, ApbSlaveIn.toQ apbs, 0#1, ()))).interp =
    ((arr', ()), (pr, arr, ())) := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbCrMulti, stepApbSfr2Multi, stepApbSfr2MultiGo, qSfrDatRev,
    qApbRd, qApbWr, qPwdataLo, qZext32, ApbSlaveIn.toQ, ApbSfr2MultiState.qtype,
    ApbSfr2MultiIn.qtype, ApbSfr2MultiOut.qtype, ApbCrMultiOut.qtype, ApbCrIn.qtype,
    ApbSlaveIn.qtype, updReg, rdReg, isApbRd, isApbWr,
    Bool.not_false, Bool.and_self, ite_true,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp only [idx6_toNat_0, idx6_toNat_1, idx6_toNat_2, idx6_toNat_3,
    idx6_toNat_4, idx6_toNat_5, QVec.replicate, QVec.getD, QVec.modify,
    mul4_0, mul4_1, mul4_2, mul4_3, mul4_4, mul4_5,
    bv1_and_ne_zero_bool, bv1_and_eq_one_bool, bv1_ofBool_ne_zero, bv1_ofBool_eq_one,
    bv_not_zero, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero,
    bv_and_allOnes_ofNat 32 (Nat.le_refl 32), BitVec.setWidth_eq,
    bv_ofNat12_add, Nat.add_zero, Bool.and_assoc]; rfl

private theorem stepApbSrMulti6_var (addr : Nat)
    (w0 w1 w2 w3 w4 w5 e0 e1 e2 e3 e4 e5 : BitVec 32) (resetn : BitVec 1) (apbs : ApbSlaveIn) :
    let arr : QVec (BitVec 32) 6 :=
      .cons w0 (.cons w1 (.cons w2 (.cons w3 (.cons w4 (.cons w5 .nil)))))
    let srArr : QVec (BitVec 32) 6 :=
      .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 .nil)))))
    let rd := isApbRd apbs
    let wr := isApbWr apbs 0#1
    let pa := apbs.paddr
    let wd := apbs.pwdata
    let arr' : QVec (BitVec 32) 6 :=
      .cons (updReg resetn wr pa (BitVec.ofNat 12 addr) wd w0)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 4)) wd w1)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 8)) wd w2)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 12)) wd w3)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 16)) wd w4)
      (.cons (updReg resetn wr pa (BitVec.ofNat 12 (addr + 20)) wd w5) .nil)))))
    let pr :=
      (((((0#32 ||| rdReg rd pa (BitVec.ofNat 12 (addr + 20)) e5)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 16)) e4)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 12)) e3)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 8)) e2)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 4)) e1)
            ||| rdReg rd pa (BitVec.ofNat 12 addr) e0
    (stepApbSrMulti (var := QType.interp) (fn := QType.interpFn)
      { addr := addr, dw := 32, sfrcnt := 6, srmask := 0xffffffff }
      (.var (arr, ())) (.var (resetn, ApbSlaveIn.toQ apbs, 0#1, srArr, ()))).interp =
    ((arr', ()), pr) := by
  rcases apbs with ⟨psel, paddr, penable, pwrite, pwdata⟩
  dsimp only [stepApbSrMulti, stepApbSfr2Multi, stepApbSfr2MultiGo, qSfrDatRev,
    qApbRd, qApbWr, qPwdataLo, qZext32, ApbSlaveIn.toQ, ApbSfr2MultiState.qtype,
    ApbSfr2MultiIn.qtype, ApbSfr2MultiOut.qtype, ApbSrMultiIn.qtype,
    ApbSlaveIn.qtype, updReg, rdReg, isApbRd, isApbWr,
    Bool.not_false, Bool.and_self, ite_true,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp only [idx6_toNat_0, idx6_toNat_1, idx6_toNat_2, idx6_toNat_3,
    idx6_toNat_4, idx6_toNat_5, QVec.getD, QVec.modify,
    mul4_0, mul4_1, mul4_2, mul4_3, mul4_4, mul4_5,
    bv1_and_ne_zero_bool, bv1_and_eq_one_bool, bv1_ofBool_ne_zero, bv1_ofBool_eq_one,
    bv_not_allOnes_ofNat 32 (Nat.le_refl 32), BitVec.and_zero, BitVec.zero_or,
    bv_and_allOnes_ofNat 32 (Nat.le_refl 32), BitVec.setWidth_eq,
    bv_ofNat12_add, Nat.add_zero, Bool.and_assoc]; rfl

private theorem stepApbCrMulti6_expr (addr : Nat)
    (sE : QExpr QType.interp QType.interpFn (ApbSfr2MultiState.qtype 32 6))
    (iE : QExpr QType.interp QType.interpFn ApbCrIn.qtype)
    (w0 w1 w2 w3 w4 w5 : BitVec 32) (rn : BitVec 1) (apbs : ApbSlaveIn)
    (hs : sE.interp = (.cons w0 (.cons w1 (.cons w2 (.cons w3 (.cons w4 (.cons w5 .nil))))), ()))
    (hi : iE.interp = (rn, ApbSlaveIn.toQ apbs, 0#1, ())) :
    let arr : QVec (BitVec 32) 6 :=
      .cons w0 (.cons w1 (.cons w2 (.cons w3 (.cons w4 (.cons w5 .nil)))))
    let rd := isApbRd apbs
    let wr := isApbWr apbs 0#1
    let pa := apbs.paddr
    let wd := apbs.pwdata
    let arr' : QVec (BitVec 32) 6 :=
      .cons (updReg rn wr pa (BitVec.ofNat 12 addr) wd w0)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 4)) wd w1)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 8)) wd w2)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 12)) wd w3)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 16)) wd w4)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 20)) wd w5) .nil)))))
    let pr :=
      (((((0#32 ||| rdReg rd pa (BitVec.ofNat 12 (addr + 20)) w5)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 16)) w4)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 12)) w3)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 8)) w2)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 4)) w1)
            ||| rdReg rd pa (BitVec.ofNat 12 addr) w0
    (stepApbCrMulti (var := QType.interp) (fn := QType.interpFn)
      { addr := addr, dw := 32, sfrcnt := 6 } sE iE).interp =
    ((arr', ()), (pr, arr, ())) := by
  change (stepApbCrMulti { addr := addr, dw := 32, sfrcnt := 6 }
    (.var sE.interp) (.var iE.interp)).interp = _
  rw [hs, hi]
  exact stepApbCrMulti6_var addr w0 w1 w2 w3 w4 w5 rn apbs

private theorem stepApbSrMulti6_expr (addr : Nat)
    (sE : QExpr QType.interp QType.interpFn (ApbSfr2MultiState.qtype 32 6))
    (iE : QExpr QType.interp QType.interpFn (ApbSrMultiIn.qtype 32 6))
    (w0 w1 w2 w3 w4 w5 e0 e1 e2 e3 e4 e5 : BitVec 32) (rn : BitVec 1) (apbs : ApbSlaveIn)
    (hs : sE.interp = (.cons w0 (.cons w1 (.cons w2 (.cons w3 (.cons w4 (.cons w5 .nil))))), ()))
    (hi : iE.interp = (rn, ApbSlaveIn.toQ apbs, 0#1,
      .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 .nil))))), ())) :
    let rd := isApbRd apbs
    let wr := isApbWr apbs 0#1
    let pa := apbs.paddr
    let wd := apbs.pwdata
    let arr' : QVec (BitVec 32) 6 :=
      .cons (updReg rn wr pa (BitVec.ofNat 12 addr) wd w0)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 4)) wd w1)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 8)) wd w2)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 12)) wd w3)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 16)) wd w4)
      (.cons (updReg rn wr pa (BitVec.ofNat 12 (addr + 20)) wd w5) .nil)))))
    let pr :=
      (((((0#32 ||| rdReg rd pa (BitVec.ofNat 12 (addr + 20)) e5)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 16)) e4)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 12)) e3)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 8)) e2)
            ||| rdReg rd pa (BitVec.ofNat 12 (addr + 4)) e1)
            ||| rdReg rd pa (BitVec.ofNat 12 addr) e0
    (stepApbSrMulti (var := QType.interp) (fn := QType.interpFn)
      { addr := addr, dw := 32, sfrcnt := 6, srmask := 0xffffffff } sE iE).interp =
    ((arr', ()), pr) := by
  change (stepApbSrMulti { addr := addr, dw := 32, sfrcnt := 6, srmask := 0xffffffff }
    (.var sE.interp) (.var iE.interp)).interp = _
  rw [hs, hi]
  exact stepApbSrMulti6_var addr w0 w1 w2 w3 w4 w5 e0 e1 e2 e3 e4 e5 rn apbs

private theorem qvec4_build {α : Type} (d a0 a1 a2 a3 : α) :
    ((((QVec.replicate 4 d).modify 0 (fun _ => a0)).modify 1 (fun _ => a1)).modify
      2 (fun _ => a2)).modify 3 (fun _ => a3) =
    QVec.cons a0 (QVec.cons a1 (QVec.cons a2 (QVec.cons a3 QVec.nil))) := rfl

private theorem qvec8_build {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ((((((((QVec.replicate 8 d).modify 0 (fun _ => a0)).modify 1 (fun _ => a1)).modify
      2 (fun _ => a2)).modify 3 (fun _ => a3)).modify 4 (fun _ => a4)).modify
      5 (fun _ => a5)).modify 6 (fun _ => a6)).modify 7 (fun _ => a7) =
    QVec.cons a0 (QVec.cons a1 (QVec.cons a2 (QVec.cons a3
      (QVec.cons a4 (QVec.cons a5 (QVec.cons a6 (QVec.cons a7 QVec.nil))))))) :=
  rfl

private theorem stepApbCr_32 (a sE iE) :
    (stepApbCr (var := QType.interp) (fn := QType.interpFn) { addr := a, dw := 32 } sE iE).interp =
    ((updReg iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
      (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
      (ApbSlaveIn.ofQ iE.interp.2.1).pwdata sE.interp.1, ()),
     (rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
      (BitVec.ofNat 12 a) sE.interp.1, sE.interp.1, ())) :=
  stepApbCr_expr a 32 (by decide) sE iE

private theorem stepApbCr_24 (a sE iE) :
    (stepApbCr (var := QType.interp) (fn := QType.interpFn) { addr := a, dw := 24 } sE iE).interp =
    ((updReg iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
      (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
      (ApbSlaveIn.ofQ iE.interp.2.1).pwdata sE.interp.1, ()),
     (rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
      (BitVec.ofNat 12 a) sE.interp.1, sE.interp.1, ())) :=
  stepApbCr_expr a 24 (by decide) sE iE

private theorem stepApbCr_20 (a sE iE) :
    (stepApbCr (var := QType.interp) (fn := QType.interpFn) { addr := a, dw := 20 } sE iE).interp =
    ((updReg iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
      (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
      (ApbSlaveIn.ofQ iE.interp.2.1).pwdata sE.interp.1, ()),
     (rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
      (BitVec.ofNat 12 a) sE.interp.1, sE.interp.1, ())) :=
  stepApbCr_expr a 20 (by decide) sE iE

private theorem stepApbCr_10 (a sE iE) :
    (stepApbCr (var := QType.interp) (fn := QType.interpFn) { addr := a, dw := 10 } sE iE).interp =
    ((updReg iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
      (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
      (ApbSlaveIn.ofQ iE.interp.2.1).pwdata sE.interp.1, ()),
     (rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
      (BitVec.ofNat 12 a) sE.interp.1, sE.interp.1, ())) :=
  stepApbCr_expr a 10 (by decide) sE iE

private theorem stepApbCr_4 (a sE iE) :
    (stepApbCr (var := QType.interp) (fn := QType.interpFn) { addr := a, dw := 4 } sE iE).interp =
    ((updReg iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
      (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
      (ApbSlaveIn.ofQ iE.interp.2.1).pwdata sE.interp.1, ()),
     (rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
      (BitVec.ofNat 12 a) sE.interp.1, sE.interp.1, ())) :=
  stepApbCr_expr a 4 (by decide) sE iE

private theorem stepApbSr_32 (a sE iE) :
    (stepApbSr (var := QType.interp) (fn := QType.interpFn)
      { addr := a, dw := 32, srmask := 0xffffffff } sE iE).interp =
    ((updReg iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
      (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
      (ApbSlaveIn.ofQ iE.interp.2.1).pwdata sE.interp.1, ()),
     rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
      (BitVec.ofNat 12 a) iE.interp.2.2.2.1) :=
  stepApbSr_expr a 32 (by decide) sE iE

private theorem stepApbSr_16 (a sE iE) :
    (stepApbSr (var := QType.interp) (fn := QType.interpFn)
      { addr := a, dw := 16, srmask := 0xffffffff } sE iE).interp =
    ((updReg iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
      (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
      (ApbSlaveIn.ofQ iE.interp.2.1).pwdata sE.interp.1, ()),
     rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
      (BitVec.ofNat 12 a) iE.interp.2.2.2.1) :=
  stepApbSr_expr a 16 (by decide) sE iE

private theorem stepApbSr_13 (a sE iE) :
    (stepApbSr (var := QType.interp) (fn := QType.interpFn)
      { addr := a, dw := 13, srmask := 0xffffffff } sE iE).interp =
    ((updReg iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
      (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
      (ApbSlaveIn.ofQ iE.interp.2.1).pwdata sE.interp.1, ()),
     rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
      (BitVec.ofNat 12 a) iE.interp.2.2.2.1) :=
  stepApbSr_expr a 13 (by decide) sE iE

private theorem stepApbAcr_32 (a sE iE) :
    (stepApbAcr (var := QType.interp) (fn := QType.interpFn) { addr := a, dw := 32 } sE iE).interp =
    (ApbAcrState.toQ 32
      (updAcr iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
        (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
        (ApbSlaveIn.ofQ iE.interp.2.1).pwdata (ApbAcrState.ofQ 32 sE.interp)),
     (rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
        (BitVec.ofNat 12 a) (ApbAcrState.ofQ 32 sE.interp).sfrdatarr,
      (ApbAcrState.ofQ 32 sE.interp).sfrdatarr, (ApbAcrState.ofQ 32 sE.interp).ar, ())) :=
  stepApbAcr_expr a 32 (by decide) sE iE

private theorem stepApbAcr_24 (a sE iE) :
    (stepApbAcr (var := QType.interp) (fn := QType.interpFn) { addr := a, dw := 24 } sE iE).interp =
    (ApbAcrState.toQ 24
      (updAcr iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
        (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
        (ApbSlaveIn.ofQ iE.interp.2.1).pwdata (ApbAcrState.ofQ 24 sE.interp)),
     (rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
        (BitVec.ofNat 12 a) (ApbAcrState.ofQ 24 sE.interp).sfrdatarr,
      (ApbAcrState.ofQ 24 sE.interp).sfrdatarr, (ApbAcrState.ofQ 24 sE.interp).ar, ())) :=
  stepApbAcr_expr a 24 (by decide) sE iE

private theorem stepApbAcr_4 (a sE iE) :
    (stepApbAcr (var := QType.interp) (fn := QType.interpFn) { addr := a, dw := 4 } sE iE).interp =
    (ApbAcrState.toQ 4
      (updAcr iE.interp.1 (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
        (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
        (ApbSlaveIn.ofQ iE.interp.2.1).pwdata (ApbAcrState.ofQ 4 sE.interp)),
     (rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
        (BitVec.ofNat 12 a) (ApbAcrState.ofQ 4 sE.interp).sfrdatarr,
      (ApbAcrState.ofQ 4 sE.interp).sfrdatarr, (ApbAcrState.ofQ 4 sE.interp).ar, ())) :=
  stepApbAcr_expr a 4 (by decide) sE iE

private theorem stepApbAsr_32 (a sE iE) :
    (stepApbAsr (var := QType.interp) (fn := QType.interpFn)
      { addr := a, dw := 32, srmask := 0xffffffff } sE iE).interp =
    (ApbAsrState.toQ 32
      (updAsr iE.interp.1 (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1))
        (isApbWr (ApbSlaveIn.ofQ iE.interp.2.1) iE.interp.2.2.1)
        (ApbSlaveIn.ofQ iE.interp.2.1).paddr (BitVec.ofNat 12 a)
        (ApbSlaveIn.ofQ iE.interp.2.1).pwdata (ApbAsrState.ofQ 32 sE.interp)),
     (rdReg (isApbRd (ApbSlaveIn.ofQ iE.interp.2.1)) (ApbSlaveIn.ofQ iE.interp.2.1).paddr
        (BitVec.ofNat 12 a) iE.interp.2.2.2.1, (ApbAsrState.ofQ 32 sE.interp).ar, ())) :=
  stepApbAsr_expr a 32 (by decide) sE iE

/-- Exact denotational bridge for Group 1 (`mainGrpCoreFifoFn`). -/
theorem evalQFns_mainGrpCoreFifo (st : MainCoreFifoState) (inp : MainCoreFifoIn) :
    evalQFns mainGrpCoreFifoFn (MainCoreFifoState.toQ st, MainCoreFifoIn.toQ inp) =
    (MainCoreFifoState.toQ (pureMainCoreFifoStep st inp).1,
     MainCoreFifoOut.toQ (pureMainCoreFifoStep st inp).2) := by
  rcases st with ⟨⟨cReg, cSc, cAr⟩, cfginfo, config, flevel, txf, rxf,
    elevel, etype, ⟨esD, esA⟩, ⟨ecD, ecA⟩, evStat, extclk, ⟨fcD, fcA⟩⟩
  rcases qvec4_cases txf with ⟨⟨t0D, t0A⟩, ⟨t1D, t1A⟩, ⟨t2D, t2A⟩, ⟨t3D, t3A⟩, rfl⟩
  rcases qvec4_cases rxf with ⟨⟨r0D, r0A⟩, ⟨r1D, r1A⟩, ⟨r2D, r2A⟩, ⟨r3D, r3A⟩, rfl⟩
  rcases inp with ⟨rn, ⟨ps, pa, pe, pw, wd⟩, ack, pFl, fdout, pEvStat⟩
  rcases qvec4_cases pFl with ⟨fl0, fl1, fl2, fl3, rfl⟩
  rcases qvec4_cases fdout with ⟨fd0, fd1, fd2, fd3, rfl⟩
  dsimp only [evalQFns, mainGrpCoreFifoFn, pureMainCoreFifoStep,
    MainCoreFifoState.toQ, MainCoreFifoIn.toQ, MainCoreFifoOut.toQ,
    QFns.interp, QEExpr.interp]
  simp only [stepApbAc2r_expr, stepApbSr_32, stepApbSr_16, stepApbCr_32, stepApbCr_24,
    stepApbCr_10, stepApbAcr_32, stepApbAcr_24, stepApbAcr_4, stepApbAsr_32]
  dsimp only [MainCoreFifoState.qtype, MainCoreFifoIn.qtype, MainCoreFifoOut.qtype,
    ApbCrIn.qtype, ApbAc2rIn.qtype, ApbSrIn.qtype, ApbSfr2WordState.qtype,
    ApbAcrState.qtype, ApbAsrState.qtype, ApbAc2rState.qtype, ApbSlaveIn.qtype,
    ApbSlaveIn.toQ, ApbSlaveIn.ofQ, ApbAc2rState.toQ, ApbAc2rState.ofQ,
    ApbAcrState.toQ, ApbAcrState.ofQ, ApbAsrState.toQ, ApbAsrState.ofQ,
    QExpr.interp, QExpr.bfalse, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QVec.qvecMap, QVec.getD, QVec.modify]
  simp only [bv2_toNat_0, bv2_toNat_1, bv2_toNat_2, bv2_toNat_3,
    bv3_toNat_0, bv3_toNat_1, bv3_toNat_2, bv3_toNat_3, bv3_toNat_4, bv3_toNat_5,
    QVec.getD, BitVec.cast_eq]
  rfl

/-- Exact denotational bridge for Group 2 (`mainGrpQdivIoIrqFn`). -/
theorem evalQFns_mainGrpQdivIoIrq (st : MainQdivIoIrqState) (inp : MainQdivIoIrqIn) :
    evalQFns mainGrpQdivIoIrqFn (MainQdivIoIrqState.toQ st, MainQdivIoIrqIn.toQ inp) =
    (MainQdivIoIrqState.toQ (pureMainQdivIoIrqStep st inp).1,
     MainQdivIoIrqOut.toQ (pureMainQdivIoIrqStep st inp).2) := by
  rcases st with ⟨qdiv, sb, oe, oo, oi, irqmask, ie, po, pe, dbg⟩
  rcases qvec4_cases qdiv with ⟨q0, q1, q2, q3, rfl⟩
  rcases qvec4_cases irqmask with ⟨m0, m1, m2, m3, rfl⟩
  rcases qvec4_cases dbg with ⟨d0, d1, d2, d3, rfl⟩
  rcases inp with ⟨rn, apbs, gOut, gDir, trap, dbgPc⟩
  rcases qvec4_cases dbgPc with ⟨pc0, pc1, pc2, pc3, rfl⟩
  dsimp only [evalQFns, mainGrpQdivIoIrqFn, pureMainQdivIoIrqStep,
    MainQdivIoIrqState.toQ, MainQdivIoIrqIn.toQ, MainQdivIoIrqOut.toQ,
    QFns.interp, QEExpr.interp]
  simp only [stepApbCr_32, stepApbCr_4, stepApbSr_32, stepApbSr_13]
  dsimp only [MainQdivIoIrqState.qtype, MainQdivIoIrqIn.qtype, MainQdivIoIrqOut.qtype,
    ApbCrIn.qtype, ApbSrIn.qtype, ApbSfr2WordState.qtype, ApbSlaveIn.qtype,
    ApbSlaveIn.toQ, ApbSlaveIn.ofQ,
    QExpr.interp, QExpr.bfalse, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QVec.qvecMap, QVec.getD, QVec.modify]
  simp only [bv2_toNat_0, bv2_toNat_1, bv2_toNat_2, bv2_toNat_3, QVec.getD]
  rfl

/-- Exact denotational bridge for Group 3 (`mainGrpDmaFilterFn`). -/
theorem evalQFns_mainGrpDmaFilter (st : MainDmaFilterState) (inp : MainDmaFilterIn) :
    evalQFns mainGrpDmaFilterFn (MainDmaFilterState.toQ st, MainDmaFilterIn.toQ inp) =
    (MainDmaFilterState.toQ (pureMainDmaFilterStep st inp).1,
     MainDmaFilterOut.toQ (pureMainDmaFilterStep st inp).2) := by
  rcases st with ⟨mg, pg, dmareqMap, dmareqStat, filterBase, filterBounds⟩
  rcases qvec6_cases dmareqMap with ⟨dm0, dm1, dm2, dm3, dm4, dm5, rfl⟩
  rcases qvec6_cases dmareqStat with ⟨ds0, ds1, ds2, ds3, ds4, ds5, rfl⟩
  rcases qvec4_cases filterBase with ⟨fb0, fb1, fb2, fb3, rfl⟩
  rcases qvec4_cases filterBounds with ⟨fn0, fn1, fn2, fn3, rfl⟩
  rcases inp with ⟨rn, apbs, srEvstat⟩
  rcases qvec6_cases srEvstat with ⟨e0, e1, e2, e3, e4, e5, rfl⟩
  dsimp only [evalQFns, mainGrpDmaFilterFn, pureMainDmaFilterStep,
    MainDmaFilterState.toQ, MainDmaFilterIn.toQ, MainDmaFilterOut.toQ,
    QFns.interp, QEExpr.interp]
  simp only [stepApbCr_32, stepApbCr_20]
  rw [stepApbCrMulti6_expr addrDmareqMap _ _ dm0 dm1 dm2 dm3 dm4 dm5 rn apbs rfl rfl]
  rw [stepApbSrMulti6_expr addrDmareqStat _ _ ds0 ds1 ds2 ds3 ds4 ds5 e0 e1 e2 e3 e4 e5 rn apbs
        rfl rfl]
  dsimp only [MainDmaFilterState.qtype, MainDmaFilterIn.qtype, MainDmaFilterOut.qtype,
    ApbCrIn.qtype, ApbSrMultiIn.qtype, ApbSfr2WordState.qtype, ApbSfr2MultiState.qtype,
    ApbSlaveIn.qtype, ApbSlaveIn.toQ, ApbSlaveIn.ofQ,
    QExpr.interp, QExpr.bfalse, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QVec.qvecMap, QVec.getD, QVec.modify]
  simp only [bv2_toNat_0, bv2_toNat_1, bv2_toNat_2, bv2_toNat_3, QVec.getD]
  rfl

private theorem stepApbSfr2Word_cr_32
    (sE : QExpr QType.interp QType.interpFn (ApbSfr2WordState.qtype 32))
    (iE : QExpr QType.interp QType.interpFn (ApbSfr2WordIn.qtype 32)) :
    let st := sE.interp.1
    let rn := iE.interp.1
    let apbs := ApbSlaveIn.ofQ iE.interp.2.1
    let lock := iE.interp.2.2.1
    let addr := iE.interp.2.2.2.1
    (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn) 32 0 0xffffffff 0 sE iE).interp =
    ((updReg rn (isApbWr apbs lock) apbs.paddr addr apbs.pwdata st, ()),
     (if isApbRd apbs && (apbs.paddr == addr) then st else 0#32, st, ())) := by
  rcases hS : sE.interp with ⟨st, ⟨⟩⟩
  rcases hI : iE.interp with ⟨rn, ⟨ps, pa, pe, pw, wd, ⟨⟩⟩, lock, addr, sr, fr, ⟨⟩⟩
  change (stepApbSfr2Word 32 0 0xffffffff 0 (.var sE.interp) (.var iE.interp)).interp = _
  rw [hS, hI]
  exact stepApbSfr2Word_cr_var 32 (by decide) st rn ⟨ps, pa, pe, pw, wd⟩ lock addr sr fr

private theorem stepApbSfr2Word_sr_32
    (sE : QExpr QType.interp QType.interpFn (ApbSfr2WordState.qtype 32))
    (iE : QExpr QType.interp QType.interpFn (ApbSfr2WordIn.qtype 32)) :
    let st := sE.interp.1
    let rn := iE.interp.1
    let apbs := ApbSlaveIn.ofQ iE.interp.2.1
    let lock := iE.interp.2.2.1
    let addr := iE.interp.2.2.2.1
    let sr := iE.interp.2.2.2.2.1
    (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn)
      32 0 0xffffffff 0xffffffff sE iE).interp =
    ((updReg rn (isApbWr apbs lock) apbs.paddr addr apbs.pwdata st, ()),
     (if isApbRd apbs && (apbs.paddr == addr) then sr else 0#32, st, ())) := by
  rcases hS : sE.interp with ⟨st, ⟨⟩⟩
  rcases hI : iE.interp with ⟨rn, ⟨ps, pa, pe, pw, wd, ⟨⟩⟩, lock, addr, sr, fr, ⟨⟩⟩
  change (stepApbSfr2Word 32 0 0xffffffff 0xffffffff (.var sE.interp) (.var iE.interp)).interp = _
  rw [hS, hI]
  exact stepApbSfr2Word_sr_var 32 (by decide) st rn ⟨ps, pa, pe, pw, wd⟩ lock addr sr fr

private theorem stepApbSfrop2_expr
    (iE : QExpr QType.interp QType.interpFn ApbSfrop2In.qtype) :
    let apbs := ApbSlaveIn.ofQ iE.interp.1
    let lock := iE.interp.2.1
    let addr := iE.interp.2.2.1
    (stepApbSfrop2 (var := QType.interp) (fn := QType.interpFn) iE).interp =
    (BitVec.ofBool (isApbRd apbs && (apbs.paddr == addr)),
     BitVec.ofBool (isApbWr apbs lock && (apbs.paddr == addr)), ()) := by
  rcases hI : iE.interp with ⟨⟨ps, pa, pe, pw, wd, ⟨⟩⟩, lock, addr, ⟨⟩⟩
  change (stepApbSfrop2 (.var iE.interp)).interp = _
  rw [hI]
  exact stepApbSfrop2_var ⟨ps, pa, pe, pw, wd⟩ lock addr

/-- Exact denotational bridge for `aliasSfrBankStepFn` (dynamic `page : BitVec 2`). -/
theorem evalQFns_aliasSfrBank (page : BitVec 2) (st : AliasSfrState) (inp : AliasSfrIn) :
    let dynIn : AliasSfrDynIn :=
      { page := page, resetn := inp.resetn, apbsFifo := inp.apbsFifo,
        pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout,
        pclkEventStatus := inp.pclkEventStatus }
    evalQFns aliasSfrBankStepFn (AliasSfrState.toQ st, AliasSfrDynIn.toQ dynIn) =
    (AliasSfrState.toQ (pureAliasSfrStep page st inp).1,
     AliasSfrOut.toQ (pureAliasSfrStep page st inp).2) := by
  rcases st with ⟨fl, ⟨txD, txA⟩, ⟨rxD, rxA⟩, ⟨esD, esA⟩, ⟨ecD, ecA⟩, evStat⟩
  rcases inp with ⟨rn, ⟨ps, pa, pe, pw, wd⟩, pFl, fdout, pEvStat⟩
  rcases qvec4_cases pFl with ⟨fl0, fl1, fl2, fl3, rfl⟩
  dsimp only [evalQFns, aliasSfrBankStepFn, pureAliasSfrStep,
    AliasSfrState.toQ, AliasSfrDynIn.toQ, AliasSfrOut.toQ, ApbAcrState.toQ, ApbAsrState.toQ,
    ApbSlaveOut.toQ, qApbSlaveOut, QFns.interp, QEExpr.interp]
  simp only [stepApbSr_32, stepApbSr_16, stepApbAcr_24,
    stepApbSfr2Word_cr_32, stepApbSfr2Word_sr_32, stepApbSfrop2_expr]
  dsimp only [AliasSfrState.qtype, AliasSfrDynIn.qtype, AliasSfrOut.qtype,
    ApbCrIn.qtype, ApbSrIn.qtype, ApbSfr2WordState.qtype, ApbSfr2WordIn.qtype,
    ApbSfrop2In.qtype, ApbAcrState.qtype, ApbAsrState.qtype, ApbSlaveIn.qtype, ApbSlaveOut.qtype,
    ApbSlaveIn.toQ, ApbSlaveIn.ofQ, ApbAcrState.toQ, ApbAcrState.ofQ,
    QExpr.interp, QExpr.bfalse, QExpr.btrue, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QVec.qvecMap, QVec.getD, QVec.modify]
  simp only [bv2_toNat_0, bv2_toNat_1, bv2_toNat_2, bv2_toNat_3, QVec.getD,
    updAcr, updAsr, rdReg, BitVec.setWidth_eq, BitVec.cast_eq, bv1_ofBool_ne_zero]
  rfl

private theorem mainGrpCoreFifo_call
    (arg : (MainCoreFifoState.qtype.pair MainCoreFifoIn.qtype).interp)
    (st : MainCoreFifoState) (inp : MainCoreFifoIn)
    (h : arg = (MainCoreFifoState.toQ st, MainCoreFifoIn.toQ inp)) :
    (mainGrpCoreFifoFn QType.interp QType.interpFn).interp arg =
    (MainCoreFifoState.toQ (pureMainCoreFifoStep st inp).1,
     MainCoreFifoOut.toQ (pureMainCoreFifoStep st inp).2) := by
  rw [h]; exact evalQFns_mainGrpCoreFifo st inp

private theorem mainGrpQdivIoIrq_call
    (arg : (MainQdivIoIrqState.qtype.pair MainQdivIoIrqIn.qtype).interp)
    (st : MainQdivIoIrqState) (inp : MainQdivIoIrqIn)
    (h : arg = (MainQdivIoIrqState.toQ st, MainQdivIoIrqIn.toQ inp)) :
    (mainGrpQdivIoIrqFn QType.interp QType.interpFn).interp arg =
    (MainQdivIoIrqState.toQ (pureMainQdivIoIrqStep st inp).1,
     MainQdivIoIrqOut.toQ (pureMainQdivIoIrqStep st inp).2) := by
  rw [h]; exact evalQFns_mainGrpQdivIoIrq st inp

private theorem mainGrpDmaFilter_call
    (arg : (MainDmaFilterState.qtype.pair MainDmaFilterIn.qtype).interp)
    (st : MainDmaFilterState) (inp : MainDmaFilterIn)
    (h : arg = (MainDmaFilterState.toQ st, MainDmaFilterIn.toQ inp)) :
    (mainGrpDmaFilterFn QType.interp QType.interpFn).interp arg =
    (MainDmaFilterState.toQ (pureMainDmaFilterStep st inp).1,
     MainDmaFilterOut.toQ (pureMainDmaFilterStep st inp).2) := by
  rw [h]; exact evalQFns_mainGrpDmaFilter st inp

private theorem aliasSfrBank_call
    (arg : (AliasSfrState.qtype.pair AliasSfrDynIn.qtype).interp)
    (page : BitVec 2) (st : AliasSfrState) (inp : AliasSfrIn)
    (h : arg = (AliasSfrState.toQ st,
      AliasSfrDynIn.toQ (AliasSfrDynIn.mk page inp.resetn inp.apbsFifo
        inp.pclkRegfifoLevel inp.fdout inp.pclkEventStatus))) :
    (aliasSfrBankStepFn QType.interp QType.interpFn).interp arg =
    (AliasSfrState.toQ (pureAliasSfrStep page st inp).1,
     AliasSfrOut.toQ (pureAliasSfrStep page st inp).2) := by
  rw [h]; exact evalQFns_aliasSfrBank page st inp

/-- Exact denotational bridge for `qBioMainSfrBank`. -/
theorem qBioMainSfrBank_stepFn_eq (st : MainSfrState) (inp : MainSfrIn) :
    qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ inp) =
    (MainSfrState.toQ (pureMainSfrStep st inp).1,
     MainSfrOut.toQ (pureMainSfrStep st inp).2) := by
  dsimp only [QSeqModule.stepFn, qBioMainSfrBank, mkSeq, mainSfrBankStepFn]
  simp only [bindQFns_interp]
  let i1 : MainCoreFifoIn :=
    { resetn := inp.resetn, apbs := inp.apbs, ctlActionSyncAck := inp.ctlActionSyncAck,
      pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout,
      pclkEventStatus := inp.pclkEventStatus }
  let i2 : MainQdivIoIrqIn :=
    { resetn := inp.resetn, apbs := inp.apbs, gpioOut := inp.gpioOut,
      gpioDir := inp.gpioDir, trap := inp.trap, dbgPc := inp.dbgPc }
  let i3 : MainDmaFilterIn :=
    { resetn := inp.resetn, apbs := inp.apbs, srEvstat := inp.srEvstat }
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QExpr.bfalse, QExpr.btrue,
    QUnop.interp, QBinop.interp, qApbSlaveOut, pureMainSfrStep]
  rw [mainGrpCoreFifo_call _ st.coreFifo i1]
  · rw [mainGrpQdivIoIrq_call _ st.qdivIoIrq i2]
    · rw [mainGrpDmaFilter_call _ st.dmaFilter i3]
      · rfl
      · rfl
    · rfl
  · rfl

private theorem mainSfrBank_call
    (arg : (MainSfrState.qtype.pair MainSfrIn.qtype).interp)
    (st : MainSfrState) (inp : MainSfrIn)
    (h : arg = (MainSfrState.toQ st, MainSfrIn.toQ inp)) :
    (mainSfrBankStepFn QType.interp QType.interpFn).interp arg =
    (MainSfrState.toQ (pureMainSfrStep st inp).1,
     MainSfrOut.toQ (pureMainSfrStep st inp).2) := by
  rw [h]; exact qBioMainSfrBank_stepFn_eq st inp

/-- Exact denotational bridge for `qBioAliasSfrBank`. -/
theorem qBioAliasSfrBank_stepFn_eq (page : Fin 4) (st : AliasSfrState) (inp : AliasSfrIn) :
    (qBioAliasSfrBank page).stepFn (AliasSfrState.toQ st) (AliasSfrIn.toQ inp) =
    (AliasSfrState.toQ (pureAliasSfrStep (BitVec.ofNat 2 page.1) st inp).1,
     AliasSfrOut.toQ (pureAliasSfrStep (BitVec.ofNat 2 page.1) st inp).2) := by
  dsimp only [QSeqModule.stepFn, qBioAliasSfrBank, mkSeq]
  simp only [bindQFns_interp]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  exact aliasSfrBank_call _ (BitVec.ofNat 2 page.1) st inp rfl

/-- Exact denotational bridge for the combined 5-port bank `qBioSfrBank`. -/
theorem qBioSfrBank_stepFn_eq (st : BioSfrBankState) (inp : BioSfrBankIn) :
    qBioSfrBank.stepFn (BioSfrBankState.toQ st) (BioSfrBankIn.toQ inp) =
    (BioSfrBankState.toQ (pureBioSfrBankStep st inp).1,
     BioSfrBankOut.toQ (pureBioSfrBankStep st inp).2) := by
  rcases st with ⟨mSt, pages⟩
  rcases qvec4_cases pages with ⟨p0, p1, p2, p3, rfl⟩
  rcases inp with ⟨rn, apbs, apbsFifo, ack, pFl, fdout, pEv, gO, gD, tr, pc, ev⟩
  rcases qvec4_cases apbsFifo with ⟨af0, af1, af2, af3, rfl⟩
  rcases qvec4_cases fdout with ⟨fd0, fd1, fd2, fd3, rfl⟩
  dsimp only [QSeqModule.stepFn, qBioSfrBank, mkSeq, bioSfrBankStepFn]
  simp only [bindQFns_interp]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    pureBioSfrBankStep]
  rw [mainSfrBank_call _ mSt
    { resetn := rn, apbs := apbs, ctlActionSyncAck := ack, pclkRegfifoLevel := pFl,
      fdout := .cons fd0 (.cons fd1 (.cons fd2 (.cons fd3 .nil))),
      pclkEventStatus := pEv, gpioOut := gO, gpioDir := gD, trap := tr, dbgPc := pc,
      srEvstat := ev }]
  · rw [aliasSfrBank_call _ 0#2 p0
      { resetn := rn, apbsFifo := af0, pclkRegfifoLevel := pFl, fdout := fd0,
        pclkEventStatus := pEv }]
    · rw [aliasSfrBank_call _ 1#2 p1
        { resetn := rn, apbsFifo := af1, pclkRegfifoLevel := pFl, fdout := fd1,
          pclkEventStatus := pEv }]
      · rw [aliasSfrBank_call _ 2#2 p2
          { resetn := rn, apbsFifo := af2, pclkRegfifoLevel := pFl, fdout := fd2,
            pclkEventStatus := pEv }]
        · rw [aliasSfrBank_call _ 3#2 p3
            { resetn := rn, apbsFifo := af3, pclkRegfifoLevel := pFl, fdout := fd3,
              pclkEventStatus := pEv }]
          · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs

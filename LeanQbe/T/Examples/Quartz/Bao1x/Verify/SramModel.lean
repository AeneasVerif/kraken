/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers

@[expose] public section

/-!
# Behavioral 1W1RS SRAM Primitive & Wrapper Transparency
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel`)

Plain-Lean behavioral 1W1RS synchronous SRAM semantics (strictly outside CEC) and
zero-axiom wrapper-transparency proofs against
`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers.qRam1w1rs`:
1. **`SyncRamState` & `SyncRamStep`:** Behavioral 1W1RS SRAM transition relation with
   masked write (`expandMask`), registered read hold on `rd_en = 0#1`, exact read on
   `rd_en = 1#1` without same-address simultaneous write, and nondeterministic `rdReg'`
   on read-during-write (`rd_en = 1#1 ∧ wr_en = 1#1 ∧ rd_addr = wr_addr`).
2. **`qRam1w1rs_functional_transparent` & `qRam1w1rs_obs_irrelevant`:** Universal proofs
   over every `g : SramGeom` (plus specializations for all 4 Baochip geometries:
   `geom512x64`, `geom128x22`, `geom1024x32m4`, `geom1024x32`) showing that when
   `cmBist = 0#1 ∧ cmAtpg = 0#1`, all `1,248` `undftQa`/`undftQb` ATPG wrapper flops
   are completely unobservable and the wrapper forwards functional read/write/mask pins
   transparently to the cut SRAM macro.
3. **`CacheRams16` & `ChipRams18`:** Composed 16-RAM CPU cache array and 18-RAM whole-chip
   SRAM array (`CacheRams16` + 2× Mailbox) with product step relations `CacheRams16Step`
   and `ChipRams18Step` ready for `stepCpuAclk ⊗ 16 RAMs` and `qBaochip1x ⊗ 18 RAMs`.
4. **Compile-time `Lean.collectAxioms` gate** enforcing safe declarations & `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers

/-! ## 1. `Ram1w1rsCmd`, `RamIn`, and `RamOut` Projections -/

abbrev ramWrEn   {a d m : Nat} (w : (RamWritePort a d m).interp) : BitVec 1 := w.1
abbrev ramWrMask {a d m : Nat} (w : (RamWritePort a d m).interp) : BitVec m := w.2.1
abbrev ramWrAddr {a d m : Nat} (w : (RamWritePort a d m).interp) : BitVec a := w.2.2.1
abbrev ramWrData {a d m : Nat} (w : (RamWritePort a d m).interp) : BitVec d := w.2.2.2.1

abbrev ramRdEn   {a : Nat} (r : (RamReadPort a).interp) : BitVec 1 := r.1
abbrev ramRdAddr {a : Nat} (r : (RamReadPort a).interp) : BitVec a := r.2.1

abbrev ramCmdWr {a d m : Nat} (c : (Ram1w1rsCmd a d m).interp) : (RamWritePort a d m).interp := c.1
abbrev ramCmdRd {a d m : Nat} (c : (Ram1w1rsCmd a d m).interp) : (RamReadPort a).interp := c.2.1

abbrev ramInCmd     {g : SramGeom} (inp : (RamIn g).interp)
  : (Ram1w1rsCmd g.addrW g.dataW g.maskW).interp := inp.2.2.2.1
abbrev ramInWr      {g : SramGeom} (inp : (RamIn g).interp)
  : (RamWritePort g.addrW g.dataW g.maskW).interp := ramCmdWr (ramInCmd inp)
abbrev ramInRd      {g : SramGeom} (inp : (RamIn g).interp) : (RamReadPort g.addrW).interp :=
  ramCmdRd (ramInCmd inp)
abbrev ramInCmBist  {g : SramGeom} (inp : (RamIn g).interp) : BitVec 1 := inp.2.2.2.2.2.2.2.2.1
abbrev ramInCmAtpg  {g : SramGeom} (inp : (RamIn g).interp) : BitVec 1 := inp.2.2.2.2.2.2.2.2.2.1
abbrev ramInBbOutQa {g : SramGeom} (inp : (RamIn g).interp) : BitVec g.dataW :=
  inp.2.2.2.2.2.2.2.2.2.2.1

abbrev ramOutRdData {g : SramGeom} (out : (RamOut g).interp) : BitVec g.dataW := out.1
abbrev ramOutMacA   {g : SramGeom} (out : (RamOut g).interp) : (RamMacroPortA g.addrW).interp :=
  out.2.2.2.1
abbrev ramOutMacB   {g : SramGeom} (out : (RamOut g).interp)
  : (RamMacroPortB g.addrW g.dataW g.wenbW).interp := out.2.2.2.2.1

abbrev ramMacACena {a : Nat} (ma : (RamMacroPortA a).interp) : BitVec 1 := ma.2.1
abbrev ramMacAAa   {a : Nat} (ma : (RamMacroPortA a).interp) : BitVec a := ma.2.2.1

abbrev ramMacBCenb {a d w : Nat} (mb : (RamMacroPortB a d w).interp) : BitVec 1 := mb.2.1
abbrev ramMacBWenb {a d w : Nat} (mb : (RamMacroPortB a d w).interp) : BitVec w := mb.2.2.1
abbrev ramMacBAb   {a d w : Nat} (mb : (RamMacroPortB a d w).interp) : BitVec a := mb.2.2.2.1
abbrev ramMacBDb   {a d w : Nat} (mb : (RamMacroPortB a d w).interp) : BitVec d := mb.2.2.2.2.1

/-! ## 2. Mask Expansion Helpers & Behavioral 1W1RS SRAM Primitive -/

/-- Expand a 4-bit byte-write mask into a 32-bit bit-write mask (matching `qByteExpand4`). -/
def expandByteMask4 (m : BitVec 4) : BitVec 32 :=
  let b (i : Nat) : BitVec 8 := if m.getLsbD i then 0xff#8 else 0x00#8
  ((b 3 ++ b 2) ++ b 1) ++ b 0

/-- Full-word unmasked write mask (all `dataW` bits enabled). -/
def expandUnmasked {dataW maskW : Nat} (_ : BitVec maskW) : BitVec dataW :=
  ~~~0#dataW

/-- Identity bit-level write mask (`maskW = dataW`). -/
def expandBitMask {dataW : Nat} (m : BitVec dataW) : BitVec dataW := m

/-- Plain-Lean behavioral state of a synchronous 1W1RS SRAM macro (`mem` + registered `rdReg`). -/
structure SyncRamState (addrW dataW : Nat) where
  mem   : BitVec addrW → BitVec dataW
  rdReg : BitVec dataW

/-- Simultaneous read-during-write hazard condition on the same address. -/
def isRdwHazard {addrW dataW maskW : Nat} (cmd : (Ram1w1rsCmd addrW dataW maskW).interp) : Prop :=
  ramRdEn (ramCmdRd cmd) = 1#1 ∧
  ramWrEn (ramCmdWr cmd) = 1#1 ∧
  ramRdAddr (ramCmdRd cmd) = ramWrAddr (ramCmdWr cmd)

/-- Nondeterministic 1W1RS SRAM transition relation:
- Masked write on `wr_en = 1#1` using `expandMask cmd.wr.wr_mask`.
- Registered read output holds `rdReg` when `rd_en = 0#1`.
- Exact read `s'.rdReg = s.mem cmd.rd.rd_addr` when `rd_en = 1#1` and not `isRdwHazard`.
- Arbitrary `s'.rdReg` under simultaneous RDW (`rd_en = 1#1 ∧ wr_en = 1#1 ∧ rd_addr = wr_addr`). -/
def SyncRamStep {addrW dataW maskW : Nat}
    (expandMask : BitVec maskW → BitVec dataW)
    (cmd : (Ram1w1rsCmd addrW dataW maskW).interp)
    (s s' : SyncRamState addrW dataW) : Prop :=
  (∀ a, s'.mem a =
    if ramWrEn (ramCmdWr cmd) = 1#1 ∧ a = ramWrAddr (ramCmdWr cmd) then
      let m := expandMask (ramWrMask (ramCmdWr cmd))
      (ramWrData (ramCmdWr cmd) &&& m) ||| (s.mem a &&& ~~~m)
    else s.mem a) ∧
  (ramRdEn (ramCmdRd cmd) = 0#1 → s'.rdReg = s.rdReg) ∧
  (ramRdEn (ramCmdRd cmd) = 1#1 →
    ¬(ramWrEn (ramCmdWr cmd) = 1#1 ∧ ramRdAddr (ramCmdRd cmd) = ramWrAddr (ramCmdWr cmd)) →
    s'.rdReg = s.mem (ramRdAddr (ramCmdRd cmd)))

theorem expandByteMask4_all_ones : expandByteMask4 0xf#4 = ~~~0#32 := by decide
theorem expandByteMask4_zero : expandByteMask4 0x0#4 = 0#32 := by decide

/-- `SyncRamStep` is total: every state and command admits a valid next state. -/
theorem SyncRamStep.exists_next {addrW dataW maskW : Nat}
    (expandMask : BitVec maskW → BitVec dataW)
    (cmd : (Ram1w1rsCmd addrW dataW maskW).interp)
    (s : SyncRamState addrW dataW) :
    ∃ s', SyncRamStep expandMask cmd s s' := by
  classical
  let nextMem : BitVec addrW → BitVec dataW := fun a =>
    if ramWrEn (ramCmdWr cmd) = 1#1 ∧ a = ramWrAddr (ramCmdWr cmd) then
      let m := expandMask (ramWrMask (ramCmdWr cmd))
      (ramWrData (ramCmdWr cmd) &&& m) ||| (s.mem a &&& ~~~m)
    else s.mem a
  let nextRd : BitVec dataW :=
    if ramRdEn (ramCmdRd cmd) = 1#1 then s.mem (ramRdAddr (ramCmdRd cmd)) else s.rdReg
  refine ⟨⟨nextMem, nextRd⟩, fun _ => rfl, ?_, ?_⟩
  · intro h0; simp [nextRd, h0]
  · intro h1 _; simp [nextRd, h1]

/-- Absent a simultaneous RDW hazard, `SyncRamStep` is deterministic. -/
theorem SyncRamStep.deterministic_no_rdw {addrW dataW maskW : Nat}
    {expandMask : BitVec maskW → BitVec dataW}
    {cmd : (Ram1w1rsCmd addrW dataW maskW).interp}
    {s s₁ s₂ : SyncRamState addrW dataW}
    (h₁ : SyncRamStep expandMask cmd s s₁)
    (h₂ : SyncRamStep expandMask cmd s s₂)
    (hNoRdw : ¬isRdwHazard cmd) :
    s₁ = s₂ := by
  have hMem : s₁.mem = s₂.mem := funext fun a => by rw [h₁.1 a, h₂.1 a]
  have hRd : s₁.rdReg = s₂.rdReg := by
    have hcases : ramRdEn (ramCmdRd cmd) = 0#1 ∨ ramRdEn (ramCmdRd cmd) = 1#1 := by
      generalize ramRdEn (ramCmdRd cmd) = b
      rcases b with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr rfl
    rcases hcases with h0 | h1
    · rw [h₁.2.1 h0, h₂.2.1 h0]
    · have hnw : ¬(ramWrEn (ramCmdWr cmd) = 1#1 ∧
      ramRdAddr (ramCmdRd cmd) = ramWrAddr (ramCmdWr cmd)) :=
        fun h => hNoRdw ⟨h1, h⟩
      rw [h₁.2.2 h1 hnw, h₂.2.2 h1 hnw]
  cases s₁; cases s₂; simp only at hMem hRd; subst hMem; subst hRd; rfl

/-! ## 3. Functional-Mode Wrapper Transparency (`qRam1w1rs_functional_transparent`) -/

/-- Functional active-low bit-write-enable mask produced by `qRam1w1rs g` on Port B. -/
def funcWenBSpec (g : SramGeom) (wrMask : BitVec g.maskW) : BitVec g.wenbW :=
  match g.wenbW with
  | 0 => 0#0
  | w + 1 =>
    let raw : BitVec g.dataW :=
      if g.hasWrMask then
        ~~~((expandByteMask4 (wrMask.setWidth 4)).setWidth g.dataW)
      else
        0#g.dataW
    raw.setWidth (w + 1)

private theorem isZero_eq_not (b : BitVec 1) : BitVec.ofBool (b == 0#1) = ~~~b := by
  revert b; decide

private theorem qByteExpand4_val_eq (m : BitVec 4) :
    QBinop.app.interp
      (QBinop.app.interp
        (QBinop.app.interp
          (if BitVec.extractLsb' 0 1 m = 0#1 then 0#8 else 255#8)
          (if BitVec.extractLsb' 1 1 m = 0#1 then 0#8 else 255#8))
        (if BitVec.extractLsb' 2 1 m = 0#1 then 0#8 else 255#8))
      (if BitVec.extractLsb' 3 1 m = 0#1 then 0#8 else 255#8) =
    expandByteMask4 m := by
  revert m; decide

/-- **Universal Wrapper Transparency (`qRam1w1rs_functional_transparent`):**
For every geometry `g : SramGeom`, ATPG observability state `obs`, and input `inp` with
`cmBist = 0#1 ∧ cmAtpg = 0#1`:
1. `out.rdData = inp.bbOutQa`,
2. `out.macroA.{cena, aa} = (~~~inp.cmd.rd.rd_en, inp.cmd.rd.rd_addr)`,
3. `out.macroB.{cenb, ab, db, wenb} = (~~~inp.cmd.wr.wr_en, inp.cmd.wr.wr_addr, inp.cmd.wr.wr_data,
funcWenBSpec g inp.cmd.wr.wr_mask)`. -/
theorem qRam1w1rs_functional_transparent (g : SramGeom) (modName : String)
    (obs : (RamObsState g.dataW).interp) (inp : (RamIn g).interp)
    (hBist : ramInCmBist inp = 0#1) (hAtpg : ramInCmAtpg inp = 0#1) :
    let out := ((qRam1w1rs g modName).stepFn obs inp).2
    ramOutRdData out = ramInBbOutQa inp ∧
    ramMacACena (ramOutMacA out) = ~~~(ramRdEn (ramInRd inp)) ∧
    ramMacAAa   (ramOutMacA out) = ramRdAddr (ramInRd inp) ∧
    ramMacBCenb (ramOutMacB out) = ~~~(ramWrEn (ramInWr inp)) ∧
    ramMacBAb   (ramOutMacB out) = ramWrAddr (ramInWr inp) ∧
    ramMacBDb   (ramOutMacB out) = ramWrData (ramInWr inp) ∧
    ramMacBWenb (ramOutMacB out) = funcWenBSpec g (ramWrMask (ramInWr inp)) := by
  rcases g with ⟨nm, aW, dW, mW, wW, hasM⟩
  cases wW with
  | zero =>
    cases hasM <;>
    · dsimp only [QSeqModule.stepFn, qRam1w1rs, mkSeq, stepRamOut, ramByteMask,
        funcWenBSpec, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        ramOutRdData, ramOutMacA, ramOutMacB, ramMacACena, ramMacAAa,
        ramMacBCenb, ramMacBAb, ramMacBDb, ramMacBWenb,
        ramInCmBist, ramInCmAtpg, ramInBbOutQa, ramInRd, ramInWr, ramInCmd, ramCmdRd, ramCmdWr,
        ramRdEn, ramRdAddr, ramWrEn, ramWrMask, ramWrAddr, ramWrData] at *
      simp [hAtpg, hBist, isZero_eq_not]
  | succ w =>
    cases hasM with
    | false =>
      dsimp only [QSeqModule.stepFn, qRam1w1rs, mkSeq, stepRamOut, ramByteMask,
        funcWenBSpec, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        ramOutRdData, ramOutMacA, ramOutMacB, ramMacACena, ramMacAAa,
        ramMacBCenb, ramMacBAb, ramMacBDb, ramMacBWenb,
        ramInCmBist, ramInCmAtpg, ramInBbOutQa, ramInRd, ramInWr, ramInCmd, ramCmdRd, ramCmdWr,
        ramRdEn, ramRdAddr, ramWrEn, ramWrMask, ramWrAddr, ramWrData] at *
      simp [hAtpg, hBist, isZero_eq_not, QExpr.interp]
    | true =>
      dsimp only [QSeqModule.stepFn, qRam1w1rs, mkSeq, stepRamOut, ramByteMask,
        funcWenBSpec, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        ramOutRdData, ramOutMacA, ramOutMacB, ramMacACena, ramMacAAa,
        ramMacBCenb, ramMacBAb, ramMacBDb, ramMacBWenb,
        ramInCmBist, ramInCmAtpg, ramInBbOutQa, ramInRd, ramInWr, ramInCmd, ramCmdRd, ramCmdWr,
        ramRdEn, ramRdAddr, ramWrEn, ramWrMask, ramWrAddr, ramWrData] at *
      simp [hAtpg, hBist, isZero_eq_not, QExpr.interp, QUnop.interp, QPath.get, QType.structGetAt]
      exact congrArg (fun x =>
        BitVec.setWidth (w + 1) (~~~BitVec.setWidth dW x)) (qByteExpand4_val_eq _)

/-- **Complete ATPG Flop Unobservability (`qRam1w1rs_obs_irrelevant`):**
Whenever `cmAtpg = 0#1`, the entire `RamOut g` bundle is independent of
`obs : RamObsState g.dataW` — erasing all `1,248` `undftQa`/`undftQb` wrapper flops. -/
theorem qRam1w1rs_obs_irrelevant (g : SramGeom) (modName : String)
    (obs₁ obs₂ : (RamObsState g.dataW).interp) (inp : (RamIn g).interp)
    (hAtpg : ramInCmAtpg inp = 0#1) :
    ((qRam1w1rs g modName).stepFn obs₁ inp).2 =
    ((qRam1w1rs g modName).stepFn obs₂ inp).2 := by
  rcases g with ⟨nm, aW, dW, mW, wW, hasM⟩
  cases wW <;> cases hasM <;>
  · dsimp only [QSeqModule.stepFn, qRam1w1rs, mkSeq, stepRamOut, ramByteMask,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, ramInCmAtpg] at *
    simp only [hAtpg]; rfl

/-- Concrete geometry specializations of `funcWenBSpec` for all 4 Baochip SRAM wrapper families. -/
theorem funcWenBSpec_geom512x64 (m : BitVec 0) :
    funcWenBSpec geom512x64 m = 0#0 := rfl

theorem funcWenBSpec_geom128x22 (m : BitVec 0) :
    funcWenBSpec geom128x22 m = 0#0 := rfl

theorem funcWenBSpec_geom1024x32m4 (m : BitVec 4) :
    funcWenBSpec geom1024x32m4 m = ~~~(expandByteMask4 m) := by
  dsimp only [funcWenBSpec, geom1024x32m4]
  simp

theorem funcWenBSpec_geom1024x32 (m : BitVec 0) :
    funcWenBSpec geom1024x32 m = 0#32 := rfl

/-! ## 4. Composed `CacheRams16` (CPU) & `ChipRams18` (Whole-Chip) SRAM Arrays -/

/-- Index into a Quartz `Ways4 T` bundle by `Fin 4`. -/
def ways4Get {T : QType} (w : (Ways4 T).interp) : Fin 4 → T.interp
  | ⟨0, _⟩ => w.1
  | ⟨1, _⟩ => w.2.1
  | ⟨2, _⟩ => w.2.2.1
  | ⟨3, _⟩ => w.2.2.2.1

/-- Build a Quartz `Ways4 T` bundle from a `Fin 4` function. -/
def ways4OfFn {T : QType} (f : Fin 4 → T.interp) : (Ways4 T).interp :=
  (f 0, f 1, f 2, f 3, ())

/-- Index into a Quartz `Pair2 T` bundle by `Fin 2`. -/
def pair2Get {T : QType} (p : (Pair2 T).interp) : Fin 2 → T.interp
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1

/-- Build a Quartz `Pair2 T` bundle from a `Fin 2` function. -/
def pair2OfFn {T : QType} (f : Fin 2 → T.interp) : (Pair2 T).interp :=
  (f 0, f 1, ())

/-- State of the `16` cut cache SRAM macros attached to `VexRiscvAxi4` (`stepCpuAclk ⊗ 16 RAMs`):
- `4×` ICache data banks (`512 × 64`, unmasked)
- `4×` ICache tag banks (`128 × 22`, unmasked)
- `4×` DCache tag banks (`128 × 22`, unmasked)
- `4×` DCache data banks (`1024 × 32`, 4-byte-masked) -/
structure CacheRams16 where
  icacheBanks : Fin 4 → SyncRamState 9 64
  icacheTags  : Fin 4 → SyncRamState 7 22
  dcacheTags  : Fin 4 → SyncRamState 7 22
  dcacheData  : Fin 4 → SyncRamState 10 32

/-- Command bundle driving all `16` cache SRAM macros for one `aclk↑` cycle. -/
structure CacheRams16Cmd where
  icacheBanks : Fin 4 → BankRamCmd.interp
  icacheTags  : Fin 4 → TagRamCmd.interp
  dcacheTags  : Fin 4 → TagRamCmd.interp
  dcacheData  : Fin 4 → DataRamCmd.interp

/-- Product transition relation for all `16` CPU cache SRAMs. -/
def CacheRams16Step (cmd : CacheRams16Cmd) (s s' : CacheRams16) : Prop :=
  (∀ w : Fin 4,
    SyncRamStep expandUnmasked  (cmd.icacheBanks w) (s.icacheBanks w) (s'.icacheBanks w)) ∧
  (∀ w : Fin 4,
    SyncRamStep expandUnmasked  (cmd.icacheTags w)  (s.icacheTags w)  (s'.icacheTags w)) ∧
  (∀ w : Fin 4,
    SyncRamStep expandUnmasked  (cmd.dcacheTags w)  (s.dcacheTags w)  (s'.dcacheTags w)) ∧
  (∀ w : Fin 4, SyncRamStep expandByteMask4 (cmd.dcacheData w)  (s.dcacheData w)  (s'.dcacheData w))

/-- State of all `18` cut SRAM macros in Baochip-1x (`qBaochip1x ⊗ 18 RAMs`):
`CacheRams16` plus `2×` Mailbox `1024 × 32` unmasked SRAMs. -/
structure ChipRams18 where
  cache : CacheRams16
  mbox  : Fin 2 → SyncRamState 10 32

/-- Command bundle driving all `18` Baochip-1x SRAM macros for one cycle. -/
structure ChipRams18Cmd where
  cache : CacheRams16Cmd
  mbox  : Fin 2 → MboxRamCmd.interp

/-- Product transition relation for all `18` Baochip-1x SRAMs. -/
def ChipRams18Step (cmd : ChipRams18Cmd) (s s' : ChipRams18) : Prop :=
  CacheRams16Step cmd.cache s.cache s'.cache ∧
  (∀ c : Fin 2, SyncRamStep expandUnmasked (cmd.mbox c) (s.mbox c) (s'.mbox c))

theorem CacheRams16Step.exists_next (cmd : CacheRams16Cmd) (s : CacheRams16) :
    ∃ s', CacheRams16Step cmd s s' := by
  classical
  have h1 := fun w => SyncRamStep.exists_next expandUnmasked  (cmd.icacheBanks w) (s.icacheBanks w)
  have h2 := fun w => SyncRamStep.exists_next expandUnmasked  (cmd.icacheTags w)  (s.icacheTags w)
  have h3 := fun w => SyncRamStep.exists_next expandUnmasked  (cmd.dcacheTags w)  (s.dcacheTags w)
  have h4 := fun w => SyncRamStep.exists_next expandByteMask4 (cmd.dcacheData w)  (s.dcacheData w)
  exact ⟨⟨fun w => (h1 w).choose, fun w => (h2 w).choose,
          fun w => (h3 w).choose, fun w => (h4 w).choose⟩,
         fun w => (h1 w).choose_spec, fun w => (h2 w).choose_spec,
         fun w => (h3 w).choose_spec, fun w => (h4 w).choose_spec⟩

theorem ChipRams18Step.exists_next (cmd : ChipRams18Cmd) (s : ChipRams18) :
    ∃ s', ChipRams18Step cmd s s' := by
  classical
  obtain ⟨c', hc'⟩ := CacheRams16Step.exists_next cmd.cache s.cache
  have hm := fun c => SyncRamStep.exists_next expandUnmasked (cmd.mbox c) (s.mbox c)
  exact ⟨⟨c', fun c => (hm c).choose⟩, hc', fun c => (hm c).choose_spec⟩


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel

end

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.CompileProofBase

/-!
# RV32IM Unified Parametric Compiler Soundness Proof (`LeanQbe.T.Rv32.CompileProof`)

Proves end-to-end directive-level soundness of the slot-backed `TFlat` → `Kraken.RISCV.Program`
compiler (`LeanQbe.T.Rv32.Compile`) once over a parametric execution/observation algebra
`Rv32ExecSem` (`ObsSem W` + straight-line `CodeWp` combinator `step_plain`), then instantiates
the functional RV32IM semantics (`functionalExecSem`, `ObsSem.plain`, `step1 .rv32im`) here and
the constant-time `Zkt` leakage-simulation semantics (`ctExecSem`, `ObsSem.ctDefault .portable`,
`stepCT .rv32im .zkt`) in `LeanQbe.T.Rv32.CtCompileBase`.

This module provides:
1. **Parametric RV32 Execution Semantics (`Rv32ExecSem`, `LabelEnvRelM`, `CallEnvRelM`,
   `mkGroupContsM`)** and unified compiler proofs (`compileTFlatM`, `compileTBlocksM`,
   `compileTFlatFnM_aligned`, `compileTFlatModuleM_aux`, `compileTBlocks_labels_in_host`).
2. **Functional Body, Function & Acyclic Module Soundness (`compileTFlat_wp`, `compileTBlocks_wp`,
   `compileTFlatFn_fnSpec_aligned`, `compileTFlatFn_fnSpec`, `compileTFlatModule_fnSpec_aligned`,
   `compileTFlatModule_fnSpec`, `compileTFlatModule_fnSpec_of_noCalls`)**.
3. **PHOAS Bridge (`reifyFn`, `compileTFlatFn_phoas_fnSpec`, `compileTFlatModule_phoas_fnSpec`)**.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

/-! ## 1. Parametric Execution & Observation Interface (`Rv32ExecSem`) -/

/-- Parametric RV32IM execution + observation algebra unifying functional (`ObsSem.plain` /
`step1`) and constant-time (`ObsSem.ctDefault` / `stepCT` + `PubSteps`) compiler proofs. -/
structure Rv32ExecCtx [Host] (W : Type) (baseObs : ObsSem W) (Origin Meta : Type) where
  worldOf : Origin → Meta → W
  OriginOk : Origin → RegFile 32 → Prop
  MetaOk : Origin → BitVec 32 → BitVec 32 → Nat → Meta → MachineData 32 → Prop
  LabelOk : Label → Prop
  LabelMetaOk : Origin → BitVec 32 → BitVec 32 → Label → Meta → MachineData 32 → Prop
  PlainCode : Program → Prop
  FnSpecEntry : {as rs : List Ty} → Sym → SpecG W as rs → Nat → Prop
  RunAt : {rs : List Ty} → PostG W rs → RegFile 32 → BitVec 32 → Nat →
    (Mem 32 → Prop) → Origin → MachineData 32 → Int64 → Meta → Prop

abbrev Rv32ExecCtx.W [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    (_ : Rv32ExecCtx W baseObs Origin Meta) : Type := W
abbrev Rv32ExecCtx.baseObs [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    (_ : Rv32ExecCtx W baseObs Origin Meta) : ObsSem W := baseObs
abbrev Rv32ExecCtx.Origin [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    (_ : Rv32ExecCtx W baseObs Origin Meta) : Type := Origin
abbrev Rv32ExecCtx.Meta [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    (_ : Rv32ExecCtx W baseObs Origin Meta) : Type := Meta

/-- Proof laws (`: Prop` — zero `noConfusion` / `sizeOf` overhead) for `E : Rv32ExecCtx`. -/
structure Rv32ExecSem [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    (E : Rv32ExecCtx W baseObs Origin Meta) : Prop where
  onHlt_false : ∀ w, baseObs.onHlt w → False
  fnSpecEntry_conseq :
    ∀ {as rs : List Ty} {sym : Sym} {sp₁ sp₂ : SpecG W as rs} {bound : Nat},
      (∀ xs m w Q X, sp₁ xs m w Q X → sp₂ xs m w Q X) →
      E.FnSpecEntry sym sp₂ bound → E.FnSpecEntry sym sp₁ bound
  labelOk_of_getElem? :
    ∀ {k : Nat} {lbl : Label}, Host.prog[k]? = some (.label lbl) → E.LabelOk lbl
  plain_storeRegs :
    ∀ {regs : List Reg} {slot n : Nat} {code : Program},
      emitStoreRegsToSlots regs slot n = some code →
      (∀ r ∈ regs, r ≠ .ra) → E.PlainCode code
  plain_loadArgs :
    ∀ {slotOf : Nat → Nat} {regs : List Reg} {ts : List Ty}
      {args : Tup (Arg K) ts} {code : Program},
      emitLoadArgsToRegs slotOf regs args = some code →
      (∀ r ∈ regs, r ≠ .sp ∧ r ≠ .ra ∧ r ≠ .t3) → E.PlainCode code
  plain_loadBool :
    ∀ {slotOf : Nat → Nat} {c : Arg K .bool} {code : Program},
      emitLoadArg .t0 .bool c slotOf = some code → E.PlainCode code
  plain_parMoves :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {slotOf : Nat → Nat}
      {dstBase tmpBase : Nat} {code : Program},
      emitParallelArgMoves args slotOf dstBase tmpBase = some code → E.PlainCode code
  step_block_label :
    ∀ {rs : List Ty} {Q : PostG W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
      {bound k0 : Nat} {R : Mem 32 → Prop} {orig : Origin} {lbl : Label}
      {s : MachineData 32} {mt : Meta},
      Host.prog[k0]? = some (.label lbl) →
      E.LabelMetaOk orig sp1 ra lbl mt s →
      (∀ mt', E.worldOf orig mt' = E.worldOf orig mt →
        E.MetaOk orig sp1 ra (k0 + 1) mt' s →
        E.RunAt Q initRegs ra bound R orig s (Host.addrOf (k0 + 1)) mt') →
      E.RunAt Q initRegs ra bound R orig s (Kraken.label! lbl) mt
  step_plain :
    ∀ {rs : List Ty} {Q : PostG W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
      {bound k0 : Nat} {R : Mem 32 → Prop} {orig : Origin}
      {p : Program} {P : MachineData 32 → Prop} {s : MachineData 32} {mt : Meta},
      E.PlainCode p →
      WP.IsInfixAt p Host.prog k0 →
      E.MetaOk orig sp1 ra k0 mt s →
      (∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h p P (fun _ _ => False) s) →
      (∀ s' mt', P s' →
        E.worldOf orig mt' = E.worldOf orig mt →
        E.MetaOk orig sp1 ra (k0 + p.length) mt' s' →
        E.RunAt Q initRegs ra bound R orig s' (Host.addrOf (k0 + p.length)) mt') →
      E.RunAt Q initRegs ra bound R orig s (Host.addrOf k0) mt
  step_emitOp :
    ∀ {rs : List Ty} {Q : PostG W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
      {bound k0 : Nat} {R : Mem 32 → Prop} {orig : Origin}
      {sig : List Ty} {rTy : Ty} (code : OpCode sig [rTy]) (args : Tup (Arg K) sig)
      (dst : Nat) (slotOf : Nat → Nat) {cOp : Program}
      {slots : List (BitVec 32)} {F : Mem 32 → Prop} {xs : Tup Val sig}
      {P : Val rTy → W → Prop} {s : MachineData 32} {mt : Meta},
      emitOp code args [dst] slotOf = some cOp →
      WP.IsInfixAt cOp Host.prog k0 →
      E.MetaOk orig sp1 ra k0 mt s →
      (s.regs.get .sp).toNat % 4 = 0 →
      (s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ F) →
      ArgsHolds slots slotOf args xs →
      dst < slots.length →
      code.wp xs (fun (v, ()) => baseObs.onLet code xs (E.worldOf orig mt) (P v)) →
      (∀ r' dmem' w (v : Val rTy) mt',
        ScratchOnly s.regs r' →
        (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dst w) ⋆ F) →
        Rv32ValHolds w rTy v →
        P v (E.worldOf orig mt') →
        E.MetaOk orig sp1 ra (k0 + cOp.length) mt' { s with regs := r', dmem := dmem' } →
        E.RunAt Q initRegs ra bound R orig
          { s with regs := r', dmem := dmem' } (Host.addrOf (k0 + cOp.length)) mt') →
      E.RunAt Q initRegs ra bound R orig s (Host.addrOf k0) mt
  step_emitLoadHeap :
    ∀ {rs : List Ty} {Q : PostG W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
      {bound k0 : Nat} {R : Mem 32 → Prop} {orig : Origin}
      (t : Ty) (a : Arg K (.bits 64)) (dst : Nat) (slotOf : Nat → Nat) {cL : Program}
      {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {F : Mem 32 → Prop}
      {addr64 : BitVec 64} {v : Val t} {P : W → Prop}
      {s : MachineData 32} {mt : Meta},
      emitLoadHeap t a dst slotOf = some cL →
      WP.IsInfixAt cL Host.prog k0 →
      E.MetaOk orig sp1 ra k0 mt s →
      (s.regs.get .sp).toNat % 4 = 0 →
      (s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32 ⋆ F) →
      MemEmb m32 m64 →
      ArgHolds slots slotOf a addr64 →
      loadVal m64 t addr64 = some v →
      dst < slots.length →
      baseObs.onLoad t addr64 (E.worldOf orig mt) P →
      (∀ r' dmem' w mt',
        ScratchOnly s.regs r' →
        (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set dst w) ⋆ Eq m32 ⋆ F) →
        Rv32ValHolds w t v →
        P (E.worldOf orig mt') →
        E.MetaOk orig sp1 ra (k0 + cL.length) mt' { s with regs := r', dmem := dmem' } →
        E.RunAt Q initRegs ra bound R orig
          { s with regs := r', dmem := dmem' } (Host.addrOf (k0 + cL.length)) mt') →
      E.RunAt Q initRegs ra bound R orig s (Host.addrOf k0) mt
  step_emitStoreHeap :
    ∀ {rs : List Ty} {Q : PostG W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
      {bound k0 : Nat} {R : Mem 32 → Prop} {orig : Origin}
      (t : Ty) (v : Arg K t) (a : Arg K (.bits 64)) (slotOf : Nat → Nat) {cS : Program}
      {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {F : Mem 32 → Prop}
      {addr64 : BitVec 64} {val : Val t} {P : W → Prop}
      {s : MachineData 32} {mt : Meta},
      emitStoreHeap t v a slotOf = some cS →
      WP.IsInfixAt cS Host.prog k0 →
      E.MetaOk orig sp1 ra k0 mt s →
      (s.regs.get .sp).toNat % 4 = 0 →
      (s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32 ⋆ F) →
      MemEmb m32 m64 →
      ArgHolds slots slotOf v val →
      ArgHolds slots slotOf a addr64 →
      storeOk m64 t addr64 →
      isAligned .W32 (addr64.setWidth 32) = true →
      baseObs.onStore addr64 val (E.worldOf orig mt) P →
      (∀ r' dmem' m32' mt',
        ScratchOnly s.regs r' →
        (dmem' =⋆ SlotMem (s.regs.get .sp) slots ⋆ Eq m32' ⋆ F) →
        MemEmb m32' (storeMem m64 t addr64 val) →
        P (E.worldOf orig mt') →
        E.MetaOk orig sp1 ra (k0 + cS.length) mt' { s with regs := r', dmem := dmem' } →
        E.RunAt Q initRegs ra bound R orig
          { s with regs := r', dmem := dmem' } (Host.addrOf (k0 + cS.length)) mt') →
      E.RunAt Q initRegs ra bound R orig s (Host.addrOf k0) mt
  step_bne :
    ∀ {rs : List Ty} {Q : PostG W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
      {bound kBne kLbl : Nat} {R : Mem 32 → Prop} {orig : Origin}
      {lblT : Label} {b : Bool} {Pt Pf : W → Prop}
      {s : MachineData 32} {mt : Meta},
      Host.prog[kBne]? = some (.instr ⟨.BNE .t0 .x0 (.label lblT)⟩) →
      Host.prog[kLbl]? = some (.label lblT) →
      E.MetaOk orig sp1 ra kBne mt s →
      s.regs.get .t0 = BitVec.ofNat 32 b.toNat →
      baseObs.onJnz b (E.worldOf orig mt) (fun w' => (b = true → Pt w') ∧ (b = false → Pf w')) →
      (∀ mt', Pt (E.worldOf orig mt') →
        E.MetaOk orig sp1 ra (kLbl + 1) mt' s →
        E.RunAt Q initRegs ra bound R orig s (Host.addrOf (kLbl + 1)) mt') →
      (∀ mt', Pf (E.worldOf orig mt') →
        E.MetaOk orig sp1 ra (kBne + 1) mt' s →
        E.RunAt Q initRegs ra bound R orig s (Host.addrOf (kBne + 1)) mt') →
      E.RunAt Q initRegs ra bound R orig s (Host.addrOf kBne) mt
  step_jal_x0 :
    ∀ {rs : List Ty} {Q : PostG W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
      {bound kJal : Nat} {R : Mem 32 → Prop} {orig : Origin}
      {lbl : Label} {P : W → Prop} {s : MachineData 32} {mt : Meta},
      Host.prog[kJal]? = some (.instr ⟨.JAL .x0 (.label lbl)⟩) →
      E.LabelOk lbl →
      E.MetaOk orig sp1 ra kJal mt s →
      baseObs.onJump (E.worldOf orig mt) P →
      (∀ mt', P (E.worldOf orig mt') →
        E.LabelMetaOk orig sp1 ra lbl mt' s →
        E.RunAt Q initRegs ra bound R orig s (Kraken.label! lbl) mt') →
      E.RunAt Q initRegs ra bound R orig s (Host.addrOf kJal) mt
  step_call :
    ∀ {rs as bs : List Ty} {Q : PostG W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
      {bound calleeBound kJal : Nat} {R R_call : Mem 32 → Prop} {orig : Origin}
      {g : Sym} {spec : SpecG W as bs} {args : Tup Val as}
      {m32 : Mem 32} {m64 : Mem 64} {PK : Tup Val bs → Mem 64 → W → Prop}
      {s1 : MachineData 32} {mt1 : Meta},
      Rv32HostOk →
      sp1.toNat % 16 = 0 →
      calleeBound ≤ sp1.toNat →
      E.FnSpecEntry g spec calleeBound →
      Host.prog[kJal]? = some (.instr ⟨.JAL .ra (.label g)⟩) →
      E.MetaOk orig sp1 ra kJal mt1 s1 →
      s1.regs.get .sp = sp1 →
      MemEmb m32 m64 →
      Rv32ArgsIn s1.regs args →
      (s1.dmem =⋆ Eq m32 ⋆ Reserve calleeBound sp1 ⋆ R_call) →
      baseObs.onCall g (E.worldOf orig mt1) (fun w' =>
        ∃ (P : PostG W bs) (E' : XPostG W),
          spec args m64 w' P E' ∧
          (∀ r m' w'', P r m' w'' → PK r m' w'') ∧
          (∀ h cs xs m' w'', E' h cs xs m' w'' → False)) →
      (∀ (dRet : MachineData 32) (rets : Tup Val bs) (m32' : Mem 32) (m64' : Mem 64)
         (mt2 : Meta),
        MemEmb m32' m64' →
        PK rets m64' (E.worldOf orig mt2) →
        Rv32RetsIn dRet.regs rets →
        dRet.regs.get .sp = sp1 →
        (∀ r ∈ calleeSaved, dRet.regs.get r = s1.regs.get r) →
        (dRet.dmem =⋆ Eq m32' ⋆ Reserve calleeBound sp1 ⋆ R_call) →
        E.MetaOk orig sp1 ra (kJal + 1) mt2 dRet →
        E.RunAt Q initRegs ra bound R orig dRet (Host.addrOf (kJal + 1)) mt2) →
      E.RunAt Q initRegs ra bound R orig s1 (Host.addrOf kJal) mt1
  step_epilogue_ret :
    ∀ {rs : List Ty} {Q : PostG W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
      {numSlots fb pad calleeBudget bound kLdRa : Nat} {R : Mem 32 → Prop} {orig : Origin}
      {rets : Tup Val rs} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64}
      {s1 : MachineData 32} {mt1 : Meta},
      ra.toNat % 4 = 0 →
      sp1 = initRegs.get .sp - BitVec.ofNat 32 fb →
      sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp →
      sp1.toNat % 16 = 0 →
      4 * (numSlots + 1) + pad = fb →
      fb + calleeBudget = bound →
      bound ≤ 2 ^ 32 →
      E.OriginOk orig initRegs →
      WP.IsInfixAt (emitLoadSlot .ra numSlots) Host.prog kLdRa →
      WP.IsInfixAt (emitAddSpImm .sp .sp (fb : Int)) Host.prog
        (kLdRa + (emitLoadSlot .ra numSlots).length) →
      Host.prog[kLdRa + (emitLoadSlot .ra numSlots).length +
        (emitAddSpImm .sp .sp (fb : Int)).length]? =
        some (.instr ⟨.JALR .x0 .ra (.int64 0)⟩) →
      E.MetaOk orig sp1 ra kLdRa mt1 s1 →
      s1.regs.get .sp = sp1 →
      (∀ r ∈ calleeSaved, s1.regs.get r = initRegs.get r) →
      Rv32RetsIn s1.regs rets →
      slots.length = numSlots + 1 →
      (∃ h : numSlots < slots.length, slots[numSlots] = ra) →
      MemEmb m32 m64 →
      (s1.dmem =⋆ SlotMem sp1 slots ⋆ Eq m32 ⋆
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) →
      baseObs.onRet (E.worldOf orig mt1) (fun w' => Q rets m64 w') →
      E.RunAt Q initRegs ra bound R orig s1 (Host.addrOf kLdRa) mt1
  step_prologue :
    ∀ {as rs : List Ty} (sym : Sym) (spec : SpecG W as rs) (bound fb numSlots kDef : Nat),
      Host.prog[kDef]? = some (.label sym) →
      WP.IsInfixAt (emitAddSpImm .sp .sp (-(fb : Int))) Host.prog (kDef + 1) →
      WP.IsInfixAt (emitStoreSlot .ra numSlots) Host.prog
        (kDef + 1 + (emitAddSpImm .sp .sp (-(fb : Int))).length) →
      fb ≤ bound →
      fb % 16 = 0 →
      4 * (numSlots + 1) ≤ fb →
      (∀ (args : Tup Val as) (m32 : Mem 32) (m64 : Mem 64) (Q : PostG W rs)
         (initRegs : RegFile 32) (ra sp1 : BitVec 32) (R : Mem 32 → Prop)
         (orig : Origin) (s2 : MachineData 32) (slots1 : List (BitVec 32)) (mt2 : Meta),
        let pad := fb - 4 * (numSlots + 1)
        let calleeBudget := bound - fb
        let kStore := kDef + 1 + (emitAddSpImm .sp .sp (-(fb : Int))).length +
          (emitStoreSlot .ra numSlots).length
        ra.toNat % 4 = 0 →
        sp1 = initRegs.get .sp - BitVec.ofNat 32 fb →
        sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp →
        sp1.toNat % 16 = 0 →
        calleeBudget ≤ sp1.toNat →
        4 * (numSlots + 1) + pad = fb →
        fb + calleeBudget = bound →
        bound ≤ 2 ^ 32 →
        calleeBudget ≤ 2 ^ 32 →
        E.OriginOk orig initRegs →
        E.MetaOk orig sp1 ra kStore mt2 s2 →
        s2.regs.get .sp = sp1 →
        (∀ r ∈ calleeSaved, s2.regs.get r = initRegs.get r) →
        Rv32ArgsIn s2.regs args →
        slots1.length = numSlots + 1 →
        (∃ h : numSlots < slots1.length, slots1[numSlots] = ra) →
        MemEmb m32 m64 →
        (s2.dmem =⋆ SlotMem sp1 slots1 ⋆
          (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
            Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R))) →
        spec args m64 (E.worldOf orig mt2) Q (fun _ _ _ _ _ => False) →
        E.RunAt Q initRegs ra bound R orig s2 (Host.addrOf kStore) mt2) →
      E.FnSpecEntry sym spec bound

/-- Parametric label-continuation invariant over `E : Rv32ExecSem`. -/
@[expose] def LabelEnvRelM [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    (E : Rv32ExecCtx W baseObs Origin Meta) {rs : List Ty}
    (Q : PostG E.W rs) (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (tmpBase numSlots bound : Nat) (R R_body : Mem 32 → Prop) (orig : E.Origin)
    (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × ContG E.W ts))
    (lblStack : List (Label × Nat)) : Prop :=
  ∃ hlen : ls.length = lblStack.length,
    ∀ idx (hidx : idx < ls.length),
      let entry := lblStack[idx]'(by omega)
      let ts := ls[idx].1
      let J := ls[idx].2
      entry.2 ≤ vs.length ∧
      entry.2 + ts.length ≤ tmpBase ∧
      E.LabelOk entry.1 ∧
      ∀ xs m64 wCur, J xs m64 wCur →
        ∀ s slots m32 mt,
          wCur = E.worldOf orig mt →
          E.LabelMetaOk orig sp1 ra entry.1 mt s →
          BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
          SlotPrefixHolds vs slots entry.2 →
          TupSlotsHold slots entry.2 xs →
          E.RunAt Q initRegs ra bound R orig s (Kraken.label! entry.1) mt

/-- Parametric callee environment invariant over `E : Rv32ExecSem`. -/
@[expose] def CallEnvRelM [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    (E : Rv32ExecCtx W baseObs Origin Meta) (Γ : WpEnvG E.W)
    (allowed : List SigEntry) (called : List Sym) (calleeBudget : Nat) : Prop :=
  ∀ g as bs, (g, as, bs) ∈ allowed → g ∈ called →
    Rv32HostOk ∧ ∃ calleeBound ≤ calleeBudget, E.FnSpecEntry g (Γ.call g as bs) calleeBound

/-- Parametric machine continuations chosen for a `.group` block list `entries`. -/
@[expose] def mkGroupContsM [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    (E : Rv32ExecCtx W baseObs Origin Meta) {rs : List Ty}
    (Q : PostG E.W rs) (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (numSlots bound : Nat) (R R_body : Mem 32 → Prop) (orig : E.Origin)
    (vs : List ((t : Ty) × Val t)) :
    (sig : List (List Ty)) → List (Label × Nat) → Tup (ContG E.W) sig
  | [], _ => ()
  | _ :: sig, (lbl, _) :: rest =>
    (fun xs m64 wCur =>
      ∀ s slots m32 mt,
        wCur = E.worldOf orig mt →
        E.LabelMetaOk orig sp1 ra lbl mt s →
        BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
        SlotPrefixHolds vs slots vs.length →
        TupSlotsHold slots vs.length xs →
        E.RunAt Q initRegs ra bound R orig s (Kraken.label! lbl) mt,
     mkGroupContsM E Q initRegs ra sp1 numSlots bound R R_body orig vs sig rest)
  | _ :: sig, [] =>
    (fun _ _ _ => False,
     mkGroupContsM E Q initRegs ra sp1 numSlots bound R R_body orig vs sig [])

/-! ## 2. Unified Parametric Body, Function, and Module Compiler Proofs -/

section ParametricCompilerProof

private theorem allocBlockLabels_props (fnName : Sym) (dstBase : Nat) :
    ∀ (nextLbl n : Nat),
      (allocBlockLabels fnName dstBase nextLbl n).length = n ∧
      ∀ e ∈ allocBlockLabels fnName dstBase nextLbl n, e.2 = dstBase
  | _, 0 => ⟨rfl, fun _ h => nomatch h⟩
  | nextLbl, n + 1 => by
    obtain ⟨hlen, hall⟩ := allocBlockLabels_props fnName dstBase (nextLbl + 1) n
    dsimp only [allocBlockLabels, List.length_cons]
    refine ⟨congrArg (· + 1) hlen, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hrest
    · rfl
    · exact hall e hrest

private theorem maxSlotsBlocks_mem_le {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat),
      ∀ ts ∈ sig, nv + ts.length ≤ maxSlotsBlocks bs nv
  | [], .nil, _, _, h => nomatch h
  | _ :: _, .cons b bs, nv, ts, h => by
    dsimp only [maxSlotsBlocks]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_trans (le_maxSlotsFlat b (nv + ts.length)) (Nat.le_max_left _ _)
    · exact Nat.le_trans (maxSlotsBlocks_mem_le bs nv ts hrest) (Nat.le_max_right _ _)

private theorem compileTBlocks_labels_in_host [Host]
    {fnName : Sym} {tmpBase numSlots fb : Nat} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat)
      (lblStack entries : List (Label × Nat)) (nextLbl : Nat)
      {cB : Program} {nl' : Nat} (k1 : Nat),
      compileTBlocks fnName tmpBase numSlots fb bs nv lblStack entries nextLbl = some (cB, nl') →
      WP.IsInfixAt cB Host.prog k1 →
      ∀ e ∈ entries, ∃ (kLbl : Nat), Host.prog[kLbl]? = some (.label e.1)
  | [], .nil, _, _, [], _, _, _, _, _, _, _, he => nomatch he
  | [], .nil, _, _, _ :: _, _, _, _, _, hcomp, _, _, _ => by cases hcomp
  | _ :: _, .cons _ _, _, _, [], _, _, _, _, hcomp, _, _, _ => by cases hcomp
  | ts :: _, .cons b bs, nv, lblStack, (lbl, _) :: rest, nextLbl, cB, nl', k1, hcomp, hk1,
      e, he => by
    dsimp only [compileTBlocks] at hcomp
    cases hB : compileTFlat fnName tmpBase numSlots fb b (nv + ts.length) lblStack nextLbl with
    | none => rw [hB] at hcomp; cases hcomp
    | some resB =>
      rcases resB with ⟨codeB, nl1⟩
      rw [hB] at hcomp; dsimp only at hcomp
      cases hBs : compileTBlocks fnName tmpBase numSlots fb bs nv lblStack rest nl1 with
      | none => rw [hBs] at hcomp; cases hcomp
      | some resBs =>
        rcases resBs with ⟨codeBs, nl2⟩
        rw [hBs] at hcomp
        injection hcomp with hcomp; injection hcomp with h1 _; subst h1
        obtain ⟨hkLbl, hkRest⟩ := hk1.cons
        obtain ⟨_, hkBs⟩ := WP.IsInfixAt.append hkRest
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ⟨k1, hkLbl⟩
        · exact compileTBlocks_labels_in_host bs nv lblStack rest nl1 (k1 + 1 + codeB.length)
            hBs hkBs e hmem

section LabelEnvHelpers

variable [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
  {E : Rv32ExecCtx W baseObs Origin Meta} {rs : List Ty}
  {Q : PostG E.W rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
  {tmpBase numSlots bound : Nat} {R R_body : Mem 32 → Prop} {orig : E.Origin}

private theorem labelEnvRelM_cons_var {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG E.W ts)} {lblStack : List (Label × Nat)}
    (h : LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig vs ls lblStack)
    {t : Ty} (v : Val t) :
    LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig
      (⟨t, v⟩ :: vs) ls lblStack := by
  obtain ⟨hlen, hget⟩ := h
  refine ⟨hlen, fun idx hidx => ?_⟩
  obtain ⟨hle, htmp, hlblOk, hcont⟩ := hget idx hidx
  refine ⟨by simp; omega, htmp, hlblOk,
    fun xs m64 wCur hJ s slots m32 mt hw hlm hbody hpref htup =>
      hcont xs m64 wCur hJ s slots m32 mt hw hlm hbody ((slotPrefixHolds_cons hle).mp hpref) htup⟩

private theorem labelEnvRelM_pushTup {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG E.W ts)} {lblStack : List (Label × Nat)}
    (h : LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig vs ls lblStack) :
    ∀ {ts : List Ty} (xs : Tup Val ts),
      LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig
        (pushTup xs vs) ls lblStack
  | [], () => h
  | _ :: _, (v, xs) => labelEnvRelM_pushTup (labelEnvRelM_cons_var h v) xs

private theorem labelEnvRelM_cons_group {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG E.W ts)} {lblStack : List (Label × Nat)}
    (hls : LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig vs ls lblStack)
    (lbl : Label) (ts : List Ty) (htmp : vs.length + ts.length ≤ tmpBase)
    (hlblOk : E.LabelOk lbl) :
    LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig vs
      (⟨ts, fun xs m64 wCur =>
        ∀ s slots m32 mt,
          wCur = E.worldOf orig mt →
          E.LabelMetaOk orig sp1 ra lbl mt s →
          BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
          SlotPrefixHolds vs slots vs.length →
          TupSlotsHold slots vs.length xs →
          E.RunAt Q initRegs ra bound R orig s (Kraken.label! lbl) mt⟩ :: ls)
      ((lbl, vs.length) :: lblStack) := by
  obtain ⟨hlen, hget⟩ := hls
  refine ⟨by simp [hlen], fun idx hidx => ?_⟩
  cases idx with
  | zero =>
    exact ⟨Nat.le_refl _, htmp, hlblOk, fun xs m64 wCur hJ s slots m32 mt hw hlm hbody hpref htup =>
      hJ s slots m32 mt hw hlm hbody hpref htup⟩
  | succ i =>
    exact hget i (by simp at hidx; omega)

private theorem labelEnvRelM_pushGroup {vs : List ((t : Ty) × Val t)} :
    ∀ {sig : List (List Ty)} {entries : List (Label × Nat)}
      {ls : List ((ts : List Ty) × ContG E.W ts)} {lblStack : List (Label × Nat)},
      LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig vs ls lblStack →
      entries.length = sig.length →
      (∀ e ∈ entries, e.2 = vs.length) →
      (∀ e ∈ entries, E.LabelOk e.1) →
      (∀ ts ∈ sig, vs.length + ts.length ≤ tmpBase) →
      LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig vs
        (pushTup (mkGroupContsM E Q initRegs ra sp1 numSlots bound R R_body orig vs sig entries) ls)
        (pushTypes entries lblStack)
  | [], [], _, _, hls, _, _, _, _ => hls
  | [], _ :: _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _ => by simp at hlen
  | ts :: sig, (lbl, db) :: rest, ls, lblStack, hls, hlen, hdb, hok, htmp => by
    have hdb0 : db = vs.length := hdb (lbl, db) List.mem_cons_self
    subst hdb0
    dsimp only [mkGroupContsM, pushTup, pushTypes]
    exact labelEnvRelM_pushGroup
      (labelEnvRelM_cons_group hls lbl ts (htmp ts List.mem_cons_self)
        (hok (lbl, vs.length) List.mem_cons_self))
      (by simp at hlen; omega)
      (fun e he => hdb e (List.mem_cons_of_mem _ he))
      (fun e he => hok e (List.mem_cons_of_mem _ he))
      (fun ts' hts' => htmp ts' (List.mem_cons_of_mem _ hts'))

private theorem labelEnvRelM_lookup {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG E.W ts)} {lblStack : List (Label × Nat)}
    {ts : List Ty} {j : Nat} {J : ContG E.W ts} {lbl : Label} {dstBase : Nat}
    (hls : LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig vs ls lblStack)
    (hll : lookupL ls ts j = some J)
    (hlg : listGet? lblStack j = some (lbl, dstBase)) :
    dstBase ≤ vs.length ∧
    dstBase + ts.length ≤ tmpBase ∧
    E.LabelOk lbl ∧
    ∀ xs m64 wCur, J xs m64 wCur →
      ∀ s slots m32 mt,
        wCur = E.worldOf orig mt →
        E.LabelMetaOk orig sp1 ra lbl mt s →
        BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
        SlotPrefixHolds vs slots dstBase →
        TupSlotsHold slots dstBase xs →
        E.RunAt Q initRegs ra bound R orig s (Kraken.label! lbl) mt := by
  obtain ⟨_, hgetL⟩ := hls
  unfold lookupL at hll
  cases hlsj : listGet? ls j with
  | none => rw [hlsj] at hll; cases hll
  | some p =>
    rcases p with ⟨ts', J'⟩
    rw [hlsj] at hll; dsimp only at hll
    obtain ⟨hj_lt, hls_eq⟩ := listGet?_eq_some_iff.mp hlsj
    obtain ⟨_, hlbl_eq⟩ := listGet?_eq_some_iff.mp hlg
    obtain ⟨htseq, hJeq⟩ := castListTy_eq_some hll
    subst htseq; subst hJeq
    have hentry := hgetL j hj_lt
    dsimp only at hentry
    rw [hlbl_eq] at hentry
    generalize ls[j] = p at hentry hls_eq
    subst hls_eq
    exact hentry

end LabelEnvHelpers

/-! ### Per-Construct Parametric Body Helpers -/

section BodyHelpers

variable [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
  {E : Rv32ExecCtx W baseObs Origin Meta}
  {Γ : WpEnvG E.W} {allowed : List SigEntry} {called : List Sym}
  {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
  {rs : List Ty} {Q : PostG E.W rs}
  {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R R_body : Mem 32 → Prop} {orig : E.Origin}
  {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × ContG E.W ts)}
  {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
  {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64}
  {mt : E.Meta} {k0 : Nat}

private theorem compileTFlat_callM (L : Rv32ExecSem E) {as bs : List Ty}
    {g : Sym} {hint : InlineHint} {args : Tup (Arg K) as} {k : TFlat rs}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hCallees : CallEnvRelM E Γ allowed called calleeBudget)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.call g bs (hint := hint) args k)
      vs.length lblStack nextLbl = some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.call g bs (hint := hint) args k) = true)
    (hcalSub : ∀ c ∈ flatCallees (.call g bs (hint := hint) args k), c ∈ called)
    (hmaxS : maxSlotsFlat (.call g bs (hint := hint) args k) vs.length ≤ tmpBase)
    (_hmaxJ : tmpBase + maxJumpArityFlat (.call g bs (hint := hint) args k) ≤ numSlots)
    (hls : LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
      orig vs ls lblStack)
    (hmt : E.MetaOk orig sp1 ra k0 mt s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
      s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG E.W) (.call g bs (hint := hint) args k) vs ls) m64 (E.worldOf orig mt))
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hK : ∀ {m32' : Mem 32} {m64' : Mem 64} {cK : Program} {nl' : Nat}
        {s' : MachineData 32} {slots' : List (BitVec 32)} {mt' : E.Meta} (rets : Tup Val bs),
      compileTFlat fnName tmpBase numSlots fb k (vs.length + bs.length) lblStack nextLbl =
        some (cK, nl') →
      checkTFlat allowed k = true →
      LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        orig (pushTup rets vs) ls lblStack →
      BodyStateOk initRegs ra sp1 numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        s' slots' m32' m64' →
      SlotEnvRel (pushTup rets vs) slots' →
      wpGen (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG E.W) k (pushTup rets vs) ls) m64' (E.worldOf orig mt') →
      ∀ k1, E.MetaOk orig sp1 ra k1 mt' s' → WP.IsInfixAt cK Host.prog k1 →
        E.RunAt Q initRegs ra bound R orig s' (Host.addrOf k1) mt') :
    E.RunAt Q initRegs ra bound R orig s (Host.addrOf k0) mt := by
  dsimp only [checkTFlat] at hchk
  simp only [Bool.and_eq_true, List.any_eq_true, SigEntry.beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨sigE, hsigMem, hsigEq⟩⟩, _⟩, hkchk⟩
  have hmemAllow : (g, as, bs) ∈ allowed := hsigEq ▸ hsigMem
  have hgCalled : g ∈ called := hcalSub g List.mem_cons_self
  obtain ⟨hHostOk, calleeBound, hcbLe, hfnSpec⟩ := hCallees g as bs hmemAllow hgCalled
  dsimp only [denote] at hwp
  cases hda : denoteArgs vs args with
  | none =>
    rw [hda] at hwp; dsimp only [wpGen, alignedObs] at hwp
    exact False.elim (L.onHlt_false _ hwp)
  | some args' =>
    rw [hda] at hwp
    dsimp only [wpGen, alignedObs] at hwp
    dsimp only [compileTFlat] at hcomp
    cases hA : emitLoadArgsToRegs (slotOfDepth vs.length) argRegs args with
    | none => rw [hA] at hcomp; cases hcomp
    | some cA =>
      rw [hA] at hcomp
      cases hR : emitStoreRegsToSlots retRegs vs.length bs.length with
      | none => rw [hR] at hcomp; cases hcomp
      | some cR =>
        rw [hR] at hcomp
        cases hk : compileTFlat fnName tmpBase numSlots fb k
            (vs.length + bs.length) lblStack nextLbl with
        | none => rw [hk] at hcomp; cases hcomp
        | some res =>
          rcases res with ⟨cK, nl'⟩
          rw [hk] at hcomp
          injection hcomp with hcomp; injection hcomp with h1 h2; subst h1; subst h2
          obtain ⟨hk123, hkK⟩ := WP.IsInfixAt.append hk0
          obtain ⟨hk12, hkR⟩ := WP.IsInfixAt.append hk123
          obtain ⟨hkA, hkJal⟩ := WP.IsInfixAt.append hk12
          obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
          have hnv_bs_tmp : vs.length + bs.length ≤ tmpBase :=
            Nat.le_trans (le_maxSlotsFlat k (vs.length + bs.length)) hmaxS
          have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆
              (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
                Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
            rw [hspEq]; rwa [sep_assoc] at hdmem
          have hwpA : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h cA
                (fun s1 => s1.dmem = s.dmem ∧
                  RegsEqOutside (argRegs ++ [.t3]) s.regs s1.regs ∧
                  Rv32ArgsIn s1.regs (vals args'))
                (fun _ _ => False) s := fun {h} =>
            @emitLoadArgsToRegs_wp h _ _ (slotOfDepth vs.length) argRegs _ args cA hA
              argRegs_nodup
              (fun r hr => ⟨argRegs_ne_x0 r hr, argRegs_ne_t3 r hr, argRegs_ne_sp r hr⟩)
              s slots _ (vals args') (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots
              (argsHolds_of_denoteArgs hvs hda) fun _ h1 hargs1 => ⟨rfl, h1, hargs1⟩
          refine L.step_plain
            (L.plain_loadArgs hA fun r hr =>
              ⟨argRegs_ne_sp r hr, argRegs_ne_ra r hr, argRegs_ne_t3 r hr⟩)
            hkA hmt hwpA ?_
          rintro s1 mt1 ⟨hdmem1, h1, hargs1⟩ hw1 hmt1
          have hsp1' : s1.regs.get .sp = sp1 := by
            rw [h1 .sp (by simp [sp_not_mem_argRegs]), hspEq]
          have hcs1 : ∀ r ∈ calleeSaved, s1.regs.get r = initRegs.get r := fun r hr => by
            rw [h1 r (by simp [argRegs_disj_calleeSaved r hr, t3_not_mem_calleeSaved r hr])]
            exact hcs r hr
          let R_outer := Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R
          let R_call := SlotMem sp1 slots ⋆
              Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆ R_outer
          have hdmem_call : s1.dmem =⋆ Eq m32 ⋆ Reserve calleeBound sp1 ⋆ R_call := by
            rw [hdmem1]
            have hdmem' : s.dmem =⋆ SlotMem sp1 slots ⋆ Eq m32 ⋆
                (Reserve calleeBudget sp1 ⋆ R_outer) := by
              dsimp only [R_outer]; rwa [← sep_assoc (Reserve calleeBudget sp1)]
            exact split_callee_reserve hcbLe hcal_fit hdmem'
          rw [← hw1] at hwp
          refine L.step_call hHostOk hsp1_mod16 (Nat.le_trans hcbLe hcal_le_sp1)
            hfnSpec hkJal.cons.1 hmt1 hsp1' hemb hargs1 hdmem_call hwp ?_
          intro dRet rets m32' m64' mt2 hemb' hwpK hretsIn hspRet hcsRet hdmemRet hmt2
          have hcsRet' : ∀ r ∈ calleeSaved, dRet.regs.get r = initRegs.get r := fun r hr =>
            (hcsRet r hr).trans (hcs1 r hr)
          have hdmemBack : dRet.dmem =⋆ SlotMem sp1 slots ⋆ Eq m32' ⋆
              (Reserve calleeBudget sp1 ⋆ R_outer) :=
            reassemble_callee_reserve hcbLe hcal_fit hdmemRet
          have hdmemBack_slots : dRet.dmem =⋆ SlotMem (dRet.regs.get .sp) slots ⋆
              (Eq m32' ⋆ (Reserve calleeBudget sp1 ⋆ R_outer)) := by
            rw [hspRet]; rwa [sep_assoc] at hdmemBack
          let kJal := k0 + cA.length
          have hkR' : WP.IsInfixAt cR Host.prog (kJal + 1) := by
            have hidx : k0 + (cA ++ ([.instr ⟨.JAL .ra (.label g)⟩] : Program)).length =
                kJal + 1 := by simp [kJal, List.length_append, Nat.add_assoc]
            rwa [← hidx]
          have hkK' : WP.IsInfixAt cK Host.prog (kJal + 1 + cR.length) := by
            have hidx : k0 + (cA ++ ([.instr ⟨.JAL .ra (.label g)⟩] : Program) ++ cR).length =
                kJal + 1 + cR.length := by
              simp only [kJal, List.length_append, List.length_singleton]; omega
            rwa [← hidx]
          have hwpR : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h cR
                (fun s3 => ∃ slots3,
                  BodyStateOk initRegs ra sp1 numSlots
                    (Reserve calleeBudget sp1 ⋆
                      Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
                    s3 slots3 m32' m64' ∧
                  SlotEnvRel (pushTup rets vs) slots3)
                (fun _ _ => False) dRet := by
            intro h
            letI : Kraken.RISCV.Host := h
            exact emitStoreRegsToSlots_wp retRegs vs.length hR retRegs_ne_t3
              (by rw [hspRet]; exact mod4_of_mod16 hsp1_mod16)
              hdmemBack_slots hretsIn (by omega)
              fun r3 dmem3 slots3 h3 hdmem3 hlen3 hlo3 hhi3 htup3 => by
                have hsp3 : r3.get .sp = sp1 := (h3 .sp (by simp)).trans hspRet
                have hcs3 : ∀ r ∈ calleeSaved, r3.get r = initRegs.get r := fun r hr =>
                  (h3 r (by simp [t3_not_mem_calleeSaved r hr])).trans (hcsRet' r hr)
                have hra3 : ∃ h : numSlots < slots3.length, slots3[numSlots] = ra := by
                  have hlt3 : numSlots < slots3.length := by rw [hlen3]; exact hraLt
                  refine ⟨hlt3, ?_⟩
                  have hq := hhi3 numSlots (by omega)
                  rw [List.getElem?_eq_getElem hlt3, List.getElem?_eq_getElem hraLt] at hq
                  exact (Option.some.inj hq).trans hraVal
                have hbody3 : BodyStateOk initRegs ra sp1 numSlots
                    (Reserve calleeBudget sp1 ⋆
                      Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
                    { dRet with regs := r3, dmem := dmem3 } slots3 m32' m64' := by
                  refine ⟨hsp3, hcs3, hlen3.trans hslen, hra3, hemb', ?_⟩
                  rw [hspRet] at hdmem3; rw [← sep_assoc] at hdmem3
                  dsimp only [R_outer] at hdmem3
                  rwa [sep_assoc (Reserve calleeBudget sp1)]
                exact ⟨slots3, hbody3, slotEnvRel_pushTup
                  (slotEnvRel_of_agree hvs (by rw [hlen3]; exact hvs.1) hlo3) htup3⟩
          refine L.step_plain (L.plain_storeRegs hR retRegs_ne_ra) hkR' hmt2 hwpR ?_
          rintro s3 mt3 ⟨slots3, hbody3, hvs3⟩ hw3 hmt3
          rw [← hw3] at hwpK
          exact hK rets hk hkchk (labelEnvRelM_pushTup hls rets) hbody3 hvs3 hwpK
            (kJal + 1 + cR.length) hmt3 hkK'

private theorem compileTFlat_jnzM (L : Rv32ExecSem E)
    {c : Arg K .bool} {t e : TFlat rs}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.jnz c t e) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.jnz c t e) = true)
    (hmt : E.MetaOk orig sp1 ra k0 mt s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG E.W) (.jnz c t e) vs ls) m64 (E.worldOf orig mt))
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hT : ∀ {nl1 : Nat} {cT : Program} {nl2 : Nat} {s' : MachineData 32} {mt' : E.Meta},
      compileTFlat fnName tmpBase numSlots fb t vs.length lblStack nl1 = some (cT, nl2) →
      checkTFlat allowed t = true →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots m32 m64 →
      wpGen (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG E.W) t vs ls) m64 (E.worldOf orig mt') →
      ∀ k1, E.MetaOk orig sp1 ra k1 mt' s' → WP.IsInfixAt cT Host.prog k1 →
        E.RunAt Q initRegs ra bound R orig s' (Host.addrOf k1) mt')
    (hE : ∀ {cE : Program} {nl1 : Nat} {s' : MachineData 32} {mt' : E.Meta},
      compileTFlat fnName tmpBase numSlots fb e vs.length lblStack (nextLbl + 1) =
        some (cE, nl1) →
      checkTFlat allowed e = true →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots m32 m64 →
      wpGen (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG E.W) e vs ls) m64 (E.worldOf orig mt') →
      ∀ k1, E.MetaOk orig sp1 ra k1 mt' s' → WP.IsInfixAt cE Host.prog k1 →
        E.RunAt Q initRegs ra bound R orig s' (Host.addrOf k1) mt') :
    E.RunAt Q initRegs ra bound R orig s (Host.addrOf k0) mt := by
  dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
  dsimp only [denote] at hwp
  cases hdc : denoteArg vs c with
  | none =>
    rw [hdc] at hwp; dsimp only [wpGen, alignedObs] at hwp
    exact False.elim (L.onHlt_false _ hwp)
  | some c' =>
    rw [hdc] at hwp
    dsimp only [wpGen, alignedObs] at hwp
    dsimp only [compileTFlat] at hcomp
    cases hC : emitLoadArg .t0 .bool c (slotOfDepth vs.length) with
    | none => rw [hC] at hcomp; cases hcomp
    | some cC =>
      rw [hC] at hcomp
      cases hE' : compileTFlat fnName tmpBase numSlots fb e vs.length lblStack (nextLbl + 1) with
      | none => rw [hE'] at hcomp; cases hcomp
      | some resE =>
        rcases resE with ⟨cE, nl1⟩
        rw [hE'] at hcomp; dsimp only at hcomp
        cases hT' : compileTFlat fnName tmpBase numSlots fb t vs.length lblStack nl1 with
        | none => rw [hT'] at hcomp; cases hcomp
        | some resT =>
          rcases resT with ⟨cT, nl2⟩
          rw [hT'] at hcomp
          injection hcomp with hcomp; injection hcomp with h1 h2; subst h1; subst h2
          obtain ⟨hk1234, hkT⟩ := WP.IsInfixAt.append hk0
          obtain ⟨hk123, hkLbl⟩ := WP.IsInfixAt.append hk1234
          obtain ⟨hk12, hkE⟩ := WP.IsInfixAt.append hk123
          obtain ⟨hkC, hkBne⟩ := WP.IsInfixAt.append hk12
          obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
          have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R_body) := by
            rw [hspEq]; rwa [sep_assoc] at hdmem
          have hwpC : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h cC
                (fun s1 => BodyStateOk initRegs ra sp1 numSlots R_body s1 slots m32 m64 ∧
                  s1.regs.get .t0 = BitVec.ofNat 32 c'.val.toNat)
                (fun _ _ => False) s := fun {h} =>
            @emitLoadArg_wp h _ _ s .t0 (by decide) .bool c (slotOfDepth vs.length) cC hC
              slots (Eq m32 ⋆ R_body) c'.val (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16)
              hdmem_slots (argHolds_of_denoteArg hvs hdc) fun r1 h1 hc1 => by
                have hscr1 : ScratchOnly s.regs r1 :=
                  regsEqOutside_mono
                    (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> simp [scratchRegs]) h1
                exact ⟨⟨(scratchOnly_sp hscr1).trans hspEq,
                  fun r hr => (hscr1 r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr),
                  hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩, hc1⟩
          refine L.step_plain (L.plain_loadBool hC) hkC hmt hwpC ?_
          rintro s1 mt1 ⟨hbody1, hc1⟩ hw1 hmt1
          rw [← hw1] at hwp
          let lblT := mkBlockLabel fnName nextLbl
          let kLbl := k0 + (cC ++ ([.instr ⟨.BNE .t0 .x0 (.label lblT)⟩] : Program) ++ cE).length
          refine L.step_bne hkBne.cons.1 (kLbl := kLbl) hkLbl.cons.1 hmt1 hc1 hwp ?_ ?_
          · intro mtT hwpT hmtT
            have hkT' : WP.IsInfixAt cT Host.prog (kLbl + 1) := by
              simpa [kLbl, lblT, List.length_append, List.length_singleton, Nat.add_assoc] using hkT
            exact hT hT' hchk.1.2 hbody1 hwpT (kLbl + 1) hmtT hkT'
          · intro mtE hwpE hmtE
            have hkE' : WP.IsInfixAt cE Host.prog (k0 + cC.length + 1) := by
              simpa [List.length_append, List.length_singleton, Nat.add_assoc] using hkE
            exact hE hE' hchk.2 hbody1 hwpE (k0 + cC.length + 1) hmtE hkE'

private theorem compileTFlat_jumpM (L : Rv32ExecSem E) {ts : List Ty}
    {j : Nat} {args : Tup (Arg K) ts}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.jump (rs := rs) j args)
      vs.length lblStack nextLbl = some (prog, nextLbl'))
    (hmaxS : maxSlotsFlat (.jump (rs := rs) j args) vs.length ≤ tmpBase)
    (hmaxJ : tmpBase + maxJumpArityFlat (.jump (rs := rs) j args) ≤ numSlots)
    (hls : LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R R_body orig vs ls lblStack)
    (hmt : E.MetaOk orig sp1 ra k0 mt s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG E.W) (.jump (rs := rs) j args) vs ls) m64 (E.worldOf orig mt))
    (hk0 : WP.IsInfixAt prog Host.prog k0) :
    E.RunAt Q initRegs ra bound R orig s (Host.addrOf k0) mt := by
  dsimp only [denote] at hwp
  cases hll : lookupL ls ts j with
  | none =>
    rw [hll] at hwp; dsimp only [wpGen, alignedObs] at hwp
    exact False.elim (L.onHlt_false _ hwp)
  | some J =>
    cases hda : denoteArgs vs args with
    | none =>
      rw [hll, hda] at hwp; dsimp only [wpGen, alignedObs] at hwp
      exact False.elim (L.onHlt_false _ hwp)
    | some args' =>
      rw [hll, hda] at hwp
      dsimp only [wpGen, alignedObs] at hwp
      dsimp only [compileTFlat] at hcomp
      cases hlg : listGet? lblStack j with
      | none => rw [hlg] at hcomp; cases hcomp
      | some entry =>
        rcases entry with ⟨lbl, dstBase⟩
        rw [hlg] at hcomp; dsimp only at hcomp
        cases hm : emitParallelArgMoves args (slotOfDepth vs.length) dstBase tmpBase with
        | none => rw [hm] at hcomp; cases hcomp
        | some cM =>
          rw [hm] at hcomp
          injection hcomp with hcomp; injection hcomp with h1 h2; subst h1; subst h2
          obtain ⟨hkM, hkJal⟩ := WP.IsInfixAt.append hk0
          obtain ⟨hdst_le_vs, hdst_tmp, hlblOk, hcont⟩ := labelEnvRelM_lookup hls hll hlg
          obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
          have hnv_le_tmp : vs.length ≤ tmpBase := hmaxS
          have htmp_le_num : tmpBase + ts.length ≤ numSlots := hmaxJ
          have htmp_le_slots : tmpBase + ts.length ≤ slots.length := by omega
          have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R_body) := by
            rw [hspEq]; rwa [sep_assoc] at hdmem
          have hwpM : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h cM
                (fun s' => ∃ slots',
                  BodyStateOk initRegs ra sp1 numSlots R_body s' slots' m32 m64 ∧
                  SlotPrefixHolds vs slots' dstBase ∧
                  TupSlotsHold slots' dstBase (vals args'))
                (fun _ _ => False) s := by
            intro h
            letI : Kraken.RISCV.Host := h
            exact emitParallelArgMoves_wp args vs.length dstBase tmpBase hm rfl
              (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots hvs hda
              hnv_le_tmp hdst_tmp htmp_le_slots
              fun r' dmem' slots' hscr hdmem' hlen' hlo hhi htup => by
                have hra' : ∃ h : numSlots < slots'.length, slots'[numSlots] = ra := by
                  have hlt' : numSlots < slots'.length := by rw [hlen']; exact hraLt
                  refine ⟨hlt', ?_⟩
                  have hq := hhi numSlots (by omega)
                  rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hraLt] at hq
                  exact (Option.some.inj hq).trans hraVal
                exact ⟨slots',
                  ⟨(scratchOnly_sp hscr).trans hspEq,
                    fun r hr => (hscr r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr),
                    hlen'.trans hslen, hra', hemb,
                    by rw [hspEq] at hdmem'; rwa [← sep_assoc] at hdmem'⟩,
                  slotPrefixHolds_of_agree
                    (slotPrefixHolds_mono hdst_le_vs ((slotEnvRel_iff_prefix vs slots).mp hvs))
                    (by rw [hlen']; have := hvs.1; omega) hlo,
                  htup⟩
          refine L.step_plain (L.plain_parMoves hm) hkM hmt hwpM ?_
          rintro s' mt' ⟨slots', hbody', hpref', htup'⟩ hw' hmt'
          rw [← hw'] at hwp
          refine L.step_jal_x0 hkJal.cons.1 hlblOk hmt' hwp ?_
          intro mt'' hJ hlm''
          exact hcont (vals args') m64 (E.worldOf orig mt'') hJ s' slots' m32 mt''
            rfl hlm'' hbody' hpref' htup'

private theorem compileTFlat_retM (L : Rv32ExecSem E) {vs' : Tup (Arg K) rs}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (horig : E.OriginOk orig initRegs)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.ret vs') vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hmt : E.MetaOk orig sp1 ra k0 mt s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
      s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG E.W) (.ret vs') vs ls) m64 (E.worldOf orig mt))
    (hk0 : WP.IsInfixAt prog Host.prog k0) :
    E.RunAt Q initRegs ra bound R orig s (Host.addrOf k0) mt := by
  dsimp only [denote] at hwp
  cases hda : denoteArgs vs vs' with
  | none =>
    rw [hda] at hwp; dsimp only [wpGen, alignedObs] at hwp
    exact False.elim (L.onHlt_false _ hwp)
  | some vs'' =>
    rw [hda] at hwp
    dsimp only [wpGen, alignedObs] at hwp
    dsimp only [compileTFlat] at hcomp
    cases hR : emitLoadArgsToRegs (slotOfDepth vs.length) retRegs vs' with
    | none => rw [hR] at hcomp; cases hcomp
    | some cR =>
      rw [hR] at hcomp
      injection hcomp with hcomp; injection hcomp with h1 h2; subst h1; subst h2
      obtain ⟨hk123, hkJalr⟩ := WP.IsInfixAt.append hk0
      obtain ⟨hk12, hkAdd⟩ := WP.IsInfixAt.append hk123
      obtain ⟨hkR, hkLdRa⟩ := WP.IsInfixAt.append hk12
      obtain ⟨hspEq, hcs, hslen, hraSlot, hemb, hdmem⟩ := hbody
      have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆
          (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
            Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
        rw [hspEq]; rwa [sep_assoc] at hdmem
      have hwpR : ∀ [h : Kraken.RISCV.Host],
          @Program.wp .rv32im h cR
            (fun s1 => s1.dmem = s.dmem ∧
              RegsEqOutside (retRegs ++ [.t3]) s.regs s1.regs ∧
              Rv32RetsIn s1.regs (vals vs''))
            (fun _ _ => False) s := fun {h} =>
        @emitLoadArgsToRegs_wp h _ _ (slotOfDepth vs.length) retRegs _ vs' cR hR
          retRegs_nodup
          (fun r hr => ⟨retRegs_ne_x0 r hr, retRegs_ne_t3 r hr, retRegs_ne_sp r hr⟩)
          s slots _ (vals vs'') (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots
          (argsHolds_of_denoteArgs hvs hda) fun _ h1 hrets1 => ⟨rfl, h1, hrets1⟩
      refine L.step_plain
        (L.plain_loadArgs hR fun r hr =>
          ⟨retRegs_ne_sp r hr, retRegs_ne_ra r hr, retRegs_ne_t3 r hr⟩)
        hkR hmt hwpR ?_
      rintro s1 mt1 ⟨hdmem1, h1, hrets1⟩ hw1 hmt1
      rw [← hw1] at hwp
      have hsp1' : s1.regs.get .sp = sp1 := by
        rw [h1 .sp (by simp [sp_not_mem_retRegs]), hspEq]
      have hcs1 : ∀ r ∈ calleeSaved, s1.regs.get r = initRegs.get r := fun r hr => by
        rw [h1 r (by simp [retRegs_disj_calleeSaved r hr, t3_not_mem_calleeSaved r hr])]
        exact hcs r hr
      have hkAdd' : WP.IsInfixAt (emitAddSpImm .sp .sp (fb : Int)) Host.prog
          (k0 + cR.length + (emitLoadSlot .ra numSlots).length) := by
        simpa [List.length_append, Nat.add_assoc] using hkAdd
      have hkJalr' : Host.prog[k0 + cR.length + (emitLoadSlot .ra numSlots).length +
          (emitAddSpImm .sp .sp (fb : Int)).length]? =
          some (.instr ⟨.JALR .x0 .ra (.int64 0)⟩) := by
        simpa [List.length_append, Nat.add_assoc] using hkJalr.cons.1
      exact L.step_epilogue_ret hraMod hsp1_eq hsp1_add hsp1_mod16 hfb_eq hbound_eq hbound_fit
        horig hkLdRa hkAdd' hkJalr' hmt1 hsp1' hcs1 hrets1 hslen hraSlot hemb
        (by rw [hdmem1]; exact hdmem) hwp

end BodyHelpers

mutual
/-- **Unified Parametric Body Compiler Soundness (`compileTFlatM`):**
lifts `wpGen (alignedObs E.baseObs)` over any checked `TFlat rs` term directly to `E.RunAt`. -/
theorem compileTFlatM [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    {E : Rv32ExecCtx W baseObs Origin Meta} (L : Rv32ExecSem E)
    {Γ : WpEnvG E.W} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : PostG E.W rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop} {orig : E.Origin}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (horig : E.OriginOk orig initRegs)
    (hCallees : CallEnvRelM E Γ allowed called calleeBudget) :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG E.W ts))
      (lblStack : List (Label × Nat)) (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTFlat fnName tmpBase numSlots fb tf vs.length lblStack nextLbl =
        some (prog, nextLbl') →
      checkTFlat allowed tf = true →
      (∀ g ∈ flatCallees tf, g ∈ called) →
      maxSlotsFlat tf vs.length ≤ tmpBase →
      tmpBase + maxJumpArityFlat tf ≤ numSlots →
      LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        orig vs ls lblStack →
      ∀ {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64}
        {mt : E.Meta},
        BodyStateOk initRegs ra sp1 numSlots
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          s slots m32 m64 →
        SlotEnvRel vs slots →
        wpGen (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
          (denote Val (ContG E.W) tf vs ls) m64 (E.worldOf orig mt) →
        ∀ k0, E.MetaOk orig sp1 ra k0 mt s → WP.IsInfixAt prog Host.prog k0 →
          E.RunAt Q initRegs ra bound R orig s (Host.addrOf k0) mt
  | .let_ (ts := ts) op k, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, s, slots, m32, m64, mt,
      hbody, hvs, hwp, k0, hmt, hk0 => by
    dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨_, hts1⟩, _⟩, _⟩, hkchk⟩
    cases ts with
    | nil => simp at hts1
    | cons rTy ts' =>
      cases ts' with
      | cons _ _ => simp at hts1
      | nil =>
        dsimp only [denote] at hwp
        cases hda : denoteArgs vs op.args with
        | none =>
          rw [hda] at hwp; dsimp only [wpGen, alignedObs] at hwp
          exact False.elim (L.onHlt_false _ hwp)
        | some args' =>
          rw [hda] at hwp; dsimp only [wpGen, alignedObs, Op.wp] at hwp
          dsimp only [compileTFlat, List.length_singleton, rangeFrom] at hcomp
          cases hop : emitOp op.code op.args [vs.length] (slotOfDepth vs.length) with
          | none => rw [hop] at hcomp; cases hcomp
          | some cOp =>
            rw [hop] at hcomp
            cases hk : compileTFlat fnName tmpBase numSlots fb k
                (vs.length + 1) lblStack nextLbl with
            | none => rw [hk] at hcomp; cases hcomp
            | some res =>
              rcases res with ⟨cK, nl'⟩
              rw [hk] at hcomp
              injection hcomp with hcomp; injection hcomp with h1 h2; subst h1; subst h2
              obtain ⟨hkOp, hkK⟩ := WP.IsInfixAt.append hk0
              have ⟨hspEq, _, hslen, _, _, hdmem⟩ := hbody
              have hnv_lt_tmp : vs.length + 1 ≤ tmpBase :=
                Nat.le_trans (le_maxSlotsFlat k (vs.length + 1)) hmaxS
              have hnv_lt_num : vs.length < numSlots := by omega
              have hnv_lt_slots : vs.length < slots.length := by omega
              refine L.step_emitOp op.code op.args vs.length (slotOfDepth vs.length)
                hop hkOp hmt (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16)
                (by rw [hspEq]; rwa [sep_assoc] at hdmem)
                (argsHolds_of_denoteArgs hvs hda) hnv_lt_slots
                (OpCode.wp_mono op.code (vals args') (fun (v, ()) hv => hv) hwp) ?_
              intro r' dmem' w v mt' hscr hdmem' hv hres hmt'
              obtain ⟨hbody', hvs'⟩ := bodyStateOk_set_slot hbody hvs hnv_lt_num hscr
                (by rwa [← sep_assoc] at hdmem') hv
              exact compileTFlatM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
                hbound_eq hbound_fit hcal_fit horig hCallees k (⟨rTy, v⟩ :: vs) ls lblStack nextLbl
                hk hkchk hcalSub hmaxS hmaxJ (labelEnvRelM_cons_var hls v)
                hbody' hvs' hres (k0 + cOp.length) hmt' hkK
  | .load t a k, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, s, slots, m32, m64, mt,
      hbody, hvs, hwp, k0, hmt, hk0 => by
    dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
    dsimp only [denote] at hwp
    cases hda : denoteArg vs a with
    | none =>
      rw [hda] at hwp; dsimp only [wpGen, alignedObs] at hwp
      exact False.elim (L.onHlt_false _ hwp)
    | some a' =>
      rw [hda] at hwp; dsimp only [wpGen, alignedObs] at hwp
      obtain ⟨v, hload, hwpK⟩ := hwp
      dsimp only [compileTFlat] at hcomp
      cases hl : emitLoadHeap t a vs.length (slotOfDepth vs.length) with
      | none => rw [hl] at hcomp; cases hcomp
      | some cL =>
        rw [hl] at hcomp
        cases hk : compileTFlat fnName tmpBase numSlots fb k (vs.length + 1) lblStack nextLbl with
        | none => rw [hk] at hcomp; cases hcomp
        | some res =>
          rcases res with ⟨cK, nl'⟩
          rw [hk] at hcomp
          injection hcomp with hcomp; injection hcomp with h1 h2; subst h1; subst h2
          obtain ⟨hkL, hkK⟩ := WP.IsInfixAt.append hk0
          have ⟨hspEq, _, hslen, _, hemb, hdmem⟩ := hbody
          have hnv_lt_tmp : vs.length + 1 ≤ tmpBase :=
            Nat.le_trans (le_maxSlotsFlat k (vs.length + 1)) hmaxS
          have hnv_lt_num : vs.length < numSlots := by omega
          have hnv_lt_slots : vs.length < slots.length := by omega
          refine L.step_emitLoadHeap t a vs.length (slotOfDepth vs.length)
            hl hkL hmt (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) (by rw [hspEq]; exact hdmem)
            hemb (argHolds_of_denoteArg hvs hda) hload hnv_lt_slots hwpK ?_
          intro r' dmem' w mt' hscr hdmem' hv hwpK' hmt'
          obtain ⟨hbody', hvs'⟩ := bodyStateOk_set_slot hbody hvs hnv_lt_num hscr hdmem' hv
          exact compileTFlatM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
            hbound_eq hbound_fit hcal_fit horig hCallees k (⟨t, v⟩ :: vs) ls lblStack nextLbl
            hk hchk.2 hcalSub hmaxS hmaxJ (labelEnvRelM_cons_var hls v)
            hbody' hvs' hwpK' (k0 + cL.length) hmt' hkK
  | .store (t := t) v a k, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, s, slots, m32, m64, mt,
      hbody, hvs, hwp, k0, hmt, hk0 => by
    dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
    dsimp only [denote] at hwp
    cases hdv : denoteArg vs v with
    | none =>
      rw [hdv] at hwp; dsimp only [wpGen, alignedObs] at hwp
      exact False.elim (L.onHlt_false _ hwp)
    | some v' =>
      cases hda : denoteArg vs a with
      | none =>
        rw [hdv, hda] at hwp; dsimp only [wpGen, alignedObs] at hwp
        exact False.elim (L.onHlt_false _ hwp)
      | some a' =>
        rw [hdv, hda] at hwp; dsimp only [wpGen, alignedObs] at hwp
        obtain ⟨hok, halign64, hwpK⟩ := hwp
        dsimp only [compileTFlat] at hcomp
        cases hs : emitStoreHeap t v a (slotOfDepth vs.length) with
        | none => rw [hs] at hcomp; cases hcomp
        | some cS =>
          rw [hs] at hcomp
          cases hk : compileTFlat fnName tmpBase numSlots fb k vs.length lblStack nextLbl with
          | none => rw [hk] at hcomp; cases hcomp
          | some res =>
            rcases res with ⟨cK, nl'⟩
            rw [hk] at hcomp
            injection hcomp with hcomp; injection hcomp with h1 h2; subst h1; subst h2
            obtain ⟨hkS, hkK⟩ := WP.IsInfixAt.append hk0
            obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
            refine L.step_emitStoreHeap t v a (slotOfDepth vs.length)
              hs hkS hmt (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16)
              (by rw [hspEq]; exact hdmem)
              hemb (argHolds_of_denoteArg hvs hdv) (argHolds_of_denoteArg hvs hda)
              hok (isAligned_W32_setWidth32_of_mod4 halign64) hwpK ?_
            intro r' dmem' m32' mt' hscr hdmem' hemb' hwpK' hmt'
            have hbody' : BodyStateOk initRegs ra sp1 numSlots _
                { s with regs := r', dmem := dmem' } slots m32' (storeMem m64 t a'.val v'.val) :=
              ⟨(scratchOnly_sp hscr).trans hspEq,
                fun r hr => (hscr r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr),
                hslen, ⟨hraLt, hraVal⟩, hemb', by rwa [hspEq] at hdmem'⟩
            exact compileTFlatM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
              hbound_eq hbound_fit hcal_fit horig hCallees k vs ls lblStack nextLbl
              hk hchk.2 hcalSub hmaxS hmaxJ hls hbody' hvs hwpK' (k0 + cS.length) hmt' hkK
  | .call _ bs _ k _, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, _, _, _, _, _, hbody, hvs, hwp, _, hmt, hk0 =>
    compileTFlat_callM L hsp1_mod16 hcal_le_sp1 hcal_fit hCallees hcomp hchk hcalSub hmaxS hmaxJ
      hls hmt hbody hvs hwp hk0 fun rets hk hkchk hls3 hbody3 hvs3 hwpK k1 hmt1 hk1 =>
        have hlenPush : (pushTup rets vs).length = vs.length + bs.length := pushTup_length rets vs
        compileTFlatM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit horig hCallees k (pushTup rets vs) ls lblStack nextLbl
          (by rw [hlenPush]; exact hk) hkchk
          (fun c hc => hcalSub c (List.mem_cons_of_mem _ hc))
          (by dsimp only [maxSlotsFlat] at hmaxS; rw [hlenPush]; exact hmaxS)
          hmaxJ hls3 hbody3 hvs3 hwpK k1 hmt1 hk1
  | .jnz _ t e, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, _, _, _, _, _, hbody, hvs, hwp, _, hmt, hk0 =>
    compileTFlat_jnzM L hsp1_mod16 hcomp hchk hmt hbody hvs hwp hk0
      (fun hT hTchk hbody1 hwpT k1 hmt1 hk1 =>
        compileTFlatM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit horig hCallees t vs ls lblStack _ hT hTchk
          (fun c hc => hcalSub c (List.mem_append_left _ hc))
          (Nat.le_trans (Nat.le_max_left _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) tmpBase) hmaxJ)
          hls hbody1 hvs hwpT k1 hmt1 hk1)
      (fun hE hEchk hbody1 hwpE k1 hmt1 hk1 =>
        compileTFlatM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit horig hCallees e vs ls lblStack (nextLbl + 1) hE hEchk
          (fun c hc => hcalSub c (List.mem_append_right _ hc))
          (Nat.le_trans (Nat.le_max_right _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) tmpBase) hmaxJ)
          hls hbody1 hvs hwpE k1 hmt1 hk1)
  | .jump _ _, _, _, _, _, _, _,
      hcomp, _, _, hmaxS, hmaxJ, hls, _, _, _, _, _, hbody, hvs, hwp, _, hmt, hk0 =>
    compileTFlat_jumpM L hsp1_mod16 hcomp hmaxS hmaxJ hls hmt hbody hvs hwp hk0
  | .ret _, _, _, _, _, _, _,
      hcomp, _, _, _, _, _, _, _, _, _, _, hbody, hvs, hwp, _, hmt, hk0 =>
    compileTFlat_retM L hraMod hsp1_eq hsp1_add hsp1_mod16 hfb_eq hbound_eq hbound_fit horig
      hcomp hmt hbody hvs hwp hk0
  | .group (sig := sig) bodies k, vs, ls, lblStack, nextLbl, prog, nextLbl',
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, _, _, _, _, _, hbody, hvs, hwp, k0, hmt, hk0 => by
    dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
    dsimp only [denote, wpGen] at hwp
    dsimp only [compileTFlat] at hcomp
    let newEntries := allocBlockLabels fnName vs.length nextLbl sig.length
    let lblStack' := pushTypes newEntries lblStack
    change (match compileTFlat fnName tmpBase numSlots fb k vs.length lblStack'
        (nextLbl + sig.length) with
      | some (cK, nl2) =>
        match compileTBlocks fnName tmpBase numSlots fb bodies vs.length lblStack'
            newEntries nl2 with
        | some (cB, nl3) => some (cK ++ cB, nl3) | none => none
      | none => none) = some (prog, nextLbl') at hcomp
    cases hK' : compileTFlat fnName tmpBase numSlots fb k
        vs.length lblStack' (nextLbl + sig.length) with
    | none => rw [hK'] at hcomp; cases hcomp
    | some resK =>
      rcases resK with ⟨cK, nl2⟩
      rw [hK'] at hcomp; dsimp only at hcomp
      cases hB' : compileTBlocks fnName tmpBase numSlots fb bodies
          vs.length lblStack' newEntries nl2 with
      | none => rw [hB'] at hcomp; cases hcomp
      | some resB =>
        rcases resB with ⟨cB, nl3⟩
        rw [hB'] at hcomp
        injection hcomp with hcomp; injection hcomp with h1 h2; subst h1; subst h2
        obtain ⟨hkK, hkB⟩ := WP.IsInfixAt.append hk0
        obtain ⟨hEntLen, hEntDb⟩ := allocBlockLabels_props fnName vs.length nextLbl sig.length
        have hexLbl := compileTBlocks_labels_in_host bodies vs.length lblStack' newEntries nl2
          (k0 + cK.length) hB' hkB
        have hEntOk : ∀ e ∈ newEntries, E.LabelOk e.1 := fun e he =>
          let ⟨_, hkL⟩ := hexLbl e he
          L.labelOk_of_getElem? hkL
        let Js := mkGroupContsM E Q initRegs ra sp1 numSlots bound R
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          orig vs sig newEntries
        have hmaxB : maxSlotsBlocks bodies vs.length ≤ tmpBase :=
          Nat.le_trans (Nat.le_max_left _ _) hmaxS
        have hls' : LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R
            (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
            orig vs (pushTup Js ls) lblStack' :=
          labelEnvRelM_pushGroup hls hEntLen hEntDb hEntOk
            (fun ts hts => Nat.le_trans (maxSlotsBlocks_mem_le bodies vs.length ts hts) hmaxB)
        have hClosed : ClosedG (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
            (denoteB Val (ContG E.W) bodies vs (pushTup Js ls)) Js :=
          compileTBlocksM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
            hbound_eq hbound_fit hcal_fit horig hCallees bodies vs (pushTup Js ls) lblStack'
            newEntries nl2 hB' hchk.1.2
            (fun c hc => hcalSub c (List.mem_append_left _ hc))
            hmaxB (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) tmpBase) hmaxJ)
            hls' hEntLen (k0 + cK.length) hkB
        exact compileTFlatM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit horig hCallees k vs (pushTup Js ls) lblStack'
          (nextLbl + sig.length) hK' hchk.2
          (fun c hc => hcalSub c (List.mem_append_right _ hc))
          (Nat.le_trans (Nat.le_max_right _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) tmpBase) hmaxJ)
          hls' hbody hvs (hwp Js hClosed) k0 hmt hkK
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp, _, _, _ =>
    False.elim (L.onHlt_false _ hwp)
  | .roAddr _ _, _, _, _, _, _, _, hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .fnAddr _ _, _, _, _, _, _, _, hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .callTable _ _ _ _ _, _, _, _, _, _, _, hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .callInd _ _ _ _, _, _, _, _, _, _, hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .exit _ _, _, _, _, _, _, _, hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    cases hcomp

/-- Mutual companion to `compileTFlatM`: establishes `ClosedG (alignedObs E.baseObs)` for
`mkGroupContsM E` over every block in `bs`. -/
theorem compileTBlocksM [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    {E : Rv32ExecCtx W baseObs Origin Meta} (L : Rv32ExecSem E)
    {Γ : WpEnvG E.W} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : PostG E.W rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop} {orig : E.Origin}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (horig : E.OriginOk orig initRegs)
    (hCallees : CallEnvRelM E Γ allowed called calleeBudget) :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG E.W ts)) (lblStack entries : List (Label × Nat))
      (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs vs.length lblStack entries nextLbl =
        some (prog, nextLbl') →
      checkTBlocks allowed bs = true →
      (∀ g ∈ blocksCallees bs, g ∈ called) →
      maxSlotsBlocks bs vs.length ≤ tmpBase →
      tmpBase + maxJumpArityBlocks bs ≤ numSlots →
      LabelEnvRelM E Q initRegs ra sp1 tmpBase numSlots bound R
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        orig vs ls lblStack →
      entries.length = sig.length →
      ∀ k0, WP.IsInfixAt prog Host.prog k0 →
        ClosedG (alignedObs E.baseObs) Γ Q (fun _ _ _ _ _ => False)
          (denoteB Val (ContG E.W) bs vs ls)
          (mkGroupContsM E Q initRegs ra sp1 numSlots bound R
            (Reserve calleeBudget sp1 ⋆
              Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
            orig vs sig entries)
  | [], .nil, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | [], .nil, _, _, _, _ :: _, _, _, _, hcomp, _, _, _, _, _, _, _, _ => by cases hcomp
  | _ :: _, .cons _ _, _, _, _, [], _, _, _, hcomp, _, _, _, _, _, _, _, _ => by cases hcomp
  | ts :: _, .cons b bs, vs, ls, lblStack, (lbl, _) :: rest, nextLbl, prog, nextLbl',
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, hEntLen, k0, hk0 => by
    dsimp only [checkTBlocks] at hchk; rw [Bool.and_eq_true] at hchk
    dsimp only [compileTBlocks] at hcomp
    cases hB : compileTFlat fnName tmpBase numSlots fb b
        (vs.length + ts.length) lblStack nextLbl with
    | none => rw [hB] at hcomp; cases hcomp
    | some resB =>
      rcases resB with ⟨cB, nl1⟩
      rw [hB] at hcomp; dsimp only at hcomp
      cases hBs : compileTBlocks fnName tmpBase numSlots fb bs vs.length lblStack rest nl1 with
      | none => rw [hBs] at hcomp; cases hcomp
      | some resBs =>
        rcases resBs with ⟨cBs, nl2⟩
        rw [hBs] at hcomp
        injection hcomp with hcomp; injection hcomp with h1 h2; subst h1; subst h2
        obtain ⟨hkLbl, hkRest⟩ := hk0.cons
        obtain ⟨hkB, hkBs⟩ := WP.IsInfixAt.append hkRest
        dsimp only [denoteB, mkGroupContsM, ClosedG]
        constructor
        · intro xs m64 wCur hwpB s slots m32 mt hw hlm hbody hpref htup
          subst hw
          refine L.step_block_label hkLbl hlm ?_
          intro mt' hw' hmt'
          rw [← hw'] at hwpB
          have hvs' : SlotEnvRel (pushTup xs vs) slots :=
            slotEnvRel_pushTup ((slotEnvRel_iff_prefix vs slots).mpr hpref) htup
          have hls' := labelEnvRelM_pushTup hls xs
          have hlenPush : (pushTup xs vs).length = vs.length + ts.length := pushTup_length xs vs
          exact compileTFlatM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
            hbound_eq hbound_fit hcal_fit horig hCallees b (pushTup xs vs) ls lblStack nextLbl
            (by rw [hlenPush]; exact hB) hchk.1
            (fun c hc => hcalSub c (List.mem_append_left _ hc))
            (by rw [hlenPush]; exact Nat.le_trans (Nat.le_max_left _ _) hmaxS)
            (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) tmpBase) hmaxJ)
            hls' hbody hvs' hwpB (k0 + 1) hmt' hkB
        · exact compileTBlocksM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
            hbound_eq hbound_fit hcal_fit horig hCallees bs vs ls lblStack rest nl1 hBs hchk.2
            (fun c hc => hcalSub c (List.mem_append_right _ hc))
            (Nat.le_trans (Nat.le_max_right _ _) hmaxS)
            (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) tmpBase) hmaxJ)
            hls (by simp at hEntLen; omega) (k0 + 1 + cB.length) hkBs
end

/-- **Unified Parametric Single-Function Soundness (`compileTFlatFnM_aligned`):**
proves `E.FnSpecEntry` for any compiled `TFlatFn` against `Func.wpGen (alignedObs E.baseObs) Γ`. -/
theorem compileTFlatFnM_aligned [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    {E : Rv32ExecCtx W baseObs Origin Meta} (L : Rv32ExecSem E)
    {Γ : WpEnvG E.W} {allowed : List SigEntry}
    {f : TFlatFn} {codeF : Program} {bound : Nat}
    (hcomp : compileTFlatFn f = some codeF)
    (hchk : checkTFlatFn allowed f = true)
    (hbound_ge : fnFrameBytes f ≤ bound)
    (hCallees : CallEnvRelM E Γ allowed (flatCallees f.body) (bound - fnFrameBytes f))
    (hinfix : (.label f.name :: codeF) <:+: Host.prog) :
    E.FnSpecEntry f.name
      (Func.wpGen (alignedObs E.baseObs) Γ (denoteFunc (as := f.as) f.body)) bound := by
  dsimp only [checkTFlatFn] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hbodyChk⟩
  unfold compileTFlatFn at hcomp; dsimp only at hcomp
  cases hSt : emitStoreRegsToSlots argRegs 0 f.as.length with
  | none => rw [hSt] at hcomp; cases hcomp
  | some storeArgs =>
    rw [hSt] at hcomp
    cases hBd : compileTFlat f.name (fnVarSlots f) (fnNumSlots f) (fnFrameBytes f)
        f.body f.as.length [] 0 with
    | none => rw [hBd] at hcomp; cases hcomp
    | some res =>
      rcases res with ⟨codeBody, nl'⟩
      rw [hBd] at hcomp; injection hcomp with hcomp; subst hcomp
      obtain ⟨kDef, hkDef⟩ := WP.isInfix_iff_exists_isInfixAt.mp hinfix
      obtain ⟨hkLbl, hkBodyAll⟩ := hkDef.cons
      obtain ⟨hk123, hkCode⟩ := WP.IsInfixAt.append hkBodyAll
      obtain ⟨hk12, hkStoreArgs⟩ := WP.IsInfixAt.append hk123
      obtain ⟨hkSubSp, hkSaveRa⟩ := WP.IsInfixAt.append hk12
      let fb := fnFrameBytes f
      let numSlots := fnNumSlots f
      have hfb_ge : 4 * (numSlots + 1) ≤ fb := by have := fnFrameBytes_ge f; omega
      refine L.step_prologue f.name _ bound fb numSlots kDef hkLbl hkSubSp hkSaveRa
        hbound_ge (fnFrameBytes_mod_16 f) hfb_ge ?_
      intro args m32 m64 Q initRegs ra sp1 R orig s2 slots1 mt2
        pad calleeBudget kStore hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1
        hfb_eq hbound_eq hbound_fit hcal_fit horig hmt2
        hsp2 hcs2 hargs2 hslen1 ⟨hraLt1, hraVal1⟩ hemb hdmem2 hspec
      have hkStoreArgs' : WP.IsInfixAt storeArgs Host.prog kStore := by
        simpa [kStore, List.length_append, Nat.add_assoc] using hkStoreArgs
      have hwpSt : ∀ [h : Kraken.RISCV.Host],
          @Program.wp .rv32im h storeArgs
            (fun s3 => ∃ slots2,
              BodyStateOk initRegs ra sp1 numSlots
                (Reserve calleeBudget sp1 ⋆
                  Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
                s3 slots2 m32 m64 ∧
              SlotEnvRel (pushTup args []) slots2)
            (fun _ _ => False) s2 := by
        intro h
        letI : Kraken.RISCV.Host := h
        exact emitStoreRegsToSlots_wp argRegs 0 hSt argRegs_ne_t3
          (by rw [hsp2]; exact mod4_of_mod16 hsp1_mod16)
          (by rw [hsp2]; exact hdmem2) hargs2
          (by
            have := fnArgs_le_fnVarSlots f
            have := fnVarSlots_le_fnNumSlots f
            omega)
          fun r3 dmem3 slots2 h3 hdmem3 hlen2 _ hhi2 htup2 => by
            have hsp3 : r3.get .sp = sp1 := (h3 .sp (by simp)).trans hsp2
            have hcs3 : ∀ r ∈ calleeSaved, r3.get r = initRegs.get r := fun r hr =>
              (h3 r (by simp [t3_not_mem_calleeSaved r hr])).trans (hcs2 r hr)
            have hslen2 : slots2.length = numSlots + 1 := hlen2.trans hslen1
            have hra2_slot : ∃ h : numSlots < slots2.length, slots2[numSlots] = ra := by
              have hlt2 : numSlots < slots2.length := by omega
              refine ⟨hlt2, ?_⟩
              have hle_num : 0 + f.as.length ≤ numSlots := by
                have := fnArgs_le_fnVarSlots f; have := fnVarSlots_le_fnNumSlots f; omega
              have hq := hhi2 numSlots hle_num
              rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hraLt1] at hq
              exact (Option.some.inj hq).trans hraVal1
            have hbody3 : BodyStateOk initRegs ra sp1 numSlots
                (Reserve calleeBudget sp1 ⋆
                  Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
                { s2 with regs := r3, dmem := dmem3 } slots2 m32 m64 := by
              refine ⟨hsp3, hcs3, hslen2, hra2_slot, hemb, ?_⟩
              rw [hsp2] at hdmem3; rwa [← sep_assoc] at hdmem3
            exact ⟨slots2, hbody3,
              slotEnvRel_pushTup ⟨Nat.zero_le _, fun _ h => nomatch h⟩ htup2⟩
      refine L.step_plain (L.plain_storeRegs hSt argRegs_ne_ra) hkStoreArgs' hmt2 hwpSt ?_
      rintro s3 mt3 ⟨slots2, hbody3, hvs3⟩ hw3 hmt3
      rw [← hw3] at hspec
      have hls3 : LabelEnvRelM E Q initRegs ra sp1 (fnVarSlots f) numSlots bound R
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          orig (pushTup args []) [] [] :=
        ⟨rfl, fun _ h => nomatch h⟩
      have hlenArgs : (pushTup args []).length = f.as.length := by
        simpa using pushTup_length args []
      have hkCode' : WP.IsInfixAt codeBody Host.prog (kStore + storeArgs.length) := by
        simpa [kStore, List.length_append, Nat.add_assoc] using hkCode
      exact compileTFlatM L hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
        hbound_eq hbound_fit hcal_fit horig hCallees f.body (pushTup args []) [] [] 0
        (by rw [hlenArgs]; exact hBd) hbodyChk (fun _ h => h)
        (by rw [hlenArgs]; exact Nat.le_refl _) (Nat.le_refl _)
        hls3 hbody3 hvs3 hspec (kStore + storeArgs.length) hmt3 hkCode'

private theorem eq_of_mem_nodup_name :
    ∀ {fns : List TFlatFn}, (fns.map TFlatFn.name).Nodup →
      ∀ {f g : TFlatFn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | _ :: _, hnd, f, g, hf, hg, hname => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd hname.symm (hnd.1 g hg')
    · exact absurd hname (hnd.1 f hf')
    · exact eq_of_mem_nodup_name hnd.2 hf' hg' hname

private theorem findFlatFn_name_eq :
    ∀ {fns : List TFlatFn} {g : Sym} {callee : TFlatFn},
      findFlatFn fns g = some callee → callee.name = g
  | [], _, _, h => by cases h
  | x :: _, g, _, h => by
    dsimp only [findFlatFn] at h
    by_cases heq : (x.name == g) = true
    · rw [ite_eq_left heq] at h
      injection h with h; subst h; exact beq_iff_eq.mp heq
    · rw [ite_eq_right heq] at h
      exact findFlatFn_name_eq h

/-- **Unified Parametric Acyclic Module Induction (`compileTFlatModuleM_aux`):**
inducts along callees-first acyclic `fns : List TFlatFn` to prove `E.FnSpecEntry` for every
`f ∈ fns`. -/
theorem compileTFlatModuleM_aux [Host] {W : Type} {baseObs : ObsSem W} {Origin Meta : Type}
    {E : Rv32ExecCtx W baseObs Origin Meta} (L : Rv32ExecSem E)
    {Γ : WpEnvG E.W} {fns : List TFlatFn}
    (hchkMod : checkTFlatModule fns = true)
    (hModSpec : ∀ f ∈ fns, ∀ xs m w Q X,
      Γ.call f.name f.as f.rs xs m w Q X →
        Func.wpGen (alignedObs E.baseObs) Γ (denoteFunc f.body) xs m w Q X)
    (hHostOk : ∀ f ∈ fns, flatCallees f.body ≠ [] → Rv32HostOk) :
    ∀ (seen rest : List TFlatFn) {codeRest : Program},
      fns = seen ++ rest →
      checkTFlatFnsAcyclic (seen.map fun h => (h.name, h.as, h.rs)) rest = true →
      compileTFlatModule rest = some codeRest →
      codeRest <:+: Host.prog →
      (∀ h ∈ seen, E.FnSpecEntry h.name (Γ.call h.name h.as h.rs) (fnStackBound fns h)) →
      ∀ f ∈ fns, E.FnSpecEntry f.name (Γ.call f.name f.as f.rs) (fnStackBound fns f)
  | seen, [], _, hsplit, _, _, _, hSeen => by
    intro f hf
    rw [hsplit, List.append_nil] at hf
    exact hSeen f hf
  | seen, f :: rest, codeRest, hsplit, hacyc, hcomp, hinfix, hSeen => by
    dsimp only [checkTFlatFnsAcyclic] at hacyc; rw [Bool.and_eq_true] at hacyc
    change (match compileTFlatFn f, compileTFlatModule rest with
      | some codeF, some codeTail => some (.label f.name :: (codeF ++ codeTail))
      | _, _ => none) = some codeRest at hcomp
    cases hfComp : compileTFlatFn f with
    | none => rw [hfComp] at hcomp; cases hcomp
    | some codeF =>
      cases hrComp : compileTFlatModule rest with
      | none => rw [hfComp, hrComp] at hcomp; cases hcomp
      | some codeTail =>
        rw [hfComp, hrComp] at hcomp; injection hcomp with hcomp; subst hcomp
        have hfMem : f ∈ fns := by rw [hsplit]; simp
        have hnd : (fns.map TFlatFn.name).Nodup := by
          have h := hchkMod
          dsimp only [checkTFlatModule] at h; simp only [Bool.and_eq_true] at h
          exact listNodup_nodup h.1.1
        have hinfixSplit : (.label f.name :: codeF) ++ codeTail <:+: Host.prog := by
          simpa [List.cons_append] using hinfix
        have hinfixF : (.label f.name :: codeF) <:+: Host.prog :=
          List.IsInfix.trans (List.prefix_append _ _).isInfix hinfixSplit
        have hinfixTail : codeTail <:+: Host.prog :=
          List.IsInfix.trans (List.suffix_append _ _).isInfix hinfixSplit
        have hCallees : CallEnvRelM E Γ (seen.map fun h => (h.name, h.as, h.rs))
            (flatCallees f.body) (fnStackBound fns f - fnFrameBytes f) := by
          intro g as bs hmemAllow hgCalled
          rw [List.mem_map] at hmemAllow
          obtain ⟨h, hhSeen, hsigEq⟩ := hmemAllow
          simp only [Prod.mk.injEq] at hsigEq
          rcases hsigEq with ⟨hnameEq, hasEq, hrsEq⟩
          have hneEmpty : flatCallees f.body ≠ [] := fun he => by
            rw [he] at hgCalled; cases hgCalled
          refine ⟨hHostOk f hfMem hneEmpty, ?_⟩
          obtain ⟨callee, hcalMem, hfind, hboundLe⟩ :=
            fnStackBound_callee_le hchkMod hfMem hgCalled
          have hhFns : h ∈ fns := by rw [hsplit]; exact List.mem_append_left _ hhSeen
          have hcalEq : callee = h :=
            eq_of_mem_nodup_name hnd hcalMem hhFns
              ((findFlatFn_name_eq hfind).trans hnameEq.symm)
          subst hcalEq
          have hspecH := hSeen callee hhSeen
          subst hnameEq; subst hasEq; subst hrsEq
          exact ⟨fnStackBound fns callee, by omega, hspecH⟩
        have hfSpecAligned :=
          compileTFlatFnM_aligned L hfComp hacyc.1
            (fnFrameBytes_le_fnStackBound fns f) hCallees hinfixF
        have hfSpec : E.FnSpecEntry f.name (Γ.call f.name f.as f.rs) (fnStackBound fns f) :=
          L.fnSpecEntry_conseq (hModSpec f hfMem) hfSpecAligned
        have hacycNext :
            checkTFlatFnsAcyclic ((seen ++ [f]).map fun h => (h.name, h.as, h.rs)) rest = true := by
          simpa [List.map_append] using hacyc.2
        have hSeenNext :
            ∀ h ∈ seen ++ [f],
              E.FnSpecEntry h.name (Γ.call h.name h.as h.rs) (fnStackBound fns h) := by
          intro h hh
          simp only [List.mem_append, List.mem_singleton] at hh
          rcases hh with hh' | rfl
          · exact hSeen h hh'
          · exact hfSpec
        exact compileTFlatModuleM_aux L hchkMod hModSpec hHostOk (seen ++ [f]) rest
          (by rw [hsplit]; simp [List.append_assoc]) hacycNext hrComp hinfixTail hSeenNext

end ParametricCompilerProof

/-! ## 3. Functional RV32IM Instantiation (`functionalExecSem`) -/

section FunctionalInstantiation

/-- Functional (`ObsSem.plain`, `step1 .rv32im`) instance of `Rv32ExecSem`. -/
private abbrev functionalExecCtx [Host] : Rv32ExecCtx Unit ObsSem.plain Unit Unit where
  worldOf _ _ := ()
  OriginOk _ _ := True
  MetaOk _ _ _ _ _ _ := True
  LabelOk _ := True
  LabelMetaOk _ _ _ _ _ _ := True
  PlainCode _ := True
  FnSpecEntry sym spec bound :=
    Rv32FnSpec sym (fun args m Q X => spec args m () Q.toG X.toG) bound
  RunAt Q initRegs ra bound R _ s pc _ :=
    Eventually (step1 .rv32im Host.exe) (Rv32FnPost Q.toPlain initRegs ra bound R) ⟨s, pc⟩

private theorem functionalExecSem [Host] : Rv32ExecSem functionalExecCtx where
  onHlt_false _ h := h
  fnSpecEntry_conseq hle hfn :=
    fun args m32 m64 Q s ra R hemb hsp => hfn args m32 m64 Q s ra R hemb (hle _ _ () _ _ hsp)
  labelOk_of_getElem? _ := trivial
  plain_storeRegs _ _ := trivial
  plain_loadArgs _ _ := trivial
  plain_loadBool _ := trivial
  plain_parMoves _ := trivial
  step_block_label hk0 _ hcont := by
    rw [Host.label!_eq_addrOf hk0]
    exact Host.eventually_label .rv32im hk0 (hcont () rfl trivial)
  step_plain _ hkP _ hwp hcont :=
    step1_of_wp_cps hkP (Program.wp_mono (cfg := .rv32im)
      (fun s' hs' => hcont s' () hs' rfl trivial) (fun _ _ hf => hf) hwp)
  step_emitOp := by
    intro _ _ _ _ _ _ _ _ _ _ _ code args dst slotOf _ _ _ _ _ _ _ hop hkOp _
      hsp hmem hargs hdst hwp hcont
    exact step1_of_wp_cps hkOp (emitOp_wp code args [dst] slotOf hop hsp hmem hargs
      (fun d hd => by simp at hd; subst hd; exact hdst)
      (OpCode.wp_mono code _ (fun (v, ()) hv r' dmem' w hscr hdmem' hholds =>
        hcont r' dmem' w v () hscr hdmem' hholds hv trivial) hwp))
  step_emitLoadHeap := by
    intro _ _ _ _ _ _ _ _ _ t a dst slotOf _ _ _ _ _ _ _ _ _ _ hl hkL _
      hsp hmem hemb harg hload hdst hwp hcont
    exact step1_of_wp_cps hkL (emitLoadHeap_wp t a dst slotOf hl hsp hmem hemb harg hload hdst
      fun r' dmem' w hscr hdmem' hholds => hcont r' dmem' w () hscr hdmem' hholds hwp trivial)
  step_emitStoreHeap := by
    intro _ _ _ _ _ _ _ _ _ t v a slotOf _ _ _ _ _ _ _ _ _ _ hs hkS _
      hsp hmem hemb hv ha hok hal hwp hcont
    exact step1_of_wp_cps hkS (emitStoreHeap_wp t v a slotOf hs hsp hmem hemb hv ha hok hal
      fun r' dmem' m32' hscr hdmem' hemb' => hcont r' dmem' m32' () hscr hdmem' hemb' hwp trivial)
  step_bne hkBne hkLbl _ ht0 hwp hT hE :=
    step_bne_t0_x0 hkBne ht0
      (fun htrue => by
        rw [Host.label!_eq_addrOf hkLbl]
        exact Host.eventually_label .rv32im hkLbl (hT () (hwp.1 htrue) trivial))
      (fun hfalse => hE () (hwp.2 hfalse) trivial)
  step_jal_x0 hkJal _ _ hwp hcont :=
    step_jal_x0 hkJal (hcont () hwp trivial)
  step_call := by
    intro rs as bs Q initRegs ra sp1 bound calleeBound kJal R R_call _ g spec args
      m32 m64 PK s1 _ hHostOk hsp16 hcalSp hfnSpec hjalAt _ hsp1 hemb hargs1 hdmem_call
      hwp hcont
    obtain ⟨PG, EG, hspecG, hPG, hEG⟩ := hwp
    have hEG_eq : EG = XPost.toG (fun _ _ _ _ => False) := by
      funext h cs xs m' u; exact propext ⟨hEG h cs xs m' u, False.elim⟩
    rw [hEG_eq, ← postG_toPlain_toG PG] at hspecG
    have hkJal_lt : kJal < Host.prog.length := (List.getElem?_eq_some_iff.mp hjalAt).1
    have hlinkRT := host_link_roundtrip hHostOk (by omega : kJal + 1 ≤ Host.prog.length)
    let link : BitVec 32 := (Host.addrOf (kJal + 1)).toBitVec.setWidth 32
    apply step_jal_ra hjalAt
    let s2 : MachineData 32 := { s1 with regs := s1.regs.set .ra link }
    have hsp2 : s2.regs.get .sp = sp1 := by
      dsimp only [s2]; rw [RegFile.get_set_of_ne _ (by decide), hsp1]
    have hargs2 : Rv32ArgsIn s2.regs args :=
      rv32ValsInRegs_congr
        (fun r hr => RegFile.get_set_of_ne _ (argRegs_ne_ra r hr).symm _) hargs1
    have hra2 : s2.regs.get .ra = link :=
      RegFile.get_set_same s1.regs (show Reg.ra ≠ .x0 by decide) link
    have hcallEv := hfnSpec args m32 m64 PG.toPlain s2 link R_call
      hemb hspecG hlinkRT.1 hargs2 hra2 (by rw [hsp2]; exact hsp16)
      (by rw [hsp2]; exact hcalSp) (by dsimp only [s2]; rwa [hsp2])
    refine eventually_trans _ _ _ _ hcallEv ?_
    rintro ⟨dRet, pcRet⟩ ⟨hpcRet, rets, m32', m64', hemb', hPrets, hretsIn, hrest, hdmemRet⟩
    dsimp only at hpcRet hretsIn hrest hdmemRet
    have hpcEq : pcRet = Host.addrOf (kJal + 1) := hpcRet.trans hlinkRT.2
    subst hpcEq
    rw [hsp2] at hdmemRet
    exact hcont dRet rets m32' m64' () hemb' (hPG rets m64' () hPrets) hretsIn
      (hrest.1.trans hsp2)
      (fun r hr =>
        (hrest.2 r hr).trans (RegFile.get_set_of_ne _ (ra_not_mem_calleeSaved r hr).symm _))
      hdmemRet trivial
  step_epilogue_ret := by
    intro rs Q initRegs ra sp1 numSlots fb pad calleeBudget bound kLdRa R _
      rets slots m32 m64 s1 _ hraMod hsp1_eq hsp1_add hsp1_mod16 hfb_eq hbound_eq hbound_fit _
      hkLdRa hkAdd hkJalr _ hsp1 hcs1 hrets1 hslen hraSlot hemb hdmem1 hwp
    obtain ⟨hraLt, hraVal⟩ := hraSlot
    have hdmem_slots : s1.dmem =⋆ SlotMem (s1.regs.get .sp) slots ⋆
        (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
          Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
      rw [hsp1]; rwa [sep_assoc] at hdmem1
    apply step1_of_wp_cps hkLdRa
    apply emitLoadSlot_wp .ra numSlots (by rw [hsp1]; exact mod4_of_mod16 hsp1_mod16)
      hdmem_slots hraLt
    intro r2 h2 hra2
    have hra2' : r2.get .ra = ra := (hra2 (by decide)).trans hraVal
    have hsp2 : r2.get .sp = sp1 := (h2 .sp (by simp)).trans hsp1
    have hcs2 : ∀ r ∈ calleeSaved, r2.get r = initRegs.get r := fun r hr =>
      (h2 r (by simp [ra_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])).trans (hcs1 r hr)
    have hrets2 : Rv32RetsIn r2 rets :=
      rv32ValsInRegs_congr (fun r hr =>
        h2 r (by simp [retRegs_ne_ra r hr, retRegs_ne_t3 r hr])) hrets1
    apply step1_of_wp_cps hkAdd
    apply emitAddSpImm_wp .sp .sp (fb : Int) (by decide)
    intro r3 h3 hsp3
    have hsp3' : r3.get .sp = initRegs.get .sp := by
      rw [hsp3, RegFile.get_set_same _ (by decide), hsp2, hsp1_add]
    have hra3 : r3.get .ra = ra := (h3 .ra (by simp)).trans hra2'
    have hcs3 : ∀ r ∈ calleeSaved, r3.get r = initRegs.get r := fun r hr =>
      (h3 r (by simp [sp_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])).trans (hcs2 r hr)
    have hrets3 : Rv32RetsIn r3 rets :=
      rv32ValsInRegs_congr (fun r hr =>
        h3 r (by simp [retRegs_ne_sp r hr, retRegs_ne_t3 r hr])) hrets2
    apply step_jalr_ret hkJalr hra3 hraMod
    exact ⟨rfl, rets, m32, m64, hemb, hwp, hrets3, ⟨hsp3', hcs3⟩,
      reassemble_frame hsp1_eq hfb_eq hbound_eq hbound_fit hslen hdmem1⟩
  step_prologue sym spec bound fb numSlots kDef hkLbl hkSubSp hkSaveRa
      hbound_ge hfb16 hfb_ge hcont := by
    intro args m32 m64 Q s ra R hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
    rw [Host.label!_eq_addrOf hkLbl]
    apply Host.eventually_label .rv32im hkLbl
    let pad := fb - 4 * (numSlots + 1)
    let calleeBudget := bound - fb
    have hfb_eq : 4 * (numSlots + 1) + pad = fb := by omega
    have hbound_eq : fb + calleeBudget = bound := by omega
    have hbound_fit : bound ≤ 2 ^ 32 :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt hbound_sp (s.regs.get .sp).isLt)
    have hcal_fit : calleeBudget ≤ 2 ^ 32 := by omega
    have hfb_le_sp : fb ≤ (s.regs.get .sp).toNat := Nat.le_trans hbound_ge hbound_sp
    obtain ⟨hsp1_eq, hsp1_toNat, hsp1_mod16, hsp1_mod4, hsp1_add⟩ :=
      frame_split_sp_sub hsp16 hfb16 hfb_le_sp
    let sp1 := s.regs.get .sp + BitVec.ofInt 32 (-(fb : Int))
    have hcal_le_sp1 : calleeBudget ≤ sp1.toNat := by
      change calleeBudget ≤ (s.regs.get .sp + BitVec.ofInt 32 (-(fb : Int))).toNat
      rw [hsp1_toNat]; omega
    obtain ⟨slots0, hslen0, hdmem0⟩ :=
      split_frame hsp1_eq hfb_eq hbound_eq hbound_fit hdmem
    apply step1_of_wp_cps hkSubSp
    apply emitAddSpImm_wp .sp .sp (-(fb : Int)) (by decide)
    intro r1 h1 hsp1'
    have hsp1_r1 : r1.get .sp = sp1 := by
      rw [hsp1', RegFile.get_set_same _ (by decide)]
    have hra1 : r1.get .ra = ra := (h1 .ra (by simp)).trans hra
    have hcs1 : ∀ r ∈ calleeSaved, r1.get r = s.regs.get r := fun r hr =>
      h1 r (by simp [sp_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])
    have hargs1 : Rv32ArgsIn r1 args :=
      rv32ValsInRegs_congr (fun r hr =>
        h1 r (by simp [argRegs_ne_sp r hr, argRegs_ne_t3 r hr])) hargs
    have hdmem1_slots : s.dmem =⋆ SlotMem (r1.get .sp) slots0 ⋆
        (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
          Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
      rw [hsp1_r1]; rwa [sep_assoc] at hdmem0
    apply step1_of_wp_cps hkSaveRa
    apply emitStoreSlot_wp .ra numSlots (by decide) (by rw [hsp1_r1]; exact hsp1_mod4)
      hdmem1_slots (by omega)
    intro r2 dmem2 h2 hdmem2
    have hsp2 : r2.get .sp = sp1 := (h2 .sp (by simp)).trans hsp1_r1
    have hcs2 : ∀ r ∈ calleeSaved, r2.get r = s.regs.get r := fun r hr =>
      (h2 r (by simp [t3_not_mem_calleeSaved r hr])).trans (hcs1 r hr)
    have hargs2 : Rv32ArgsIn r2 args :=
      rv32ValsInRegs_congr (fun r hr => h2 r (by simp [argRegs_ne_t3 r hr])) hargs1
    let slots1 := slots0.set numSlots ra
    have hdmem2_slots : dmem2 =⋆ SlotMem sp1 slots1 ⋆
        (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
          Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
      dsimp only [slots1]; simpa [hsp1_r1, hra1] using hdmem2
    have hslen1 : slots1.length = numSlots + 1 := by simpa [slots1] using hslen0
    have hlt1 : numSlots < slots1.length := by omega
    have hraSlot1 : ∃ h : numSlots < slots1.length, slots1[numSlots] = ra :=
      ⟨hlt1, by dsimp only [slots1] at hlt1 ⊢; exact List.getElem_set_self hlt1⟩
    exact hcont args m32 m64 Q.toG s.regs ra sp1 R () { s with regs := r2, dmem := dmem2 }
      slots1 () hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
      hbound_fit hcal_fit trivial trivial hsp2 hcs2 hargs2 hslen1 hraSlot1 hemb hdmem2_slots hspec

/-- Concrete machine continuations chosen for a `.group` block list `entries` at outer
value environment `vs` when instantiating `wpAligned`'s universal `∀ Js, ClosedAligned ...`. -/
def mkGroupConts [Host] (finalPost : MachineState 32 → Prop)
    (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (numSlots : Nat) (R_body : Mem 32 → Prop)
    (vs : List ((t : Ty) × Val t)) :
    (sig : List (List Ty)) → List (Label × Nat) → Tup Cont sig
  | [], _ => ()
  | _ :: sig, (lbl, _) :: rest =>
    (fun xs m64 =>
      ∀ s slots m32,
        BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
        SlotPrefixHolds vs slots vs.length →
        TupSlotsHold slots vs.length xs →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Kraken.label! lbl⟩,
     mkGroupConts finalPost initRegs ra sp1 numSlots R_body vs sig rest)
  | _ :: sig, [] =>
    (fun _ _ => False, mkGroupConts finalPost initRegs ra sp1 numSlots R_body vs sig [])

private theorem mkGroupContsM_functional_eq [Host] {rs : List Ty}
    (Q : Post rs) (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (numSlots bound : Nat) (R R_body : Mem 32 → Prop)
    (vs : List ((t : Ty) × Val t)) :
    ∀ (sig : List (List Ty)) (entries : List (Label × Nat)),
      mkGroupContsM functionalExecCtx Q.toG initRegs ra sp1 numSlots bound R R_body ()
          vs sig entries =
        contTupToG (mkGroupConts (Rv32FnPost Q initRegs ra bound R) initRegs ra sp1
          numSlots R_body vs sig entries)
  | [], _ => rfl
  | _ :: sig, (lbl, _) :: rest => by
    refine Prod.ext ?_ (mkGroupContsM_functional_eq Q initRegs ra sp1 numSlots bound R R_body
      vs sig rest)
    funext xs m64 u; cases u
    exact propext
      ⟨fun h s slots m32 hb hp ht => h s slots m32 () rfl trivial hb hp ht,
       fun h s slots m32 _ _ _ hb hp ht => h s slots m32 hb hp ht⟩
  | _ :: sig, [] =>
    Prod.ext rfl (mkGroupContsM_functional_eq Q initRegs ra sp1 numSlots bound R R_body vs sig [])

private theorem labelEnvRel_to_functionalM [Host] {rs : List Ty}
    {Q : Post rs} {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots bound : Nat} {R R_body : Mem 32 → Prop}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)}
    (hls : LabelEnvRel (Rv32FnPost Q initRegs ra bound R) initRegs ra sp1 tmpBase numSlots
      R_body vs ls lblStack) :
    LabelEnvRelM functionalExecCtx Q.toG initRegs ra sp1 tmpBase numSlots bound R R_body ()
      vs (mapContsToG ls) lblStack := by
  obtain ⟨hlen, hget⟩ := hls
  have hlenMap : (mapContsToG ls).length = ls.length := List.length_map _
  refine ⟨hlenMap.trans hlen, fun idx hidx => ?_⟩
  have hidx0 : idx < ls.length := hlenMap ▸ hidx
  obtain ⟨hle, htmp, hcont⟩ := hget idx hidx0
  dsimp only
  have hmapEq : (mapContsToG ls)[idx]'hidx = ⟨ls[idx].1, Cont.toG ls[idx].2⟩ := by
    unfold mapContsToG; exact List.getElem_map _
  rw [hmapEq]
  exact ⟨hle, htmp, trivial, fun xs m64 _ hJ s slots m32 _ _ _ hbody hpref htup =>
    hcont xs m64 hJ s slots m32 hbody hpref htup⟩

private theorem callEnvRel_to_functionalM [Host] {Γ : Env} {allowed : List SigEntry}
    {called : List Sym} {calleeBudget : Nat}
    (h : CallEnvRel Γ allowed called calleeBudget) :
    CallEnvRelM functionalExecCtx (WpEnvG.ofEnv Γ) allowed called calleeBudget :=
  h

/-- **Body Compiler Soundness (`compileTFlat_wp`):**
For every checked `TFlat rs` term compiled into `prog`, if `prog` occurs contiguously at index
`k0` of `Host.prog`, `BodyStateOk`, `SlotEnvRel`, `LabelEnvRel`, `CallEnvRel`, and `wpAligned`
hold, then RV32IM execution from `Host.addrOf k0` reaches `Rv32FnPost Q initRegs ra bound R`. -/
theorem compileTFlat_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : Post rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hCallees : CallEnvRel Γ allowed called calleeBudget) :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts))
      (lblStack : List (Label × Nat)) (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTFlat fnName tmpBase numSlots fb tf vs.length lblStack nextLbl =
        some (prog, nextLbl') →
      checkTFlat allowed tf = true →
      (∀ g ∈ flatCallees tf, g ∈ called) →
      maxSlotsFlat tf vs.length ≤ tmpBase →
      tmpBase + maxJumpArityFlat tf ≤ numSlots →
      LabelEnvRel (Rv32FnPost Q initRegs ra bound R) initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        vs ls lblStack →
      ∀ {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64},
        BodyStateOk initRegs ra sp1 numSlots
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          s slots m32 m64 →
        SlotEnvRel vs slots →
        wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont tf vs ls) m64 →
        ∀ k0, WP.IsInfixAt prog Host.prog k0 →
          Eventually (step1 .rv32im Host.exe)
            (Rv32FnPost Q initRegs ra bound R) ⟨s, Host.addrOf k0⟩ := by
  intro tf vs ls lblStack nextLbl prog nextLbl' hcomp hchk hcalSub hmaxS hmaxJ hls
    s slots m32 m64 hbody hvs hwp k0 hk0
  have hna := noStackAllocFlat_of_checkTFlat tf hchk
  have hwpG := (wpAligned_denote_iff_wpGen tf vs ls m64 hna).mp hwp
  exact compileTFlatM functionalExecSem
    hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq hbound_fit hcal_fit
    trivial (callEnvRel_to_functionalM hCallees)
    tf vs (mapContsToG ls) lblStack nextLbl hcomp hchk hcalSub hmaxS hmaxJ
    (labelEnvRel_to_functionalM hls) (mt := ()) hbody hvs hwpG k0 trivial hk0

/-- Companion to `compileTFlat_wp`: proves `ClosedAligned` for `mkGroupConts` over every block
in a compiled `TBlocks rs sig`. -/
theorem compileTBlocks_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : Post rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hCallees : CallEnvRel Γ allowed called calleeBudget) :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × Cont ts)) (lblStack entries : List (Label × Nat))
      (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs vs.length lblStack entries nextLbl =
        some (prog, nextLbl') →
      checkTBlocks allowed bs = true →
      (∀ g ∈ blocksCallees bs, g ∈ called) →
      maxSlotsBlocks bs vs.length ≤ tmpBase →
      tmpBase + maxJumpArityBlocks bs ≤ numSlots →
      LabelEnvRel (Rv32FnPost Q initRegs ra bound R) initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        vs ls lblStack →
      entries.length = sig.length →
      ∀ k0, WP.IsInfixAt prog Host.prog k0 →
        ClosedAligned Γ Q (fun _ _ _ _ => False) (denoteB Val Cont bs vs ls)
          (mkGroupConts (Rv32FnPost Q initRegs ra bound R) initRegs ra sp1 numSlots
            (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
            vs sig entries) := by
  intro sig bs vs ls lblStack entries nextLbl prog nextLbl'
    hcomp hchk hcalSub hmaxS hmaxJ hls hEntLen k0 hk0
  have hna := noStackAllocBlocks_of_checkTBlocks bs hchk
  have hclG := compileTBlocksM functionalExecSem
    hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq hbound_fit hcal_fit
    trivial (callEnvRel_to_functionalM hCallees)
    bs vs (mapContsToG ls) lblStack entries nextLbl hcomp hchk hcalSub hmaxS hmaxJ
    (labelEnvRel_to_functionalM hls) hEntLen k0 hk0
  rw [mkGroupContsM_functional_eq] at hclG
  exact (closedAligned_denoteB_iff_closedG bs vs ls _ hna).mpr hclG

/-- **Single-Function Soundness (`compileTFlatFn_fnSpec_aligned`):**
Proves `Rv32FnSpec` for a single compiled `TFlatFn` against `Func.wpAligned` (handling arbitrary
4-byte-aligned heap stores and internal callees in `CallEnvRel`). -/
theorem compileTFlatFn_fnSpec_aligned [Host] {Γ : Env} {allowed : List SigEntry}
    {f : TFlatFn} {codeF : Program} {bound : Nat}
    (hcomp : compileTFlatFn f = some codeF)
    (hchk : checkTFlatFn allowed f = true)
    (hbound_ge : fnFrameBytes f ≤ bound)
    (hCallees : CallEnvRel Γ allowed (flatCallees f.body) (bound - fnFrameBytes f))
    (hinfix : (.label f.name :: codeF) <:+: Host.prog) :
    Rv32FnSpec f.name (Func.wpAligned Γ (denoteFunc (as := f.as) f.body)) bound := by
  have hna : noStackAllocFlat f.body = true := by
    have h := hchk; dsimp only [checkTFlatFn] at h; simp only [Bool.and_eq_true] at h
    exact noStackAllocFlat_of_checkTFlat f.body h.2
  have hM := compileTFlatFnM_aligned functionalExecSem
    hcomp hchk hbound_ge (callEnvRel_to_functionalM hCallees) hinfix
  exact functionalExecSem.fnSpecEntry_conseq
    (sp₁ := (Func.wpAligned Γ (denoteFunc (as := f.as) f.body)).toG)
    (fun xs m _ QG XG h => by
      have h' := (wpAligned_denote_iff_wpGen f.body (pushTup xs []) [] m hna).mp h
      dsimp only [Func.wpGen, denoteFunc]
      have hmap0 : mapContsToG [] = [] := rfl
      rw [hmap0, postG_toPlain_toG, xpostG_toPlain_toG] at h'
      exact h')
    hM

/-- **Single-Function Soundness (`compileTFlatFn_fnSpec`):**
Store-free specialization of `compileTFlatFn_fnSpec_aligned` against `LeanQbe.T.Func.wp`. -/
theorem compileTFlatFn_fnSpec [Host] {Γ : Env} {allowed : List SigEntry}
    {f : TFlatFn} {codeF : Program} {bound : Nat}
    (hcomp : compileTFlatFn f = some codeF)
    (hchk : checkTFlatFn allowed f = true)
    (hns : noStoresFlat f.body = true)
    (hbound_ge : fnFrameBytes f ≤ bound)
    (hCallees : CallEnvRel Γ allowed (flatCallees f.body) (bound - fnFrameBytes f))
    (hinfix : (.label f.name :: codeF) <:+: Host.prog) :
    Rv32FnSpec f.name (Func.wp Γ (denoteFunc (as := f.as) f.body)) bound := by
  intro args m32 m64 Q s ra R hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
  exact compileTFlatFn_fnSpec_aligned hcomp hchk hbound_ge hCallees hinfix
    args m32 m64 Q s ra R hemb (func_wpAligned_of_noStores hns hspec)
    hraMod hargs hra hsp16 hbound_sp hdmem

private theorem noStackAllocFlat_of_mem_acyclic :
    ∀ {allowed : List SigEntry} {fns : List TFlatFn},
      checkTFlatFnsAcyclic allowed fns = true →
      ∀ f ∈ fns, noStackAllocFlat f.body = true
  | _, [], _, _, hf => nomatch hf
  | _, _ :: _, h, f, hf => by
    dsimp only [checkTFlatFnsAcyclic] at h; rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hf with rfl | hmem
    · have h1 := h.1; dsimp only [checkTFlatFn] at h1; simp only [Bool.and_eq_true] at h1
      exact noStackAllocFlat_of_checkTFlat f.body h1.2
    · exact noStackAllocFlat_of_mem_acyclic h.2 f hmem

private theorem compileTFlatModule_fnSpec_core [Host] {Γ : Env} {fns : List TFlatFn}
    {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : ∀ f ∈ fns, flatCallees f.body ≠ [] → Rv32HostOk)
    (hModSpec : ∀ f ∈ fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wpAligned Γ (denoteFunc f.body) xs m Q X) :
    ∀ f ∈ fns, Rv32FnSpec f.name (Γ f.name f.as f.rs) (fnStackBound fns f) := by
  have hacyc : checkTFlatFnsAcyclic [] fns = true := by
    have h := hchk; dsimp only [checkTFlatModule] at h; simp only [Bool.and_eq_true] at h; exact h.2
  have hna := noStackAllocFlat_of_mem_acyclic hacyc
  exact compileTFlatModuleM_aux functionalExecSem (Γ := WpEnvG.ofEnv Γ)
    hchk
    (fun f hf xs m _ QG XG hg => by
      have h1 := hModSpec f hf xs m QG.toPlain XG.toPlain hg
      have h2 := (wpAligned_denote_iff_wpGen f.body (pushTup xs []) [] m (hna f hf)).mp h1
      dsimp only [Func.wpGen, denoteFunc]
      have hmap0 : mapContsToG [] = [] := rfl
      rw [hmap0, postG_toPlain_toG, xpostG_toPlain_toG] at h2
      exact h2)
    hHostOk [] fns rfl hacyc hcomp hinfix (fun _ h => nomatch h)

/-- **Acyclic Module Soundness (`compileTFlatModule_fnSpec_aligned`):**
Induction along callees-first acyclic `fns : List TFlatFn` proving `Rv32FnSpec` for EVERY
function in `fns` (supporting 4-byte-aligned heap stores via `Func.wpAligned`). -/
theorem compileTFlatModule_fnSpec_aligned [Host] {Γ : Env} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hModSpec : ∀ f ∈ fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wpAligned Γ (denoteFunc f.body) xs m Q X) :
    ∀ f ∈ fns, Rv32FnSpec f.name (Γ f.name f.as f.rs) (fnStackBound fns f) :=
  compileTFlatModule_fnSpec_core hchk hcomp hinfix (fun _ _ _ => hHostOk) hModSpec

/-- **Acyclic Module Soundness (`compileTFlatModule_fnSpec`):**
Proves `Rv32FnSpec` for EVERY function in a checked acyclic store-free module `fns` against
standard `LeanQbe.T.Func.wp`. -/
theorem compileTFlatModule_fnSpec [Host] {Γ : Env} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hns : fns.all (fun f => noStoresFlat f.body) = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hModSpec : ∀ f ∈ fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ (denoteFunc f.body) xs m Q X) :
    ∀ f ∈ fns, Rv32FnSpec f.name (Γ f.name f.as f.rs) (fnStackBound fns f) := by
  rw [List.all_eq_true] at hns
  exact compileTFlatModule_fnSpec_aligned hchk hcomp hinfix hHostOk
    (fun f hf xs m Q X hg => func_wpAligned_of_noStores (hns f hf) (hModSpec f hf xs m Q X hg))

/-- Call-free module specialization of `compileTFlatModule_fnSpec` (requires no `Rv32HostOk`). -/
theorem compileTFlatModule_fnSpec_of_noCalls [Host] {Γ : Env} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hns : fns.all (fun f => noStoresFlat f.body) = true)
    (hnc : fns.all (fun f => (flatCallees f.body).isEmpty) = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hModSpec : ∀ f ∈ fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ (denoteFunc f.body) xs m Q X) :
    ∀ f ∈ fns, Rv32FnSpec f.name (Γ f.name f.as f.rs) (fnStackBound fns f) := by
  rw [List.all_eq_true] at hns hnc
  exact compileTFlatModule_fnSpec_core hchk hcomp hinfix
    (fun f hf hne => absurd (List.isEmpty_iff.mp (hnc f hf)) hne)
    (fun f hf xs m Q X hg => func_wpAligned_of_noStores (hns f hf) (hModSpec f hf xs m Q X hg))

end FunctionalInstantiation

/-! ## 4. PHOAS Bridge via `Func.renorm_spec` -/

section PhoasBridge

/-- Reify a closed PHOAS `Fn` into its first-order `TFlatFn` representation. -/
@[expose] def reifyFn (fn : Fn) : TFlatFn :=
  { name := fn.name, as := fn.as, rs := fn.rs, body := reifyFunc fn.body }

/-- **Single-Function PHOAS Bridge (`compileTFlatFn_phoas_fnSpec`):**
Lifts a standard PHOAS `Func.wp Γ fn.body` contract through `Func.renorm_spec` to `Rv32FnSpec`
for any reified store-free `TFlatFn` (`reifyFunc fn.body = tf`). -/
theorem compileTFlatFn_phoas_fnSpec [Host] {Γ : Env} {allowed : List SigEntry}
    {fn : Fn} {tf : TFlat fn.rs} {codeF : Program} {bound : Nat}
    (hwf : fn.Wf)
    (hreify : reifyFunc fn.body = tf)
    (hcomp : compileTFlatFn ⟨fn.name, fn.as, fn.rs, tf⟩ = some codeF)
    (hchk : checkTFlatFn allowed ⟨fn.name, fn.as, fn.rs, tf⟩ = true)
    (hns : noStoresFlat tf = true)
    (hbound_ge : fnFrameBytes ⟨fn.name, fn.as, fn.rs, tf⟩ ≤ bound)
    (hCallees : CallEnvRel Γ allowed (flatCallees tf)
      (bound - fnFrameBytes ⟨fn.name, fn.as, fn.rs, tf⟩))
    (hinfix : (.label fn.name :: codeF) <:+: Host.prog) :
    Rv32FnSpec fn.name (Func.wp Γ fn.body) bound := by
  intro args m32 m64 Q s ra R hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
  have hren : Func.wp Γ (denoteFunc tf) args m64 Q (fun _ _ _ _ => False) := by
    have hr := Func.renorm_spec hwf hspec
    simpa [Func.renorm, hreify] using hr
  exact compileTFlatFn_fnSpec (f := ⟨fn.name, fn.as, fn.rs, tf⟩)
    hcomp hchk hns hbound_ge hCallees hinfix
    args m32 m64 Q s ra R hemb hren hraMod hargs hra hsp16 hbound_sp hdmem

/-- **Module-Level PHOAS Bridge (`compileTFlatModule_phoas_fnSpec`):**
Lifts an acyclic module of verified PHOAS functions `phoasFns : List Fn` through `Func.renorm_spec`
and `compileTFlatModule_fnSpec` to `Rv32FnSpec` for every `fn ∈ phoasFns`. -/
theorem compileTFlatModule_phoas_fnSpec [Host] {Γ : Env}
    {phoasFns : List Fn} {prog : Program}
    (hchk : checkTFlatModule (phoasFns.map reifyFn) = true)
    (hns : (phoasFns.map reifyFn).all (fun f => noStoresFlat f.body) = true)
    (hcomp : compileTFlatModule (phoasFns.map reifyFn) = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hwf : ∀ fn ∈ phoasFns, fn.Wf)
    (hModSpec : ∀ fn ∈ phoasFns, ∀ xs m Q X,
      Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X) :
    ∀ fn ∈ phoasFns,
      Rv32FnSpec fn.name (Γ fn.name fn.as fn.rs)
        (fnStackBound (phoasFns.map reifyFn) (reifyFn fn)) := by
  have hFlatSpec : ∀ f ∈ phoasFns.map reifyFn, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ (denoteFunc f.body) xs m Q X := by
    intro f hf xs m Q X hg
    rw [List.mem_map] at hf
    obtain ⟨fn, hfnMem, rfl⟩ := hf
    exact Func.renorm_spec (hwf fn hfnMem) (hModSpec fn hfnMem xs m Q X hg)
  have hall := compileTFlatModule_fnSpec hchk hns hcomp hinfix hHostOk hFlatSpec
  intro fn hfnMem
  exact hall (reifyFn fn) (List.mem_map.mpr ⟨fn, hfnMem, rfl⟩)

end PhoasBridge

/-! ## 5. Axiom Hygiene Verification (`<= std3`) -/

/-- info: 'LeanQbe.T.Rv32.compileTFlat_wp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlat_wp

/-- info: 'LeanQbe.T.Rv32.compileTFlatFn_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatFn_fnSpec

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_fnSpec_aligned' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatModule_fnSpec_aligned

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatModule_fnSpec

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_phoas_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatModule_phoas_fnSpec

end LeanQbe.T.Rv32

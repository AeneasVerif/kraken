/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.CompileProofBase
public import LeanQbe.T.Rv32.Compile
public import LeanQbe.T.Rv32.Assemble
public import LeanQbe.T.CT.Semantics
public import Kraken.RISCV.CT
public import Kraken.RISCV.CTByteSem

/-!
# RV32IM Constant-Time Instruction Selection Proofs (`LeanQbe.T.Rv32.CtIselBase`)

Provides the core constant-time verification infrastructure lifting `LeanQbe.T.Rv32` instruction
selection from functional `step1` soundness (`IselProof`, `CompileProofBase`) to RISC-V `Zkt`
constant-time omnisemantics (`Kraken.RISCV.CT.stepCT`):

1. **`ctAlignedObs`** and store-free equivalence `wpGen_ctAligned_iff_ctDefault_of_noStores`.
2. **Deterministic Public Abstract Machine (`PubState`, `pubStepSilent`, `pubStepEvent`,
   `PubSteps`, `PubRun`, `PubRun_det`)**: tracks strictly secret-independent metadata
   (`k, sp, t3, raReg, raStack, retIdxStack, heapAddr, halted`) and uniquely determines the
   `Kraken.RISCV.CT.LeakTrace 32` for any source `LeanQbe.T.CT.LeakTrace`.
3. **Exact-Length Sub-Host & Master Straight-Line Lifting (`subHost`, `PubPlainStep`,
   `PubPlainSeq`, `stepCT_lockstep_subHost_pubPlainSeq`, `stepCT_of_wp_pubPlainSeq`)**: lifts
   any `[Host]`-polymorphic `Program.wp` theorem on straight-line `Isel` code directly to
   `Eventually (stepCT .rv32im .zkt Host.exe)` + `PubSteps` without duplicating bitvector or
   memory proofs.
4. **Full `Isel` & Control-Flow CT Lemmas**: `emitAddSpImm_sp_ct`, `emitStoreSlot_ra_ct`,
   `emitLoadSlot_ra_ct`, `emitOp_ct` (including `udiv`/`urem`/`sdiv`/`srem`), `emitLoadHeap_ct`
   (`.bool`/`i8`/`i16`/`i32`), `emitStoreHeap_ct` (`i32`), `stepCT_bne_t0_x0`, `stepCT_jal_x0`,
   `stepCT_jal_ra`, and `stepCT_jalr_ret`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.CT
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

public section

/-! ## 1. Aligned-Store CT Observation Semantics (`ctAlignedObs`) -/

/-- CT-by-default observation semantics strengthened at `.store` nodes with 4-byte alignment
(`a.toNat % 4 = 0`), matching RV32IM full-word `SW`. Equivalent to `ObsSem.ctDefault` on all
store-free `TFlat` programs (`noStoresFlat tf = true`). -/
@[expose] def ctAlignedObs (prof : LeanQbe.T.CT.DoitProfile := .portable) :
    ObsSem LeanQbe.T.CT.LeakTrace :=
  { ObsSem.ctDefault prof with
    onStore := fun {t} a _ tr k => a.toNat % 4 = 0 ∧ k (tr ++ [.store t a]) }

mutual
/-- For any store-free `TFlat` term, `wpGen (ctAlignedObs prof)` is equivalent to
`wpGen (ObsSem.ctDefault prof)`. -/
theorem wpGen_ctAligned_iff_ctDefault_of_noStores (prof : LeanQbe.T.CT.DoitProfile)
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {rs : List Ty}
    {Q : PostG LeanQbe.T.CT.LeakTrace rs} {X : XPostG LeanQbe.T.CT.LeakTrace} :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts))
      (m : Mem 64) (tr : LeanQbe.T.CT.LeakTrace),
      noStoresFlat tf = true →
      (wpGen (ctAlignedObs prof) Γ Q X (denote Val (ContG LeanQbe.T.CT.LeakTrace) tf vs ls) m tr ↔
       wpGen (ObsSem.ctDefault prof) Γ Q X
         (denote Val (ContG LeanQbe.T.CT.LeakTrace) tf vs ls) m tr)
  | .let_ op k, vs, ls, m, tr, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hda : denoteArgs vs op.args with
    | none => rfl
    | some args' =>
      dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault]
      refine ⟨fun h => Op.wp_mono
                (fun r hr => (wpGen_ctAligned_iff_ctDefault_of_noStores prof k
                  (pushTup r vs) ls m _ hns).mp hr) h,
              fun h => Op.wp_mono
                (fun r hr => (wpGen_ctAligned_iff_ctDefault_of_noStores prof k
                  (pushTup r vs) ls m _ hns).mpr hr) h⟩
  | .load t a k, vs, ls, m, tr, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hda : denoteArg vs a with
    | none => rfl
    | some a' =>
      dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault]
      exact exists_congr fun v => and_congr_right fun _ =>
        wpGen_ctAligned_iff_ctDefault_of_noStores prof k (⟨t, v⟩ :: vs) ls m _ hns
  | .store _ _ _, _, _, _, _, hns => by cases hns
  | .call g bs args k _, vs, ls, m, tr, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hda : denoteArgs vs args with
    | none => rfl
    | some args' =>
      dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault]
      exact exists_congr fun P => exists_congr fun E =>
        and_congr_right fun _ => and_congr_left fun _ =>
          forall_congr' fun r => forall_congr' fun m' => forall_congr' fun tr' =>
            imp_congr_right fun _ =>
              wpGen_ctAligned_iff_ctDefault_of_noStores prof k (pushTup r vs) ls m' tr' hns
  | .callTable tbl bs idx args k, vs, ls, m, tr, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hdi : denoteArg vs idx with
    | none => rfl
    | some idx' =>
      cases hda : denoteArgs vs args with
      | none => rfl
      | some args' =>
        dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault]
        exact exists_congr fun f => and_congr_right fun _ =>
          exists_congr fun P => exists_congr fun E =>
            and_congr_right fun _ => and_congr_left fun _ =>
              forall_congr' fun r => forall_congr' fun m' => forall_congr' fun tr' =>
                imp_congr_right fun _ =>
                  wpGen_ctAligned_iff_ctDefault_of_noStores prof k (pushTup r vs) ls m' tr' hns
  | .roAddr _ _, _, _, _, _, _ | .fnAddr _ _, _, _, _, _, _ => by rfl
  | .callInd fn _ args _, vs, _, _, _, _ => by
    dsimp only [denote]
    cases denoteArg vs fn <;> try rfl
    cases denoteArgs vs args <;> rfl
  | .jnz c t e, vs, ls, m, tr, hns => by
    dsimp only [noStoresFlat] at hns; simp only [Bool.and_eq_true] at hns
    dsimp only [denote]
    cases hdc : denoteArg vs c with
    | none => rfl
    | some c' =>
      dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault]
      exact and_congr
        (imp_congr_right fun _ =>
          wpGen_ctAligned_iff_ctDefault_of_noStores prof t vs ls m _ hns.1)
        (imp_congr_right fun _ =>
          wpGen_ctAligned_iff_ctDefault_of_noStores prof e vs ls m _ hns.2)
  | .jump (ts := ts) j args, vs, ls, _, _, _ => by
    dsimp only [denote]
    cases lookupL ls ts j <;> cases denoteArgs vs args <;> rfl
  | .ret vs', vs, _, _, _, _ => by
    dsimp only [denote]
    cases denoteArgs vs vs' <;> rfl
  | .exit f args, vs, _, _, _, _ => by
    dsimp only [denote]
    cases denoteArgs vs args <;> rfl
  | .hlt, _, _, _, _, _ => Iff.rfl
  | .group bodies k, vs, ls, m, tr, hns => by
    dsimp only [noStoresFlat] at hns; simp only [Bool.and_eq_true] at hns
    dsimp only [denote, wpGen]
    refine forall_congr' fun Js => imp_congr ?_ ?_
    · exact closedG_ctAligned_iff_ctDefault_of_noStores prof bodies vs (pushTup Js ls) Js hns.1
    · exact wpGen_ctAligned_iff_ctDefault_of_noStores prof k vs (pushTup Js ls) m tr hns.2

theorem closedG_ctAligned_iff_ctDefault_of_noStores (prof : LeanQbe.T.CT.DoitProfile)
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {rs : List Ty}
    {Q : PostG LeanQbe.T.CT.LeakTrace rs} {X : XPostG LeanQbe.T.CT.LeakTrace} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts))
      (Js : Tup (ContG LeanQbe.T.CT.LeakTrace) sig),
      noStoresBlocks bs = true →
      (ClosedG (ctAlignedObs prof) Γ Q X
          (denoteB Val (ContG LeanQbe.T.CT.LeakTrace) bs vs ls) Js ↔
       ClosedG (ObsSem.ctDefault prof) Γ Q X
          (denoteB Val (ContG LeanQbe.T.CT.LeakTrace) bs vs ls) Js)
  | [], .nil, _, _, (), _ => Iff.rfl
  | _ :: _, .cons b bs, vs, ls, (J, Js), hns => by
    simp only [noStoresBlocks, Bool.and_eq_true] at hns
    dsimp only [denoteB, ClosedG]
    exact and_congr
      (forall_congr' fun xs => forall_congr' fun m => forall_congr' fun tr =>
        imp_congr_left
          (wpGen_ctAligned_iff_ctDefault_of_noStores prof b (pushTup xs vs) ls m tr hns.1))
      (closedG_ctAligned_iff_ctDefault_of_noStores prof bs vs ls Js hns.2)
end

theorem func_wpCtAligned_of_noStores (prof : LeanQbe.T.CT.DoitProfile)
    {as rs : List Ty} {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {tf : TFlat rs}
    (hns : noStoresFlat tf = true) {xs : Tup Val as} {m : Mem 64}
    {tr : LeanQbe.T.CT.LeakTrace}
    {Q : PostG LeanQbe.T.CT.LeakTrace rs} {X : XPostG LeanQbe.T.CT.LeakTrace}
    (h : Func.wpCt prof Γ (denoteFunc tf) xs m tr Q X) :
    Func.wpGen (ctAlignedObs prof) Γ (denoteFunc tf) xs m tr Q X :=
  (wpGen_ctAligned_iff_ctDefault_of_noStores prof tf (pushTup xs []) [] m tr hns).mpr h

/-! ## 2. Deterministic Public Abstract Leakage Machine (`PubState`, `PubSteps`, `PubRun`) -/

/-- Structural lookup of the first directive index defining `.label lbl` in `p`. -/
@[expose] def findLabelIdxAux (lbl : Label) : Nat → Program → Option Nat
  | _, [] => none
  | idx, .label l :: rest => if l == lbl then some idx else findLabelIdxAux lbl (idx + 1) rest
  | idx, _ :: rest => findLabelIdxAux lbl (idx + 1) rest

/-- Directive index of `.label lbl` in `p` (`none` if absent). -/
@[expose] def findLabelIdx (p : Program) (lbl : Label) : Option Nat :=
  findLabelIdxAux lbl 0 p

private theorem findLabelIdxAux_spec (lbl : Label) :
    ∀ (p : Program) (idx k : Nat),
      findLabelIdxAux lbl idx p = some k →
      idx ≤ k ∧ p[k - idx]? = some (.label lbl)
  | [], _, _, h => by cases h
  | .label l :: rest, idx, k, h => by
    unfold findLabelIdxAux at h
    split at h
    · next heq =>
      simp only [Option.some.injEq] at h
      subst h
      have hl : l = lbl := beq_iff_eq.mp heq
      subst hl
      exact ⟨Nat.le_refl _, by simp⟩
    · obtain ⟨hle, hget⟩ := findLabelIdxAux_spec lbl rest (idx + 1) k h
      have hpos : k - idx = (k - (idx + 1)) + 1 := by omega
      exact ⟨by omega, by rw [hpos]; simpa using hget⟩
  | .instr _ :: rest, idx, k, h
  | .byteArray _ :: rest, idx, k, h
  | .word _ _ :: rest, idx, k, h => by
    unfold findLabelIdxAux at h
    obtain ⟨hle, hget⟩ := findLabelIdxAux_spec lbl rest (idx + 1) k h
    have hpos : k - idx = (k - (idx + 1)) + 1 := by omega
    exact ⟨by omega, by rw [hpos]; simpa using hget⟩

private theorem findLabelIdxAux_of_getElem? (lbl : Label) :
    ∀ (p : Program) (idx j : Nat),
      p[j]? = some (.label lbl) →
      (∀ i < j, p[i]? ≠ some (.label lbl)) →
      findLabelIdxAux lbl idx p = some (idx + j)
  | [], _, _, hj, _ => by simp at hj
  | d :: rest, idx, j, hj, hfirst => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp [findLabelIdxAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      have hne : d ≠ .label lbl := fun heq =>
        hfirst 0 (Nat.zero_lt_succ _) (by simp [heq])
      have hfirst' : ∀ i < j', rest[i]? ≠ some (.label lbl) :=
        fun i hi => hfirst (i + 1) (Nat.succ_lt_succ hi)
      have hrec := findLabelIdxAux_of_getElem? lbl rest (idx + 1) j' hj hfirst'
      have hidx : idx + 1 + j' = idx + (j' + 1) := by omega
      rw [hidx] at hrec
      cases d with
      | label l =>
        have hne' : (l == lbl) = false := beq_eq_false_iff_ne.mpr (fun he => hne (by rw [he]))
        simp [findLabelIdxAux, hne', hrec]
      | instr _ | byteArray _ | word _ _ =>
        simpa [findLabelIdxAux] using hrec

theorem findLabelIdx_getElem? {p : Program} {lbl : Label} {k : Nat}
    (h : findLabelIdx p lbl = some k) : p[k]? = some (.label lbl) := by
  have ⟨_, hget⟩ := findLabelIdxAux_spec lbl p 0 k h
  simpa using hget

theorem findLabelIdx_of_getElem? [Host] {lbl : Label} {k : Nat}
    (hk : Host.prog[k]? = some (.label lbl)) :
    findLabelIdx Host.prog lbl = some k := by
  have hfirst : ∀ i < k, Host.prog[i]? ≠ some (.label lbl) := fun i hi heq =>
    Nat.ne_of_lt hi (Host.labelsUnique i k lbl heq hk)
  simpa [findLabelIdx] using findLabelIdxAux_of_getElem? lbl Host.prog 0 k hk hfirst

/-- Public abstract state tracked by the compiler's leakage transformer `γ`: contains strictly
secret-independent metadata (`k, sp, t3, raReg, raStack, retIdxStack, heapAddr, halted`). -/
structure PubState where
  k           : Nat
  sp          : BitVec 32
  t3          : Option (BitVec 32)
  raReg       : BitVec 32
  raStack     : List (BitVec 32)
  retIdxStack : List Nat
  heapAddr    : Option (BitVec 32)
  halted      : Bool
  deriving DecidableEq

/-- Initial public abstract state at entry directive index `kEntry` with stack pointer `sp0`
and return address `ra`. -/
@[expose] def PubState.init (kEntry : Nat) (sp0 ra : BitVec 32) : PubState :=
  { k := kEntry
    sp := sp0
    t3 := none
    raReg := ra
    raStack := []
    retIdxStack := []
    heapAddr := none
    halted := false }

/-- Deterministic public step consuming zero source events (handles labels, `Zkt`-silent ALU /
shift / multiply instructions, stack-slot `LW`/`SW`, subsequent `LBU` bytes with `off ≠ 0`, and
unconditional `JAL .x0`). -/
@[expose] def pubStepSilent [Host] (ps : PubState) :
    Option (PubState × Kraken.RISCV.CT.LeakTrace 32) :=
  if ps.halted then none
  else
    match Host.prog[ps.k]? with
    | some (.label _) => some ({ ps with k := ps.k + 1 }, [])
    | some (.instr ⟨op⟩) =>
      let pcEv : Kraken.RISCV.CT.LeakEvent 32 := .execPc (Host.addrOf ps.k)
      match op with
      | .ADDI .sp .sp (.int64 imm) =>
        some ({ ps with k := ps.k + 1, sp := ps.sp + imm.toBitVec.setWidth 32 }, [pcEv])
      | .ADD .sp .sp .t3 =>
        ps.t3.map fun v => ({ ps with k := ps.k + 1, sp := ps.sp + v }, [pcEv])
      | .ADDI .t3 .x0 (.int64 imm) =>
        some ({ ps with k := ps.k + 1, t3 := some (imm.toBitVec.setWidth 32) }, [pcEv])
      | .LUI .t3 (.int64 imm) =>
        some ({ ps with k := ps.k + 1, t3 := some ((imm.toBitVec.setWidth 32) <<< 12) }, [pcEv])
      | .ADDI .t3 .t3 (.int64 imm) =>
        ps.t3.map fun v =>
          ({ ps with k := ps.k + 1, t3 := some (v + imm.toBitVec.setWidth 32) }, [pcEv])
      | .ADD .t3 .sp .t3 =>
        ps.t3.map fun v => ({ ps with k := ps.k + 1, t3 := some (ps.sp + v) }, [pcEv])
      | .LW rd { base := .sp, offset := .int64 off } =>
        let addr := ps.sp + off.toBitVec.setWidth 32
        if rd == .ra then
          match ps.raStack with
          | r :: rest =>
            some ({ ps with k := ps.k + 1, raReg := r, raStack := rest },
              [pcEv, .load addr .W32])
          | [] => none
        else
          some ({ ps with k := ps.k + 1 }, [pcEv, .load addr .W32])
      | .LW rd { base := .t3, offset := .int64 off } =>
        if off == 0 then
          ps.t3.bind fun addr =>
            if rd == .ra then
              match ps.raStack with
              | r :: rest =>
                some ({ ps with k := ps.k + 1, raReg := r, raStack := rest },
                  [pcEv, .load addr .W32])
              | [] => none
            else
              some ({ ps with k := ps.k + 1 }, [pcEv, .load addr .W32])
        else none
      | .SW rs { base := .sp, offset := .int64 off } =>
        let addr := ps.sp + off.toBitVec.setWidth 32
        let rs' := if rs == .ra then ps.raReg :: ps.raStack else ps.raStack
        some ({ ps with k := ps.k + 1, raStack := rs' }, [pcEv, .store addr .W32])
      | .SW rs { base := .t3, offset := .int64 off } =>
        if off == 0 then
          ps.t3.map fun addr =>
            let rs' := if rs == .ra then ps.raReg :: ps.raStack else ps.raStack
            ({ ps with k := ps.k + 1, raStack := rs' }, [pcEv, .store addr .W32])
        else none
      | .LBU _ { base := .t0, offset := .int64 off } =>
        if off == 0 then none
        else
          ps.heapAddr.map fun a =>
            ({ ps with k := ps.k + 1 }, [pcEv, .load (a + off.toBitVec.setWidth 32) .W8])
      | .JAL .x0 (.label lbl) =>
        (findLabelIdx Host.prog lbl).map fun k' =>
          ({ ps with k := k' }, [pcEv, .jump])
      | _ =>
        if op.isZktDataIndep then
          some ({ ps with k := ps.k + 1 }, [pcEv])
        else none
    | _ => none

/-- Deterministic public step consuming exactly one source `LeanQbe.T.CT.LeakEvent` (first byte of
heap `LBU`, heap `SW`, RV32M `DIV`/`DIVU`/`REM`/`REMU`, `BNE`, `JAL .ra`, and return `JALR`). -/
@[expose] def pubStepEvent [Host] (ps : PubState) (ev : LeanQbe.T.CT.LeakEvent) :
    Option (PubState × Kraken.RISCV.CT.LeakTrace 32) :=
  if ps.halted then none
  else
    match Host.prog[ps.k]? with
    | some (.instr ⟨op⟩) =>
      let pcEv : Kraken.RISCV.CT.LeakEvent 32 := .execPc (Host.addrOf ps.k)
      match op, ev with
      | .LBU _ { base := .t0, offset := .int64 off }, .load _ addr64 =>
        if off == 0 then
          let a := addr64.setWidth 32
          some ({ ps with k := ps.k + 1, heapAddr := some a }, [pcEv, .load a .W8])
        else none
      | .SW .t1 { base := .t0, offset := .int64 off }, .store _ addr64 =>
        if off == 0 then
          let a := addr64.setWidth 32
          some ({ ps with k := ps.k + 1 }, [pcEv, .store a .W32])
        else none
      | .DIVU .t0 .t0 .t1, .varOp (.udiv _) [⟨_, a⟩, ⟨_, b⟩] =>
        some ({ ps with k := ps.k + 1 },
          [pcEv, .varOp .divu (a.zeroExtend 32) (b.zeroExtend 32)])
      | .REMU .t0 .t0 .t1, .varOp (.urem _) [⟨_, a⟩, ⟨_, b⟩] =>
        some ({ ps with k := ps.k + 1 },
          [pcEv, .varOp .remu (a.zeroExtend 32) (b.zeroExtend 32)])
      | .DIV .t0 .t0 .t1, .varOp (.sdiv _) [⟨_, a⟩, ⟨_, b⟩] =>
        some ({ ps with k := ps.k + 1 },
          [pcEv, .varOp .div (a.signExtend 32) (b.signExtend 32)])
      | .REM .t0 .t0 .t1, .varOp (.srem _) [⟨_, a⟩, ⟨_, b⟩] =>
        some ({ ps with k := ps.k + 1 },
          [pcEv, .varOp .rem (a.signExtend 32) (b.signExtend 32)])
      | .BNE .t0 .x0 (.label lblT), .branch b =>
        if b then
          (findLabelIdx Host.prog lblT).map fun k' =>
            ({ ps with k := k' }, [pcEv, .branch true])
        else
          some ({ ps with k := ps.k + 1 }, [pcEv, .branch false])
      | .JAL .ra (.label g), .call g' =>
        if g == g' then
          (findLabelIdx Host.prog g).map fun k' =>
            ({ ps with
              k := k'
              raReg := (Host.addrOf (ps.k + 1)).toBitVec.setWidth 32
              retIdxStack := (ps.k + 1) :: ps.retIdxStack },
             [pcEv, .jump])
        else none
      | .JALR .x0 .ra (.int64 off), .retFn =>
        if off == 0 then
          match ps.retIdxStack with
          | [] => some ({ ps with halted := true }, [pcEv, .jalr ps.raReg])
          | kRet :: rest =>
            some ({ ps with k := kRet, retIdxStack := rest }, [pcEv, .jalr ps.raReg])
        else none
      | _, _ => none
    | _ => none

/-- `pubStepSilent` and `pubStepEvent` are mutually exclusive at every `PubState`. -/
theorem pubStepSilent_pubStepEvent_disj [Host] {ps : PubState} {ev : LeanQbe.T.CT.LeakEvent}
    {r₁ r₂ : PubState × Kraken.RISCV.CT.LeakTrace 32}
    (h₁ : pubStepSilent ps = some r₁) (h₂ : pubStepEvent ps ev = some r₂) : False := by
  unfold pubStepSilent at h₁
  unfold pubStepEvent at h₂
  cases hh : ps.halted with
  | true => rw [hh] at h₁; simp at h₁
  | false =>
    rw [hh] at h₁ h₂
    dsimp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    cases hk : Host.prog[ps.k]? with
    | none => rw [hk] at h₂; cases h₂
    | some d =>
      rw [hk] at h₁ h₂
      cases d with
      | label _ | byteArray _ | word _ _ => cases h₂
      | instr i =>
        rcases i with ⟨op⟩
        cases op <;> try (dsimp only at h₂; cases h₂)
        case LBU rd src =>
          rcases src with ⟨base, off⟩
          cases base <;> try (dsimp only at h₂; cases h₂)
          cases off <;> try (dsimp only at h₂; cases h₂)
          rename_i c
          cases ev <;> try (dsimp only at h₂; cases h₂)
          dsimp only at h₁ h₂
          cases hc : (c == 0) with
          | true => rw [hc] at h₁; cases h₁
          | false => rw [hc] at h₂; cases h₂
        case SW rs dst =>
          cases rs <;> try (dsimp only at h₂; cases h₂)
          rcases dst with ⟨base, off⟩
          cases base <;> try (dsimp only at h₂; cases h₂)
          cases off <;> try (dsimp only at h₂; cases h₂)
          dsimp only [Operation.isZktDataIndep, Operation.isSilent, Operation.ctClass] at h₁
          cases h₁
        case DIVU rd rs1 rs2 | REMU rd rs1 rs2 | DIV rd rs1 rs2 | REM rd rs1 rs2
        | BNE rs1 rs2 tgt | JALR rd rs1 off =>
          dsimp only [Operation.isZktDataIndep, Operation.isSilent, Operation.ctClass] at h₁
          cases h₁
        case JAL rd tgt =>
          cases rd <;> try (dsimp only at h₂; cases h₂)
          dsimp only [Operation.isZktDataIndep, Operation.isSilent, Operation.ctClass] at h₁
          cases h₁

/-- Multi-step public abstract execution relating source and target leakage trace deltas. -/
inductive PubSteps [Host] :
    PubState → LeanQbe.T.CT.LeakTrace → Kraken.RISCV.CT.LeakTrace 32 → PubState → Prop where
  | refl (ps : PubState) : PubSteps ps [] [] ps
  | silent {ps ps₁ ps₂ Δ tgtRest srcRest} :
      ps.halted = false →
      pubStepSilent ps = some (ps₁, Δ) →
      PubSteps ps₁ srcRest tgtRest ps₂ →
      PubSteps ps srcRest (Δ ++ tgtRest) ps₂
  | event {ps ps₁ ps₂ ev Δ tgtRest srcRest} :
      ps.halted = false →
      pubStepEvent ps ev = some (ps₁, Δ) →
      PubSteps ps₁ srcRest tgtRest ps₂ →
      PubSteps ps (ev :: srcRest) (Δ ++ tgtRest) ps₂

theorem PubSteps.singleSilent [Host] {ps ps' : PubState} {Δ : Kraken.RISCV.CT.LeakTrace 32}
    (hh : ps.halted = false) (h : pubStepSilent ps = some (ps', Δ)) :
    PubSteps ps [] Δ ps' := by
  simpa using PubSteps.silent hh h (PubSteps.refl ps')

theorem PubSteps.singleEvent [Host] {ps ps' : PubState} {ev : LeanQbe.T.CT.LeakEvent}
    {Δ : Kraken.RISCV.CT.LeakTrace 32}
    (hh : ps.halted = false) (h : pubStepEvent ps ev = some (ps', Δ)) :
    PubSteps ps [ev] Δ ps' := by
  simpa using PubSteps.event hh h (PubSteps.refl ps')

theorem PubSteps.trans [Host] {ps₁ ps₂ ps₃ : PubState}
    {s₁ s₂ : LeanQbe.T.CT.LeakTrace} {t₁ t₂ : Kraken.RISCV.CT.LeakTrace 32}
    (h₁ : PubSteps ps₁ s₁ t₁ ps₂) (h₂ : PubSteps ps₂ s₂ t₂ ps₃) :
    PubSteps ps₁ (s₁ ++ s₂) (t₁ ++ t₂) ps₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | silent hh hs _ ih =>
    simpa [List.append_assoc] using PubSteps.silent hh hs (ih h₂)
  | event hh he _ ih =>
    simpa [List.cons_append, List.append_assoc] using PubSteps.event hh he (ih h₂)

/-- Complete halting run of the public abstract leakage machine from `ps` on source trace `src`,
producing target trace `tgt`. -/
@[expose] def PubRun [Host] (ps : PubState) (src : LeanQbe.T.CT.LeakTrace)
    (tgt : Kraken.RISCV.CT.LeakTrace 32) : Prop :=
  ∃ ps', ps'.halted = true ∧ PubSteps ps src tgt ps'

/-- **Functionality / Determinism of `PubRun` (`PubRun_det`, `<= std3`):**
from any fixed `PubState` and source trace `src`, `PubRun` produces at most one target trace. -/
theorem PubRun_det [Host] {ps : PubState} {src : LeanQbe.T.CT.LeakTrace}
    {tgt₁ tgt₂ : Kraken.RISCV.CT.LeakTrace 32}
    (h₁ : PubRun ps src tgt₁) (h₂ : PubRun ps src tgt₂) :
    tgt₁ = tgt₂ := by
  obtain ⟨ps₁', hh₁, hst₁⟩ := h₁
  obtain ⟨ps₂', hh₂, hst₂⟩ := h₂
  suffices ∀ {p s t₁ t₂ q₁ q₂},
      PubSteps p s t₁ q₁ → q₁.halted = true →
      PubSteps p s t₂ q₂ → q₂.halted = true → t₁ = t₂ from
    this hst₁ hh₁ hst₂ hh₂
  intro p s t₁ t₂ q₁ q₂ hA hq₁ hB hq₂
  induction hA generalizing t₂ with
  | refl p =>
    cases hB with
    | refl _ => rfl
    | silent hnf _ _ => rw [hq₁] at hnf; cases hnf
  | silent hnf hs₁ _ ih =>
    cases hB with
    | refl _ => rw [hq₂] at hnf; cases hnf
    | silent _ hs₂ hrest₂ =>
      rw [hs₁] at hs₂
      injection hs₂ with heq
      injection heq with hps hΔ
      subst hps; subst hΔ
      exact congrArg (_ ++ ·) (ih hq₁ hrest₂)
    | event _ he₂ _ =>
      exact False.elim (pubStepSilent_pubStepEvent_disj hs₁ he₂)
  | event hnf he₁ _ ih =>
    cases hB with
    | silent _ hs₂ _ =>
      exact False.elim (pubStepSilent_pubStepEvent_disj hs₂ he₁)
    | event _ he₂ hrest₂ =>
      rw [he₁] at he₂
      injection he₂ with heq
      injection heq with hps hΔ
      subst hps; subst hΔ
      exact congrArg (_ ++ ·) (ih hq₁ hrest₂)

/-! ## 3. Core `stepCT` Stepping, Deterministic Lockstep, and Exact-Length `subHost` -/

theorem host_size_pos_of_instr [Host] {k : Nat} {ins : Instr}
    (hd : Host.prog[k]? = some (.instr ins)) : 0 < Host.layout.size k := by
  unfold Kraken.Layout.size
  rw [hd]
  exact Host.layout.instrSize_pos k

theorem host_addrOf_ne_of_lt_instr [Host] {k kEnd : Nat} {ins : Instr}
    (hd : Host.prog[k]? = some (.instr ins)) (hlt : k < kEnd) :
    Host.addrOf k ≠ Host.addrOf kEnd := by
  intro heq
  have hsb := Host.sizeBefore_eq_of_addrOf_eq heq
  have hpos := host_size_pos_of_instr hd
  have hc : Host.exe.program[k]? =
      some { directive := .instr ins, size := Host.layout.size k } := by
    rw [Host.exe_getElem?, hd]; rfl
  have hsucc := Host.exe.sizeBefore_succ hc
  dsimp only at hsucc
  have hmono := Host.exe.sizeBefore_mono (Nat.succ_le_of_lt hlt)
  rw [Nat.succ_eq_add_one] at hmono
  omega

theorem effects_all_and {w : Nat} {eff : Effects w} (hdet : eff.deterministic = true)
    {P Q : MachineState w → Prop} (hP : eff.All P) (hQ : eff.All Q) :
    eff.All (fun st => P st ∧ Q st) := by
  rw [effects_all_iff_eval_of_deterministic eff hdet] at hP hQ ⊢
  obtain ⟨st₁, h1, hp⟩ := hP
  obtain ⟨st₂, h2, hq⟩ := hQ
  rw [h1] at h2
  injection h2 with heq
  subst heq
  exact ⟨st₁, h1, hp, hq⟩

theorem step1_and {cfg : Config} {exe : Executable} {ms : MachineState cfg.bits}
    {P Q : MachineState cfg.bits → Prop}
    (hP : step1 cfg exe ms P) (hQ : step1 cfg exe ms Q) :
    step1 cfg exe ms (fun ms' => P ms' ∧ Q ms') :=
  effects_all_and (Executable.step_deterministic cfg exe ms) hP hQ

theorem instr_interp_all_and [Kraken.Labels] {ins : Instr} {s : MachineData 32}
    {p : Std.Rco Int64} {P Q : MachineState 32 → Prop}
    (hP : (Instr.interp .rv32im ins s p (fun s' => .done ⟨s', p.upper⟩)
      (fun a s' => .done ⟨s', a⟩)).All P)
    (hQ : (Instr.interp .rv32im ins s p (fun s' => .done ⟨s', p.upper⟩)
      (fun a s' => .done ⟨s', a⟩)).All Q) :
    (Instr.interp .rv32im ins s p (fun s' => .done ⟨s', p.upper⟩)
      (fun a s' => .done ⟨s', a⟩)).All (fun ms' => P ms' ∧ Q ms') :=
  effects_all_and
    (Instr.interp_deterministic .rv32im ins s p (fun _ => rfl) (fun _ _ => rfl))
    hP hQ

theorem eventually_step1_of_stutter {cfg : Config} {exe : Executable}
    {st : MachineState cfg.bits} {P : MachineState cfg.bits → Prop}
    (hstut : Executable.step cfg exe st .done = .done st)
    (hev : Eventually (step1 cfg exe) P st) : P st := by
  induction hev with
  | done _ hp => exact hp
  | step _ _ hs _ ih =>
    unfold step1 at hs
    rw [hstut] at hs
    exact ih _ hs hstut

/-- Invert a `step1` `Eventually` derivation at an instruction strictly before `kEnd`. -/
theorem eventually_step1_inv_instr [Host] {k kEnd : Nat} {ins : Instr}
    (hd : Host.prog[k]? = some (.instr ins)) (hlt : k < kEnd)
    {Q : MachineData 32 → Prop} {s : MachineData 32}
    (hev : Eventually (step1 .rv32im Host.exe)
      (fun st => (st.pc = Host.addrOf kEnd ∧ Q st.data) ∨ False) ⟨s, Host.addrOf k⟩) :
    step1 .rv32im Host.exe ⟨s, Host.addrOf k⟩
      (fun ms' => Eventually (step1 .rv32im Host.exe)
        (fun st => (st.pc = Host.addrOf kEnd ∧ Q st.data) ∨ False) ms') := by
  cases hev with
  | done _ hp =>
    rcases hp with ⟨hpc, _⟩ | hf
    · exact False.elim (host_addrOf_ne_of_lt_instr hd hlt hpc)
    · exact False.elim hf
  | step _ mid_p hstep hcont =>
    exact effects_all_mono hcont _ hstep

@[expose, instance_reducible]
def subLayout [Host] (p : Program) (k0 : Nat) : Kraken.Layout p where
  start := Host.addrOf k0
  instrSize i := Host.layout.instrSize (k0 + i)
  instrSize_pos i := Host.layout.instrSize_pos (k0 + i)

private theorem subLayout_size_eq [Host] {p : Program} {k0 : Nat}
    (hk0 : WP.IsInfixAt p Host.prog k0) {i : Nat} (hi : i < p.length) :
    (subLayout p k0).size i = Host.layout.size (k0 + i) := by
  have hget := (WP.isInfixAt_iff_getElem?.mp hk0) i hi
  unfold Kraken.Layout.size
  rw [List.getElem?_eq_getElem hi, hget]
  cases p[i] <;> rfl

private theorem subLayout_sizeBefore_add [Host] {p : Program} {k0 : Nat}
    (hk0 : WP.IsInfixAt p Host.prog k0) :
    ∀ {i : Nat}, i ≤ p.length →
      (@Kraken.Program.toExecutable _ _ p (subLayout p k0)).sizeBefore i +
        Host.exe.sizeBefore k0 = Host.exe.sizeBefore (k0 + i)
  | 0, _ => by
    simp [Kraken.Executable.sizeBefore]
  | i + 1, hi => by
    have hilt : i < p.length := by omega
    have hget := (WP.isInfixAt_iff_getElem?.mp hk0) i hilt
    have hsz := subLayout_size_eq hk0 hilt
    have hcSub : (@Kraken.Program.toExecutable _ _ p (subLayout p k0)).program[i]? =
        some { directive := p[i], size := (subLayout p k0).size i } := by
      simp [Kraken.Program.toExecutable, Kraken.Layout.apply_getElem?,
        List.getElem?_eq_getElem hilt]
    have hcHost : Host.exe.program[k0 + i]? =
        some { directive := p[i], size := Host.layout.size (k0 + i) } := by
      rw [Host.exe_getElem?, hget]; rfl
    rw [Kraken.Executable.sizeBefore_succ _ hcSub,
      show k0 + (i + 1) = (k0 + i) + 1 by omega,
      Kraken.Executable.sizeBefore_succ _ hcHost,
      ← subLayout_sizeBefore_add hk0 (by omega), hsz]
    omega

/-- Exact-length `Kraken.RISCV.Host` for a label-free straight-line infix `p` occurring at `k0`
inside ambient `[Host]`: matches `Host.addrOf (k0 + i)` at every `i ≤ p.length` and stutters
(absorbs) at `p.length`. -/
@[expose, instance_reducible]
def subHost [Host] (p : Program) (k0 : Nat) (hk0 : WP.IsInfixAt p Host.prog k0)
    (hnoLbl : Kraken.Program.labels p = []) : Kraken.RISCV.Host where
  prog := p
  layout :=
    { subLayout p k0 with
      no_overflow := by
        have hlen : (@Kraken.Program.toExecutable _ _ p (subLayout p k0)).program.length =
            p.length := by
          simp [Kraken.Program.toExecutable, Kraken.Layout.apply]
        have hsbEq :
            (@Kraken.Program.toExecutable _ _ p (subLayout p k0)).sizeBefore p.length =
              @Kraken.Program.size _ _ p (subLayout p k0) := by
          unfold Kraken.Executable.sizeBefore
          rw [List.take_of_length_le (Nat.le_of_eq hlen)]
          exact @Kraken.Program.map_size_toExecutable_eq _ _ p (subLayout p k0)
        have hadd := subLayout_sizeBefore_add hk0 (Nat.le_refl p.length)
        have hlt : Host.exe.sizeBefore (k0 + p.length) < 2 ^ 64 :=
          Kraken.Program.sizeBefore_lt Host.prog (k0 + p.length)
        rw [← hsbEq]
        omega
      unique_labels := by rw [hnoLbl]; exact List.nodup_nil }

theorem subHost_addrOf [hHost : Host] {p : Program} {k0 : Nat}
    (hk0 : WP.IsInfixAt p (@Host.prog hHost) k0) (hnoLbl : Kraken.Program.labels p = [])
    {i : Nat} (hi : i ≤ p.length) :
    @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) i = @Host.addrOf hHost (k0 + i) := by
  have hadd := @subLayout_sizeBefore_add hHost p k0 hk0 i hi
  have hlhs : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) i =
      @Host.addrOf hHost k0 +
        Int64.ofNat ((@Kraken.Program.toExecutable _ _ p (@subLayout hHost p k0)).sizeBefore i) :=
    rfl
  rw [hlhs]
  have hrhs : @Host.addrOf hHost (k0 + i) =
      (@Host.exe hHost).startAddr + Int64.ofNat ((@Host.exe hHost).sizeBefore (k0 + i)) := rfl
  have hk0Def : @Host.addrOf hHost k0 =
      (@Host.exe hHost).startAddr + Int64.ofNat ((@Host.exe hHost).sizeBefore k0) := rfl
  rw [hrhs, ← hadd, hk0Def]
  have hofNat : ∀ a b : Nat, Int64.ofNat (a + b) = Int64.ofNat a + Int64.ofNat b := by
    intro a b
    apply Int64.toBitVec_inj.mp
    simp [Int64.toBitVec_add, Int64.toBitVec_ofNat']
  rw [hofNat, Int64.add_comm (Int64.ofNat _) (Int64.ofNat _), ← Int64.add_assoc]

theorem subHost_labels_subset [hHost : Host] {p : Program} {k0 : Nat}
    (hk0 : WP.IsInfixAt p (@Host.prog hHost) k0) (hnoLbl : Kraken.Program.labels p = []) :
    (@Host.exe (@subHost hHost p k0 hk0 hnoLbl)).labels ⊆ (@Host.exe hHost).labels := by
  intro l a hl
  have hnone : (@Host.exe (@subHost hHost p k0 hk0 hnoLbl)).labels.label? l = none := by
    apply @Host.label?_eq_none (@subHost hHost p k0 hk0 hnoLbl) l
    intro i hi
    have hiP : p[i]? = some (.label l) := hi
    have hmem : l ∈ Kraken.Program.labels p :=
      List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hiP, rfl⟩
    rw [hnoLbl] at hmem
    cases hmem
  rw [hnone] at hl
  cases hl

theorem subHost_step1_iff [hHost : Host] {p : Program} {k0 : Nat}
    (hk0 : WP.IsInfixAt p (@Host.prog hHost) k0) (hnoLbl : Kraken.Program.labels p = [])
    {i : Nat} {ins : Instr} (hi : i < p.length) (hpi : p[i]? = some (.instr ins))
    (hused : ins.op.usedLabels = [])
    {s : MachineData 32} {P : MachineState 32 → Prop} :
    step1 .rv32im (@Host.exe (@subHost hHost p k0 hk0 hnoLbl)) ⟨s, @Host.addrOf hHost (k0 + i)⟩ P ↔
      step1 .rv32im (@Host.exe hHost) ⟨s, @Host.addrOf hHost (k0 + i)⟩ P := by
  have haddr0 : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) i =
      @Host.addrOf hHost (k0 + i) :=
    @subHost_addrOf hHost p k0 hk0 hnoLbl i (by omega)
  have haddr1 : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) (i + 1) =
      @Host.addrOf hHost (k0 + i + 1) := by
    simpa [Nat.add_assoc] using @subHost_addrOf hHost p k0 hk0 hnoLbl (i + 1) (by omega)
  have hhostAt : (@Host.prog hHost)[k0 + i]? = some (.instr ins) := by
    have h := (WP.isInfixAt_iff_getElem?.mp hk0) i hi
    rw [List.getElem?_eq_getElem hi] at hpi
    injection hpi with hpi'
    rwa [hpi'] at h
  have hposSub : 0 < (@subHost hHost p k0 hk0 hnoLbl).layout.size i :=
    @host_size_pos_of_instr (@subHost hHost p k0 hk0 hnoLbl) i ins hpi
  have hposHost : 0 < (@Host.layout hHost).size (k0 + i) :=
    @host_size_pos_of_instr hHost (k0 + i) ins hhostAt
  rw [← haddr0,
    @Host.step1_iff_interp (@subHost hHost p k0 hk0 hnoLbl) .rv32im i (.instr ins) hpi hposSub,
    haddr0, haddr1,
    @Host.step1_iff_interp hHost .rv32im (k0 + i) (.instr ins) hhostAt hposHost]
  dsimp only [Directive.interp]
  rw [Instr.interp_mono (@subHost_labels_subset hHost p k0 hk0 hnoLbl) .rv32im ins
    (fun l hl => by simp [Instr.usedLabels, hused] at hl)]

theorem subHost_stutter_end [hHost : Host] {p : Program} {k0 : Nat}
    (hk0 : WP.IsInfixAt p (@Host.prog hHost) k0) (hnoLbl : Kraken.Program.labels p = [])
    (hallInstr : ∀ d ∈ p, ∃ ins, d = .instr ins) (s : MachineData 32) :
    Executable.step .rv32im (@Host.exe (@subHost hHost p k0 hk0 hnoLbl))
        ⟨s, @Host.addrOf hHost (k0 + p.length)⟩ .done =
      .done ⟨s, @Host.addrOf hHost (k0 + p.length)⟩ := by
  have haddrEnd : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) p.length =
      @Host.addrOf hHost (k0 + p.length) :=
    @subHost_addrOf hHost p k0 hk0 hnoLbl p.length (Nat.le_refl p.length)
  rw [← haddrEnd]
  have hnil : (@Host.exe (@subHost hHost p k0 hk0 hnoLbl)).directivesAtAddress
      (@Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) p.length) = [] := by
    cases p with
    | nil =>
      letI : Kraken.Layout ([] : Program) := (@subHost hHost [] k0 hk0 hnoLbl).layout.toLayout
      dsimp only [Kraken.Executable.directivesAtAddress, Host.exe, Host.prog, subHost]
      rw [Kraken.Program.withAddresses_toExecutable ([] : Program)]
      rfl
    | cons d ds =>
      have hne : 0 < (d :: ds).length := Nat.zero_lt_succ _
      have hlastMem : (d :: ds)[(d :: ds).length - 1]'(by omega) ∈ (d :: ds) := List.getElem_mem _
      obtain ⟨ins, hins⟩ := hallInstr _ hlastMem
      have hlastPos : 0 < (@subHost hHost (d :: ds) k0 hk0 hnoLbl).layout.size
          ((d :: ds).length - 1) :=
        @host_size_pos_of_instr (@subHost hHost (d :: ds) k0 hk0 hnoLbl)
          ((d :: ds).length - 1) ins
          (by change (d :: ds)[(d :: ds).length - 1]? = some (.instr ins)
              rw [List.getElem?_eq_getElem (by omega), hins])
      exact @directivesAtAddress_addrOf_length (d :: ds)
        (@subHost hHost (d :: ds) k0 hk0 hnoLbl).layout hne hlastPos
  unfold Executable.step
  dsimp only
  rw [hnil]
  rfl

/-- Extract the postcondition `Q` when a `subHost` `Eventually` derivation reaches
`k0 + p.length`. -/
theorem subHost_extract_post [hHost : Host] {p : Program} {k0 : Nat}
    (hk0 : WP.IsInfixAt p (@Host.prog hHost) k0) (hnoLbl : Kraken.Program.labels p = [])
    (hallInstr : ∀ d ∈ p, ∃ ins, d = .instr ins)
    {Q : MachineData 32 → Prop} {s : MachineData 32}
    (hev : Eventually (step1 .rv32im (@Host.exe (@subHost hHost p k0 hk0 hnoLbl)))
      (fun st => (st.pc = @Host.addrOf hHost (k0 + p.length) ∧ Q st.data) ∨ False)
      ⟨s, @Host.addrOf hHost (k0 + p.length)⟩) :
    Q s := by
  have h := eventually_step1_of_stutter (@subHost_stutter_end hHost p k0 hk0 hnoLbl hallInstr s) hev
  rcases h with ⟨_, hq⟩ | hf
  · exact hq
  · exact False.elim hf

/-- Invert a `subHost` `Eventually` derivation at instruction index `i < p.length`, transferring
the single step into ambient `Host.exe`. -/
theorem subHost_inv_step1 [hHost : Host] {p : Program} {k0 : Nat}
    (hk0 : WP.IsInfixAt p (@Host.prog hHost) k0) (hnoLbl : Kraken.Program.labels p = [])
    {i : Nat} {ins : Instr} (hi : i < p.length) (hpi : p[i]? = some (.instr ins))
    (hused : ins.op.usedLabels = [])
    {Q : MachineData 32 → Prop} {s : MachineData 32}
    (hev : Eventually (step1 .rv32im (@Host.exe (@subHost hHost p k0 hk0 hnoLbl)))
      (fun st => (st.pc = @Host.addrOf hHost (k0 + p.length) ∧ Q st.data) ∨ False)
      ⟨s, @Host.addrOf hHost (k0 + i)⟩) :
    step1 .rv32im (@Host.exe hHost) ⟨s, @Host.addrOf hHost (k0 + i)⟩
      (fun ms' => Eventually (step1 .rv32im (@Host.exe (@subHost hHost p k0 hk0 hnoLbl)))
        (fun st => (st.pc = @Host.addrOf hHost (k0 + p.length) ∧ Q st.data) ∨ False) ms') := by
  have haddrI : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) i =
      @Host.addrOf hHost (k0 + i) :=
    @subHost_addrOf hHost p k0 hk0 hnoLbl i (by omega)
  have haddrEnd : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) p.length =
      @Host.addrOf hHost (k0 + p.length) :=
    @subHost_addrOf hHost p k0 hk0 hnoLbl p.length (Nat.le_refl _)
  have hev' : Eventually (step1 .rv32im (@Host.exe (@subHost hHost p k0 hk0 hnoLbl)))
      (fun st =>
        (st.pc = @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) p.length ∧ Q st.data) ∨ False)
      ⟨s, @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) i⟩ := by
    rwa [haddrI, haddrEnd]
  have hstepSub := @eventually_step1_inv_instr (@subHost hHost p k0 hk0 hnoLbl)
    i p.length ins hpi hi Q s hev'
  rw [haddrI, haddrEnd] at hstepSub
  exact (@subHost_step1_iff hHost p k0 hk0 hnoLbl i ins hi hpi hused s _).mp hstepSub

/-! ## 4. Straight-Line Public Agreement & Master Lifting Theorem -/

/-- Agreement between the abstract `PubState` and concrete `MachineData 32`. -/
@[expose] def PubStateAgrees (ps : PubState) (s : MachineData 32) : Prop :=
  ps.halted = false ∧
  s.regs.get .sp = ps.sp ∧
  s.regs.get .ra = ps.raReg ∧
  (∀ v, ps.t3 = some v → s.regs.get .t3 = v)

/-- Check that a `Zkt`-silent instruction does not write `.sp`, `.ra`, or `.t3`. -/
@[expose] def isPlainZktOp : Operation → Bool
  | .LUI rd _ | .AUIPC rd _
  | .ADDI rd _ _ | .SLTI rd _ _ | .SLTIU rd _ _ | .XORI rd _ _ | .ORI rd _ _ | .ANDI rd _ _
  | .SLLI rd _ _ | .SRLI rd _ _ | .SRAI rd _ _
  | .ADD rd _ _ | .SUB rd _ _ | .SLL rd _ _ | .SLT rd _ _ | .SLTU rd _ _
  | .XOR rd _ _ | .SRL rd _ _ | .SRA rd _ _ | .OR rd _ _ | .AND rd _ _
  | .MUL rd _ _ | .MULH rd _ _ | .MULHSU rd _ _ | .MULHU rd _ _ =>
    decide (rd ≠ .sp) && decide (rd ≠ .ra) && decide (rd ≠ .t3)
  | _ => false

/-- Straight-line instruction kind safe for automatic `PubSteps` lifting (reads/writes stack slots
and scratch/arg/ret registers without modifying `.sp` or `.ra`). -/
inductive PubPlainStep : Directive → Bool → Bool → Prop where
  | plainZkt {op : Operation} (hp : isPlainZktOp op = true) (b : Bool) :
      PubPlainStep (.instr ⟨op⟩) b b
  | addiT3X0 (imm : Int64) (b : Bool) :
      PubPlainStep (.instr ⟨.ADDI .t3 .x0 (.int64 imm)⟩) b true
  | luiT3 (imm : Int64) (b : Bool) :
      PubPlainStep (.instr ⟨.LUI .t3 (.int64 imm)⟩) b true
  | addiT3T3 (imm : Int64) :
      PubPlainStep (.instr ⟨.ADDI .t3 .t3 (.int64 imm)⟩) true true
  | addT3SpT3 :
      PubPlainStep (.instr ⟨.ADD .t3 .sp .t3⟩) true true
  | lwSp {rd : Reg} (off : Int64) (hsp : rd ≠ .sp) (hra : rd ≠ .ra) (ht3 : rd ≠ .t3) (b : Bool) :
      PubPlainStep (.instr ⟨.LW rd { base := .sp, offset := .int64 off }⟩) b b
  | lwT3 {rd : Reg} (hsp : rd ≠ .sp) (hra : rd ≠ .ra) (ht3 : rd ≠ .t3) :
      PubPlainStep (.instr ⟨.LW rd { base := .t3, offset := .int64 0 }⟩) true true
  | swSp {rs : Reg} (off : Int64) (hra : rs ≠ .ra) (b : Bool) :
      PubPlainStep (.instr ⟨.SW rs { base := .sp, offset := .int64 off }⟩) b b
  | swT3 {rs : Reg} (hra : rs ≠ .ra) :
      PubPlainStep (.instr ⟨.SW rs { base := .t3, offset := .int64 0 }⟩) true true

/-- Sequence of `PubPlainStep` directives threading `t3Known : Bool`. -/
inductive PubPlainSeq : Program → Bool → Bool → Prop where
  | nil (b : Bool) : PubPlainSeq [] b b
  | cons {d : Directive} {ds : Program} {b₁ b₂ b₃ : Bool} :
      PubPlainStep d b₁ b₂ → PubPlainSeq ds b₂ b₃ → PubPlainSeq (d :: ds) b₁ b₃

theorem PubPlainSeq.append {p q : Program} {b₁ b₂ b₃ : Bool}
    (hp : PubPlainSeq p b₁ b₂) (hq : PubPlainSeq q b₂ b₃) :
    PubPlainSeq (p ++ q) b₁ b₃ := by
  induction hp with
  | nil _ => exact hq
  | cons hd _ ih => exact .cons hd (ih hq)

private theorem pubPlainStep_is_instr {d : Directive} {b₁ b₂ : Bool} (h : PubPlainStep d b₁ b₂) :
    ∃ ins, d = .instr ins := by
  cases h <;> exact ⟨_, rfl⟩

theorem pubPlainSeq_all_instr {p : Program} {b₁ b₂ : Bool} (hp : PubPlainSeq p b₁ b₂) :
    ∀ d ∈ p, ∃ ins, d = .instr ins := by
  induction hp with
  | nil _ => intro _ hm; cases hm
  | cons hd _ ih =>
    intro d hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact pubPlainStep_is_instr hd
    · exact ih d hrest

theorem labels_nil_of_all_instr {p : Program} (h : ∀ d ∈ p, ∃ ins, d = .instr ins) :
    Kraken.Program.labels p = [] := by
  induction p with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨ins, rfl⟩ := h d List.mem_cons_self
    exact ih (fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))

theorem load_all_preserves_regs {w : Nat} {s : MachineData w} {addr : BitVec w}
    {mw : MemWidth} {rd : Reg} {f : mw.type → BitVec w} {pc' : Int64}
    {P : MachineState w → Prop}
    (h : (s.load addr mw (fun val s' => s'.setReg rd (f val) (fun d' => .done ⟨d', pc'⟩))).All P) :
    (s.load addr mw (fun val s' => s'.setReg rd (f val) (fun d' => .done ⟨d', pc'⟩))).All
      (fun ms' => ms'.pc = pc' ∧ ∀ r, r ≠ rd → ms'.data.regs.get r = s.regs.get r) := by
  unfold MachineData.load at h ⊢
  split at h
  · exact h.elim
  · rename_i hc
    rw [ite_eq_right hc]
    simp only [Kraken.Effects.All_require_read_access] at h ⊢
    cases hm : Mem.loadInt s.dmem addr mw.bytes with
    | none => rw [hm] at h; exact h.elim
    | some z =>
      dsimp only [MachineData.setReg, Kraken.Effects.All]
      exact ⟨rfl, fun r hne => RegFile.get_set_of_ne s.regs hne.symm _⟩

theorem store_all_preserves_regs {w : Nat} {s : MachineData w} {addr : BitVec w}
    {mw : MemWidth} {v : mw.type} {pc' : Int64} {P : MachineState w → Prop}
    (h : (s.store addr v (fun d' => .done ⟨d', pc'⟩)).All P) :
    (s.store addr v (fun d' => .done ⟨d', pc'⟩)).All
      (fun ms' => ms'.pc = pc' ∧ ms'.data.regs = s.regs) := by
  unfold MachineData.store at h ⊢
  split at h
  · exact h.elim
  · rename_i hc
    rw [ite_eq_right hc]
    simp only [Kraken.Effects.All_require_write_access] at h ⊢
    cases hm : Mem.loadInt s.dmem addr mw.bytes with
    | none => rw [hm] at h; exact h.elim
    | some _ =>
      exact ⟨rfl, rfl⟩

private theorem reg_beq_false_of_ne {r₁ r₂ : Reg} (h : r₁ ≠ r₂) : (r₁ == r₂) = false := by
  cases r₁ <;> cases r₂ <;> first | exact absurd rfl h | rfl

private theorem plainZktOp_step [Host] {op : Operation} (hp : isPlainZktOp op = true)
    {k : Nat} (hd : Host.prog[k]? = some (.instr ⟨op⟩))
    {s : MachineData 32} {ps : PubState} (hk : ps.k = k) (hag : PubStateAgrees ps s)
    {P : MachineState 32 → Prop}
    (hstep : step1 .rv32im Host.exe ⟨s, Host.addrOf k⟩ P) :
    let ps' := { ps with k := k + 1 }
    let Δ : Kraken.RISCV.CT.LeakTrace 32 := [.execPc (Host.addrOf k)]
    pubStepSilent ps = some (ps', Δ) ∧
    ∀ {tr : Kraken.RISCV.CT.LeakTrace 32} {post : MachineStateCT 32 → Prop},
      (∀ s', P ⟨s', Host.addrOf (k + 1)⟩ → PubStateAgrees ps' s' →
        Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s', Host.addrOf (k + 1)⟩, tr ++ Δ⟩) →
      Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ := by
  obtain ⟨hh, hsp, hra, ht3⟩ := hag
  subst hk
  have hzkt : op.isZktDataIndep = true := by
    cases op <;> try (dsimp only [isPlainZktOp] at hp; cases hp)
    all_goals rfl
  have hpub : pubStepSilent ps =
      some ({ ps with k := ps.k + 1 }, [.execPc (Host.addrOf ps.k)]) := by
    unfold pubStepSilent
    rw [hh]
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    rw [hd]
    dsimp only
    cases op <;> try (dsimp only [isPlainZktOp] at hp; cases hp)
    case LUI rd imm =>
      dsimp only [isPlainZktOp] at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      cases rd <;> first | exact absurd rfl hp.2 | rfl
    case ADDI rd rs1 imm =>
      dsimp only [isPlainZktOp] at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      cases rd <;> first | exact absurd rfl hp.1.1 | exact absurd rfl hp.2 | rfl
    case ADD rd rs1 rs2 =>
      dsimp only [isPlainZktOp] at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      cases rd <;> first | exact absurd rfl hp.1.1 | exact absurd rfl hp.2 | rfl
    all_goals rfl
  refine ⟨hpub, fun {tr post} hcont => ?_⟩
  apply stepCT_at_instr .rv32im .zkt hd
  rw [Host.step1_iff_interp .rv32im hd (host_size_pos_of_instr hd)] at hstep
  have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ⟨op⟩
      ⟨Host.addrOf ps.k, Host.addrOf (ps.k + 1)⟩ s = [.execPc (Host.addrOf ps.k)] := by
    unfold Instr.leakEvents
    have hnil := ((@Operation.isZktDataIndep_iff Host.exe.labels .rv32im op
      ⟨Host.addrOf ps.k, Host.addrOf (ps.k + 1)⟩).mp hzkt).2 s
    rw [hnil]
  dsimp only
  change (@Instr.interp Host.exe.labels .rv32im ⟨op⟩ s
      ⟨Host.addrOf ps.k, Host.addrOf (ps.k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (ps.k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All
    (fun ms' => Eventually (stepCT .rv32im .zkt Host.exe) post
      ⟨ms', tr ++ @Instr.leakEvents Host.exe.labels .rv32im .zkt ⟨op⟩
        ⟨Host.addrOf ps.k, Host.addrOf (ps.k + 1)⟩ s⟩)
  rw [hleak]
  have hpres :
      (@Instr.interp Host.exe.labels .rv32im ⟨op⟩ s ⟨Host.addrOf ps.k, Host.addrOf (ps.k + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (ps.k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All
        (fun ms' => ms'.pc = Host.addrOf (ps.k + 1) ∧
          PubStateAgrees { ps with k := ps.k + 1 } ms'.data) := by
    cases op <;> try (dsimp only [isPlainZktOp] at hp; cases hp)
    all_goals
      dsimp only [isPlainZktOp] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨⟨hneSp, hneRa⟩, hneT3⟩
    case SLLI rd rs1 sh | SRLI rd rs1 sh | SRAI rd rs1 sh =>
      dsimp only [Directive.interp, Instr.interp, Operation.interp, Config.bits, Xlen.bits]
        at hstep ⊢
      by_cases hsh : sh < 32
      · simp only [hsh, MachineData.setReg, Kraken.Effects.All]
        exact ⟨rfl, hh,
          by rw [RegFile.get_set_of_ne _ hneSp, hsp],
          by rw [RegFile.get_set_of_ne _ hneRa, hra],
          fun v hv => by rw [RegFile.get_set_of_ne _ hneT3, ht3 v hv]⟩
      · simp only [hsh, Kraken.Effects.All] at hstep
        exact hstep.elim
    all_goals
      dsimp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg,
        Kraken.Effects.All]
      exact ⟨rfl, hh,
        by rw [RegFile.get_set_of_ne _ hneSp, hsp],
        by rw [RegFile.get_set_of_ne _ hneRa, hra],
        fun v hv => by rw [RegFile.get_set_of_ne _ hneT3, ht3 v hv]⟩
  have hdet := @Instr.interp_deterministic Host.exe.labels .rv32im ⟨op⟩ s
    ⟨Host.addrOf ps.k, Host.addrOf (ps.k + 1)⟩
    (fun s' => .done ⟨s', Host.addrOf (ps.k + 1)⟩) (fun a s' => .done ⟨s', a⟩)
    (fun _ => rfl) (fun _ _ => rfl)
  refine effects_all_mono (fun ms' ⟨h1, hpc, hag'⟩ => ?_) _ (effects_all_and hdet hstep hpres)
  rcases ms' with ⟨d', pc'⟩
  dsimp only at hpc hag' h1 ⊢
  subst hpc
  exact hcont d' h1 hag'

private theorem pubPlainStep_exec [Host] {d : Directive} {b₁ b₂ : Bool}
    (hp : PubPlainStep d b₁ b₂) {k : Nat} (hd : Host.prog[k]? = some d)
    {s : MachineData 32} {ps : PubState} (hk : ps.k = k)
    (hag : PubStateAgrees ps s) (ht3b : b₁ = true → ps.t3.isSome = true)
    {P : MachineState 32 → Prop}
    (hstep : step1 .rv32im Host.exe ⟨s, Host.addrOf k⟩ P) :
    ∃ ps' Δ,
      pubStepSilent ps = some (ps', Δ) ∧
      ps'.k = k + 1 ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
      ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
      (b₂ = true → ps'.t3.isSome = true) ∧
      ∀ {tr : Kraken.RISCV.CT.LeakTrace 32} {post : MachineStateCT 32 → Prop},
        (∀ s', P ⟨s', Host.addrOf (k + 1)⟩ → PubStateAgrees ps' s' →
          Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s', Host.addrOf (k + 1)⟩, tr ++ Δ⟩) →
        Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ := by
  obtain ⟨hh, hsp, hra, ht3⟩ := hag
  subst hk
  rcases ps with ⟨pk, psp, pt3, pra, pras, prets, pha, phalted⟩
  dsimp only at hh hsp hra ht3 ht3b hd ⊢
  subst hh
  cases hp with
  | plainZkt hpl _ =>
    obtain ⟨hpub, hct⟩ := plainZktOp_step (ps := ⟨pk, psp, pt3, pra, pras, prets, pha, false⟩)
      hpl hd rfl ⟨rfl, hsp, hra, ht3⟩ hstep
    exact ⟨_, [.execPc (Host.addrOf pk)],
      hpub, rfl, rfl, rfl, rfl, rfl, ht3b, hct⟩
  | addiT3X0 imm _ =>
    let ps' : PubState :=
      ⟨pk + 1, psp, some (imm.toBitVec.setWidth 32), pra, pras, prets, pha, false⟩
    have hpub : pubStepSilent ⟨pk, psp, pt3, pra, pras, prets, pha, false⟩ =
        some (ps', [.execPc (Host.addrOf pk)]) := by
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd]; rfl
    refine ⟨ps', [.execPc (Host.addrOf pk)], hpub, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
    intro tr post hcont
    apply stepCT_at_instr .rv32im .zkt hd
    rw [Host.step1_iff_interp .rv32im hd (host_size_pos_of_instr hd)] at hstep
    dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
      MachineData.setReg, Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents,
      Operation.ctClass] at hstep ⊢
    refine hcont _ hstep ⟨rfl, ?_, ?_, ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide), hsp]
    · rw [RegFile.get_set_of_ne _ (by decide), hra]
    · intro v hv; injection hv with hv; subst hv
      rw [RegFile.get_set_same _ (by decide), RegFile.get_x0, BitVec.zero_add]
  | luiT3 imm _ =>
    let ps' : PubState :=
      ⟨pk + 1, psp, some ((imm.toBitVec.setWidth 32) <<< 12), pra, pras, prets, pha, false⟩
    have hpub : pubStepSilent ⟨pk, psp, pt3, pra, pras, prets, pha, false⟩ =
        some (ps', [.execPc (Host.addrOf pk)]) := by
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd]; rfl
    refine ⟨ps', [.execPc (Host.addrOf pk)], hpub, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
    intro tr post hcont
    apply stepCT_at_instr .rv32im .zkt hd
    rw [Host.step1_iff_interp .rv32im hd (host_size_pos_of_instr hd)] at hstep
    dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
      MachineData.setReg, Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents,
      Operation.ctClass] at hstep ⊢
    refine hcont _ hstep ⟨rfl, ?_, ?_, ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide), hsp]
    · rw [RegFile.get_set_of_ne _ (by decide), hra]
    · intro v hv; injection hv with hv; subst hv
      rw [RegFile.get_set_same _ (by decide)]
      exact BitVec.signExtend_eq _
  | addiT3T3 imm =>
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (ht3b rfl)
    subst hv0
    let ps' : PubState :=
      ⟨pk + 1, psp, some (v0 + imm.toBitVec.setWidth 32), pra, pras, prets, pha, false⟩
    have hpub : pubStepSilent ⟨pk, psp, some v0, pra, pras, prets, pha, false⟩ =
        some (ps', [.execPc (Host.addrOf pk)]) := by
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd]; rfl
    refine ⟨ps', [.execPc (Host.addrOf pk)], hpub, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
    intro tr post hcont
    apply stepCT_at_instr .rv32im .zkt hd
    rw [Host.step1_iff_interp .rv32im hd (host_size_pos_of_instr hd)] at hstep
    dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
      MachineData.setReg, Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents,
      Operation.ctClass] at hstep ⊢
    refine hcont _ hstep ⟨rfl, ?_, ?_, ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide), hsp]
    · rw [RegFile.get_set_of_ne _ (by decide), hra]
    · intro v hv; injection hv with hv; subst hv
      rw [RegFile.get_set_same _ (by decide), ht3 v0 rfl]
  | addT3SpT3 =>
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (ht3b rfl)
    subst hv0
    let ps' : PubState := ⟨pk + 1, psp, some (psp + v0), pra, pras, prets, pha, false⟩
    have hpub : pubStepSilent ⟨pk, psp, some v0, pra, pras, prets, pha, false⟩ =
        some (ps', [.execPc (Host.addrOf pk)]) := by
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd]; rfl
    refine ⟨ps', [.execPc (Host.addrOf pk)], hpub, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
    intro tr post hcont
    apply stepCT_at_instr .rv32im .zkt hd
    rw [Host.step1_iff_interp .rv32im hd (host_size_pos_of_instr hd)] at hstep
    dsimp only [Directive.interp, Instr.interp, Operation.interp,
      MachineData.setReg, Kraken.Effects.All, Instr.leakEvents, Operation.leakEvents,
      Operation.ctClass] at hstep ⊢
    refine hcont _ hstep ⟨rfl, ?_, ?_, ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide), hsp]
    · rw [RegFile.get_set_of_ne _ (by decide), hra]
    · intro v hv; injection hv with hv; subst hv
      rw [RegFile.get_set_same _ (by decide), hsp, ht3 v0 rfl]
  | lwSp off hnsp hnra hnt3 _ =>
    rename_i rd
    let ins : Instr := ⟨.LW rd { base := .sp, offset := .int64 off }⟩
    let ps' : PubState := ⟨pk + 1, psp, pt3, pra, pras, prets, pha, false⟩
    let Δ : Kraken.RISCV.CT.LeakTrace 32 :=
      [.execPc (Host.addrOf pk), .load (psp + off.toBitVec.setWidth 32) .W32]
    have hpub : pubStepSilent ⟨pk, psp, pt3, pra, pras, prets, pha, false⟩ = some (ps', Δ) := by
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd]
      dsimp only [Reg.sp]; rw [reg_beq_false_of_ne hnra]; rfl
    refine ⟨ps', Δ, hpub, rfl, rfl, rfl, rfl, rfl, ht3b, ?_⟩
    intro tr post hcont
    apply stepCT_at_instr .rv32im .zkt hd
    rw [Host.step1_iff_interp .rv32im hd (host_size_pos_of_instr hd)] at hstep
    have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ins
        ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩ s = Δ := by
      dsimp only [ins, Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
        ConstExpr.interp!, Δ]
      rw [hsp]
    dsimp only
    change (@Instr.interp Host.exe.labels .rv32im ins s ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩
      _ _).All (fun ms' => Eventually (stepCT .rv32im .zkt Host.exe) post
        ⟨ms', tr ++ @Instr.leakEvents Host.exe.labels .rv32im .zkt ins
          ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩ s⟩)
    rw [hleak]
    have hpres := load_all_preserves_regs hstep
    refine effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ?_) _ (instr_interp_all_and hstep hpres)
    rcases ms' with ⟨d', pc'⟩; dsimp only at hpc hregs h1 ⊢; subst hpc
    exact hcont d' h1 ⟨rfl, by rw [hregs .sp hnsp.symm, hsp], by rw [hregs .ra hnra.symm, hra],
      fun v hv => by rw [hregs .t3 hnt3.symm, ht3 v hv]⟩
  | lwT3 hnsp hnra hnt3 =>
    rename_i rd
    let ins : Instr := ⟨.LW rd { base := .t3, offset := .int64 0 }⟩
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (ht3b rfl)
    subst hv0
    let ps' : PubState := ⟨pk + 1, psp, some v0, pra, pras, prets, pha, false⟩
    let Δ : Kraken.RISCV.CT.LeakTrace 32 := [.execPc (Host.addrOf pk), .load v0 .W32]
    have hpub : pubStepSilent ⟨pk, psp, some v0, pra, pras, prets, pha, false⟩ =
        some (ps', Δ) := by
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd]
      have h0eq : ((0 : Int64) == 0) = true := rfl
      dsimp only [Reg.t3, Option.bind]
      simp only [h0eq, Bool.false_eq_true, ↓reduceIte, reg_beq_false_of_ne hnra]
      rfl
    refine ⟨ps', Δ, hpub, rfl, rfl, rfl, rfl, rfl, ht3b, ?_⟩
    intro tr post hcont
    apply stepCT_at_instr .rv32im .zkt hd
    rw [Host.step1_iff_interp .rv32im hd (host_size_pos_of_instr hd)] at hstep
    have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ins
        ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩ s = Δ := by
      dsimp only [ins, Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
        ConstExpr.interp!, Δ]
      rw [ht3 v0 rfl, show BitVec.setWidth Config.rv32im.bits (Int64.toBitVec 0) = 0#32 from rfl,
        BitVec.add_zero]
    dsimp only
    change (@Instr.interp Host.exe.labels .rv32im ins s ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩
      _ _).All (fun ms' => Eventually (stepCT .rv32im .zkt Host.exe) post
        ⟨ms', tr ++ @Instr.leakEvents Host.exe.labels .rv32im .zkt ins
          ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩ s⟩)
    rw [hleak]
    have hpres := load_all_preserves_regs hstep
    refine effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ?_) _ (instr_interp_all_and hstep hpres)
    rcases ms' with ⟨d', pc'⟩; dsimp only at hpc hregs h1 ⊢; subst hpc
    exact hcont d' h1 ⟨rfl, by rw [hregs .sp hnsp.symm, hsp], by rw [hregs .ra hnra.symm, hra],
      fun v hv => by rw [hregs .t3 hnt3.symm, ht3 v hv]⟩
  | swSp off hnra _ =>
    rename_i rs
    let ins : Instr := ⟨.SW rs { base := .sp, offset := .int64 off }⟩
    let ps' : PubState := ⟨pk + 1, psp, pt3, pra, pras, prets, pha, false⟩
    let Δ : Kraken.RISCV.CT.LeakTrace 32 :=
      [.execPc (Host.addrOf pk), .store (psp + off.toBitVec.setWidth 32) .W32]
    have hpub : pubStepSilent ⟨pk, psp, pt3, pra, pras, prets, pha, false⟩ = some (ps', Δ) := by
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd]
      dsimp only [Reg.sp]; rw [reg_beq_false_of_ne hnra]; rfl
    refine ⟨ps', Δ, hpub, rfl, rfl, rfl, rfl, rfl, ht3b, ?_⟩
    intro tr post hcont
    apply stepCT_at_instr .rv32im .zkt hd
    rw [Host.step1_iff_interp .rv32im hd (host_size_pos_of_instr hd)] at hstep
    have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ins
        ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩ s = Δ := by
      dsimp only [ins, Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
        ConstExpr.interp!, Δ]
      rw [hsp]
    dsimp only
    change (@Instr.interp Host.exe.labels .rv32im ins s ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩
      _ _).All (fun ms' => Eventually (stepCT .rv32im .zkt Host.exe) post
        ⟨ms', tr ++ @Instr.leakEvents Host.exe.labels .rv32im .zkt ins
          ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩ s⟩)
    rw [hleak]
    have hpres := store_all_preserves_regs hstep
    refine effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ?_) _ (instr_interp_all_and hstep hpres)
    rcases ms' with ⟨d', pc'⟩; dsimp only at hpc hregs h1 ⊢; subst hpc
    exact hcont d' h1 ⟨rfl, by rw [hregs, hsp], by rw [hregs, hra],
      fun v hv => by rw [hregs, ht3 v hv]⟩
  | swT3 hnra =>
    rename_i rs
    let ins : Instr := ⟨.SW rs { base := .t3, offset := .int64 0 }⟩
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (ht3b rfl)
    subst hv0
    let ps' : PubState := ⟨pk + 1, psp, some v0, pra, pras, prets, pha, false⟩
    let Δ : Kraken.RISCV.CT.LeakTrace 32 := [.execPc (Host.addrOf pk), .store v0 .W32]
    have hpub : pubStepSilent ⟨pk, psp, some v0, pra, pras, prets, pha, false⟩ =
        some (ps', Δ) := by
      unfold pubStepSilent; dsimp only [Bool.false_eq_true, ↓reduceIte]; rw [hd]
      have h0eq : ((0 : Int64) == 0) = true := rfl
      dsimp only [Reg.t3, Option.map]
      simp only [h0eq, Bool.false_eq_true, ↓reduceIte, reg_beq_false_of_ne hnra]
      rfl
    refine ⟨ps', Δ, hpub, rfl, rfl, rfl, rfl, rfl, ht3b, ?_⟩
    intro tr post hcont
    apply stepCT_at_instr .rv32im .zkt hd
    rw [Host.step1_iff_interp .rv32im hd (host_size_pos_of_instr hd)] at hstep
    have hleak : @Instr.leakEvents Host.exe.labels .rv32im .zkt ins
        ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩ s = Δ := by
      dsimp only [ins, Instr.leakEvents, Operation.leakEvents, Operation.ctClass, MemExpr.eval,
        ConstExpr.interp!, Δ]
      rw [ht3 v0 rfl, show BitVec.setWidth Config.rv32im.bits (Int64.toBitVec 0) = 0#32 from rfl,
        BitVec.add_zero]
    dsimp only
    change (@Instr.interp Host.exe.labels .rv32im ins s ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩
      _ _).All (fun ms' => Eventually (stepCT .rv32im .zkt Host.exe) post
        ⟨ms', tr ++ @Instr.leakEvents Host.exe.labels .rv32im .zkt ins
          ⟨Host.addrOf pk, Host.addrOf (pk + 1)⟩ s⟩)
    rw [hleak]
    have hpres := store_all_preserves_regs hstep
    refine effects_all_mono (fun ms' ⟨h1, hpc, hregs⟩ => ?_) _ (instr_interp_all_and hstep hpres)
    rcases ms' with ⟨d', pc'⟩; dsimp only at hpc hregs h1 ⊢; subst hpc
    exact hcont d' h1 ⟨rfl, by rw [hregs, hsp], by rw [hregs, hra],
      fun v hv => by rw [hregs, ht3 v hv]⟩

/-- Lockstep lifting of a `PubPlainSeq` sub-slice `subP` at offset `i0` inside a straight-line
`subHost pFull k0` derivation, emitting `PubSteps` and preserving the remaining `subHost`
derivation for the tail `[i0 + subP.length, pFull.length)`. -/
theorem stepCT_lockstep_subHost_pubPlainSeq [hHost : Host]
    {pFull : Program} {k0 : Nat} (hk0 : WP.IsInfixAt pFull (@Host.prog hHost) k0)
    (hnoLbl : Kraken.Program.labels pFull = [])
    (husedFull : Program.usedLabels pFull = [])
    {subP : Program} {b₁ b₂ : Bool} (hsub : PubPlainSeq subP b₁ b₂) :
    ∀ {i0 : Nat} {Q : MachineData 32 → Prop} {s : MachineData 32}
      {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32},
      WP.IsInfixAt subP pFull i0 →
      ps.k = k0 + i0 →
      PubStateAgrees ps s →
      (b₁ = true → ps.t3.isSome = true) →
      Eventually (step1 .rv32im (@Host.exe (@subHost hHost pFull k0 hk0 hnoLbl)))
        (fun st => (st.pc = @Host.addrOf hHost (k0 + pFull.length) ∧ Q st.data) ∨ False)
        ⟨s, @Host.addrOf hHost (k0 + i0)⟩ →
      Eventually (stepCT .rv32im .zkt (@Host.exe hHost))
        (fun st => st.ms.pc = @Host.addrOf hHost (k0 + i0 + subP.length) ∧
          Eventually (step1 .rv32im (@Host.exe (@subHost hHost pFull k0 hk0 hnoLbl)))
            (fun st' => (st'.pc = @Host.addrOf hHost (k0 + pFull.length) ∧ Q st'.data) ∨ False)
            st.ms ∧
          ∃ ps' Δ,
            PubStateAgrees ps' st.ms.data ∧
            ps'.k = k0 + i0 + subP.length ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
            ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
            (b₂ = true → ps'.t3.isSome = true) ∧
            PubSteps ps [] Δ ps' ∧
            st.leak = tr ++ Δ)
        ⟨⟨s, @Host.addrOf hHost (k0 + i0)⟩, tr⟩ := by
  induction hsub with
  | nil b =>
    intro i0 Q s ps tr _ hk hag ht3b hev
    exact .done _ ⟨rfl, hev, ps, [], hag, hk, rfl, rfl, rfl, rfl, ht3b, .refl ps, by simp⟩
  | @cons d ds b₁ b₂ b₃ hdStep hds ih =>
    intro i0 Q s ps tr hinf hk hag ht3b hev
    obtain ⟨hdSub, hdsSub⟩ := hinf.cons
    obtain ⟨ins, rfl⟩ := pubPlainStep_is_instr hdStep
    have hi0 : i0 < pFull.length := (List.getElem?_eq_some_iff.mp hdSub).1
    have husedIns : ins.op.usedLabels = [] := by
      have hmem : Kraken.Directive.instr ins ∈ pFull := List.mem_of_getElem? hdSub
      cases h : ins.op.usedLabels with
      | nil => rfl
      | cons l ls =>
        have hlin : l ∈ Program.usedLabels pFull :=
          List.mem_flatMap.mpr
            ⟨.instr ins, hmem, by simp [Directive.usedLabels, Instr.usedLabels, h]⟩
        rw [husedFull] at hlin
        cases hlin
    have hdHost : (@Host.prog hHost)[k0 + i0]? = some (.instr ins) := by
      have h := (WP.isInfixAt_iff_getElem?.mp hk0) i0 hi0
      rw [List.getElem?_eq_getElem hi0] at hdSub
      injection hdSub with heq
      rwa [heq] at h
    have hstep1 := @subHost_inv_step1 hHost pFull k0 hk0 hnoLbl i0 ins hi0 hdSub husedIns Q s hev
    obtain ⟨ps₁, Δ₁, hpub₁, hk₁, hsp₁, hra₁, hras₁, hret₁, ht3₁, hct₁⟩ :=
      @pubPlainStep_exec hHost _ b₁ b₂ hdStep (k0 + i0) hdHost s ps hk hag ht3b _ hstep1
    apply hct₁
    intro s₁ hev₁ hag₁
    have hrec := ih (i0 := i0 + 1) (Q := Q) (s := s₁) (ps := ps₁) (tr := tr ++ Δ₁)
      hdsSub (by omega) hag₁ ht3₁ (by simpa [Nat.add_assoc] using hev₁)
    refine eventually_weaken _ _ _ _ ?_ hrec
    rintro st ⟨hpc', hev', ps₂, Δ₂, hag₂, hk₂, hsp₂, hra₂, hras₂, hret₂, ht3₂, hsteps₂, hleak₂⟩
    have hlen :
        k0 + (i0 + 1) + ds.length = k0 + i0 + (Kraken.Directive.instr ins :: ds).length := by
      simp; omega
    rw [hlen] at hpc' hk₂
    refine ⟨hpc', hev', ps₂, Δ₁ ++ Δ₂, hag₂, hk₂, hsp₂.trans hsp₁, hra₂.trans hra₁,
      hras₂.trans hras₁, hret₂.trans hret₁, ht3₂,
      PubSteps.silent hag.1 hpub₁ hsteps₂, by simpa [List.append_assoc] using hleak₂⟩

/-- **Master Straight-Line Lifting Theorem (`stepCT_of_wp_pubPlainSeq`):**
lifts ANY `[Host]`-polymorphic `Program.wp .rv32im p Q (fun _ _ => False) s` on a `PubPlainSeq p`
fragment directly into `Eventually (stepCT .rv32im .zkt Host.exe)` with `PubSteps` and exact
postcondition `Q st.ms.data`. -/
theorem stepCT_of_wp_pubPlainSeq [hHost : Host] {p : Program} {b₁ b₂ : Bool}
    (hp : PubPlainSeq p b₁ b₂) (hused : Program.usedLabels p = [])
    {k0 : Nat} {Q : MachineData 32 → Prop} {s : MachineData 32}
    {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk0 : WP.IsInfixAt p (@Host.prog hHost) k0)
    (hwp : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h p Q (fun _ _ => False) s)
    (hk : ps.k = k0) (hag : PubStateAgrees ps s)
    (ht3b : b₁ = true → ps.t3.isSome = true) :
    Eventually (stepCT .rv32im .zkt (@Host.exe hHost))
      (fun st => st.ms.pc = @Host.addrOf hHost (k0 + p.length) ∧
        Q st.ms.data ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + p.length ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          (b₂ = true → ps'.t3.isSome = true) ∧
          PubSteps ps [] Δ ps' ∧
          st.leak = tr ++ Δ)
      ⟨⟨s, @Host.addrOf hHost k0⟩, tr⟩ := by
  have hallInstr := pubPlainSeq_all_instr hp
  have hnoLbl := labels_nil_of_all_instr hallInstr
  have hsubInf : WP.IsInfixAt p p 0 := ⟨[], by simp⟩
  have hevSub0 := @hwp (@subHost hHost p k0 hk0 hnoLbl) 0 hsubInf
  have haddr0 : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) 0 = @Host.addrOf hHost k0 := by
    simpa using @subHost_addrOf hHost p k0 hk0 hnoLbl 0 (Nat.zero_le _)
  have haddrEnd : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) p.length =
      @Host.addrOf hHost (k0 + p.length) :=
    @subHost_addrOf hHost p k0 hk0 hnoLbl p.length (Nat.le_refl _)
  rw [haddr0, Nat.zero_add, haddrEnd] at hevSub0
  have hlock := @stepCT_lockstep_subHost_pubPlainSeq hHost p k0 hk0 hnoLbl hused p b₁ b₂ hp
    0 Q s ps tr hsubInf (by simpa using hk) hag ht3b (by simpa using hevSub0)
  refine eventually_weaken _ _ _ _ ?_ hlock
  rintro st ⟨hpc, hevEnd, ps', Δ, hag', hk', hsp', hra', hras', hret', ht3', hsteps', hleak'⟩
  simp only [Nat.add_zero] at hpc hk'
  have hq : Q st.ms.data :=
    @subHost_extract_post hHost p k0 hk0 hnoLbl hallInstr Q st.ms.data
      (by rcases st with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc hevEnd ⊢; subst hpc; exact hevEnd)
  exact ⟨hpc, hq, ps', Δ, hag', hk', hsp', hra', hras', hret', ht3', hsteps', hleak'⟩

/-! ## 5. `PubPlainSeq` Certificates for `Isel` & `CompileDefs` Builders -/

theorem pubPlainSeq_emitLi32 (rd : Reg) (v : BitVec 32) (b : Bool)
    (hsp : rd ≠ .sp) (hra : rd ≠ .ra) (ht3 : rd ≠ .t3) :
    PubPlainSeq (emitLi32 rd v) b b := by
  have hdec : (decide (rd ≠ .sp) && decide (rd ≠ .ra) && decide (rd ≠ .t3)) = true := by
    simp only [hsp, hra, ht3, ne_eq, not_false_eq_true, decide_true, Bool.and_self]
  unfold emitLi32
  split
  · exact .cons (.plainZkt (by exact hdec) b) (.nil b)
  · exact .cons (.plainZkt (by exact hdec) b) (.cons (.plainZkt (by exact hdec) b) (.nil b))

theorem pubPlainSeq_emitLi32_t3 (v : BitVec 32) (b : Bool) :
    PubPlainSeq (emitLi32 .t3 v) b true := by
  unfold emitLi32
  split
  · exact .cons (.addiT3X0 _ b) (.nil true)
  · exact .cons (.luiT3 _ b) (.cons (.addiT3T3 _) (.nil true))

theorem pubPlainSeq_emitLoadSlot (rd : Reg) (slotIdx : Nat) (b : Bool)
    (hsp : rd ≠ .sp) (hra : rd ≠ .ra) (ht3 : rd ≠ .t3) :
    ∃ b', PubPlainSeq (emitLoadSlot rd slotIdx) b b' := by
  unfold emitLoadSlot
  dsimp only
  split
  · exact ⟨b, .cons (.lwSp _ hsp hra ht3 b) (.nil b)⟩
  · exact ⟨true, (pubPlainSeq_emitLi32_t3 _ b).append
      (.cons .addT3SpT3 (.cons (.lwT3 hsp hra ht3) (.nil true)))⟩

theorem pubPlainSeq_emitStoreSlot (rs : Reg) (slotIdx : Nat) (b : Bool) (hra : rs ≠ .ra) :
    ∃ b', PubPlainSeq (emitStoreSlot rs slotIdx) b b' := by
  unfold emitStoreSlot
  dsimp only
  split
  · exact ⟨b, .cons (.swSp _ hra b) (.nil b)⟩
  · exact ⟨true, (pubPlainSeq_emitLi32_t3 _ b).append
      (.cons .addT3SpT3 (.cons (.swT3 hra) (.nil true)))⟩

theorem pubPlainSeq_emitLoadArg {rd : Reg} {t : Ty} {a : Arg K t} {slotOf : Nat → Nat}
    {ds : List Directive} (h : emitLoadArg rd t a slotOf = some ds)
    (hsp : rd ≠ .sp) (hra : rd ≠ .ra) (ht3 : rd ≠ .t3) (b : Bool) :
    ∃ b', PubPlainSeq ds b b' := by
  unfold emitLoadArg at h
  split at h
  · cases h
  · cases a with
    | var idx =>
      simp only [Option.some.injEq] at h; subst h
      exact pubPlainSeq_emitLoadSlot rd (slotOf idx) b hsp hra ht3
    | imm c =>
      cases hw : rv32ValToWord t c with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Option.map_some, Option.some.injEq] at h; subst h
        exact ⟨b, pubPlainSeq_emitLi32 rd w b hsp hra ht3⟩

theorem pubPlainSeq_emitMaskWidth (rd : Reg) (n : Nat) (b : Bool)
    (hsp : rd ≠ .sp) (hra : rd ≠ .ra) (ht3 : rd ≠ .t3) :
    PubPlainSeq (emitMaskWidth rd n) b b := by
  have hdec : (decide (rd ≠ .sp) && decide (rd ≠ .ra) && decide (rd ≠ .t3)) = true := by
    simp only [hsp, hra, ht3, ne_eq, not_false_eq_true, decide_true, Bool.and_self]
  unfold emitMaskWidth
  split
  · exact .cons (.plainZkt (by exact hdec) b) (.nil b)
  · exact .cons (.plainZkt (by exact hdec) b) (.cons (.plainZkt (by exact hdec) b) (.nil b))
  · exact .nil b

theorem pubPlainSeq_emitSextFrom (rd : Reg) (n : Nat) (b : Bool)
    (hsp : rd ≠ .sp) (hra : rd ≠ .ra) (ht3 : rd ≠ .t3) :
    PubPlainSeq (emitSextFrom rd n) b b := by
  have hdec : (decide (rd ≠ .sp) && decide (rd ≠ .ra) && decide (rd ≠ .t3)) = true := by
    simp only [hsp, hra, ht3, ne_eq, not_false_eq_true, decide_true, Bool.and_self]
  unfold emitSextFrom
  split
  · exact .cons (.plainZkt (by exact hdec) b) (.cons (.plainZkt (by exact hdec) b) (.nil b))
  · exact .cons (.plainZkt (by exact hdec) b) (.cons (.plainZkt (by exact hdec) b) (.nil b))
  · exact .nil b

theorem pubPlainSeq_emitMaskShiftAmt (n : Nat) (b : Bool) :
    PubPlainSeq (emitMaskShiftAmt n) b b := by
  unfold emitMaskShiftAmt
  split
  · exact .cons (.plainZkt (by decide) b) (.nil b)
  · exact .cons (.plainZkt (by decide) b) (.nil b)
  · exact .nil b

theorem pubPlainSeq_emitCmp (o : CmpOp) (n : Nat) (b : Bool) :
    PubPlainSeq (emitCmp o n) b b := by
  cases o <;> simp only [emitCmp]
  all_goals
    repeat (apply PubPlainSeq.append)
    all_goals first
      | exact pubPlainSeq_emitSextFrom _ _ _ (by decide) (by decide) (by decide)
      | exact .cons (.plainZkt (by decide) b) (.cons (.plainZkt (by decide) b) (.nil b))
      | exact .cons (.plainZkt (by decide) b) (.nil b)

private theorem pubPlainSeq_emitBinOp {t : Ty} {a bArg : Arg K t} {body : List Directive}
    {dstSlot : Nat} {slotOf : Nat → Nat} {ds : List Directive}
    (hbody : ∀ x, PubPlainSeq body x x)
    (h : emitBinOp t a bArg body dstSlot slotOf = some ds) (b0 : Bool) :
    ∃ b', PubPlainSeq ds b0 b' := by
  unfold emitBinOp at h
  cases h0 : emitLoadArg .t0 t a slotOf with
  | none => simp [h0] at h
  | some c0 =>
    cases h1 : emitLoadArg .t1 t bArg slotOf with
    | none => simp [h0, h1] at h
    | some c1 =>
      simp only [h0, h1, Option.some.injEq] at h; subst h
      obtain ⟨b1, hp0⟩ := pubPlainSeq_emitLoadArg h0 (by decide) (by decide) (by decide) b0
      obtain ⟨b2, hp1⟩ := pubPlainSeq_emitLoadArg h1 (by decide) (by decide) (by decide) b1
      obtain ⟨b3, hst⟩ := pubPlainSeq_emitStoreSlot .t0 dstSlot b2 (by decide)
      exact ⟨b3, ((hp0.append hp1).append (hbody b2)).append hst⟩

private theorem pubPlainSeq_emitUnOp {t : Ty} {a : Arg K t} {body : List Directive}
    {dstSlot : Nat} {slotOf : Nat → Nat} {ds : List Directive}
    (hbody : ∀ x, PubPlainSeq body x x)
    (h : emitUnOp t a body dstSlot slotOf = some ds) (b0 : Bool) :
    ∃ b', PubPlainSeq ds b0 b' := by
  unfold emitUnOp at h
  cases h0 : emitLoadArg .t0 t a slotOf with
  | none => simp [h0] at h
  | some c0 =>
    simp only [h0, Option.some.injEq] at h; subst h
    obtain ⟨b1, hp0⟩ := pubPlainSeq_emitLoadArg h0 (by decide) (by decide) (by decide) b0
    obtain ⟨b2, hst⟩ := pubPlainSeq_emitStoreSlot .t0 dstSlot b1 (by decide)
    exact ⟨b2, (hp0.append (hbody b1)).append hst⟩

private theorem ite_none_eq_some_ct {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c then x else none) = some y) : c = true ∧ x = some y := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

private theorem ite2_none_eq_some_ct {α : Type} {c1 c2 : Bool} {x y : Option α} {z : α}
    (h : (if c1 then x else if c2 then y else none) = some z) :
    (c1 = true ∧ x = some z) ∨ (c1 = false ∧ c2 = true ∧ y = some z) := by
  cases c1 with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, ite_none_eq_some_ct h⟩

/-- Every zero-leakage `emitOp` (all 18 non-`div`/`rem` opcodes in `rv32SupportedOp`) is a
`PubPlainSeq`. -/
theorem pubPlainSeq_emitOp_of_zeroLeak {sig rs : List Ty} {code : OpCode sig rs}
    {args : Tup (Arg K) sig} {dstSlots : List Nat} {slotOf : Nat → Nat} {ds : List Directive}
    (h : emitOp code args dstSlots slotOf = some ds)
    (hz : code.isZeroLeak .portable = true) (b0 : Bool) :
    ∃ b', PubPlainSeq ds b0 b' := by
  cases dstSlots with
  | nil => cases h
  | cons dstSlot rest =>
    cases rest with
    | cons _ _ => cases h
    | nil =>
      cases code with
      | copy t =>
        rcases args with ⟨a, ⟨⟩⟩
        exact pubPlainSeq_emitUnOp (fun x => .nil x) h b0
      | add t | sub t | mul t =>
        rcases args with ⟨_, _, ⟨⟩⟩
        cases t with
        | bits n =>
          obtain ⟨_, h⟩ := ite_none_eq_some_ct h
          exact pubPlainSeq_emitBinOp (fun x =>
            (PubPlainSeq.cons (.plainZkt (by decide) x) (.nil x)).append
              (pubPlainSeq_emitMaskWidth .t0 n x (by decide) (by decide) (by decide))) h b0
        | bool | float _ | pair _ _ => cases h
      | and t | or t | xor t =>
        rcases args with ⟨_, _, ⟨⟩⟩
        cases t with
        | bool =>
          exact pubPlainSeq_emitBinOp (fun x => .cons (.plainZkt (by decide) x) (.nil x)) h b0
        | bits _ =>
          obtain ⟨_, h⟩ := ite_none_eq_some_ct h
          exact pubPlainSeq_emitBinOp (fun x => .cons (.plainZkt (by decide) x) (.nil x)) h b0
        | float _ | pair _ _ => cases h
      | shl t | lshr t | ashr t =>
        rcases args with ⟨_, _, ⟨⟩⟩
        cases t with
        | bits n =>
          rcases ite2_none_eq_some_ct h with ⟨_, h⟩ | ⟨_, _, h⟩
          · apply pubPlainSeq_emitBinOp (fun x => ?_) h b0
            repeat apply PubPlainSeq.append
            all_goals first
              | exact pubPlainSeq_emitMaskWidth _ _ _ (by decide) (by decide) (by decide)
              | exact pubPlainSeq_emitSextFrom _ _ _ (by decide) (by decide) (by decide)
              | exact pubPlainSeq_emitMaskShiftAmt _ _
              | exact .cons (.plainZkt (by decide) x) (.nil x)
          · exact pubPlainSeq_emitBinOp (fun x => .cons (.plainZkt (by decide) x) (.nil x)) h b0
        | bool | float _ | pair _ _ => cases h
      | neg t =>
        rcases args with ⟨_, ⟨⟩⟩
        cases t with
        | bits n =>
          obtain ⟨_, h⟩ := ite_none_eq_some_ct h
          exact pubPlainSeq_emitUnOp (fun x =>
            (PubPlainSeq.cons (.plainZkt (by decide) x) (.nil x)).append
              (pubPlainSeq_emitMaskWidth .t0 n x (by decide) (by decide) (by decide))) h b0
        | bool | float _ | pair _ _ => cases h
      | not t =>
        rcases args with ⟨_, ⟨⟩⟩
        cases t with
        | bool =>
          exact pubPlainSeq_emitUnOp (fun x => .cons (.plainZkt (by decide) x) (.nil x)) h b0
        | bits n =>
          obtain ⟨_, h⟩ := ite_none_eq_some_ct h
          exact pubPlainSeq_emitUnOp (fun x =>
            (PubPlainSeq.cons (.plainZkt (by decide) x) (.nil x)).append
              (pubPlainSeq_emitMaskWidth .t0 n x (by decide) (by decide) (by decide))) h b0
        | float _ | pair _ _ => cases h
      | cmp o t _ _ =>
        rcases args with ⟨_, _, ⟨⟩⟩
        cases t with
        | bits n =>
          obtain ⟨_, h⟩ := ite_none_eq_some_ct h
          exact pubPlainSeq_emitBinOp (pubPlainSeq_emitCmp o n) h b0
        | bool | float _ | pair _ _ => cases h
      | select t =>
        rcases args with ⟨c, a, bArg, ⟨⟩⟩
        dsimp only [emitOp] at h
        cases h0 : emitLoadArg .t0 .bool c slotOf with
        | none => simp [h0] at h
        | some c0 =>
          cases h1 : emitLoadArg .t1 t a slotOf with
          | none => simp [h0, h1] at h
          | some c1 =>
            cases h2 : emitLoadArg .t2 t bArg slotOf with
            | none => simp [h0, h1, h2] at h
            | some c2 =>
              simp only [h0, h1, h2, Option.some.injEq] at h; subst h
              obtain ⟨b1, hp0⟩ := pubPlainSeq_emitLoadArg h0 (by decide) (by decide) (by decide) b0
              obtain ⟨b2, hp1⟩ := pubPlainSeq_emitLoadArg h1 (by decide) (by decide) (by decide) b1
              obtain ⟨b3, hp2⟩ := pubPlainSeq_emitLoadArg h2 (by decide) (by decide) (by decide) b2
              obtain ⟨b4, hst⟩ := pubPlainSeq_emitStoreSlot .t0 dstSlot b3 (by decide)
              have hsel : PubPlainSeq
                  [ .instr ⟨.SUB .t0 .x0 .t0⟩, .instr ⟨.XOR .t1 .t1 .t2⟩,
                    .instr ⟨.AND .t1 .t1 .t0⟩, .instr ⟨.XOR .t0 .t2 .t1⟩ ] b3 b3 :=
                .cons (.plainZkt (by decide) b3)
                  (.cons (.plainZkt (by decide) b3)
                    (.cons (.plainZkt (by decide) b3)
                      (.cons (.plainZkt (by decide) b3) (.nil b3))))
              exact ⟨b4, (((hp0.append hp1).append hp2).append hsel).append hst⟩
      | ofBool _ | zext _ _ =>
        rcases args with ⟨_, ⟨⟩⟩
        obtain ⟨_, h⟩ := ite_none_eq_some_ct h
        exact pubPlainSeq_emitUnOp (fun x => .nil x) h b0
      | sext m n =>
        rcases args with ⟨_, ⟨⟩⟩
        obtain ⟨_, h⟩ := ite_none_eq_some_ct h
        exact pubPlainSeq_emitUnOp (fun x =>
          (pubPlainSeq_emitSextFrom .t0 m x (by decide) (by decide) (by decide)).append
            (pubPlainSeq_emitMaskWidth .t0 n x (by decide) (by decide) (by decide))) h b0
      | trunc _ n =>
        rcases args with ⟨_, ⟨⟩⟩
        obtain ⟨_, h⟩ := ite_none_eq_some_ct h
        exact pubPlainSeq_emitUnOp (fun x =>
          pubPlainSeq_emitMaskWidth .t0 n x (by decide) (by decide) (by decide)) h b0
      | udiv _ | sdiv _ | urem _ | srem _ => cases hz
      | _ => cases h

theorem pubPlainSeq_emitStoreRegsToSlots :
    ∀ {regs : List Reg} {slot n : Nat} {ds : List Directive},
      emitStoreRegsToSlots regs slot n = some ds →
      (∀ r ∈ regs, r ≠ .ra) →
      ∀ b0, ∃ b', PubPlainSeq ds b0 b'
  | _, _, 0, ds, h, _, b0 => by
    simp only [emitStoreRegsToSlots, Option.some.injEq] at h; subst h
    exact ⟨b0, .nil b0⟩
  | [], _, _ + 1, _, h, _, _ => by cases h
  | r :: rs, slot, n + 1, ds, h, hra, b0 => by
    simp only [emitStoreRegsToSlots] at h
    cases hrest : emitStoreRegsToSlots rs (slot + 1) n with
    | none => simp [hrest] at h
    | some cRest =>
      simp only [hrest, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨b1, hst⟩ := pubPlainSeq_emitStoreSlot r slot b0 (hra r List.mem_cons_self)
      obtain ⟨b2, hrec⟩ := pubPlainSeq_emitStoreRegsToSlots hrest
        (fun r' hr' => hra r' (List.mem_cons_of_mem _ hr')) b1
      exact ⟨b2, hst.append hrec⟩

theorem pubPlainSeq_emitLoadArgsToRegs (slotOf : Nat → Nat) :
    ∀ {regs : List Reg} {ts : List Ty} {args : Tup (Arg K) ts} {ds : List Directive},
      emitLoadArgsToRegs slotOf regs args = some ds →
      (∀ r ∈ regs, r ≠ .sp ∧ r ≠ .ra ∧ r ≠ .t3) →
      ∀ b0, ∃ b', PubPlainSeq ds b0 b'
  | _, [], (), ds, h, _, b0 => by
    simp only [emitLoadArgsToRegs, Option.some.injEq] at h; subst h
    exact ⟨b0, .nil b0⟩
  | [], _ :: _, _, _, h, _, _ => by cases h
  | r :: rs, _ :: _, (a, as), ds, h, hok, b0 => by
    simp only [emitLoadArgsToRegs] at h
    cases hA : emitLoadArg r _ a slotOf with
    | none => simp [hA] at h
    | some cA =>
      cases hRest : emitLoadArgsToRegs slotOf rs as with
      | none => simp [hA, hRest] at h
      | some cRest =>
        simp only [hA, hRest, Option.some.injEq] at h; subst h
        have hr := hok r List.mem_cons_self
        obtain ⟨b1, hpA⟩ := pubPlainSeq_emitLoadArg hA hr.1 hr.2.1 hr.2.2 b0
        obtain ⟨b2, hpRest⟩ := pubPlainSeq_emitLoadArgsToRegs slotOf hRest
          (fun r' hr' => hok r' (List.mem_cons_of_mem _ hr')) b1
        exact ⟨b2, hpA.append hpRest⟩

theorem pubPlainSeq_emitArgsToTmp (slotOf : Nat → Nat) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {tmpSlot : Nat} {ds : List Directive},
      emitArgsToTmp slotOf args tmpSlot = some ds →
      ∀ b0, ∃ b', PubPlainSeq ds b0 b'
  | [], (), _, ds, h, b0 => by
    simp only [emitArgsToTmp, Option.some.injEq] at h; subst h
    exact ⟨b0, .nil b0⟩
  | _ :: _, (a, as), tmpSlot, ds, h, b0 => by
    simp only [emitArgsToTmp] at h
    cases hA : emitLoadArg .t0 _ a slotOf with
    | none => simp [hA] at h
    | some cA =>
      cases hRest : emitArgsToTmp slotOf as (tmpSlot + 1) with
      | none => simp [hA, hRest] at h
      | some cRest =>
        simp only [hA, hRest, Option.some.injEq] at h; subst h
        obtain ⟨b1, hpA⟩ := pubPlainSeq_emitLoadArg hA (by decide) (by decide) (by decide) b0
        obtain ⟨b2, hst⟩ := pubPlainSeq_emitStoreSlot .t0 tmpSlot b1 (by decide)
        obtain ⟨b3, hpRest⟩ := pubPlainSeq_emitArgsToTmp slotOf hRest b2
        exact ⟨b3, (hpA.append hst).append hpRest⟩

theorem pubPlainSeq_emitCopyFromTmp :
    ∀ (moves : List (Nat × Nat)) (tmpSlot : Nat) (b0 : Bool),
      ∃ b', PubPlainSeq (emitCopyFromTmp moves tmpSlot) b0 b'
  | [], _, b0 => ⟨b0, .nil b0⟩
  | (_, dst) :: rest, tmpSlot, b0 => by
    unfold emitCopyFromTmp
    obtain ⟨b1, hld⟩ := pubPlainSeq_emitLoadSlot .t0 tmpSlot b0 (by decide) (by decide) (by decide)
    obtain ⟨b2, hst⟩ := pubPlainSeq_emitStoreSlot .t0 dst b1 (by decide)
    obtain ⟨b3, hrest⟩ := pubPlainSeq_emitCopyFromTmp rest (tmpSlot + 1) b2
    exact ⟨b3, (hld.append hst).append hrest⟩

theorem pubPlainSeq_emitParallelArgMoves {ts : List Ty} {args : Tup (Arg K) ts}
    {slotOf : Nat → Nat} {dstBase tmpBase : Nat} {ds : List Directive}
    (h : emitParallelArgMoves args slotOf dstBase tmpBase = some ds) (b0 : Bool) :
    ∃ b', PubPlainSeq ds b0 b' := by
  unfold emitParallelArgMoves at h
  cases hp1 : emitArgsToTmp slotOf args tmpBase with
  | none => simp [hp1] at h
  | some c1 =>
    simp only [hp1, Option.map_some, Option.some.injEq] at h; subst h
    obtain ⟨b1, h1⟩ := pubPlainSeq_emitArgsToTmp slotOf hp1 b0
    obtain ⟨b2, h2⟩ := pubPlainSeq_emitCopyFromTmp (dstSlotPairs dstBase ts.length) tmpBase b1
    exact ⟨b2, h1.append h2⟩


/-- Simultaneous lockstep induction on `PubPlainSeq subP`: advances a `subHost subP` derivation
(`hevMid`, producing `P`) and an enclosing `subHost pFull` derivation (`hevFull`, continuing to `Q`)
together in one pass using `step1_and`. -/
private theorem stepCT_lockstep_pair_aux [hHost : Host]
    {pFull : Program} {k0 : Nat} (hk0 : WP.IsInfixAt pFull (@Host.prog hHost) k0)
    (hnoLbl : Kraken.Program.labels pFull = []) (husedFull : Program.usedLabels pFull = [])
    {pMid : Program} {kMid : Nat} (hkMid : WP.IsInfixAt pMid (@Host.prog hHost) kMid)
    (hnoLblMid : Kraken.Program.labels pMid = [])
    {subP : Program} {b₁ b₂ : Bool} (hsub : PubPlainSeq subP b₁ b₂) :
    ∀ {i0 j0 : Nat} {P Q : MachineData 32 → Prop} {s : MachineData 32}
      {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32},
      k0 + i0 = kMid + j0 →
      WP.IsInfixAt subP pFull i0 →
      WP.IsInfixAt subP pMid j0 →
      ps.k = k0 + i0 →
      PubStateAgrees ps s →
      (b₁ = true → ps.t3.isSome = true) →
      Eventually (step1 .rv32im (@Host.exe (@subHost hHost pMid kMid hkMid hnoLblMid)))
        (fun st => (st.pc = @Host.addrOf hHost (kMid + pMid.length) ∧ P st.data) ∨ False)
        ⟨s, @Host.addrOf hHost (kMid + j0)⟩ →
      Eventually (step1 .rv32im (@Host.exe (@subHost hHost pFull k0 hk0 hnoLbl)))
        (fun st => (st.pc = @Host.addrOf hHost (k0 + pFull.length) ∧ Q st.data) ∨ False)
        ⟨s, @Host.addrOf hHost (k0 + i0)⟩ →
      Eventually (stepCT .rv32im .zkt (@Host.exe hHost))
        (fun st => st.ms.pc = @Host.addrOf hHost (k0 + i0 + subP.length) ∧
          Eventually (step1 .rv32im (@Host.exe (@subHost hHost pMid kMid hkMid hnoLblMid)))
            (fun st' => (st'.pc = @Host.addrOf hHost (kMid + pMid.length) ∧ P st'.data) ∨ False)
            st.ms ∧
          Eventually (step1 .rv32im (@Host.exe (@subHost hHost pFull k0 hk0 hnoLbl)))
            (fun st' => (st'.pc = @Host.addrOf hHost (k0 + pFull.length) ∧ Q st'.data) ∨ False)
            st.ms ∧
          ∃ ps' Δ,
            PubStateAgrees ps' st.ms.data ∧
            ps'.k = k0 + i0 + subP.length ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
            ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
            (b₂ = true → ps'.t3.isSome = true) ∧
            PubSteps ps [] Δ ps' ∧
            st.leak = tr ++ Δ)
        ⟨⟨s, @Host.addrOf hHost (k0 + i0)⟩, tr⟩ := by
  induction hsub with
  | nil b =>
    intro i0 j0 P Q s ps tr hEq _ _ hk hag ht3b hevMid hevFull
    rw [← hEq] at hevMid
    exact .done _
      ⟨rfl, hevMid, hevFull, ps, [], hag, hk, rfl, rfl, rfl, rfl, ht3b, .refl ps, by simp⟩
  | @cons d ds b₁ b₂ b₃ hdStep hds ih =>
    intro i0 j0 P Q s ps tr hEq hinfF hinfM hk hag ht3b hevMid hevFull
    obtain ⟨hdF, hdsF⟩ := hinfF.cons
    obtain ⟨hdM, hdsM⟩ := hinfM.cons
    obtain ⟨ins, rfl⟩ := pubPlainStep_is_instr hdStep
    have hi0 : i0 < pFull.length := (List.getElem?_eq_some_iff.mp hdF).1
    have hj0 : j0 < pMid.length := (List.getElem?_eq_some_iff.mp hdM).1
    have husedIns : ins.op.usedLabels = [] := by
      have hmem : Kraken.Directive.instr ins ∈ pFull := List.mem_of_getElem? hdF
      cases h : ins.op.usedLabels with
      | nil => rfl
      | cons l ls =>
        have hlin : l ∈ Program.usedLabels pFull :=
          List.mem_flatMap.mpr
            ⟨.instr ins, hmem, by simp [Directive.usedLabels, Instr.usedLabels, h]⟩
        rw [husedFull] at hlin; cases hlin
    have hdHost : (@Host.prog hHost)[k0 + i0]? = some (.instr ins) := by
      have h := (WP.isInfixAt_iff_getElem?.mp hk0) i0 hi0
      rw [List.getElem?_eq_getElem hi0] at hdF
      injection hdF with heq
      rwa [heq] at h
    have hstepF := @subHost_inv_step1 hHost pFull k0 hk0 hnoLbl i0 ins hi0 hdF husedIns Q s hevFull
    have hstepM :=
      @subHost_inv_step1 hHost pMid kMid hkMid hnoLblMid j0 ins hj0 hdM husedIns P s hevMid
    rw [← hEq] at hstepM
    have hstepBoth := step1_and hstepM hstepF
    obtain ⟨ps₁, Δ₁, hpub₁, hk₁, hsp₁, hra₁, hras₁, hret₁, ht3₁, hct₁⟩ :=
      @pubPlainStep_exec hHost _ b₁ b₂ hdStep (k0 + i0) hdHost s ps hk hag ht3b _ hstepBoth
    apply hct₁
    intro s₁ ⟨hevM₁, hevF₁⟩ hag₁
    have hEq' : k0 + (i0 + 1) = kMid + (j0 + 1) := by omega
    have hrec := ih (i0 := i0 + 1) (j0 := j0 + 1) (P := P) (Q := Q) (s := s₁) (ps := ps₁)
      (tr := tr ++ Δ₁) hEq' hdsF hdsM (by omega) hag₁ ht3₁
      (by simpa [hEq', Nat.add_assoc] using hevM₁) (by simpa [Nat.add_assoc] using hevF₁)
    refine eventually_weaken _ _ _ _ ?_ hrec
    rintro st
      ⟨hpc', hevM', hevF', ps₂, Δ₂, hag₂, hk₂, hsp₂, hra₂, hras₂, hret₂, ht3₂, hsteps₂, hleak₂⟩
    have hlen :
        k0 + (i0 + 1) + ds.length = k0 + i0 + (Kraken.Directive.instr ins :: ds).length := by
      simp; omega
    rw [hlen] at hpc' hk₂
    refine ⟨hpc', hevM', hevF', ps₂, Δ₁ ++ Δ₂, hag₂, hk₂, hsp₂.trans hsp₁, hra₂.trans hra₁,
      hras₂.trans hras₁, hret₂.trans hret₁, ht3₂,
      PubSteps.silent hag.1 hpub₁ hsteps₂, by simpa [List.append_assoc] using hleak₂⟩

/-- Execute a `PubPlainSeq` sub-slice `subP` at offset `i0` in lockstep with BOTH a prefix
`Program.wp` (establishing `P` at `k0 + i0 + subP.length`) AND an outer `subHost` derivation
(continuing to `Q` at `k0 + pFull.length`). -/
theorem stepCT_lockstep_subHost_with_mid [hHost : Host]
    {pFull : Program} {k0 : Nat} (hk0 : WP.IsInfixAt pFull (@Host.prog hHost) k0)
    (hnoLbl : Kraken.Program.labels pFull = []) (husedFull : Program.usedLabels pFull = [])
    {subP : Program} {b₁ b₂ : Bool} (hsub : PubPlainSeq subP b₁ b₂)
    {i0 : Nat} {P Q : MachineData 32 → Prop} {s : MachineData 32}
    {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hinf : WP.IsInfixAt subP pFull i0)
    (hwpMid : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h subP P (fun _ _ => False) s)
    (hk : ps.k = k0 + i0) (hag : PubStateAgrees ps s) (ht3b : b₁ = true → ps.t3.isSome = true)
    (hev : Eventually (step1 .rv32im (@Host.exe (@subHost hHost pFull k0 hk0 hnoLbl)))
      (fun st => (st.pc = @Host.addrOf hHost (k0 + pFull.length) ∧ Q st.data) ∨ False)
      ⟨s, @Host.addrOf hHost (k0 + i0)⟩) :
    Eventually (stepCT .rv32im .zkt (@Host.exe hHost))
      (fun st => st.ms.pc = @Host.addrOf hHost (k0 + i0 + subP.length) ∧
        P st.ms.data ∧
        Eventually (step1 .rv32im (@Host.exe (@subHost hHost pFull k0 hk0 hnoLbl)))
          (fun st' => (st'.pc = @Host.addrOf hHost (k0 + pFull.length) ∧ Q st'.data) ∨ False)
          st.ms ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + i0 + subP.length ∧ ps'.sp = ps.sp ∧ ps'.raReg = ps.raReg ∧
          ps'.raStack = ps.raStack ∧ ps'.retIdxStack = ps.retIdxStack ∧
          (b₂ = true → ps'.t3.isSome = true) ∧
          PubSteps ps [] Δ ps' ∧
          st.leak = tr ++ Δ)
      ⟨⟨s, @Host.addrOf hHost (k0 + i0)⟩, tr⟩ := by
  have hallSub := pubPlainSeq_all_instr hsub
  have hnoLblSub := labels_nil_of_all_instr hallSub
  have hkMid : WP.IsInfixAt subP (@Host.prog hHost) (k0 + i0) := by
    rw [WP.isInfixAt_iff_getElem?] at hk0 hinf ⊢
    intro j hj
    have h2 := hinf j hj
    have hlt : i0 + j < pFull.length := (List.getElem?_eq_some_iff.mp h2).1
    have h1 := hk0 (i0 + j) hlt
    rw [List.getElem?_eq_getElem hlt] at h2
    injection h2 with h2'
    simpa [Nat.add_assoc, h2'] using h1
  have hsubInfM : WP.IsInfixAt subP subP 0 := ⟨[], by simp⟩
  have hevMid0 := @hwpMid (@subHost hHost subP (k0 + i0) hkMid hnoLblSub) 0 hsubInfM
  have haddr0M : @Host.addrOf (@subHost hHost subP (k0 + i0) hkMid hnoLblSub) 0 =
      @Host.addrOf hHost (k0 + i0) := by
    simpa using @subHost_addrOf hHost subP (k0 + i0) hkMid hnoLblSub 0 (Nat.zero_le _)
  have haddrEndM : @Host.addrOf (@subHost hHost subP (k0 + i0) hkMid hnoLblSub) subP.length =
      @Host.addrOf hHost (k0 + i0 + subP.length) :=
    @subHost_addrOf hHost subP (k0 + i0) hkMid hnoLblSub subP.length (Nat.le_refl _)
  rw [haddr0M, Nat.zero_add, haddrEndM] at hevMid0
  have hpair := @stepCT_lockstep_pair_aux hHost pFull k0 hk0 hnoLbl husedFull
    subP (k0 + i0) hkMid hnoLblSub subP b₁ b₂ hsub
    i0 0 P Q s ps tr (by simp) hinf hsubInfM hk hag ht3b (by simpa using hevMid0) hev
  refine eventually_weaken _ _ _ _ ?_ hpair
  rintro st ⟨hpc, hevM', hevF', ps', Δ, hag', hk', hsp', hra', hras', hret', ht3', hsteps', hleak'⟩
  have hp : P st.ms.data :=
    @subHost_extract_post hHost subP (k0 + i0) hkMid hnoLblSub hallSub P st.ms.data
      (by rcases st with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc hevM' ⊢; subst hpc; exact hevM')
  exact ⟨hpc, hp, hevF', ps', Δ, hag', hk', hsp', hra', hras', hret', ht3', hsteps', hleak'⟩

theorem all_instr_of_isStraightRv32im {p : Program} (h : IsStraightRv32im p) :
    ∀ d ∈ p, ∃ ins, d = .instr ins := by
  intro d hd
  have h1 := (h.1 d hd).1
  cases d with
  | instr ins => exact ⟨ins, rfl⟩
  | label l =>
    have hm : l ∈ Kraken.Program.labels p := List.mem_filterMap.mpr ⟨.label l, hd, rfl⟩
    rw [h.2.1] at hm; cases hm
  | byteArray _ | word _ _ => cases h1

/-! ## 6. Generic Single-Instruction & Sandwich WP→CT Lockstep Lifting Kit -/

theorem Host.stepCT_iff_interp_zkt [Host] {k : Nat} {i : Instr}
    (hd : Host.prog[k]? = some (.instr i))
    {s : MachineData 32} {tr : Kraken.RISCV.CT.LeakTrace 32}
    {Q : MachineStateCT 32 → Prop} :
    stepCT .rv32im .zkt Host.exe ⟨⟨s, Host.addrOf k⟩, tr⟩ Q ↔
      (@Instr.interp Host.exe.labels .rv32im i s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All
        (fun ms' => Q ⟨ms', tr ++ @Instr.leakEvents Host.exe.labels .rv32im .zkt i
          ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s⟩) := by
  letI : Kraken.WellFormedLayout Host.prog := Host.layout
  have hpos := host_size_pos_of_instr hd
  have hc : Host.exe.program[k]? = some { directive := .instr i, size := Host.layout.size k } := by
    rw [Host.exe_getElem?, hd]; rfl
  have hsucc := Host.exe.addrOf_succ hc
  unfold Host.exe at hsucc
  unfold stepCT step1 Executable.step stepCTDelta Host.addrOf Host.exe
  letI : Kraken.Labels := Host.prog.toExecutable.labels
  dsimp only
  have hz := Kraken.Program.directivesAtAddress_addrOf Host.prog hd hpos
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix .rv32im hz,
    Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix .rv32im .zkt hz]
  dsimp only [Directives.interp, Directive.interp, Directives.stepCTDelta]
  rw [← hsucc]

/-- Initialize an exact-length `subHost p k0` derivation from a `[Host]`-polymorphic
`Program.wp .rv32im p Q (fun _ _ => False) s`. -/
theorem subHost_init_ev [hHost : Host] {p : Program} {k0 : Nat}
    (hk0 : WP.IsInfixAt p (@Host.prog hHost) k0) (hnoLbl : Kraken.Program.labels p = [])
    {Q : MachineData 32 → Prop} {s : MachineData 32}
    (hwp : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h p Q (fun _ _ => False) s) :
    Eventually (step1 .rv32im (@Host.exe (@subHost hHost p k0 hk0 hnoLbl)))
      (fun st => (st.pc = @Host.addrOf hHost (k0 + p.length) ∧ Q st.data) ∨ False)
      ⟨s, @Host.addrOf hHost k0⟩ := by
  have hinf0 : WP.IsInfixAt p p 0 := ⟨[], by simp⟩
  have hev0 := @hwp (@subHost hHost p k0 hk0 hnoLbl) 0 hinf0
  have ha0 : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) 0 = @Host.addrOf hHost k0 := by
    simpa using @subHost_addrOf hHost p k0 hk0 hnoLbl 0 (Nat.zero_le _)
  have haE : @Host.addrOf (@subHost hHost p k0 hk0 hnoLbl) p.length =
      @Host.addrOf hHost (k0 + p.length) :=
    @subHost_addrOf hHost p k0 hk0 hnoLbl p.length (Nat.le_refl _)
  rwa [ha0, Nat.zero_add, haE] at hev0

/-- **Generic Single-Instruction Lockstep Lifting (`stepCT_lockstep_subHost_instr`):**
advances a `subHost pFull k0` functional `step1` derivation across instruction `pFull[i0]? =
some (.instr ⟨op⟩)` (`op.usedLabels = []`) simultaneously with `stepCT .rv32im .zkt Host.exe` and
an arbitrary `PubSteps ps srcEvs Δ ps'` step (either silent or source-event-consuming). -/
theorem stepCT_lockstep_subHost_instr [hHost : Host]
    {pFull : Program} {k0 i0 : Nat} (hk0 : WP.IsInfixAt pFull (@Host.prog hHost) k0)
    (hnoLbl : Kraken.Program.labels pFull = [])
    {op : Operation} (hpi : pFull[i0]? = some (.instr ⟨op⟩))
    (hused : op.usedLabels = [])
    {s : MachineData 32} {ps ps' : PubState}
    {srcEvs : LeanQbe.T.CT.LeakTrace} {Δ tr : Kraken.RISCV.CT.LeakTrace 32}
    {R Q : MachineData 32 → Prop}
    (hps'K : ps'.k = k0 + i0 + 1)
    (hpub : PubSteps ps srcEvs Δ ps')
    (hleak : @Instr.leakEvents (@Host.exe hHost).labels .rv32im .zkt ⟨op⟩
      ⟨@Host.addrOf hHost (k0 + i0), @Host.addrOf hHost (k0 + i0 + 1)⟩ s = Δ)
    (hpres : ∀ {P : MachineState 32 → Prop},
      (@Instr.interp (@Host.exe hHost).labels .rv32im ⟨op⟩ s
        ⟨@Host.addrOf hHost (k0 + i0), @Host.addrOf hHost (k0 + i0 + 1)⟩
        (fun s' => .done ⟨s', @Host.addrOf hHost (k0 + i0 + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All P →
      (@Instr.interp (@Host.exe hHost).labels .rv32im ⟨op⟩ s
        ⟨@Host.addrOf hHost (k0 + i0), @Host.addrOf hHost (k0 + i0 + 1)⟩
        (fun s' => .done ⟨s', @Host.addrOf hHost (k0 + i0 + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All
        (fun ms' => ms'.pc = @Host.addrOf hHost (k0 + i0 + 1) ∧ R ms'.data ∧
          PubStateAgrees ps' ms'.data))
    (hev : Eventually (step1 .rv32im (@Host.exe (@subHost hHost pFull k0 hk0 hnoLbl)))
      (fun st => (st.pc = @Host.addrOf hHost (k0 + pFull.length) ∧ Q st.data) ∨ False)
      ⟨s, @Host.addrOf hHost (k0 + i0)⟩) :
    Eventually (stepCT .rv32im .zkt (@Host.exe hHost))
      (fun st => st.ms.pc = @Host.addrOf hHost (k0 + i0 + 1) ∧
        R st.ms.data ∧
        Eventually (step1 .rv32im (@Host.exe (@subHost hHost pFull k0 hk0 hnoLbl)))
          (fun st' => (st'.pc = @Host.addrOf hHost (k0 + pFull.length) ∧ Q st'.data) ∨ False)
          st.ms ∧
        PubStateAgrees ps' st.ms.data ∧
        ps'.k = k0 + i0 + 1 ∧
        PubSteps ps srcEvs Δ ps' ∧
        st.leak = tr ++ Δ)
      ⟨⟨s, @Host.addrOf hHost (k0 + i0)⟩, tr⟩ := by
  have hi0 : i0 < pFull.length := (List.getElem?_eq_some_iff.mp hpi).1
  have hdHost : (@Host.prog hHost)[k0 + i0]? = some (.instr ⟨op⟩) := by
    have h := (WP.isInfixAt_iff_getElem?.mp hk0) i0 hi0
    rw [List.getElem?_eq_getElem hi0] at hpi
    injection hpi with heq
    rwa [heq] at h
  have hstep1 := @subHost_inv_step1 hHost pFull k0 hk0 hnoLbl i0 ⟨op⟩ hi0 hpi hused Q s hev
  have hctStep : stepCT .rv32im .zkt (@Host.exe hHost) ⟨⟨s, @Host.addrOf hHost (k0 + i0)⟩, tr⟩
      (fun st' =>
        Eventually (step1 .rv32im (@Host.exe (@subHost hHost pFull k0 hk0 hnoLbl)))
          (fun st => (st.pc = @Host.addrOf hHost (k0 + pFull.length) ∧ Q st.data) ∨ False)
          st'.ms ∧
        st'.ms.pc = @Host.addrOf hHost (k0 + i0 + 1) ∧
        R st'.ms.data ∧
        PubStateAgrees ps' st'.ms.data ∧
        st'.leak = tr ++ Δ) := by
    rw [Host.stepCT_iff_interp_zkt hdHost]
    rw [Host.step1_iff_interp .rv32im hdHost (host_size_pos_of_instr hdHost)] at hstep1
    rw [hleak]
    exact effects_all_mono
      (fun ms' ⟨h1, hpc, hr, hag'⟩ => ⟨h1, hpc, hr, hag', rfl⟩) _
      (instr_interp_all_and hstep1 (hpres hstep1))
  refine .step _ _ hctStep ?_
  rintro st' ⟨hev', hpc', hr', hag', hleak'⟩
  exact .done _ ⟨hpc', hr', hev', hag', hps'K, hpub, hleak'⟩

/-- **Generic Sandwich Straight-Line WP→CT Lifting (`stepCT_of_wp_sandwich`):**
lifts any `[Host]`-polymorphic `Program.wp` on `prog = cPre ++ cMid ++ cPost` where `cPre` and
`cPost` are `PubPlainSeq` fragments and `cMid` steps in lockstep with `subHost` establishing a
custom `PubRel ps ps'`, eliminating per-builder `subHost` initialization, infix arithmetic,
postcondition extraction, and trace-concatenation boilerplate. -/
theorem stepCT_of_wp_sandwich [hHost : Host]
    {prog cPre cMid cPost : Program} {bPre bPost : Bool} {k0 : Nat}
    {P Q : MachineData 32 → Prop} {PubRel : PubState → PubState → Prop}
    {srcEvs : LeanQbe.T.CT.LeakTrace}
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hpEq : prog = cPre ++ cMid ++ cPost)
    (hstraight : IsStraightRv32im prog)
    (hprePlain : PubPlainSeq cPre false bPre)
    (hpostPlain : PubPlainSeq cPost false bPost)
    (hk0 : WP.IsInfixAt prog (@Host.prog hHost) k0)
    (hwpFull : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h prog Q (fun _ _ => False) s)
    (hwpPre : ∀ [h : Kraken.RISCV.Host], @Program.wp .rv32im h cPre P (fun _ _ => False) s)
    (hk : ps.k = k0) (hag : PubStateAgrees ps s)
    (hmid : ∀ (s₁ : MachineData 32) (ps₁ : PubState) (tr₁ : Kraken.RISCV.CT.LeakTrace 32),
      P s₁ →
      ps₁.k = k0 + cPre.length →
      PubStateAgrees ps₁ s₁ →
      ps₁.sp = ps.sp → ps₁.raReg = ps.raReg →
      ps₁.raStack = ps.raStack → ps₁.retIdxStack = ps.retIdxStack →
      (bPre = true → ps₁.t3.isSome = true) →
      Eventually (step1 .rv32im (@Host.exe (@subHost hHost prog k0 hk0 hstraight.2.1)))
        (fun st => (st.pc = @Host.addrOf hHost (k0 + prog.length) ∧ Q st.data) ∨ False)
        ⟨s₁, @Host.addrOf hHost (k0 + cPre.length)⟩ →
      Eventually (stepCT .rv32im .zkt (@Host.exe hHost))
        (fun st => st.ms.pc = @Host.addrOf hHost (k0 + cPre.length + cMid.length) ∧
          Eventually (step1 .rv32im (@Host.exe (@subHost hHost prog k0 hk0 hstraight.2.1)))
            (fun st' => (st'.pc = @Host.addrOf hHost (k0 + prog.length) ∧ Q st'.data) ∨ False)
            st.ms ∧
          ∃ ps₂ Δ₂,
            PubStateAgrees ps₂ st.ms.data ∧
            ps₂.k = k0 + cPre.length + cMid.length ∧
            PubRel ps ps₂ ∧
            PubSteps ps₁ srcEvs Δ₂ ps₂ ∧
            st.leak = tr₁ ++ Δ₂)
        ⟨⟨s₁, @Host.addrOf hHost (k0 + cPre.length)⟩, tr₁⟩)
    (hrelPost : ∀ {ps₂ ps₃ : PubState},
      PubRel ps ps₂ →
      ps₃.sp = ps₂.sp → ps₃.raReg = ps₂.raReg →
      ps₃.raStack = ps₂.raStack → ps₃.retIdxStack = ps₂.retIdxStack →
      PubRel ps ps₃) :
    Eventually (stepCT .rv32im .zkt (@Host.exe hHost))
      (fun st => st.ms.pc = @Host.addrOf hHost (k0 + prog.length) ∧
        Q st.ms.data ∧
        ∃ ps' Δ,
          PubStateAgrees ps' st.ms.data ∧
          ps'.k = k0 + prog.length ∧
          PubRel ps ps' ∧
          PubSteps ps srcEvs Δ ps' ∧
          st.leak = tr ++ Δ)
      ⟨⟨s, @Host.addrOf hHost k0⟩, tr⟩ := by
  have hallInstr := all_instr_of_isStraightRv32im hstraight
  have hevSub0 := subHost_init_ev hk0 hstraight.2.1 hwpFull
  have hpreInf : WP.IsInfixAt cPre prog 0 :=
    ⟨cMid ++ cPost, by simp [hpEq, List.append_assoc]⟩
  have hpostInf : WP.IsInfixAt cPost prog (cPre.length + cMid.length) := by
    refine ⟨[], ?_⟩
    rw [hpEq, List.drop_left' (by simp [List.length_append]), List.append_nil]
  have hlockPre := stepCT_lockstep_subHost_with_mid (tr := tr) hk0 hstraight.2.1 hstraight.2.2
    hprePlain (i0 := 0) hpreInf hwpPre (by simpa using hk) hag (fun h => by cases h)
    (by simpa using hevSub0)
  refine eventually_trans _ _ _ _ hlockPre ?_
  rintro ⟨⟨s₁, pc₁⟩, lk₁⟩ ⟨hpc₁, hp₁, hev₁, ps₁, Δ₁, hag₁, hk₁, hsp₁, hra₁, hras₁, hret₁,
    ht3₁, hsteps₁, hleak₁⟩
  dsimp only at hpc₁ hp₁ hev₁ hleak₁ ⊢
  simp only [Nat.add_zero] at hpc₁ hk₁
  subst hpc₁; subst hleak₁
  refine eventually_trans _ _ _ _
    (hmid s₁ ps₁ (tr ++ Δ₁) hp₁ hk₁ hag₁ hsp₁ hra₁ hras₁ hret₁ ht3₁ hev₁) ?_
  rintro ⟨⟨s₂, pc₂⟩, lk₂⟩ ⟨hpc₂, hev₂, ps₂, Δ₂, hag₂, hk₂, hrel₂, hsteps₂, hleak₂⟩
  dsimp only at hpc₂ hev₂ hleak₂ ⊢
  subst hpc₂; subst hleak₂
  have hidx₂ : k0 + cPre.length + cMid.length = k0 + (cPre.length + cMid.length) := by omega
  rw [hidx₂]
  have hlockPost := stepCT_lockstep_subHost_pubPlainSeq (tr := (tr ++ Δ₁) ++ Δ₂)
    hk0 hstraight.2.1 hstraight.2.2 hpostPlain (i0 := cPre.length + cMid.length) hpostInf
    (by omega) hag₂ (fun h => by cases h) (by rwa [hidx₂] at hev₂)
  refine eventually_weaken _ _ _ _ ?_ hlockPost
  rintro st₃ ⟨hpc₃, hev₃, ps₃, Δ₃, hag₃, hk₃, hsp₃, hra₃, hras₃, hret₃, _, hsteps₃, hleak₃⟩
  have hlenEq : k0 + (cPre.length + cMid.length) + cPost.length = k0 + prog.length := by
    rw [hpEq]; simp [List.length_append]; omega
  rw [hlenEq] at hpc₃ hk₃
  have hq : Q st₃.ms.data :=
    @subHost_extract_post hHost prog k0 hk0 hstraight.2.1 hallInstr Q st₃.ms.data
      (by rcases st₃ with ⟨⟨d', pc'⟩, lk'⟩; dsimp only at hpc₃ hev₃ ⊢; subst hpc₃; exact hev₃)
  have hstepsAll : PubSteps ps srcEvs (Δ₁ ++ Δ₂ ++ Δ₃) ps₃ := by
    simpa [List.append_assoc] using (hsteps₁.trans hsteps₂).trans hsteps₃
  exact ⟨hpc₃, hq, ps₃, Δ₁ ++ Δ₂ ++ Δ₃, hag₃, hk₃,
    hrelPost hrel₂ hsp₃ hra₃ hras₃ hret₃, hstepsAll,
    by simpa [List.append_assoc] using hleak₃⟩

end

end LeanQbe.T.Rv32

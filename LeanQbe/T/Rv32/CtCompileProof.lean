/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.CtCompileBase
public import LeanQbe.T.Rv32.ByteSemBridge
public import LeanQbe.T.CT.SmoothCT
public import LeanQbe.T.Rv32.Examples.CtMemEqual32Spec
public import LeanQbe.T.Rv32.Examples.CtMemEqual32Bytes
public import LeanQbe.T.Rv32.Examples.SumArray32Spec
public import LeanQbe.T.Rv32.Examples.CompiledBytes

/-!
# RV32IM End-to-End Byte-Level Constant-Time Compiler Soundness (`LeanQbe.T.Rv32.CtCompileProof`)

Composes directive-level RV32IM constant-time compiler soundness (`LeanQbe.T.Rv32.CtCompileBase`)
with the position-independent RV32IM assembler (`LeanQbe.T.Rv32.Assemble`) and Harvard byte-level
`Zkt` constant-time omnisemantics (`Kraken.RISCV.CTByteSem`):

1. **Deterministic Public Leakage Transformer (`hostTraceToByte`, `pubRunTrace`,
   `rv32ByteLeakTransform`)**: pure function of `(prog, fnName, baseAddr, sp0, ra, srcLeak)` with
   zero secret dependence.
2. **Host-to-ByteSem CT Bridge (`stepCT_implies_byteStepCT`, `host_to_byteSemCT_of_assemble`)**:
   lifts directive-level `stepCT .rv32im .zkt` executions to host-free `byteStepCT .rv32im .zkt`.
3. **General Leakage-Transformation Compiler Theorem (`compileRv32_byteSemCT_sound_framed`,
   `compileRv32_admitsLeakTransformRel`)**: `ct.pdf` Definition 6.2 (`AdmitsLeakTransformRel`)
   mapping `Func.wpCt .portable WpEnvG.empty` to `Eventually (byteStepCT .rv32im .zkt img baseAddr)`
   with disjoint separation-logic frame `R` and unified-RAM frame `codeMem`.
4. **SmoothCT Preservation (`compileRv32_preserves_isSmoothCT`,
   `compileRv32_smoothCT_noninterference_operational_total`)**: lifts `Func.IsSmoothCT` directly to
   `Kraken.RISCV.CT.ByteIsConstantTimeAt .rv32im .zkt` and total operational two-run
   noninterference.
5. **Verified Machine-Code Instantiations (`ctMemEqual32_byteIsConstantTimeAt`,
   `addMul32_byteIsConstantTimeAt`, `sumArray32_byteIsConstantTimeAt`)**: end-to-end functional
   correctness + `ByteIsConstantTimeAt .rv32im .zkt` on concrete assembled byte images.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.CT
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

/-! ## 1. Deterministic Public Leakage Transformer (`pubRunTrace`, `rv32ByteLeakTransform`) -/

/-- Map directive-level `.execPc pc` fetch markers to byte-level 4-byte `.fetch pc32 4` events,
preserving all operand, memory, branch, and indirect-jump leakage events verbatim. -/
def hostEventToByte (e : Kraken.RISCV.CT.LeakEvent 32) : Kraken.RISCV.CT.LeakEvent 32 :=
  match e with
  | .execPc pc => .fetch (pc.toBitVec.setWidth 32) 4
  | other      => other

/-- Map a directive-level `LeakTrace 32` to its corresponding byte-level `LeakTrace 32`. -/
def hostTraceToByte (tr : Kraken.RISCV.CT.LeakTrace 32) : Kraken.RISCV.CT.LeakTrace 32 :=
  tr.map hostEventToByte

theorem hostTraceToByte_nil : hostTraceToByte [] = [] := rfl

theorem hostTraceToByte_append (a b : Kraken.RISCV.CT.LeakTrace 32) :
    hostTraceToByte (a ++ b) = hostTraceToByte a ++ hostTraceToByte b := by
  simp [hostTraceToByte]

/-- `Operation.leakEvents` never emits `.execPc`, so `hostTraceToByte` is the identity on it. -/
theorem hostTraceToByte_operation_leakEvents [Kraken.Labels] (prof : CtProfile)
    (op : Operation) (p : Std.Rco Int64) (s : MachineData 32) :
    hostTraceToByte (op.leakEvents .rv32im prof p s) = op.leakEvents .rv32im prof p s := by
  unfold hostTraceToByte Operation.leakEvents
  cases op.ctClass with
  | varShift _ _ => cases prof.varShiftDiel <;> rfl
  | mul _ _ _ => cases prof.mulDiel <;> rfl
  | div _ _ _ => cases prof.divDiel <;> rfl
  | baseAlu | memLoad _ _ | memStore _ _ | condBranch _ _ _
  | uncondJump | indirectJump _ _ | fence | fenceI | trap
  | atomic _ | sc _ | csr _ | mret | wfi | cflush => rfl

/-- Total functionalization of `PubRun` (`<= std3`), uniquely determined via `PubRun_det`. -/
noncomputable def pubRunTrace [Host] (ps₀ : PubState)
    (src : LeanQbe.T.CT.LeakTrace) : Kraken.RISCV.CT.LeakTrace 32 :=
  open Classical in
  if h : ∃ tgt, PubRun ps₀ src tgt then Classical.choose h else []

theorem pubRunTrace_eq [Host] {ps₀ : PubState} {src : LeanQbe.T.CT.LeakTrace}
    {tgt : Kraken.RISCV.CT.LeakTrace 32} (h : PubRun ps₀ src tgt) :
    pubRunTrace ps₀ src = tgt := by
  unfold pubRunTrace
  have hex : ∃ t, PubRun ps₀ src t := ⟨tgt, h⟩
  simp only [hex, ↓reduceDIte]
  exact PubRun_det (Classical.choose_spec hex) h

/-- Deterministic byte-level compiler leakage transformer `γ(prog, fnName, baseAddr, sp0, ra)`:
maps any source `LeanQbe.T.CT.LeakTrace` to the exact RISC-V `Zkt` byte-level `LeakTrace 32`
using strictly public layout and ABI parameters (zero secret dependence). -/
noncomputable def rv32ByteLeakTransform (p : Program) (fnName : String)
    (baseAddr sp0 ra : BitVec 32) (src : LeanQbe.T.CT.LeakTrace) :
    Kraken.RISCV.CT.LeakTrace 32 :=
  open Classical in
  if h : baseAddr.toNat + progByteSize p < 2 ^ 32 ∧ (Kraken.Program.labels p).Nodup then
    match findLabelIdx p fnName with
    | some kEntry =>
      let host := hostOfProg p baseAddr h.1 h.2
      hostTraceToByte (@pubRunTrace host (PubState.init kEntry sp0 ra) src)
    | none => []
  else []

theorem rv32ByteLeakTransform_eq_of_pubRun {p : Program} {fnName : String}
    {baseAddr sp0 ra : BitVec 32}
    (hsize : baseAddr.toNat + progByteSize p < 2 ^ 32)
    (hnodup : (Kraken.Program.labels p).Nodup)
    {kEntry : Nat} (hpk : p[kEntry]? = some (.label fnName))
    {src : LeanQbe.T.CT.LeakTrace} {htr : Kraken.RISCV.CT.LeakTrace 32}
    (hrun : @PubRun (hostOfProg p baseAddr hsize hnodup)
      (PubState.init kEntry sp0 ra) src htr) :
    rv32ByteLeakTransform p fnName baseAddr sp0 ra src = hostTraceToByte htr := by
  unfold rv32ByteLeakTransform
  rw [dite_eq_left_of_eq_true (eq_true ⟨hsize, hnodup⟩)]
  have hfind : findLabelIdx p fnName = some kEntry :=
    @findLabelIdx_of_getElem? (hostOfProg p baseAddr hsize hnodup) fnName kEntry hpk
  rw [hfind]
  dsimp only
  rw [@pubRunTrace_eq (hostOfProg p baseAddr hsize hnodup) _ _ _ hrun]

/-! ## 2. Simple-PIC Invariant & Host-to-ByteSem Constant-Time Bridge -/

/-- Constant expression is a literal integer offset `.int64 _`. -/
def isSimpleConst : ConstExpr → Bool
  | .int64 _ => true
  | _        => false

/-- Branch/jump target is either `.int64 _` or `.label _`. -/
def isSimpleTarget : ConstExpr → Bool
  | .int64 _ => true
  | .label _ => true
  | _        => false

/-- Every instruction emitted by `LeanQbe.T.Rv32` uses literal `.int64` immediates/offsets and
`.label` / `.int64` PC-relative branch/jump targets. -/
def isSimplePicOp : Operation → Bool
  | .LUI _ imm | .AUIPC _ imm => isSimpleConst imm
  | .JAL _ target => isSimpleTarget target
  | .JALR _ _ offset => isSimpleConst offset
  | .BEQ _ _ target | .BNE _ _ target | .BLT _ _ target | .BGE _ _ target
  | .BLTU _ _ target | .BGEU _ _ target => isSimpleTarget target
  | .LB _ src | .LH _ src | .LW _ src | .LD _ src
  | .LBU _ src | .LHU _ src | .LWU _ src => isSimpleConst src.offset
  | .SB _ dst | .SH _ dst | .SW _ dst | .SD _ dst => isSimpleConst dst.offset
  | .ADDI _ _ imm | .SLTI _ _ imm | .SLTIU _ _ imm | .XORI _ _ imm
  | .ORI _ _ imm | .ANDI _ _ imm | .ADDIW _ _ imm => isSimpleConst imm
  | _ => true

def isSimplePicDir : Directive → Bool
  | .label _ => true
  | .instr i => isSimplePicOp i.op
  | _        => false

def isSimplePicProg (p : Program) : Bool :=
  p.all isSimplePicDir

private theorem isSimplePicProg_append {a b : Program}
    (ha : isSimplePicProg a = true) (hb : isSimplePicProg b = true) :
    isSimplePicProg (a ++ b) = true := by
  simp only [isSimplePicProg, List.all_append, Bool.and_eq_true]
  exact ⟨ha, hb⟩

private theorem isSimplePicProg_emitLi32 (rd : Reg) (v : BitVec 32) :
    isSimplePicProg (emitLi32 rd v) = true := by
  unfold emitLi32; split <;> rfl

private theorem isSimplePicProg_emitAddSpImm (rd base : Reg) (off : Int) :
    isSimplePicProg (emitAddSpImm rd base off) = true := by
  unfold emitAddSpImm
  split
  · rfl
  · exact isSimplePicProg_append (isSimplePicProg_emitLi32 _ _) rfl

private theorem isSimplePicProg_emitLoadSlot (rd : Reg) (slotIdx : Nat) :
    isSimplePicProg (emitLoadSlot rd slotIdx) = true := by
  unfold emitLoadSlot; dsimp only
  split
  · rfl
  · exact isSimplePicProg_append (isSimplePicProg_emitLi32 _ _) rfl

private theorem isSimplePicProg_emitStoreSlot (rs : Reg) (slotIdx : Nat) :
    isSimplePicProg (emitStoreSlot rs slotIdx) = true := by
  unfold emitStoreSlot; dsimp only
  split
  · rfl
  · exact isSimplePicProg_append (isSimplePicProg_emitLi32 _ _) rfl

private theorem isSimplePicProg_emitLoadArg {rd : Reg} {t : Ty} {a : Arg K t}
    {slotOf : Nat → Nat} {ds : Program} (h : emitLoadArg rd t a slotOf = some ds) :
    isSimplePicProg ds = true := by
  unfold emitLoadArg at h
  split at h
  · cases h
  · cases a with
    | var idx =>
      simp only [Option.some.injEq] at h; subst h
      exact isSimplePicProg_emitLoadSlot rd (slotOf idx)
    | imm c =>
      cases hw : rv32ValToWord t c with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Option.map_some, Option.some.injEq] at h; subst h
        exact isSimplePicProg_emitLi32 rd w

private theorem isSimplePicProg_emitMaskWidth (rd : Reg) (n : Nat) :
    isSimplePicProg (emitMaskWidth rd n) = true := by
  unfold emitMaskWidth; split <;> rfl

private theorem isSimplePicProg_emitSextFrom (rd : Reg) (n : Nat) :
    isSimplePicProg (emitSextFrom rd n) = true := by
  unfold emitSextFrom; split <;> rfl

private theorem isSimplePicProg_emitMaskShiftAmt (n : Nat) :
    isSimplePicProg (emitMaskShiftAmt n) = true := by
  unfold emitMaskShiftAmt; split <;> rfl

private theorem isSimplePicProg_emitCmp (o : CmpOp) (n : Nat) :
    isSimplePicProg (emitCmp o n) = true := by
  cases o <;> simp only [emitCmp]
  all_goals
    repeat apply isSimplePicProg_append
    all_goals first
      | exact isSimplePicProg_emitSextFrom _ _
      | rfl

private theorem isSimplePicProg_emitBinOp {t : Ty} {a b : Arg K t} {body : Program}
    {dstSlot : Nat} {slotOf : Nat → Nat} {ds : Program}
    (hbody : isSimplePicProg body = true)
    (h : emitBinOp t a b body dstSlot slotOf = some ds) :
    isSimplePicProg ds = true := by
  unfold emitBinOp at h
  cases h0 : emitLoadArg .t0 t a slotOf with
  | none => simp [h0] at h
  | some c0 =>
    cases h1 : emitLoadArg .t1 t b slotOf with
    | none => simp [h0, h1] at h
    | some c1 =>
      simp only [h0, h1, Option.some.injEq] at h; subst h
      exact isSimplePicProg_append
        (isSimplePicProg_append
          (isSimplePicProg_append (isSimplePicProg_emitLoadArg h0) (isSimplePicProg_emitLoadArg h1))
          hbody)
        (isSimplePicProg_emitStoreSlot .t0 dstSlot)

private theorem isSimplePicProg_emitUnOp {t : Ty} {a : Arg K t} {body : Program}
    {dstSlot : Nat} {slotOf : Nat → Nat} {ds : Program}
    (hbody : isSimplePicProg body = true)
    (h : emitUnOp t a body dstSlot slotOf = some ds) :
    isSimplePicProg ds = true := by
  unfold emitUnOp at h
  cases h0 : emitLoadArg .t0 t a slotOf with
  | none => simp [h0] at h
  | some c0 =>
    simp only [h0, Option.some.injEq] at h; subst h
    exact isSimplePicProg_append
      (isSimplePicProg_append (isSimplePicProg_emitLoadArg h0) hbody)
      (isSimplePicProg_emitStoreSlot .t0 dstSlot)

private theorem isSimplePicProg_emitOp {sig rs : List Ty} {code : OpCode sig rs}
    {args : Tup (Arg K) sig} {dstSlots : List Nat} {slotOf : Nat → Nat} {ds : Program}
    (h : emitOp code args dstSlots slotOf = some ds) :
    isSimplePicProg ds = true := by
  cases dstSlots with
  | nil => cases h
  | cons dstSlot rest =>
    cases rest with
    | cons _ _ => cases h
    | nil =>
      cases code with
      | copy _ => rcases args with ⟨_, ⟨⟩⟩; exact isSimplePicProg_emitUnOp rfl h
      | add t | sub t | mul t | and t | or t | xor t | shl t | lshr t | ashr t =>
        rcases args with ⟨_, _, ⟨⟩⟩
        cases t with
        | bool => first | cases h | exact isSimplePicProg_emitBinOp rfl h
        | bits n =>
          match n with
          | 8 | 16 | 32 =>
            apply isSimplePicProg_emitBinOp ?_ h
            repeat apply isSimplePicProg_append
            all_goals first
              | exact isSimplePicProg_emitMaskWidth _ _
              | exact isSimplePicProg_emitSextFrom _ _
              | exact isSimplePicProg_emitMaskShiftAmt _
              | rfl
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | _ + 33 => cases h
        | float _ | pair _ _ => cases h
      | neg t | not t =>
        rcases args with ⟨_, ⟨⟩⟩
        cases t with
        | bool => first | cases h | exact isSimplePicProg_emitUnOp rfl h
        | bits n =>
          match n with
          | 8 | 16 | 32 =>
            apply isSimplePicProg_emitUnOp ?_ h
            repeat apply isSimplePicProg_append
            all_goals first
              | exact isSimplePicProg_emitMaskWidth _ _
              | rfl
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | _ + 33 => cases h
        | float _ | pair _ _ => cases h
      | cmp o t _ _ =>
        rcases args with ⟨_, _, ⟨⟩⟩
        cases t with
        | bits n =>
          match n with
          | 8 | 16 | 32 => exact isSimplePicProg_emitBinOp (isSimplePicProg_emitCmp o _) h
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
          | _ + 33 => cases h
        | bool | float _ | pair _ _ => cases h
      | select t =>
        rcases args with ⟨c, a, b, ⟨⟩⟩
        dsimp only [emitOp] at h
        cases h0 : emitLoadArg .t0 .bool c slotOf with
        | none => simp [h0] at h
        | some c0 =>
          cases h1 : emitLoadArg .t1 t a slotOf with
          | none => simp [h0, h1] at h
          | some c1 =>
            cases h2 : emitLoadArg .t2 t b slotOf with
            | none => simp [h0, h1, h2] at h
            | some c2 =>
              simp only [h0, h1, h2, Option.some.injEq] at h; subst h
              repeat apply isSimplePicProg_append
              · exact isSimplePicProg_emitLoadArg h0
              · exact isSimplePicProg_emitLoadArg h1
              · exact isSimplePicProg_emitLoadArg h2
              · rfl
              · exact isSimplePicProg_emitStoreSlot .t0 dstSlot
      | ofBool n =>
        rcases args with ⟨_, ⟨⟩⟩
        match n with
        | 8 | 16 | 32 => exact isSimplePicProg_emitUnOp rfl h
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
        | _ + 33 => cases h
      | zext _ _ =>
        rcases args with ⟨_, ⟨⟩⟩; dsimp only [emitOp] at h
        split at h
        · exact isSimplePicProg_emitUnOp rfl h
        · cases h
      | sext m n =>
        rcases args with ⟨_, ⟨⟩⟩; dsimp only [emitOp] at h
        split at h
        · exact isSimplePicProg_emitUnOp
            (isSimplePicProg_append
              (isSimplePicProg_emitSextFrom .t0 m) (isSimplePicProg_emitMaskWidth .t0 n)) h
        · cases h
      | trunc _ n =>
        rcases args with ⟨_, ⟨⟩⟩; dsimp only [emitOp] at h
        split at h
        · exact isSimplePicProg_emitUnOp (isSimplePicProg_emitMaskWidth .t0 n) h
        · cases h
      | udiv _ | urem _ =>
        rcases args with ⟨_, _, ⟨⟩⟩; dsimp only [emitOp] at h
        split at h
        · exact isSimplePicProg_emitBinOp rfl h
        · cases h
      | sdiv n | srem n =>
        rcases args with ⟨_, _, ⟨⟩⟩; dsimp only [emitOp] at h
        split at h
        · apply isSimplePicProg_emitBinOp ?_ h
          repeat apply isSimplePicProg_append
          all_goals first
            | exact isSimplePicProg_emitSextFrom _ _
            | exact isSimplePicProg_emitMaskWidth _ _
            | rfl
        · split at h
          · exact isSimplePicProg_emitBinOp rfl h
          · cases h
      | _ => cases h

private theorem isSimplePicProg_emitLoadHeap {t : Ty} {addrArg : Arg K i64} {dstSlot : Nat}
    {slotOf : Nat → Nat} {ds : Program} (h : emitLoadHeap t addrArg dstSlot slotOf = some ds) :
    isSimplePicProg ds = true := by
  have hmk : ∀ (cAddr body : Program),
      isSimplePicProg cAddr = true → isSimplePicProg body = true →
      isSimplePicProg (cAddr ++ body ++ emitStoreSlot .t0 dstSlot) = true :=
    fun _ _ hA hB => isSimplePicProg_append (isSimplePicProg_append hA hB)
      (isSimplePicProg_emitStoreSlot .t0 dstSlot)
  cases t with
  | bool =>
    dsimp only [emitLoadHeap] at h
    cases hA : emitLoadArg .t0 i64 addrArg slotOf with
    | none => simp [hA] at h
    | some cA =>
      simp only [hA, Option.map_some, Option.some.injEq] at h; subst h
      exact hmk cA _ (isSimplePicProg_emitLoadArg hA) rfl
  | bits n =>
    match n, h with
    | 8, h | 16, h | 32, h =>
      dsimp only [emitLoadHeap] at h
      cases hA : emitLoadArg .t0 i64 addrArg slotOf with
      | none => simp [hA] at h
      | some cA =>
        simp only [hA, Option.map_some, Option.some.injEq] at h; subst h
        exact hmk cA _ (isSimplePicProg_emitLoadArg hA) rfl
    | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 9, h | 10, h
    | 11, h | 12, h | 13, h | 14, h | 15, h | 17, h | 18, h | 19, h | 20, h
    | 21, h | 22, h | 23, h | 24, h | 25, h | 26, h | 27, h | 28, h | 29, h
    | 30, h | 31, h | _ + 33, h => cases h
  | float _ | pair _ _ => cases h

private theorem isSimplePicProg_emitStoreHeap {t : Ty} {v : Arg K t} {a : Arg K i64}
    {slotOf : Nat → Nat} {ds : Program} (h : emitStoreHeap t v a slotOf = some ds) :
    isSimplePicProg ds = true := by
  cases t with
  | bool | float _ | pair _ _ => cases h
  | bits n =>
    match n, v, h with
    | 32, v, h =>
      dsimp only [emitStoreHeap] at h
      cases hA : emitLoadArg .t0 i64 a slotOf with
      | none => simp [hA] at h
      | some cA =>
        cases hV : emitLoadArg .t1 (.bits 32) v slotOf with
        | none => simp [hA, hV] at h
        | some cV =>
          simp only [hA, hV, Option.some.injEq] at h; subst h
          exact isSimplePicProg_append
            (isSimplePicProg_append
              (isSimplePicProg_emitLoadArg hA) (isSimplePicProg_emitLoadArg hV))
            rfl
    | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h | 5, _, h | 6, _, h | 7, _, h
    | 8, _, h | 9, _, h | 10, _, h | 11, _, h | 12, _, h | 13, _, h | 14, _, h | 15, _, h
    | 16, _, h | 17, _, h | 18, _, h | 19, _, h | 20, _, h | 21, _, h | 22, _, h | 23, _, h
    | 24, _, h | 25, _, h | 26, _, h | 27, _, h | 28, _, h | 29, _, h | 30, _, h | 31, _, h
    | _ + 33, _, h => cases h

private theorem isSimplePicProg_emitStoreRegsToSlots :
    ∀ {regs : List Reg} {slot n : Nat} {ds : Program},
      emitStoreRegsToSlots regs slot n = some ds → isSimplePicProg ds = true
  | _, _, 0, _, h => by simp only [emitStoreRegsToSlots, Option.some.injEq] at h; subst h; rfl
  | [], _, _ + 1, _, h => by cases h
  | r :: rs, slot, n + 1, _, h => by
    simp only [emitStoreRegsToSlots] at h
    cases hR : emitStoreRegsToSlots rs (slot + 1) n with
    | none => simp [hR] at h
    | some cR =>
      simp only [hR, Option.map_some, Option.some.injEq] at h; subst h
      exact isSimplePicProg_append
        (isSimplePicProg_emitStoreSlot r slot) (isSimplePicProg_emitStoreRegsToSlots hR)

private theorem isSimplePicProg_emitLoadArgsToRegs {slotOf : Nat → Nat} :
    ∀ {regs : List Reg} {ts : List Ty} {args : Tup (Arg K) ts} {ds : Program},
      emitLoadArgsToRegs slotOf regs args = some ds → isSimplePicProg ds = true
  | _, [], (), _, h => by simp only [emitLoadArgsToRegs, Option.some.injEq] at h; subst h; rfl
  | [], _ :: _, _, _, h => by cases h
  | r :: rs, _ :: _, (a, as), _, h => by
    simp only [emitLoadArgsToRegs] at h
    cases hA : emitLoadArg r _ a slotOf with
    | none => simp [hA] at h
    | some cA =>
      cases hR : emitLoadArgsToRegs slotOf rs as with
      | none => simp [hA, hR] at h
      | some cR =>
        simp only [hA, hR, Option.some.injEq] at h; subst h
        exact isSimplePicProg_append
          (isSimplePicProg_emitLoadArg hA) (isSimplePicProg_emitLoadArgsToRegs hR)

private theorem isSimplePicProg_emitArgsToTmp {slotOf : Nat → Nat} :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {tmp : Nat} {ds : Program},
      emitArgsToTmp slotOf args tmp = some ds → isSimplePicProg ds = true
  | [], (), _, _, h => by simp only [emitArgsToTmp, Option.some.injEq] at h; subst h; rfl
  | _ :: _, (a, as), tmp, _, h => by
    simp only [emitArgsToTmp] at h
    cases hA : emitLoadArg .t0 _ a slotOf with
    | none => simp [hA] at h
    | some cA =>
      cases hR : emitArgsToTmp slotOf as (tmp + 1) with
      | none => simp [hA, hR] at h
      | some cR =>
        simp only [hA, hR, Option.some.injEq] at h; subst h
        exact isSimplePicProg_append
          (isSimplePicProg_append
            (isSimplePicProg_emitLoadArg hA) (isSimplePicProg_emitStoreSlot .t0 tmp))
          (isSimplePicProg_emitArgsToTmp hR)

private theorem isSimplePicProg_emitCopyFromTmp :
    ∀ (moves : List (Nat × Nat)) (tmp : Nat),
      isSimplePicProg (emitCopyFromTmp moves tmp) = true
  | [], _ => rfl
  | (_, dst) :: rest, tmp =>
    isSimplePicProg_append
      (isSimplePicProg_append
        (isSimplePicProg_emitLoadSlot .t0 tmp) (isSimplePicProg_emitStoreSlot .t0 dst))
      (isSimplePicProg_emitCopyFromTmp rest (tmp + 1))

private theorem isSimplePicProg_emitParallelArgMoves {ts : List Ty} {args : Tup (Arg K) ts}
    {slotOf : Nat → Nat} {dstBase tmpBase : Nat} {ds : Program}
    (h : emitParallelArgMoves args slotOf dstBase tmpBase = some ds) :
    isSimplePicProg ds = true := by
  unfold emitParallelArgMoves at h
  cases hp1 : emitArgsToTmp slotOf args tmpBase with
  | none => simp [hp1] at h
  | some c1 =>
    simp only [hp1, Option.map_some, Option.some.injEq] at h; subst h
    exact isSimplePicProg_append
      (isSimplePicProg_emitArgsToTmp hp1) (isSimplePicProg_emitCopyFromTmp _ _)

mutual
private theorem compileTFlat_isSimplePic {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs : List Ty} :
    ∀ (tf : TFlat rs) (nv : Nat) (lblStack : List (Label × Nat)) (nextLbl : Nat)
      {code : Program} {nl' : Nat},
      compileTFlat fnName tmpBase numSlots fb tf nv lblStack nextLbl = some (code, nl') →
      isSimplePicProg code = true
  | .let_ (ts := ts) op k, nv, lblStack, nextLbl, _, _, h => by
    simp only [compileTFlat] at h
    cases h1 : emitOp op.code op.args (rangeFrom nv ts.length) (slotOfDepth nv) with
    | none => simp [h1] at h
    | some c1 =>
      cases h2 : compileTFlat fnName tmpBase numSlots fb k (nv + ts.length) lblStack nextLbl with
      | none => simp [h1, h2] at h
      | some r2 =>
        rcases r2 with ⟨c2, nl'⟩
        simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact isSimplePicProg_append
          (isSimplePicProg_emitOp h1) (compileTFlat_isSimplePic k _ _ _ h2)
  | .load t a k, nv, lblStack, nextLbl, _, _, h => by
    simp only [compileTFlat] at h
    cases h1 : emitLoadHeap t a nv (slotOfDepth nv) with
    | none => simp [h1] at h
    | some c1 =>
      cases h2 : compileTFlat fnName tmpBase numSlots fb k (nv + 1) lblStack nextLbl with
      | none => simp [h1, h2] at h
      | some r2 =>
        rcases r2 with ⟨c2, nl'⟩
        simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact isSimplePicProg_append
          (isSimplePicProg_emitLoadHeap h1) (compileTFlat_isSimplePic k _ _ _ h2)
  | .store v a k, nv, lblStack, nextLbl, _, _, h => by
    simp only [compileTFlat] at h
    cases h1 : emitStoreHeap _ v a (slotOfDepth nv) with
    | none => simp [h1] at h
    | some c1 =>
      cases h2 : compileTFlat fnName tmpBase numSlots fb k nv lblStack nextLbl with
      | none => simp [h1, h2] at h
      | some r2 =>
        rcases r2 with ⟨c2, nl'⟩
        simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact isSimplePicProg_append
          (isSimplePicProg_emitStoreHeap h1) (compileTFlat_isSimplePic k _ _ _ h2)
  | .call _ bs args k _, nv, lblStack, nextLbl, _, _, h => by
    simp only [compileTFlat] at h
    cases hA : emitLoadArgsToRegs (slotOfDepth nv) argRegs args with
    | none => simp [hA] at h
    | some cA =>
      cases hR : emitStoreRegsToSlots retRegs nv bs.length with
      | none => simp [hA, hR] at h
      | some cR =>
        cases hK : compileTFlat fnName tmpBase numSlots fb k (nv + bs.length) lblStack nextLbl with
        | none => simp [hA, hR, hK] at h
        | some rK =>
          rcases rK with ⟨cK, nl'⟩
          simp only [hA, hR, hK, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          repeat apply isSimplePicProg_append
          · exact isSimplePicProg_emitLoadArgsToRegs hA
          · rfl
          · exact isSimplePicProg_emitStoreRegsToSlots hR
          · exact compileTFlat_isSimplePic k _ _ _ hK
  | .jnz c t e, nv, lblStack, nextLbl, _, _, h => by
    simp only [compileTFlat] at h
    cases hC : emitLoadArg .t0 .bool c (slotOfDepth nv) with
    | none => simp [hC] at h
    | some cC =>
      cases hE : compileTFlat fnName tmpBase numSlots fb e nv lblStack (nextLbl + 1) with
      | none => simp [hC, hE] at h
      | some rE =>
        rcases rE with ⟨cE, nl1⟩
        simp only [hC, hE] at h
        cases hT : compileTFlat fnName tmpBase numSlots fb t nv lblStack nl1 with
        | none => simp [hT] at h
        | some rT =>
          rcases rT with ⟨cT, nl2⟩
          simp only [hT, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          repeat apply isSimplePicProg_append
          · exact isSimplePicProg_emitLoadArg hC
          · rfl
          · exact compileTFlat_isSimplePic e _ _ _ hE
          · rfl
          · exact compileTFlat_isSimplePic t _ _ _ hT
  | .jump j args, nv, lblStack, _, _, _, h => by
    simp only [compileTFlat] at h
    cases hlg : listGet? lblStack j with
    | none => simp [hlg] at h
    | some entry =>
      rcases entry with ⟨_, dstBase⟩
      simp only [hlg] at h
      cases hm : emitParallelArgMoves args (slotOfDepth nv) dstBase tmpBase with
      | none => simp [hm] at h
      | some cM =>
        simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact isSimplePicProg_append (isSimplePicProg_emitParallelArgMoves hm) rfl
  | .ret vs, nv, _, _, _, _, h => by
    simp only [compileTFlat] at h
    cases hR : emitLoadArgsToRegs (slotOfDepth nv) retRegs vs with
    | none => simp [hR] at h
    | some cR =>
      simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      repeat apply isSimplePicProg_append
      · exact isSimplePicProg_emitLoadArgsToRegs hR
      · exact isSimplePicProg_emitLoadSlot .ra numSlots
      · exact isSimplePicProg_emitAddSpImm .sp .sp (fb : Int)
      · rfl
  | .group (sig := sig) bodies k, nv, lblStack, nextLbl, _, _, h => by
    simp only [compileTFlat] at h
    cases hK : compileTFlat fnName tmpBase numSlots fb k nv
        (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
        (nextLbl + sig.length) with
    | none => simp [hK] at h
    | some rK =>
      rcases rK with ⟨_, nl2⟩
      simp only [hK] at h
      cases hB : compileTBlocks fnName tmpBase numSlots fb bodies nv
          (pushTypes (allocBlockLabels fnName nv nextLbl sig.length) lblStack)
          (allocBlockLabels fnName nv nextLbl sig.length) nl2 with
      | none => simp [hB] at h
      | some rB =>
        rcases rB with ⟨_, nl3⟩
        simp only [hB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact isSimplePicProg_append
          (compileTFlat_isSimplePic k _ _ _ hK) (compileTBlocks_isSimplePic bodies _ _ _ _ hB)
  | .roAddr _ _, _, _, _, _, _, h
  | .callTable _ _ _ _ _, _, _, _, _, _, h
  | .exit _ _, _, _, _, _, _, h => by cases h
  | .hlt, _, _, _, _, _, h => by
    simp only [compileTFlat, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

private theorem compileTBlocks_isSimplePic {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat)
      (lblStack entries : List (Label × Nat)) (nextLbl : Nat) {code : Program} {nl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs nv lblStack entries nextLbl = some (code, nl') →
      isSimplePicProg code = true
  | [], .nil, _, _, [], _, _, _, h => by
    simp only [compileTBlocks, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl
  | [], .nil, _, _, _ :: _, _, _, _, h => by cases h
  | _ :: _, .cons _ _, _, _, [], _, _, _, h => by cases h
  | ts :: _, .cons b bs, nv, lblStack, (lbl, _) :: rest, nextLbl, _, _, h => by
    simp only [compileTBlocks] at h
    cases hB : compileTFlat fnName tmpBase numSlots fb b (nv + ts.length) lblStack nextLbl with
    | none => simp [hB] at h
    | some rB =>
      rcases rB with ⟨cB, nl1⟩
      simp only [hB] at h
      cases hBs : compileTBlocks fnName tmpBase numSlots fb bs nv lblStack rest nl1 with
      | none => simp [hBs] at h
      | some rBs =>
        simp only [hBs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        change isSimplePicProg ([.label lbl] ++ (cB ++ _)) = true
        exact isSimplePicProg_append rfl
          (isSimplePicProg_append
            (compileTFlat_isSimplePic b _ _ _ hB) (compileTBlocks_isSimplePic bs _ _ _ _ hBs))
end

theorem compileTFlatModule_isSimplePic :
    ∀ {fns : List TFlatFn} {prog : Program},
      compileTFlatModule fns = some prog → isSimplePicProg prog = true
  | [], _, h => by simp only [compileTFlatModule, Option.some.injEq] at h; subst h; rfl
  | f :: rest, _, h => by
    simp only [compileTFlatModule] at h
    cases hF : compileTFlatFn f with
    | none => simp [hF] at h
    | some cF =>
      cases hR : compileTFlatModule rest with
      | none => simp [hF, hR] at h
      | some cR =>
        simp only [hF, hR, Option.some.injEq] at h; subst h
        have hcF : isSimplePicProg cF = true := by
          unfold compileTFlatFn at hF; dsimp only at hF
          cases hSt : emitStoreRegsToSlots argRegs 0 f.as.length with
          | none => simp [hSt] at hF
          | some cSt =>
            cases hBd : compileTFlat f.name (fnVarSlots f) (fnNumSlots f) (fnFrameBytes f)
                f.body f.as.length [] 0 with
            | none => simp [hSt, hBd] at hF
            | some rBd =>
              simp only [hSt, hBd, Option.some.injEq] at hF; subst hF
              repeat apply isSimplePicProg_append
              · exact isSimplePicProg_emitAddSpImm .sp .sp _
              · exact isSimplePicProg_emitStoreSlot .ra _
              · exact isSimplePicProg_emitStoreRegsToSlots hSt
              · exact compileTFlat_isSimplePic f.body _ _ _ hBd
        change isSimplePicProg ([.label f.name] ++ cF ++ cR) = true
        exact isSimplePicProg_append
          (isSimplePicProg_append rfl hcF) (compileTFlatModule_isSimplePic hR)

private theorem operation_leakEvents_resolve_simple
    {Lhost L0 : Kraken.Labels} {span0 spanBase : Std.Rco Int64}
    (op : Operation) (hsim : isSimplePicOp op = true) (s : MachineData 32) :
    @Operation.leakEvents Lhost .rv32im .zkt op spanBase s =
      @Operation.leakEvents ⟨fun _ => none⟩ .rv32im .zkt (@resolveOp L0 span0 op) spanBase s := by
  cases op with
  | JALR _ _ off =>
    cases off with
    | int64 _ => rfl
    | _ => cases hsim
  | LB _ src | LH _ src | LW _ src | LD _ src | LBU _ src | LHU _ src | LWU _ src =>
    rcases src with ⟨_, off⟩
    cases off with
    | int64 _ => rfl
    | _ => cases hsim
  | SB _ dst | SH _ dst | SW _ dst | SD _ dst =>
    rcases dst with ⟨_, off⟩
    cases off with
    | int64 _ => rfl
    | _ => cases hsim
  | _ => rfl

private theorem evalBranchTarget_resolve_simple
    {Lhost L0 : Kraken.Labels} {base64 : Int64} {span0 spanBase : Std.Rco Int64}
    (hlo : spanBase.lower = base64 + span0.lower)
    {target : ConstExpr} (hsim : isSimpleTarget target = true)
    (hlbls : ∀ l ∈ target.usedLabels, @Kraken.label! Lhost l = base64 + @Kraken.label! L0 l) :
    @ConstExpr.evalBranchTarget Lhost target spanBase =
      @ConstExpr.evalBranchTarget ⟨fun _ => none⟩ (.int64 (@resolveBranchOffset L0 span0 target))
        spanBase := by
  cases target with
  | int64 imm =>
    unfold resolveBranchOffset
    dsimp only [ConstExpr.evalBranchTarget]
    apply Int64.toBitVec_inj.mp
    simp only [hlo, Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.sub_eq_add_neg]
    have hrearr :
        (base64.toBitVec + span0.lower.toBitVec) +
          ((span0.lower.toBitVec + imm.toBitVec) + -span0.lower.toBitVec) =
        ((base64.toBitVec + span0.lower.toBitVec) + imm.toBitVec) +
          (span0.lower.toBitVec + -span0.lower.toBitVec) := by ac_rfl
    rw [hrearr, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
  | label l =>
    have hl := hlbls l List.mem_cons_self
    unfold resolveBranchOffset
    dsimp only [ConstExpr.evalBranchTarget, ConstExpr.interp!]
    rw [hl, hlo]
    apply Int64.toBitVec_inj.mp
    simp only [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.sub_eq_add_neg]
    have hrearr :
        (base64.toBitVec + span0.lower.toBitVec) +
          ((@Kraken.label! L0 l).toBitVec + -span0.lower.toBitVec) =
        (base64.toBitVec + (@Kraken.label! L0 l).toBitVec) +
          (span0.lower.toBitVec + -span0.lower.toBitVec) := by ac_rfl
    rw [hrearr, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
  | _ => cases hsim

private theorem operation_interp_resolve_simple
    {Lhost L0 : Kraken.Labels} {base64 : Int64} {span0 spanBase : Std.Rco Int64}
    (hlo : spanBase.lower = base64 + span0.lower)
    (op : Operation) (hsim : isSimplePicOp op = true)
    (hlbls : ∀ l ∈ op.usedLabels, @Kraken.label! Lhost l = base64 + @Kraken.label! L0 l)
    (s : MachineData 32)
    (next : MachineData 32 → Effects 32) (jmp : Int64 → MachineData 32 → Effects 32) :
    @Operation.interp Lhost .rv32im op spanBase s next jmp =
      @Operation.interp ⟨fun _ => none⟩ .rv32im (@resolveOp L0 span0 op) spanBase s next jmp := by
  cases op with
  | LUI _ imm | AUIPC _ imm | JALR _ _ imm
  | ADDI _ _ imm | SLTI _ _ imm | SLTIU _ _ imm | XORI _ _ imm
  | ORI _ _ imm | ANDI _ _ imm | ADDIW _ _ imm =>
    cases imm with
    | int64 _ => rfl
    | _ => cases hsim
  | JAL _ tgt | BEQ _ _ tgt | BNE _ _ tgt | BLT _ _ tgt
  | BGE _ _ tgt | BLTU _ _ tgt | BGEU _ _ tgt =>
    have heq := evalBranchTarget_resolve_simple hlo hsim hlbls
    dsimp only [Operation.interp, resolveOp]
    rw [heq]
  | LB _ src | LH _ src | LW _ src | LD _ src | LBU _ src | LHU _ src | LWU _ src =>
    rcases src with ⟨_, off⟩
    cases off with
    | int64 _ => rfl
    | _ => cases hsim
  | SB _ dst | SH _ dst | SW _ dst | SD _ dst =>
    rcases dst with ⟨_, off⟩
    cases off with
    | int64 _ => rfl
    | _ => cases hsim
  | _ => rfl

private theorem hostOfProg_label!_eq_ct {p : Program} {baseAddr : BitVec 32}
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup} {l : String}
    (hl : l ∈ Kraken.Program.labels p) :
    @Kraken.label! (Kraken.Executable.labels (@Host.exe (hostOfProg p baseAddr hsize hnodup))) l =
      Int64.ofBitVec (baseAddr.zeroExtend 64) +
        @Kraken.label! (labelsOfTable (progLabelOffsets p)) l := by
  letI : Kraken.RISCV.Host := hostOfProg p baseAddr hsize hnodup
  rw [Kraken.Program.labels, List.mem_filterMap] at hl
  obtain ⟨d, hdMem, hdLbl⟩ := hl
  cases d with
  | label l' =>
    simp only [Option.some.injEq] at hdLbl; cases hdLbl
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hdMem
    have hpk : Host.prog[k]? = some (.label l) := by
      change p[k]? = some (.label l); rw [List.getElem?_eq_getElem hk, hget]
    have hhost := Host.label!_eq_addrOf hpk
    have hlook := lookupOffset_progLabelOffsets_of_getElem? hnodup hpk
    have hL0 : @Kraken.label! (labelsOfTable (progLabelOffsets p)) l =
        Int64.ofNat (progByteSize (p.take k)) := by
      apply Kraken.Labels.label!_of_label?
      change (lookupOffset (progLabelOffsets p) l).map Int64.ofNat = _
      rw [hlook]; rfl
    rw [hhost, hL0, hostOfProg_addrOf]
  | instr _ | byteArray _ | word _ _ => cases hdLbl

private theorem base_add_off_toUInt64_ct (baseAddr : BitVec 32) {off : Nat}
    (hlt : baseAddr.toNat + off < 2 ^ 32) :
    (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off).toUInt64.toNat =
      baseAddr.toNat + off := by
  change (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off).toBitVec.toNat = _
  rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofNat',
    BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hbase : baseAddr.toNat < 2 ^ 32 := baseAddr.isLt
  rw [Nat.mod_eq_of_lt (by omega : baseAddr.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : baseAddr.toNat + off < 2 ^ 64)]

private theorem nextPc_eq_addr_add4_ct (baseAddr : BitVec 32) {off : Nat}
    (hlt : baseAddr.toNat + (off + 4) < 2 ^ 32) :
    let pc := Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off
    Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
      Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat (off + 4) := by
  intro pc
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hpcNat : pc.toBitVec.toNat = baseAddr.toNat + off :=
    base_add_off_toUInt64_ct baseAddr (by omega)
  have hrhsNat : (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat (off + 4)).toBitVec.toNat =
      baseAddr.toNat + (off + 4) :=
    base_add_off_toUInt64_ct baseAddr hlt
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hpcNat, hrhsNat]
  rw [Nat.mod_eq_of_lt (by omega : baseAddr.toNat + off < 2 ^ 32),
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : baseAddr.toNat + off + 4 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : baseAddr.toNat + off + 4 < 2 ^ 64)]
  omega

private theorem base_add_off_eq_ofBitVec32_ct (baseAddr : BitVec 32) {off : Nat}
    (hlt : baseAddr.toNat + off < 2 ^ 32) :
    Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off =
      Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 off).zeroExtend 64) := by
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hlhs := base_add_off_toUInt64_ct baseAddr hlt
  have hrhs : (Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 off).zeroExtend 64)).toBitVec.toNat =
      (baseAddr + BitVec.ofNat 32 off).toNat := by
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (baseAddr + BitVec.ofNat 32 off).isLt (by decide))
  change (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off).toBitVec.toNat = _ at hlhs
  rw [hlhs, hrhs, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt hlt]

private theorem progByteSize_take_le_ct :
    ∀ (p : Program) (k : Nat), progByteSize (p.take k) ≤ progByteSize p
  | [], _ => by simp [progByteSize]
  | _ :: _, 0 => Nat.zero_le _
  | d :: ds, k + 1 => by
    simp only [List.take_succ_cons, progByteSize]
    exact Nat.add_le_add_left (progByteSize_take_le_ct ds k) _

private theorem ite_all_mono_ct {w : Nat} {c : Prop} [Decidable c]
    {a₁ a₂ b₁ b₂ : Effects w} {post : MachineState w → Prop}
    (h : (if c then a₁ else b₁).All post)
    (ha : c → a₁.All post → a₂.All post) (hb : ¬ c → b₁.All post → b₂.All post) :
    (if c then a₂ else b₂).All post := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; exact ha hc h
  · simp only [hc, ↓reduceIte] at h ⊢; exact hb hc h

private theorem operation_interp_all_mono_ct [Kraken.Labels] (op : Operation)
    (p : Std.Rco Int64) (s : MachineData 32)
    {next : MachineData 32 → Effects 32}
    {jmp₁ jmp₂ : Int64 → MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hjmp : ∀ a s', (jmp₁ a s').All post → (jmp₂ a s').All post)
    (h : (op.interp .rv32im p s next jmp₁).All post) :
    (op.interp .rv32im p s next jmp₂).All post := by
  cases op with
  | JAL _ _ => exact hjmp _ _ h
  | JALR _ _ _ =>
    dsimp only [Operation.interp] at h ⊢
    exact ite_all_mono_ct h (fun _ => id) (fun _ => hjmp _ _)
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    dsimp only [Operation.interp] at h ⊢
    exact ite_all_mono_ct h (fun _ => hjmp _ _) (fun _ => id)
  | _ => exact h

private theorem executable_stutter_ct {p : Program} {baseAddr : BitVec 32}
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup}
    (hcode : ∀ d ∈ p, (∃ ins, d = .instr ins) ∨ (∃ lbl, d = .label lbl))
    {st : MachineState 32}
    (hno : ∀ k ins, p[k]? = some (.instr ins) →
      st.pc ≠ @Host.addrOf (hostOfProg p baseAddr hsize hnodup) k) :
    Executable.step .rv32im (@Host.exe (hostOfProg p baseAddr hsize hnodup)) st .done =
        .done st ∧
      stepCTDelta .rv32im .zkt (@Host.exe (hostOfProg p baseAddr hsize hnodup)) st = [] := by
  letI h : Kraken.RISCV.Host := hostOfProg p baseAddr hsize hnodup
  letI : Kraken.Layout p := h.layout.toLayout
  have hall0 : Kraken.ZeroSizePrefix ((@Host.exe h).directivesAtAddress st.pc) [] := by
    refine ⟨(@Host.exe h).directivesAtAddress st.pc, by simp, fun c hc => ?_⟩
    obtain ⟨i, rfl, hiAddr⟩ := Kraken.Program.mem_directivesAtAddress p hc
    rcases hcode p[i] (List.getElem_mem i.isLt) with ⟨ins, hins⟩ | ⟨lbl, hlbl⟩
    · exfalso
      have hins' : p[i.val] = .instr ins := hins
      exact hno i.val ins (by rw [List.getElem?_eq_getElem i.isLt, hins']) hiAddr.symm
    · change (layoutOfProg p baseAddr).size i.val = 0
      have hlbl' : p[i.val] = .label lbl := hlbl
      unfold Kraken.Layout.size layoutOfProg
      rw [List.getElem?_eq_getElem i.isLt, hlbl']
  letI := (@Host.exe h).labels
  constructor
  · unfold Executable.step; dsimp only
    change Directives.interp .rv32im ((p.toExecutable).directivesAtAddress st.pc) st.data st.pc _ =
      _
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := p) (l := h.layout.toLayout)
      .rv32im hall0]
    rfl
  · unfold stepCTDelta
    change Directives.stepCTDelta .rv32im .zkt
      ((p.toExecutable).directivesAtAddress st.pc) st.data st.pc = []
    rw [Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix
      (p := p) (l := h.layout.toLayout) .rv32im .zkt hall0]
    rfl

private theorem validPc_of_eventually_ct {p : Program} {baseAddr : BitVec 32}
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup}
    (hcode : ∀ d ∈ p, (∃ ins, d = .instr ins) ∨ (∃ lbl, d = .label lbl))
    {ra64 : Int64} {Q : MachineStateCT 32 → Prop} {st : MachineStateCT 32}
    (hQra : ∀ s, Q s → s.ms.pc = ra64)
    (hev : Eventually (stepCT .rv32im .zkt (@Host.exe (hostOfProg p baseAddr hsize hnodup))) Q st) :
    st.ms.pc = ra64 ∨
      ∃ k ins, p[k]? = some (.instr ins) ∧
        st.ms.pc = @Host.addrOf (hostOfProg p baseAddr hsize hnodup) k := by
  by_cases hpc : ∃ k ins, p[k]? = some (.instr ins) ∧
      st.ms.pc = @Host.addrOf (hostOfProg p baseAddr hsize hnodup) k
  · exact Or.inr hpc
  · left
    have hno : ∀ k ins, p[k]? = some (.instr ins) →
        st.ms.pc ≠ @Host.addrOf (hostOfProg p baseAddr hsize hnodup) k :=
      fun k ins hk heq => hpc ⟨k, ins, hk, heq⟩
    have hev1 : Eventually (step1 .rv32im (@Host.exe (hostOfProg p baseAddr hsize hnodup)))
        (fun ms => ms.pc = ra64) st.ms := by
      rw [← eventually_stepCT_erasure_iff .rv32im .zkt _ st.ms st.leak]
      rcases st with ⟨ms, lk⟩
      exact eventually_weaken _ _ _ _ hQra hev
    exact (eventually_step1_of_stutter (executable_stutter_ct hcode hno).1 hev1)

/-- **Directive-to-ByteSem Constant-Time Soundness Bridge (`stepCT_implies_byteStepCT`):**
lifts any terminating `Eventually (stepCT .rv32im .zkt Host.exe)` derivation on an assembled
simple-PIC RV32IM image `img` directly to `Eventually (byteStepCT .rv32im .zkt img baseAddr)`,
transforming the directive-level trace `htr` deterministically via `hostTraceToByte htr`. -/
theorem stepCT_implies_byteStepCT
    {p : Program} {img : ByteArray} {tbl : List (String × Nat)}
    {baseAddr ra : BitVec 32} {P : MachineState 32 → Kraken.RISCV.CT.LeakTrace 32 → Prop}
    {ms₀ : MachineState 32} {tr₀ : Kraken.RISCV.CT.LeakTrace 32}
    (hasm : assembleProg p = some (img, tbl))
    (hsim : isSimplePicProg p = true)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (_hraOut : RaOutside32 baseAddr img.size ra)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup}
    (hev : Eventually (stepCT .rv32im .zkt (@Host.exe (hostOfProg p baseAddr hsize hnodup)))
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st.ms st.leak)
      ⟨ms₀, tr₀⟩) :
    Eventually (byteStepCT .rv32im .zkt img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ htr, st.leak = hostTraceToByte htr ∧ P st.ms htr)
      ⟨ms₀, hostTraceToByte tr₀⟩ := by
  obtain ⟨htbl, _, hszEq, _, hcode, hinstr⟩ := assembleProg_props hasm
  subst htbl
  let h : Kraken.RISCV.Host := hostOfProg p baseAddr hsize hnodup
  let ra64 : Int64 := Int64.ofBitVec (ra.zeroExtend 64)
  let base64 : Int64 := Int64.ofBitVec (baseAddr.zeroExtend 64)
  have hvalidBounds : ∀ tgt : Int64,
      (tgt = ra64 ∨ ∃ j ins', p[j]? = some (.instr ins') ∧ tgt = @Host.addrOf h j) →
      tgt.toUInt64.toNat < 2 ^ 32 ∧ tgt.toUInt64.toNat % 4 = 0 := by
    intro tgt hv
    rcases hv with rfl | ⟨j, ins', hpj, rfl⟩
    · have hraNat : ra64.toUInt64.toNat = ra.toNat := by
        change (Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.toNat = ra.toNat
        rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (Nat.lt_trans ra.isLt (by decide))
      rw [hraNat]
      exact ⟨ra.isLt, hraAlign⟩
    · obtain ⟨_, _, hjmod, hjle, _⟩ := hinstr j ins' hpj
      rw [hostOfProg_addrOf, base_add_off_toUInt64_ct baseAddr (by omega)]
      exact ⟨by omega, by omega⟩
  suffices ∀ st₀,
      Eventually (stepCT .rv32im .zkt (@Host.exe h))
        (fun st => st.ms.pc = ra64 ∧ P st.ms st.leak) st₀ →
      Eventually (byteStepCT .rv32im .zkt img baseAddr)
        (fun st => st.ms.pc = ra64 ∧ ∃ htr, st.leak = hostTraceToByte htr ∧ P st.ms htr)
        ⟨st₀.ms, hostTraceToByte st₀.leak⟩ from
    this ⟨ms₀, tr₀⟩ hev
  intro st₀ hev₀
  induction hev₀ with
  | done s hp =>
    exact .done _ ⟨hp.1, s.leak, rfl, hp.2⟩
  | step s mid_p hstep hcont ih =>
    by_cases hpc : ∃ k ins, p[k]? = some (.instr ins) ∧ s.ms.pc = @Host.addrOf h k
    · obtain ⟨k, ins, hpk, hpcK⟩ := hpc
      let off := progByteSize (p.take k)
      obtain ⟨w, hencAt, hoffMod, hoffLe, hreadW⟩ := hinstr k ins hpk
      have hsimIns : isSimplePicOp ins.op = true := by
        unfold isSimplePicProg at hsim
        rw [List.all_eq_true] at hsim
        exact hsim (.instr ins) (List.mem_of_getElem? hpk)
      unfold encodeInstrAt at hencAt
      cases hpic : isPicOp ins.op with
      | false => rw [hpic] at hencAt; cases hencAt
      | true =>
        rw [hpic] at hencAt
        simp only [↓reduceIte] at hencAt
        let span0 : Std.Rco Int64 := ⟨Int64.ofNat off, Int64.ofNat (off + 4)⟩
        let spanBase : Std.Rco Int64 := ⟨base64 + Int64.ofNat off, base64 + Int64.ofNat (off + 4)⟩
        let ins' : Instr := @resolveInstr (labelsOfTable (progLabelOffsets p)) span0 ins
        have hdecW : decode32 .RV32 w = some ins' := decode32_encode32 .RV32 ins' w hencAt
        have hpcBase : s.ms.pc = base64 + Int64.ofNat off := by
          rw [hpcK, hostOfProg_addrOf]
        have hpcNat : s.ms.pc.toUInt64.toNat = baseAddr.toNat + off := by
          rw [hpcBase]; exact base_add_off_toUInt64_ct baseAddr (by omega)
        have hinImg : pcInImage baseAddr img.size s.ms.pc := by
          unfold pcInImage; dsimp only; rw [hpcNat]
          exact ⟨Nat.le_of_lt hfit, by omega, by omega⟩
        have hpcAlign : s.ms.pc.toUInt64.toNat % Config.rv32im.ialign = 0 := by
          simp only [Config.ialign, Bool.false_eq_true, ↓reduceIte]; rw [hpcNat]; omega
        have hoffSub : s.ms.pc.toUInt64.toNat - baseAddr.toNat = off := by omega
        have hsz4 : h.layout.size k = 4 := by
          change (layoutOfProg p baseAddr).size k = 4
          unfold Kraken.Layout.size layoutOfProg
          rw [hpk]; rfl
        have haddrK : @Host.addrOf h k = base64 + Int64.ofNat off := hostOfProg_addrOf k
        have haddrSucc : @Host.addrOf h (k + 1) = base64 + Int64.ofNat (off + 4) := by
          rw [@Host.addrOf_succ h k (.instr ins) hpk, hsz4, hostOfProg_addrOf]
          apply Int64.toBitVec_inj.mp
          simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.add_assoc]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hnextPc :
            Int64.ofBitVec (((s.ms.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
              @Host.addrOf h (k + 1) := by
          rw [hpcBase, haddrSucc]; exact nextPc_eq_addr_add4_ct baseAddr (by omega)
        have hlbls : ∀ l ∈ ins.op.usedLabels,
            @Kraken.label! (Kraken.Executable.labels (@Host.exe h)) l =
              base64 + @Kraken.label! (labelsOfTable (progLabelOffsets p)) l := by
          intro l hl
          have hmem : l ∈ p.usedLabels :=
            List.mem_flatMap.mpr ⟨.instr ins, List.mem_of_getElem? hpk, hl⟩
          exact hostOfProg_label!_eq_ct (hbound hmem)
        have hstepHost :
            (@Operation.interp (Kraken.Executable.labels (@Host.exe h)) .rv32im ins.op
              spanBase s.ms.data
              (fun d' => .done ⟨d', base64 + Int64.ofNat (off + 4)⟩)
              (fun a d' => .done ⟨d', a⟩)).All
              (fun ms' => mid_p ⟨ms', s.leak ++
                @Instr.leakEvents (Kraken.Executable.labels (@Host.exe h)) .rv32im .zkt ins
                  spanBase s.ms.data⟩) := by
          have hsEq : s = ⟨⟨s.ms.data, @Host.addrOf h k⟩, s.leak⟩ := by
            rcases s with ⟨⟨d, pc⟩, lk⟩; dsimp only at hpcK ⊢; rw [hpcK]
          rw [hsEq, @Host.stepCT_iff_interp_zkt h k ins hpk] at hstep
          rw [haddrK, haddrSucc] at hstep
          exact hstep
        rw [operation_interp_resolve_simple (L0 := labelsOfTable (progLabelOffsets p))
          (base64 := base64) (span0 := span0) rfl ins.op hsimIns hlbls] at hstepHost
        have hleakEq :
            hostTraceToByte (s.leak ++
              @Instr.leakEvents (Kraken.Executable.labels (@Host.exe h)) .rv32im .zkt ins
                spanBase s.ms.data) =
            hostTraceToByte s.leak ++
              (.fetch (s.ms.pc.toBitVec.setWidth 32) 4 ::
                @Operation.leakEvents ⟨fun _ => none⟩ .rv32im .zkt ins'.op spanBase s.ms.data) := by
          rw [hostTraceToByte_append]
          congr 1
          unfold Instr.leakEvents
          have hlow : spanBase.lower = s.ms.pc := hpcBase.symm
          change hostEventToByte (.execPc spanBase.lower) ::
            hostTraceToByte (@Operation.leakEvents (Kraken.Executable.labels (@Host.exe h))
              .rv32im .zkt ins.op spanBase s.ms.data) = _
          have hins'Op : @resolveOp (labelsOfTable (progLabelOffsets p)) span0 ins.op = ins'.op :=
            rfl
          rw [hlow, operation_leakEvents_resolve_simple
              (L0 := labelsOfTable (progLabelOffsets p)) (span0 := span0) ins.op hsimIns s.ms.data,
            hins'Op,
            @hostTraceToByte_operation_leakEvents ⟨fun _ => none⟩ .zkt ins'.op spanBase s.ms.data]
          rfl
        refine .step _
          (fun stB => ∃ stH, mid_p stH ∧ stB.ms = stH.ms ∧ stB.leak = hostTraceToByte stH.leak)
          ?_ ?_
        · apply byteStepCT_of_fetch32 (st := ⟨s.ms, hostTraceToByte s.leak⟩)
            hinImg hpcAlign (by rw [hoffSub]; exact hoffLe)
            (by rw [hoffSub, hreadW]; exact hdecW)
          unfold execDecodedCT execDecoded
          dsimp only [Config.rv32im, Config.bits, Xlen.bits, Instr.interp]
          rw [hnextPc, hpcBase, haddrSucc]
          change (@Operation.interp ⟨fun _ => none⟩ .rv32im ins'.op spanBase s.ms.data
            (fun d' => .done ⟨d', base64 + Int64.ofNat (off + 4)⟩)
            (fun tgt d' =>
              if (tgt.toBitVec.setWidth 32).toNat % 4 = 0 then
                .done ⟨d', Int64.ofBitVec (BitVec.zeroExtend 64 (tgt.toBitVec.setWidth 32))⟩
              else
                .gp_unaligned (tgt.toBitVec.setWidth 32) 4)).All _
          refine effects_all_mono
            (fun ms' hmid =>
              ⟨⟨ms', s.leak ++
                @Instr.leakEvents (Kraken.Executable.labels (@Host.exe h)) .rv32im .zkt ins
                  spanBase s.ms.data⟩,
               hmid, rfl, by dsimp only; rw [hleakEq, hpcBase]⟩) _ ?_
          refine @operation_interp_all_mono_ct ⟨fun _ => none⟩ ins'.op spanBase s.ms.data _ _ _ _
            ?_ hstepHost
          intro tgt d' hmid
          have hvt := validPc_of_eventually_ct hcode (fun _ hq => hq.1) (hcont ⟨⟨d', tgt⟩, _⟩ hmid)
          obtain ⟨hlt32, hmod4⟩ := hvalidBounds tgt hvt
          have htoNat : (tgt.toBitVec.setWidth 32).toNat = tgt.toUInt64.toNat := by
            simp only [BitVec.toNat_setWidth, Int64.toBitVec]; exact Nat.mod_eq_of_lt hlt32
          have hpcWrap :
              Int64.ofBitVec (BitVec.zeroExtend 64 (tgt.toBitVec.setWidth 32)) = tgt := by
            apply Int64.toBitVec_inj.mp
            apply BitVec.eq_of_toNat_eq
            simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
            change (tgt.toUInt64.toNat % 2 ^ 32) % 2 ^ 64 = tgt.toUInt64.toNat
            rw [Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (by omega)]
          rw [htoNat, hmod4, ite_eq_left rfl, hpcWrap]
          exact hmid
        · rintro stB ⟨stH, hmid, hmsEq, hlkEq⟩
          have hrec := ih stH hmid
          rcases stB with ⟨msB, lkB⟩
          dsimp only at hmsEq hlkEq
          rwa [← hmsEq, ← hlkEq] at hrec
    · have hno : ∀ k ins, p[k]? = some (.instr ins) → s.ms.pc ≠ @Host.addrOf h k :=
        fun k ins hk heq => hpc ⟨k, ins, hk, heq⟩
      obtain ⟨hstut1, hstutD⟩ := executable_stutter_ct hcode hno
      unfold stepCT step1 at hstep
      rw [hstut1, hstutD, List.append_nil] at hstep
      exact ih s hstep

/-- Entry-label Host-to-ByteSem Constant-Time Soundness Bridge (`host_to_byteSemCT_of_assemble`). -/
theorem host_to_byteSemCT_of_assemble
    {p : Program} {img : ByteArray} {tbl : List (String × Nat)}
    {entryLbl : String} {entryOff : Nat}
    {baseAddr ra : BitVec 32} {P : MachineState 32 → Kraken.RISCV.CT.LeakTrace 32 → Prop}
    {s : MachineData 32} {k₀ : Kraken.RISCV.CT.LeakTrace 32}
    (hasm : assembleProg p = some (img, tbl))
    (hsim : isSimplePicProg p = true)
    (hentry : lookupOffset tbl entryLbl = some entryOff)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    (hhost :
      let hsize : baseAddr.toNat + progByteSize p < 2 ^ 32 := by
        have := (assembleProg_props hasm).2.2.1; omega
      let hnodup : (Kraken.Program.labels p).Nodup := (assembleProg_props hasm).2.1
      let h := hostOfProg p baseAddr hsize hnodup
      ∀ (kEntry : Nat), p[kEntry]? = some (Kraken.Directive.label entryLbl) →
        Eventually (stepCT .rv32im .zkt (@Host.exe h))
          (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st.ms st.leak)
          ⟨⟨s, @Kraken.label! (Kraken.Executable.labels (@Host.exe h)) entryLbl⟩, []⟩) :
    Eventually (byteStepCT .rv32im .zkt img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ htr, st.leak = k₀ ++ hostTraceToByte htr ∧ P st.ms htr)
      ⟨⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩, k₀⟩ := by
  obtain ⟨htbl, hnodup, hszEq, _, _, _⟩ := assembleProg_props hasm
  have hsize : baseAddr.toNat + progByteSize p < 2 ^ 32 := by omega
  let h : Kraken.RISCV.Host := hostOfProg p baseAddr hsize hnodup
  have hentry' : lookupOffset (progLabelOffsets p) entryLbl = some entryOff := htbl ▸ hentry
  obtain ⟨kEntry, hpk, hoffEq⟩ := exists_getElem?_of_lookupOffset_progLabelOffsets hentry'
  have hoffLe : entryOff ≤ progByteSize p := by
    rw [hoffEq]; exact progByteSize_take_le_ct p kEntry
  have hpcEq : @Kraken.label! (Kraken.Executable.labels (@Host.exe h)) entryLbl =
      Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64) := by
    have hl := @Host.label!_eq_addrOf h entryLbl kEntry hpk
    rw [hl, hostOfProg_addrOf, ← hoffEq]
    exact base_add_off_eq_ofBitVec32_ct baseAddr (by omega)
  have hev0 := hhost kEntry hpk
  rw [hpcEq] at hev0
  have hevB0 := stepCT_implies_byteStepCT hasm hsim halign hfit hraAlign hraOut hbound hev0
  rw [hostTraceToByte_nil] at hevB0
  have hshift := (eventually_byteStepCT_shift_trace .rv32im .zkt img baseAddr
    ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ k₀ []
    (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      ∃ htr, st.leak = k₀ ++ hostTraceToByte htr ∧ P st.ms htr)).mpr
  rw [List.append_nil] at hshift
  refine hshift (eventually_weaken _ _ _ _ ?_ hevB0)
  rintro st' ⟨hpc, htr, hlk, hp⟩
  exact ⟨hpc, htr, congrArg (k₀ ++ ·) hlk, hp⟩

/-! ## 3. General Leakage-Transformation Compiler Theorem (`ct.pdf` Definition 6.2) -/

/-- **General Framed Constant-Time RV32IM Compiler Theorem
(`compileRv32_byteSemCT_sound_aligned_framed`, `<= std3`):**
Lifts any verified `Func.wpGen (ctAlignedObs .portable)` contract of a checked acyclic module `fns`
compiled to `(img, entries)` to `Eventually (Kraken.RISCV.CT.byteStepCT .rv32im .zkt img baseAddr)`
with deterministic public leakage transformer `rv32ByteLeakTransform prog f.name baseAddr sp0 ra`,
separation-logic frame `R : Mem 32 → Prop`, and disjoint unified-RAM frame `codeMem : Mem 32`. -/
theorem compileRv32_byteSemCT_sound_aligned_framed
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {fns : List TFlatFn} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)}
    {f : TFlatFn} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val f.as} {m32 : Mem 32} {m64 : Mem 64}
    {Q : PostG LeanQbe.T.CT.LeakTrace f.rs}
    {s : MachineData 32} {R : Mem 32 → Prop} {codeMem : Mem 32}
    {src₀ : LeanQbe.T.CT.LeakTrace} {k₀ : Kraken.RISCV.CT.LeakTrace 32}
    (hchk : checkTFlatModule fns = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hasm : assembleProg prog = some (img, entries))
    (hf : f ∈ fns)
    (hentry : lookupOffset entries f.name = some entryOff)
    (hboundEq : bound = fnStackBound fns f)
    (hModSpec : ∀ g ∈ fns, ∀ xs m tr Q' X,
      Γ.call g.name g.as g.rs xs m tr Q' X →
        Func.wpGen (ctAlignedObs .portable) Γ (denoteFunc g.body) xs m tr Q' X)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Γ.call f.name f.as f.rs args m64 src₀ Q (fun _ _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R)
    (hdisj : s.dmem.inter codeMem = ∅) :
    Eventually (Kraken.RISCV.CT.byteStepCT .rv32im .zkt img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ d' rets m32' m64' srcΔ,
          st.ms.data.dmem = d'.union codeMem ∧
          d'.inter codeMem = ∅ ∧
          MemEmb m32' m64' ∧
          Q rets m64' (src₀ ++ srcΔ) ∧
          Rv32RetsIn st.ms.data.regs rets ∧
          Rv32Restored s.regs st.ms.data.regs ∧
          (d' =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R) ∧
          st.leak = k₀ ++ rv32ByteLeakTransform prog f.name baseAddr (s.regs.get .sp) ra srcΔ)
      ⟨⟨{ s with dmem := s.dmem.union codeMem },
        Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩, k₀⟩ := by
  subst hboundEq
  have hused : Program.usedLabels prog ⊆ Kraken.Program.labels prog :=
    compileTFlatModule_usedLabels_subset hchk hcomp
  have hsim : isSimplePicProg prog = true := compileTFlatModule_isSimplePic hcomp
  obtain ⟨_, hnodup, hszEq, _, _, _⟩ := assembleProg_props hasm
  have hsize : baseAddr.toNat + progByteSize prog < 2 ^ 32 := by omega
  have hevUnframed : Eventually (byteStepCT .rv32im .zkt img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ htr, st.leak = k₀ ++ hostTraceToByte htr ∧
          ∃ rets m32' m64' srcΔ,
            MemEmb m32' m64' ∧ Q rets m64' (src₀ ++ srcΔ) ∧
            Rv32RetsIn st.ms.data.regs rets ∧
            Rv32Restored s.regs st.ms.data.regs ∧
            (st.ms.data.dmem =⋆ Eq m32' ⋆ Reserve (fnStackBound fns f) (s.regs.get .sp) ⋆ R) ∧
            hostTraceToByte htr =
              rv32ByteLeakTransform prog f.name baseAddr (s.regs.get .sp) ra srcΔ)
      ⟨⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩, k₀⟩ := by
    refine host_to_byteSemCT_of_assemble
      (P := fun ms htr => ∃ rets m32' m64' srcΔ,
        MemEmb m32' m64' ∧ Q rets m64' (src₀ ++ srcΔ) ∧
        Rv32RetsIn ms.data.regs rets ∧
        Rv32Restored s.regs ms.data.regs ∧
        (ms.data.dmem =⋆ Eq m32' ⋆ Reserve (fnStackBound fns f) (s.regs.get .sp) ⋆ R) ∧
        hostTraceToByte htr =
          rv32ByteLeakTransform prog f.name baseAddr (s.regs.get .sp) ra srcΔ)
      (s := s) (k₀ := k₀)
      hasm hsim hentry halign hfit hraAlign hraOut hused ?_
    dsimp only
    intro kEntry hpk
    letI h : Kraken.RISCV.Host := hostOfProg prog baseAddr hsize hnodup
    have hHostOk : @Rv32HostOk h := rv32HostOk_hostOfProg hasm halign
    have hinfix : prog <:+: (@Host.prog h) := List.infix_refl prog
    have hfnSpec := compileTFlatModule_ctSpec_aligned hchk hcomp hinfix hHostOk hModSpec f hf
    let ps₀ := PubState.init kEntry (s.regs.get .sp) ra
    have hag₀ : PubStateAgrees ps₀ s := ⟨rfl, rfl, hra, fun _ hv => nomatch hv⟩
    have hevH := hfnSpec args m32 m64 Q s ra R src₀ ps₀ [] kEntry hpk rfl hag₀
      hemb hspec hraAlign hargs hra hsp16 hbound_sp hmem
    refine eventually_weaken _ _ _ _ ?_ hevH
    rintro st ⟨hpc, rets, m32', m64', srcΔ, tgtΔ, ps',
      hemb', hQ', hrets', hrest', hdmem', hsteps', hexit', hleak'⟩
    rw [List.nil_append] at hleak'
    have hrun : @PubRun h ps₀ srcΔ st.leak := ⟨ps', hexit', hleak' ▸ hsteps'⟩
    have hγ := rv32ByteLeakTransform_eq_of_pubRun hsize hnodup hpk hrun
    exact ⟨hpc, rets, m32', m64', srcΔ, hemb', hQ', hrets', hrest', hdmem', hγ.symm⟩
  have hfr := eventually_byteStepCT_frame_mem hdisj hevUnframed
  refine eventually_weaken _ _ _ _ ?_ hfr
  rintro st' ⟨d', hdmem', hdisj', hpc, htr, hlk,
    rets, m32', m64', srcΔ, hemb', hQ', hrets', hrest', hd', hγ⟩
  rw [hγ] at hlk
  exact ⟨hpc, d', rets, m32', m64', srcΔ, hdmem', hdisj', hemb', hQ', hrets', hrest', hd', hlk⟩

/-- **Headline Framed Constant-Time RV32IM Compiler Theorem
(`compileRv32_byteSemCT_sound_framed`, `<= std3`):**
Maps `Func.wpCt .portable WpEnvG.empty` on a standalone checked store-free function `f` compiled
and validated via `checkRv32Image prog img entries = true` directly to
`Eventually (Kraken.RISCV.CT.byteStepCT .rv32im .zkt img baseAddr)` with deterministic public
leakage transformer `rv32ByteLeakTransform prog f.name baseAddr (s.regs.get .sp) ra` and disjoint
frames `R` and `codeMem`. -/
theorem compileRv32_byteSemCT_sound_framed
    {f : TFlatFn} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)}
    {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {args : Tup Val f.as} {m32 : Mem 32} {m64 : Mem 64}
    {Q : PostG LeanQbe.T.CT.LeakTrace f.rs}
    {s : MachineData 32} {R : Mem 32 → Prop} {codeMem : Mem 32}
    {src₀ : LeanQbe.T.CT.LeakTrace} {k₀ : Kraken.RISCV.CT.LeakTrace 32}
    (hchk : checkTFlatModule [f] = true)
    (hnoStores : noStoresFlat f.body = true)
    (hcomp : compileTFlatModule [f] = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hentry : lookupOffset entries f.name = some entryOff)
    (hboundEq : bound = fnStackBound [f] f)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hemb : MemEmb m32 m64)
    (hspec : Func.wpCt .portable WpEnvG.empty (denoteFunc (as := f.as) f.body)
      args m64 src₀ Q (fun _ _ _ _ _ => False))
    (hargs : Rv32ArgsIn s.regs args)
    (hra : s.regs.get .ra = ra)
    (hsp16 : (s.regs.get .sp).toNat % 16 = 0)
    (hbound_sp : bound ≤ (s.regs.get .sp).toNat)
    (hmem : s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R)
    (hdisj : s.dmem.inter codeMem = ∅) :
    Eventually (Kraken.RISCV.CT.byteStepCT .rv32im .zkt img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ d' rets m32' m64' srcΔ,
          st.ms.data.dmem = d'.union codeMem ∧
          d'.inter codeMem = ∅ ∧
          MemEmb m32' m64' ∧
          Q rets m64' (src₀ ++ srcΔ) ∧
          Rv32RetsIn st.ms.data.regs rets ∧
          Rv32Restored s.regs st.ms.data.regs ∧
          (d' =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R) ∧
          st.leak = k₀ ++ rv32ByteLeakTransform prog f.name baseAddr (s.regs.get .sp) ra srcΔ)
      ⟨⟨{ s with dmem := s.dmem.union codeMem },
        Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩, k₀⟩ := by
  have hasm := assembleProg_of_checkRv32Image himg
  have hused : Program.usedLabels prog ⊆ Kraken.Program.labels prog :=
    compileTFlatModule_usedLabels_subset hchk hcomp
  have hsim : isSimplePicProg prog = true := compileTFlatModule_isSimplePic hcomp
  obtain ⟨_, hnodup, hszEq, _, _, _⟩ := assembleProg_props hasm
  have hsize : baseAddr.toNat + progByteSize prog < 2 ^ 32 := by omega
  have hcomp' := hcomp
  simp only [compileTFlatModule] at hcomp'
  cases hfComp : compileTFlatFn f with
  | none => simp [hfComp] at hcomp'
  | some codeF =>
    simp only [hfComp, Option.some.injEq, List.append_nil] at hcomp'
    have hprogEq : prog = .label f.name :: codeF := hcomp'.symm
    have hchkF : checkTFlatFn [] f = true := by
      have h := hchk
      simp only [checkTFlatModule, checkTFlatFnsAcyclic, Bool.and_eq_true] at h
      exact h.2.1
    have hboundGe : fnFrameBytes f ≤ bound := by
      rw [hboundEq]; exact fnFrameBytes_le_fnStackBound [f] f
    have hevUnframed : Eventually (byteStepCT .rv32im .zkt img baseAddr)
        (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
          ∃ htr, st.leak = k₀ ++ hostTraceToByte htr ∧
            ∃ rets m32' m64' srcΔ,
              MemEmb m32' m64' ∧ Q rets m64' (src₀ ++ srcΔ) ∧
              Rv32RetsIn st.ms.data.regs rets ∧
              Rv32Restored s.regs st.ms.data.regs ∧
              (st.ms.data.dmem =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R) ∧
              hostTraceToByte htr =
                rv32ByteLeakTransform prog f.name baseAddr (s.regs.get .sp) ra srcΔ)
        ⟨⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩, k₀⟩ := by
      refine host_to_byteSemCT_of_assemble
        (P := fun ms htr => ∃ rets m32' m64' srcΔ,
          MemEmb m32' m64' ∧ Q rets m64' (src₀ ++ srcΔ) ∧
          Rv32RetsIn ms.data.regs rets ∧
          Rv32Restored s.regs ms.data.regs ∧
          (ms.data.dmem =⋆ Eq m32' ⋆ Reserve bound (s.regs.get .sp) ⋆ R) ∧
          hostTraceToByte htr =
            rv32ByteLeakTransform prog f.name baseAddr (s.regs.get .sp) ra srcΔ)
        (s := s) (k₀ := k₀)
        hasm hsim hentry halign hfit hraAlign hraOut hused ?_
      dsimp only
      intro kEntry hpk
      letI h : Kraken.RISCV.Host := hostOfProg prog baseAddr hsize hnodup
      have hinfix : (.label f.name :: codeF) <:+: (@Host.prog h) :=
        hprogEq ▸ List.infix_refl prog
      have hfnSpec := compileTFlatFn_ctSpec (Γ := WpEnvG.empty) (allowed := [])
        hfComp hchkF hnoStores hboundGe (fun _ _ _ hm => nomatch hm) hinfix
      let ps₀ := PubState.init kEntry (s.regs.get .sp) ra
      have hag₀ : PubStateAgrees ps₀ s := ⟨rfl, rfl, hra, fun _ hv => nomatch hv⟩
      have hevH := hfnSpec args m32 m64 Q s ra R src₀ ps₀ [] kEntry hpk rfl hag₀
        hemb hspec hraAlign hargs hra hsp16 hbound_sp hmem
      refine eventually_weaken _ _ _ _ ?_ hevH
      rintro st ⟨hpc, rets, m32', m64', srcΔ, tgtΔ, ps',
        hemb', hQ', hrets', hrest', hdmem', hsteps', hexit', hleak'⟩
      rw [List.nil_append] at hleak'
      have hrun : @PubRun h ps₀ srcΔ st.leak := ⟨ps', hexit', hleak' ▸ hsteps'⟩
      have hγ := rv32ByteLeakTransform_eq_of_pubRun hsize hnodup hpk hrun
      exact ⟨hpc, rets, m32', m64', srcΔ, hemb', hQ', hrets', hrest', hdmem', hγ.symm⟩
    have hfr := eventually_byteStepCT_frame_mem hdisj hevUnframed
    refine eventually_weaken _ _ _ _ ?_ hfr
    rintro st' ⟨d', hdmem', hdisj', hpc, htr, hlk,
      rets, m32', m64', srcΔ, hemb', hQ', hrets', hrest', hd', hγ⟩
    rw [hγ] at hlk
    exact ⟨hpc, d', rets, m32', m64', srcΔ, hdmem', hdisj', hemb', hQ', hrets', hrest', hd', hlk⟩

/-- Explicit **`Kraken.RISCV.CT.AdmitsLeakTransformRel` (`ct.pdf` Definition 6.2)** packaging of
`compileRv32_byteSemCT_sound_framed`, indexed by public stack pointer `sp0 : BitVec 32`. -/
theorem compileRv32_admitsLeakTransformRel
    {f : TFlatFn} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)}
    {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    (R : Mem 32 → Prop) (codeMem : Mem 32)
    (hchk : checkTFlatModule [f] = true)
    (hnoStores : noStoresFlat f.body = true)
    (hcomp : compileTFlatModule [f] = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hentry : lookupOffset entries f.name = some entryOff)
    (hboundEq : bound = fnStackBound [f] f)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra) :
    AdmitsLeakTransformRel
      (Pub := BitVec 32)
      (SrcIn := Tup Val f.as × Mem 64)
      (SrcOut := Tup Val f.rs × Mem 64)
      (TgtIn := MachineData 32 × MachineState 32)
      (TgtOut := RegFile 32 × MachineState 32)
      (SrcTrace := LeanQbe.T.CT.LeakTrace)
      (TgtTrace := Kraken.RISCV.CT.LeakTrace 32)
      (fun (args, m64) Q =>
        Func.wpCt .portable WpEnvG.empty (denoteFunc (as := f.as) f.body) args m64 []
          (fun rets m64' tr' => Q (rets, m64') tr') (fun _ _ _ _ _ => False))
      (fun (s₀, ms) Q =>
        Eventually (Kraken.RISCV.CT.byteStepCT .rv32im .zkt img baseAddr)
          (fun st => Q (s₀.regs, st.ms) st.leak) ⟨ms, []⟩)
      (fun sp0 (args, m64) (s, ms) =>
        ∃ m32,
          MemEmb m32 m64 ∧
          Rv32ArgsIn s.regs args ∧
          s.regs.get .ra = ra ∧
          s.regs.get .sp = sp0 ∧
          sp0.toNat % 16 = 0 ∧
          bound ≤ sp0.toNat ∧
          (s.dmem =⋆ Eq m32 ⋆ Reserve bound sp0 ⋆ R) ∧
          s.dmem.inter codeMem = ∅ ∧
          ms = ⟨{ s with dmem := s.dmem.union codeMem },
                Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩)
      (fun sp0 (rets, m64') (initRegs, ms') =>
        ms'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ∃ d' m32',
          ms'.data.dmem = d'.union codeMem ∧
          d'.inter codeMem = ∅ ∧
          MemEmb m32' m64' ∧
          Rv32RetsIn ms'.data.regs rets ∧
          Rv32Restored initRegs ms'.data.regs ∧
          (d' =⋆ Eq m32' ⋆ Reserve bound sp0 ⋆ R)) := by
  refine ⟨fun sp0 => rv32ByteLeakTransform prog f.name baseAddr sp0 ra, ?_⟩
  rintro sp0 ⟨args, m64⟩ ⟨s, ms⟩ Q
    ⟨m32, hemb, hargs, hra, hsp0, hsp16, hbound_sp, hmem, hdisj, rfl⟩ hsrc
  have hev := compileRv32_byteSemCT_sound_framed
    (src₀ := []) (k₀ := []) hchk hnoStores hcomp himg hentry hboundEq
    halign hfit hraAlign hraOut hemb hsrc hargs hra
    (by rwa [hsp0]) (by rwa [hsp0]) (by rwa [hsp0]) hdisj
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st ⟨hpc, d', rets, m32', m64', srcΔ, hdmem', hdisj', hemb', hQ', hrets', hrest', hd', hlk⟩
  rw [List.nil_append] at hQ' hlk
  rw [hsp0] at hd' hlk
  exact ⟨(rets, m64'), srcΔ, ⟨hpc, d', m32', hdmem', hdisj', hemb', hrets', hrest', hd'⟩, hQ', hlk⟩

/-! ## 4. SmoothCT Preservation (`compileRv32_preserves_isSmoothCT`) -/

/-- Public RV32IM ABI wrapper pairing caller stack pointer `sp0` with source `SrcPub`. -/
structure Rv32SmoothPub (SrcPub : Type) where
  sp0    : BitVec 32
  srcPub : SrcPub

/-- Secret RV32IM ABI wrapper pairing initial machine data `s`, 32-bit heap `m32`, frames `R` /
`codeMem`, and source `SrcSec`. -/
structure Rv32SmoothSec (SrcSec : Type) where
  s       : MachineData 32
  m32     : Mem 32
  codeMem : Mem 32
  srcSec  : SrcSec

/-- Explicit-predictor byte-level CT preservation (`ByteHasPubLeakAt .rv32im .zkt`) for any PHOAS
function `fn : Fn` satisfying `Func.IsSmoothCT .portable WpEnvG.empty fn.body`. -/
theorem compileRv32_hasPubLeakAt
    {SrcPub SrcSec : Type} {fn : Fn} {tf : TFlat fn.rs} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {mkArgs : SrcPub → SrcSec → Tup Val fn.as}
    {mkMem : SrcPub → SrcSec → Mem 64}
    {valid : SrcPub → SrcSec → Prop}
    {funcPost : SrcPub → SrcSec → Tup Val fn.rs → Mem 64 → Prop}
    {srcPubLeak : SrcPub → LeanQbe.T.CT.LeakTrace}
    (R : SrcPub → SrcSec → Mem 32 → Prop)
    (hwf : fn.Wf)
    (hreify : reifyFunc fn.body = tf)
    (hchk : checkTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = true)
    (hnoStores : noStoresFlat tf = true)
    (hcomp : compileTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hentry : lookupOffset entries fn.name = some entryOff)
    (hboundEq : bound = fnStackBound [⟨fn.name, fn.as, fn.rs, tf⟩] ⟨fn.name, fn.as, fn.rs, tf⟩)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hsmooth : Func.IsSmoothCT .portable WpEnvG.empty fn.body
      mkArgs mkMem valid funcPost srcPubLeak) :
    ByteHasPubLeakAt
      (Pub := Rv32SmoothPub SrcPub) (Sec := Rv32SmoothSec SrcSec)
      .rv32im .zkt img baseAddr
      (fun _ => Int64.ofBitVec (ra.zeroExtend 64))
      (fun _ sec =>
        ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
         Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩)
      (fun pub sec =>
        valid pub.srcPub sec.srcSec ∧
        MemEmb sec.m32 (mkMem pub.srcPub sec.srcSec) ∧
        Rv32ArgsIn sec.s.regs (mkArgs pub.srcPub sec.srcSec) ∧
        sec.s.regs.get .ra = ra ∧
        sec.s.regs.get .sp = pub.sp0 ∧
        pub.sp0.toNat % 16 = 0 ∧
        bound ≤ pub.sp0.toNat ∧
        (sec.s.dmem =⋆ Eq sec.m32 ⋆ Reserve bound pub.sp0 ⋆ R pub.srcPub sec.srcSec) ∧
        sec.s.dmem.inter sec.codeMem = ∅)
      (fun pub sec ms' =>
        ∃ d' rets m32' m64',
          ms'.data.dmem = d'.union sec.codeMem ∧
          d'.inter sec.codeMem = ∅ ∧
          MemEmb m32' m64' ∧
          funcPost pub.srcPub sec.srcSec rets m64' ∧
          Rv32RetsIn ms'.data.regs rets ∧
          Rv32Restored sec.s.regs ms'.data.regs ∧
          (d' =⋆ Eq m32' ⋆ Reserve bound pub.sp0 ⋆ R pub.srcPub sec.srcSec))
      (fun pub => rv32ByteLeakTransform prog fn.name baseAddr pub.sp0 ra
        (srcPubLeak pub.srcPub)) := by
  refine ⟨fun _ => RaOutside32.not_pcInImage hraOut, ?_⟩
  rintro ⟨sp0, srcPub⟩ ⟨s, m32, codeMem, srcSec⟩ k₀
    ⟨hv, hemb, hargs, hra, hsp0, hsp16, hbound_sp, hmem, hdisj⟩
  have hwpPhoas := hsmooth srcPub srcSec [] hv
  have hwpFlat : Func.wpCt .portable WpEnvG.empty (denoteFunc (as := fn.as) tf)
      (mkArgs srcPub srcSec) (mkMem srcPub srcSec) []
      (fun rets m' tr' => funcPost srcPub srcSec rets m' ∧ tr' = [] ++ srcPubLeak srcPub)
      (fun _ _ _ _ _ => False) := by
    have hr := (Func.renorm_wpCt_iff .portable hwf).mpr hwpPhoas
    simpa [Func.renorm, hreify] using hr
  have hev := compileRv32_byteSemCT_sound_framed
    (f := ⟨fn.name, fn.as, fn.rs, tf⟩) (src₀ := []) (k₀ := k₀)
    hchk hnoStores hcomp himg hentry hboundEq
    halign hfit hraAlign hraOut hemb hwpFlat hargs hra
    (by rwa [hsp0]) (by rwa [hsp0]) (by rwa [hsp0]) hdisj
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st ⟨hpc, d', rets, m32', m64', srcΔ,
    hdmem', hdisj', hemb', ⟨hfp, htrEq⟩, hrets', hrest', hd', hlk⟩
  rw [List.nil_append, List.nil_append] at htrEq
  subst htrEq
  rw [hsp0] at hd' hlk
  exact ⟨hpc, ⟨d', rets, m32', m64', hdmem', hdisj', hemb', hfp, hrets', hrest', hd'⟩, hlk⟩

/-- **Headline SmoothCT Preservation Theorem (`compileRv32_preserves_isSmoothCT`, `<= std3`):**
any verified `Func.IsSmoothCT .portable WpEnvG.empty` PHOAS function compiles to RV32IM machine
code satisfying `Kraken.RISCV.CT.ByteIsConstantTimeAt .rv32im .zkt img baseAddr`. -/
theorem compileRv32_preserves_isSmoothCT
    {SrcPub SrcSec : Type} {fn : Fn} {tf : TFlat fn.rs} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {mkArgs : SrcPub → SrcSec → Tup Val fn.as}
    {mkMem : SrcPub → SrcSec → Mem 64}
    {valid : SrcPub → SrcSec → Prop}
    {funcPost : SrcPub → SrcSec → Tup Val fn.rs → Mem 64 → Prop}
    {srcPubLeak : SrcPub → LeanQbe.T.CT.LeakTrace}
    (R : SrcPub → SrcSec → Mem 32 → Prop)
    (hwf : fn.Wf)
    (hreify : reifyFunc fn.body = tf)
    (hchk : checkTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = true)
    (hnoStores : noStoresFlat tf = true)
    (hcomp : compileTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hentry : lookupOffset entries fn.name = some entryOff)
    (hboundEq : bound = fnStackBound [⟨fn.name, fn.as, fn.rs, tf⟩] ⟨fn.name, fn.as, fn.rs, tf⟩)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hsmooth : Func.IsSmoothCT .portable WpEnvG.empty fn.body
      mkArgs mkMem valid funcPost srcPubLeak) :
    ByteIsConstantTimeAt
      (Pub := Rv32SmoothPub SrcPub) (Sec := Rv32SmoothSec SrcSec)
      .rv32im .zkt img baseAddr
      (fun _ => Int64.ofBitVec (ra.zeroExtend 64))
      (fun _ sec =>
        ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
         Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩)
      (fun pub sec =>
        valid pub.srcPub sec.srcSec ∧
        MemEmb sec.m32 (mkMem pub.srcPub sec.srcSec) ∧
        Rv32ArgsIn sec.s.regs (mkArgs pub.srcPub sec.srcSec) ∧
        sec.s.regs.get .ra = ra ∧
        sec.s.regs.get .sp = pub.sp0 ∧
        pub.sp0.toNat % 16 = 0 ∧
        bound ≤ pub.sp0.toNat ∧
        (sec.s.dmem =⋆ Eq sec.m32 ⋆ Reserve bound pub.sp0 ⋆ R pub.srcPub sec.srcSec) ∧
        sec.s.dmem.inter sec.codeMem = ∅)
      (fun pub sec ms' =>
        ∃ d' rets m32' m64',
          ms'.data.dmem = d'.union sec.codeMem ∧
          d'.inter sec.codeMem = ∅ ∧
          MemEmb m32' m64' ∧
          funcPost pub.srcPub sec.srcSec rets m64' ∧
          Rv32RetsIn ms'.data.regs rets ∧
          Rv32Restored sec.s.regs ms'.data.regs ∧
          (d' =⋆ Eq m32' ⋆ Reserve bound pub.sp0 ⋆ R pub.srcPub sec.srcSec)) :=
  ⟨_, compileRv32_hasPubLeakAt R hwf hreify hchk hnoStores hcomp himg hentry hboundEq
        halign hfit hraAlign hraOut hsmooth⟩

/-- Direct operational two-trace noninterference + termination corollary of
`compileRv32_preserves_isSmoothCT` via `ByteIsConstantTimeAt.noninterference_operational_total`. -/
theorem compileRv32_smoothCT_noninterference_operational_total
    {SrcPub SrcSec : Type} {fn : Fn} {tf : TFlat fn.rs} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)} {entryOff bound : Nat}
    {baseAddr ra : BitVec 32}
    {mkArgs : SrcPub → SrcSec → Tup Val fn.as}
    {mkMem : SrcPub → SrcSec → Mem 64}
    {valid : SrcPub → SrcSec → Prop}
    {funcPost : SrcPub → SrcSec → Tup Val fn.rs → Mem 64 → Prop}
    {srcPubLeak : SrcPub → LeanQbe.T.CT.LeakTrace}
    (R : SrcPub → SrcSec → Mem 32 → Prop)
    (hwf : fn.Wf) (hreify : reifyFunc fn.body = tf)
    (hchk : checkTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = true)
    (hnoStores : noStoresFlat tf = true)
    (hcomp : compileTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hentry : lookupOffset entries fn.name = some entryOff)
    (hboundEq : bound = fnStackBound [⟨fn.name, fn.as, fn.rs, tf⟩] ⟨fn.name, fn.as, fn.rs, tf⟩)
    (halign : baseAddr.toNat % 4 = 0) (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0) (hraOut : RaOutside32 baseAddr img.size ra)
    (hsmooth : Func.IsSmoothCT .portable WpEnvG.empty fn.body
      mkArgs mkMem valid funcPost srcPubLeak)
    {pub : Rv32SmoothPub SrcPub} {sec₁ sec₂ : Rv32SmoothSec SrcSec}
    (hv₁ : valid pub.srcPub sec₁.srcSec ∧
      MemEmb sec₁.m32 (mkMem pub.srcPub sec₁.srcSec) ∧
      Rv32ArgsIn sec₁.s.regs (mkArgs pub.srcPub sec₁.srcSec) ∧
      sec₁.s.regs.get .ra = ra ∧ sec₁.s.regs.get .sp = pub.sp0 ∧
      pub.sp0.toNat % 16 = 0 ∧ bound ≤ pub.sp0.toNat ∧
      (sec₁.s.dmem =⋆ Eq sec₁.m32 ⋆ Reserve bound pub.sp0 ⋆ R pub.srcPub sec₁.srcSec) ∧
      sec₁.s.dmem.inter sec₁.codeMem = ∅)
    (hv₂ : valid pub.srcPub sec₂.srcSec ∧
      MemEmb sec₂.m32 (mkMem pub.srcPub sec₂.srcSec) ∧
      Rv32ArgsIn sec₂.s.regs (mkArgs pub.srcPub sec₂.srcSec) ∧
      sec₂.s.regs.get .ra = ra ∧ sec₂.s.regs.get .sp = pub.sp0 ∧
      pub.sp0.toNat % 16 = 0 ∧ bound ≤ pub.sp0.toNat ∧
      (sec₂.s.dmem =⋆ Eq sec₂.m32 ⋆ Reserve bound pub.sp0 ⋆ R pub.srcPub sec₂.srcSec) ∧
      sec₂.s.dmem.inter sec₂.codeMem = ∅) :
    let init₁ : MachineState 32 :=
      ⟨{ sec₁.s with dmem := sec₁.s.dmem.union sec₁.codeMem },
       Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩
    let init₂ : MachineState 32 :=
      ⟨{ sec₂.s with dmem := sec₂.s.dmem.union sec₂.codeMem },
       Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩
    let ra64 := Int64.ofBitVec (ra.zeroExtend 64)
    (∃ st₁', ByteStepsCT .rv32im .zkt img baseAddr ⟨init₁, []⟩ st₁' ∧ st₁'.ms.pc = ra64) ∧
    (∃ st₂', ByteStepsCT .rv32im .zkt img baseAddr ⟨init₂, []⟩ st₂' ∧ st₂'.ms.pc = ra64) ∧
    (∀ st₁' st₂',
      ByteStepsCT .rv32im .zkt img baseAddr ⟨init₁, []⟩ st₁' → st₁'.ms.pc = ra64 →
      ByteStepsCT .rv32im .zkt img baseAddr ⟨init₂, []⟩ st₂' → st₂'.ms.pc = ra64 →
      st₁'.leak = st₂'.leak) := by
  have hct := compileRv32_preserves_isSmoothCT R hwf hreify hchk hnoStores hcomp himg hentry
    hboundEq halign hfit hraAlign hraOut hsmooth
  obtain ⟨he₁, he₂, hni⟩ := hct.noninterference_operational_total hv₁ hv₂ []
  exact ⟨he₁, he₂, fun st₁' st₂' hs₁ hp₁ hs₂ hp₂ => (hni st₁' st₂' hs₁ hp₁ hs₂ hp₂).1⟩

/-! ## 5. End-to-End Instantiations on Verified RV32IM Byte Images -/

section ExamplesInstantiation

open LeanQbe.T.Rv32.Examples

/-! ### 5.1 `ctMemEqual32Bytes` (`ct_memequal32`, `ct.pdf` §8.1) -/

/-- Exact public byte-level `Zkt` leakage trace of `ctMemEqual32Bytes`: depends strictly on
`(baseAddr, sp0, ra, xPtr, yPtr, n)` and has ZERO dependence on secret arrays `xs, ys`. -/
noncomputable def ctMemEqual32Rv32PubLeak (baseAddr sp0 ra : BitVec 32)
    (xPtr yPtr : BitVec 64) (n : Nat) : Kraken.RISCV.CT.LeakTrace 32 :=
  rv32ByteLeakTransform ctMemEqual32Prog "ctMemEqual32" baseAddr sp0 ra
    (ctMemEqual32PubLeak xPtr yPtr n)

/-- Explicit-predictor byte-level CT + functional correctness for `ctMemEqual32Bytes`. -/
theorem ctMemEqual32_byteHasPubLeakAt
    (baseAddr ra : BitVec 32)
    (R : CtMemEqual32Pub → CtMemEqual32Sec → Mem 32 → Prop)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + ctMemEqual32Bytes.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr ctMemEqual32Bytes.size ra) :
    ByteHasPubLeakAt
      (Pub := Rv32SmoothPub CtMemEqual32Pub) (Sec := Rv32SmoothSec CtMemEqual32Sec)
      .rv32im .zkt ctMemEqual32Bytes baseAddr
      (fun _ => Int64.ofBitVec (ra.zeroExtend 64))
      (fun _ sec =>
        ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
         Int64.ofBitVec (baseAddr.zeroExtend 64)⟩)
      (fun pub sec =>
        CtMemEqual32Valid pub.srcPub sec.srcSec ∧
        MemEmb sec.m32 sec.srcSec.m ∧
        Rv32ArgsIn (as := [i64, i64, i32]) sec.s.regs
          (pub.srcPub.xPtr, pub.srcPub.yPtr, BitVec.ofNat 32 pub.srcPub.n, ()) ∧
        sec.s.regs.get .ra = ra ∧
        sec.s.regs.get .sp = pub.sp0 ∧
        pub.sp0.toNat % 16 = 0 ∧
        ctMemEqual32StackBound ≤ pub.sp0.toNat ∧
        (sec.s.dmem =⋆
          Eq sec.m32 ⋆ Reserve ctMemEqual32StackBound pub.sp0 ⋆ R pub.srcPub sec.srcSec) ∧
        sec.s.dmem.inter sec.codeMem = ∅)
      (fun pub sec ms' =>
        ms'.data.regs.get .a0 = (if sec.srcSec.xs == sec.srcSec.ys then 1#32 else 0#32) ∧
        Rv32Restored sec.s.regs ms'.data.regs ∧
        ∃ d' m32',
          ms'.data.dmem = d'.union sec.codeMem ∧
          d'.inter sec.codeMem = ∅ ∧
          MemEmb m32' sec.srcSec.m ∧
          (d' =⋆ Eq m32' ⋆ Reserve ctMemEqual32StackBound pub.sp0 ⋆ R pub.srcPub sec.srcSec))
      (fun pub => ctMemEqual32Rv32PubLeak baseAddr pub.sp0 ra
        pub.srcPub.xPtr pub.srcPub.yPtr pub.srcPub.n) := by
  have hraw := compileRv32_hasPubLeakAt (fn := ctMemEqual32Fn) (tf := ctMemEqual32Flat)
    (entryOff := 0) (bound := ctMemEqual32StackBound)
    R ctMemEqual32Fn_wf rfl ctMemEqual32_checkMod rfl ctMemEqual32_compile_ok
    ctMemEqual32_checkImage ctMemEqual32_entryOff rfl
    halign hfit hraAlign hraOut ctMemEqual32_isSmoothCT
  refine ⟨hraw.1, fun pub sec k₀ hv => ?_⟩
  have hev := hraw.2 pub sec k₀ hv
  rw [BitVec.add_zero] at hev
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st' ⟨hpc, ⟨d', ⟨ret0, ⟨⟩⟩, m32', m64', hdmem', hdisj', hemb', ⟨hretEq, hmEq⟩,
    ⟨ha0, _⟩, hrest', hd'⟩, hlk⟩
  dsimp only [CtMemEqual32Post, Rv32ValHolds] at hretEq hmEq ha0
  subst hmEq; subst hretEq
  exact ⟨hpc, ⟨ha0, hrest', d', m32', hdmem', hdisj', hemb', hd'⟩, hlk⟩

/-- **Headline `ct_memequal32` Byte-Level Constant-Time & Functional Theorem
(`ctMemEqual32_byteIsConstantTimeAt`, `<= std3`):**
proves BOTH `a0 = if xs == ys then 1#32 else 0#32` AND `ByteIsConstantTimeAt .rv32im .zkt` on the
concrete verified RV32IM machine-code image `ctMemEqual32Bytes`. -/
theorem ctMemEqual32_byteIsConstantTimeAt
    (baseAddr ra : BitVec 32)
    (R : CtMemEqual32Pub → CtMemEqual32Sec → Mem 32 → Prop)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + ctMemEqual32Bytes.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr ctMemEqual32Bytes.size ra) :
    ByteIsConstantTimeAt
      (Pub := Rv32SmoothPub CtMemEqual32Pub) (Sec := Rv32SmoothSec CtMemEqual32Sec)
      .rv32im .zkt ctMemEqual32Bytes baseAddr
      (fun _ => Int64.ofBitVec (ra.zeroExtend 64))
      (fun _ sec =>
        ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
         Int64.ofBitVec (baseAddr.zeroExtend 64)⟩)
      (fun pub sec =>
        CtMemEqual32Valid pub.srcPub sec.srcSec ∧
        MemEmb sec.m32 sec.srcSec.m ∧
        Rv32ArgsIn (as := [i64, i64, i32]) sec.s.regs
          (pub.srcPub.xPtr, pub.srcPub.yPtr, BitVec.ofNat 32 pub.srcPub.n, ()) ∧
        sec.s.regs.get .ra = ra ∧
        sec.s.regs.get .sp = pub.sp0 ∧
        pub.sp0.toNat % 16 = 0 ∧
        ctMemEqual32StackBound ≤ pub.sp0.toNat ∧
        (sec.s.dmem =⋆
          Eq sec.m32 ⋆ Reserve ctMemEqual32StackBound pub.sp0 ⋆ R pub.srcPub sec.srcSec) ∧
        sec.s.dmem.inter sec.codeMem = ∅)
      (fun pub sec ms' =>
        ms'.data.regs.get .a0 = (if sec.srcSec.xs == sec.srcSec.ys then 1#32 else 0#32) ∧
        Rv32Restored sec.s.regs ms'.data.regs ∧
        ∃ d' m32',
          ms'.data.dmem = d'.union sec.codeMem ∧
          d'.inter sec.codeMem = ∅ ∧
          MemEmb m32' sec.srcSec.m ∧
          (d' =⋆ Eq m32' ⋆ Reserve ctMemEqual32StackBound pub.sp0 ⋆ R pub.srcPub sec.srcSec)) :=
  ⟨_, ctMemEqual32_byteHasPubLeakAt baseAddr ra R halign hfit hraAlign hraOut⟩

/-! ### 5.2 `addMul32Bytes` (`a * b + c` with ALL THREE arithmetic operands secret!) -/

/-- Secret inputs to `addMul32`: all three 32-bit operands `(a, b, c)` and heap `m`. -/
structure AddMul32Sec where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  m : Mem 64

/-- Source SmoothCT specification for `addMul32Fn.body`: zero branches, zero memory accesses,
public leakage `[.retFn]`. -/
theorem addMul32_isSmoothCT :
    Func.IsSmoothCT (Pub := Unit) (Sec := AddMul32Sec) .portable WpEnvG.empty addMul32Fn.body
      (fun _ sec => (sec.a, sec.b, sec.c, ()))
      (fun _ sec => sec.m)
      (fun _ _ => True)
      (fun _ sec rets m' => rets.1 = sec.a * sec.b + sec.c ∧ m' = sec.m)
      (fun _ => [.retFn]) := by
  intro _ ⟨a, b, c, m⟩ tr₀ _
  change wpGen (ObsSem.ctDefault .portable) WpEnvG.empty _ _
    (addMul32Body Val (ContG LeanQbe.T.CT.LeakTrace) (a, b, c, ())) m tr₀
  dsimp only [addMul32Body, wpGen, ObsSem.ctDefault, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2,
    Ty.hasFloat, OpCode.leakEvents]
  exact ⟨⟨rfl, rfl⟩, by simp⟩

/-- **Headline `addMul32` Byte-Level Constant-Time & Functional Theorem
(`addMul32_byteIsConstantTimeAt`, `<= std3`):**
under RISC-V `Zkt`, `addMul32Bytes` computes `a0 = a * b + c` while leaking strictly
`(baseAddr, sp0, ra)` — zero dependence on secret `(a, b, c)`. -/
theorem addMul32_byteIsConstantTimeAt
    (baseAddr ra : BitVec 32)
    (R : AddMul32Sec → Mem 32 → Prop)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + addMul32Bytes.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr addMul32Bytes.size ra) :
    ByteIsConstantTimeAt
      (Pub := Rv32SmoothPub Unit) (Sec := Rv32SmoothSec AddMul32Sec)
      .rv32im .zkt addMul32Bytes baseAddr
      (fun _ => Int64.ofBitVec (ra.zeroExtend 64))
      (fun _ sec =>
        ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
         Int64.ofBitVec (baseAddr.zeroExtend 64)⟩)
      (fun pub sec =>
        MemEmb sec.m32 sec.srcSec.m ∧
        Rv32ArgsIn (as := [i32, i32, i32]) sec.s.regs
          (sec.srcSec.a, sec.srcSec.b, sec.srcSec.c, ()) ∧
        sec.s.regs.get .ra = ra ∧
        sec.s.regs.get .sp = pub.sp0 ∧
        pub.sp0.toNat % 16 = 0 ∧
        addMul32StackBound ≤ pub.sp0.toNat ∧
        (sec.s.dmem =⋆ Eq sec.m32 ⋆ Reserve addMul32StackBound pub.sp0 ⋆ R sec.srcSec) ∧
        sec.s.dmem.inter sec.codeMem = ∅)
      (fun pub sec ms' =>
        ms'.data.regs.get .a0 = sec.srcSec.a * sec.srcSec.b + sec.srcSec.c ∧
        Rv32Restored sec.s.regs ms'.data.regs ∧
        ∃ d' m32',
          ms'.data.dmem = d'.union sec.codeMem ∧
          d'.inter sec.codeMem = ∅ ∧
          MemEmb m32' sec.srcSec.m ∧
          (d' =⋆ Eq m32' ⋆ Reserve addMul32StackBound pub.sp0 ⋆ R sec.srcSec)) := by
  have hraw := compileRv32_hasPubLeakAt (fn := addMul32Fn) (tf := addMul32Flat)
    (entryOff := 0) (bound := addMul32StackBound)
    (fun _ sec => R sec) addMul32Fn_wf rfl addMul32_checkMod rfl addMul32_compile_ok
    addMul32_checkImage addMul32_entryOff rfl
    halign hfit hraAlign hraOut addMul32_isSmoothCT
  refine ⟨fun pub => rv32ByteLeakTransform addMul32Prog addMul32Fn.name baseAddr pub.sp0 ra
      [.retFn],
    ⟨hraw.1, fun pub sec k₀ hv => ?_⟩⟩
  have hev := hraw.2 pub sec k₀ ⟨trivial, hv⟩
  rw [BitVec.add_zero] at hev
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st' ⟨hpc, ⟨d', ⟨ret0, ⟨⟩⟩, m32', m64', hdmem', hdisj', hemb', ⟨hretEq, hmEq⟩,
    ⟨ha0, _⟩, hrest', hd'⟩, hlk⟩
  dsimp only [Rv32ValHolds] at ha0
  subst hmEq; subst hretEq
  exact ⟨hpc, ⟨ha0, hrest', d', m32', hdmem', hdisj', hemb', hd'⟩, hlk⟩

/-! ### 5.3 `sumArray32Bytes` (`xs.foldl (· + ·) 0#32` over secret array elements `xs`!) -/

/-- Public inputs to `sumArray32`: base pointer `arrPtr` and element count `len`. -/
structure SumArray32Pub where
  arrPtr : BitVec 32
  len    : Nat

/-- Secret inputs to `sumArray32`: the 32-bit word array `xs` and memory `m`. -/
structure SumArray32Sec where
  xs : List (BitVec 32)
  m  : Mem 64

/-- Public source leakage trace suffix of `sumArray32` from index `k` with `rem` elements left. -/
def sumArray32LoopLeak (arrPtr : BitVec 32) : Nat → Nat → LeanQbe.T.CT.LeakTrace
  | _, 0 => [.branch false, .retFn]
  | k, rem + 1 =>
    .branch true ::
    .load i32 (arrPtr.zeroExtend 64 + BitVec.ofNat 64 (4 * k)) ::
    sumArray32LoopLeak arrPtr (k + 1) rem

/-- Full public source leakage trace of `sumArray32(arrPtr, len)` (independent of `xs`). -/
def sumArray32PubLeak (arrPtr : BitVec 32) (len : Nat) : LeanQbe.T.CT.LeakTrace :=
  sumArray32LoopLeak arrPtr 0 len

private theorem wpGen_loop1_sum {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {rs ts : List Ty}
    {Q : PostG W rs} {X : XPostG W}
    (body : ContG W ts → Tup Val ts → Expr Val (ContG W) rs)
    (init : ContG W ts → Expr Val (ContG W) rs)
    (I : Nat → Tup Val ts → Mem 64 → W → Prop)
    (hstep : ∀ J : ContG W ts, ∀ n xs m w,
      (∀ n' xs' m' w', n' < n → I n' xs' m' w' → J xs' m' w') →
      I n xs m w → wpGen S Γ Q X (body J xs) m w)
    {m : Mem 64} {w : W}
    (hinit : ∀ J : ContG W ts, (∀ n xs m w, I n xs m w → J xs m w) →
      wpGen S Γ Q X (init J) m w) :
    wpGen S Γ Q X (loop1 body init) m w := by
  intro (J, ()) ⟨hJ, _⟩
  apply hinit J
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs m' w' hI
    exact hJ xs m' w'
      (hstep J n xs m' w' (fun n' xs' m'' w'' hlt hI' => ih n' hlt xs' m'' w'' hI') hI)

private theorem sumArray32_elemAddr_ct (arrPtr : BitVec 32) {k : Nat}
    (hk : arrPtr.toNat + 4 * k < 2 ^ 32) :
    (arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64 =
      arrPtr.zeroExtend 64 + BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  have hshl : (BitVec.ofNat 32 k <<< ((2#32).toNat % 32)).toNat = 4 * k := by
    change ((BitVec.ofNat 32 k) <<< 2).toNat = 4 * k
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), show k <<< 2 = 4 * k by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hadd32 : (arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).toNat =
      arrPtr.toNat + 4 * k := by
    rw [BitVec.toNat_add, hshl, Nat.mod_eq_of_lt hk]
  rw [BitVec.toNat_setWidth, hadd32]
  simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : arrPtr.toNat + 4 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : arrPtr.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : arrPtr.toNat + 4 * k < 2 ^ 64)]

/-- Source SmoothCT specification for `sumArray32Fn.body`: sums secret `xs` while emitting public
leakage `sumArray32PubLeak pub.arrPtr pub.len` independent of `xs`. -/
theorem sumArray32_isSmoothCT :
    Func.IsSmoothCT (Pub := SumArray32Pub) (Sec := SumArray32Sec)
      .portable WpEnvG.empty sumArray32Fn.body
      (fun pub _ => (pub.arrPtr, BitVec.ofNat 32 pub.len, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.xs.length = pub.len ∧
        pub.arrPtr.toNat + 4 * pub.len < 2 ^ 32 ∧
        ∃ R64, sec.m =⋆ array (t := i32) (pub.arrPtr.zeroExtend 64) sec.xs ⋆ R64)
      (fun _ sec rets m' => rets.1 = sec.xs.foldl (· + ·) 0#32 ∧ m' = sec.m)
      (fun pub => sumArray32PubLeak pub.arrPtr pub.len) := by
  rintro ⟨arrPtr, len⟩ ⟨xs, m⟩ tr₀ ⟨hlen_eq, hbound, R64, hmem⟩
  dsimp only at hlen_eq hbound hmem
  change wpGen (ObsSem.ctDefault .portable) WpEnvG.empty _ _
    (sumArray32Body Val (ContG LeanQbe.T.CT.LeakTrace) (arrPtr, BitVec.ofNat 32 len, ())) m tr₀
  dsimp only [sumArray32Body]
  have hlen32 : len < 2 ^ 32 := by omega
  refine wpGen_loop1_sum (ts := [i32, i32]) _ _
    (fun rem (iv, acc, ()) m' tr =>
      m' = m ∧ ∃ k : Nat, k ≤ len ∧ rem = len - k ∧
        iv = BitVec.ofNat 32 k ∧
        tr ++ sumArray32LoopLeak arrPtr k rem = tr₀ ++ sumArray32PubLeak arrPtr len ∧
        (xs.drop k).foldl (· + ·) acc = xs.foldl (· + ·) 0#32)
    ?_ ?_
  · rintro J rem ⟨iv, acc, ⟨⟩⟩ m' tr hJ ⟨hmEq, k, hk_le, rfl, rfl, htr, hfold⟩
    subst m'
    change wpGen (ObsSem.ctDefault .portable) WpEnvG.empty _ _
      (.jnz (.var ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 len))) _ _) m (tr ++ [])
    rw [List.append_nil]
    change (((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 len) = true → _) ∧
            ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 len) = false → _))
    have hk_toNat : (BitVec.ofNat 32 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlen_toNat : (BitVec.ofNat 32 len).toNat = len := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen32]
    constructor
    · intro hlt_true
      have hk_lt : k < len := by simpa [BitVec.ult, hk_toNat, hlen_toNat] using hlt_true
      have hk_xs : k < xs.length := by omega
      have hrem_eq : len - k = (len - (k + 1)) + 1 := by omega
      change wpGen (ObsSem.ctDefault .portable) WpEnvG.empty _ _ _ m
        ((((tr ++ [.branch ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 len))]) ++ []) ++ []) ++ [])
      rw [hlt_true]; simp only [List.append_nil]
      have haddr := sumArray32_elemAddr_ct arrPtr (k := k) (by omega)
      have hload : loadVal m i32
          ((arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64) =
          some xs[k] := by
        rw [haddr]; exact loadVal_array (t := i32) (by decide) hk_xs hmem
      refine ⟨xs[k], hload, ?_⟩
      change J (BitVec.ofNat 32 k + 1#32, acc + xs[k], ()) m
        ((((tr ++ [.branch true]) ++ [.load i32 _]) ++ []) ++ [])
      simp only [List.append_nil]
      dsimp only [Arg.val, lift2]
      rw [haddr]
      have hsucc : BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 32)]
      have htr' :
          ((tr ++ [.branch true]) ++
            [.load i32 (arrPtr.zeroExtend 64 + BitVec.ofNat 64 (4 * k))]) ++
            sumArray32LoopLeak arrPtr (k + 1) (len - (k + 1)) =
          tr₀ ++ sumArray32PubLeak arrPtr len := by
        rw [hrem_eq] at htr
        simpa [sumArray32LoopLeak, List.append_assoc] using htr
      have hfold' : (xs.drop (k + 1)).foldl (· + ·) (acc + xs[k]) = xs.foldl (· + ·) 0#32 := by
        rw [← List.foldl_cons, ← List.drop_eq_getElem_cons hk_xs]; exact hfold
      exact hJ (len - (k + 1)) (BitVec.ofNat 32 k + 1#32, acc + xs[k], ()) m _
        (by omega) ⟨rfl, k + 1, by omega, rfl, hsucc, htr', hfold'⟩
    · intro hlt_false
      have hk_eq : k = len := by
        have hnot : ¬ k < len := by simpa [BitVec.ult, hk_toNat, hlen_toNat] using hlt_false
        omega
      subst k
      change (acc = xs.foldl (· + ·) 0#32 ∧ m = m) ∧
        ((tr ++ [.branch ((BitVec.ofNat 32 len).ult (BitVec.ofNat 32 len))]) ++ [.retFn]) =
          tr₀ ++ sumArray32PubLeak arrPtr len
      rw [hlt_false]
      simp only [Nat.sub_self, sumArray32LoopLeak] at htr
      have hdrop : xs.drop len = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop, List.foldl_nil] at hfold
      exact ⟨⟨hfold, rfl⟩, by simpa [List.append_assoc] using htr⟩
  · intro J hJ
    change J (0#32, 0#32, ()) m tr₀
    exact hJ len (0#32, 0#32, ()) m tr₀ ⟨rfl, 0, Nat.zero_le _, by simp, rfl, rfl, rfl⟩

/-- **Headline `sumArray32` Byte-Level Constant-Time & Functional Theorem
(`sumArray32_byteIsConstantTimeAt`, `<= std3`):**
`sumArray32Bytes` computes `a0 = xs.foldl (· + ·) 0#32` while leaking strictly
`(baseAddr, sp0, ra, arrPtr, len)` — zero dependence on secret array elements `xs`. -/
theorem sumArray32_byteIsConstantTimeAt
    (baseAddr ra : BitVec 32)
    (R : SumArray32Pub → SumArray32Sec → Mem 32 → Prop)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + sumArray32Bytes.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr sumArray32Bytes.size ra) :
    ByteIsConstantTimeAt
      (Pub := Rv32SmoothPub SumArray32Pub) (Sec := Rv32SmoothSec SumArray32Sec)
      .rv32im .zkt sumArray32Bytes baseAddr
      (fun _ => Int64.ofBitVec (ra.zeroExtend 64))
      (fun _ sec =>
        ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
         Int64.ofBitVec (baseAddr.zeroExtend 64)⟩)
      (fun pub sec =>
        (sec.srcSec.xs.length = pub.srcPub.len ∧
         pub.srcPub.arrPtr.toNat + 4 * pub.srcPub.len < 2 ^ 32 ∧
         ∃ R64, sec.srcSec.m =⋆
           array (t := i32) (pub.srcPub.arrPtr.zeroExtend 64) sec.srcSec.xs ⋆ R64) ∧
        MemEmb sec.m32 sec.srcSec.m ∧
        Rv32ArgsIn (as := [i32, i32]) sec.s.regs
          (pub.srcPub.arrPtr, BitVec.ofNat 32 pub.srcPub.len, ()) ∧
        sec.s.regs.get .ra = ra ∧
        sec.s.regs.get .sp = pub.sp0 ∧
        pub.sp0.toNat % 16 = 0 ∧
        sumArray32StackBound ≤ pub.sp0.toNat ∧
        (sec.s.dmem =⋆
          Eq sec.m32 ⋆ Reserve sumArray32StackBound pub.sp0 ⋆ R pub.srcPub sec.srcSec) ∧
        sec.s.dmem.inter sec.codeMem = ∅)
      (fun pub sec ms' =>
        ms'.data.regs.get .a0 = sec.srcSec.xs.foldl (· + ·) 0#32 ∧
        Rv32Restored sec.s.regs ms'.data.regs ∧
        ∃ d' m32',
          ms'.data.dmem = d'.union sec.codeMem ∧
          d'.inter sec.codeMem = ∅ ∧
          MemEmb m32' sec.srcSec.m ∧
          (d' =⋆ Eq m32' ⋆ Reserve sumArray32StackBound pub.sp0 ⋆ R pub.srcPub sec.srcSec)) := by
  have hraw := compileRv32_hasPubLeakAt (fn := sumArray32Fn) (tf := sumArray32Flat)
    (entryOff := 0) (bound := sumArray32StackBound)
    R sumArray32Fn_wf rfl sumArray32_checkMod rfl sumArray32_compile_ok
    sumArray32_checkImage sumArray32_entryOff rfl
    halign hfit hraAlign hraOut sumArray32_isSmoothCT
  refine ⟨fun pub => rv32ByteLeakTransform sumArray32Prog sumArray32Fn.name baseAddr pub.sp0 ra
      (sumArray32PubLeak pub.srcPub.arrPtr pub.srcPub.len),
    ⟨hraw.1, fun pub sec k₀ hv => ?_⟩⟩
  have hev := hraw.2 pub sec k₀ hv
  rw [BitVec.add_zero] at hev
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st' ⟨hpc, ⟨d', ⟨ret0, ⟨⟩⟩, m32', m64', hdmem', hdisj', hemb', ⟨hretEq, hmEq⟩,
    ⟨ha0, _⟩, hrest', hd'⟩, hlk⟩
  dsimp only [Rv32ValHolds] at ha0
  subst hmEq; subst hretEq
  exact ⟨hpc, ⟨ha0, hrest', d', m32', hdmem', hdisj', hemb', hd'⟩, hlk⟩

end ExamplesInstantiation

/-! ## 6. Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'LeanQbe.T.Rv32.stepCT_implies_byteStepCT' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stepCT_implies_byteStepCT

/-- info: 'LeanQbe.T.Rv32.compileRv32_byteSemCT_sound_framed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileRv32_byteSemCT_sound_framed

/-- info: 'LeanQbe.T.Rv32.compileRv32_admitsLeakTransformRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileRv32_admitsLeakTransformRel

/-- info: 'LeanQbe.T.Rv32.compileRv32_preserves_isSmoothCT' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileRv32_preserves_isSmoothCT

/-- info: 'LeanQbe.T.Rv32.ctMemEqual32_byteIsConstantTimeAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ctMemEqual32_byteIsConstantTimeAt

/-- info: 'LeanQbe.T.Rv32.addMul32_byteIsConstantTimeAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms addMul32_byteIsConstantTimeAt

/-- info: 'LeanQbe.T.Rv32.sumArray32_byteIsConstantTimeAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sumArray32_byteIsConstantTimeAt

end LeanQbe.T.Rv32

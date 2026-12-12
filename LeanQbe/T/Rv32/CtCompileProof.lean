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

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.CT
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

public section

/-! ## 1. Deterministic Public Leakage Transformer (`pubRunTrace`, `rv32ByteLeakTransform`) -/

/-- Map directive-level `.execPc pc` fetch markers to byte-level 4-byte `.fetch pc32 4` events,
preserving all operand, memory, branch, and indirect-jump leakage events verbatim. -/
@[expose] def hostEventToByte (e : Kraken.RISCV.CT.LeakEvent 32) : Kraken.RISCV.CT.LeakEvent 32 :=
  match e with
  | .execPc pc => .fetch (pc.toBitVec.setWidth 32) 4
  | other      => other

/-- Map a directive-level `LeakTrace 32` to its corresponding byte-level `LeakTrace 32`. -/
@[expose] def hostTraceToByte (tr : Kraken.RISCV.CT.LeakTrace 32) : Kraken.RISCV.CT.LeakTrace 32 :=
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
@[expose] noncomputable def pubRunTrace [Host] (ps₀ : PubState)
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
@[expose] noncomputable def rv32ByteLeakTransform (p : Program) (fnName : String)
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

/-! ## 2. Host-to-ByteSem Constant-Time Bridge -/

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

/-- Generic `[i32]`-return, entry-offset-0 specialization of `compileRv32_hasPubLeakAt` shared by
`ctMemEqual32`, `addMul32`, and `sumArray32`. -/
private theorem compileRv32_i32_byteHasPubLeakAt
    {SrcPub SrcSec : Type} {fn : Fn} (hrs : fn.rs = [i32])
    {tf : TFlat fn.rs} {prog : Program} {img : ByteArray}
    {entries : List (String × Nat)} {bound : Nat}
    {baseAddr ra : BitVec 32}
    {mkArgs : SrcPub → SrcSec → Tup Val fn.as}
    {mkMem : SrcPub → SrcSec → Mem 64}
    {valid : SrcPub → SrcSec → Prop}
    {retVal : SrcPub → SrcSec → BitVec 32}
    {srcPubLeak : SrcPub → LeanQbe.T.CT.LeakTrace}
    (R : SrcPub → SrcSec → Mem 32 → Prop)
    (hwf : fn.Wf)
    (hreify : reifyFunc fn.body = tf)
    (hchk : checkTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = true)
    (hnoStores : noStoresFlat tf = true)
    (hcomp : compileTFlatModule [⟨fn.name, fn.as, fn.rs, tf⟩] = some prog)
    (himg : checkRv32Image prog img entries = true)
    (hentry : lookupOffset entries fn.name = some 0)
    (hboundEq : bound = fnStackBound [⟨fn.name, fn.as, fn.rs, tf⟩] ⟨fn.name, fn.as, fn.rs, tf⟩)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hsmooth : Func.IsSmoothCT .portable WpEnvG.empty fn.body mkArgs mkMem valid
      (fun pub sec rets m' => (hrs ▸ rets).1 = retVal pub sec ∧ m' = mkMem pub sec) srcPubLeak) :
    ByteHasPubLeakAt
      (Pub := Rv32SmoothPub SrcPub) (Sec := Rv32SmoothSec SrcSec)
      .rv32im .zkt img baseAddr
      (fun _ => Int64.ofBitVec (ra.zeroExtend 64))
      (fun _ sec =>
        ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
         Int64.ofBitVec (baseAddr.zeroExtend 64)⟩)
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
        ms'.data.regs.get .a0 = retVal pub.srcPub sec.srcSec ∧
        Rv32Restored sec.s.regs ms'.data.regs ∧
        ∃ d' m32',
          ms'.data.dmem = d'.union sec.codeMem ∧
          d'.inter sec.codeMem = ∅ ∧
          MemEmb m32' (mkMem pub.srcPub sec.srcSec) ∧
          (d' =⋆ Eq m32' ⋆ Reserve bound pub.sp0 ⋆ R pub.srcPub sec.srcSec))
      (fun pub => rv32ByteLeakTransform prog fn.name baseAddr pub.sp0 ra
        (srcPubLeak pub.srcPub)) := by
  have hraw := compileRv32_hasPubLeakAt (entryOff := 0) (bound := bound)
    R hwf hreify hchk hnoStores hcomp himg hentry hboundEq halign hfit hraAlign hraOut hsmooth
  refine ⟨hraw.1, fun pub sec k₀ hv => ?_⟩
  have hev := hraw.2 pub sec k₀ hv
  rw [BitVec.add_zero] at hev
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st' ⟨hpc, ⟨d', rets, m32', m64', hdmem', hdisj', hemb', ⟨hretEq, hmEq⟩,
    hrets', hrest', hd'⟩, hlk⟩
  subst hmEq
  have ha0 : st'.ms.data.regs.get .a0 = retVal pub.srcPub sec.srcSec :=
    (show ∀ {rs} (hrs' : rs = [i32]) (r : Tup Val rs),
        Rv32RetsIn st'.ms.data.regs r → (hrs' ▸ r).1 = retVal pub.srcPub sec.srcSec →
        st'.ms.data.regs.get .a0 = retVal pub.srcPub sec.srcSec from by
      rintro _ rfl ⟨ret0, ⟨⟩⟩ ⟨ha0, _⟩ rfl; exact ha0) hrs rets hrets' hretEq
  exact ⟨hpc, ⟨ha0, hrest', d', m32', hdmem', hdisj', hemb', hd'⟩, hlk⟩

/-! ### 5.1 `ctMemEqual32Bytes` (`ct_memequal32`, `ct.pdf` §8.1) -/

/-- Exact public byte-level `Zkt` leakage trace of `ctMemEqual32Bytes`: depends strictly on
`(baseAddr, sp0, ra, xPtr, yPtr, n)` and has ZERO dependence on secret arrays `xs, ys`. -/
@[expose] noncomputable def ctMemEqual32Rv32PubLeak (baseAddr sp0 ra : BitVec 32)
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
        pub.srcPub.xPtr pub.srcPub.yPtr pub.srcPub.n) :=
  compileRv32_i32_byteHasPubLeakAt (fn := ctMemEqual32Fn) rfl R ctMemEqual32Fn_wf
    ctMemEqual32_toTFlat ctMemEqual32_checkMod rfl ctMemEqual32_compile_ok
    ctMemEqual32_checkImage ctMemEqual32_entryOff rfl
    halign hfit hraAlign hraOut ctMemEqual32_isSmoothCT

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

/-! ### 5.2 `addMul32Bytes` & `sumArray32Bytes` -/

abbrev AddMul32Sec := LeanQbe.T.Rv32.Examples.AddMul32Sec
abbrev SumArray32Pub := LeanQbe.T.Rv32.Examples.SumArray32Pub
abbrev SumArray32Sec := LeanQbe.T.Rv32.Examples.SumArray32Sec
abbrev sumArray32LoopLeak := LeanQbe.T.Rv32.Examples.sumArray32LoopLeak
abbrev sumArray32PubLeak := LeanQbe.T.Rv32.Examples.sumArray32PubLeak

theorem addMul32_isSmoothCT :
    Func.IsSmoothCT (Pub := Unit) (Sec := AddMul32Sec) .portable WpEnvG.empty addMul32Fn.body
      (fun _ sec => (sec.a, sec.b, sec.c, ()))
      (fun _ sec => sec.m)
      (fun _ _ => True)
      (fun _ sec rets m' => rets.1 = sec.a * sec.b + sec.c ∧ m' = sec.m)
      (fun _ => [.retFn]) :=
  LeanQbe.T.Rv32.Examples.addMul32_isSmoothCT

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
      (fun pub => sumArray32PubLeak pub.arrPtr pub.len) :=
  LeanQbe.T.Rv32.Examples.sumArray32_isSmoothCT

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
  have hraw := compileRv32_i32_byteHasPubLeakAt (fn := addMul32Fn)
    (bound := addMul32StackBound) rfl (fun _ sec => R sec)
    addMul32Fn_wf addMul32_toTFlat addMul32_checkMod rfl addMul32_compile_ok
    addMul32_checkImage addMul32_entryOff rfl
    halign hfit hraAlign hraOut addMul32_isSmoothCT
  exact ⟨_, hraw.1, fun pub sec k₀ hv => hraw.2 pub sec k₀ ⟨trivial, hv⟩⟩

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
          (d' =⋆ Eq m32' ⋆ Reserve sumArray32StackBound pub.sp0 ⋆ R pub.srcPub sec.srcSec)) :=
  ⟨_, compileRv32_i32_byteHasPubLeakAt (fn := sumArray32Fn) rfl R sumArray32Fn_wf
    sumArray32_toTFlat sumArray32_checkMod rfl sumArray32_compile_ok
    sumArray32_checkImage sumArray32_entryOff rfl
    halign hfit hraAlign hraOut sumArray32_isSmoothCT⟩

end ExamplesInstantiation

end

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

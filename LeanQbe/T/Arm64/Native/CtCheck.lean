module

public import LeanQbe.T.Arm64.Native.CtOpSound
public import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 Decidable Constant-Time Checker & `byteSem` Soundness (`Arm64.Native.CtCheck`)

Post-compilation translation validation of AArch64 machine programs (`<= std3`, `0` edits to
existing compiler passes):

1. `ctOpClean` / `ctDirClean` / `ctOpCleanProg`: extends `Arm64.Native.AbiClean` (`no x18 writes`)
   by rejecting variable-latency `SDIV`/`UDIV`, indirect `BR`, `.lit (.addr _)`, and non-label
   branch/direct-call targets; permits `BLR` (validated under `ctCheckProgInd` with `.pub` target
   register and declared `indTargets`, and rejected by `ctCheckProg` where `indTargets = []`).
2. `checkWalk` / `checkFn` / `ctCheckProg` (+ untrusted `inferCtFnSpec` helper): decidable,
   kernel-fast (`t_kernel_rfl`) static taint validator over `CtEnv`.
3. `arm64_byteSem_constantTime_of_ctCheck` & `arm64_conforming_constantTime_of_ctCheck`: proves
   any two `byteSem` executions starting in low-equivalent / conforming states emit the **exact
   same hardware `LeakTrace`** (`tr₁ = tr₂`), even when `hostOf base` appends literal-pool
   `.byteArray` padding after `cert.code` (`code <+: h.prog`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Std.ExtHashMap
open Kraken (Labels)
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Constant-Time Instruction Cleanliness (`ctOpClean`) -/

/-- Constant-time opcode cleanliness on every `Kraken.AArch64.Operation` constructor:
extends `opClean` by rejecting `SDIV`/`UDIV`, indirect `BR`, `.lit (.addr _)`, and non-label
branch/direct-call targets (while allowing `BLR`, gated by `ctCheckProgInd` + `indTargets`). -/
@[expose] public def ctOpClean {w : RegWidth} (op : Operation w) : Bool :=
  opClean op &&
  match op with
  | .SDIV .. | .UDIV .. | .BR .. => false
  | .BLR .. => true
  | .LDR _ s | .LDRSW _ s =>
      match s with | .addr _ => true | .lit l => match l with | .addr _ => false | .pool _ => true
  | .B t | .B_cond _ t | .BL t | .CBZ _ t | .CBNZ _ t | .TBZ _ _ t | .TBNZ _ _ t =>
      (branchTargetLabel t).isSome
  | .LDP .. | .LDPSW .. | .LDRB .. | .LDRH .. | .LDURB .. | .LDURH .. | .LDRSB .. | .LDRSH ..
  | .STR .. | .STP .. | .STRB .. | .STRH .. | .ADD_e .. | .SUB_e .. | .AND_i .. | .ORR_i ..
  | .EOR_i .. | .LDURSW .. | .SMULH .. | .UMULH .. | .SMADDL .. | .UMADDL .. | .SMSUBL ..
  | .UMSUBL .. | .REV32 .. | .ADR .. | .ADRP .. | .LDUR .. | .LDURSB .. | .LDURSH ..
  | .ADD_s .. | .ADDS_e .. | .ADDS_s .. | .SUB_s .. | .SUBS_e .. | .SUBS_s .. | .ADC ..
  | .ADCS .. | .SBC .. | .SBCS .. | .MADD .. | .MSUB .. | .AND_s .. | .ANDS_i .. | .ANDS_s ..
  | .ORR_s .. | .ORN_s .. | .EOR_s .. | .EON_s .. | .BIC_s .. | .BICS_s .. | .BFM ..
  | .SBFM .. | .UBFM .. | .CLZ .. | .CLS .. | .RBIT .. | .REV .. | .REV16 .. | .EXTR ..
  | .MOVZ .. | .MOVK .. | .MOVN .. | .LSLV .. | .LSRV .. | .ASRV .. | .RORV .. | .CSEL ..
  | .CSINC .. | .CSINV .. | .CSNEG .. | .STUR .. | .STURB .. | .STURH .. | .CCMP_reg ..
  | .CCMP_imm .. | .CCMN_reg .. | .CCMN_imm .. | .RET .. | .NOP | .PRFM ..
  | .DMB _ | .DSB _ | .ISB => true

/-- Constant-time cleanliness for a single AArch64 Kraken directive. -/
@[expose] public def ctDirClean : Arm64Dir → Bool
  | .instr i => ctOpClean i.operation
  | .label _ => true
  | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => false

/-- Decidable whole-program constant-time opcode cleanliness predicate. -/
@[expose] public def ctOpCleanProg (prog : List Arm64Dir) : Bool := prog.all ctDirClean

public theorem ctOpClean_implies_opClean {w : RegWidth} (op : Operation w)
    (h : ctOpClean op = true) : opClean op = true :=
  (Bool.and_eq_true _ _).mp h |>.1
#assert_std3 ctOpClean_implies_opClean

public theorem ctOpCleanProg_implies_abiClean (prog : List Arm64Dir)
    (h : ctOpCleanProg prog = true) : abiClean prog = true := by
  rw [abiClean_iff_forall]; intro d hd
  have hclean : ctDirClean d = true := (List.all_eq_true.mp h) d hd
  cases d with
  | label _ => rfl
  | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => exact absurd hclean Bool.false_ne_true
  | instr i => exact ctOpClean_implies_opClean i.operation hclean
#assert_std3 ctOpCleanProg_implies_abiClean

/-! ## 2. Whole-Program Decidable Checker & Invariant Inference Helper -/

@[expose] public def isLabelDir : Kraken.Label → Arm64Dir → Bool := isLabelDirGen
@[expose] public def findLabelIdx : List Arm64Dir → Kraken.Label → Option Nat := findLabelIdxGen

/-- Construct the post-`BL` `CtEnv` in the caller after `callee` returns (`SP` & caller stack
slots preserved; `X0..X30` and `NZCV` taken from `calPost`). -/
@[expose] public def postCallEnv (envBefore calPost : CtEnv) : CtEnv :=
  { gpr := calPost.gpr, sp := envBefore.sp, flags := calPost.flags, slots := envBefore.slots }

/-- Register subsumption at `BL` entry: `X30` is overwritten with `.retAddr` by `BL`; all other
`XReg`s and `flags` must subsume `calEntry`. -/
@[expose] public def leCallEntry (envBefore calEntry : CtEnv) : Bool :=
  allXRegs.all (fun r =>
    if r == .X30 then calEntry.gpr .X30 == .retAddr
    else Taint.le (envBefore.gpr r) (calEntry.gpr r) && (calEntry.gpr r).isFrameIndep) &&
  Taint.le envBefore.flags calEntry.flags

/-- Least upper bound of two `CtEnv`s (untrusted helper for `inferCtFnSpec`). -/
@[expose] public def CtEnv.join (a b : CtEnv) : CtEnv :=
  { gpr := fun r => Taint.join (a.gpr r) (b.gpr r)
    sp := Taint.join a.sp b.sp
    flags := Taint.join a.flags b.flags
    slots := joinSlots a.slots b.slots }

/-- Pure computable AArch64 configuration for the arch-parametric constant-time checker. -/
@[expose, reducible] public def arm64CtCheckCfg : CtCheckCfg Instr ConstExpr CtEnv where
  dirClean := ctDirClean
  slots := CtEnv.slots
  slotInFrame := CtEnv.slotInFrame
  le := CtEnv.le
  leRegsOnly := CtEnv.leRegsOnly
  join := CtEnv.join
  checkInstr := ctCheckInstr
  postCallEnv := postCallEnv
  checkCall := fun fn calSpec spOff envBefore =>
    decide (spOff.toInt ≤ 0) &&
    decide (calSpec.frameBound + (-spOff.toInt).toNat ≤ fn.frameBound) &&
    (envBefore.sp == .spRel spOff) &&
    envBefore.slots.all (fun p => decide (spOff.toInt ≤ p.1.toInt)) &&
    leCallEntry envBefore calSpec.entryEnv &&
    allXRegs.all (fun r => (calSpec.postEnv.gpr r).isFrameIndep) &&
    (calSpec.entryEnv.sp == .spRel 0) &&
    (calSpec.entryEnv.slots == [])

@[expose] public def checkWalk := checkWalkGen arm64CtCheckCfg
@[expose] public def checkFn := checkFnGen arm64CtCheckCfg
@[expose] public def ctCheckProg := ctCheckProgGen arm64CtCheckCfg
@[expose] public def ctCheckProgInd := ctCheckProgIndGen arm64CtCheckCfg
@[expose] public def mergeLabelEnv := mergeLabelEnvGen CtEnv.join
@[expose] public def inferWalkAux := inferWalkAuxGen arm64CtCheckCfg

/-- Untrusted multi-pass forward abstract-interpretation helper producing a `CtFnSpec`. -/
@[expose] public def inferCtFnSpec (scrSizes : List Nat) (callees : List CtFnSpec)
    (prog : List Arm64Dir) (name : Kraken.Label) (entryEnv postEnv : CtEnv)
    (frameBound : Nat := 256) (passes : Nat := 4) : CtFnSpec :=
  inferCtFnSpecGen arm64CtCheckCfg scrSizes callees prog name entryEnv postEnv frameBound passes

/-! ## 3. Whole-Program Multi-Step Constant-Time Soundness -/

private theorem host_addrOf_succ_instr {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    {k : Nat} {ins : Instr}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hpk : h.prog[k]? = some (.instr ins)) :
    @Host.addrOf h (k + 1) = @Host.addrOf h k + Int64.ofNat 4 := by
  have hsz4 := instr_size_eq_4_of_loaded hload hpk
  have hcProg : (Kraken.Executable.program (@Host.exe h))[k]? =
      some { directive := .instr ins, size := 4 } := by
    have := @Host.exe_getElem? h k; rw [hpk] at this; simpa [hsz4] using this
  exact Kraken.Executable.addrOf_succ (@Host.exe h) hcProg

private theorem nonSpLowEq_weaken_same {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {e₁ e₂ : CtEnv} {d₁ d₂ : MachineData}
    (hle : e₁.leRegsOnly e₂ = true) (h : NonSpLowEq sp₀ scrBases curRa e₁ d₁ d₂) :
    NonSpLowEq sp₀ scrBases curRa e₂ d₁ d₂ := by
  unfold CtEnv.leRegsOnly at hle; simp only [Bool.and_eq_true, List.all_eq_true] at hle
  obtain ⟨hgpr, hfl⟩ := hle
  exact ⟨h.1, fun r => (h.2.1 r).mono (hgpr r (mem_allXRegs r)),
    fun hp => h.2.2 (Taint.isPub_of_le hfl hp)⟩

public noncomputable abbrev arm64CtCheckOps :=
  mkKrakenCtCheckOps MachineData.dmem byteStepCT CtLowEq
    (fun sp₀ scrBases curRa postEnv d₁ d₂ =>
      d₁.regs.SP.toBitVec = sp₀ ∧ d₂.regs.SP.toBitVec = sp₀ ∧
      NonSpLowEq sp₀ scrBases curRa postEnv d₁ d₂)
    (Arm64V2CodeLoaded ArmXmlKrakenDecodeRel)
    (fun img h => img.text.size < 2 ^ 63 ∧ noLitAddrProg h.prog = true)
    @Host.prog @Host.addrOf
    (fun h lbl => @Labels.label! (Kraken.Executable.labels (@Host.exe h)) lbl)

private theorem arm64CtCheckSound : CtCheckSound 0 arm64CtCheckCfg arm64CtCheckOps where
  hPcMk := fun _ _ => rfl
  hDataMk := fun _ _ => rfl
  hLowEqMono := ctLowEq_mono
  hLabelsUnique := fun hload hi hj => hload.labels_unique _ _ _ hi hj
  hLabelAddr := fun {img baseAddr h lbl j} hload hpk => by
    letI : _root_.Host := h
    dsimp only [arm64CtCheckOps]
    have hlblEq :
        (Kraken.Executable.labels (@Host.exe h) : Labels) = (inferInstance : Labels) := rfl
    rw [hlblEq, @Host.label!_eq_addrOf_of_unique h hload.labels_unique lbl j hpk]
    exact (addrOf_succ_label_of_exe (@Host.exe_getElem? h) hpk).symm
  hAddrSuccLabel := fun _ hpk => addrOf_succ_label_of_exe (@Host.exe_getElem? _) hpk
  hAddrNeRa := fun {img baseAddr ra h k ins} hload hra hpk => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    have hprogLen : (Kraken.Executable.program (@Host.exe h)).length = h.prog.length := by
      simp [Host.exe, Kraken.Layout.apply]
    have hcProg : (Kraken.Executable.program (@Host.exe h))[k]? =
        some { directive := .instr ins, size := 4 } := by
      have := @Host.exe_getElem? h k; rw [hpk] at this; simpa [hsz4] using this
    exact addrOf_ne_ra_of_pos_dir hload.layout_start hload.fits_addr
      (by rw [hprogLen]; exact hload.text_size_eq.symm) hra hcProg (by decide)
  hEntryAddr := fun {img baseAddr h lbl off k} hload hent hpk => by
    letI : _root_.Host := h
    dsimp only [arm64CtCheckOps]
    have hlbl := (hload.entry_label_eq hent).1
    rw [← hlbl, @Host.label!_eq_addrOf_of_unique h hload.labels_unique lbl k hpk]
    exact (addrOf_succ_label_of_exe (@Host.exe_getElem? h) hpk).symm
  hStep := fun {img baseAddr h k ins env res spTop sp₀ depthOff scrBufs curRa frameBound
      st₁ st₂ st₁' st₂' tr₁ tr₂}
      hload hclean hpk hpc₁ hpc₂ hspEq hdepth hdisjScr hslotsIn hlow hci hstep1 hstep2 => by
    letI : _root_.Host := h
    dsimp only [arm64CtCheckOps] at hpc₁ hpc₂ hstep1 hstep2 ⊢
    have halign := baseAlign_of_byteStepCT_at_instr hload hpk hpc₁ hstep1
    unfold byteStepCT byteStepCTCore at hstep1 hstep2
    dsimp only at hstep1 hstep2
    rw [stepB_eq_instr_interp_of_loaded hload hclean.1 halign hclean.2 hpk hpc₁] at hstep1
    rw [stepB_eq_instr_interp_of_loaded hload hclean.1 halign hclean.2 hpk hpc₂] at hstep2
    rw [← hpc₁.trans hpc₂.symm] at hstep2
    obtain ⟨htrEq, hpost⟩ := ctCheckInstr_sound hspEq hdepth hdisjScr hslotsIn hlow hci
      ⟨st₁.pc, st₁.pc + Int64.ofNat 4⟩ hstep1 hstep2
    have hnextPc : st₁.pc + Int64.ofNat 4 = @Host.addrOf h (k + 1) := by
      rw [hpc₁, host_addrOf_succ_instr hload hpk]
    refine ⟨htrEq, ?_⟩
    cases res with
    | fall env' =>
      rcases hpost with ⟨hp1, hp2, hlow', hsin', hpres⟩
      exact ⟨hp1.trans hnextPc, hp2.trans hnextPc, hlow', hsin', hpres⟩
    | jump tgt env' => exact hpost
    | branch tgt envT envF =>
      rcases hpost with ⟨⟨hp1, hp2, hlowT, _⟩ | ⟨hp1, hp2, hlowF, hsinF⟩, hpres⟩
      · exact ⟨Or.inl ⟨hp1, hp2, hlowT⟩, hpres⟩
      · exact ⟨Or.inr ⟨hp1.trans hnextPc, hp2.trans hnextPc, hlowF, hsinF⟩, hpres⟩
    | ret envAtRet =>
      rcases hpost with ⟨rfl, hp1, hp2, hsp1, hsp2, hnr, hdm1, hdm2⟩
      exact ⟨hp1, hp2, fun _ hle => ⟨hsp1, hsp2, nonSpLowEq_weaken_same hle hnr⟩,
        by rw [hdm1, hdm2]; exact CallerStackPres.refl _ _ _ _⟩
    | call callee spOff envBefore =>
      intro fn calSpec hcallChk hfbEq
      subst hfbEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcallChk
      obtain ⟨⟨⟨⟨⟨⟨⟨hspLe, hfbLe⟩, hspBef⟩, hslotGe⟩, hleCall⟩, hPostIndep⟩, hcalSp⟩,
        hcalSlots⟩ := hcallChk
      rcases hpost with ⟨rfl, hp1, hp2, hsp1, hsp2, hlr1, hlr2, hgprCall, hflCall, hdm1, hdm2⟩
      rw [hnextPc] at hlr1 hlr2
      let calSp₀ := sp₀ + spOff.toBitVec
      let calRa := @Host.addrOf h (k + 1)
      unfold leCallEntry at hleCall
      simp only [Bool.and_eq_true, List.all_eq_true] at hleCall
      obtain ⟨hleGpr, hleFl⟩ := hleCall
      have hcalLow : CtLowEq calSp₀ (scrBufs.map Prod.fst) calRa calSpec.entryEnv
          st₁'.data st₂'.data := by
        refine ⟨fun r => ?_, ?_, fun hp => hflCall (Taint.isPub_of_le hleFl hp),
          by rw [hdm1, hdm2]; exact hlow.2.2.2.1, fun off hp => ?_⟩
        · have hr := hleGpr r (mem_allXRegs r)
          by_cases h30 : r = .X30
          · subst h30; simp only [xreg_beq_self, ↓reduceIte, beq_iff_eq] at hr
            rw [hr]; exact ⟨hlr1, hlr2⟩
          · simp only [xreg_beq_false h30, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hr
            exact ((hgprCall r h30).mono hr.1).frameIndep hr.2
        · rw [hcalSp]; simp [TaintVal, hsp1, hsp2, calSp₀]
        · unfold CtEnv.lookupSlot at hp; rw [hcalSlots] at hp; cases hp
      refine ⟨by omega, hp1, hp2, hcalLow, hslotsIn, fun ret₁ ret₂ hretPost hretPres => ?_⟩
      rcases hretPost with ⟨hretSp1, hretSp2, hretNr⟩
      have hpostLow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
          (postCallEnv envBefore calSpec.postEnv) ret₁ ret₂ :=
        ⟨fun r => (hretNr.2.1 r).frameIndep (hPostIndep r (mem_allXRegs r)),
         by unfold postCallEnv; dsimp only; rw [hspBef]; exact ⟨hretSp1, hretSp2⟩,
         hretNr.2.2, hretNr.1,
         slotEq_of_call_callerStackPres (topHi := 0) hspEq hdepth.2 (fun q hq => by
           have hge := hslotGe q hq; have hsin := hslotsIn q hq
           simp only [CtEnv.slotInFrame, decide_eq_true_eq] at hsin; omega)
           (fun sOff _ => by rw [hdm1, hdm2]; exact hlow.2.2.2.2 sOff) hretPres⟩
      exact ⟨hpostLow, by
        rw [← hdm1, ← hdm2]; exact fun k a ha1 ha2 hk => hretPres k a (by omega) ha2 hk⟩
    | callInd spOff envBefore =>
      rcases hpost with ⟨rfl, hpcEq, hsp1, hsp2, hlr1, hlr2, hgprCall, hflCall, hdm1, hdm2⟩
      refine ⟨hpcEq, fun fn calSpec hcallChk hfbEq => ?_⟩
      subst hfbEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcallChk
      obtain ⟨⟨⟨⟨⟨⟨⟨hspLe, hfbLe⟩, hspBef⟩, hslotGe⟩, hleCall⟩, hPostIndep⟩, hcalSp⟩,
        hcalSlots⟩ := hcallChk
      rw [hnextPc] at hlr1 hlr2
      let calSp₀ := sp₀ + spOff.toBitVec
      let calRa := @Host.addrOf h (k + 1)
      unfold leCallEntry at hleCall
      simp only [Bool.and_eq_true, List.all_eq_true] at hleCall
      obtain ⟨hleGpr, hleFl⟩ := hleCall
      have hcalLow : CtLowEq calSp₀ (scrBufs.map Prod.fst) calRa calSpec.entryEnv
          st₁'.data st₂'.data := by
        refine ⟨fun r => ?_, ?_, fun hp => hflCall (Taint.isPub_of_le hleFl hp),
          by rw [hdm1, hdm2]; exact hlow.2.2.2.1, fun off hp => ?_⟩
        · have hr := hleGpr r (mem_allXRegs r)
          by_cases h30 : r = .X30
          · subst h30; simp only [xreg_beq_self, ↓reduceIte, beq_iff_eq] at hr
            rw [hr]; exact ⟨hlr1, hlr2⟩
          · simp only [xreg_beq_false h30, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hr
            exact ((hgprCall r h30).mono hr.1).frameIndep hr.2
        · rw [hcalSp]; simp [TaintVal, hsp1, hsp2, calSp₀]
        · unfold CtEnv.lookupSlot at hp; rw [hcalSlots] at hp; cases hp
      refine ⟨by omega, hcalLow, fun ret₁ ret₂ hretPost hretPres => ?_⟩
      rcases hretPost with ⟨hretSp1, hretSp2, hretNr⟩
      have hpostLow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
          (postCallEnv envBefore calSpec.postEnv) ret₁ ret₂ :=
        ⟨fun r => (hretNr.2.1 r).frameIndep (hPostIndep r (mem_allXRegs r)),
         by unfold postCallEnv; dsimp only; rw [hspBef]; exact ⟨hretSp1, hretSp2⟩,
         hretNr.2.2, hretNr.1,
         slotEq_of_call_callerStackPres (topHi := 0) hspEq hdepth.2 (fun q hq => by
           have hge := hslotGe q hq; have hsin := hslotsIn q hq
           simp only [CtEnv.slotInFrame, decide_eq_true_eq] at hsin; omega)
           (fun sOff _ => by rw [hdm1, hdm2]; exact hlow.2.2.2.2 sOff) hretPres⟩
      exact ⟨hpostLow, by
        rw [← hdm1, ← hdm2]; exact fun k a ha1 ha2 hk => hretPres k a (by omega) ha2 hk⟩

/-- Prefix-generalized AArch64 `byteSem` Constant-Time Theorem with public-target `BLR`
(`ctCheckProgInd` + per-step trace discipline `StepsCTInd`). -/
public theorem arm64_byteSem_constantTime_of_ctCheckInd_prefix
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host} {code : List Arm64Dir}
    {scrBufs : List (BitVec 64 × List UInt8)} {fns : List CtFnSpec} {fn : CtFnSpec}
    {sp₀ : BitVec 64} {off : Nat}
    (hpref : code <+: h.prog)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : noLitAddrProg h.prog = true)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hdisjScr : StackScrDisjoint sp₀ scrBufs)
    (hct : ctCheckProgInd (scrBufs.map (fun b => b.2.length)) fns code = true)
    (hfnMem : fn ∈ fns)
    (hent : img.entry? fn.name = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂)
    (hsteps₁ : StepsCTInd arm64CtCheckCfg arm64CtCheckOps img baseAddr h code
      (scrBufs.map (fun b => b.2.length)) fns ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ :=
  byteSem_constantTime_of_ctCheckInd_prefix_gen arm64CtCheckSound hpref hload ⟨hsz, hno⟩ hraOut
    hdisjScr hct hfnMem hent hlow hsteps₁ hsteps₂
#assert_std3 arm64_byteSem_constantTime_of_ctCheckInd_prefix

/-- Prefix-generalized AArch64 `byteSem` Constant-Time Theorem (`code <+: h.prog`, handling
trailing literal-pool `.byteArray` directives in `h.prog` automatically). -/
public theorem arm64_byteSem_constantTime_of_ctCheck_prefix
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host} {code : List Arm64Dir}
    {scrBufs : List (BitVec 64 × List UInt8)} {fns : List CtFnSpec} {fn : CtFnSpec}
    {sp₀ : BitVec 64} {off : Nat}
    (hpref : code <+: h.prog)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : noLitAddrProg h.prog = true)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hdisjScr : StackScrDisjoint sp₀ scrBufs)
    (hct : ctCheckProg (scrBufs.map (fun b => b.2.length)) fns code = true)
    (hfnMem : fn ∈ fns)
    (hent : img.entry? fn.name = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂)
    (hsteps₁ : ByteStepsCT img baseAddr ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ :=
  byteSem_constantTime_of_ctCheck_prefix_gen arm64CtCheckSound hpref hload ⟨hsz, hno⟩ hraOut
    hdisjScr hct hfnMem hent hlow hsteps₁ hsteps₂
#assert_std3 arm64_byteSem_constantTime_of_ctCheck_prefix

/-- **Top-level AArch64 `byteSem` Constant-Time Security Theorem**:
If `h.prog` passes `ctCheckProg` with entry function spec `fn ∈ fns`, then any two `byteSem`
executions (`ByteStepsCT`) starting from `fn.name` in low-equivalent states (`CtLowEq` with
stack-scratch disjointness) emit the **exact same hardware `LeakTrace`** (`tr₁ = tr₂`). -/
public theorem arm64_byteSem_constantTime_of_ctCheck
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    {scrBufs : List (BitVec 64 × List UInt8)} {fns : List CtFnSpec} {fn : CtFnSpec}
    {sp₀ : BitVec 64} {off : Nat}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : noLitAddrProg h.prog = true)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hdisjScr : StackScrDisjoint sp₀ scrBufs)
    (hct : ctCheckProg (scrBufs.map (fun b => b.2.length)) fns h.prog = true)
    (hfnMem : fn ∈ fns)
    (hent : img.entry? fn.name = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂)
    (hsteps₁ : ByteStepsCT img baseAddr ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ :=
  arm64_byteSem_constantTime_of_ctCheck_prefix (List.prefix_refl _) hload hsz hno hraOut hdisjScr
    hct hfnMem hent hlow hsteps₁ hsteps₂
#assert_std3 arm64_byteSem_constantTime_of_ctCheck

/-! ## 4. Bridge from `Arm64ConformingCall` & `HostsImage` -/

/-- Derive `StackScrDisjoint` directly from any `Arm64ConformingCall`'s `mem_sep` invariant. -/
public theorem stackScrDisjoint_of_arm64ConformingCall
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {R : Mem 64 → Prop}
    (hconf : Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R) :
    StackScrDisjoint s.regs.SP.toBitVec scrBufs :=
  stackScrDisjoint_of_arena_sep hconf.mem_sep fun _ hm _ hlo hhi =>
    mem_stackRegion_of_neg_off hm hlo hhi
#assert_std3 stackScrDisjoint_of_arm64ConformingCall

/-- Two `Arm64ConformingCall`s with identical input buffer layout (`SameBufLayout`), identical
`scrBufs`, `SP`, `ra`, callee-saved GPRs (`X19..X29`), and caller-frame domain satisfy `CtLowEq`
at `CtEnv.ofNativeAbi abi`. -/
public theorem ctLowEq_of_arm64ConformingCalls
    {img : CodeImage} {baseAddr ra : Int64} {abi : NativeAbi} {ins₁ ins₂ : NativeInputs}
    {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    {s₁ s₂ : MachineData} {R₁ R₂ : Mem 64 → Prop}
    (hconf₁ : Arm64ConformingCall img baseAddr abi ins₁ inBufs₁ scrBufs s₁ ra maxNativeStack R₁)
    (hconf₂ : Arm64ConformingCall img baseAddr abi ins₂ inBufs₂ scrBufs s₂ ra maxNativeStack R₂)
    (hlay : SameBufLayout inBufs₁ inBufs₂)
    (hsp : s₂.regs.SP.toBitVec = s₁.regs.SP.toBitVec)
    (hcs : ∀ r ∈ ([.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] : List XReg),
      (s₁.regs.getXReg r).toBitVec = (s₂.regs.getXReg r).toBitVec)
    (hRdom : ∀ m₁ m₂, R₁ m₁ → R₂ m₂ → MemDomEq m₁ m₂) :
    CtLowEq s₁.regs.SP.toBitVec (scrBufs.map Prod.fst) ra (CtEnv.ofNativeAbi abi) s₁ s₂ := by
  let sp₀ := s₁.regs.SP.toBitVec
  have hargTv : ∀ (i : Nat) (h6 : i < 6),
      TaintVal sp₀ (scrBufs.map Prod.fst) ra (nativeArgTaint abi i)
        (arm64Machine.abi.argAt ⟨i, h6⟩ s₁) (arm64Machine.abi.argAt ⟨i, h6⟩ s₂) :=
    conforming_arg_taintVal hconf₁ hconf₂ hlay
  have hra1 : s₁.regs.X30.toBitVec = ra.toBitVec := by
    have h : s₁.regs.X30 = ra.toUInt64 := hconf₁.stack_pre.1; rw [h]; rfl
  have hra2 : s₂.regs.X30.toBitVec = ra.toBitVec := by
    have h : s₂.regs.X30 = ra.toUInt64 := hconf₂.stack_pre.1; rw [h]; rfl
  unfold CtLowEq
  refine ⟨fun r => ?_, (by dsimp only [CtEnv.ofNativeAbi, TaintVal]; simp [hsp]),
    (fun hp => by cases hp), ?_, (fun _ hp => by cases hp)⟩
  · cases r with
    | X0 => exact hargTv 0 (by decide) | X1 => exact hargTv 1 (by decide)
    | X2 => exact hargTv 2 (by decide) | X3 => exact hargTv 3 (by decide)
    | X4 => exact hargTv 4 (by decide) | X5 => exact hargTv 5 (by decide)
    | X19 | X20 | X21 | X22 | X23 | X24 | X25 | X26 | X27 | X28 | X29 => exact hcs _ (by simp)
    | X30 => exact ⟨hra1, hra2⟩
    | X6 | X7 | X8 | X9 | X10 | X11 | X12 | X13 | X14 | X15 | X16 | X17 | X18 => trivial
  · have hm₂ : ((arenaMem inBufs₂ ⋆ arenaMem scrBufs) ⋆
        region (sp₀ - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆ R₂) s₂.dmem := by
      have h : ((arenaMem inBufs₂ ⋆ arenaMem scrBufs) ⋆
          region (s₂.regs.SP.toBitVec - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆ R₂)
          s₂.dmem := hconf₂.mem_sep
      rwa [hsp] at h
    exact conforming_mem_domEq hlay (fun _ _ => region_domEq _ _) hRdom hconf₁.mem_sep hm₂
#assert_std3 ctLowEq_of_arm64ConformingCalls

public theorem scrSizes_eq_of_matchesScratch {scrBufs : List (BitVec 64 × List UInt8)}
    {scratch : ScratchSpec} (hm : ArenaMatchesScratch scrBufs scratch) :
    scrBufs.map (fun b => b.2.length) = scratch.toList :=
  scrSizes_eq_of_matchesScratch_gen hm
#assert_std3 scrSizes_eq_of_matchesScratch

/-- End-to-end `HostsImage` + `Arm64ConformingCall` Constant-Time Theorem on `byteSem`:
checked once on `code` (e.g. `cert.code`) with `abi.scratch.toList` via `t_kernel_rfl`! -/
public theorem arm64_conforming_constantTime_of_ctCheck
    {img : CodeImage} {code : List Arm64Dir} {hostOf : Int64 → _root_.Host}
    {abi : NativeAbi} {fns : List CtFnSpec} {fn : CtFnSpec}
    (hsz : img.text.size < 2 ^ 63)
    (hhost : HostsImage img code hostOf)
    (hnoLit : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf base).prog = true)
    (hct : ctCheckProg abi.scratch.toList fns code = true)
    (hfnMem : fn ∈ fns)
    (henv : fn.entryEnv = CtEnv.ofNativeAbi abi)
    {baseAddr ra : Int64} (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} (hent : img.entry? fn.name = some off)
    {ins₁ ins₂ : NativeInputs} {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    {s₁ s₂ : MachineData} {R₁ R₂ : Mem 64 → Prop}
    (hconf₁ : Arm64ConformingCall img baseAddr abi ins₁ inBufs₁ scrBufs s₁ ra maxNativeStack R₁)
    (hconf₂ : Arm64ConformingCall img baseAddr abi ins₂ inBufs₂ scrBufs s₂ ra maxNativeStack R₂)
    (hlay : SameBufLayout inBufs₁ inBufs₂)
    (hsp : s₂.regs.SP.toBitVec = s₁.regs.SP.toBitVec)
    (hcs : ∀ r ∈ ([.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] : List XReg),
      (s₁.regs.getXReg r).toBitVec = (s₂.regs.getXReg r).toBitVec)
    (hRdom : ∀ m₁ m₂, R₁ m₁ → R₂ m₂ → MemDomEq m₁ m₂)
    {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hsteps₁ : ByteStepsCT img baseAddr ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ :=
  conforming_constantTime_of_ctCheck_gen (M := arm64Machine) arm64CtCheckSound hhost
    (fun b hf => ⟨hsz, hnoLit b hf⟩) hct hfnMem henv hfit hent hconf₁
    (stackScrDisjoint_of_arm64ConformingCall hconf₁)
    (ctLowEq_of_arm64ConformingCalls hconf₁ hconf₂ hlay hsp hcs hRdom) hsteps₁ hsteps₂
#assert_std3 arm64_conforming_constantTime_of_ctCheck

end LeanQbe.T.Arm64.Native

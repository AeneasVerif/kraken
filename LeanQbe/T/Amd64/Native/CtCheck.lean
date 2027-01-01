module

public import LeanQbe.T.Amd64.Native.CtInstrSound
public import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Decidable Constant-Time Checker & `byteSem` Soundness (`Amd64.Native.CtCheck`)

Post-compilation translation validation of x86-64 machine programs (`<= std3`, `0` edits to
existing compiler passes, zero `opGroup`):

1. `ctOpClean` / `ctAvxOpClean` / `ctDirClean` / `ctOpCleanProg`: extends `AbiClean` by
   rejecting variable-latency `div`/`idiv`, indirect `jmp`, memory-indirect `call`, and non-label
   relative jump/call targets; permits register-indirect `call *%reg` (gated by `ctCheckProgInd`
   with `.pub` target register and declared `indTargets`, and rejected by `ctCheckProg`).
2. `checkWalk` / `checkFn` / `ctCheckProg` (+ untrusted `inferCtFnSpec` helper): decidable,
   kernel-fast (`t_kernel_rfl`) static taint validator over `CtEnv`.
3. `x64_byteSem_constantTime_of_ctCheck` & `x64_conforming_constantTime_of_ctCheck`: proves
   any two `byteSem` executions starting in low-equivalent / conforming states emit the **exact
   same hardware `LeakTrace`** (`tr₁ = tr₂`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open Kraken (Labels)
open Kraken.X64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Constant-Time Instruction Cleanliness (`ctOpClean`) -/

/-- Constant-time opcode cleanliness on every `Kraken.X64.Operation` constructor (no catch-all):
extends `opClean` by rejecting `div`/`idiv`, indirect `jmp`, memory-indirect `call`, and non-label
rel targets (while allowing register-indirect `call *%reg`, gated by `ctCheckProgInd`). -/
@[expose] public def ctOpClean {w : Width} : Operation w → Bool
  | .cld | .std | .cbw | .cwd | .movs _ | .stos _ | .div _ | .idiv _
  | .movbe .. | .bsf .. | .bsr .. | .bt .. | .bts .. | .btr .. | .btc .. | .xchg ..
  | .andn .. | .bextr .. | .blsi .. | .blsmsk .. | .blsr .. | .bzhi ..
  | .pdep .. | .pext .. | .jrcxz .. | .loop .. => false
  | .jmp (.reg _) | .jmp (.mem _) | .call (.mem _) => false
  | .call (.reg _) => true
  | .jmp (.rel c) | .call (.rel c) => (relTargetLabel c).isSome
  | .mov .. | .movsx .. | .movzx .. | .push .. | .pop .. | .setcc .. | .cmovcc ..
  | .lea .. | .add .. | .adc .. | .adcx .. | .adox .. | .inc .. | .dec .. | .neg ..
  | .sub .. | .sbb .. | .cmp .. | .mul .. | .mulx .. | .imul1 .. | .imul ..
  | .test .. | .and .. | .not .. | .or .. | .xor ..
  | .shl .. | .shr .. | .sar .. | .shld .. | .shrd .. | .rol .. | .ror ..
  | .rcl .. | .rcr .. | .bswap .. | .lzcnt .. | .tzcnt .. | .popcnt ..
  | .shlx .. | .shrx .. | .sarx .. | .rorx .. | .jcc ..
  | .ret | .nop | .prefetch .. => true

/-- Constant-time AVX opcode cleanliness: rejects ALL FP instructions (including AVX `f64`). -/
@[expose] public def ctAvxOpClean {w : AvxWidth} : AvxOperation w → Bool
  | .vaddsd .. | .vsubsd .. | .vmulsd .. | .vdivsd .. | .vsqrtsd ..
  | .vfmadd231sd .. | .vucomisd .. | .vcvtsi2sd .. | .vcvttsd2si ..
  | .vpand .. | .vpxor .. | .vpcmpeq .. | .vpsll ..
  | .vaddpd .. | .vsubpd .. | .vmulpd .. | .vfmadd231pd ..
  | .vbroadcastsd .. | .vcvtps2pd .. | .vunpcklpd .. | .vunpckhpd ..
  | .vinsertf128 .. | .vextractf128 ..
  | .vmovupd .. | .vpandq .. | .vpxorq .. | .vinsertf64x4 .. | .vextractf64x4 .. => false
  | .vpsrl .W32 _ _ (.imm8 _) => true
  | .vpsrl .. => false
  | op => avxOpClean op

public theorem ctAvxOpClean_implies_avxOpClean {w : AvxWidth} (op : AvxOperation w)
    (h : ctAvxOpClean op = true) : avxOpClean op = true := by
  cases op with
  | vpsrl n _ _ cnt =>
    cases n <;> cases cnt <;> first | rfl | exact absurd h Bool.false_ne_true
  | _ => first | exact h | exact absurd h Bool.false_ne_true
#assert_std3 ctAvxOpClean_implies_avxOpClean

/-- Constant-time cleanliness for a single x86-64 Kraken directive. -/
@[expose] public def ctDirClean : X64Dir → Bool
  | .instr (.regular _ _ op) => ctOpClean op
  | .instr (.avx _ _ op) => ctAvxOpClean op
  | .label _ => true
  | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => false

/-- Decidable whole-program constant-time opcode cleanliness predicate. -/
@[expose] public def ctOpCleanProg (prog : List X64Dir) : Bool := prog.all ctDirClean

public theorem ctOpClean_implies_opClean {w : Width} (op : Operation w)
    (h : ctOpClean op = true) : opClean op = true := by
  cases op <;> first | rfl | exact absurd h Bool.false_ne_true
#assert_std3 ctOpClean_implies_opClean

public theorem ctOpCleanProg_implies_abiClean (prog : List X64Dir)
    (h : ctOpCleanProg prog = true) : abiClean prog = true := by
  rw [abiClean_iff_forall]; intro d hd
  have hclean : ctDirClean d = true := (List.all_eq_true.mp h) d hd
  cases d with
  | label _ => rfl
  | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
    exact absurd hclean Bool.false_ne_true
  | instr ins =>
    cases ins with
    | regular _ _ op => exact ctOpClean_implies_opClean op hclean
    | avx _ _ op => exact ctAvxOpClean_implies_avxOpClean op hclean
#assert_std3 ctOpCleanProg_implies_abiClean

/-! ## 2. Whole-Program Decidable Checker & Invariant Inference Helper -/

@[expose] public def isLabelDir : Kraken.Label → X64Dir → Bool := isLabelDirGen
@[expose] public def findLabelIdx : List X64Dir → Kraken.Label → Option Nat := findLabelIdxGen

/-- Construct the post-call `CtEnv` in the caller after `callee` returns. -/
@[expose] public def postCallEnv (envBefore calPost : CtEnv) : CtEnv :=
  { gpr := fun r => if r == .rsp then envBefore.gpr .rsp else calPost.gpr r
    zmm := calPost.zmm, flags := calPost.flags, slots := envBefore.slots }

/-- Least upper bound of two `CtEnv`s (untrusted helper for `inferCtFnSpec`). -/
@[expose] public def CtEnv.join (a b : CtEnv) : CtEnv :=
  { gpr := fun r => Taint.join (a.gpr r) (b.gpr r)
    zmm := fun m => Taint.join (a.zmm m) (b.zmm m)
    flags := Taint.join a.flags b.flags
    slots := joinSlots a.slots b.slots }

/-- Pure computable x86-64 configuration for the arch-parametric constant-time checker. -/
@[expose, reducible] public def x64CtCheckCfg : CtCheckCfg Instr ConstExpr CtEnv where
  dirClean := ctDirClean
  slots := CtEnv.slots
  slotInFrame := CtEnv.slotInFrame
  le := CtEnv.le
  leRegsOnly := CtEnv.leRegsOnly
  join := CtEnv.join
  checkInstr := ctCheckInstr
  postCallEnv := postCallEnv
  checkCall := fun fn calSpec spOffAfterPush envBefore =>
    decide (spOffAfterPush.toInt ≤ 0) &&
    decide (calSpec.frameBound + (-spOffAfterPush.toInt).toNat ≤ fn.frameBound) &&
    (envBefore.gpr .rsp == .spRel (spOffAfterPush + 8)) &&
    envBefore.slots.all (fun p => decide (spOffAfterPush.toInt + 8 ≤ p.1.toInt)) &&
    envBefore.leRegsOnly calSpec.entryEnv &&
    allReg64s.all (fun r => r == .rsp ||
      (calSpec.entryEnv.gpr r).isFrameIndep && (calSpec.postEnv.gpr r).isFrameIndep) &&
    (calSpec.entryEnv.gpr .rsp == .spRel 0) &&
    (calSpec.entryEnv.slots == [(0, .retAddr)])

@[expose] public def checkWalk := checkWalkGen x64CtCheckCfg
@[expose] public def checkFn := checkFnGen x64CtCheckCfg
@[expose] public def ctCheckProg := ctCheckProgGen x64CtCheckCfg
@[expose] public def ctCheckProgInd := ctCheckProgIndGen x64CtCheckCfg
@[expose] public def mergeLabelEnv := mergeLabelEnvGen CtEnv.join
@[expose] public def inferWalkAux := inferWalkAuxGen x64CtCheckCfg

/-- Untrusted multi-pass forward abstract-interpretation helper producing a `CtFnSpec`. -/
@[expose] public def inferCtFnSpec (scrSizes : List Nat) (callees : List CtFnSpec)
    (prog : List X64Dir) (name : Kraken.Label) (entryEnv postEnv : CtEnv)
    (frameBound : Nat := 256) (passes : Nat := 4) : CtFnSpec :=
  inferCtFnSpecGen x64CtCheckCfg scrSizes callees prog name entryEnv postEnv frameBound passes

/-! ## 3. Whole-Program Multi-Step Constant-Time Soundness -/

private theorem host_addrOf_succ_instr {h : _root_.Host} {k : Nat} {ins : Instr}
    (hpk : h.prog[k]? = some (.instr ins)) :
    @Host.addrOf h (k + 1) = @Host.addrOf h k + Int64.ofNat (h.layout.size k) := by
  have hcProg : (Kraken.Executable.program (@Host.exe h))[k]? =
      some { directive := .instr ins, size := h.layout.size k } := by
    have := @Host.exe_getElem? h k; rwa [hpk] at this
  exact Kraken.Executable.addrOf_succ (@Host.exe h) hcProg

private theorem nonRspLowEq_weaken_gen {sp₀ sp₀' : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa curRa' : Int64} {e₁ e₂ : CtEnv} {d₁ d₂ : MachineData}
    (hle : e₁.leRegsOnly e₂ = true)
    (hframe : ∀ r : Reg64, r ≠ .rsp →
      TaintVal sp₀ scrBases curRa (e₂.gpr r) (d₁.regs.get64 r) (d₂.regs.get64 r) →
      TaintVal sp₀' scrBases curRa' (e₂.gpr r) (d₁.regs.get64 r) (d₂.regs.get64 r))
    (h : NonRspLowEq sp₀ scrBases curRa e₁ d₁ d₂) :
    NonRspLowEq sp₀' scrBases curRa' e₂ d₁ d₂ := by
  unfold CtEnv.leRegsOnly at hle; simp only [Bool.and_eq_true, List.all_eq_true] at hle
  obtain ⟨⟨hgpr, hzmm⟩, hfl⟩ := hle
  refine ⟨h.1, fun r hr => ?_,
    fun m hp => h.2.2.1 m (Taint.isPub_of_le (hzmm m (mem_allRegMms m)) hp),
    fun hp => h.2.2.2 (Taint.isPub_of_le hfl hp)⟩
  have hleR := hgpr r (mem_allReg64s r)
  simp only [reg64_beq_false hr, Bool.false_eq_true, ↓reduceIte] at hleR
  exact hframe r hr ((h.2.1 r hr).mono hleR)

public noncomputable abbrev x64CtCheckOps :=
  mkKrakenCtCheckOps MachineData.dmem byteStepCT CtLowEq
    (fun sp₀ scrBases curRa postEnv d₁ d₂ =>
      d₁.regs.get64 .rsp = sp₀ + 8#64 ∧ d₂.regs.get64 .rsp = sp₀ + 8#64 ∧
      NonRspLowEq sp₀ scrBases curRa postEnv d₁ d₂)
    (X64V2CodeLoaded XedKrakenDecodeRel) (fun _ h => noBareRelLabelProg h.prog = true)
    @Host.prog @Host.addrOf
    (fun h lbl => @Labels.label! (Kraken.Executable.labels (@Host.exe h)) lbl)

private theorem x64CtCheckSound : CtCheckSound 8 x64CtCheckCfg x64CtCheckOps where
  hPcMk := fun _ _ => rfl
  hDataMk := fun _ _ => rfl
  hLowEqMono := ctLowEq_mono
  hLabelsUnique := fun hload hi hj => hload.labels_unique _ _ _ hi hj
  hLabelAddr := fun {img baseAddr h lbl j} hload hpk => by
    letI : _root_.Host := h
    dsimp only [x64CtCheckOps]
    have hlblEq :
        (Kraken.Executable.labels (@Host.exe h) : Labels) = (inferInstance : Labels) := rfl
    rw [hlblEq, @Host.label!_eq_addrOf_of_unique h hload.labels_unique lbl j hpk]
    exact (addrOf_succ_label_of_exe (@Host.exe_getElem? h) hpk).symm
  hAddrSuccLabel := fun _ hpk => addrOf_succ_label_of_exe (@Host.exe_getElem? _) hpk
  hAddrNeRa := fun {img baseAddr ra h k ins} hload hra hpk => by
    have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
    have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
    rcases hload.refines_prog with ⟨htot, _, href⟩
    have hrefK := href k hklt; simp only [hdk] at hrefK
    have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
      unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
    have hprogLen : (Kraken.Executable.program (@Host.exe h)).length = h.prog.length := by
      simp [Host.exe, Kraken.Layout.apply]
    have hcProg : (Kraken.Executable.program (@Host.exe h))[k]? =
        some { directive := .instr ins, size := h.layout.size k } := by
      have := @Host.exe_getElem? h k; rwa [hpk] at this
    exact addrOf_ne_ra_of_pos_dir hload.layout_start hload.fits_addr
      (by rw [hprogLen]; exact htot.symm) hra hcProg (by have := hrefK.1; omega)
  hEntryAddr := fun {img baseAddr h lbl off k} hload hent hpk => by
    letI : _root_.Host := h
    dsimp only [x64CtCheckOps]
    have hlbl := (hload.entry_label_eq hent).1
    rw [← hlbl, @Host.label!_eq_addrOf_of_unique h hload.labels_unique lbl k hpk]
    exact (addrOf_succ_label_of_exe (@Host.exe_getElem? h) hpk).symm
  hStep := fun {img baseAddr h k ins env res spTop sp₀ depthOff scrBufs curRa frameBound
      st₁ st₂ st₁' st₂' tr₁ tr₂}
      hload hno hpk hpc₁ hpc₂ hspEq hdepth hdisjScr hslotsIn hlow hci hstep1 hstep2 => by
    letI : _root_.Host := h
    dsimp only [x64CtCheckOps] at hpc₁ hpc₂ hstep1 hstep2 ⊢
    unfold byteStepCT byteStepCTCore at hstep1 hstep2
    dsimp only at hstep1 hstep2
    rw [stepB_eq_instr_interp_of_loaded hload hno hpk hpc₁] at hstep1
    rw [stepB_eq_instr_interp_of_loaded hload hno hpk hpc₂] at hstep2
    rw [← hpc₁.trans hpc₂.symm] at hstep2
    obtain ⟨htrEq, hpost⟩ := ctCheckInstr_sound hspEq hdepth hdisjScr hslotsIn hlow hci
      ⟨st₁.pc, st₁.pc + Int64.ofNat (h.layout.size k)⟩ hstep1 hstep2
    have hnextPc : st₁.pc + Int64.ofNat (h.layout.size k) = @Host.addrOf h (k + 1) := by
      rw [hpc₁, host_addrOf_succ_instr hpk]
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
      exact ⟨hp1, hp2, fun _ hle => ⟨hsp1, hsp2, nonRspLowEq_weaken_gen hle (fun _ _ hv => hv) hnr⟩,
        by rw [hdm1, hdm2]; exact CallerStackPres.refl _ _ _ _⟩
    | call callee spOffAfter envBefore =>
      intro fn calSpec hcallChk hfbEq
      subst hfbEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcallChk
      obtain ⟨⟨⟨⟨⟨⟨⟨hspLe, hfbLe⟩, hrspBef⟩, hslotGe⟩, hleRegs⟩, hIndep⟩, hcalRsp⟩,
        hcalSlots⟩ := hcallChk
      rcases hpost with ⟨rfl, hp1, hp2, hsp1, hsp2, hload1, hload2, hnr, hpresCall, hslotsCall⟩
      rw [hnextPc] at hload1 hload2
      let calSp₀ := sp₀ + spOffAfter.toBitVec
      let calRa := @Host.addrOf h (k + 1)
      have hnrCal := nonRspLowEq_weaken_gen (sp₀' := calSp₀) (curRa' := calRa) hleRegs
        (fun r hr hv => by
          have hh := hIndep r (mem_allReg64s r)
          simp only [reg64_beq_false hr, Bool.false_or, Bool.and_eq_true] at hh
          exact hv.frameIndep hh.1) hnr
      have hcalLow : CtLowEq calSp₀ (scrBufs.map Prod.fst) calRa calSpec.entryEnv
          st₁'.data st₂'.data := by
        refine ⟨fun r => ?_, hnrCal.2.2.1, hnrCal.2.2.2, hnrCal.1, fun off hp => ?_⟩
        · by_cases hr : r = .rsp
          · subst hr; rw [hcalRsp]; simp [TaintVal, hsp1, hsp2, calSp₀]
          · exact hnrCal.2.1 r hr
        · unfold CtEnv.lookupSlot at hp ⊢; rw [hcalSlots] at hp ⊢
          simp only [List.find?_cons] at hp ⊢
          by_cases h0 : (0 : Int64) == off
          · simp only [h0] at hp ⊢; have h0e := beq_iff_eq.mp h0; subst h0e
            let raInt := Int.ofBytes (Int.toBytes 8 calRa.toBitVec.toInt)
            refine ⟨raInt, raInt, by simpa [calSp₀, calRa, raInt] using hload1,
              by simpa [calSp₀, calRa, raInt] using hload2, ?_⟩
            dsimp only [raInt]; rw [ofInt_ofBytes_toBytes64]; exact ⟨rfl, rfl⟩
          · simp only [h0, List.find?_nil] at hp; cases hp
      refine ⟨by omega, hp1, hp2, hcalLow, hslotsIn, fun ret₁ ret₂ hretPost hretPres => ?_⟩
      rcases hretPost with ⟨hretSp1, hretSp2, hretNr⟩
      have hnrPost : NonRspLowEq sp₀ (scrBufs.map Prod.fst) curRa calSpec.postEnv ret₁ ret₂ :=
        ⟨hretNr.1, fun r hr => by
          have hh := hIndep r (mem_allReg64s r)
          simp only [reg64_beq_false hr, Bool.false_or, Bool.and_eq_true] at hh
          exact (hretNr.2.1 r hr).frameIndep hh.2,
         hretNr.2.2.1, hretNr.2.2.2⟩
      have hpostLow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
          (postCallEnv envBefore calSpec.postEnv) ret₁ ret₂ := by
        refine ⟨fun r => ?_, hnrPost.2.2.1, hnrPost.2.2.2, hnrPost.1,
          slotEq_of_call_callerStackPres (topHi := 8) hspEq hdepth.2 (fun q hq => by
            have hge := hslotGe q hq; have hsin := hslotsIn q hq
            simp only [CtEnv.slotInFrame, decide_eq_true_eq] at hsin; omega)
            (fun sOff ⟨q, hq, hqEq⟩ => hslotsCall sOff (hqEq ▸ hslotGe q hq)) hretPres⟩
        unfold postCallEnv; dsimp only
        by_cases hr : r = .rsp
        · subst hr; simp only [reg64_beq_self, ↓reduceIte, hrspBef, TaintVal]
          have hspBack : calSp₀ + 8#64 = sp₀ + (spOffAfter + 8).toBitVec := by
            dsimp only [calSp₀]; rw [bv64_int64_add, BitVec.add_assoc]; rfl
          exact ⟨hretSp1.trans hspBack, hretSp2.trans hspBack⟩
        · simp only [reg64_beq_false hr, Bool.false_eq_true, ↓reduceIte]; exact hnrPost.2.1 r hr
      exact ⟨hpostLow, callerStackPres_trans hpresCall
        (fun k a ha1 ha2 hk => hretPres k a (by omega) ha2 hk)⟩
    | callInd spOffAfter envBefore =>
      rcases hpost with ⟨rfl, hpcEq, hsp1, hsp2, hload1, hload2, hnr, hpresCall, hslotsCall⟩
      refine ⟨hpcEq, fun fn calSpec hcallChk hfbEq => ?_⟩
      subst hfbEq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcallChk
      obtain ⟨⟨⟨⟨⟨⟨⟨hspLe, hfbLe⟩, hrspBef⟩, hslotGe⟩, hleRegs⟩, hIndep⟩, hcalRsp⟩,
        hcalSlots⟩ := hcallChk
      rw [hnextPc] at hload1 hload2
      let calSp₀ := sp₀ + spOffAfter.toBitVec
      let calRa := @Host.addrOf h (k + 1)
      have hnrCal := nonRspLowEq_weaken_gen (sp₀' := calSp₀) (curRa' := calRa) hleRegs
        (fun r hr hv => by
          have hh := hIndep r (mem_allReg64s r)
          simp only [reg64_beq_false hr, Bool.false_or, Bool.and_eq_true] at hh
          exact hv.frameIndep hh.1) hnr
      have hcalLow : CtLowEq calSp₀ (scrBufs.map Prod.fst) calRa calSpec.entryEnv
          st₁'.data st₂'.data := by
        refine ⟨fun r => ?_, hnrCal.2.2.1, hnrCal.2.2.2, hnrCal.1, fun off hp => ?_⟩
        · by_cases hr : r = .rsp
          · subst hr; rw [hcalRsp]; simp [TaintVal, hsp1, hsp2, calSp₀]
          · exact hnrCal.2.1 r hr
        · unfold CtEnv.lookupSlot at hp ⊢; rw [hcalSlots] at hp ⊢
          simp only [List.find?_cons] at hp ⊢
          by_cases h0 : (0 : Int64) == off
          · simp only [h0] at hp ⊢; have h0e := beq_iff_eq.mp h0; subst h0e
            let raInt := Int.ofBytes (Int.toBytes 8 calRa.toBitVec.toInt)
            refine ⟨raInt, raInt, by simpa [calSp₀, calRa, raInt] using hload1,
              by simpa [calSp₀, calRa, raInt] using hload2, ?_⟩
            dsimp only [raInt]; rw [ofInt_ofBytes_toBytes64]; exact ⟨rfl, rfl⟩
          · simp only [h0, List.find?_nil] at hp; cases hp
      refine ⟨by omega, hcalLow, fun ret₁ ret₂ hretPost hretPres => ?_⟩
      rcases hretPost with ⟨hretSp1, hretSp2, hretNr⟩
      have hnrPost : NonRspLowEq sp₀ (scrBufs.map Prod.fst) curRa calSpec.postEnv ret₁ ret₂ :=
        ⟨hretNr.1, fun r hr => by
          have hh := hIndep r (mem_allReg64s r)
          simp only [reg64_beq_false hr, Bool.false_or, Bool.and_eq_true] at hh
          exact (hretNr.2.1 r hr).frameIndep hh.2,
         hretNr.2.2.1, hretNr.2.2.2⟩
      have hpostLow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
          (postCallEnv envBefore calSpec.postEnv) ret₁ ret₂ := by
        refine ⟨fun r => ?_, hnrPost.2.2.1, hnrPost.2.2.2, hnrPost.1,
          slotEq_of_call_callerStackPres (topHi := 8) hspEq hdepth.2 (fun q hq => by
            have hge := hslotGe q hq; have hsin := hslotsIn q hq
            simp only [CtEnv.slotInFrame, decide_eq_true_eq] at hsin; omega)
            (fun sOff ⟨q, hq, hqEq⟩ => hslotsCall sOff (hqEq ▸ hslotGe q hq)) hretPres⟩
        unfold postCallEnv; dsimp only
        by_cases hr : r = .rsp
        · subst hr; simp only [reg64_beq_self, ↓reduceIte, hrspBef, TaintVal]
          have hspBack : calSp₀ + 8#64 = sp₀ + (spOffAfter + 8).toBitVec := by
            dsimp only [calSp₀]; rw [bv64_int64_add, BitVec.add_assoc]; rfl
          exact ⟨hretSp1.trans hspBack, hretSp2.trans hspBack⟩
        · simp only [reg64_beq_false hr, Bool.false_eq_true, ↓reduceIte]; exact hnrPost.2.1 r hr
      exact ⟨hpostLow, callerStackPres_trans hpresCall
        (fun k a ha1 ha2 hk => hretPres k a (by omega) ha2 hk)⟩

/-- Prefix-generalized x86-64 `byteSem` Constant-Time Theorem with public-target `call *%reg`
(`ctCheckProgInd` + per-step trace discipline `StepsCTInd`). -/
public theorem x64_byteSem_constantTime_of_ctCheckInd_prefix
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host} {code : List X64Dir}
    {scrBufs : List (BitVec 64 × List UInt8)} {fns : List CtFnSpec} {fn : CtFnSpec}
    {sp₀ : BitVec 64} {off : Nat}
    (hpref : code <+: h.prog)
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hdisjScr : StackScrDisjoint sp₀ scrBufs)
    (hct : ctCheckProgInd (scrBufs.map (fun b => b.2.length)) fns code = true)
    (hfnMem : fn ∈ fns)
    (hent : img.entry? fn.name = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂)
    (hsteps₁ : StepsCTInd x64CtCheckCfg x64CtCheckOps img baseAddr h code
      (scrBufs.map (fun b => b.2.length)) fns ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ :=
  byteSem_constantTime_of_ctCheckInd_prefix_gen x64CtCheckSound hpref hload hno hraOut
    hdisjScr hct hfnMem hent hlow hsteps₁ hsteps₂
#assert_std3 x64_byteSem_constantTime_of_ctCheckInd_prefix

/-- Prefix-generalized x86-64 `byteSem` Constant-Time Theorem (`code <+: h.prog`). -/
public theorem x64_byteSem_constantTime_of_ctCheck_prefix
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host} {code : List X64Dir}
    {scrBufs : List (BitVec 64 × List UInt8)} {fns : List CtFnSpec} {fn : CtFnSpec}
    {sp₀ : BitVec 64} {off : Nat}
    (hpref : code <+: h.prog)
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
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
  byteSem_constantTime_of_ctCheck_prefix_gen x64CtCheckSound hpref hload hno hraOut
    hdisjScr hct hfnMem hent hlow hsteps₁ hsteps₂
#assert_std3 x64_byteSem_constantTime_of_ctCheck_prefix

/-- **Top-level x86-64 `byteSem` Constant-Time Security Theorem**:
If `h.prog` passes `ctCheckProg` with entry function spec `fn ∈ fns`, then any two `byteSem`
executions (`ByteStepsCT`) starting from `fn.name` in low-equivalent states (`CtLowEq` with
stack-scratch disjointness) emit the **exact same hardware `LeakTrace`** (`tr₁ = tr₂`). -/
public theorem x64_byteSem_constantTime_of_ctCheck
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    {scrBufs : List (BitVec 64 × List UInt8)} {fns : List CtFnSpec} {fn : CtFnSpec}
    {sp₀ : BitVec 64} {off : Nat}
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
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
  x64_byteSem_constantTime_of_ctCheck_prefix (List.prefix_refl _) hload hno hraOut hdisjScr
    hct hfnMem hent hlow hsteps₁ hsteps₂
#assert_std3 x64_byteSem_constantTime_of_ctCheck

/-! ## 4. Bridge from `X64ConformingCall` & `HostsImage` -/

/-- Derive `StackScrDisjoint` directly from any `X64ConformingCall`'s `mem_sep` invariant. -/
public theorem stackScrDisjoint_of_x64ConformingCall
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {R : Mem 64 → Prop}
    (hconf : X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R) :
    StackScrDisjoint (s.regs.get64 .rsp) scrBufs :=
  stackScrDisjoint_of_arena_sep hconf.mem_sep fun _ hms off hoffLo hoffHi => by
    obtain ⟨mreg, mcell, rfl, _, hmreg, hmcell⟩ := sep_iff.mp hms
    by_cases hneg : off < 0
    · exact mem_union_left (mem_stackRegion_of_neg_off hmreg hoffLo hneg)
    · apply mem_union_right
      change ((Int.toBytes 8 _).At (s.regs.get64 .rsp)) = mcell at hmcell
      rw [← hmcell, mem_At_iff, Int.toBytes_length]
      refine ⟨off.toNat, by omega, ?_⟩
      congr 1; rw [← BitVec.ofInt_natCast 64]; congr 1; omega
#assert_std3 stackScrDisjoint_of_x64ConformingCall

/-- Two `X64ConformingCall`s with identical input buffer layout (`SameBufLayout`), identical
`scrBufs`, `rsp`, `ra`, callee-saved GPRs, and caller-frame domain satisfy `CtLowEq` at
`CtEnv.ofNativeAbi abi`. -/
public theorem ctLowEq_of_x64ConformingCalls
    {img : CodeImage} {baseAddr ra : Int64} {abi : NativeAbi} {ins₁ ins₂ : NativeInputs}
    {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    {s₁ s₂ : MachineData} {R₁ R₂ : Mem 64 → Prop}
    (hconf₁ : X64ConformingCall img baseAddr abi ins₁ inBufs₁ scrBufs s₁ ra maxNativeStack R₁)
    (hconf₂ : X64ConformingCall img baseAddr abi ins₂ inBufs₂ scrBufs s₂ ra maxNativeStack R₂)
    (hlay : SameBufLayout inBufs₁ inBufs₂)
    (hsp : s₂.regs.get64 .rsp = s₁.regs.get64 .rsp)
    (hcs : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      s₁.regs.get64 r = s₂.regs.get64 r)
    (hRdom : ∀ m₁ m₂, R₁ m₁ → R₂ m₂ → MemDomEq m₁ m₂) :
    CtLowEq (s₁.regs.get64 .rsp) (scrBufs.map Prod.fst) ra (CtEnv.ofNativeAbi abi) s₁ s₂ := by
  let sp₀ := s₁.regs.get64 .rsp
  have hargTv : ∀ (i : Nat) (h6 : i < 6),
      TaintVal sp₀ (scrBufs.map Prod.fst) ra (nativeArgTaint abi i)
        (x64Machine.abi.argAt ⟨i, h6⟩ s₁) (x64Machine.abi.argAt ⟨i, h6⟩ s₂) :=
    conforming_arg_taintVal hconf₁ hconf₂ hlay
  have hm₂ : ((arenaMem inBufs₂ ⋆ arenaMem scrBufs) ⋆
      (region (sp₀ - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
        cell64 sp₀ ra.toBitVec) ⋆ R₂) s₂.dmem := by
    have h : ((arenaMem inBufs₂ ⋆ arenaMem scrBufs) ⋆
        (region (s₂.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
          cell64 (s₂.regs.get64 .rsp) ra.toBitVec) ⋆ R₂) s₂.dmem := hconf₂.mem_sep
    rwa [hsp] at h
  unfold CtLowEq
  refine ⟨fun r => ?_, (fun _ hp => by cases hp), (fun hp => by cases hp), ?_, fun off hp => ?_⟩
  · cases r with
    | rdi => exact hargTv 0 (by decide) | rsi => exact hargTv 1 (by decide)
    | rdx => exact hargTv 2 (by decide) | rcx => exact hargTv 3 (by decide)
    | r8  => exact hargTv 4 (by decide) | r9  => exact hargTv 5 (by decide)
    | rsp => dsimp only [CtEnv.ofNativeAbi, TaintVal]; exact ⟨by simp, by simp [hsp]⟩
    | rbx | rbp | r12 | r13 | r14 | r15 => exact hcs _ (by simp)
    | rax | r10 | r11 => trivial
  · exact conforming_mem_domEq hlay
      (fun _ _ => sep_domEq (fun _ _ => region_domEq _ _)
        (fun m1 m2 (h1 : cell64 sp₀ ra.toBitVec m1) (h2 : cell64 sp₀ ra.toBitVec m2) => by
          change ((Int.toBytes 8 _).At _) = m1 at h1; change ((Int.toBytes 8 _).At _) = m2 at h2
          rw [← h1, ← h2]; exact fun _ => Iff.rfl))
      hRdom hconf₁.mem_sep hm₂
  · unfold CtEnv.lookupSlot CtEnv.ofNativeAbi at hp ⊢; dsimp only [List.find?_cons] at hp ⊢
    by_cases h0 : (0 : Int64) == off
    · simp only [h0] at hp ⊢; have h0e := beq_iff_eq.mp h0; subst h0e
      have hloadRa : ∀ {s : MachineData} {inB : List (BitVec 64 × List UInt8)} {R : Mem 64 → Prop},
          ((arenaMem inB ⋆ arenaMem scrBufs) ⋆
            (region (sp₀ - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
              cell64 sp₀ ra.toBitVec) ⋆ R) s.dmem →
          Mem.loadInt s.dmem (sp₀ + (0 : Int64).toBitVec) 8 =
            some (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt)) := by
        intro s inB R hm
        rw [Int64.toBitVec_zero, BitVec.add_zero]
        exact Mem.loadInt_sep _ sp₀ 8 _ s.dmem
          (by change (cell64 sp₀ ra.toBitVec ⋆ _) s.dmem; fperm hm)
          (Int.toBytes_length _ _) (by decide)
      refine ⟨_, _, hloadRa hconf₁.mem_sep, hloadRa hm₂, ?_⟩
      rw [ofInt_ofBytes_toBytes64]; exact ⟨rfl, rfl⟩
    · simp only [h0, List.find?_nil] at hp; cases hp
#assert_std3 ctLowEq_of_x64ConformingCalls

/-- Scratch sizes read directly from `abi.scratch.toList` match `scrBufs.map (·.2.length)` for any
conforming call. -/
public theorem scrSizes_eq_of_matchesScratch {scrBufs : List (BitVec 64 × List UInt8)}
    {scratch : ScratchSpec} (hm : ArenaMatchesScratch scrBufs scratch) :
    scrBufs.map (fun b => b.2.length) = scratch.toList :=
  scrSizes_eq_of_matchesScratch_gen hm
#assert_std3 scrSizes_eq_of_matchesScratch

/-- End-to-end `HostsImage` + `X64ConformingCall` Constant-Time Theorem on `byteSem`:
checked once on `code` with `abi.scratch.toList` via `t_kernel_rfl`! -/
public theorem x64_conforming_constantTime_of_ctCheck
    {img : CodeImage} {code : List X64Dir} {hostOf : Int64 → _root_.Host}
    {abi : NativeAbi} {fns : List CtFnSpec} {fn : CtFnSpec}
    (hhost : HostsImage img code hostOf)
    (hnoRel : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf base).prog = true)
    (hct : ctCheckProg abi.scratch.toList fns code = true)
    (hfnMem : fn ∈ fns)
    (henv : fn.entryEnv = CtEnv.ofNativeAbi abi)
    {baseAddr ra : Int64} (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} (hent : img.entry? fn.name = some off)
    {ins₁ ins₂ : NativeInputs} {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    {s₁ s₂ : MachineData} {R₁ R₂ : Mem 64 → Prop}
    (hconf₁ : X64ConformingCall img baseAddr abi ins₁ inBufs₁ scrBufs s₁ ra maxNativeStack R₁)
    (hconf₂ : X64ConformingCall img baseAddr abi ins₂ inBufs₂ scrBufs s₂ ra maxNativeStack R₂)
    (hlay : SameBufLayout inBufs₁ inBufs₂)
    (hsp : s₂.regs.get64 .rsp = s₁.regs.get64 .rsp)
    (hcs : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      s₁.regs.get64 r = s₂.regs.get64 r)
    (hRdom : ∀ m₁ m₂, R₁ m₁ → R₂ m₂ → MemDomEq m₁ m₂)
    {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hsteps₁ : ByteStepsCT img baseAddr ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ :=
  conforming_constantTime_of_ctCheck_gen (M := x64Machine) x64CtCheckSound hhost hnoRel
    hct hfnMem henv hfit hent hconf₁ (stackScrDisjoint_of_x64ConformingCall hconf₁)
    (ctLowEq_of_x64ConformingCalls hconf₁ hconf₂ hlay hsp hcs hRdom) hsteps₁ hsteps₂
#assert_std3 x64_conforming_constantTime_of_ctCheck

end LeanQbe.T.Amd64.Native

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.ProofsEnc

/-!
# Mode-V x86-64 Layout Indexing, Cleanliness, & Encoding Totality (`JitWpX64.ProofsEnc`)

Proves:
1. `headerOk` register-bound extraction (`wpFnsRegsOk_get`, `wpHeaderOk_getFn`).
2. Exact byte-length and `AtByteOff` lookup lemmas for `lowerWpEntryStub`, `lowerWpFnAt`,
   `lowerWpInstrAt`, and `lowerWpMod`.
3. ABI cleanliness (`noBareRelLabelInstr`, `dirClean`) and unconditional encoding totality:
   - `jitWpCompileMod_codeOk`: `jitWpCompileMod m = .ok img → headerOk m = true ∧ WpCodeOk m img`
   - `jitWpCompileMod_ok`:
     `headerOk m = true → wpTotalX64Bytes m < wpMaxBytes → ∃ img, jitWpCompileMod m = .ok img ∧ ...`
   Because `JitWpX64.Lower` clamps out-of-range dead-code `jmp`/`jnz`/`call` targets to `cur`,
   `jitWpCompileMod_ok` requires ZERO `ModuleOk` or `sfiWrap` hypothesis!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64
open Kraken.X64

public section

/-! ## 1. `headerOk` Extraction & `JitCommon` / `JitX64` Slot Bridges -/

theorem wpFnsRegsOk_get {fns : List FlatFn0} (h : fnsRegsOk fns = true) :
    ∀ {i : Nat} {fn : FlatFn0}, getFn? fns i = some fn →
      fn.numArgs ≤ fn.numRegs ∧ fn.numRegs ≤ maxRegs := by
  induction fns with
  | nil => intro i fn hf; cases hf
  | cons f rest ih =>
    simp only [fnsRegsOk, Bool.and_eq_true, Nat.ble_eq] at h
    intro i fn hf
    cases i with
    | zero => cases hf; exact h.1
    | succ k => exact ih h.2 hf

theorem wpHeaderOk_getFn {m : FlatMod0} (hh : headerOk m = true) {i : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns i = some fn) :
    fn.numArgs ≤ fn.numRegs ∧ fn.numRegs ≤ maxRegs :=
  wpFnsRegsOk_get (headerOk_bounds hh).2.2.choose_spec.choose_spec.2.2.2 hf

theorem jitInstrBytes_wp_load64_r15 (dst : Reg64) (r : Nat) :
    jitInstrBytes (iLoad64 dst .r15 (JitCommon.slotOff r)) = 3 + JitCommon.slotDispBytes r :=
  jitInstrBytes_iLoad64_r15 dst r

theorem jitInstrBytes_wp_store64_r15 (src : Reg64) (r : Nat) :
    jitInstrBytes (iStore64 .r15 src (JitCommon.slotOff r)) = 3 + JitCommon.slotDispBytes r :=
  jitInstrBytes_iStore64_r15 src r

theorem jitInstrBytes_wp_leaOff64_r15 (dst : Reg64) (r : Nat) :
    jitInstrBytes (iLeaOff64 dst .r15 (JitCommon.slotOff r)) = 3 + JitCommon.slotDispBytes r :=
  jitInstrBytes_iLeaOff64_r15 dst r

theorem encode_wp_load64_r15_ok (curOff : Nat) (dst : Reg64) (r : Nat) :
    (encodeJitInstr curOff (iLoad64 dst .r15 (JitCommon.slotOff r))).isOk = true :=
  encode_iLoad64_r15_ok curOff dst r

theorem encode_wp_store64_r15_ok (curOff : Nat) (src : Reg64) (r : Nat) :
    (encodeJitInstr curOff (iStore64 .r15 src (JitCommon.slotOff r))).isOk = true :=
  encode_iStore64_r15_ok curOff src r

theorem encode_wp_leaOff64_r15_ok (curOff : Nat) (dst : Reg64) (r : Nat) :
    (encodeJitInstr curOff (iLeaOff64 dst .r15 (JitCommon.slotOff r))).isOk = true :=
  encode_iLeaOff64_r15_ok curOff dst r

/-! ## 2. Exact Layout Byte-Length & `AtByteOff` Lookup Lemmas -/

private def wpEntryStubPrefix : List JitInstr :=
  [ iPush .rbx, iPush .r15
  , iMovReg64 .rbx .rdx, iMovReg64 .r9 .rcx, iMovReg64 .r15 .r8
  , iMovReg64 .rdx .rbx, iMovReg64 .rcx .rsi
  , iCmpImm0 .rcx, iJccRel .z wpZeroSetupOff
  , iLoad8Z .rax .rdi 0, iStore8 .rdx .rax 0
  , iAddImm64 .rdi 1, iAddImm64 .rdx 1, iSubImm64 .rcx 1
  , iJmpRel 46 wpCopyLoopOff
  , iMovReg64 .rcx .r9, iSubReg64 .rcx .rsi, iMovImm32 .rax 0
  , iCmpImm0 .rcx, iJccRel .z wpAbiInitOff
  , iStore8 .rdx .rax 0, iAddImm64 .rdx 1, iSubImm64 .rcx 1
  , iJmpRel 82 wpZeroLoopOff
  , iStoreImm64 .r15 0 0, iStore64 .r15 .rsi 8, iStore64 .r15 .rsi 16 ]

private def wpEntryStubSuffix : List JitInstr :=
  [ iStore64 .r15 .rax 24, iAddReg64 .rax .rsi, iStore64 .r15 .rax 32
  , iMovReg64 .rdx .r9, iSubReg64 .rdx .rax, iStore64 .r15 .rdx 40
  , iCallRel 128 wpEntryStubBytes
  , iPop .r15, iPop .rbx, iRet ]

private theorem lowerWpEntryStub_eq_split (m : FlatMod0) :
    lowerWpEntryStub m =
      wpEntryStubPrefix ++ iMovImm32 .rax (m.outLen % u32Mod) :: wpEntryStubSuffix :=
  rfl

private theorem listBytes_wpEntryStubPrefix : listBytes wpEntryStubPrefix = 102 := by decide
private theorem listBytes_wpEntryStubSuffix : listBytes wpEntryStubSuffix = 30 := by decide

private theorem jb_movReg32_rax : jitInstrBytes (iMovReg32 .rax .rax) = 2 := rfl
private theorem jb_shlImm_rdx_32 : jitInstrBytes (iShlImm64 .rdx 32) = 4 := rfl
private theorem jb_orReg_rax_rdx : jitInstrBytes (iOrReg64 .rax .rdx) = 3 := rfl
private theorem jb_addReg_rax_rbx : jitInstrBytes (iAddReg64 .rax .rbx) = 3 := rfl
private theorem jb_load8Z_rax : jitInstrBytes (iLoad8Z .rax .rax 0) = 4 := rfl
private theorem jb_load32_rax : jitInstrBytes (iLoad32 .rax .rax 0) = 2 := rfl
private theorem jb_load64_rax : jitInstrBytes (iLoad64 .rax .rax 0) = 3 := rfl
private theorem jb_store8_rax_rcx : jitInstrBytes (iStore8 .rax .rcx 0) = 2 := rfl
private theorem jb_store32_rax_rcx : jitInstrBytes (iStore32 .rax .rcx 0) = 2 := rfl
private theorem jb_store64_rax_rcx : jitInstrBytes (iStore64 .rax .rcx 0) = 3 := rfl
private theorem jb_cmpImm0_rax : jitInstrBytes (iCmpImm0 .rax) = 4 := rfl
private theorem jb_cmpImm0_rcx : jitInstrBytes (iCmpImm0 .rcx) = 4 := rfl
private theorem jb_lea_rsi_r15_2048 : jitInstrBytes (iLeaOff64 .rsi .r15 jitWpFrameBytes) = 7 := rfl
private theorem jb_load64_rax_rdi : jitInstrBytes (iLoad64 .rax .rdi 0) = 3 := rfl
private theorem jb_store64_rsi_rax : jitInstrBytes (iStore64 .rsi .rax 0) = 3 := rfl
private theorem jb_addImm64_rdi_8 : jitInstrBytes (iAddImm64 .rdi 8) = 4 := rfl
private theorem jb_addImm64_rsi_8 : jitInstrBytes (iAddImm64 .rsi 8) = 4 := rfl
private theorem jb_subImm64_rcx_1 : jitInstrBytes (iSubImm64 .rcx 1) = 4 := rfl
private theorem jb_addImm_r15_2048 : jitInstrBytes (iAddImm64 .r15 jitWpFrameBytes) = 7 := rfl
private theorem jb_subImm_r15_2048 : jitInstrBytes (iSubImm64 .r15 jitWpFrameBytes) = 7 := rfl
private theorem jb_ret : jitInstrBytes iRet = 1 := rfl

theorem listBytes_lowerWpEntryStub (m : FlatMod0) :
    listBytes (lowerWpEntryStub m) = wpEntryStubBytes := by
  rw [lowerWpEntryStub_eq_split, listBytes_append, listBytes, jitInstrBytes_iMovImm32_rax,
    listBytes_wpEntryStubPrefix, listBytes_wpEntryStubSuffix]

theorem listBytes_lowerWpInstrAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    listBytes (lowerWpInstrAt m fnIdx cur ins) = wpInstrX64Bytes ins := by
  unfold lowerWpInstrAt wpInstrX64Bytes
  cases opKind ins.op with
  | constLo =>
    simp only [listBytes, jitInstrBytes_iMovImm32_rax, jitInstrBytes_wp_store64_r15]
    omega
  | constHi =>
    simp only [listBytes, jitInstrBytes_wp_load64_r15, jitInstrBytes_iMovImm32_rdx,
      jitInstrBytes_wp_store64_r15, jb_movReg32_rax, jb_shlImm_rdx_32, jb_orReg_rax_rdx]
    omega
  | mov =>
    simp only [listBytes, jitInstrBytes_wp_load64_r15, jitInstrBytes_wp_store64_r15]
    omega
  | binOp => exact listBytes_lowerBinOp cur ins
  | load =>
    dsimp only
    split
    · simp only [listBytes, jitInstrBytes_wp_load64_r15, jitInstrBytes_wp_store64_r15,
        jb_addReg_rax_rbx, jb_load8Z_rax]
      omega
    · split
      · simp only [listBytes, jitInstrBytes_wp_load64_r15, jitInstrBytes_wp_store64_r15,
          jb_addReg_rax_rbx, jb_load32_rax]
        omega
      · simp only [listBytes, jitInstrBytes_wp_load64_r15, jitInstrBytes_wp_store64_r15,
          jb_addReg_rax_rbx, jb_load64_rax]
        omega
  | store =>
    dsimp only
    split
    · simp only [listBytes, jitInstrBytes_wp_load64_r15, jb_addReg_rax_rbx, jb_store8_rax_rcx]
      omega
    · split
      · simp only [listBytes, jitInstrBytes_wp_load64_r15, jb_addReg_rax_rbx, jb_store32_rax_rcx]
        omega
      · simp only [listBytes, jitInstrBytes_wp_load64_r15, jb_addReg_rax_rbx, jb_store64_rax_rcx]
        omega
  | jmp => simp only [listBytes, jitInstrBytes_iJmpRel]
  | jnz =>
    simp only [listBytes, jitInstrBytes_wp_load64_r15, jitInstrBytes_iJccRel, jb_cmpImm0_rax]
    omega
  | call =>
    simp only [listBytes, jitInstrBytes_wp_leaOff64_r15, jitInstrBytes_iMovImm32_rcx,
      jitInstrBytes_iJccRel, jitInstrBytes_iJmpRel, jitInstrBytes_iCallRel,
      jitInstrBytes_wp_store64_r15, jb_lea_rsi_r15_2048, jb_cmpImm0_rcx, jb_load64_rax_rdi,
      jb_store64_rsi_rax, jb_addImm64_rdi_8, jb_addImm64_rsi_8, jb_subImm64_rcx_1,
      jb_addImm_r15_2048, jb_subImm_r15_2048]
    omega
  | ret =>
    simp only [listBytes, jitInstrBytes_wp_load64_r15, jb_ret]
    omega
  | checkMem | checkDepth | trap | bad => rfl

theorem listBytes_lowerWpCodeAux (m : FlatMod0) (fnIdx cur : Nat) (code : List Instr0) :
    listBytes (lowerWpCodeAux m fnIdx cur code) = wpCodeX64Bytes code := by
  induction code generalizing cur with
  | nil => rfl
  | cons ins rest ih =>
    simp only [lowerWpCodeAux, wpCodeX64Bytes, listBytes_append, listBytes_lowerWpInstrAt, ih]

theorem listBytes_lowerWpFnAt (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) :
    listBytes (lowerWpFnAt m fnIdx cur fn) = wpFnX64Bytes fn := by
  simp only [lowerWpFnAt, wpFnX64Bytes, wpFnPrologueBytes, listBytes_append,
    listBytes_lowerFnPrologue, listBytes_lowerWpCodeAux]

theorem listBytes_lowerWpFnsAux (m : FlatMod0) (fnIdx cur : Nat) (fns : List FlatFn0) :
    listBytes (lowerWpFnsAux m fnIdx cur fns) = wpFnsX64Bytes fns := by
  induction fns generalizing fnIdx cur with
  | nil => rfl
  | cons fn rest ih =>
    simp only [lowerWpFnsAux, wpFnsX64Bytes, listBytes_append, listBytes_lowerWpFnAt, ih]

theorem listBytes_lowerWpMod (m : FlatMod0) :
    listBytes (lowerWpMod m) = wpTotalX64Bytes m := by
  simp only [lowerWpMod, wpTotalX64Bytes, listBytes_append, listBytes_lowerWpEntryStub,
    listBytes_lowerWpFnsAux]

theorem wpFnStartOffAux_add (acc delta : Nat) (fns : List FlatFn0) (k : Nat) :
    wpFnStartOffAux (acc + delta) fns k = wpFnStartOffAux acc fns k + delta := by
  induction fns generalizing acc k with
  | nil => cases k <;> rfl
  | cons fn rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [wpFnStartOffAux]
      rw [show acc + delta + wpFnX64Bytes fn = (acc + wpFnX64Bytes fn) + delta by omega]
      exact ih (acc + wpFnX64Bytes fn) k'

theorem wpPcOffsetAux_add (acc delta : Nat) (code : List Instr0) (k : Nat) :
    wpPcOffsetAux (acc + delta) code k = wpPcOffsetAux acc code k + delta := by
  induction code generalizing acc k with
  | nil => cases k <;> rfl
  | cons ins rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [wpPcOffsetAux]
      rw [show acc + delta + wpInstrX64Bytes ins = (acc + wpInstrX64Bytes ins) + delta by omega]
      exact ih (acc + wpInstrX64Bytes ins) k'

private theorem wpFnStartOffAux_bound (acc : Nat) (fns : List FlatFn0) {k : Nat} {fn : FlatFn0}
    (hf : getFn? fns k = some fn) :
    acc ≤ wpFnStartOffAux acc fns k ∧
      wpFnStartOffAux acc fns k + wpFnX64Bytes fn ≤ acc + wpFnsX64Bytes fns := by
  induction fns generalizing acc k with
  | nil => cases hf
  | cons f rest ih =>
    cases k with
    | zero =>
      cases hf
      simp only [wpFnStartOffAux, wpFnsX64Bytes]
      omega
    | succ k' =>
      have ⟨hlo, hhi⟩ := ih (acc + wpFnX64Bytes f) hf
      simp only [wpFnStartOffAux, wpFnsX64Bytes]
      omega

theorem wpFnStartOff_bound {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    wpEntryStubBytes ≤ wpFnStartOff m fnIdx ∧
      wpFnStartOff m fnIdx + wpFnX64Bytes fn ≤ wpTotalX64Bytes m :=
  wpFnStartOffAux_bound wpEntryStubBytes m.fns hf

private theorem wpPcOffsetAux_bound (acc : Nat) (code : List Instr0) {pc : Nat} {ins : Instr0}
    (hi : getInstr? code pc = some ins) :
    acc ≤ wpPcOffsetAux acc code pc ∧
      wpPcOffsetAux acc code pc + wpInstrX64Bytes ins ≤ acc + wpCodeX64Bytes code ∧
      wpPcOffsetAux acc code (pc + 1) = wpPcOffsetAux acc code pc + wpInstrX64Bytes ins := by
  induction code generalizing acc pc with
  | nil => cases hi
  | cons x rest ih =>
    cases pc with
    | zero =>
      cases hi
      simp only [wpPcOffsetAux, wpCodeX64Bytes]
      cases rest <;> simp [wpPcOffsetAux] <;> omega
    | succ k =>
      have ⟨hlo, hhi, hnext⟩ := ih (acc + wpInstrX64Bytes x) hi
      simp only [wpPcOffsetAux, wpCodeX64Bytes]
      exact ⟨by omega, by omega, hnext⟩

theorem wpInstrStartOff_bound {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins) :
    wpFnStartOff m fnIdx + wpFnPrologueBytes fn ≤ wpInstrStartOff m fnIdx pc ∧
      wpInstrStartOff m fnIdx pc + wpInstrX64Bytes ins ≤ wpFnStartOff m fnIdx + wpFnX64Bytes fn ∧
      wpInstrStartOff m fnIdx (pc + 1) = wpInstrStartOff m fnIdx pc + wpInstrX64Bytes ins := by
  unfold wpInstrStartOff
  rw [hf]
  have ⟨hlo, hhi, hnext⟩ :=
    wpPcOffsetAux_bound (wpFnStartOff m fnIdx + wpFnPrologueBytes fn) fn.code hi
  exact ⟨hlo, by dsimp only [wpFnX64Bytes]; omega, hnext⟩

theorem wpInstrStartOff_lt_total {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins) :
    wpInstrStartOff m fnIdx pc + wpInstrX64Bytes ins ≤ wpTotalX64Bytes m := by
  have h1 := (wpFnStartOff_bound hf).2
  have h2 := (wpInstrStartOff_bound hf hi).2.1
  omega

theorem wpInstrStartOff_zero {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    wpInstrStartOff m fnIdx 0 = wpFnStartOff m fnIdx + wpFnPrologueBytes fn := by
  unfold wpInstrStartOff
  rw [hf]
  dsimp only
  cases fn.code <;> rfl

theorem wpFnStartOff_zero (m : FlatMod0) : wpFnStartOff m 0 = wpEntryStubBytes := by
  unfold wpFnStartOff
  cases m.fns <;> rfl

theorem lowerWpMod_at_entryStub (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : AtByteOff (lowerWpEntryStub m) 0 off ji) :
    AtByteOff (lowerWpMod m) 0 off ji :=
  atByteOff_append_left _ _ h

private theorem lowerWpFnsAux_at_fn (m : FlatMod0) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0) {k : Nat} {fn : FlatFn0} {off : Nat} {ji : JitInstr},
      getFn? fns k = some fn →
      AtByteOff (lowerWpFnAt m (fnIdx + k) (wpFnStartOffAux cur fns k) fn)
        (wpFnStartOffAux cur fns k) off ji →
      AtByteOff (lowerWpFnsAux m fnIdx cur fns) cur off ji
  | _, _, [], _, _, _, _, hf, _ => by cases hf
  | fnIdx, cur, f :: rest, k, fn, off, ji, hf, hat => by
    cases k with
    | zero =>
      cases hf
      simp only [Nat.add_zero, wpFnStartOffAux] at hat
      exact atByteOff_append_left _ _ hat
    | succ k' =>
      simp only [wpFnStartOffAux] at hat
      refine atByteOff_append_right _ _ ?_
      rw [listBytes_lowerWpFnAt]
      have hat' : AtByteOff (lowerWpFnAt m (fnIdx + 1 + k')
          (wpFnStartOffAux (cur + wpFnX64Bytes f) rest k') fn)
          (wpFnStartOffAux (cur + wpFnX64Bytes f) rest k') off ji := by
        simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hat
      exact lowerWpFnsAux_at_fn m (fnIdx + 1) (cur + wpFnX64Bytes f) rest hf hat'

theorem lowerWpMod_at_fnPrologue {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    {off : Nat} {ji : JitInstr}
    (hf : getFn? m.fns fnIdx = some fn)
    (hat : AtByteOff (lowerFnPrologue (wpFnStartOff m fnIdx) fn) (wpFnStartOff m fnIdx) off ji) :
    AtByteOff (lowerWpMod m) 0 off ji := by
  refine atByteOff_append_right _ _ ?_
  rw [listBytes_lowerWpEntryStub, Nat.zero_add]
  have hatFn : AtByteOff
      (lowerWpFnAt m (0 + fnIdx) (wpFnStartOffAux wpEntryStubBytes m.fns fnIdx) fn)
      (wpFnStartOffAux wpEntryStubBytes m.fns fnIdx) off ji := by
    simp only [Nat.zero_add]
    exact atByteOff_append_left _ _ hat
  exact lowerWpFnsAux_at_fn m 0 wpEntryStubBytes m.fns hf hatFn

private theorem lowerWpCodeAux_at_instr (m : FlatMod0) (fnIdx : Nat) :
    ∀ (cur : Nat) (code : List Instr0) {pc : Nat} {ins : Instr0} {off : Nat} {ji : JitInstr},
      getInstr? code pc = some ins →
      AtByteOff (lowerWpInstrAt m fnIdx (wpPcOffsetAux cur code pc) ins)
        (wpPcOffsetAux cur code pc) off ji →
      AtByteOff (lowerWpCodeAux m fnIdx cur code) cur off ji
  | _, [], _, _, _, _, hi, _ => by cases hi
  | cur, x :: rest, pc, ins, off, ji, hi, hat => by
    cases pc with
    | zero =>
      cases hi
      simp only [wpPcOffsetAux] at hat
      exact atByteOff_append_left _ _ hat
    | succ k =>
      simp only [wpPcOffsetAux] at hat
      refine atByteOff_append_right _ _ ?_
      rw [listBytes_lowerWpInstrAt]
      exact lowerWpCodeAux_at_instr m fnIdx (cur + wpInstrX64Bytes x) rest hi hat

theorem lowerWpMod_at_instr {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    {off : Nat} {ji : JitInstr}
    (hf : getFn? m.fns fnIdx = some fn)
    (hi : getInstr? fn.code pc = some ins)
    (hat : AtByteOff (lowerWpInstrAt m fnIdx (wpInstrStartOff m fnIdx pc) ins)
      (wpInstrStartOff m fnIdx pc) off ji) :
    AtByteOff (lowerWpMod m) 0 off ji := by
  refine atByteOff_append_right _ _ ?_
  rw [listBytes_lowerWpEntryStub, Nat.zero_add]
  have hatCode : AtByteOff
      (lowerWpCodeAux m fnIdx (wpFnStartOff m fnIdx + wpFnPrologueBytes fn) fn.code)
      (wpFnStartOff m fnIdx + wpFnPrologueBytes fn) off ji := by
    let pOff := wpPcOffsetAux (wpFnStartOff m fnIdx + wpFnPrologueBytes fn) fn.code pc
    have hat' : AtByteOff (lowerWpInstrAt m fnIdx pOff ins) pOff off ji := by
      simpa [pOff, wpInstrStartOff, hf] using hat
    exact lowerWpCodeAux_at_instr m fnIdx (wpFnStartOff m fnIdx + wpFnPrologueBytes fn)
      fn.code hi hat'
  have hatFn : AtByteOff
      (lowerWpFnAt m (0 + fnIdx) (wpFnStartOffAux wpEntryStubBytes m.fns fnIdx) fn)
      (wpFnStartOffAux wpEntryStubBytes m.fns fnIdx) off ji := by
    simp only [Nat.zero_add]
    refine atByteOff_append_right _ _ ?_
    rw [listBytes_lowerFnPrologue]
    exact hatCode
  exact lowerWpFnsAux_at_fn m 0 wpEntryStubBytes m.fns hf hatFn

/-! ## 3. ABI Cleanliness (`dirClean` & `noBareRelLabelInstr`) -/

private def wpJiClean (ji : JitInstr) : Bool :=
  noBareRelLabelInstr (jitInstrToKraken ji) && dirClean (.instr (jitInstrToKraken ji))

private theorem wpJiClean_iff (ji : JitInstr) :
    wpJiClean ji = true ↔
      noBareRelLabelInstr (jitInstrToKraken ji) = true ∧
      dirClean (.instr (jitInstrToKraken ji)) = true :=
  Bool.and_eq_true_iff

private theorem wpEntryStubPrefix_clean : wpEntryStubPrefix.all wpJiClean = true := by decide
private theorem wpEntryStubSuffix_clean : wpEntryStubSuffix.all wpJiClean = true := by decide

private theorem lowerWpEntryStub_clean (m : FlatMod0) :
    ∀ ji ∈ lowerWpEntryStub m, wpJiClean ji = true := by
  intro ji hji
  rw [lowerWpEntryStub_eq_split, List.mem_append, List.mem_cons] at hji
  rcases hji with hpre | rfl | hsuf
  · exact List.all_eq_true.mp wpEntryStubPrefix_clean ji hpre
  · rfl
  · exact List.all_eq_true.mp wpEntryStubSuffix_clean ji hsuf

private theorem lowerWpFnPrologue_clean (cur : Nat) (fn : FlatFn0) :
    ∀ ji ∈ lowerFnPrologue cur fn, wpJiClean ji = true := by
  intro ji hji
  unfold lowerFnPrologue at hji
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
  rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem lowerWpBinOp_clean (cur : Nat) (ins : Instr0) :
    ∀ ji ∈ lowerBinOp cur ins, wpJiClean ji = true := by
  intro ji hji
  unfold lowerBinOp at hji
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 17 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl <;> rfl

private theorem lowerWpInstrAt_clean (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    ∀ ji ∈ lowerWpInstrAt m fnIdx cur ins, wpJiClean ji = true := by
  intro ji hji
  unfold lowerWpInstrAt at hji
  cases hk : opKind ins.op with
  | binOp =>
    rw [hk] at hji
    exact lowerWpBinOp_clean cur ins ji hji
  | load =>
    rw [hk] at hji; dsimp only at hji
    split at hji
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
      rcases hji with rfl | rfl | rfl | rfl <;> rfl
    · split at hji
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl <;> rfl
  | store =>
    rw [hk] at hji; dsimp only at hji
    split at hji
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
      rcases hji with rfl | rfl | rfl | rfl <;> rfl
    · split at hji
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl <;> rfl
  | checkMem | checkDepth | trap | bad =>
    rw [hk] at hji; cases hji
  | constLo | constHi | mov | jmp | jnz | call | ret =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem lowerWpCodeAux_clean (m : FlatMod0) (fnIdx : Nat) :
    ∀ (cur : Nat) (code : List Instr0) (ji : JitInstr),
      ji ∈ lowerWpCodeAux m fnIdx cur code → wpJiClean ji = true
  | _, [], _, h => nomatch h
  | cur, ins :: rest, ji, h => by
    simp only [lowerWpCodeAux, List.mem_append] at h
    rcases h with h1 | h2
    · exact lowerWpInstrAt_clean m fnIdx cur ins ji h1
    · exact lowerWpCodeAux_clean m fnIdx (cur + wpInstrX64Bytes ins) rest ji h2

private theorem lowerWpFnsAux_clean (m : FlatMod0) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0) (ji : JitInstr),
      ji ∈ lowerWpFnsAux m fnIdx cur fns → wpJiClean ji = true
  | _, _, [], _, h => nomatch h
  | fnIdx, cur, fn :: rest, ji, h => by
    simp only [lowerWpFnsAux, lowerWpFnAt, List.mem_append] at h
    rcases h with (h1 | h2) | h3
    · exact lowerWpFnPrologue_clean cur fn ji h1
    · exact lowerWpCodeAux_clean m fnIdx (cur + wpFnPrologueBytes fn) fn.code ji h2
    · exact lowerWpFnsAux_clean m (fnIdx + 1) (cur + wpFnX64Bytes fn) rest ji h3

theorem lowerWpMod_clean (m : FlatMod0) {ji : JitInstr} (hji : ji ∈ lowerWpMod m) :
    noBareRelLabelInstr (jitInstrToKraken ji) = true ∧
      dirClean (.instr (jitInstrToKraken ji)) = true := by
  rw [← wpJiClean_iff]
  simp only [lowerWpMod, List.mem_append] at hji
  rcases hji with h1 | h2
  · exact lowerWpEntryStub_clean m ji h1
  · exact lowerWpFnsAux_clean m 0 wpEntryStubBytes m.fns ji h2

/-! ## 4. Encoding Loop Soundness & `jitWpCompileMod_codeOk` / `jitWpCompileMod_ok` -/

private theorem wpEncodeAux_spec :
    ∀ (xs : List JitInstr) (curOff : Nat) (buf out : ByteArray),
      buf.size = curOff →
      encodeJitInstrsAux curOff xs buf = .ok out →
      (∃ tailBs : List UInt8, out = pushBytes buf tailBs ∧ tailBs.length = listBytes xs) ∧
      ∀ (off : Nat) (ji : JitInstr),
        AtByteOff xs curOff off ji →
        ∃ bs : List UInt8,
          encodeJitInstr off ji = .ok bs ∧
          bs.length = jitInstrBytes ji ∧
          1 ≤ bs.length ∧ bs.length ≤ 15 ∧
          off + bs.length ≤ out.size ∧
          (out.extract off (off + bs.length)).data.toList = bs
  | [], curOff, buf, out, _, h => by
    simp only [encodeJitInstrsAux, Except.ok.injEq] at h
    subst h
    exact ⟨⟨[], rfl, rfl⟩, fun _ _ hat => nomatch hat⟩
  | x :: rest, curOff, buf, out, hbufSz, h => by
    unfold encodeJitInstrsAux at h
    dsimp only [bind, Except.bind] at h
    cases hx : encodeJitInstr curOff x with
    | error _ => rw [hx] at h; cases h
    | ok bs =>
      rw [hx] at h
      have ⟨hlen, h1, h15⟩ := encodeJitInstr_sound_len hx
      have hbufSz' : (pushBytes buf bs).size = curOff + bs.length := by
        rw [pushBytes_size, hbufSz]
      obtain ⟨⟨tailBs, hout, htailLen⟩, hrest⟩ :=
        wpEncodeAux_spec rest (curOff + bs.length) (pushBytes buf bs) out hbufSz' h
      have hout' : out = pushBytes buf (bs ++ tailBs) := by rw [hout, pushBytes_append]
      have houtSz : out.size = curOff + bs.length + tailBs.length := by
        rw [hout', pushBytes_size, List.length_append, hbufSz, Nat.add_assoc]
      refine ⟨⟨bs ++ tailBs, hout', by
        simp only [List.length_append, listBytes, hlen, htailLen]⟩, ?_⟩
      intro off ji hat
      rcases hat with ⟨rfl, rfl⟩ | htail
      · refine ⟨bs, hx, hlen, h1, h15, by omega, ?_⟩
        rw [hout']
        exact pushBytes_extract_exact buf bs tailBs hbufSz
      · rw [← hlen] at htail
        exact hrest off ji htail

theorem jitWpCompileMod_codeOk {m : FlatMod0} {img : CodeImage}
    (hcomp : jitWpCompileMod m = .ok img) :
    headerOk m = true ∧ WpCodeOk m img := by
  unfold jitWpCompileMod at hcomp
  split at hcomp
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    dsimp only [bind, Except.bind] at hcomp
    cases henc : encodeJitInstrs (lowerWpMod m) with
    | error _ => rw [henc] at hcomp; cases hcomp
    | ok bytes =>
      rw [henc] at hcomp
      cases hcomp
      obtain ⟨⟨tailBs, hout, htailLen⟩, hall⟩ :=
        wpEncodeAux_spec (lowerWpMod m) 0 ByteArray.empty bytes rfl henc
      have hsz : bytes.size = wpTotalX64Bytes m := by
        rw [hout, pushBytes_size, htailLen, listBytes_lowerWpMod]
        change 0 + wpTotalX64Bytes m = wpTotalX64Bytes m
        omega
      refine ⟨hcond.1, rfl, rfl, hsz, hcond.2, ?_⟩
      intro off ji hat
      obtain ⟨bs, he, hl, h1, h15, hle, hext⟩ := hall off ji hat
      have ⟨hno, hcl⟩ := lowerWpMod_clean m (atByteOff_mem hat)
      exact ⟨bs, he, hl, h1, h15, hle, hext, hno, hcl⟩
  · cases hcomp

private theorem wpEncodeAux_ok_of_atByteOff :
    ∀ (xs : List JitInstr) (curOff : Nat) (buf : ByteArray),
      (∀ (off : Nat) (ji : JitInstr),
        AtByteOff xs curOff off ji → (encodeJitInstr off ji).isOk = true) →
      (encodeJitInstrsAux curOff xs buf).isOk = true
  | [], _, _, _ => rfl
  | x :: rest, curOff, buf, hall => by
    have hxOk := hall curOff x (Or.inl ⟨rfl, rfl⟩)
    unfold encodeJitInstrsAux
    dsimp only [bind, Except.bind]
    cases hx : encodeJitInstr curOff x with
    | error _ => rw [hx] at hxOk; cases hxOk
    | ok bs =>
      have hlen := (encodeJitInstr_sound_len hx).1
      dsimp only
      rw [hlen]
      exact wpEncodeAux_ok_of_atByteOff rest (curOff + jitInstrBytes x)
        (pushBytes buf bs) (fun off ji h => hall off ji (Or.inr h))

private def wpInstrEncOk (ji : JitInstr) : Prop :=
  ∀ off, off + jitInstrBytes ji ≤ wpMaxBytes → (encodeJitInstr off ji).isOk = true

private def wpConstEncOk : JitInstr → Bool
  | .jcc _ toOff => decide (toOff ≤ wpMaxBytes)
  | ji@(.raw ins) =>
    match isRelBranchInstr ins with
    | some (_, _, .ok (.inr _)) => (encodeJitInstr 0 ji).isOk
    | some _ => false
    | none =>
      match isRelCallInstr ins with
      | some (.ok (.inr _)) => (encodeJitInstr 0 ji).isOk
      | some _ => false
      | none => noBareRelLabelInstr ins && (encodeJitInstr 0 ji).isOk

private theorem wpEncodeJitInstr_indep_of_raw (ins : Instr) (off : Nat) :
    encodeJitInstr off (.raw ins) = encodeJitInstr 0 (.raw ins) := by
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken jitInstrLookup
  rfl

private theorem wpInstrEncOk_of_const {ji : JitInstr} (h : wpConstEncOk ji = true) :
    wpInstrEncOk ji := by
  intro off hle
  cases ji with
  | jcc cc toOff =>
    simp only [wpConstEncOk, decide_eq_true_eq] at h
    exact encode_iJccRel_ok hle h
  | raw ins =>
    rw [wpEncodeJitInstr_indep_of_raw]
    dsimp only [wpConstEncOk] at h
    cases hbr : isRelBranchInstr ins with
    | some br =>
      rcases br with ⟨isJcc, cc, res⟩
      rw [hbr] at h
      cases res with
      | error _ => cases h
      | ok tgt =>
        cases tgt with
        | inl _ => cases h
        | inr _ => exact h
    | none =>
      rw [hbr] at h
      cases hrc : isRelCallInstr ins with
      | some res =>
        rw [hrc] at h
        cases res with
        | error _ => cases h
        | ok tgt =>
          cases tgt with
          | inl _ => cases h
          | inr _ => exact h
      | none =>
        rw [hrc] at h
        exact (Bool.and_eq_true _ _ |>.mp h).2

private theorem wpEntryStubPrefix_encOk : wpEntryStubPrefix.all wpConstEncOk = true := by decide
private theorem wpEntryStubSuffix_encOk : wpEntryStubSuffix.all wpConstEncOk = true := by decide

private theorem eo_cmpImm0_rcx : wpInstrEncOk (iCmpImm0 .rcx) := wpInstrEncOk_of_const (by decide)
private theorem eo_cmpImm0_rax : wpInstrEncOk (iCmpImm0 .rax) := wpInstrEncOk_of_const (by decide)
private theorem eo_storeImm64_rdi : wpInstrEncOk (iStoreImm64 .rdi 0 0) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_addImm64_rdi_8 : wpInstrEncOk (iAddImm64 .rdi 8) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_addImm64_rsi_8 : wpInstrEncOk (iAddImm64 .rsi 8) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_subImm64_rcx_1 : wpInstrEncOk (iSubImm64 .rcx 1) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_addReg_rax_rcx : wpInstrEncOk (iAddReg64 .rax .rcx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_subReg_rax_rcx : wpInstrEncOk (iSubReg64 .rax .rcx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_imulReg_rax_rcx : wpInstrEncOk (iImulReg64 .rax .rcx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_divReg_rcx : wpInstrEncOk (iDivReg64 .rcx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_movReg_rdx_rax : wpInstrEncOk (iMovReg64 .rdx .rax) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_andReg_rax_rcx : wpInstrEncOk (iAndReg64 .rax .rcx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_orReg_rax_rcx : wpInstrEncOk (iOrReg64 .rax .rcx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_xorReg_rax_rcx : wpInstrEncOk (iXorReg64 .rax .rcx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_shlCl_rax : wpInstrEncOk (iShlCl64 .rax) := wpInstrEncOk_of_const (by decide)
private theorem eo_shrCl_rax : wpInstrEncOk (iShrCl64 .rax) := wpInstrEncOk_of_const (by decide)
private theorem eo_sarCl_rax : wpInstrEncOk (iSarCl64 .rax) := wpInstrEncOk_of_const (by decide)
private theorem eo_cmpReg_rax_rcx : wpInstrEncOk (iCmpReg64 .rax .rcx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_movzx8_rax : wpInstrEncOk (iMovzx8To64 .rax .rax) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_setcc_z_rax : wpInstrEncOk (iSetcc8 .z .rax) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_setcc_c_rax : wpInstrEncOk (iSetcc8 .c .rax) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_setcc_l_rax : wpInstrEncOk (iSetcc8 .l .rax) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_movReg32_rax : wpInstrEncOk (iMovReg32 .rax .rax) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_shlImm_rdx_32 : wpInstrEncOk (iShlImm64 .rdx 32) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_orReg_rax_rdx : wpInstrEncOk (iOrReg64 .rax .rdx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_addReg_rax_rbx : wpInstrEncOk (iAddReg64 .rax .rbx) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_load8Z_rax : wpInstrEncOk (iLoad8Z .rax .rax 0) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_load32_rax : wpInstrEncOk (iLoad32 .rax .rax 0) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_load64_rax : wpInstrEncOk (iLoad64 .rax .rax 0) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_store8_rax_rcx : wpInstrEncOk (iStore8 .rax .rcx 0) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_store32_rax_rcx : wpInstrEncOk (iStore32 .rax .rcx 0) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_store64_rax_rcx : wpInstrEncOk (iStore64 .rax .rcx 0) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_lea_rsi_r15_2048 : wpInstrEncOk (iLeaOff64 .rsi .r15 jitWpFrameBytes) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_load64_rax_rdi : wpInstrEncOk (iLoad64 .rax .rdi 0) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_store64_rsi_rax : wpInstrEncOk (iStore64 .rsi .rax 0) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_addImm_r15_2048 : wpInstrEncOk (iAddImm64 .r15 jitWpFrameBytes) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_subImm_r15_2048 : wpInstrEncOk (iSubImm64 .r15 jitWpFrameBytes) :=
  wpInstrEncOk_of_const (by decide)
private theorem eo_ret : wpInstrEncOk iRet := wpInstrEncOk_of_const (by decide)

private theorem lowerWpEntryStub_enc_ok (m : FlatMod0) :
    ∀ ji ∈ lowerWpEntryStub m, wpInstrEncOk ji := by
  intro ji hji
  rw [lowerWpEntryStub_eq_split, List.mem_append, List.mem_cons] at hji
  rcases hji with hpre | rfl | hsuf
  · exact wpInstrEncOk_of_const (List.all_eq_true.mp wpEntryStubPrefix_encOk ji hpre)
  · exact fun off _ => encode_iMovImm32_ok off .rax _
  · exact wpInstrEncOk_of_const (List.all_eq_true.mp wpEntryStubSuffix_encOk ji hsuf)

private theorem lowerWpFnPrologue_enc_ok {cur : Nat} {fn : FlatFn0}
    (hbd : cur + wpFnPrologueBytes fn ≤ wpMaxBytes) :
    ∀ ji ∈ lowerFnPrologue cur fn, wpInstrEncOk ji := by
  intro ji hji
  unfold lowerFnPrologue at hji
  unfold wpFnPrologueBytes fnPrologueBytes wpMaxBytes at hbd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
  rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun off _ => encode_iLeaOff64_r15_ok off .rdi _
  · exact fun off _ => encode_iMovImm32_ok off .rcx _
  · exact eo_cmpImm0_rcx
  · exact fun off hle => encode_iJccRel_ok hle (by omega)
  · exact eo_storeImm64_rdi
  · exact eo_addImm64_rdi_8
  · exact eo_subImm64_rcx_1
  · exact fun off _ => encode_iJmpRel_ok (by omega) (by omega)

private theorem lowerWpBinOp_enc_ok {cur : Nat} {ins : Instr0}
    (hbd : cur + binOpX64Bytes ins ≤ wpMaxBytes) :
    ∀ ji ∈ lowerBinOp cur ins, wpInstrEncOk ji := by
  intro ji hji
  unfold lowerBinOp at hji
  unfold binOpX64Bytes wpMaxBytes at hbd
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  match op with
  | 3 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_addReg_rax_rcx
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 4 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_subReg_rax_rcx
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 5 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_imulReg_rax_rcx
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 6 =>
    change cur + (32 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2 +
      JitX64.slotDispBytes dst) ≤ jitMaxBytes at hbd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact fun off _ => encode_iMovImm32_ok off .rax 0
    · exact eo_cmpImm0_rcx
    · exact fun off hle => encode_iJccRel_ok hle (by omega)
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iMovImm32_ok off .rdx 0
    · exact eo_divReg_rcx
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 7 =>
    change cur + (30 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2 +
      JitX64.slotDispBytes dst) ≤ jitMaxBytes at hbd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_movReg_rdx_rax
    · exact eo_cmpImm0_rcx
    · exact fun off hle => encode_iJccRel_ok hle (by omega)
    · exact fun off _ => encode_iMovImm32_ok off .rdx 0
    · exact eo_divReg_rcx
    · exact fun off _ => encode_iStore64_r15_ok off .rdx dst
  | 8 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_andReg_rax_rcx
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 9 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_orReg_rax_rcx
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 10 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_xorReg_rax_rcx
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 11 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_shlCl_rax
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 12 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_shrCl_rax
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 13 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_sarCl_rax
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 14 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_cmpReg_rax_rcx
    · exact eo_setcc_z_rax
    · exact eo_movzx8_rax
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 15 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_cmpReg_rax_rcx
    · exact eo_setcc_c_rax
    · exact eo_movzx8_rax
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 16 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact eo_cmpReg_rax_rcx
    · exact eo_setcc_l_rax
    · exact eo_movzx8_rax
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst
  | 0 | 1 | 2 | _ + 17 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off .rax src1
    · exact fun off _ => encode_iLoad64_r15_ok off .rcx src2
    · exact fun off _ => encode_iMovImm32_ok off .rax 0
    · exact fun off _ => encode_iStore64_r15_ok off .rax dst

private theorem wpJmpTarget_le {m : FlatMod0} (htot : wpTotalX64Bytes m < wpMaxBytes)
    {fnIdx cur tgtPc : Nat} (hcur : cur ≤ wpMaxBytes) :
    wpJmpTarget m fnIdx cur tgtPc ≤ wpMaxBytes := by
  unfold wpJmpTarget
  cases hfn : getFn? m.fns fnIdx with
  | none => exact hcur
  | some fn =>
    dsimp only
    split
    · rename_i hlt
      obtain ⟨tIns, htIns⟩ := getInstr?_lt_some hlt
      have := wpInstrStartOff_lt_total hfn htIns
      omega
    · exact hcur

private theorem wpCallTarget_le {m : FlatMod0} (htot : wpTotalX64Bytes m < wpMaxBytes)
    {cur tgtFn : Nat} (hcur : cur ≤ wpMaxBytes) :
    wpCallTarget m cur tgtFn ≤ wpMaxBytes := by
  unfold wpCallTarget
  split
  · rename_i hlt
    have hget : ∃ fn, getFn? m.fns tgtFn = some fn := by
      have aux : ∀ (fns : List FlatFn0) (k : Nat), k < fns.length →
          ∃ fn, getFn? fns k = some fn := by
        intro fns; induction fns with
        | nil => intro k hk; simp at hk
        | cons f rest ih =>
          intro k hk
          cases k with
          | zero => exact ⟨f, rfl⟩
          | succ j => exact ih j (by simpa using hk)
      exact aux m.fns tgtFn hlt
    obtain ⟨fn, hfn⟩ := hget
    have := (wpFnStartOff_bound hfn).2
    omega
  · exact hcur

private theorem lowerWpInstrAt_enc_ok {m : FlatMod0} (htot : wpTotalX64Bytes m < wpMaxBytes)
    {fnIdx cur : Nat} {ins : Instr0}
    (hcur : cur + wpInstrX64Bytes ins ≤ wpTotalX64Bytes m) :
    ∀ ji ∈ lowerWpInstrAt m fnIdx cur ins, wpInstrEncOk ji := by
  intro ji hji
  unfold lowerWpInstrAt at hji
  unfold wpInstrX64Bytes at hcur
  dsimp only [wpMaxBytes] at htot
  cases hk : opKind ins.op with
  | constLo =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl
    · exact fun off _ => encode_iMovImm32_ok off _ _
    · exact fun off _ => encode_wp_store64_r15_ok off _ _
  | constHi =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun off _ => encode_wp_load64_r15_ok off _ _
    · exact eo_movReg32_rax
    · exact fun off _ => encode_iMovImm32_ok off _ _
    · exact eo_shlImm_rdx_32
    · exact eo_orReg_rax_rdx
    · exact fun off _ => encode_wp_store64_r15_ok off _ _
  | mov =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl
    · exact fun off _ => encode_wp_load64_r15_ok off _ _
    · exact fun off _ => encode_wp_store64_r15_ok off _ _
  | binOp =>
    rw [hk] at hji hcur; dsimp only at hcur
    exact lowerWpBinOp_enc_ok (by dsimp only [wpMaxBytes]; omega) ji hji
  | load =>
    rw [hk] at hji; dsimp only at hji
    split at hji
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
      rcases hji with rfl | rfl | rfl | rfl
      · exact fun off _ => encode_wp_load64_r15_ok off _ _
      · exact eo_addReg_rax_rbx
      · exact eo_load8Z_rax
      · exact fun off _ => encode_wp_store64_r15_ok off _ _
    · split at hji
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl
        · exact fun off _ => encode_wp_load64_r15_ok off _ _
        · exact eo_addReg_rax_rbx
        · exact eo_load32_rax
        · exact fun off _ => encode_wp_store64_r15_ok off _ _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl
        · exact fun off _ => encode_wp_load64_r15_ok off _ _
        · exact eo_addReg_rax_rbx
        · exact eo_load64_rax
        · exact fun off _ => encode_wp_store64_r15_ok off _ _
  | store =>
    rw [hk] at hji; dsimp only at hji
    split at hji
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
      rcases hji with rfl | rfl | rfl | rfl
      · exact fun off _ => encode_wp_load64_r15_ok off _ _
      · exact fun off _ => encode_wp_load64_r15_ok off _ _
      · exact eo_addReg_rax_rbx
      · exact eo_store8_rax_rcx
    · split at hji
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl
        · exact fun off _ => encode_wp_load64_r15_ok off _ _
        · exact fun off _ => encode_wp_load64_r15_ok off _ _
        · exact eo_addReg_rax_rbx
        · exact eo_store32_rax_rcx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl
        · exact fun off _ => encode_wp_load64_r15_ok off _ _
        · exact fun off _ => encode_wp_load64_r15_ok off _ _
        · exact eo_addReg_rax_rbx
        · exact eo_store64_rax_rcx
  | jmp =>
    rw [hk] at hji hcur; dsimp only at hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    subst hji
    have ht := wpJmpTarget_le htot (fnIdx := fnIdx) (cur := cur) (tgtPc := ins.imm)
      (by dsimp only [wpMaxBytes]; omega)
    exact fun off _ => encode_iJmpRel_ok (by omega) ht
  | jnz =>
    rw [hk] at hji hcur; dsimp only at hcur
    have ht := wpJmpTarget_le htot (fnIdx := fnIdx) (cur := cur) (tgtPc := ins.imm)
      (by dsimp only [wpMaxBytes]; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl
    · exact fun off _ => encode_wp_load64_r15_ok off _ _
    · exact eo_cmpImm0_rax
    · exact fun off hle => encode_iJccRel_ok hle ht
  | call =>
    rw [hk] at hji hcur; dsimp only at hcur
    have ht := wpCallTarget_le htot (cur := cur) (tgtFn := ins.imm)
      (by dsimp only [wpMaxBytes]; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun off _ => encode_wp_leaOff64_r15_ok off _ _
    · exact eo_lea_rsi_r15_2048
    · exact fun off _ => encode_iMovImm32_ok off _ _
    · exact eo_cmpImm0_rcx
    · exact fun off hle => encode_iJccRel_ok hle (by omega)
    · exact eo_load64_rax_rdi
    · exact eo_store64_rsi_rax
    · exact eo_addImm64_rdi_8
    · exact eo_addImm64_rsi_8
    · exact eo_subImm64_rcx_1
    · exact fun off _ => encode_iJmpRel_ok (by omega) (by omega)
    · exact eo_addImm_r15_2048
    · exact fun off _ => encode_iCallRel_ok (by omega) ht
    · exact eo_subImm_r15_2048
    · exact fun off _ => encode_wp_store64_r15_ok off _ _
  | ret =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl
    · exact fun off _ => encode_wp_load64_r15_ok off _ _
    · exact eo_ret
  | checkMem | checkDepth | trap | bad =>
    rw [hk] at hji; cases hji

private theorem lowerWpCodeAux_enc_ok {m : FlatMod0} (htot : wpTotalX64Bytes m < wpMaxBytes)
    (fnIdx : Nat) :
    ∀ (cur : Nat) (code : List Instr0),
      cur + wpCodeX64Bytes code ≤ wpTotalX64Bytes m →
      ∀ ji ∈ lowerWpCodeAux m fnIdx cur code, wpInstrEncOk ji
  | _, [], _, _, hji => nomatch hji
  | cur, ins :: rest, hbd, ji, hji => by
    simp only [wpCodeX64Bytes] at hbd
    simp only [lowerWpCodeAux, List.mem_append] at hji
    rcases hji with h1 | h2
    · exact lowerWpInstrAt_enc_ok htot (by omega) ji h1
    · exact lowerWpCodeAux_enc_ok htot fnIdx (cur + wpInstrX64Bytes ins) rest (by omega) ji h2

private theorem lowerWpFnsAux_enc_ok {m : FlatMod0} (htot : wpTotalX64Bytes m < wpMaxBytes) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0),
      cur + wpFnsX64Bytes fns ≤ wpTotalX64Bytes m →
      ∀ ji ∈ lowerWpFnsAux m fnIdx cur fns, wpInstrEncOk ji
  | _, _, [], _, _, hji => nomatch hji
  | fnIdx, cur, fn :: rest, hbd, ji, hji => by
    simp only [wpFnsX64Bytes, wpFnX64Bytes] at hbd
    simp only [lowerWpFnsAux, lowerWpFnAt, List.mem_append] at hji
    rcases hji with (h1 | h2) | h3
    · exact lowerWpFnPrologue_enc_ok (by omega) ji h1
    · exact lowerWpCodeAux_enc_ok htot fnIdx (cur + wpFnPrologueBytes fn) fn.code (by omega) ji h2
    · exact lowerWpFnsAux_enc_ok htot (fnIdx + 1) (cur + wpFnX64Bytes fn) rest
        (by unfold wpFnX64Bytes; omega) ji h3

/-- **Mode-V x86-64 Compilation Totality (`jitWpCompileMod_ok`):** ANY `FlatMod0` with
`headerOk m = true` and `wpTotalX64Bytes m < wpMaxBytes` compiles cleanly into a `WpCodeOk`
x86-64 `CodeImage` (zero `sfiWrap`, zero `ModuleOk` requirement!). -/
theorem jitWpCompileMod_ok {m : FlatMod0} (hh : headerOk m = true)
    (hsize : wpTotalX64Bytes m < wpMaxBytes) :
    ∃ img, jitWpCompileMod m = .ok img ∧ WpCodeOk m img := by
  have hallMem : ∀ ji ∈ lowerWpMod m, wpInstrEncOk ji := by
    intro ji hji
    simp only [lowerWpMod, List.mem_append] at hji
    rcases hji with h1 | h2
    · exact lowerWpEntryStub_enc_ok m ji h1
    · exact lowerWpFnsAux_enc_ok hsize 0 wpEntryStubBytes m.fns
        (by unfold wpTotalX64Bytes; exact Nat.le_refl _) ji h2
  have hall : ∀ (off : Nat) (ji : JitInstr),
      AtByteOff (lowerWpMod m) 0 off ji → (encodeJitInstr off ji).isOk = true := by
    intro off ji hat
    have hbd := (atByteOff_le_end hat).2
    rw [listBytes_lowerWpMod, Nat.zero_add] at hbd
    exact hallMem ji (atByteOff_mem hat) off (by omega)
  have hok := wpEncodeAux_ok_of_atByteOff (lowerWpMod m) 0 ByteArray.empty hall
  cases he : encodeJitInstrs (lowerWpMod m) with
  | error _ => unfold encodeJitInstrs at he; rw [he] at hok; cases hok
  | ok bytes =>
    let img : CodeImage := { arch := .x86_64, text := bytes, entries := [(jitWpEntrySym, 0)] }
    have hcomp : jitWpCompileMod m = .ok img := by
      unfold jitWpCompileMod
      simp only [hh, hsize, decide_true, Bool.and_self, ↓reduceIte, he, bind, Except.bind, img]
    exact ⟨img, hcomp, (jitWpCompileMod_codeOk hcomp).2⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

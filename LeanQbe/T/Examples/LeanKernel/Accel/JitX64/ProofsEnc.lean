/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Amd64.AsmV2.InstrSound6

/-!
# Layout Indexing, Encoding Totality, & `JitCodeOk` Proofs (`JitX64.ProofsEnc`)

Proves:
1. `ModuleOk` structural extraction helpers (`jitModuleOk_header`, `jitModuleOk_getFn`,
   `jitFnOk_at`, `getInstr?_lt_some`, `getInstr?_some_lt`).
2. Exact per-instruction byte-length and `encodeJitInstr` totality lemmas for every x86-64
   instruction emitted by `JitX64.Lower`.
3. Exact byte-offset layout and `AtByteOff` lookup lemmas for `lowerMod m`: entry stub
   (`0..158`), function prologues (`fnStartOff m fnIdx .. +fnPrologueBytes`), and lowered
   instructions (`instrStartOff m fnIdx pc .. +instrX64Bytes`).
4. ABI cleanliness (`dirClean`), `noBareRelLabelInstr`, and direct `Amd64/AsmV2` encoding totality:
   - `jitCompileMod_codeOk`: `jitCompileMod p = .ok img → JitCodeOk (sfiWrap p) img`
   - `jitCompileMod_ok`:
     `totalX64Bytes (sfiWrap p) < jitMaxBytes → ∃ img, jitCompileMod p = .ok img ∧ JitCodeOk ...`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open Kraken.X64

public section

/-! ## 1. `ModuleOk` Extraction Helpers -/

private theorem fnsRegsOk_get {fns : List FlatFn0} (h : fnsRegsOk fns = true) :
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

private theorem fnsOkBool_get {allFns fns : List FlatFn0} (h : fnsOkBool allFns fns = true) :
    ∀ {i : Nat} {fn : FlatFn0}, getFn? fns i = some fn → fnOkBool allFns fn = true := by
  induction fns with
  | nil => intro i fn hf; cases hf
  | cons f rest ih =>
    simp only [fnsOkBool, Bool.and_eq_true] at h
    intro i fn hf
    cases i with
    | zero => cases hf; exact h.1
    | succ k => exact ih h.2 hf

private theorem codeOkAux_get {fns : List FlatFn0} {fn : FlatFn0} :
    ∀ (off : Nat) (suf : List Instr0),
      codeOkAux fns fn off suf = true →
      ∀ {k : Nat} {ins : Instr0}, getInstr? suf k = some ins →
        instrValidRaw fns fn ins = true ∧
        guardAtOk fn.code (off + k) ins = true ∧
        jumpTargetOk fn.code ins = true := by
  intro off suf hok
  induction suf generalizing off with
  | nil => intro k ins hi; cases hi
  | cons x rest ih =>
    simp only [codeOkAux, Bool.and_eq_true] at hok
    intro k ins hi
    cases k with
    | zero =>
      cases hi
      simpa using ⟨hok.1.1.1, hok.1.1.2, hok.1.2⟩
    | succ j =>
      have := ih (off + 1) hok.2 hi
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem jitModuleOk_header {m : FlatMod0} (hm : ModuleOk m) :
    m.outLen ≤ maxBufLen ∧ m.maxDepth ≤ maxAllowedDepth ∧
    ∃ fn0 rest, m.fns = fn0 :: rest ∧ fn0.numArgs = abiNumArgs ∧
      abiNumArgs ≤ fn0.numRegs := by
  unfold ModuleOk moduleOkBool at hm
  simp only [Bool.and_eq_true] at hm
  have hhdr := hm.1
  cases hfs : m.fns with
  | nil => simp [headerOk, hfs] at hhdr
  | cons fn0 rest =>
    simp only [headerOk, hfs, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hhdr
    exact ⟨hhdr.1.1.1.1, hhdr.1.1.1.2, fn0, rest, rfl, hhdr.1.1.2, hhdr.1.2⟩

theorem jitModuleOk_getFn {m : FlatMod0} (hm : ModuleOk m) {i : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns i = some fn) :
    fnOkBool m.fns fn = true ∧ fn.numArgs ≤ fn.numRegs ∧ fn.numRegs ≤ maxRegs := by
  unfold ModuleOk moduleOkBool at hm
  simp only [Bool.and_eq_true] at hm
  have hfnOk := fnsOkBool_get hm.2 hf
  have hhdr := hm.1
  cases hfs : m.fns with
  | nil => simp [headerOk, hfs] at hhdr
  | cons fn0 rest =>
    simp only [headerOk, hfs, Bool.and_eq_true] at hhdr
    rw [hfs] at hfnOk hf
    exact ⟨hfnOk, fnsRegsOk_get hhdr.2 hf⟩

theorem jitFnOk_at {fns : List FlatFn0} {fn : FlatFn0} (hfn : fnOkBool fns fn = true)
    {pc : Nat} {ins : Instr0} (hi : getInstr? fn.code pc = some ins) :
    instrValidRaw fns fn ins = true ∧
    guardAtOk fn.code pc ins = true ∧
    jumpTargetOk fn.code ins = true := by
  unfold fnOkBool at hfn
  simp only [Bool.and_eq_true] at hfn
  simpa using codeOkAux_get 0 fn.code hfn.2 hi

theorem getInstr?_lt_some {code : List Instr0} {pc : Nat} (hlt : pc < code.length) :
    ∃ ins, getInstr? code pc = some ins := by
  induction code generalizing pc with
  | nil => simp at hlt
  | cons x rest ih =>
    cases pc with
    | zero => exact ⟨x, rfl⟩
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hlt)

theorem getInstr?_some_lt {code : List Instr0} {pc : Nat} {ins : Instr0}
    (h : getInstr? code pc = some ins) : pc < code.length := by
  induction code generalizing pc with
  | nil => cases h
  | cons _ rest ih =>
    cases pc with
    | zero => simp
    | succ k => exact Nat.succ_lt_succ (ih h)

/-! ## 2. Per-Instruction Byte Lengths & Encoding Totality -/

private theorem encodeJitInstr_to_dir {curOff : Nat} {ji : JitInstr} {bs : List UInt8}
    (h : encodeJitInstr curOff ji = .ok bs) :
    ∃ brIdx', encodeDirectiveAt .allRel32 (jitInstrLookup ji) curOff 0
      (.instr (jitInstrToKraken ji)) = .ok (bs, brIdx') := by
  unfold encodeJitInstr at h
  dsimp only [bind, Except.bind] at h
  cases hd : encodeDirectiveAt .allRel32 (jitInstrLookup ji) curOff 0
      (.instr (jitInstrToKraken ji)) with
  | error _ => rw [hd] at h; cases h
  | ok pair =>
    rw [hd] at h
    rcases pair with ⟨bs', br'⟩
    cases h
    exact ⟨br', rfl⟩

theorem encodeJitInstr_sound_len {curOff : Nat} {ji : JitInstr} {bs : List UInt8}
    (h : encodeJitInstr curOff ji = .ok bs) :
    bs.length = jitInstrBytes ji ∧ 1 ≤ bs.length ∧ bs.length ≤ 15 := by
  obtain ⟨br', hdir⟩ := encodeJitInstr_to_dir h
  have hsnd := (encodeDirectiveAt_instr_sound (baseAddr := 0)
    (labels := (jitInstrLabels 0 ji).label!)
    (fun sym tpc hl => by cases ji <;> cases hl; rfl) hdir).1
  refine ⟨?_, hsnd.2.1, hsnd.2.2⟩
  unfold jitInstrBytes
  rw [hsnd.1]

private theorem int64_ofNat_toInt_small {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  change (Int64.ofNat n).toBitVec.toInt = (n : Int)
  rw [Int64.toBitVec_ofNat', BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]

private theorem int64_ofInt_toInt_small {v : Int} (hlo : -(2 ^ 63 : Int) ≤ v)
    (hhi : v < 2 ^ 63) : (Int64.ofInt v).toInt = v := by
  change (Int64.ofInt v).toBitVec.toInt = v
  rw [Int64.toBitVec_ofInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem checkSignedBits_32_ok {v : Int} (name : String)
    (hlo : -(2 ^ 31 : Int) ≤ v) (hhi : v < 2 ^ 31) :
    checkSignedBits name 32 v = .ok (BitVec.ofInt 32 v) := by
  unfold checkSignedBits
  have h1 : (-(Int.ofNat (1 <<< (32 - 1))) : Int) = -(2 ^ 31 : Int) := by decide
  have h2 : (Int.ofNat ((1 <<< (32 - 1)) - 1) : Int) = 2 ^ 31 - 1 := by decide
  rw [h1, h2]
  have hf1 : decide (v < -(2 ^ 31 : Int)) = false := decide_eq_false (by omega)
  have hf2 : decide (v > 2 ^ 31 - 1) = false := decide_eq_false (by omega)
  simp only [hf1, hf2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem resolveDisp_r15_slotOff (r : Nat) :
    ∃ d : Disp,
      resolveDisp .r15 (.int64 (Int64.ofNat (slotOff r))) = .ok d ∧
      (dispBytes d).length = slotDispBytes r := by
  let k : Nat := r % 256
  have hidxLt : k < 256 := Nat.mod_lt _ (by decide)
  have htoInt : (Int64.ofNat (slotOff r)).toInt = (8 * (k : Int)) := by
    change (Int64.ofNat (8 * k)).toInt = _
    rw [int64_ofNat_toInt_small (by omega)]; omega
  unfold resolveDisp
  dsimp only [evalConstInt, bind, Except.bind]
  rw [htoInt, checkSignedBits_32_ok "disp32" (by omega) (by omega)]
  by_cases h0 : k = 0
  · have hd0 : (BitVec.ofInt 32 (8 * (k : Int)) == 0#32) = true := by
      rw [h0]; decide
    have hsd : slotDispBytes r = 0 := by
      unfold slotDispBytes; change (if k == 0 then 0 else if k ≤ 15 then 1 else 4) = 0; simp [h0]
    simp only [hd0, ↓reduceIte, hsd]
    exact ⟨.none, rfl, rfl⟩
  · have hne0 : BitVec.ofInt 32 (8 * (k : Int)) ≠ 0#32 := by
      intro h
      have hn := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofInt] at hn
      change ((8 * (k : Int) % (2 ^ 32 : Int)).toNat) = 0 at hn
      have : (8 * (k : Int) % (2 ^ 32 : Int)).toNat = 8 * k := by omega
      omega
    have hdF : (BitVec.ofInt 32 (8 * (k : Int)) == 0#32) = false :=
      beq_false_of_ne hne0
    simp only [hdF, Bool.false_eq_true, ↓reduceIte]
    by_cases h15 : k ≤ 15
    · have hc1 : decide (-128 ≤ 8 * (k : Int)) = true := decide_eq_true (by omega)
      have hc2 : decide (8 * (k : Int) ≤ 127) = true := decide_eq_true (by omega)
      have hsd : slotDispBytes r = 1 := by
        unfold slotDispBytes
        change (if k == 0 then 0 else if k ≤ 15 then 1 else 4) = 1
        simp [h0, h15]
      simp only [hc1, hc2, Bool.and_self, ↓reduceIte, hsd]
      exact ⟨.disp8 (BitVec.ofInt 8 (8 * (k : Int))), rfl, rfl⟩
    · have hc2 : decide (8 * (k : Int) ≤ 127) = false := decide_eq_false (by omega)
      have hsd : slotDispBytes r = 4 := by
        unfold slotDispBytes
        change (if k == 0 then 0 else if k ≤ 15 then 1 else 4) = 4
        simp [h0, h15]
      simp only [hc2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hsd]
      exact ⟨.disp32 (BitVec.ofInt 32 (8 * (k : Int))), rfl, rfl⟩

theorem jitInstrBytes_iMovImm32 (dst : Reg64) (n : Nat) :
    jitInstrBytes (iMovImm32 dst n) = if regHi1 dst then 6 else 5 := by
  unfold jitInstrBytes dirByteLen jitInstrToKraken iMovImm32 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveReg64, resolveImmVal, evalConstInt, bind, Except.bind, r32]
  cases dst <;> rfl

theorem jitInstrBytes_iMovImm32_rax (n : Nat) : jitInstrBytes (iMovImm32 .rax n) = 5 :=
  jitInstrBytes_iMovImm32 .rax n

theorem jitInstrBytes_iMovImm32_rcx (n : Nat) : jitInstrBytes (iMovImm32 .rcx n) = 5 :=
  jitInstrBytes_iMovImm32 .rcx n

theorem jitInstrBytes_iMovImm32_rdx (n : Nat) : jitInstrBytes (iMovImm32 .rdx n) = 5 :=
  jitInstrBytes_iMovImm32 .rdx n

theorem jitInstrBytes_iMovImm32_r12 (n : Nat) : jitInstrBytes (iMovImm32 .r12 n) = 6 :=
  jitInstrBytes_iMovImm32 .r12 n

theorem encode_iMovImm32_ok (curOff : Nat) (dst : Reg64) (n : Nat) :
    (encodeJitInstr curOff (iMovImm32 dst n)).isOk = true := by
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iMovImm32 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveReg64, resolveImmVal, evalConstInt, bind, Except.bind, r32]
  cases dst <;> rfl

private theorem encodePacket_r15_baseDisp_len (ic : String) (opc : UInt8) (reg : Reg64) (d : Disp) :
    (encodePacket {
      iclass := ic
      spine := mkLegacySpine .W64 false (regHi1 reg) (.mem (.baseDisp .r15 d)) false
      opcodes := [opc]
      modrm? := some (regLo3 reg, .mem (.baseDisp .r15 d)) }).length =
      3 + (dispBytes d).length := by
  have hsp : encodeSpine (mkLegacySpine .W64 false (regHi1 reg) (.mem (.baseDisp .r15 d)) false) =
      [mkRexByte true (regHi1 reg) false true] := rfl
  have hrm : encodeRm (regLo3 reg) (.mem (.baseDisp .r15 d)) =
      mkModRM (dispMod d) (regLo3 reg) 7#3 :: dispBytes d := rfl
  have himm : AsmV2.encodeImm Imm.none = [] := rfl
  unfold encodePacket
  dsimp only
  rw [hsp, hrm, himm]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem jitInstrBytes_iLoad64_r15 (dst : Reg64) (r : Nat) :
    jitInstrBytes (iLoad64 dst .r15 (slotOff r)) = 3 + slotDispBytes r := by
  obtain ⟨d, hd, hlen⟩ := resolveDisp_r15_slotOff r
  have hw8 : (Width.W64 == Width.W8) = false := rfl
  unfold jitInstrBytes dirByteLen jitInstrToKraken iLoad64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveReg64, resolveMemAddr, addrBase, bind, Except.bind, r64]
  rw [hd]
  dsimp only [bind, Except.bind]
  simp only [hw8, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [encodePacket_r15_baseDisp_len, hlen]

theorem encode_iLoad64_r15_ok (curOff : Nat) (dst : Reg64) (r : Nat) :
    (encodeJitInstr curOff (iLoad64 dst .r15 (slotOff r))).isOk = true := by
  obtain ⟨d, hd, _⟩ := resolveDisp_r15_slotOff r
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iLoad64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveReg64, resolveMemAddr, addrBase, bind, Except.bind, r64]
  rw [hd]; rfl

theorem jitInstrBytes_iStore64_r15 (src : Reg64) (r : Nat) :
    jitInstrBytes (iStore64 .r15 src (slotOff r)) = 3 + slotDispBytes r := by
  obtain ⟨d, hd, hlen⟩ := resolveDisp_r15_slotOff r
  have hw8 : (Width.W64 == Width.W8) = false := rfl
  unfold jitInstrBytes dirByteLen jitInstrToKraken iStore64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveRm, resolveReg64, resolveMemAddr, addrBase, bind, Except.bind, r64]
  rw [hd]
  dsimp only [bind, Except.bind]
  simp only [hw8, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [encodePacket_r15_baseDisp_len, hlen]

theorem encode_iStore64_r15_ok (curOff : Nat) (src : Reg64) (r : Nat) :
    (encodeJitInstr curOff (iStore64 .r15 src (slotOff r))).isOk = true := by
  obtain ⟨d, hd, _⟩ := resolveDisp_r15_slotOff r
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iStore64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveRm, resolveReg64, resolveMemAddr, addrBase, bind, Except.bind, r64]
  rw [hd]; rfl

theorem jitInstrBytes_iLeaOff64_r15 (dst : Reg64) (r : Nat) :
    jitInstrBytes (iLeaOff64 dst .r15 (slotOff r)) = 3 + slotDispBytes r := by
  obtain ⟨d, hd, hlen⟩ := resolveDisp_r15_slotOff r
  have hw8 : (Width.W64 == Width.W8) = false := rfl
  unfold jitInstrBytes dirByteLen jitInstrToKraken iLeaOff64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, withRipEst,
    resolveReg64, resolveMemAddr, addrBase, bind, Except.bind, r64]
  rw [hd]
  dsimp only [bind, Except.bind]
  simp only [hw8, Bool.false_eq_true, ↓reduceIte]
  rw [encodePacket_r15_baseDisp_len, hlen]

theorem encode_iLeaOff64_r15_ok (curOff : Nat) (dst : Reg64) (r : Nat) :
    (encodeJitInstr curOff (iLeaOff64 dst .r15 (slotOff r))).isOk = true := by
  obtain ⟨d, hd, _⟩ := resolveDisp_r15_slotOff r
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iLeaOff64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, withRipEst,
    resolveReg64, resolveMemAddr, addrBase, bind, Except.bind, r64]
  rw [hd]; rfl

theorem jitInstrBytes_iJmpRel (fromOff toOff : Nat) :
    jitInstrBytes (iJmpRel fromOff toOff) = 5 := rfl

theorem jitInstrBytes_iCallRel (fromOff toOff : Nat) :
    jitInstrBytes (iCallRel fromOff toOff) = 5 := rfl

theorem jitInstrBytes_iJccRel (cc : CondCode) (toOff : Nat) :
    jitInstrBytes (iJccRel cc toOff) = 6 := rfl

theorem encode_iJmpRel_ok {curOff fromOff toOff : Nat}
    (hf : fromOff + 5 ≤ jitMaxBytes) (ht : toOff ≤ jitMaxBytes) :
    (encodeJitInstr curOff (iJmpRel fromOff toOff)).isOk = true := by
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iJmpRel rawInstr
  dsimp only [isRelBranchInstr, extractRelLabel?, evalConstInt, Except.map,
    RelaxChoices.allRel32, RelaxChoices.isShortBranch, resolveBranchPacket,
    bind, Except.bind, pure, Except.pure]
  have hto : (Int64.ofInt ((toOff : Int) - ((fromOff + 5 : Nat) : Int))).toInt =
      (toOff : Int) - ((fromOff + 5 : Nat) : Int) :=
    int64_ofInt_toInt_small (by dsimp only [jitMaxBytes] at *; omega)
      (by dsimp only [jitMaxBytes] at *; omega)
  rw [hto, checkSignedBits_32_ok "near branch"
    (by dsimp only [jitMaxBytes] at *; omega) (by dsimp only [jitMaxBytes] at *; omega)]
  rfl

theorem encode_iCallRel_ok {curOff fromOff toOff : Nat}
    (hf : fromOff + 5 ≤ jitMaxBytes) (ht : toOff ≤ jitMaxBytes) :
    (encodeJitInstr curOff (iCallRel fromOff toOff)).isOk = true := by
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iCallRel rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, extractRelLabel?, evalConstInt, Except.map,
    bind, Except.bind]
  have hto : (Int64.ofInt ((toOff : Int) - ((fromOff + 5 : Nat) : Int))).toInt =
      (toOff : Int) - ((fromOff + 5 : Nat) : Int) :=
    int64_ofInt_toInt_small (by dsimp only [jitMaxBytes] at *; omega)
      (by dsimp only [jitMaxBytes] at *; omega)
  rw [hto, checkSignedBits_32_ok "call rel32"
    (by dsimp only [jitMaxBytes] at *; omega) (by dsimp only [jitMaxBytes] at *; omega)]
  rfl

theorem encode_iJccRel_ok {curOff toOff : Nat} {cc : CondCode}
    (hc : curOff + 6 ≤ jitMaxBytes) (ht : toOff ≤ jitMaxBytes) :
    (encodeJitInstr curOff (iJccRel cc toOff)).isOk = true := by
  have hem : ("L".isEmpty) = false := rfl
  have hget : (#[].getD 0 false) = false := rfl
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken jitInstrLookup iJccRel
  dsimp only [isRelBranchInstr, RelaxChoices.allRel32, RelaxChoices.isShortBranch,
    resolveBranchPacket, bind, Except.bind, pure, Except.pure]
  simp only [hem, hget, Bool.false_eq_true, ↓reduceIte]
  rw [checkSignedBits_32_ok "near branch"
    (by dsimp only [jitMaxBytes] at *; omega) (by dsimp only [jitMaxBytes] at *; omega)]
  rfl

/-! ## 3. Exact Layout Byte-Length & `AtByteOff` Lookup Lemmas -/

theorem listBytes_append (xs ys : List JitInstr) :
    listBytes (xs ++ ys) = listBytes xs + listBytes ys := by
  induction xs with
  | nil => simp [listBytes]
  | cons x rest ih => simp [listBytes, ih, Nat.add_assoc]

theorem atByteOff_mem {xs : List JitInstr} {cur off : Nat} {ji : JitInstr}
    (h : AtByteOff xs cur off ji) : ji ∈ xs := by
  induction xs generalizing cur with
  | nil => cases h
  | cons x rest ih =>
    rcases h with ⟨_, rfl⟩ | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hrest)

theorem atByteOff_le_end {xs : List JitInstr} {cur off : Nat} {ji : JitInstr}
    (h : AtByteOff xs cur off ji) :
    cur ≤ off ∧ off + jitInstrBytes ji ≤ cur + listBytes xs := by
  induction xs generalizing cur with
  | nil => cases h
  | cons x rest ih =>
    rcases h with ⟨rfl, rfl⟩ | hrest
    · simp only [listBytes]; omega
    · have ⟨h1, h2⟩ := ih hrest
      simp only [listBytes]; omega

theorem atByteOff_append_left (xs ys : List JitInstr) {cur off : Nat} {ji : JitInstr}
    (h : AtByteOff xs cur off ji) : AtByteOff (xs ++ ys) cur off ji := by
  induction xs generalizing cur with
  | nil => cases h
  | cons x rest ih =>
    rcases h with ⟨rfl, rfl⟩ | hrest
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (ih hrest)

theorem atByteOff_append_right (xs ys : List JitInstr) {cur off : Nat} {ji : JitInstr}
    (h : AtByteOff ys (cur + listBytes xs) off ji) : AtByteOff (xs ++ ys) cur off ji := by
  induction xs generalizing cur with
  | nil => simpa [listBytes] using h
  | cons x rest ih =>
    refine Or.inr (ih ?_)
    simpa [listBytes, Nat.add_assoc] using h

private def entryStubPart1 : List JitInstr :=
  [ iPush .rbx, iPush .rbp, iPush .r12, iPush .r13, iPush .r14, iPush .r15
  , iMovReg64 .rbx .rdx, iMovReg64 .rbp .rcx, iMovReg64 .r14 .r8
  , iStore64 .r14 .r9 8
  , iLeaOff64 .r15 .r14 jitFrameHdrBytes ]

private def entryStubPart2 : List JitInstr :=
  [ iMovReg64 .r13 .rsp
  , iMovReg64 .rdx .rbx, iMovReg64 .rcx .rsi, iCmpImm0 .rcx, iJccRel .z jitZeroSetupOff
  , iLoad8Z .rax .rdi 0, iStore8 .rdx .rax 0, iAddImm64 .rdi 1, iAddImm64 .rdx 1
  , iSubImm64 .rcx 1, iJmpRel 70 jitCopyLoopOff
  , iMovReg64 .rcx .rbp, iSubReg64 .rcx .rsi, iMovImm32 .rax 0
  , iCmpImm0 .rcx, iJccRel .z jitAbiInitOff
  , iStore8 .rdx .rax 0, iAddImm64 .rdx 1, iSubImm64 .rcx 1, iJmpRel 106 jitZeroLoopOff
  , iStoreImm64 .r15 0 0, iStore64 .r15 .rsi 8, iStore64 .r15 .rsi 16 ]

private def entryStubPart3 : List JitInstr :=
  [ iStore64 .r15 .rax 24, iAddReg64 .rax .rsi, iStore64 .r15 .rax 32
  , iMovReg64 .rdx .rbp, iSubReg64 .rdx .rax, iStore64 .r15 .rdx 40
  , iCallRel 152 jitEntryStubBytes
  , iStoreImm64 .r14 0 0, iPop .r15, iPop .r14, iPop .r13, iPop .r12, iPop .rbp, iPop .rbx, iRet
  , iStoreImm64 .r14 0 1, iMovImm32 .rax 0, iMovReg64 .rsp .r13
  , iPop .r15, iPop .r14, iPop .r13, iPop .r12, iPop .rbp, iPop .rbx, iRet
  , iStoreImm64 .r14 0 2, iMovImm32 .rax 0, iMovReg64 .rsp .r13
  , iPop .r15, iPop .r14, iPop .r13, iPop .r12, iPop .rbp, iPop .rbx, iRet ]

private theorem lowerEntryStub_eq_split (m : FlatMod0) :
    lowerEntryStub m =
      entryStubPart1 ++ iMovImm32 .r12 (m.maxDepth % u32Mod) ::
        (entryStubPart2 ++ iMovImm32 .rax (m.outLen % u32Mod) :: entryStubPart3) :=
  rfl

private theorem listBytes_entryStubPart1 : listBytes entryStubPart1 = 27 := by decide
private theorem listBytes_entryStubPart2 : listBytes entryStubPart2 = 93 := by decide
private theorem listBytes_entryStubPart3 : listBytes entryStubPart3 = 96 := by decide
theorem listBytes_lowerFuelPrefix : listBytes lowerFuelPrefix = jitFuelPrefixBytes := by decide

-- Constant instruction byte-length lemmas (computed once, reused across layout & StepRules)
private theorem jb_cmpImm0_rcx : jitInstrBytes (iCmpImm0 .rcx) = 4 := rfl
private theorem jb_cmpImm0_rax : jitInstrBytes (iCmpImm0 .rax) = 4 := rfl
private theorem jb_cmpImm0_r12 : jitInstrBytes (iCmpImm0 .r12) = 4 := rfl
private theorem jb_storeImm64_rdi : jitInstrBytes (iStoreImm64 .rdi 0 0) = 7 := rfl
private theorem jb_addImm64_rdi_8 : jitInstrBytes (iAddImm64 .rdi 8) = 4 := rfl
private theorem jb_addImm64_rsi_8 : jitInstrBytes (iAddImm64 .rsi 8) = 4 := rfl
private theorem jb_subImm64_rcx_1 : jitInstrBytes (iSubImm64 .rcx 1) = 4 := rfl
private theorem jb_addReg_rax_rcx : jitInstrBytes (iAddReg64 .rax .rcx) = 3 := rfl
private theorem jb_subReg_rax_rcx : jitInstrBytes (iSubReg64 .rax .rcx) = 3 := rfl
private theorem jb_imulReg_rax_rcx : jitInstrBytes (iImulReg64 .rax .rcx) = 4 := rfl
private theorem jb_divReg_rcx : jitInstrBytes (iDivReg64 .rcx) = 3 := rfl
private theorem jb_movReg_rdx_rax : jitInstrBytes (iMovReg64 .rdx .rax) = 3 := rfl
private theorem jb_andReg_rax_rcx : jitInstrBytes (iAndReg64 .rax .rcx) = 3 := rfl
private theorem jb_orReg_rax_rcx : jitInstrBytes (iOrReg64 .rax .rcx) = 3 := rfl
private theorem jb_xorReg_rax_rcx : jitInstrBytes (iXorReg64 .rax .rcx) = 3 := rfl
private theorem jb_shlCl_rax : jitInstrBytes (iShlCl64 .rax) = 3 := rfl
private theorem jb_shrCl_rax : jitInstrBytes (iShrCl64 .rax) = 3 := rfl
private theorem jb_sarCl_rax : jitInstrBytes (iSarCl64 .rax) = 3 := rfl
private theorem jb_cmpReg_rax_rcx : jitInstrBytes (iCmpReg64 .rax .rcx) = 3 := rfl
private theorem jb_movzx8_rax : jitInstrBytes (iMovzx8To64 .rax .rax) = 4 := rfl
private theorem jb_setcc_z_rax : jitInstrBytes (iSetcc8 .z .rax) = 3 := rfl
private theorem jb_setcc_c_rax : jitInstrBytes (iSetcc8 .c .rax) = 3 := rfl
private theorem jb_setcc_l_rax : jitInstrBytes (iSetcc8 .l .rax) = 3 := rfl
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
private theorem jb_lea_rsi_r15_2048 : jitInstrBytes (iLeaOff64 .rsi .r15 jitFrameBytes) = 7 := rfl
private theorem jb_load64_rax_rdi : jitInstrBytes (iLoad64 .rax .rdi 0) = 3 := rfl
private theorem jb_store64_rsi_rax : jitInstrBytes (iStore64 .rsi .rax 0) = 3 := rfl
private theorem jb_addImm_r15_2048 : jitInstrBytes (iAddImm64 .r15 jitFrameBytes) = 7 := rfl
private theorem jb_subImm_r12_1 : jitInstrBytes (iSubImm64 .r12 1) = 4 := rfl
private theorem jb_subImm_r15_2048 : jitInstrBytes (iSubImm64 .r15 jitFrameBytes) = 7 := rfl
private theorem jb_addImm_r12_1 : jitInstrBytes (iAddImm64 .r12 1) = 4 := rfl
private theorem jb_ret : jitInstrBytes iRet = 1 := rfl
private theorem jb_movReg_rcx_rbp : jitInstrBytes (iMovReg64 .rcx .rbp) = 3 := rfl
private theorem jb_subReg_rcx_rdx : jitInstrBytes (iSubReg64 .rcx .rdx) = 3 := rfl
private theorem jb_cmpReg_rcx_rax : jitInstrBytes (iCmpReg64 .rcx .rax) = 3 := rfl

theorem listBytes_lowerEntryStub (m : FlatMod0) :
    listBytes (lowerEntryStub m) = jitEntryStubBytes := by
  rw [lowerEntryStub_eq_split, listBytes_append, listBytes, listBytes_append, listBytes,
    jitInstrBytes_iMovImm32_r12, jitInstrBytes_iMovImm32_rax,
    listBytes_entryStubPart1, listBytes_entryStubPart2, listBytes_entryStubPart3]

theorem listBytes_lowerFnPrologue (cur : Nat) (fn : FlatFn0) :
    listBytes (lowerFnPrologue cur fn) = fnPrologueBytes fn := by
  unfold lowerFnPrologue fnPrologueBytes
  simp only [listBytes, jitInstrBytes_iLeaOff64_r15, jitInstrBytes_iMovImm32_rcx,
    jitInstrBytes_iJccRel, jitInstrBytes_iJmpRel,
    jb_cmpImm0_rcx, jb_storeImm64_rdi, jb_addImm64_rdi_8, jb_subImm64_rcx_1]
  omega

theorem listBytes_lowerBinOp (cur : Nat) (ins : Instr0) :
    listBytes (lowerBinOp cur ins) = binOpX64Bytes ins := by
  unfold lowerBinOp binOpX64Bytes
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    simp only [listBytes, jitInstrBytes_iLoad64_r15, jitInstrBytes_iStore64_r15,
      jitInstrBytes_iMovImm32_rax, jitInstrBytes_iMovImm32_rdx, jitInstrBytes_iJccRel,
      jb_addReg_rax_rcx, jb_subReg_rax_rcx, jb_imulReg_rax_rcx, jb_cmpImm0_rcx,
      jb_divReg_rcx, jb_movReg_rdx_rax, jb_andReg_rax_rcx, jb_orReg_rax_rcx,
      jb_xorReg_rax_rcx, jb_shlCl_rax, jb_shrCl_rax, jb_sarCl_rax, jb_cmpReg_rax_rcx,
      jb_movzx8_rax, jb_setcc_z_rax, jb_setcc_c_rax, jb_setcc_l_rax]
    omega
  | _ + 17 =>
    simp only [listBytes, jitInstrBytes_iLoad64_r15, jitInstrBytes_iStore64_r15,
      jitInstrBytes_iMovImm32_rax]
    omega

theorem listBytes_lowerInstrBodyAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    listBytes (lowerInstrBodyAt m fnIdx cur ins) = instrBodyX64Bytes ins := by
  unfold lowerInstrBodyAt instrBodyX64Bytes
  cases opKind ins.op with
  | constLo =>
    simp only [listBytes, jitInstrBytes_iMovImm32_rax, jitInstrBytes_iStore64_r15]
    omega
  | constHi =>
    simp only [listBytes, jitInstrBytes_iLoad64_r15, jitInstrBytes_iMovImm32_rdx,
      jitInstrBytes_iStore64_r15, jb_movReg32_rax, jb_shlImm_rdx_32, jb_orReg_rax_rdx]
    omega
  | mov =>
    simp only [listBytes, jitInstrBytes_iLoad64_r15, jitInstrBytes_iStore64_r15]
    omega
  | binOp => exact listBytes_lowerBinOp cur ins
  | load =>
    dsimp only
    split
    · simp only [listBytes, jitInstrBytes_iLoad64_r15, jitInstrBytes_iStore64_r15,
        jb_addReg_rax_rbx, jb_load8Z_rax]
      omega
    · split
      · simp only [listBytes, jitInstrBytes_iLoad64_r15, jitInstrBytes_iStore64_r15,
          jb_addReg_rax_rbx, jb_load32_rax]
        omega
      · simp only [listBytes, jitInstrBytes_iLoad64_r15, jitInstrBytes_iStore64_r15,
          jb_addReg_rax_rbx, jb_load64_rax]
        omega
  | store =>
    dsimp only
    split
    · simp only [listBytes, jitInstrBytes_iLoad64_r15, jb_addReg_rax_rbx, jb_store8_rax_rcx]
      omega
    · split
      · simp only [listBytes, jitInstrBytes_iLoad64_r15, jb_addReg_rax_rbx, jb_store32_rax_rcx]
        omega
      · simp only [listBytes, jitInstrBytes_iLoad64_r15, jb_addReg_rax_rbx, jb_store64_rax_rcx]
        omega
  | jmp => simp only [listBytes, jitInstrBytes_iJmpRel]
  | jnz =>
    simp only [listBytes, jitInstrBytes_iLoad64_r15, jitInstrBytes_iJccRel, jb_cmpImm0_rax]
    omega
  | call =>
    simp only [listBytes, jitInstrBytes_iLeaOff64_r15, jitInstrBytes_iMovImm32_rcx,
      jitInstrBytes_iJccRel, jitInstrBytes_iJmpRel, jitInstrBytes_iCallRel,
      jitInstrBytes_iStore64_r15, jb_lea_rsi_r15_2048, jb_cmpImm0_rcx, jb_load64_rax_rdi,
      jb_store64_rsi_rax, jb_addImm64_rdi_8, jb_addImm64_rsi_8, jb_subImm64_rcx_1,
      jb_addImm_r15_2048, jb_subImm_r12_1, jb_subImm_r15_2048, jb_addImm_r12_1]
    omega
  | ret =>
    simp only [listBytes, jitInstrBytes_iLoad64_r15, jb_ret]
    omega
  | checkMem =>
    simp only [listBytes, jitInstrBytes_iLoad64_r15, jitInstrBytes_iMovImm32_rdx,
      jitInstrBytes_iJccRel, jb_movReg_rcx_rbp, jb_subReg_rcx_rdx, jb_cmpReg_rcx_rax]
    omega
  | checkDepth =>
    simp only [listBytes, jitInstrBytes_iJccRel, jb_cmpImm0_r12]
  | trap | bad => simp only [listBytes, jitInstrBytes_iJmpRel]

theorem listBytes_lowerInstrAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    listBytes (lowerInstrAt m fnIdx cur ins) = instrX64Bytes ins := by
  unfold lowerInstrAt instrX64Bytes
  rw [listBytes_append, listBytes_lowerFuelPrefix, listBytes_lowerInstrBodyAt]

theorem listBytes_lowerCodeAux (m : FlatMod0) (fnIdx cur : Nat) (code : List Instr0) :
    listBytes (lowerCodeAux m fnIdx cur code) = codeX64Bytes code := by
  induction code generalizing cur with
  | nil => rfl
  | cons ins rest ih =>
    simp only [lowerCodeAux, codeX64Bytes, listBytes_append, listBytes_lowerInstrAt, ih]

theorem listBytes_lowerFnAt (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) :
    listBytes (lowerFnAt m fnIdx cur fn) = fnX64Bytes fn := by
  simp only [lowerFnAt, fnX64Bytes, listBytes_append, listBytes_lowerFnPrologue,
    listBytes_lowerCodeAux]

theorem listBytes_lowerFnsAux (m : FlatMod0) (fnIdx cur : Nat) (fns : List FlatFn0) :
    listBytes (lowerFnsAux m fnIdx cur fns) = fnsX64Bytes fns := by
  induction fns generalizing fnIdx cur with
  | nil => rfl
  | cons fn rest ih =>
    simp only [lowerFnsAux, fnsX64Bytes, listBytes_append, listBytes_lowerFnAt, ih]

theorem listBytes_lowerMod (m : FlatMod0) :
    listBytes (lowerMod m) = totalX64Bytes m := by
  simp only [lowerMod, totalX64Bytes, listBytes_append, listBytes_lowerEntryStub,
    listBytes_lowerFnsAux]

theorem fnStartOffAux_add (acc delta : Nat) (fns : List FlatFn0) (k : Nat) :
    fnStartOffAux (acc + delta) fns k = fnStartOffAux acc fns k + delta := by
  induction fns generalizing acc k with
  | nil => cases k <;> rfl
  | cons fn rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [fnStartOffAux]
      rw [show acc + delta + fnX64Bytes fn = (acc + fnX64Bytes fn) + delta by omega]
      exact ih (acc + fnX64Bytes fn) k'

theorem pcOffsetAux_add (acc delta : Nat) (code : List Instr0) (k : Nat) :
    pcOffsetAux (acc + delta) code k = pcOffsetAux acc code k + delta := by
  induction code generalizing acc k with
  | nil => cases k <;> rfl
  | cons ins rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [pcOffsetAux]
      rw [show acc + delta + instrX64Bytes ins = (acc + instrX64Bytes ins) + delta by omega]
      exact ih (acc + instrX64Bytes ins) k'

private theorem fnStartOffAux_bound (acc : Nat) (fns : List FlatFn0) {k : Nat} {fn : FlatFn0}
    (hf : getFn? fns k = some fn) :
    acc ≤ fnStartOffAux acc fns k ∧
      fnStartOffAux acc fns k + fnX64Bytes fn ≤ acc + fnsX64Bytes fns := by
  induction fns generalizing acc k with
  | nil => cases hf
  | cons f rest ih =>
    cases k with
    | zero =>
      cases hf
      simp only [fnStartOffAux, fnsX64Bytes]
      omega
    | succ k' =>
      have ⟨hlo, hhi⟩ := ih (acc + fnX64Bytes f) hf
      simp only [fnStartOffAux, fnsX64Bytes]
      omega

theorem fnStartOff_bound {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    jitEntryStubBytes ≤ fnStartOff m fnIdx ∧
      fnStartOff m fnIdx + fnX64Bytes fn ≤ totalX64Bytes m :=
  fnStartOffAux_bound jitEntryStubBytes m.fns hf

private theorem pcOffsetAux_bound (acc : Nat) (code : List Instr0) {pc : Nat} {ins : Instr0}
    (hi : getInstr? code pc = some ins) :
    acc ≤ pcOffsetAux acc code pc ∧
      pcOffsetAux acc code pc + instrX64Bytes ins ≤ acc + codeX64Bytes code ∧
      pcOffsetAux acc code (pc + 1) = pcOffsetAux acc code pc + instrX64Bytes ins := by
  induction code generalizing acc pc with
  | nil => cases hi
  | cons x rest ih =>
    cases pc with
    | zero =>
      cases hi
      simp only [pcOffsetAux, codeX64Bytes]
      cases rest <;> simp [pcOffsetAux] <;> omega
    | succ k =>
      have ⟨hlo, hhi, hnext⟩ := ih (acc + instrX64Bytes x) hi
      simp only [pcOffsetAux, codeX64Bytes]
      exact ⟨by omega, by omega, hnext⟩

theorem instrStartOff_bound {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins) :
    fnStartOff m fnIdx + fnPrologueBytes fn ≤ instrStartOff m fnIdx pc ∧
      instrStartOff m fnIdx pc + instrX64Bytes ins ≤ fnStartOff m fnIdx + fnX64Bytes fn ∧
      instrStartOff m fnIdx (pc + 1) = instrStartOff m fnIdx pc + instrX64Bytes ins := by
  unfold instrStartOff
  rw [hf]
  have ⟨hlo, hhi, hnext⟩ := pcOffsetAux_bound (fnStartOff m fnIdx + fnPrologueBytes fn) fn.code hi
  exact ⟨hlo, by dsimp only [fnX64Bytes]; omega, hnext⟩

theorem instrStartOff_lt_total {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins) :
    instrStartOff m fnIdx pc + instrX64Bytes ins ≤ totalX64Bytes m := by
  have h1 := (fnStartOff_bound hf).2
  have h2 := (instrStartOff_bound hf hi).2.1
  omega

theorem instrStartOff_zero {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    instrStartOff m fnIdx 0 = fnStartOff m fnIdx + fnPrologueBytes fn := by
  unfold instrStartOff
  rw [hf]
  dsimp only
  cases fn.code <;> rfl

theorem fnStartOff_zero (m : FlatMod0) : fnStartOff m 0 = jitEntryStubBytes := by
  unfold fnStartOff
  cases m.fns <;> rfl

theorem lowerMod_at_entryStub (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : AtByteOff (lowerEntryStub m) 0 off ji) :
    AtByteOff (lowerMod m) 0 off ji :=
  atByteOff_append_left _ _ h

private theorem lowerFnsAux_at_fn (m : FlatMod0) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0) {k : Nat} {fn : FlatFn0} {off : Nat} {ji : JitInstr},
      getFn? fns k = some fn →
      AtByteOff (lowerFnAt m (fnIdx + k) (fnStartOffAux cur fns k) fn)
        (fnStartOffAux cur fns k) off ji →
      AtByteOff (lowerFnsAux m fnIdx cur fns) cur off ji
  | _, _, [], _, _, _, _, hf, _ => by cases hf
  | fnIdx, cur, f :: rest, k, fn, off, ji, hf, hat => by
    cases k with
    | zero =>
      cases hf
      simp only [Nat.add_zero, fnStartOffAux] at hat
      exact atByteOff_append_left _ _ hat
    | succ k' =>
      simp only [fnStartOffAux] at hat
      refine atByteOff_append_right _ _ ?_
      rw [listBytes_lowerFnAt]
      have hat' : AtByteOff (lowerFnAt m (fnIdx + 1 + k')
          (fnStartOffAux (cur + fnX64Bytes f) rest k') fn)
          (fnStartOffAux (cur + fnX64Bytes f) rest k') off ji := by
        simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hat
      exact lowerFnsAux_at_fn m (fnIdx + 1) (cur + fnX64Bytes f) rest hf hat'

theorem lowerMod_at_fnPrologue {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    {off : Nat} {ji : JitInstr}
    (hf : getFn? m.fns fnIdx = some fn)
    (hat : AtByteOff (lowerFnPrologue (fnStartOff m fnIdx) fn) (fnStartOff m fnIdx) off ji) :
    AtByteOff (lowerMod m) 0 off ji := by
  refine atByteOff_append_right _ _ ?_
  rw [listBytes_lowerEntryStub, Nat.zero_add]
  have hatFn : AtByteOff (lowerFnAt m (0 + fnIdx) (fnStartOffAux jitEntryStubBytes m.fns fnIdx) fn)
      (fnStartOffAux jitEntryStubBytes m.fns fnIdx) off ji := by
    simp only [Nat.zero_add]
    exact atByteOff_append_left _ _ hat
  exact lowerFnsAux_at_fn m 0 jitEntryStubBytes m.fns hf hatFn

private theorem lowerCodeAux_at_instr (m : FlatMod0) (fnIdx : Nat) :
    ∀ (cur : Nat) (code : List Instr0) {pc : Nat} {ins : Instr0} {off : Nat} {ji : JitInstr},
      getInstr? code pc = some ins →
      AtByteOff (lowerInstrAt m fnIdx (pcOffsetAux cur code pc) ins)
        (pcOffsetAux cur code pc) off ji →
      AtByteOff (lowerCodeAux m fnIdx cur code) cur off ji
  | _, [], _, _, _, _, hi, _ => by cases hi
  | cur, x :: rest, pc, ins, off, ji, hi, hat => by
    cases pc with
    | zero =>
      cases hi
      simp only [pcOffsetAux] at hat
      exact atByteOff_append_left _ _ hat
    | succ k =>
      simp only [pcOffsetAux] at hat
      refine atByteOff_append_right _ _ ?_
      rw [listBytes_lowerInstrAt]
      exact lowerCodeAux_at_instr m fnIdx (cur + instrX64Bytes x) rest hi hat

theorem lowerMod_at_instr {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    {off : Nat} {ji : JitInstr}
    (hf : getFn? m.fns fnIdx = some fn)
    (hi : getInstr? fn.code pc = some ins)
    (hat : AtByteOff (lowerInstrAt m fnIdx (instrStartOff m fnIdx pc) ins)
      (instrStartOff m fnIdx pc) off ji) :
    AtByteOff (lowerMod m) 0 off ji := by
  refine atByteOff_append_right _ _ ?_
  rw [listBytes_lowerEntryStub, Nat.zero_add]
  have hatCode : AtByteOff (lowerCodeAux m fnIdx (fnStartOff m fnIdx + fnPrologueBytes fn) fn.code)
      (fnStartOff m fnIdx + fnPrologueBytes fn) off ji := by
    let pOff := pcOffsetAux (fnStartOff m fnIdx + fnPrologueBytes fn) fn.code pc
    have hat' : AtByteOff (lowerInstrAt m fnIdx pOff ins) pOff off ji := by
      simpa [pOff, instrStartOff, hf] using hat
    exact lowerCodeAux_at_instr m fnIdx (fnStartOff m fnIdx + fnPrologueBytes fn) fn.code hi hat'
  have hatFn : AtByteOff (lowerFnAt m (0 + fnIdx) (fnStartOffAux jitEntryStubBytes m.fns fnIdx) fn)
      (fnStartOffAux jitEntryStubBytes m.fns fnIdx) off ji := by
    simp only [Nat.zero_add]
    refine atByteOff_append_right _ _ ?_
    rw [listBytes_lowerFnPrologue]
    exact hatCode
  exact lowerFnsAux_at_fn m 0 jitEntryStubBytes m.fns hf hatFn

theorem lowerMod_at_instrPrefix {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    {off : Nat} {ji : JitInstr}
    (hf : getFn? m.fns fnIdx = some fn)
    (hi : getInstr? fn.code pc = some ins)
    (hat : AtByteOff lowerFuelPrefix (instrStartOff m fnIdx pc) off ji) :
    AtByteOff (lowerMod m) 0 off ji :=
  lowerMod_at_instr hf hi (by unfold lowerInstrAt; exact atByteOff_append_left _ _ hat)

theorem lowerMod_at_instrBody {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    {off : Nat} {ji : JitInstr}
    (hf : getFn? m.fns fnIdx = some fn)
    (hi : getInstr? fn.code pc = some ins)
    (hat : AtByteOff (lowerInstrBodyAt m fnIdx (instrStartOff m fnIdx pc + jitFuelPrefixBytes) ins)
      (instrStartOff m fnIdx pc + jitFuelPrefixBytes) off ji) :
    AtByteOff (lowerMod m) 0 off ji :=
  lowerMod_at_instr hf hi (by
    unfold lowerInstrAt
    exact atByteOff_append_right _ _ (by rwa [listBytes_lowerFuelPrefix]))

/-! ## 4. ABI Cleanliness (`dirClean` & `noBareRelLabelInstr`) -/

private def jiClean (ji : JitInstr) : Bool :=
  noBareRelLabelInstr (jitInstrToKraken ji) && dirClean (.instr (jitInstrToKraken ji))

private theorem jiClean_iff (ji : JitInstr) :
    jiClean ji = true ↔
      noBareRelLabelInstr (jitInstrToKraken ji) = true ∧
      dirClean (.instr (jitInstrToKraken ji)) = true :=
  Bool.and_eq_true_iff

private theorem entryStubPart1_clean : entryStubPart1.all jiClean = true := by decide
private theorem entryStubPart2_clean : entryStubPart2.all jiClean = true := by decide
private theorem entryStubPart3_clean : entryStubPart3.all jiClean = true := by decide
private theorem lowerFuelPrefix_clean : lowerFuelPrefix.all jiClean = true := by decide

private theorem lowerEntryStub_clean (m : FlatMod0) :
    ∀ ji ∈ lowerEntryStub m, jiClean ji = true := by
  intro ji hji
  rw [lowerEntryStub_eq_split, List.mem_append, List.mem_cons, List.mem_append,
    List.mem_cons] at hji
  rcases hji with h1 | rfl | h2 | rfl | h3
  · exact List.all_eq_true.mp entryStubPart1_clean ji h1
  · rfl
  · exact List.all_eq_true.mp entryStubPart2_clean ji h2
  · rfl
  · exact List.all_eq_true.mp entryStubPart3_clean ji h3

private theorem lowerFnPrologue_clean (cur : Nat) (fn : FlatFn0) :
    ∀ ji ∈ lowerFnPrologue cur fn, jiClean ji = true := by
  intro ji hji
  unfold lowerFnPrologue at hji
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
  rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem lowerBinOp_clean (cur : Nat) (ins : Instr0) :
    ∀ ji ∈ lowerBinOp cur ins, jiClean ji = true := by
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

private theorem lowerInstrBodyAt_clean (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    ∀ ji ∈ lowerInstrBodyAt m fnIdx cur ins, jiClean ji = true := by
  intro ji hji
  unfold lowerInstrBodyAt at hji
  cases hk : opKind ins.op with
  | binOp =>
    rw [hk] at hji
    exact lowerBinOp_clean cur ins ji hji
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
  | constLo | constHi | mov | jmp | jnz | call | ret | checkMem | checkDepth | trap | bad =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem lowerInstrAt_clean (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    ∀ ji ∈ lowerInstrAt m fnIdx cur ins, jiClean ji = true := by
  intro ji hji
  unfold lowerInstrAt at hji
  rw [List.mem_append] at hji
  rcases hji with hp | hb
  · exact List.all_eq_true.mp lowerFuelPrefix_clean ji hp
  · exact lowerInstrBodyAt_clean m fnIdx (cur + jitFuelPrefixBytes) ins ji hb

private theorem lowerCodeAux_clean (m : FlatMod0) (fnIdx : Nat) :
    ∀ (cur : Nat) (code : List Instr0) (ji : JitInstr),
      ji ∈ lowerCodeAux m fnIdx cur code → jiClean ji = true
  | _, [], _, h => nomatch h
  | cur, ins :: rest, ji, h => by
    simp only [lowerCodeAux, List.mem_append] at h
    rcases h with h1 | h2
    · exact lowerInstrAt_clean m fnIdx cur ins ji h1
    · exact lowerCodeAux_clean m fnIdx (cur + instrX64Bytes ins) rest ji h2

private theorem lowerFnsAux_clean (m : FlatMod0) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0) (ji : JitInstr),
      ji ∈ lowerFnsAux m fnIdx cur fns → jiClean ji = true
  | _, _, [], _, h => nomatch h
  | fnIdx, cur, fn :: rest, ji, h => by
    simp only [lowerFnsAux, lowerFnAt, List.mem_append] at h
    rcases h with (h1 | h2) | h3
    · exact lowerFnPrologue_clean cur fn ji h1
    · exact lowerCodeAux_clean m fnIdx (cur + fnPrologueBytes fn) fn.code ji h2
    · exact lowerFnsAux_clean m (fnIdx + 1) (cur + fnX64Bytes fn) rest ji h3

theorem lowerMod_clean (m : FlatMod0) {ji : JitInstr} (hji : ji ∈ lowerMod m) :
    noBareRelLabelInstr (jitInstrToKraken ji) = true ∧
      dirClean (.instr (jitInstrToKraken ji)) = true := by
  rw [← jiClean_iff]
  simp only [lowerMod, List.mem_append] at hji
  rcases hji with h1 | h2
  · exact lowerEntryStub_clean m ji h1
  · exact lowerFnsAux_clean m 0 jitEntryStubBytes m.fns ji h2

/-! ## 5. Encoding Loop Soundness & `jitCompileMod_codeOk` / `jitCompileMod_ok` -/

private theorem encodeJitInstrsAux_spec :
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
        encodeJitInstrsAux_spec rest (curOff + bs.length) (pushBytes buf bs) out hbufSz' h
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

theorem jitCompileMod_codeOk {p : FlatMod0} {img : CodeImage}
    (hcomp : jitCompileMod p = .ok img) :
    JitCodeOk (sfiWrap p) img := by
  unfold jitCompileMod at hcomp
  dsimp only at hcomp
  split at hcomp
  · rename_i hlt
    dsimp only [bind, Except.bind] at hcomp
    cases henc : encodeJitInstrs (lowerMod (sfiWrap p)) with
    | error _ => rw [henc] at hcomp; cases hcomp
    | ok bytes =>
      rw [henc] at hcomp
      cases hcomp
      obtain ⟨⟨tailBs, hout, htailLen⟩, hall⟩ :=
        encodeJitInstrsAux_spec (lowerMod (sfiWrap p)) 0 ByteArray.empty bytes rfl henc
      have hsz : bytes.size = totalX64Bytes (sfiWrap p) := by
        rw [hout, pushBytes_size, htailLen, listBytes_lowerMod]
        change 0 + totalX64Bytes (sfiWrap p) = totalX64Bytes (sfiWrap p)
        omega
      refine ⟨rfl, rfl, hsz, hlt, ?_⟩
      intro off ji hat
      obtain ⟨bs, he, hl, h1, h15, hle, hext⟩ := hall off ji hat
      have ⟨hno, hcl⟩ := lowerMod_clean (sfiWrap p) (atByteOff_mem hat)
      exact ⟨bs, he, hl, h1, h15, hle, hext, hno, hcl⟩
  · cases hcomp

private theorem encodeJitInstrsAux_ok_of_atByteOff :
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
      exact encodeJitInstrsAux_ok_of_atByteOff rest (curOff + jitInstrBytes x)
        (pushBytes buf bs) (fun off ji h => hall off ji (Or.inr h))

/-- Offset-uniform encoding totality predicate: `ji` encodes at every byte offset `off` with
`off + jitInstrBytes ji ≤ jitMaxBytes`. -/
private def jitInstrEncOk (ji : JitInstr) : Prop :=
  ∀ off, off + jitInstrBytes ji ≤ jitMaxBytes → (encodeJitInstr off ji).isOk = true

/-- Decidable check certifying a constant `JitInstr` is `jitInstrEncOk`: either a `jcc` targeting
`≤ jitMaxBytes`, or a label-free non-RIP instruction whose `encodeJitInstr 0` succeeds. -/
private def jitConstEncOk : JitInstr → Bool
  | .jcc _ toOff => decide (toOff ≤ jitMaxBytes)
  | ji@(.raw ins) =>
    match isRelBranchInstr ins with
    | some (_, _, .ok (.inr _)) => (encodeJitInstr 0 ji).isOk
    | some _ => false
    | none =>
      match isRelCallInstr ins with
      | some (.ok (.inr _)) => (encodeJitInstr 0 ji).isOk
      | some _ => false
      | none => noBareRelLabelInstr ins && (encodeJitInstr 0 ji).isOk

private theorem encodeJitInstr_indep_of_raw (ins : Instr) (off : Nat) :
    encodeJitInstr off (.raw ins) = encodeJitInstr 0 (.raw ins) := by
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken jitInstrLookup
  rfl

private theorem jitInstrEncOk_of_const {ji : JitInstr} (h : jitConstEncOk ji = true) :
    jitInstrEncOk ji := by
  intro off hle
  cases ji with
  | jcc cc toOff =>
    simp only [jitConstEncOk, decide_eq_true_eq] at h
    exact encode_iJccRel_ok hle h
  | raw ins =>
    rw [encodeJitInstr_indep_of_raw]
    dsimp only [jitConstEncOk] at h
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

private theorem entryStubPart1_encOk : entryStubPart1.all jitConstEncOk = true := by decide
private theorem entryStubPart2_encOk : entryStubPart2.all jitConstEncOk = true := by decide
private theorem entryStubPart3_encOk : entryStubPart3.all jitConstEncOk = true := by decide
private theorem lowerFuelPrefix_encOk : lowerFuelPrefix.all jitConstEncOk = true := by decide

-- Constant `jitInstrEncOk` witnesses (proved once via `jitInstrEncOk_of_const` + `decide`)
private theorem eo_cmpImm0_rcx : jitInstrEncOk (iCmpImm0 .rcx) := jitInstrEncOk_of_const (by decide)
private theorem eo_cmpImm0_rax : jitInstrEncOk (iCmpImm0 .rax) := jitInstrEncOk_of_const (by decide)
private theorem eo_cmpImm0_r12 : jitInstrEncOk (iCmpImm0 .r12) := jitInstrEncOk_of_const (by decide)
private theorem eo_storeImm64_rdi : jitInstrEncOk (iStoreImm64 .rdi 0 0) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_addImm64_rdi_8 : jitInstrEncOk (iAddImm64 .rdi 8) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_addImm64_rsi_8 : jitInstrEncOk (iAddImm64 .rsi 8) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_subImm64_rcx_1 : jitInstrEncOk (iSubImm64 .rcx 1) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_addReg_rax_rcx : jitInstrEncOk (iAddReg64 .rax .rcx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_subReg_rax_rcx : jitInstrEncOk (iSubReg64 .rax .rcx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_imulReg_rax_rcx : jitInstrEncOk (iImulReg64 .rax .rcx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_divReg_rcx : jitInstrEncOk (iDivReg64 .rcx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_movReg_rdx_rax : jitInstrEncOk (iMovReg64 .rdx .rax) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_andReg_rax_rcx : jitInstrEncOk (iAndReg64 .rax .rcx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_orReg_rax_rcx : jitInstrEncOk (iOrReg64 .rax .rcx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_xorReg_rax_rcx : jitInstrEncOk (iXorReg64 .rax .rcx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_shlCl_rax : jitInstrEncOk (iShlCl64 .rax) := jitInstrEncOk_of_const (by decide)
private theorem eo_shrCl_rax : jitInstrEncOk (iShrCl64 .rax) := jitInstrEncOk_of_const (by decide)
private theorem eo_sarCl_rax : jitInstrEncOk (iSarCl64 .rax) := jitInstrEncOk_of_const (by decide)
private theorem eo_cmpReg_rax_rcx : jitInstrEncOk (iCmpReg64 .rax .rcx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_movzx8_rax : jitInstrEncOk (iMovzx8To64 .rax .rax) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_setcc_z_rax : jitInstrEncOk (iSetcc8 .z .rax) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_setcc_c_rax : jitInstrEncOk (iSetcc8 .c .rax) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_setcc_l_rax : jitInstrEncOk (iSetcc8 .l .rax) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_movReg32_rax : jitInstrEncOk (iMovReg32 .rax .rax) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_shlImm_rdx_32 : jitInstrEncOk (iShlImm64 .rdx 32) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_orReg_rax_rdx : jitInstrEncOk (iOrReg64 .rax .rdx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_addReg_rax_rbx : jitInstrEncOk (iAddReg64 .rax .rbx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_load8Z_rax : jitInstrEncOk (iLoad8Z .rax .rax 0) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_load32_rax : jitInstrEncOk (iLoad32 .rax .rax 0) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_load64_rax : jitInstrEncOk (iLoad64 .rax .rax 0) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_store8_rax_rcx : jitInstrEncOk (iStore8 .rax .rcx 0) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_store32_rax_rcx : jitInstrEncOk (iStore32 .rax .rcx 0) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_store64_rax_rcx : jitInstrEncOk (iStore64 .rax .rcx 0) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_lea_rsi_r15_2048 : jitInstrEncOk (iLeaOff64 .rsi .r15 jitFrameBytes) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_load64_rax_rdi : jitInstrEncOk (iLoad64 .rax .rdi 0) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_store64_rsi_rax : jitInstrEncOk (iStore64 .rsi .rax 0) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_addImm_r15_2048 : jitInstrEncOk (iAddImm64 .r15 jitFrameBytes) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_subImm_r12_1 : jitInstrEncOk (iSubImm64 .r12 1) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_subImm_r15_2048 : jitInstrEncOk (iSubImm64 .r15 jitFrameBytes) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_addImm_r12_1 : jitInstrEncOk (iAddImm64 .r12 1) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_ret : jitInstrEncOk iRet := jitInstrEncOk_of_const (by decide)
private theorem eo_movReg_rcx_rbp : jitInstrEncOk (iMovReg64 .rcx .rbp) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_subReg_rcx_rdx : jitInstrEncOk (iSubReg64 .rcx .rdx) :=
  jitInstrEncOk_of_const (by decide)
private theorem eo_cmpReg_rcx_rax : jitInstrEncOk (iCmpReg64 .rcx .rax) :=
  jitInstrEncOk_of_const (by decide)

private theorem lowerEntryStub_enc_ok (m : FlatMod0) :
    ∀ ji ∈ lowerEntryStub m, jitInstrEncOk ji := by
  intro ji hji
  rw [lowerEntryStub_eq_split, List.mem_append, List.mem_cons, List.mem_append,
    List.mem_cons] at hji
  rcases hji with h1 | rfl | h2 | rfl | h3
  · exact jitInstrEncOk_of_const (List.all_eq_true.mp entryStubPart1_encOk ji h1)
  · exact fun off _ => encode_iMovImm32_ok off .r12 _
  · exact jitInstrEncOk_of_const (List.all_eq_true.mp entryStubPart2_encOk ji h2)
  · exact fun off _ => encode_iMovImm32_ok off .rax _
  · exact jitInstrEncOk_of_const (List.all_eq_true.mp entryStubPart3_encOk ji h3)

private theorem lowerFnPrologue_enc_ok {cur : Nat} {fn : FlatFn0}
    (hbd : cur + fnPrologueBytes fn ≤ jitMaxBytes) :
    ∀ ji ∈ lowerFnPrologue cur fn, jitInstrEncOk ji := by
  intro ji hji
  unfold lowerFnPrologue at hji
  unfold fnPrologueBytes at hbd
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

private theorem lowerBinOp_enc_ok {cur : Nat} {ins : Instr0}
    (hbd : cur + binOpX64Bytes ins ≤ jitMaxBytes) :
    ∀ ji ∈ lowerBinOp cur ins, jitInstrEncOk ji := by
  intro ji hji
  unfold lowerBinOp at hji
  unfold binOpX64Bytes at hbd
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
    change cur + (32 + slotDispBytes src1 + slotDispBytes src2 + slotDispBytes dst) ≤
      jitMaxBytes at hbd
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
    change cur + (30 + slotDispBytes src1 + slotDispBytes src2 + slotDispBytes dst) ≤
      jitMaxBytes at hbd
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

private theorem lowerInstrBodyAt_enc_ok {m : FlatMod0}
    (htot : totalX64Bytes m < jitMaxBytes)
    {fnIdx cur : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn)
    (hcur : cur + instrBodyX64Bytes ins ≤ totalX64Bytes m)
    (hval : instrValidRaw m.fns fn ins = true) :
    ∀ ji ∈ lowerInstrBodyAt m fnIdx cur ins, jitInstrEncOk ji := by
  intro ji hji
  unfold lowerInstrBodyAt at hji
  unfold instrBodyX64Bytes at hcur
  cases hk : opKind ins.op with
  | constLo =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl
    · exact fun off _ => encode_iMovImm32_ok off _ _
    · exact fun off _ => encode_iStore64_r15_ok off _ _
  | constHi =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off _ _
    · exact eo_movReg32_rax
    · exact fun off _ => encode_iMovImm32_ok off _ _
    · exact eo_shlImm_rdx_32
    · exact eo_orReg_rax_rdx
    · exact fun off _ => encode_iStore64_r15_ok off _ _
  | mov =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off _ _
    · exact fun off _ => encode_iStore64_r15_ok off _ _
  | binOp =>
    rw [hk] at hji hcur; dsimp only at hcur
    exact lowerBinOp_enc_ok (by omega) ji hji
  | load =>
    rw [hk] at hji; dsimp only at hji
    split at hji
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
      rcases hji with rfl | rfl | rfl | rfl
      · exact fun off _ => encode_iLoad64_r15_ok off _ _
      · exact eo_addReg_rax_rbx
      · exact eo_load8Z_rax
      · exact fun off _ => encode_iStore64_r15_ok off _ _
    · split at hji
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl
        · exact fun off _ => encode_iLoad64_r15_ok off _ _
        · exact eo_addReg_rax_rbx
        · exact eo_load32_rax
        · exact fun off _ => encode_iStore64_r15_ok off _ _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl
        · exact fun off _ => encode_iLoad64_r15_ok off _ _
        · exact eo_addReg_rax_rbx
        · exact eo_load64_rax
        · exact fun off _ => encode_iStore64_r15_ok off _ _
  | store =>
    rw [hk] at hji; dsimp only at hji
    split at hji
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
      rcases hji with rfl | rfl | rfl | rfl
      · exact fun off _ => encode_iLoad64_r15_ok off _ _
      · exact fun off _ => encode_iLoad64_r15_ok off _ _
      · exact eo_addReg_rax_rbx
      · exact eo_store8_rax_rcx
    · split at hji
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl
        · exact fun off _ => encode_iLoad64_r15_ok off _ _
        · exact fun off _ => encode_iLoad64_r15_ok off _ _
        · exact eo_addReg_rax_rbx
        · exact eo_store32_rax_rcx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl
        · exact fun off _ => encode_iLoad64_r15_ok off _ _
        · exact fun off _ => encode_iLoad64_r15_ok off _ _
        · exact eo_addReg_rax_rbx
        · exact eo_store64_rax_rcx
  | jmp =>
    rw [hk] at hji hcur; dsimp only at hcur
    simp only [instrValidRaw, hk, Nat.ble_eq] at hval
    obtain ⟨tgtIns, htgt⟩ := getInstr?_lt_some (by omega : ins.imm < fn.code.length)
    have htgtBd := instrStartOff_lt_total hf htgt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    subst hji
    exact fun off _ => encode_iJmpRel_ok (by omega) (by omega)
  | jnz =>
    rw [hk] at hji hcur; dsimp only at hcur
    simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
    obtain ⟨tgtIns, htgt⟩ := getInstr?_lt_some (by omega : ins.imm < fn.code.length)
    have htgtBd := instrStartOff_lt_total hf htgt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off _ _
    · exact eo_cmpImm0_rax
    · exact fun off hle => encode_iJccRel_ok hle (by omega)
  | call =>
    rw [hk] at hji hcur; dsimp only at hcur
    unfold instrValidRaw at hval; rw [hk] at hval; dsimp only at hval
    split at hval
    · cases hcal : getFn? m.fns ins.imm with
      | none => rw [hcal] at hval; cases hval
      | some callee =>
        have hcalBd := fnStartOff_bound hcal
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
        rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun off _ => encode_iLeaOff64_r15_ok off _ _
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
        · exact eo_subImm_r12_1
        · exact fun off _ => encode_iCallRel_ok (by omega) (by omega)
        · exact eo_subImm_r15_2048
        · exact eo_addImm_r12_1
        · exact fun off _ => encode_iStore64_r15_ok off _ _
    · cases hval
  | ret =>
    rw [hk] at hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off _ _
    · exact eo_ret
  | checkMem =>
    rw [hk] at hji hcur; dsimp only at hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun off _ => encode_iLoad64_r15_ok off _ _
    · exact fun off _ => encode_iMovImm32_ok off _ _
    · exact eo_movReg_rcx_rbp
    · exact eo_subReg_rcx_rdx
    · exact fun off hle => encode_iJccRel_ok hle (by dsimp only [jitTrapOff, jitMaxBytes]; decide)
    · exact eo_cmpReg_rcx_rax
    · exact fun off hle => encode_iJccRel_ok hle (by dsimp only [jitTrapOff, jitMaxBytes]; decide)
  | checkDepth =>
    rw [hk] at hji hcur; dsimp only at hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    rcases hji with rfl | rfl
    · exact eo_cmpImm0_r12
    · exact fun off hle => encode_iJccRel_ok hle (by dsimp only [jitTrapOff, jitMaxBytes]; decide)
  | trap =>
    rw [hk] at hji hcur; dsimp only at hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hji
    subst hji
    have htrap : jitTrapOff ≤ jitMaxBytes := by dsimp only [jitTrapOff, jitMaxBytes]; decide
    exact fun off _ => encode_iJmpRel_ok (by omega) htrap
  | bad =>
    simp [instrValidRaw, hk] at hval

private theorem lowerInstrAt_enc_ok {m : FlatMod0}
    (htot : totalX64Bytes m < jitMaxBytes)
    {fnIdx cur : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn)
    (hcur : cur + instrX64Bytes ins ≤ totalX64Bytes m)
    (hval : instrValidRaw m.fns fn ins = true) :
    ∀ ji ∈ lowerInstrAt m fnIdx cur ins, jitInstrEncOk ji := by
  intro ji hji
  unfold lowerInstrAt at hji
  unfold instrX64Bytes at hcur
  rw [List.mem_append] at hji
  rcases hji with hp | hb
  · exact jitInstrEncOk_of_const (List.all_eq_true.mp lowerFuelPrefix_encOk ji hp)
  · exact lowerInstrBodyAt_enc_ok htot hf (by omega) hval ji hb

private theorem lowerCodeAux_enc_ok {m : FlatMod0}
    (htot : totalX64Bytes m < jitMaxBytes) {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    ∀ (cur : Nat) (code : List Instr0),
      cur + codeX64Bytes code ≤ totalX64Bytes m →
      (∀ ins ∈ code, instrValidRaw m.fns fn ins = true) →
      ∀ ji ∈ lowerCodeAux m fnIdx cur code, jitInstrEncOk ji
  | _, [], _, _, _, hji => nomatch hji
  | cur, ins :: rest, hbd, hvals, ji, hji => by
    simp only [codeX64Bytes] at hbd
    simp only [lowerCodeAux, List.mem_append] at hji
    rcases hji with h1 | h2
    · exact lowerInstrAt_enc_ok htot hf (by omega) (hvals ins List.mem_cons_self) ji h1
    · exact lowerCodeAux_enc_ok htot hf (cur + instrX64Bytes ins) rest (by omega)
        (fun y hy => hvals y (List.mem_cons_of_mem _ hy)) ji h2

private theorem codeOkAux_valid {fns : List FlatFn0} {fn : FlatFn0} :
    ∀ (off : Nat) (code : List Instr0),
      codeOkAux fns fn off code = true →
      ∀ ins ∈ code, instrValidRaw fns fn ins = true
  | _, [], _, _, h => nomatch h
  | off, ins :: rest, hok, y, hy => by
    simp only [codeOkAux, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hok.1.1.1
    · exact codeOkAux_valid (off + 1) rest hok.2 y hmem

private theorem lowerFnsAux_enc_ok {m : FlatMod0} (hm : ModuleOk m)
    (htot : totalX64Bytes m < jitMaxBytes) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0),
      (∀ k fn, getFn? fns k = some fn → getFn? m.fns (fnIdx + k) = some fn) →
      cur + fnsX64Bytes fns ≤ totalX64Bytes m →
      ∀ ji ∈ lowerFnsAux m fnIdx cur fns, jitInstrEncOk ji
  | _, _, [], _, _, _, hji => nomatch hji
  | fnIdx, cur, fn :: rest, hget, hbd, ji, hji => by
    have hf0 : getFn? m.fns fnIdx = some fn := by simpa using hget 0 fn rfl
    have ⟨hfnOk, _, _⟩ := jitModuleOk_getFn hm hf0
    have hcodeVal : ∀ ins ∈ fn.code, instrValidRaw m.fns fn ins = true := by
      unfold fnOkBool at hfnOk
      simp only [Bool.and_eq_true] at hfnOk
      exact codeOkAux_valid 0 fn.code hfnOk.2
    simp only [fnsX64Bytes, fnX64Bytes] at hbd
    simp only [lowerFnsAux, lowerFnAt, List.mem_append] at hji
    rcases hji with (h1 | h2) | h3
    · exact lowerFnPrologue_enc_ok (by omega) ji h1
    · exact lowerCodeAux_enc_ok htot hf0 (cur + fnPrologueBytes fn) fn.code
        (by omega) hcodeVal ji h2
    · exact lowerFnsAux_enc_ok hm htot (fnIdx + 1) (cur + fnX64Bytes fn) rest
        (fun k f hf => by
          rw [show fnIdx + 1 + k = fnIdx + (k + 1) by omega]
          exact hget (k + 1) f hf)
        (by unfold fnX64Bytes; omega) ji h3

/-- **Unconditional JIT Compilation Totality (`jitCompileMod_ok`):** any `FlatMod0` `p` whose
`sfiWrap p` lowers to fewer than `2^30` x86-64 bytes compiles cleanly into a `JitCodeOk`
x86-64 `CodeImage`. -/
theorem jitCompileMod_ok (p : FlatMod0)
    (hsize : totalX64Bytes (sfiWrap p) < jitMaxBytes) :
    ∃ img, jitCompileMod p = .ok img ∧ JitCodeOk (sfiWrap p) img := by
  have hm : ModuleOk (sfiWrap p) := sfiWrap_total_safe p
  have hallMem : ∀ ji ∈ lowerMod (sfiWrap p), jitInstrEncOk ji := by
    intro ji hji
    simp only [lowerMod, List.mem_append] at hji
    rcases hji with h1 | h2
    · exact lowerEntryStub_enc_ok (sfiWrap p) ji h1
    · exact lowerFnsAux_enc_ok hm hsize 0 jitEntryStubBytes (sfiWrap p).fns
        (fun k f hf => by simpa using hf) (by unfold totalX64Bytes; exact Nat.le_refl _) ji h2
  have hall : ∀ (off : Nat) (ji : JitInstr),
      AtByteOff (lowerMod (sfiWrap p)) 0 off ji → (encodeJitInstr off ji).isOk = true := by
    intro off ji hat
    have hbd := (atByteOff_le_end hat).2
    rw [listBytes_lowerMod, Nat.zero_add] at hbd
    exact hallMem ji (atByteOff_mem hat) off (by omega)
  have hok := encodeJitInstrsAux_ok_of_atByteOff (lowerMod (sfiWrap p)) 0 ByteArray.empty hall
  cases he : encodeJitInstrs (lowerMod (sfiWrap p)) with
  | error _ => unfold encodeJitInstrs at he; rw [he] at hok; cases hok
  | ok bytes =>
    let img : CodeImage := { arch := .x86_64, text := bytes, entries := [(jitEntrySym, 0)] }
    have hcomp : jitCompileMod p = .ok img := by
      unfold jitCompileMod
      simp only [hsize, ↓reduceIte, he, bind, Except.bind, img]
    exact ⟨img, hcomp, jitCompileMod_codeOk hcomp⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64

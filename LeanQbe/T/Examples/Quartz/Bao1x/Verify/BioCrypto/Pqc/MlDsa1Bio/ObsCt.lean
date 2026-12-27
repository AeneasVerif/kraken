/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.FairLiveness
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Zero-Kraken-TCB Side-Channel Observation CT & Single-Core `CoreFair` Liveness
(`BioCrypto.Pqc.MlDsa1Bio.ObsCt`)

Provides the zero-Kraken-TCB observation trace, `BioSystemSteps`, `CoreFair` liveness, and full
`(pc, memAccess, status)` constant-time non-interference engine shared across ALL **12** ML-DSA
1-BIO binaries (`w6_dz_1bio_c{0..3}`, `resident_1bio_v6_c{0..3}`, `w7_k0`, `w7_k1`, `w6_p0`,
`w6_p1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Zero-Kraken-TCB `(pc, memAccess, status)` Side-Channel Observation Definitions -/

/-- Pure `BioIsa`-level single-step side-channel observation `(pc, memAccess, status)`
with ZERO Kraken TCB types. -/
structure MlDsaObsStep where
  pc : BitVec 32
  memAccess : Option (Bool × BitVec 32 × Nat)
  status : Option StepStatus
  deriving DecidableEq, Repr

/-- Read a 5-bit RV32E+scratch GPR (`x0..x15`, `x26`, `x27`) from `BioCoreState`. -/
def mldsaBioGprVal (c : BioCoreState) (r : BitVec 5) : BitVec 32 :=
  match r.toNat with
  | 1 => c.regs.X1   | 2 => c.regs.X2   | 3 => c.regs.X3   | 4 => c.regs.X4
  | 5 => c.regs.X5   | 6 => c.regs.X6   | 7 => c.regs.X7   | 8 => c.regs.X8
  | 9 => c.regs.X9   | 10 => c.regs.X10 | 11 => c.regs.X11 | 12 => c.regs.X12
  | 13 => c.regs.X13 | 14 => c.regs.X14 | 15 => c.regs.X15
  | 26 => c.gpioMask | 27 => c.eventMask
  | _ => 0#32

/-- Pure `BitVec` RV32IMC load/store address decoder: returns
`some (isStore, baseReg, offset32, byteWidth)` for `LB/LH/LW/LBU/LHU/SB/SH/SW` and
`C.LW/C.SW/C.LWSP/C.SWSP`, and `none` for all non-memory instructions. -/
def mldsaDecodeMemAccess (lo16 : BitVec 16) (full32 : BitVec 32) :
    Option (Bool × BitVec 5 × BitVec 32 × Nat) :=
  let q := lo16.extractLsb' 0 2
  if q == 3#2 then
    let opc := full32.extractLsb' 0 7
    let f3 := full32.extractLsb' 12 3
    let rs1 := full32.extractLsb' 15 5
    if opc == 0b0000011#7 then
      let imm := (full32.extractLsb' 20 12).signExtend 32
      if f3 == 0#3 || f3 == 4#3 then some (false, rs1, imm, 1)
      else if f3 == 1#3 || f3 == 5#3 then some (false, rs1, imm, 2)
      else if f3 == 2#3 then some (false, rs1, imm, 4)
      else none
    else if opc == 0b0100011#7 then
      let imm12 : BitVec 12 := full32.extractLsb' 25 7 ++ full32.extractLsb' 7 5
      let imm := imm12.signExtend 32
      if f3 == 0#3 then some (true, rs1, imm, 1)
      else if f3 == 1#3 then some (true, rs1, imm, 2)
      else if f3 == 2#3 then some (true, rs1, imm, 4)
      else none
    else none
  else
    let f3 := lo16.extractLsb' 13 3
    if q == 0#2 && (f3 == 2#3 || f3 == 6#3) then
      let rs1 : BitVec 5 := 8#5 + (lo16.extractLsb' 7 3).zeroExtend 5
      let uimm : BitVec 32 :=
        ((lo16.extractLsb' 5 1).zeroExtend 32 <<< 6) |||
        ((lo16.extractLsb' 10 3).zeroExtend 32 <<< 3) |||
        ((lo16.extractLsb' 6 1).zeroExtend 32 <<< 2)
      some (f3 == 6#3, rs1, uimm, 4)
    else if q == 2#2 && f3 == 2#3 && lo16.extractLsb' 7 5 != 0#5 then
      let uimm : BitVec 32 :=
        ((lo16.extractLsb' 2 2).zeroExtend 32 <<< 6) |||
        ((lo16.extractLsb' 12 1).zeroExtend 32 <<< 5) |||
        ((lo16.extractLsb' 4 3).zeroExtend 32 <<< 2)
      some (false, 2#5, uimm, 4)
    else if q == 2#2 && f3 == 6#3 then
      let uimm : BitVec 32 :=
        ((lo16.extractLsb' 7 2).zeroExtend 32 <<< 6) |||
        ((lo16.extractLsb' 9 4).zeroExtend 32 <<< 2)
      some (true, 2#5, uimm, 4)
    else none

/-- Effective data-memory access `(isStore, effAddr, byteWidth)` issued by core `cid` at `(c, sh)`.
-/
def mldsaCoreMemAccess (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) :
    Option (Bool × BitVec 32 × Nat) :=
  if c.trapped then none
  else
    let pc32 := c.pc &&& ~~~1#32
    match mldsaDecodeMemAccess (bioFetchHalf cid sh pc32) (bioFetchWord32 cid sh pc32) with
    | none => none
    | some (isStore, rs1, imm, width) => some (isStore, mldsaBioGprVal c rs1 + imm, width)

/-- Full `(pc, memAccess, status)` observation trace along `BioIsa.bioCoreSteps`. -/
def mldsaCoreObsTrace (cid : CoreId) :
    BioCoreState → BioSharedState → List BioCoreEnv → List MlDsaObsStep
  | _, _, [] => []
  | c, sh, e :: rest =>
    let (c', sh', st) := stepCore cid c sh e
    { pc := c.pc, memAccess := mldsaCoreMemAccess cid c sh, status := some st } ::
      mldsaCoreObsTrace cid c' sh' rest

/-- System-level per-core `(pc, memAccess, status)` observation trace along arbitrary `BioEvent`
interleavings on `BioSystem`. -/
def mldsaSysObsTrace (cid : CoreId) : BioSystem → List BioEvent → List MlDsaObsStep
  | _, [] => []
  | sys, ev :: rest =>
    let (sys', st) := stepSystem sys ev
    let c := sys.cores.get cid
    let obs : MlDsaObsStep :=
      { pc := c.pc
      , memAccess := mldsaCoreMemAccess cid c sys.shared
      , status := match ev with
          | .coreStep c' _ => if c' = cid then st else none
          | _ => none }
    obs :: mldsaSysObsTrace cid sys' rest

theorem mldsaCoreObsTrace_length (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es : List BioCoreEnv) : (mldsaCoreObsTrace cid c sh es).length = es.length := by
  induction es generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [mldsaCoreObsTrace, List.length_cons]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact congrArg Nat.succ (ih c' sh')

theorem mldsaCoreObsTrace_getElem (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es : List BioCoreEnv) (k : Nat) (hk : k < es.length) :
    (mldsaCoreObsTrace cid c sh es)[k]'(by rw [mldsaCoreObsTrace_length]; exact hk) =
      let (ck, shk) := bioCoreSteps cid c sh (es.take k)
      { pc := ck.pc
      , memAccess := mldsaCoreMemAccess cid ck shk
      , status := some (stepCore cid ck shk es[k]).2.2 } := by
  induction es generalizing c sh k with
  | nil => simp at hk
  | cons e rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      dsimp only [mldsaCoreObsTrace, List.take_succ_cons, bioCoreSteps, List.getElem_cons_succ]
      exact ih (stepCore cid c sh e).1 (stepCore cid c sh e).2.1 k' (by simpa using hk)


/-! ## 3. Generic Full `(pc, memAccess, status)` Observation CT Lifter -/

/-- Fetch word/halfword from `BioImemLoaded` at any even PC `< 4 * (bioImageTextWords img).length`.
-/
theorem fetch_of_imemLoaded_at_pc {cid : CoreId} {sh : BioSharedState}
    {img : BioCryptoImage} {pc : BitVec 32} {w0 : BitVec 32}
    (hld : BioImemLoaded img (sh.imems.get cid))
    (heven : pc.toNat % 2 = 0) (h1024 : pc.toNat / 4 < 1024)
    (hw0 : (bioImageTextWords img)[pc.toNat / 4]? = some w0) :
    bioFetchHalf cid sh (pc &&& ~~~1#32) =
      (if pc.getLsbD 1 then w0.extractLsb' 16 16 else w0.extractLsb' 0 16) ∧
    (pc.getLsbD 1 = false → bioFetchWord32 cid sh (pc &&& ~~~1#32) = w0) ∧
    (∀ w1, pc.getLsbD 1 = true → pc.toNat / 4 + 1 < 1024 →
      (bioImageTextWords img)[pc.toNat / 4 + 1]? = some w1 →
      bioFetchWord32 cid sh (pc &&& ~~~1#32) =
        w1.extractLsb' 0 16 ++ w0.extractLsb' 16 16) := by
  obtain ⟨hwi0, hval0⟩ := List.getElem?_eq_some_iff.mp hw0
  have hpcAl : pc &&& ~~~1#32 = pc := by
    have h0 : pc.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
      simp [heven]
    wnf_omega
  rw [hpcAl]
  have hb1 : pc.getLsbD 1 = decide (pc.toNat % 4 = 2) := by
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
    have h4 : pc.toNat % 4 = 0 ∨ pc.toNat % 4 = 2 := by omega
    rcases h4 with h | h
    · simp [h, show pc.toNat / 2 % 2 = 0 by omega]
    · simp [h, show pc.toNat / 2 % 2 = 1 by omega]
  by_cases hmod4 : pc.toNat % 4 = 0
  · have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have := pc.isLt
      omega
    have hb1f : pc.getLsbD 1 = false := by rw [hb1]; simp [hmod4]
    refine ⟨?_, fun _ => ?_, fun _ ht => by rw [hb1f] at ht; cases ht⟩
    · rw [hb1f, hpcEq, bioFetchHalf_of_imemLoaded_0 hld hwi0 h1024, hval0]
      rfl
    · rw [hpcEq, bioFetchWord32_of_imemLoaded_0 hld hwi0 h1024, hval0]
  · have hmod2 : pc.toNat % 4 = 2 := by omega
    have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4) + 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have := pc.isLt
      omega
    have hb1t : pc.getLsbD 1 = true := by rw [hb1]; simp [hmod2]
    refine ⟨?_, (fun hf => by rw [hb1t] at hf; cases hf), fun w1 _ h1024' hw1 => ?_⟩
    · rw [hb1t, hpcEq, bioFetchHalf_of_imemLoaded_2 hld hwi0 h1024, hval0]
      rfl
    · obtain ⟨hwi1, hval1⟩ := List.getElem?_eq_some_iff.mp hw1
      rw [hpcEq, bioFetchWord32_of_imemLoaded_2 hld hwi1 h1024', hval1, hval0]

/-- Check one instruction at `pc` in `img` for `(memAccess, sp-preservation)` and produce its
exact deterministic `MlDsaObsStep` (when `sp = initSp` for any stack store). -/
def mldsaExpectedObsAt (img : BioCryptoImage) (initSp pc : BitVec 32)
    (allowSpWrite : Bool) (st : StepStatus) : Option MlDsaObsStep :=
  let ws := bioImageTextWords img
  let wIdx := pc.toNat / 4
  match ws[wIdx]? with
  | none => none
  | some w0 =>
    let lo16 : BitVec 16 := if pc.getLsbD 1 then w0.extractLsb' 16 16 else w0.extractLsb' 0 16
    let full32? : Option (BitVec 32) :=
      if pc.getLsbD 1 then
        match ws[wIdx + 1]? with
        | some w1 => some (w1.extractLsb' 0 16 ++ w0.extractLsb' 16 16)
        | none => none
      else some w0
    match full32? with
    | none => none
    | some full32 =>
      let ma? : Option (Option (Bool × BitVec 32 × Nat)) :=
        match mldsaDecodeMemAccess lo16 full32 with
        | none => some none
        | some (isStore, rs1, imm, width) =>
          if rs1 == 2#5 then some (some (isStore, initSp + imm, width)) else none
      let spOk : Bool :=
        if allowSpWrite then true
        else match bioDecode lo16 full32 with
          | none => true
          | some d => bioWellFormedInstr d && decide (opArchRd d.instr.op ≠ some Reg.sp)
      if !spOk then none
      else match ma? with
        | none => none
        | some ma => some { pc := pc, memAccess := ma, status := some st }

private theorem stepCore_status_stepped_of_pc_ne {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {e : BioCoreEnv}
    (hnt : c.trapped = false) (hne : (stepCore cid c sh e).1.pc ≠ c.pc) :
    (stepCore cid c sh e).2.2 = .stepped := by
  unfold stepCore at hne ⊢
  simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hne ⊢
  repeat (split at hne <;> try simp_all)

private theorem applyDeviceWrite_trapped_obs (c : BioCoreState) (sh : BioSharedState)
    (rd : Reg) (v : BitVec 32) : (applyDeviceWrite c sh rd v).1.trapped = c.trapped := by
  unfold applyDeviceWrite; cases rd <;> rfl

private theorem stepCore_status_trapped_of_trapped {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {e : BioCoreEnv}
    (hnt : c.trapped = false) (ht : (stepCore cid c sh e).1.trapped = true) :
    (stepCore cid c sh e).2.2 = .trapped := by
  unfold stepCore at ht ⊢
  simp only [hnt, Bool.false_eq_true, ↓reduceIte] at ht ⊢
  repeat (split at ht <;> try simp_all [applyDeviceWrite_trapped_obs])

private theorem stepCore_sp_preserved_of_ne {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {e : BioCoreEnv} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hne : opArchRd d.instr.op ≠ some Reg.sp) :
    (stepCore cid c sh e).1.regs.get Reg.sp = c.regs.get Reg.sp := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf]
  unfold stepCoreCleanOp
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    cases hrd : opArchRd d.instr.op with
    | none =>
      dsimp only [Option.map]
      cases execBioDatapathOp cid _ _ _ _ _ none with
      | none => rfl
      | some res => rfl
    | some rd =>
      have hrdNe : rd ≠ Reg.sp := fun h => hne (hrd.trans (congrArg some h))
      dsimp only [Option.map]
      cases execBioDatapathOp cid _ _ _ _ _ (some rd) with
      | none => rfl
      | some res =>
        rcases res with ⟨_, val?, sh1⟩
        cases val? with
        | none => rfl
        | some v =>
          dsimp only
          cases hcw : checkWriteBlock sh1 e rd with
          | some _ =>
            cases archHasSideEffectOrVolatileRead d.instr.op <;> rfl
          | none =>
            dsimp only
            cases rd with
            | x2 => exact absurd rfl hrdNe
            | x0 | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28
            | x29 | x30 | x31 => rfl
            | x1 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
              exact BioRegs.get_set_of_ne (r₂ := Reg.sp) c.regs (by decide) v

/-- Recursive worker for `checkMlDsaObsTrace`. -/
def checkMlDsaObsTraceGo (img : BioCryptoImage) (initSp : BitVec 32) (spStartIdx : Nat)
    (endsTrapped : Bool) : Nat → List (BitVec 32) → Option (List MlDsaObsStep)
  | _, [] => some []
  | idx, [pc] =>
    let st : StepStatus := if endsTrapped then .trapped else .stepped
    if decide (pc.toNat % 2 = 0 ∧ pc.toNat / 4 + 1 < 1024) then
      match mldsaExpectedObsAt img initSp pc (idx < spStartIdx) st with
      | none => none
      | some o => if idx < spStartIdx && o.memAccess.isSome then none else some [o]
    else none
  | idx, pc :: pc' :: rest =>
    if decide (pc.toNat % 2 = 0 ∧ pc.toNat / 4 + 1 < 1024 ∧ pc ≠ pc') then
      match mldsaExpectedObsAt img initSp pc (idx < spStartIdx) .stepped with
      | none => none
      | some o =>
        if idx < spStartIdx && o.memAccess.isSome then none
        else match checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped (idx + 1) (pc' :: rest)
          with
          | none => none
          | some tl => some (o :: tl)
    else none

/-- Build the exact certified `List MlDsaObsStep` for a PC trace `pcs` starting at `spStartIdx`. -/
def checkMlDsaObsTrace (img : BioCryptoImage) (initSp : BitVec 32) (spStartIdx : Nat)
    (pcs : List (BitVec 32)) (endsTrapped : Bool) : Option (List MlDsaObsStep) :=
  checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped 0 pcs

/-- **Generic Full `(pc, memAccess, status)` Observation CT Lifter
(`coreIoExec_obsTrace_of_cert`):**
Proves that ANY `CoreIoExec` whose binary `img` stays loaded along every prefix step and whose
stack pointer equals `initSp` at step `spStartIdx` emits the EXACT constant-time observation list
`expected` produced by `checkMlDsaObsTrace`. -/
theorem coreIoExec_obsTrace_of_cert {cid : CoreId} {img : BioCryptoImage}
    {initSp : BitVec 32} {spStartIdx : Nat} {endsTrapped : Bool}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clks : List (BitVec 30)} {ops : List BioIoOp} {pcs : List (BitVec 32)}
    {expected : List MlDsaObsStep}
    (hExec : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs)
    (hCert : checkMlDsaObsTrace img initSp spStartIdx pcs endsTrapped = some expected)
    (hImAll : ∀ k < clks.length,
      BioImemLoaded img ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).2.imems.get cid))
    (hNpAll : ∀ k < clks.length,
      (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1.pendingWb = none)
    (hSpAt : spStartIdx < clks.length →
      (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take spStartIdx))).1.regs.get Reg.sp = initSp)
    (hEnd : if endsTrapped then c₁.trapped = true
            else ∀ hne : pcs ≠ [], c₁.pc ≠ pcs.getLast hne) :
    mldsaCoreObsTrace cid c₀ sh₀ (nonQuantumEnvs clks) = expected := by
  have hGoLen : ∀ (idx : Nat) (ps : List (BitVec 32)) (os : List MlDsaObsStep),
      checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped idx ps = some os →
      os.length = ps.length := by
    intro idx ps
    induction ps generalizing idx with
    | nil =>
      intro os h
      cases h
      rfl
    | cons p rest ih =>
      cases rest with
      | nil =>
        intro os h
        unfold checkMlDsaObsTraceGo at h
        by_cases hok : p.toNat % 2 = 0 ∧ p.toNat / 4 + 1 < 1024
        · rw [decide_eq_true hok] at h
          dsimp only at h
          cases hm : mldsaExpectedObsAt img initSp p (idx < spStartIdx) _ with
          | none =>
            rw [hm] at h
            cases h
          | some o =>
            rw [hm] at h
            cases hma : (decide (idx < spStartIdx) && o.memAccess.isSome) with
            | true => simp [hma] at h
            | false =>
              simp only [hma, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              rfl
        · rw [decide_eq_false hok] at h
          cases h
      | cons p' tl =>
        intro os h
        unfold checkMlDsaObsTraceGo at h
        by_cases hok : p.toNat % 2 = 0 ∧ p.toNat / 4 + 1 < 1024 ∧ p ≠ p'
        · rw [decide_eq_true hok] at h
          cases hm : mldsaExpectedObsAt img initSp p (idx < spStartIdx) .stepped with
          | none =>
            rw [hm] at h
            cases h
          | some o =>
            rw [hm] at h
            cases hma : (decide (idx < spStartIdx) && o.memAccess.isSome) with
            | true => simp [hma] at h
            | false =>
              simp only [hma, Bool.false_eq_true, ↓reduceIte] at h
              cases hg : checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped (idx + 1)
                  (p' :: tl) with
              | none =>
                rw [hg] at h
                cases h
              | some otl =>
                rw [hg] at h
                cases h
                simp [ih (idx + 1) otl hg]
        · rw [decide_eq_false hok] at h
          cases h
  have hGoAt : ∀ (idx : Nat) (ps : List (BitVec 32)) (os : List MlDsaObsStep)
      (hGo : checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped idx ps = some os)
      (j : Nat) (hj : j < ps.length),
        let pc := ps[j]
        let st : StepStatus := if j + 1 = ps.length ∧ endsTrapped then .trapped else .stepped
        pc.toNat % 2 = 0 ∧ pc.toNat / 4 + 1 < 1024 ∧
        (∀ hlt : j + 1 < ps.length, pc ≠ ps[j + 1]) ∧
        mldsaExpectedObsAt img initSp pc (idx + j < spStartIdx) st =
          some (os[j]'(by rw [hGoLen idx ps os hGo]; exact hj)) ∧
        (idx + j < spStartIdx →
          (os[j]'(by rw [hGoLen idx ps os hGo]; exact hj)).memAccess = none) := by
    intro idx ps
    induction ps generalizing idx with
    | nil =>
      intro _ _ _ hj
      simp at hj
    | cons p rest ih =>
      cases rest with
      | nil =>
        intro os h j hj
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        unfold checkMlDsaObsTraceGo at h
        by_cases hok : p.toNat % 2 = 0 ∧ p.toNat / 4 + 1 < 1024
        · rw [decide_eq_true hok] at h
          dsimp only at h
          cases hm : mldsaExpectedObsAt img initSp p (idx < spStartIdx)
              (if endsTrapped then .trapped else .stepped) with
          | none =>
            rw [hm] at h
            cases h
          | some o =>
            rw [hm] at h
            cases hma : (decide (idx < spStartIdx) && o.memAccess.isSome) with
            | true => simp [hma] at h
            | false =>
              simp only [hma, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨hok.1, hok.2, fun hlt => by simp at hlt, by simpa using hm, fun hlt => ?_⟩
              cases hmo : o.memAccess with
              | none => exact hmo
              | some _ =>
                simp [hmo] at hma
                omega
        · rw [decide_eq_false hok] at h
          cases h
      | cons p' tl =>
        intro os h j hj
        unfold checkMlDsaObsTraceGo at h
        by_cases hok : p.toNat % 2 = 0 ∧ p.toNat / 4 + 1 < 1024 ∧ p ≠ p'
        · rw [decide_eq_true hok] at h
          cases hm : mldsaExpectedObsAt img initSp p (idx < spStartIdx) .stepped with
          | none =>
            rw [hm] at h
            cases h
          | some o =>
            rw [hm] at h
            cases hma : (decide (idx < spStartIdx) && o.memAccess.isSome) with
            | true => simp [hma] at h
            | false =>
              simp only [hma, Bool.false_eq_true, ↓reduceIte] at h
              cases hg : checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped (idx + 1)
                  (p' :: tl) with
              | none =>
                rw [hg] at h
                cases h
              | some otl =>
                rw [hg] at h
                cases h
                cases j with
                | zero =>
                  refine ⟨hok.1, hok.2.1, fun _ => hok.2.2, by simpa using hm, fun hlt => ?_⟩
                  cases hmo : o.memAccess with
                  | none => exact hmo
                  | some _ =>
                    simp [hmo] at hma
                    omega
                | succ j' =>
                  have hr := ih (idx + 1) otl hg j' (by simpa using hj)
                  have hidx : idx + (j' + 1) = idx + 1 + j' := by omega
                  simpa [hidx] using hr
        · rw [decide_eq_false hok] at h
          cases h
  have hLenExp : expected.length = clks.length := by
    rw [hGoLen 0 pcs expected hCert, hExec.pcs_len]
  have hSpGe : ∀ d, spStartIdx + d < clks.length →
      (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (spStartIdx + d)))).1.regs.get Reg.sp =
        initSp := by
    intro d
    induction d with
    | zero =>
      intro hk
      simpa using hSpAt (by omega)
    | succ d' ih =>
      intro hk
      have hk' : spStartIdx + d' < clks.length := by omega
      have hprev := ih hk'
      have htk : clks.take (spStartIdx + d' + 1) =
          clks.take (spStartIdx + d') ++ [clks[spStartIdx + d']] :=
        List.take_succ_eq_append_getElem hk'
      have hstep : bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (spStartIdx + d' + 1))) =
          let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (spStartIdx + d')))
          let r := stepCore cid ck shk { quantum := false, clkCount := clks[spStartIdx + d'] }
          (r.1, r.2.1) := by
        have hnq : nonQuantumEnvs (clks.take (spStartIdx + d' + 1)) =
            nonQuantumEnvs (clks.take (spStartIdx + d')) ++
              [{ quantum := false, clkCount := clks[spStartIdx + d'] }] := by
          simp only [nonQuantumEnvs, htk, List.map_append, List.map_singleton]
        rw [hnq, bioCoreSteps_append]
        rfl
      rw [← Nat.add_assoc, hstep]
      dsimp only
      have hpcEq := hExec.pcs_at (spStartIdx + d') hk'
      have hAt := hGoAt 0 pcs expected hCert (spStartIdx + d') (by rw [hExec.pcs_len]; exact hk')
      have hSafe := hExec.prefix_safe (spStartIdx + d') hk'
      have hImK := hImAll (spStartIdx + d') hk'
      have hNpK := hNpAll (spStartIdx + d') hk'
      dsimp only at hAt hSafe
      have hm := hAt.2.2.2.1
      rw [decide_eq_false (show ¬ (0 + (spStartIdx + d') < spStartIdx) by omega)] at hm
      simp only [mldsaExpectedObsAt] at hm
      cases hw0 : (bioImageTextWords img)[(pcs[spStartIdx + d']'(by rw [hExec.pcs_len]; exact
        hk')).toNat / 4]? with
      | none =>
        rw [hw0] at hm
        cases hm
      | some w0 =>
        simp only [hw0] at hm
        have hF := fetch_of_imemLoaded_at_pc hImK hAt.1 (by omega) hw0
        have hSpStep : ∀ lo16 full32,
            bioFetchHalf cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (spStartIdx +
              d')))).2
              ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (spStartIdx + d')))).1.pc &&&
                ~~~1#32) = lo16 →
            bioFetchWord32 cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (spStartIdx +
              d')))).2
              ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (spStartIdx + d')))).1.pc &&&
                ~~~1#32) = full32 →
            (match bioDecode lo16 full32 with
              | none => true
              | some d => bioWellFormedInstr d && decide (opArchRd d.instr.op ≠ some Reg.sp)) =
                true →
            (stepCore cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (spStartIdx + d')))).1
              (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (spStartIdx + d')))).2
              { quantum := false, clkCount :=
                clks[spStartIdx + d'] }).1.regs.get Reg.sp = initSp := by
          intro lo16 full32 hlo hfu hok
          cases hdec : bioDecode lo16 full32 with
          | none =>
            unfold stepCore
            simp only [hSafe.1, hNpK, hlo, hfu, hdec, Bool.false_eq_true, ↓reduceIte]
            exact hprev
          | some d =>
            rw [hdec] at hok
            obtain ⟨hwf, hne⟩ := (Bool.and_eq_true _ _).mp hok
            exact (stepCore_sp_preserved_of_ne hSafe.1 hNpK (by rw [hlo, hfu, hdec]) hwf
              (of_decide_eq_true hne)).trans hprev
        cases hb1 : (pcs[spStartIdx + d']'(by rw [hExec.pcs_len]; exact hk')).getLsbD 1 with
        | false =>
          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hm
          cases hspOk : (match bioDecode (w0.extractLsb' 0 16) w0 with
            | none => true
            | some d => bioWellFormedInstr d && decide (opArchRd d.instr.op ≠ some Reg.sp)) with
          | true =>
            exact hSpStep _ _
              (by rw [hpcEq, hF.1, hb1]; rfl)
              (by rw [hpcEq]; exact hF.2.1 hb1) hspOk
          | false =>
            simp only [↓reduceIte, hspOk, Bool.not_false] at hm
            cases hm
        | true =>
          simp only [hb1, ↓reduceIte] at hm
          cases hw1 : (bioImageTextWords img)[(pcs[spStartIdx + d']'(by rw [hExec.pcs_len]; exact
            hk')).toNat / 4 + 1]? with
          | none =>
            simp only [hw1] at hm
            cases hm
          | some w1 =>
            simp only [hw1] at hm
            cases hspOk : (match bioDecode (w0.extractLsb' 16 16)
                (w1.extractLsb' 0 16 ++ w0.extractLsb' 16 16) with
              | none => true
              | some d => bioWellFormedInstr d && decide (opArchRd d.instr.op ≠ some Reg.sp)) with
            | true =>
              exact hSpStep _ _ (by rw [hpcEq, hF.1, hb1]; rfl)
                (by rw [hpcEq]; exact hF.2.2 w1 hb1 hAt.2.1 hw1) hspOk
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, hspOk, Bool.not_false] at hm
              cases hm
  apply List.ext_getElem
  · rw [mldsaCoreObsTrace_length, hLenExp]
    simp [nonQuantumEnvs]
  · intro k hk1 hk2
    have hk : k < clks.length := by rw [hLenExp] at hk2; exact hk2
    have hGet := mldsaCoreObsTrace_getElem cid c₀ sh₀ (nonQuantumEnvs clks) k
      (by simp [nonQuantumEnvs]; exact hk)
    rw [hGet]
    have htkEq : (nonQuantumEnvs clks).take k = nonQuantumEnvs (clks.take k) := by
      simp [nonQuantumEnvs, List.map_take]
    rw [htkEq]
    dsimp only
    have hpcEq := hExec.pcs_at k hk
    have hSafe := hExec.prefix_safe k hk
    have hImK := hImAll k hk
    have hAt := hGoAt 0 pcs expected hCert k (by rw [hExec.pcs_len]; exact hk)
    dsimp only at hAt hSafe
    have hStEq : (stepCore cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1
        (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).2
        ((nonQuantumEnvs clks)[k]'(by simp [nonQuantumEnvs]; exact hk))).2.2 =
        if k + 1 = pcs.length ∧ endsTrapped then .trapped else .stepped := by
      have hNextEq : (stepCore cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).2
          ((nonQuantumEnvs clks)[k]'(by simp [nonQuantumEnvs]; exact hk))).1 =
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (k + 1)))).1 := by
        have hnq : nonQuantumEnvs (clks.take (k + 1)) =
            nonQuantumEnvs (clks.take k) ++ [{ quantum := false, clkCount := clks[k] }] := by
          simp only [nonQuantumEnvs, List.take_succ_eq_append_getElem hk, List.map_append,
            List.map_singleton]
        have he : (nonQuantumEnvs clks)[k]'(by simp [nonQuantumEnvs]; exact hk) =
            { quantum := false, clkCount := clks[k] } := by
          simp [nonQuantumEnvs]
        rw [hnq, bioCoreSteps_append, he]
        rfl
      by_cases hlt1 : k + 1 < clks.length
      · have hne1 : ¬ (k + 1 = pcs.length ∧ endsTrapped) := by
          rw [hExec.pcs_len]
          omega
        simp only [hne1, ↓reduceIte]
        have hpc1 := hExec.pcs_at (k + 1) hlt1
        have hnePc := hAt.2.2.1 (by rw [hExec.pcs_len]; exact hlt1)
        exact stepCore_status_stepped_of_pc_ne hSafe.1
          (by rw [hNextEq, hpc1, hpcEq]; exact hnePc.symm)
      · have hLast : k + 1 = clks.length := by omega
        have hLastP : k + 1 = pcs.length := by rw [hExec.pcs_len]; exact hLast
        have hFull : clks.take (k + 1) = clks := List.take_of_length_le (by omega)
        rw [hFull, hExec.run_eq] at hNextEq
        cases endsTrapped with
        | true =>
          simp only [hLastP, and_true, ↓reduceIte] at hEnd ⊢
          exact stepCore_status_trapped_of_trapped hSafe.1 (by rw [hNextEq]; exact hEnd)
        | false =>
          simp only [Bool.false_eq_true, and_false, ↓reduceIte] at hEnd ⊢
          have hneL : pcs ≠ [] := by intro he; rw [he] at hLastP; simp at hLastP
          have hLastEl : pcs.getLast hneL = pcs[k]'(by rw [hExec.pcs_len]; exact hk) := by
            rw [List.getLast_eq_getElem]
            congr 1
            omega
          exact stepCore_status_stepped_of_pc_ne hSafe.1
            (by rw [hNextEq, hpcEq, ← hLastEl]; exact hEnd hneL)
    have hm := hAt.2.2.2.1
    simp only [mldsaExpectedObsAt] at hm
    cases hw0 : (bioImageTextWords img)[(pcs[k]'(by rw [hExec.pcs_len]; exact hk)).toNat / 4]? with
    | none =>
      simp only [hw0] at hm
      cases hm
    | some w0 =>
      simp only [hw0] at hm
      have hF := fetch_of_imemLoaded_at_pc hImK hAt.1 (by omega) hw0
      have hMatchMa : ∀ lo16 full32 (spOk : Bool),
          bioFetchHalf cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).2
            ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1.pc &&& ~~~1#32) = lo16 →
          bioFetchWord32 cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).2
            ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1.pc &&& ~~~1#32) = full32 →
          (if !spOk then none
           else match (match mldsaDecodeMemAccess lo16 full32 with
             | none => some none
             | some (isStore, rs1, imm, width) =>
               if rs1 == 2#5 then some (some (isStore, initSp + imm, width)) else none) with
             | none => none
             | some ma =>
               some ({ pc := (pcs[k]'(by rw [hExec.pcs_len]; exact hk))
                     , memAccess := ma
                     , status := some (if k + 1 = pcs.length ∧ endsTrapped
                                       then .trapped else .stepped) })) =
            some expected[k] →
          mldsaCoreMemAccess cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1
            (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).2 = expected[k].memAccess ∧
          expected[k].pc = pcs[k]'(by rw [hExec.pcs_len]; exact hk) ∧
          expected[k].status = some (if k + 1 = pcs.length ∧
            endsTrapped then .trapped else .stepped) := by
        intro lo16 full32 spOk hlo hfu hEq
        unfold mldsaCoreMemAccess
        simp only [hSafe.1, Bool.false_eq_true, ↓reduceIte, hlo, hfu]
        cases spOk
        · simp at hEq
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
          cases hdm : mldsaDecodeMemAccess lo16 full32 with
          | none =>
            simp only [hdm, Option.some.injEq] at hEq
            rw [← hEq]
            exact ⟨rfl, rfl, rfl⟩
          | some spec =>
            rcases spec with ⟨isS, rs1, imm, wd⟩
            simp only [hdm] at hEq
            by_cases hrs : rs1 = 2#5
            · subst hrs
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hEq
              rw [← hEq]
              dsimp only
              refine ⟨?_, rfl, rfl⟩
              by_cases hlt : k < spStartIdx
              · have hno := hAt.2.2.2.2 (by omega)
                rw [← hEq] at hno
                simp at hno
              · have hspK := hSpGe (k - spStartIdx) (by omega)
                rw [show spStartIdx + (k - spStartIdx) = k by omega] at hspK
                have hgv : mldsaBioGprVal
                    (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1 2#5 = initSp := by
                  simpa [mldsaBioGprVal, BioRegs.get] using hspK
                rw [hgv]
            · simp [hrs] at hEq
      have hMemEq : mldsaCoreMemAccess cid
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).2 = expected[k].memAccess ∧
          expected[k].pc = pcs[k]'(by rw [hExec.pcs_len]; exact hk) ∧
          expected[k].status = some (if k + 1 = pcs.length ∧
            endsTrapped then .trapped else .stepped) := by
        cases hb1 : (pcs[k]'(by rw [hExec.pcs_len]; exact hk)).getLsbD 1 with
        | false =>
          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hm
          exact hMatchMa _ _ _ (by rw [hpcEq, hF.1, hb1]; rfl) (by rw [hpcEq]; exact hF.2.1 hb1) hm
        | true =>
          simp only [hb1, ↓reduceIte] at hm
          cases hw1 : (bioImageTextWords img)[(pcs[k]'(by rw [hExec.pcs_len]; exact hk)).toNat / 4
            + 1]? with
          | none =>
            simp only [hw1] at hm
            cases hm
          | some w1 =>
            simp only [hw1] at hm
            exact hMatchMa _ _ _ (by rw [hpcEq, hF.1, hb1]; rfl)
              (by rw [hpcEq]; exact hF.2.2 w1 hb1 hAt.2.1 hw1) hm
      cases he : expected[k] with
      | mk ep ema est =>
        rw [he] at hMemEq
        dsimp only at hMemEq
        rw [hpcEq, hStEq, hMemEq.1, ← hMemEq.2.1, ← hMemEq.2.2]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

module

public import LeanQbe.T.Asm.CodeBlob
import LeanQbe.T.Arm64.AsmV2.Sound
import Kraken.AArch64.Print

/-!
# Arch-Isolated AArch64 NEON `SIMD-0` Surface & Soundness Witnesses (`NeonSimd0`, `<= std3`)

Exports an arch-free (`0` `Kraken.AArch64` public imports) verification and differential-test
surface over all 32 official Arm `ISA_A64_xml` NEON & FP-GPR `<regdiagram>` rows (`18` `NeonOp`
constructors) so dual-arch leaf tests (`LeanQbeTest.T.Simd0AsmV2Test`) can combine x86-64 and
AArch64 in a single module without root-namespace collisions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AsmV2.NeonSimd0

open Kraken.AArch64
open LeanQbe.T.Asm
open LeanQbe.T.Arm64.AsmV2

/-- Arch-free summary of one AArch64 NEON `AsmV2` encoding/decoding sample. -/
public structure Arm64NeonSample where
  expectedEncId : String
  asmText : String
  encodedWord : Option (BitVec 32)
  decodedEncId : Option String
  deriving Repr, BEq

private def noLbl : String → Except String Int := fun _ => .error "no label"
private def noPool : ConstExpr → Except String Int := fun _ => .error "no pool"

private def x1 : RegOrZr .W64 := .low (.reg .X1) .W64
private def x2 : RegOrZr .W64 := .low (.reg .X2) .W64
private def x5 : RegOrZr .W64 := .low (.reg .X5) .W64
private def x8 : RegOrZr .W64 := .low (.reg .X8) .W64
private def w2 : RegOrZr .W32 := .low (.reg .X2) .W32
private def w6 : RegOrZr .W32 := .low (.reg .X6) .W32
private def s0 : RegOrSp .W64 := .low (.reg .X0) .W64
private def s1 : RegOrSp .W64 := .low (.reg .X1) .W64
private def s3 : RegOrSp .W64 := .low (.reg .X3) .W64
private def sp : RegOrSp .W64 := .low .SP .W64

private def aPos (base : RegOrSp .W64) (n : Int) : AddrExpr :=
  { base, off := .imm { imm := .int64 (Int64.ofInt n), index := none } }

private def uOff (base : RegOrSp .W64) (n : Int) : UnscaledAddrExpr :=
  { base, imm := .int64 (Int64.ofInt n) }

private def aRegUxtw0 : AddrExpr :=
  { base := s1
    off := .reg { reg := ⟨.W32, w2⟩, ext := { type := .UXTW, amount := .E0 } } }

private def aRegSxtw0 : AddrExpr :=
  { base := s1
    off := .reg { reg := ⟨.W32, w2⟩, ext := { type := .SXTW, amount := .E0 } } }

private def aRegLsl3 : AddrExpr :=
  { base := s3
    off := .reg { reg := ⟨.W64, x2⟩, ext := { type := .UXTX, amount := .E3 } } }

private def aRegLsl0 : AddrExpr :=
  { base := s3
    off := .reg { reg := ⟨.W64, x2⟩, ext := { type := .UXTX, amount := .E0 } } }

private def nIns (op : NeonOp) : Instr := ⟨.W64, .NEON op⟩

/-- Exhaustive NEON & FP-GPR instruction samples covering all 32 `armXmlNeonTable` rows
and boundary immediate values across `V0..V31`. -/
private def rawNeonSamples : List (String × Instr) :=
  [ -- 1. simd_ldst_pos (4 rows)
    ("STR_D_ldst_pos", nIns (.VSTR .w64 .V6 (aPos sp 24)))
  , ("LDR_D_ldst_pos", nIns (.VLDR .w64 .V0 (aPos sp 16)))
  , ("STR_Q_ldst_pos", nIns (.VSTR .w128 .V7 (aPos sp 48)))
  , ("LDR_Q_ldst_pos", nIns (.VLDR .w128 .V1 (aPos sp 32)))
    -- 2. simd_ldst_regoff (4 rows + uxtw/sxtw/lsl variants)
  , ("STR_D_ldst_regoff", nIns (.VSTR .w64 .V8 aRegLsl3))
  , ("LDR_D_ldst_regoff", nIns (.VLDR .w64 .V2 aRegUxtw0))
  , ("LDR_D_ldst_regoff", nIns (.VLDR .w64 .V3 aRegLsl3))
  , ("STR_Q_ldst_regoff", nIns (.VSTR .w128 .V9 aRegLsl0))
  , ("LDR_Q_ldst_regoff", nIns (.VLDR .w128 .V4 aRegSxtw0))
  , ("LDR_Q_ldst_regoff", nIns (.VLDR .w128 .V5 aRegLsl0))
    -- 3. simd_ldst_unscaled (4 rows, signed 9-bit boundaries -256..255)
  , ("STUR_D_ldst_unscaled", nIns (.VSTUR .w64 .V12 (uOff s0 255)))
  , ("LDUR_D_ldst_unscaled", nIns (.VLDUR .w64 .V10 (uOff sp (-8))))
  , ("STUR_Q_ldst_unscaled", nIns (.VSTUR .w128 .V13 (uOff s0 (-256))))
  , ("LDUR_Q_ldst_unscaled", nIns (.VLDUR .w128 .V11 (uOff sp (-16))))
    -- 4. simd_reg (14 rows)
  , ("ADD_4S_asimdsame", nIns (.VADD .v4s .V0 .V1 .V2))
  , ("ADD_2D_asimdsame", nIns (.VADD .v2d .V3 .V4 .V5))
  , ("SUB_4S_asimdsame", nIns (.VSUB .v4s .V6 .V7 .V8))
  , ("SUB_2D_asimdsame", nIns (.VSUB .v2d .V9 .V10 .V11))
  , ("AND_16B_asimdsame", nIns (.VBIT2 .and .V12 .V13 .V14))
  , ("ORR_16B_asimdsame", nIns (.VBIT2 .orr .V15 .V16 .V17))
  , ("EOR_16B_asimdsame", nIns (.VBIT2 .eor .V18 .V19 .V20))
  , ("BSL_16B_asimdsame", nIns (.BSL_16B .V16 .V17 .V18))
  , ("NOT_16B_asimdmisc", nIns (.VMVN .V21 .V22))
  , ("ZIP1_2D_asimdperm", nIns (.ZIP1_2D .V10 .V11 .V12))
  , ("EXT_16B_asimdext", nIns (.EXT_16B .V13 .V14 .V15 8))
  , ("EXT_16B_asimdext", nIns (.EXT_16B .V31 .V30 .V29 15))
  , ("INS_D1_asimdins", nIns (.INS_D1_X .V4 x5))
  , ("UMOV_32S_asimdins", nIns (.UMOV_W_S w6 .V7 0))
  , ("UMOV_32S_asimdins", nIns (.UMOV_W_S w6 .V7 3))
  , ("UMOV_64D1_asimdins", nIns (.UMOV_X_D1 x8 .V9))
    -- 5. simd_shift (4 rows + boundary shifts 31/32/63/64)
  , ("SHL_4S_asimdshf", nIns (.SHL_I .v4s .V23 .V24 7))
  , ("SHL_4S_asimdshf", nIns (.SHL_I .v4s .V0 .V31 31))
  , ("SHL_2D_asimdshf", nIns (.SHL_I .v2d .V25 .V26 37))
  , ("SHL_2D_asimdshf", nIns (.SHL_I .v2d .V1 .V2 63))
  , ("USHR_4S_asimdshf", nIns (.USHR_I .v4s .V27 .V28 5))
  , ("USHR_4S_asimdshf", nIns (.USHR_I .v4s .V2 .V3 32))
  , ("USHR_2D_asimdshf", nIns (.USHR_I .v2d .V29 .V30 19))
  , ("USHR_2D_asimdshf", nIns (.USHR_I .v2d .V4 .V5 64))
    -- 6. float2int (2 rows)
  , ("FMOV_D64_float2int", nIns (.FMOV_D_X .V0 x1))
  , ("FMOV_64D_float2int", nIns (.FMOV_X_D x2 .V3))
  ]

private def mkSample (tag : String) (ins : Instr) : Arm64NeonSample :=
  let enc? := match encodeInstr noLbl noPool ins with
    | .ok w => some w
    | .error _ => none
  let decId := match enc? with
    | some w => (decodeWord w).map (·.encId)
    | none => none
  { expectedEncId := tag
    asmText := Print.instr ins
    encodedWord := enc?
    decodedEncId := decId }

/-- Public arch-free list of all AArch64 NEON `SIMD-0` row samples. -/
public def arm64NeonSamples : List Arm64NeonSample :=
  rawNeonSamples.map fun (tag, ins) => mkSample tag ins

/-- Expected official Arm `ISA_A64_xml` `encId`s for all 32 NEON rows. -/
public def arm64NeonTableIds : List String :=
  armXmlNeonTable.map (·.encId)

/-- Total row count of `armXmlAllTable` (`173` scalar + `32` NEON = `205`). -/
public def arm64AllTableCount : Nat :=
  armXmlAllTable.length

/-- Decode a 32-bit AArch64 machine word at byte offset `off` to its `ArmXmlSpec` `encId`. -/
public def decodeArm64EncIdAt (bs : ByteArray) (off : Nat) : Option String :=
  (decodeWord (readU32LE bs off)).map (·.encId)

/-- Public boolean mirror of `allGroupsDisjointB` across all 205 `ArmXmlSpec` rows. -/
public def arm64AllGroupsDisjoint : Bool :=
  allGroupsDisjointB

private def arm64NeonProg : List Directive :=
  [Kraken.Directive.label "neon_simd0_entry"] ++
  rawNeonSamples.map (fun (_, ins) => Kraken.Directive.instr ins) ++
  [Kraken.Directive.instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩]

/-- Assemble the complete AArch64 NEON `SIMD-0` program into `(CodeBlob, printedAsm)`. -/
public def assembleArm64NeonSuite : Except String (CodeBlob × String) := do
  let blob ← assembleArm64 arm64NeonProg
  let asmTxt := String.intercalate "\n" (arm64NeonProg.map Print.directive)
  .ok (blob.core, asmTxt)

/-- Negative fail-closed rejection checks for out-of-range / misaligned NEON operands. -/
public def arm64NeonNegativesOk : Bool :=
  let bads : List Instr :=
    [ nIns (.SHL_I .v4s .V0 .V1 32)
    , nIns (.SHL_I .v2d .V0 .V1 64)
    , nIns (.USHR_I .v4s .V0 .V1 0)
    , nIns (.USHR_I .v4s .V0 .V1 33)
    , nIns (.USHR_I .v2d .V0 .V1 0)
    , nIns (.USHR_I .v2d .V0 .V1 65)
    , nIns (.UMOV_W_S w6 .V7 4)
    , nIns (.EXT_16B .V0 .V1 .V2 16)
    , nIns (.VLDR .w128 .V0 (aPos sp 8))
    , nIns (.VLDR .w128 .V0 aRegLsl3)
    , nIns (.VLDUR .w128 .V0 (uOff sp (-257)))
    , nIns (.VSTUR .w64 .V0 (uOff sp 256)) ]
  bads.all fun ins => !(encodeInstr noLbl noPool ins).isOk

/-- Closed `<= std3` theorem: all 205 official Arm `ISA_A64_xml` rows (`173` scalar + `32` NEON)
are well-formed and mutually disjoint, every sample encodes & decodes back to its expected
official `encId`, and every negative NEON test fails closed. -/
public theorem arm64_simd0_table_and_negatives_sound :
    arm64AllTableCount = 205 ∧
    arm64NeonTableIds.length = 32 ∧
    arm64AllGroupsDisjoint = true ∧
    (arm64NeonSamples.all fun s =>
      s.encodedWord.isSome && s.decodedEncId == some s.expectedEncId) = true ∧
    arm64NeonNegativesOk = true := by
  unfold arm64AllTableCount arm64NeonTableIds arm64AllGroupsDisjoint
    arm64NeonSamples arm64NeonNegativesOk
  exact ⟨rfl, rfl, armXmlGroups_disjoint, by decide, by decide⟩

private theorem pass1Aux_noPool :
    ∀ (ds : List Directive) (st st1 : Pass1State),
      (∀ d ∈ ds, match d with
        | .label _ => True
        | .instr ins => isPoolLoad ins = none
        | _ => False) →
      pass1Aux {} ds st = .ok st1 →
      st1.pc = st.pc + 4 * (ds.filter fun | .instr _ => true | _ => false).length ∧
      st1.poolVals = st.poolVals
  | [], st, st1, _, hp => by
    simp only [pass1Aux, Except.ok.injEq] at hp; subst hp; simp
  | d :: rest, st, st1, hno, hp => by
    have hd := hno d List.mem_cons_self
    have hrest : ∀ x ∈ rest, _ := fun x hx => hno x (List.mem_cons_of_mem d hx)
    cases d with
    | label l =>
      unfold pass1Aux at hp; dsimp only at hp
      by_cases he : l.isEmpty = true
      · simp [he] at hp
      · by_cases hc : st.labelsMap.contains l = true
        · simp [he, hc] at hp
        · simp only [he, hc, Bool.false_eq_true, ↓reduceIte] at hp
          have ih := pass1Aux_noPool rest _ st1 hrest hp
          dsimp only [RelaxChoices.padNopsBeforeLabel] at ih
          simpa [List.filter] using ih
    | instr ins =>
      dsimp only at hd
      unfold pass1Aux at hp; dsimp only at hp; rw [hd] at hp; dsimp only at hp
      have ih := pass1Aux_noPool rest _ st1 hrest hp
      dsimp only at ih
      simp only [List.filter, List.length_cons]
      exact ⟨by omega, ih.2⟩
    | byteArray _ => exact hd.elim
    | word _ _ => exact hd.elim

private theorem pass1Aux_neonProg_noPool {st1 : Pass1State}
    (hp : pass1Aux {} arm64NeonProg {} = .ok st1) :
    st1.pc = 4 * 41 ∧ st1.poolVals = #[] := by
  have hno : (arm64NeonProg.all fun d => match d with
      | .label _ => true
      | .instr ins => (isPoolLoad ins).isNone
      | _ => false) = true := by decide
  have hno' : ∀ d ∈ arm64NeonProg, match d with
      | .label _ => True
      | .instr ins => isPoolLoad ins = none
      | _ => False := by
    intro d hd
    have h1 := List.all_eq_true.mp hno d hd
    cases d <;> simp_all
  have ⟨hpc, hpool⟩ := pass1Aux_noPool arm64NeonProg {} st1 hno' hp
  have h41 : (arm64NeonProg.filter fun | .instr _ => true | _ => false).length = 41 := rfl
  rw [h41] at hpc
  exact ⟨by simpa using hpc, hpool⟩

/-- Closed `<= std3` universal soundness theorem: whenever `assembleArm64NeonSuite` produces
`(core, asmTxt)`, `core` is an AArch64 `CodeBlob` of exact size `164` bytes (`41` words) and
every 32-bit instruction word in `core.bytes` decodes under `ArmXmlSpec` via `assembleArm64_sound`
(`ArmMatchesKraken` holds on all 41 words). -/
public theorem arm64_simd0_neon_suite_sound (core : CodeBlob) (asmTxt : String)
    (h : assembleArm64NeonSuite = .ok (core, asmTxt)) :
    core.arch = .aarch64 ∧
    core.bytes.size = 164 ∧
    core.verifyDigest = true ∧
    ∀ k, k < 41 → (decodeArm64EncIdAt core.bytes (4 * k)).isSome = true := by
  unfold assembleArm64NeonSuite at h
  simp only [bind, Except.bind] at h
  cases hasm : assembleArm64 arm64NeonProg with
  | error _ => rw [hasm] at h; cases h
  | ok blob =>
    rw [hasm] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    have hsound := assembleArm64_sound arm64NeonProg {} blob hasm
    have ⟨harch, hdig, hce, hpe, hp0⟩ :
        blob.core.arch = .aarch64 ∧ blob.core.verifyDigest = true ∧
        blob.codeEnd = 4 * 41 ∧ blob.poolEntries = [] ∧ blob.poolStart = blob.codeEnd := by
      unfold assembleArm64 at hasm
      simp only [bind, Except.bind] at hasm
      cases hp1 : pass1Aux {} arm64NeonProg {} with
      | error _ => rw [hp1] at hasm; cases hasm
      | ok st1 =>
        rw [hp1] at hasm; dsimp only at hasm
        have ⟨hpc, hpool⟩ := pass1Aux_neonProg_noPool hp1
        split at hasm
        · cases hasm
        · next res _ =>
          rcases res with ⟨endPc, codeBuf⟩
          dsimp only at hasm
          split at hasm
          · cases hasm
          · simp only [Except.ok.injEq] at hasm
            subst hasm
            exact ⟨rfl, CodeBlob.verifyDigest_mkChecked .aarch64 _, hpc,
              by simp [hpool], by simp [hpool]⟩
    have hsz : blob.bytes.size = 164 := by
      have h1 := hsound.1
      rw [hpe, hp0, hce] at h1
      simpa using h1
    have hdirAll : ∀ (ds : List Directive) (pc : Nat),
        DirsBytesSound ({} : RelaxChoices) blob.bytes
          (lookupLabel blob.labels) (lookupPoolAddr blob) ds pc →
        ∀ j, j < (ds.filter fun | .instr _ => true | _ => false).length →
          (decodeWord (readU32LE blob.bytes (pc + 4 * j))).isSome = true := by
      intro ds
      induction ds with
      | nil => intro _ _ j hj; simp at hj
      | cons d rest ih =>
        intro pc hdbs j hj
        cases d with
        | label _ =>
          simp only [DirsBytesSound, Nat.mul_zero, Nat.add_zero] at hdbs
          simpa [List.filter] using ih pc hdbs.2.2 j hj
        | instr _ =>
          simp only [DirsBytesSound] at hdbs
          simp only [List.filter, List.length_cons] at hj
          cases j with
          | zero =>
            rcases hdbs.1 with ⟨dec, hdec, _⟩
            simp [hdec]
          | succ j' =>
            have hstep := ih (pc + 4) hdbs.2 j' (Nat.lt_of_succ_lt_succ hj)
            have heq : pc + 4 + 4 * j' = pc + 4 * (j' + 1) := by omega
            rwa [heq] at hstep
        | byteArray _ => simp [DirsBytesSound] at hdbs
        | word _ _ => simp [DirsBytesSound] at hdbs
    refine ⟨harch, hsz, hdig, ?_⟩
    intro k hk
    have h41 : (arm64NeonProg.filter fun | .instr _ => true | _ => false).length = 41 := rfl
    have hsome := hdirAll arm64NeonProg 0 hsound.2.2.2.2.2.1 k (h41 ▸ hk)
    simpa [decodeArm64EncIdAt] using hsome

end LeanQbe.T.Arm64.AsmV2.NeonSimd0

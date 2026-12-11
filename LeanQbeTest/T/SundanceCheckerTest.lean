/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Sundance.Ref.Corpus
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Native.Interp
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.PrintC
meta import Lean
meta import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import LeanQbe.T.Examples.Sundance.Ref.Corpus
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.PrintC

/-!
# Sundance Unified `CheckCoreExt` Proof Checker Test Suite (`LeanQbeTest.T.SundanceCheckerTest`)

M6 leaf test (`rdeps == 0`, private `import` and `meta import` only) verifying:
1. `#assert_std3` on `checkCoreExtModule_ok`, `checkCoreExtSundance_callSpec`,
   `checkCoreExtSundanceProc_consistent`, `checkCoreExtSundanceProc_exists_returns`,
   and `checkCoreExt_sundance_unsatDt_sound`.
2. End-to-end accepting UNSAT proofs (`rc = 1`) across `Prop/LRAT`, `QF_UF/CC01`,
   `QF_BV/BVP1_64`, `QF_DT/dtClash`, and `Quant/instantiate`.
3. Critical `"BVP1"` (`0x31505642`) magic-byte disambiguation: the EXACT SAME valid 64-bit
   `"BVP1"` payload accepted under `StepOp.subBvp` (`0x0085`) is strictly rejected (`rc = 0`)
   when `StepHeader.opc` is changed to `StepOp.subArt` (`0x0088`), alongside `Corpus.bvArtCert`.
4. All `Sundance.Ref.Corpus` valid, stub, reserved (`liaCutsat` `flags = 1`), and malformed
   fixtures (`badProbMagicBytes`, `badCertMagicBytes`, `truncatedProbBytes`,
   `badProbVersionBytes`, undersized work buffer).
5. 3-way engine parity: `InterpVM` (`FlatInterp`), `FastInterp` (`Verified6` `Pack64`), AND
   `PrintC` C99 compiled with strict `-fsanitize=undefined,address -fno-sanitize-recover=all`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceCheckerTest

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Ref.Corpus

/-! ## 1. `#assert_std3` Kernel Axiom Audits & `FastInterp` `Verified6` Bridge -/

private def CheckCoreFiPre (in0 cert : List UInt8) (workLen : Nat) : Prop :=
  in0.length < 2 ^ 60 ∧ cert.length < 2 ^ 60 ∧ workLen < 2 ^ 60

private def CheckCoreFiPost (in0 cert : List UInt8) (_workLen : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 → ∃ (p : Prob) (rom : List UInt8) (c : Cert),
    splitIn0 in0 = some (p, rom) ∧ decodeCert cert = some c ∧
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt)

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem cpc_check_sundance_core_bytes_mem :
    Entry.cpc_check_sundance_core_bytes ∈ checkCoreExtMod.fns := by
  change Entry.cpc_check_sundance_core_bytes ∈ checkCoreExtFns
  simp [checkCoreExtFns, Entry.cpc_core_entry_fns]

private theorem checkCoreSpec6At :
    Spec6At checkCoreExtEnv checkCoreExtMod Entry.cpc_check_sundance_core_bytes
      CheckCoreFiPre CheckCoreFiPost := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m ⟨h1, h2, h3⟩ _ _ _ _ hm
  have hwLenEq : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_len (by omega)
  have hm3 :
      (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ region po' (BitVec.ofNat 64 n).toNat ⋆ emp) m := by
    rw [hwLenEq, sep_emp]; exact hm
  have hHas : checkCoreExtEnv.Has "cpc_check_sundance_core_bytes"
      (cpcCheckSundanceCoreBytesSpec (RawCheckCoreRuleOk 7#64)) :=
    sat_local_checkCoreExtEnv.has
      (e := ⟨"cpc_check_sundance_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        cpcCheckSundanceCoreBytesSpec (RawCheckCoreRuleOk 7#64), true⟩)
      (by simp [checkCoreLocalSpecs])
      (cpcCheckSundanceCoreBytesSpec_xfree (RawCheckCoreRuleOk 7#64))
  apply checkCoreExtModule_ok.ofModule.wp_mem cpc_check_sundance_core_bytes_mem
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem cpc_check_sundance_core_bytes_mem), ?_⟩
  exact hHas _ m _ _ ⟨bs1, bs2, emp, toNat_ofNat_len (by omega), toNat_ofNat_len (by omega),
    hm3, fun r _ hr01 _ hok => ⟨hr01, fun hr1 => by
      rcases hok hr1 with ⟨p, rom, c, hsp, hdc, hdtWf, hraw⟩
      exact ⟨p, rom, c, hsp, hdc, hdtWf, unsatDt_of_rawProofOkExt rfl hraw⟩⟩⟩

private def checkCoreVerified6 {P : Prog}
    (hc : FastInterp.compile checkCoreExtMod = .ok P) : Verified6 :=
  (Verified6.ofSpec checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_check_sundance_core_bytes_mem checkCoreSpec6At hc).slotAlloc.fuse

#assert_std3 checkCoreExtModule_ok
#assert_std3 checkCoreExtSundance_callSpec
#assert_std3 checkCoreExtSundanceProc_consistent
#assert_std3 checkCoreExtSundanceProc_exists_returns
#assert_std3 checkCoreExt_sundance_unsatDt_sound
#assert_std3 checkCoreSpec6At

/-! ## 2. Concrete End-to-End Accepting UNSAT & Disambiguation Fixtures -/

private def toBA (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

/-- Accepting `Prop + subLrat` certificate for `Corpus.propProb` (`(assert (and p (not p)))`). -/
private def propUnsatCert : SundanceCert :=
  let litMapBytes := encodeLitMap #[⟨1, 0⟩]
  let dimacsBytes : List UInt8 := "p cnf 1 2\n1 0\n-1 0\n".toUTF8.toList
  let lratBytes   : List UInt8 := [0x61, 0x06, 0x00, 0x02, 0x04, 0x00]
  let aux := pad8 litMapBytes ++ pad8 dimacsBytes ++ pad8 lratBytes
  let dimacsOff := (pad8 litMapBytes).length
  let lratOff := dimacsOff + (pad8 dimacsBytes).length
  let steps := #[
    mkStep .assume  2 #[] #[0],
    mkStep .subLrat 3 #[0]
      #[0, 1, UInt32.ofNat dimacsOff, UInt32.ofNat dimacsBytes.length,
        UInt32.ofNat lratOff, UInt32.ofNat lratBytes.length]
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 4096

/-- `QF_UF` problem extending `Corpus.ufProb` with explicit `boolFalse` at node `8`. -/
private def ufUnsatProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .usort 0]
  let pool  := #[1, 2, 0, 2, 1]
  let syms  := #[
    mkSym 0 .funSym 0 1 0,
    mkSym 1 .funSym 0 1 0,
    mkSym 2 .funSym 1 1 0
  ]
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: a
    mkNode .symRef    .symRef  1 1 0, -- 1: b
    mkNode .symApp    .symApp  1 1 2, -- 2: f(a)
    mkNode .symApp    .symApp  1 3 2, -- 3: f(b)
    mkNode .eq        .inline2 0 0 1, -- 4: a = b
    mkNode .eq        .inline2 0 2 3, -- 5: f(a) = f(b)
    mkNode .not       .inline1 0 5 0, -- 6: not (f(a) = f(b))
    mkNode .or        .inline2 0 6 5, -- 7: clause
    mkNode .boolFalse .inline0 0 0 0  -- 8: false
  ]
  mkSundanceProb sorts syms nodes pool #[] #[4, 6] #[]

/-- Accepting `QF_UF` `CC01` certificate (`a = b, f(a) != f(b) |- false`). -/
private def ufUnsatCert : SundanceCert :=
  let ccWords : List UInt32 :=
    [cc01Magic, 4, 1, 1, 0, 0,
     0, 0, 0, 0,
     0, 1, 0, 0,
     1, 2, 0, 0,
     1, 2, 1, 0,
     0, 1,
     2, 3]
  let ccBytes := encodeU32List ccWords
  let mapBytes := encodeU32List [0, 1, 2, 3]
  let mapOff := (pad8 ccBytes).length
  let aux := pad8 ccBytes ++ pad8 mapBytes
  let steps := #[
    mkStep .assume 4 #[] #[0],
    mkStep .assume 6 #[] #[1],
    mkStep .subCc  8 #[0, 1] #[0, UInt32.ofNat ccBytes.length, UInt32.ofNat mapOff, 4]
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 8192

/-- `QF_BV` `(assert (= 1bv8 0bv8))` over `BitVec 8`. -/
private def bvUnsatProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 8]
  let lits  := #[0, 1]
  let nodes := #[
    mkNode .bvLit     .literal 1 1 1, -- 0: 1bv8
    mkNode .bvLit     .literal 1 0 1, -- 1: 0bv8
    mkNode .eq        .inline2 0 0 1, -- 2: 1bv8 = 0bv8
    mkNode .boolFalse .inline0 0 0 0  -- 3: false
  ]
  mkSundanceProb sorts #[] nodes #[] lits #[2] #[]

/-- Shared 64-bit `"BVP1"` aux payload (`mode = 1`, `width = 8`, hyp `1 = 0`, cofactor `+1`). -/
private def bvUnsatAux : List UInt8 × Nat × Nat × Nat × Nat :=
  let bpBytes := encodeU64List [bvp1Magic.toUInt64, 8, 1, 0, 0, 1, 1, 1, 0, 0]
  let bcBytes := encodeU64List [1, 1, 0, 0]
  let vmapBytes := encodeU32List [0]
  let bcOff := (pad8 bpBytes).length
  let aux := pad8 bpBytes ++ pad8 bcBytes ++ pad8 vmapBytes
  (aux, 0, bpBytes.length, bcOff, bcBytes.length)

/-- Accepting `QF_BV` `StepOp.subBvp` (`0x0085`) 64-bit `"BVP1"` UNSAT certificate. -/
private def bvUnsatCert : SundanceCert :=
  let (aux, bpOff, bpLen, bcOff, bcLen) := bvUnsatAux
  let steps := #[
    mkStep .assume 2 #[] #[0],
    mkStep .subBvp 3 #[0]
      #[UInt32.ofNat bpOff, UInt32.ofNat bpLen, UInt32.ofNat bcOff, UInt32.ofNat bcLen] 0
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 8192

/-- Adversarial `"BVP1"` collision certificate: EXACT SAME valid 64-bit `"BVP1"` aux bytes as
`bvUnsatCert`, with ONLY `StepHeader.opc` flipped from `subBvp` (`0x0085`) to `subArt`
(`0x0088`)! Must be rejected (`rc = 0`) by opcode-strict routing! -/
private def bvArtCollisionCert : SundanceCert :=
  let (aux, bpOff, bpLen, _, _) := bvUnsatAux
  let steps := #[
    mkStep .assume 2 #[] #[0],
    mkStep .subArt 3 #[0] #[UInt32.ofNat bpOff, UInt32.ofNat bpLen] 0
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 8192

/-- `QF_DT` problem extending `Corpus.dtProb` with `boolFalse` at node `4`. -/
private def dtUnsatProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .dt 0]
  let pool  := #[1, 1, 1, 0]
  let syms  := #[
    mkSym 0 .ctorSym 0 1 0,
    mkSym 1 .ctorSym 1 1 0,
    mkSym 2 .selSym  1 1 1
  ]
  let dts := #[⟨1, #[⟨0, #[]⟩, ⟨1, #[2]⟩]⟩]
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: Zero
    mkNode .symApp    .symApp  1 2 2, -- 1: Succ(Zero)
    mkNode .eq        .inline2 0 0 1, -- 2: Zero = Succ(Zero)
    mkNode .not       .inline1 0 2 0, -- 3: not (Zero = Succ(Zero))
    mkNode .boolFalse .inline0 0 0 0  -- 4: false
  ]
  mkSundanceProb sorts syms nodes pool #[] #[2] #[] dts

/-- Accepting `QF_DT` `dtClash` + `subLrat` UNSAT certificate. -/
private def dtUnsatCert : SundanceCert :=
  let litMapBytes := encodeLitMap #[⟨1, 2⟩]
  let dimacsBytes : List UInt8 := "p cnf 1 2\n1 0\n-1 0\n".toUTF8.toList
  let lratBytes   : List UInt8 := [0x61, 0x06, 0x00, 0x02, 0x04, 0x00]
  let aux := pad8 litMapBytes ++ pad8 dimacsBytes ++ pad8 lratBytes
  let dimacsOff := (pad8 litMapBytes).length
  let lratOff := dimacsOff + (pad8 dimacsBytes).length
  let steps := #[
    mkStep .assume  2 #[] #[0],
    mkStep .dtClash 3 #[] #[0, 1],
    mkStep .subLrat 4 #[0, 1]
      #[0, 1, UInt32.ofNat dimacsOff, UInt32.ofNat dimacsBytes.length,
        UInt32.ofNat lratOff, UInt32.ofNat lratBytes.length]
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 4096

/-- Quantifiers problem extending `Corpus.qiProb` with `boolFalse` at node `8`. -/
private def qiUnsatProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .int]
  let pool  := #[1, 0, 0, 0, 1, 0, 3]
  let syms  := #[
    mkSym 0 .funSym 1 0 0,
    mkSym 1 .varSym 0 1 0
  ]
  let lits  := #[]
  let nodes := #[
    mkNode .symRef    .symRef  1 1 0, -- 0: x
    mkNode .symApp    .symApp  0 1 2, -- 1: P(x)
    mkNode .forallOp  .pooled  0 3 2, -- 2: (forall ((x Int)) (P x))
    mkNode .intPos    .literal 1 0 0, -- 3: 0 (canonical 0-limb Int literal)
    mkNode .symApp    .symApp  0 5 2, -- 4: P(0)
    mkNode .not       .inline1 0 4 0, -- 5: not (P 0)
    mkNode .not       .inline1 0 2 0, -- 6: not (forall ...)
    mkNode .or        .inline2 0 6 4, -- 7: (or (not (forall ...)) (P 0))
    mkNode .boolFalse .inline0 0 0 0  -- 8: false
  ]
  mkSundanceProb sorts syms nodes pool lits #[2, 5] #[]

/-- Accepting Quantifiers `instantiate` + `subLrat` UNSAT certificate. -/
private def qiUnsatCert : SundanceCert :=
  let litMapBytes := encodeLitMap #[⟨1, 2⟩, ⟨2, 4⟩]
  let dimacsBytes : List UInt8 := "p cnf 2 3\n1 0\n-2 0\n-1 2 0\n".toUTF8.toList
  -- Clause 1: [1], Clause 2: [-2], Clause 3: [-1, 2]; add [] (id=4) with hints 1, 3, 2
  let lratBytes   : List UInt8 := [0x61, 0x08, 0x00, 0x02, 0x06, 0x04, 0x00]
  let aux := pad8 litMapBytes ++ pad8 dimacsBytes ++ pad8 lratBytes
  let dimacsOff := (pad8 litMapBytes).length
  let lratOff := dimacsOff + (pad8 dimacsBytes).length
  let steps := #[
    mkStep .assume      2 #[] #[0],
    mkStep .assume      5 #[] #[1],
    mkStep .instantiate 7 #[] #[2, 3],
    mkStep .subLrat     8 #[0, 1, 2]
      #[0, 2, UInt32.ofNat dimacsOff, UInt32.ofNat dimacsBytes.length,
        UInt32.ofNat lratOff, UInt32.ofNat lratBytes.length]
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 4096

/-- Reserved `StepOp.subLia` `flags = 1` (`AuxSubKind.liaCutsat`) cert (must fail closed). -/
private def liaCutsatReservedCert : SundanceCert :=
  let steps := #[mkStep .assume 4 #[] #[0], liaCutsatReservedStep]
  mkSundanceCert #[] #[] #[] #[] #[] steps [] 0 4096

/-- Adversarial S4-09 regression: legacy `.inline0` `symRef` MUST be rejected (`rc = 0`). -/
private def badInline0SymRefProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .usort 0]
  let pool  := #[1, 2, 0, 2, 1]
  let syms  := #[mkSym 0 .funSym 0 1 0, mkSym 1 .funSym 0 1 0, mkSym 2 .funSym 1 1 0]
  let nodes := #[
    mkNode .symRef    .inline0 1 0 0,
    mkNode .symRef    .inline0 1 1 0,
    mkNode .symApp    .symApp  1 1 2,
    mkNode .symApp    .symApp  1 3 2,
    mkNode .eq        .inline2 0 0 1,
    mkNode .eq        .inline2 0 2 3,
    mkNode .not       .inline1 0 5 0,
    mkNode .or        .inline2 0 6 5,
    mkNode .boolFalse .inline0 0 0 0
  ]
  mkSundanceProb sorts syms nodes pool #[] #[4, 6] #[]

/-- Adversarial S4-04 regression: uninhabited recursive DT MUST be rejected (`rc = 0`). -/
private def badDtUninhabProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .dt 0]
  let pool  := #[1, 1, 0, 0]
  let syms  := #[
    mkSym 0 .ctorSym 1 1 0,
    mkSym 1 .selSym  1 1 1
  ]
  let dts := #[⟨1, #[⟨0, #[1]⟩]⟩]
  let nodes := #[
    mkNode .boolFalse .inline0 0 0 0
  ]
  mkSundanceProb sorts syms nodes pool #[] #[0] #[] dts

/-- Adversarial S4-09 regression: `boolFalse` with non-zero `a0` MUST be rejected (`rc = 0`). -/
private def badBoolFalseArgsProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool]
  let nodes := #[mkNode .boolFalse .inline0 0 1 0]
  mkSundanceProb sorts #[] nodes #[] #[] #[0] #[]

private def assumeNode0Cert : SundanceCert :=
  let steps := #[mkStep .assume 0 #[] #[0]]
  mkSundanceCert #[] #[] #[] #[] #[] steps [] 0 4096

/-- SUN-ROAD-4: Full `sc_check_prob_typed` fixture exercising newly-accepted BV ops
(`bvudiv`, `bvshl`, `bvcomp`, `bvult`, `bvuaddo`, `bvconcat`, `bvZeroExtend`, `bvextract`,
`ubvToInt`, `intToBv`), Arith ops (`toReal`, `toInt`, `isInt`, `intAbs`, `realAbs`,
`intDiv`, `intMod`, `realDiv`), Array ops (`arrayConst`, `arrayStore`, `arraySelect`,
`arrayDeqDiff`), and variadic `POOLED` forms (`eq`, `distinct`, `implies`, `bvadd`, `bvconcat`). -/
private def fullTypedProb : SundanceProb :=
  let sorts := #[
    mkSort 0 .bool,       -- 0: Bool
    mkSort 1 .bv 8,       -- 1: BV 8
    mkSort 2 .bv 16,      -- 2: BV 16
    mkSort 3 .bv 4,       -- 3: BV 4
    mkSort 4 .bv 1,       -- 4: BV 1
    mkSort 5 .int,        -- 5: Int
    mkSort 6 .real,       -- 6: Real
    mkSort 7 .array 1 5   -- 7: Array (BV 8) Int
  ]
  let lits := #[0, 1, 4, 8]
  -- Pool slices:
  --  0..2 : bvextract (hi=node 6 [4], lo=node 5 [1], bv=node 0)
  --  3..5 : arrayStore (arr=node 26, idx=node 0, val=node 5)
  --  6..8 : pooled eq / distinct (0, 1, 8)
  --  9..11: pooled and (11, 12, 20)
  -- 12..14: pooled bvadd (0, 1, 8)
  -- 15..17: pooled bvconcat (15 [BV 4], 15 [BV 4], 0 [BV 8] -> BV 16)
  let pool := #[6, 5, 0, 26, 0, 5, 0, 1, 8, 11, 12, 20, 0, 1, 8, 15, 15, 0]
  let nodes := #[
    mkNode .bvLit        .literal 1 1 1,  -- 0: 1bv8
    mkNode .bvLit        .literal 1 0 1,  -- 1: 0bv8
    mkNode .eq           .inline2 0 0 1,  -- 2: 1bv8 = 0bv8
    mkNode .boolFalse    .inline0 0 0 0,  -- 3: false
    mkNode .intPos       .literal 5 0 0,  -- 4: 0 : Int (canonical 0-limb)
    mkNode .intPos       .literal 5 1 1,  -- 5: 1 : Int
    mkNode .intPos       .literal 5 2 1,  -- 6: 4 : Int
    mkNode .intPos       .literal 5 3 1,  -- 7: 8 : Int
    mkNode .bvudiv       .inline2 1 0 1,  -- 8: bvudiv(0, 1) : BV 8
    mkNode .bvshl        .inline2 1 0 1,  -- 9: bvshl(0, 1) : BV 8
    mkNode .bvcomp       .inline2 4 0 1,  -- 10: bvcomp(0, 1) : BV 1
    mkNode .bvult        .inline2 0 0 1,  -- 11: bvult(0, 1) : Bool
    mkNode .bvuaddo      .inline2 0 0 1,  -- 12: bvuaddo(0, 1) : Bool
    mkNode .bvconcat     .inline2 2 0 1,  -- 13: bvconcat(0, 1) : BV 16
    mkNode .bvZeroExtend .inline2 2 7 0,  -- 14: zero_extend(8, 0) : BV 16
    mkNode .bvextract    .pooled  3 0 3,  -- 15: extract(4, 1, 0) : BV 4
    mkNode .ubvToInt     .inline1 5 0 0,  -- 16: ubv_to_int(0) : Int
    mkNode .intToBv      .inline2 1 7 4,  -- 17: int2bv(8, 0) : BV 8
    mkNode .toReal       .inline1 6 4 0,  -- 18: to_real(0) : Real
    mkNode .toInt        .inline1 5 18 0, -- 19: to_int(18) : Int
    mkNode .isInt        .inline1 0 18 0, -- 20: is_int(18) : Bool
    mkNode .intAbs       .inline1 5 4 0,  -- 21: abs(0) : Int
    mkNode .realAbs      .inline1 6 18 0, -- 22: abs(18) : Real
    mkNode .intDiv       .inline2 5 5 6,  -- 23: div(1, 4) : Int
    mkNode .intMod       .inline2 5 5 6,  -- 24: mod(1, 4) : Int
    mkNode .realDiv      .inline2 6 18 18,-- 25: rdiv(18, 18) : Real
    mkNode .arrayConst   .inline1 7 4 0,  -- 26: const_array(0) : Array(BV 8, Int)
    mkNode .arrayStore   .pooled  7 3 3,  -- 27: store(26, 0, 5) : Array(BV 8, Int)
    mkNode .arraySelect  .inline2 5 27 0, -- 28: select(27, 0) : Int
    mkNode .arrayDeqDiff .inline2 1 26 27,-- 29: array_deq_diff(26, 27) : BV 8
    mkNode .eq           .pooled  0 6 3,  -- 30: pooled eq(0, 1, 8)
    mkNode .distinct     .pooled  0 6 3,  -- 31: pooled distinct(0, 1, 8)
    mkNode .and          .pooled  0 9 3,  -- 32: pooled and(11, 12, 20)
    mkNode .bvadd        .pooled  1 12 3, -- 33: pooled bvadd(0, 1, 8)
    mkNode .bvconcat     .pooled  2 15 3  -- 34: pooled bvconcat(15, 15, 0) : BV 16
  ]
  mkSundanceProb sorts #[] nodes pool lits #[2] #[]

/-- Adversarial SUN-ROAD-4: `bvextract` with `lo > hi` MUST be rejected (`rc = 0`). -/
private def badBvExtractProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 8, mkSort 2 .bv 4, mkSort 3 .int]
  let lits := #[0, 1, 4]
  let pool := #[4, 5, 0] -- hi = 1, lo = 4 (lo > hi!)
  let nodes := #[
    mkNode .bvLit     .literal 1 1 1,
    mkNode .bvLit     .literal 1 0 1,
    mkNode .eq        .inline2 0 0 1,
    mkNode .boolFalse .inline0 0 0 0,
    mkNode .intPos    .literal 3 1 1, -- 4: 1
    mkNode .intPos    .literal 3 2 1, -- 5: 4
    mkNode .bvextract .pooled  2 0 3  -- 6: invalid extract(1, 4, 0)
  ]
  mkSundanceProb sorts #[] nodes pool lits #[2] #[]

/-- Adversarial SUN-ROAD-4: `arraySelect` with mismatched index sort MUST be rejected (`rc = 0`). -/
private def badArraySelectProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 8, mkSort 2 .int, mkSort 3 .array 1 2]
  let lits := #[0, 1]
  let nodes := #[
    mkNode .bvLit       .literal 1 1 1,
    mkNode .bvLit       .literal 1 0 1,
    mkNode .eq          .inline2 0 0 1,
    mkNode .boolFalse   .inline0 0 0 0,
    mkNode .intPos      .literal 2 0 0, -- 4: 0 : Int (canonical 0-limb)
    mkNode .arrayConst  .inline1 3 4 0, -- 5: const_array(0) : Array(BV 8, Int)
    mkNode .arraySelect .inline2 2 5 4  -- 6: invalid select(arr, Int) expecting BV 8
  ]
  mkSundanceProb sorts #[] nodes #[] lits #[2] #[]

/-- Adversarial SUN-ROAD-4: 1-arg `POOLED` `eq` MUST be rejected (`rc = 0`). -/
private def badPooledEqProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 8]
  let lits := #[0, 1]
  let pool := #[0]
  let nodes := #[
    mkNode .bvLit     .literal 1 1 1,
    mkNode .bvLit     .literal 1 0 1,
    mkNode .eq        .inline2 0 0 1,
    mkNode .boolFalse .inline0 0 0 0,
    mkNode .eq        .pooled  0 0 1  -- 4: invalid 1-arg pooled eq
  ]
  mkSundanceProb sorts #[] nodes pool lits #[2] #[]

/-- SUN-ROAD-4: Mixed `Int`/`Real` problem with `TO_REAL` + canonical 3-limb `REAL_LIT`:
`(assert (<= 1.0 (to_real x))) (assert (<= x 0))` (UNSAT). -/
private def lfkToRealMixedProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .int, mkSort 2 .real]
  let syms  := #[mkSym 0 .funSym 0 1 0] -- x : Int
  -- lits: [0] for intPos 0; [2, 1, 1] for canonical +1/1 realLit
  let lits  := #[0, 2, 1, 1]
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: x : Int
    mkNode .toReal    .inline1 2 0 0, -- 1: to_real(x) : Real
    mkNode .realLit   .literal 2 1 3, -- 2: 1.0 : Real
    mkNode .intPos    .literal 1 0 0, -- 3: 0 : Int (canonical 0-limb)
    mkNode .realLe    .inline2 0 2 1, -- 4: 1.0 <= to_real(x)
    mkNode .intLe     .inline2 0 0 3, -- 5: x <= 0
    mkNode .boolFalse .inline0 0 0 0  -- 6: false
  ]
  mkSundanceProb sorts syms nodes #[] lits #[4, 5] #[]

/-- Accepting Real-mode (`arith_sort = 1`) `LFK1` cert for `lfkToRealMixedProb`. -/
private def lfkToRealMixedCert : SundanceCert :=
  let neg1 : UInt64 := (0 : UInt64) - 1
  -- n_vars = 2 (v0 = const, v1 = x), n_hyps = 3, tot_terms = 4
  -- hyp 0 (le, 2 terms): 1 - x <= 0; hyp 1 (le, 1 term): x <= 0; hyp 2 (lt, 1 term): -1 < 0
  let lpBytes := encodeU64List [
    lfk1Magic.toUInt64 ||| ((2 : UInt64) <<< 32),
    (3 : UInt64) ||| ((4 : UInt64) <<< 32),
    (2 : UInt64) <<< 8, 0, 1, 1, neg1,
    (1 : UInt64) <<< 8, 1, 1,
    (1 : UInt64) ||| ((1 : UInt64) <<< 8), 0, neg1
  ]
  let lcBytes := encodeU64List [(3 : UInt64) ||| ((1 : UInt64) <<< 32), 0, 1, 1, 1]
  let vmapBytes := encodeU32List [1, 0, 0] -- arith_sort = 1 (Real), v0=0, v1=node 0 (x : Int)
  let lcOff := (pad8 lpBytes).length
  let aux := pad8 lpBytes ++ pad8 lcBytes ++ pad8 vmapBytes
  let steps := #[
    mkStep .assume 4 #[] #[0],
    mkStep .assume 5 #[] #[1],
    mkStep .subLfk 6 #[0, 1]
      #[0, UInt32.ofNat lpBytes.length, UInt32.ofNat lcOff, UInt32.ofNat lcBytes.length] 0
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 8192

/-- SUN-ROAD-4: Wide (> 2^28) 52-bit `Int` LFK problem:
`(assert (<= 1000000000 x)) (assert (<= x 999999999))` (UNSAT). -/
private def lfkWide52Prob : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .int]
  let syms  := #[mkSym 0 .funSym 0 1 0] -- x : Int
  let lits  := #[1000000000, 999999999]
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: x : Int
    mkNode .intPos    .literal 1 0 1, -- 1: 1000000000
    mkNode .intPos    .literal 1 1 1, -- 2: 999999999
    mkNode .intLe     .inline2 0 1 0, -- 3: 1000000000 <= x
    mkNode .intLe     .inline2 0 0 2, -- 4: x <= 999999999
    mkNode .boolFalse .inline0 0 0 0  -- 5: false
  ]
  mkSundanceProb sorts syms nodes #[] lits #[3, 4] #[]

/-- Accepting `LFK1` certificate for `lfkWide52Prob` (supports Mode-0 `i64` & Mode-1 `BigNum`). -/
private def mkLfkWide52Cert (bigNumMode : Bool) : SundanceCert :=
  let neg1 : UInt64 := (0 : UInt64) - 1
  let neg999m : UInt64 := (0 : UInt64) - 999999999
  let lpBytes := encodeU64List [
    lfk1Magic.toUInt64 ||| ((2 : UInt64) <<< 32),
    (3 : UInt64) ||| ((5 : UInt64) <<< 32),
    (2 : UInt64) <<< 8, 0, 1000000000, 1, neg1,
    (2 : UInt64) <<< 8, 0, neg999m, 1, 1,
    (1 : UInt64) ||| ((1 : UInt64) <<< 8), 0, neg1
  ]
  let lcBytes :=
    if bigNumMode then
      -- Mode-1 (BigNum flags = 1): 3 weights, maxLimbs = 1, each weight = +1 (hdr = 2, limb = 1)
      encodeU64List [(3 : UInt64) ||| ((1 : UInt64) <<< 32), 1, 2, 1, 2, 1, 2, 1]
    else
      encodeU64List [(3 : UInt64) ||| ((1 : UInt64) <<< 32), 0, 1, 1, 1]
  let vmapBytes := encodeU32List [0, 0, 0] -- arith_sort = 0 (Int), v0=0, v1=node 0 (x)
  let lcOff := (pad8 lpBytes).length
  let aux := pad8 lpBytes ++ pad8 lcBytes ++ pad8 vmapBytes
  let steps := #[
    mkStep .assume 3 #[] #[0],
    mkStep .assume 4 #[] #[1],
    mkStep .subLfk 5 #[0, 1]
      #[0, UInt32.ofNat lpBytes.length, UInt32.ofNat lcOff, UInt32.ofNat lcBytes.length] 0
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 8192

/-! ## 3. Multi-Engine Execution Harness (`InterpVM`, `FastInterp`, `PrintC` ASan+UBSan) -/

private def checkCoreFlatMod : FlatModule :=
  FlatModule.ofModule checkCoreExtMod

private def runSundanceInterp (probBA certBA : ByteArray) (workLen : Nat := 65536) :
    IO UInt64 := do
  match interpFlatCallBA checkCoreFlatMod "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi workLen) #[probBA, certBA] 20000000 with
  | .ok rc _ => return rc
  | .outOfFuel => throw <| IO.userError "checkCoreInterpCallBA ran out of fuel"
  | .ub => throw <| IO.userError "checkCoreInterpCallBA: ub"
  | .badAbi => throw <| IO.userError "checkCoreInterpCallBA: badAbi"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout

private def ubsanDriverC : String :=
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "extern uint64_t sc_cpc_check_sundance_core_bytes(uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t,uint64_t);\n" ++
  "static uint8_t *read_bin(const char *path, size_t *out_len) {\n" ++
  "  FILE *f = fopen(path, \"rb\");\n" ++
  "  if (!f) { perror(path); exit(2); }\n" ++
  "  fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);\n" ++
  "  uint8_t *buf = (uint8_t *)calloc((size_t)(n > 0 ? n : 1), 1);\n" ++
  "  if (n > 0 && fread(buf, 1, (size_t)n, f) != (size_t)n) { exit(3); }\n" ++
  "  fclose(f); *out_len = (size_t)n; return buf;\n" ++
  "}\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 4) return 1;\n" ++
  "  size_t plen = 0, clen = 0;\n" ++
  "  uint8_t *prob = read_bin(argv[1], &plen);\n" ++
  "  uint8_t *cert = read_bin(argv[2], &clen);\n" ++
  "  size_t wlen = (size_t)strtoull(argv[3], NULL, 10);\n" ++
  "  uint8_t *work = (uint8_t *)calloc(wlen > 0 ? wlen : 1, 1);\n" ++
  "  uint64_t rc = sc_cpc_check_sundance_core_bytes((uint64_t)(uintptr_t)prob, (uint64_t)plen,\n" ++
  "    (uint64_t)(uintptr_t)cert, (uint64_t)clen,\n" ++
  "    (uint64_t)(uintptr_t)work, (uint64_t)wlen);\n" ++
  "  printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(prob); free(cert); free(work);\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  -- Compile FastInterp Pack64 once for the entire test suite
  match hc : FastInterp.compile checkCoreExtMod with
  | .error e => throw <| IO.userError s!"FastInterp.compile checkCoreExtMod failed: {reprStr e}"
  | .ok _P =>
  let compiled := checkCoreVerified6 hc
  let pp := compiled.pack64
  let runFi (probBA certBA : ByteArray) (workLen : Nat) : IO UInt64 := do
    if hPre : probBA.data.toList.length < 2 ^ 60 ∧
        certBA.data.toList.length < 2 ^ 60 ∧ workLen < 2 ^ 60 then
      if hFit : probBA.size + certBA.size + workLen < USize.size then
        return runFastInterpPackedRc compiled pp probBA certBA workLen hPre hFit
      else throw <| IO.userError "buffer size exceeds USize.size"
    else throw <| IO.userError "CheckCoreFiPre violated"

  let cases : Array (String × ByteArray × ByteArray × Nat × UInt64) := #[
    -- 1. End-to-end valid UNSAT proofs (`rc = 1`)
    ("prop_lrat_unsat",     toBA propProbBytes,
                            toBA (encodeCertBytes propUnsatCert), 65536, 1),
    ("uf_cc01_unsat",       toBA (encodeProbBytes ufUnsatProb),
                            toBA (encodeCertBytes ufUnsatCert),   65536, 1),
    ("bv_bvp1_64_unsat",    toBA (encodeProbBytes bvUnsatProb),
                            toBA (encodeCertBytes bvUnsatCert),   65536, 1),
    ("dt_clash_unsat",      toBA (encodeProbBytes dtUnsatProb),
                            toBA (encodeCertBytes dtUnsatCert),   65536, 1),
    ("qi_inst_unsat",       toBA (encodeProbBytes qiUnsatProb),
                            toBA (encodeCertBytes qiUnsatCert),   65536, 1),
    -- 2. Critical `"BVP1"` magic-byte collision: MUST reject `subArt` (`0x0088`)!
    ("bv_art_collision",    toBA (encodeProbBytes bvUnsatProb),
                            toBA (encodeCertBytes bvArtCollisionCert), 65536, 0),
    ("corpus_bv_art_stub",  toBA (encodeProbBytes bvProb),
                            toBA (encodeCertBytes bvArtCert),     65536, 0),
    ("corpus_bv_poly_stub", toBA (encodeProbBytes bvProb),
                            toBA (encodeCertBytes bvPolyCert),    65536, 0),
    -- 3. Remaining Corpus fixtures & reserved Cutsat slot (`flags = 1`)
    ("corpus_prop_valid",   toBA propProbBytes,
                            toBA propCertBytes,                   65536, 1),
    ("corpus_uf_stub",      toBA ufProbBytes,
                            toBA ufCertBytes,                     65536, 0),
    ("corpus_lra_stub",     toBA (encodeProbBytes lraProb),
                            toBA (encodeCertBytes lraCert),       65536, 0),
    ("corpus_ord_stub",     toBA (encodeProbBytes lraProb),
                            toBA (encodeCertBytes ordCert),       65536, 0),
    ("corpus_lia_bb_stub",  toBA (encodeProbBytes liaBbProb),
                            toBA (encodeCertBytes liaBbCert),     65536, 0),
    ("lia_cutsat_reserved", toBA (encodeProbBytes liaBbProb),
                            toBA (encodeCertBytes liaCutsatReservedCert), 65536, 0),
    ("corpus_dt_stub",      toBA (encodeProbBytes dtProb),
                            toBA (encodeCertBytes dtCert),        65536, 0),
    ("corpus_qi_stub",      toBA (encodeProbBytes qiProb),
                            toBA (encodeCertBytes qiCert),        65536, 0),
    -- 4. Malformed / corrupted wire & undersized work fixtures (`rc = 0`)
    ("bad_prob_magic",      toBA badProbMagicBytes,
                            toBA (encodeCertBytes propUnsatCert), 65536, 0),
    ("bad_cert_magic",      toBA propProbBytes,
                            toBA badCertMagicBytes,               65536, 0),
    ("truncated_prob",      toBA truncatedProbBytes,
                            toBA (encodeCertBytes propUnsatCert), 65536, 0),
    ("bad_prob_version",    toBA badProbVersionBytes,
                            toBA (encodeCertBytes propUnsatCert), 65536, 0),
    ("empty_buffers",       ByteArray.empty,
                            ByteArray.empty,                      65536, 0),
    ("undersized_work",     toBA propProbBytes,
                            toBA (encodeCertBytes propUnsatCert), 64,    0),
    -- 5. SOUND-P0-5 (S4-04 / S4-09) fail-closed soundness regressions (`rc = 0`)
    ("s4_09_inline0_symref", toBA (encodeProbBytes badInline0SymRefProb),
                             toBA (encodeCertBytes ufUnsatCert),  65536, 0),
    ("s4_04_dt_uninhab",     toBA (encodeProbBytes badDtUninhabProb),
                             toBA (encodeCertBytes assumeNode0Cert), 65536, 0),
    ("s4_09_bfalse_a0_nz",   toBA (encodeProbBytes badBoolFalseArgsProb),
                             toBA (encodeCertBytes assumeNode0Cert), 65536, 0),
    -- 6. SUN-ROAD-4 regressions: full BV/Arith/Array/POOLED typing + TO_REAL/52-bit/BigNum LFK
    ("sun4_full_typed",      toBA (encodeProbBytes fullTypedProb),
                             toBA (encodeCertBytes bvUnsatCert),     65536, 1),
    ("sun4_bad_bvextract",   toBA (encodeProbBytes badBvExtractProb),
                             toBA (encodeCertBytes bvUnsatCert),     65536, 0),
    ("sun4_bad_arr_select",  toBA (encodeProbBytes badArraySelectProb),
                             toBA (encodeCertBytes bvUnsatCert),     65536, 0),
    ("sun4_bad_pooled_eq",   toBA (encodeProbBytes badPooledEqProb),
                             toBA (encodeCertBytes bvUnsatCert),     65536, 0),
    ("sun4_lfk_to_real_mix", toBA (encodeProbBytes lfkToRealMixedProb),
                             toBA (encodeCertBytes lfkToRealMixedCert), 65536, 1),
    ("sun4_lfk_wide52_i64",  toBA (encodeProbBytes lfkWide52Prob),
                             toBA (encodeCertBytes (mkLfkWide52Cert false)), 65536, 1),
    ("sun4_lfk_wide52_bn",   toBA (encodeProbBytes lfkWide52Prob),
                             toBA (encodeCertBytes (mkLfkWide52Cert true)),  65536, 1)
  ]

  -- Check `InterpVM` (`FlatInterp`) + `FastInterp` (`Pack64`) parity across all 22 fixtures
  for (name, pBA, cBA, wlen, expRc) in cases do
    let rcVm ← runSundanceInterp pBA cBA wlen
    let rcFi ← runFi pBA cBA wlen
    unless rcVm == expRc do
      throw <| IO.userError s!"InterpVM '{name}': got rc={rcVm}, expected rc={expRc}"
    unless rcFi == expRc do
      throw <| IO.userError s!"FastInterp '{name}': got rc={rcFi}, expected rc={expRc}"

  -- Emit C99 via `PrintC` and run ALL 32 fixtures under strict gcc ASan + UBSan!
  let cSrc ← match PrintC.ppModulePrefixed "sc_" checkCoreExtMod.fns with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"PrintC.ppModulePrefixed failed: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "sundance_c0.c"
    let drvFile := dir / "sundance_drv.c"
    let binUbsan := dir / "sundance_ubsan"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile ubsanDriverC
    let _ ← runCmdChecked "/usr/bin/gcc" #["-std=c99", "-O2", "-fsanitize=undefined,address",
      "-fno-sanitize-recover=all", "-I", "LeanQbe/T/Runtime",
      cFile.toString, drvFile.toString, "-o", binUbsan.toString]
    for (name, pBA, cBA, wlen, expRc) in cases do
      let pf := dir / s!"{name}.prob"
      let cf := dir / s!"{name}.cert"
      IO.FS.writeBinFile pf pBA
      IO.FS.writeBinFile cf cBA
      let out ← runCmdChecked binUbsan.toString #[pf.toString, cf.toString, toString wlen]
      let want := s!"RC={expRc}\n"
      unless out == want do
        throw <| IO.userError
          s!"PrintC ASan+UBSan '{name}': got '{out.trimAscii}', expected 'RC={expRc}'"
    IO.println
      s!"[ok] SundanceCheckerTest: all {cases.size} fixtures PASS (VM + FI + PrintC ASan/UBSan)"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end LeanQbeTest.T.SundanceCheckerTest

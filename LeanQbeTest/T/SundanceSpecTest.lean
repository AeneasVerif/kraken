/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Sundance.Ref.Wire
import LeanQbe.T.Examples.Sundance.Ref.Corpus
import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireLemmas
import LeanQbe.T.Examples.Sundance.Spec.SmtExt
import LeanQbe.T.Examples.Sundance.Spec.StepSound
import LeanQbe.T.Examples.Sundance.Spec.Check
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import LeanQbe.T.Examples.Sundance.Ref.Corpus
meta import LeanQbe.T.Examples.Sundance.Spec.SmtExt
meta import LeanQbe.T.Examples.Sundance.Spec.Check.Base

/-!
# Sundance Phase-1 Spec, Wire & Soundness Test Suite (`LeanQbeTest.T.SundanceSpecTest`)

M6 leaf test (`rdeps == 0`, private `import` and `meta import` only) verifying:
1. Concrete `#guard` wire roundtrips & malformed-input rejections across all 8 corpus families
   (`Prop/LRAT`, `UF/CC01`, `LRA/LFK1`, `ORD1`, `LIA/B&B`, reserved `Cutsat`, `BV/BVP1_64`,
   `BV/BVP1_32`, `DT`, `QI`).
2. Explicit `#guard` verification of `"BVP1"` (`0x31505642`) magic-byte collision disambiguation
   strictly via `StepHeader.opc` (`subBvp` vs `subArt`).
3. Concrete non-vacuity soundness proof on `Corpus.propProb` (`SundanceUnsat propProb`).
4. `#assert_std3` on EVERY headline theorem across `WireLemmas`, `SmtExt`, `StepSound`, and
   `Spec/Check/*` (`<= {propext, Classical.choice, Quot.sound}`, `0` sorry, `0` unsafe).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceSpecTest

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Ref.Corpus
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check

/-! ## 1. Concrete `#guard` Wire Roundtrip & Routing Checks -/

-- All 8 AuxSubKind routes roundtrip cleanly through `(opc, flags)`.
#guard AuxSubKind.all.all fun k =>
  routeAuxSubKind k.toOpcFlags.1 k.toOpcFlags.2 == some k

-- Critical "BVP1" magic-byte collision disambiguation:
-- BOTH 64-bit BvPoly and 32-bit Bitblast payloads start with identical "BVP1" (0x31505642) bytes,
-- yet routeAuxSubKind strictly separates them by StepHeader.opc (`subBvp` vs `subArt`)!
#guard u32OfBytesLE? (bvp1_64StubBytes.take 4) == some bvp1Magic
#guard u32OfBytesLE? (bvp1_32StubBytes.take 4) == some bvp1Magic
#guard routeAuxSubKind StepOp.subBvp.toUInt16 0 == some .bvp1_64
#guard routeAuxSubKind StepOp.subArt.toUInt16 0 == some .bvp1_32
#guard bvPolyCert.steps[0]?.bind (fun s => routeAuxSubKind s.hdr.opc s.hdr.flags) == some .bvp1_64
#guard bvArtCert.steps[0]?.bind (fun s => routeAuxSubKind s.hdr.opc s.hdr.flags) == some .bvp1_32

-- Reserved StepOp.subLia (0x0087): flags = 0 -> active B&B, flags = 1 -> reserved Cutsat,
-- all other flags rejected.
#guard routeAuxSubKind StepOp.subLia.toUInt16 0 == some .liaBb
#guard AuxSubKind.liaBb.isActivePhase1 == true
#guard routeAuxSubKind StepOp.subLia.toUInt16 1 == some .liaCutsat
#guard AuxSubKind.liaCutsat.isActivePhase1 == false
#guard liaCutsatReservedStep.subLiaBbArgs? == none
#guard routeAuxSubKind StepOp.subLia.toUInt16 2 == none

-- Full PROB & CERT encode/decode roundtrips across every theory family.
#guard decodeProbBytes? propProbBytes == some propProb
#guard decodeCertBytes? propCertBytes == some propCert
#guard decodeProbBytes? ufProbBytes == some ufProb
#guard decodeCertBytes? ufCertBytes == some ufCert
#guard decodeProbBytes? (encodeProbBytes lraProb) == some lraProb
#guard decodeCertBytes? (encodeCertBytes lraCert) == some lraCert
#guard decodeCertBytes? (encodeCertBytes ordCert) == some ordCert
#guard decodeProbBytes? (encodeProbBytes liaBbProb) == some liaBbProb
#guard decodeCertBytes? (encodeCertBytes liaBbCert) == some liaBbCert
#guard decodeProbBytes? (encodeProbBytes bvProb) == some bvProb
#guard decodeCertBytes? (encodeCertBytes bvPolyCert) == some bvPolyCert
#guard decodeCertBytes? (encodeCertBytes bvArtCert) == some bvArtCert
#guard decodeProbBytes? (encodeProbBytes dtProb) == some dtProb
#guard decodeCertBytes? (encodeCertBytes dtCert) == some dtCert
#guard decodeProbBytes? (encodeProbBytes qiProb) == some qiProb
#guard decodeCertBytes? (encodeCertBytes qiCert) == some qiCert

-- Sub-record roundtrips (`LitMap`, `BbTreeNode`, `PROB.DT`, step arg parsers).
#guard decodeLitMap? (encodeLitMap #[⟨1, 0⟩, ⟨2, 5⟩]) 0 2 == some #[⟨1, 0⟩, ⟨2, 5⟩]
#guard decodeBbTree? (encodeBbTree liaBbTree) 0 liaBbTree.size == some liaBbTree
#guard decodeDtTable? dtProb.dtRaw == some dtProb.dts
#guard ufCert.steps[2]?.bind DecodedStep.subCcArgs? ==
  some ⟨0, cc01StubBytes.length, 0, 4⟩
#guard lraCert.steps[2]?.bind DecodedStep.subLfkArgs? ==
  some ⟨0, lfk1StubBytes.length, 0, 0, false⟩
#guard ordCert.steps[2]?.bind DecodedStep.subLfkArgs? ==
  some ⟨0, ord1StubBytes.length, 0, 0, true⟩
#guard liaBbCert.steps[1]?.bind DecodedStep.subLiaBbArgs? == some ⟨0, 3, 2⟩
#guard bvPolyCert.steps[0]?.bind DecodedStep.subBvpArgs? ==
  some ⟨0, bvp1_64StubBytes.length, 0, 0⟩
#guard bvArtCert.steps[0]?.bind DecodedStep.subArtArgs? ==
  some ⟨0, bvp1_32StubBytes.length⟩

-- Malformed / corrupted inputs fail closed (`none`).
#guard decodeProbBytes? badProbMagicBytes == none
#guard decodeCertBytes? badCertMagicBytes == none
#guard decodeProbBytes? truncatedProbBytes == none
#guard decodeProbBytes? badProbVersionBytes == none

-- L0 `SmtExt` sort, signature, and datatype extraction on corpus fixtures.
#guard resolveSort propProb.sorts 0 == some .bool
#guard resolveSort bvProb.sorts 1 == some (.bv 8)
#guard (probToSig ufProb).usorts == 1
#guard (probToSig ufProb).funs.length == 3
#guard (probToSig dtProb).dts == 1
#guard checkDtDeclsWf propProb == true
#guard checkDtDeclsWf dtProb == true
#guard (probToDtDecls dtProb).length == 1
#guard (probToDtDecls dtProb)[0]?.map (fun d => d.ctors.length) == some 2
#guard decodeBinderVars (probToDag qiProb) 3 1 == some [(1, .int)]

-- S4-04: Empty (0-ctor) and unproductive cyclic (`Loop = MkLoop Loop`) PROB.DT fixtures.
private def emptyDtTrueProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .dt 0]
  let dts   := #[⟨1, #[]⟩]
  let nodes := #[mkNode .boolTrue .inline0 0 0 0]
  mkSundanceProb sorts #[] nodes #[] #[] #[0] #[] dts

private def loopDtTrueProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .dt 0]
  let pool  := #[1, 1]
  let syms  := #[mkSym 0 .ctorSym 1 1 0, mkSym 1 .selSym 1 1 1]
  let dts   := #[⟨1, #[⟨0, #[1]⟩]⟩]
  let nodes := #[mkNode .boolTrue .inline0 0 0 0]
  mkSundanceProb sorts syms nodes pool #[] #[0] #[] dts

#guard checkDtDeclsWf emptyDtTrueProb == false
#guard probToDtDecls emptyDtTrueProb == []
#guard checkDtDeclsWf loopDtTrueProb == false
#guard probToDtDecls loopDtTrueProb == []

-- S4-07: `extendDag` rebases 0-based `CERT.POOLX` & `CERT.LITX` offsets when `p.pool.size > 0`.
private def poolRebaseCert : SundanceCert :=
  let symsX  := #[mkSym 3 .funSym 1 0 0] -- 0-based argPoolOff=0 into poolX
  let nodesX := #[
    mkNode .or     .pooled  0 1 2, -- 0-based poolOff=1 into poolX (`ufProb.pool.size == 5` -> 6)
    mkNode .intPos .literal 0 0 1  -- 0-based litOff=0 into litX
  ]
  mkSundanceCert #[] symsX nodesX #[1, 4, 6] #[42] #[] [] 0 512

#guard (extendDag ufProb poolRebaseCert).syms[3]?.map SymRec.argPoolOff == some 5
#guard (extendDag ufProb poolRebaseCert).nodes[8]?.map NodeRec.a0 == some 6
#guard (extendDag liaBbProb poolRebaseCert).nodes[7]?.map NodeRec.a0 == some 3

-- S4-08: `PUSH`/`POP` scope replay tracking, underflow rejection, and `ASSUME`-in-scope rejection.
private def pushPopCert : SundanceCert :=
  let steps := #[
    mkStep .push 0 #[] #[],
    mkStep .pop  2 #[0] #[]
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps [] 1 512

private def underflowPopCert : SundanceCert :=
  mkSundanceCert #[] #[] #[] #[] #[] #[mkStep .pop 2 #[0] #[]] [] 1 512

private def assumeInScopeCert : SundanceCert :=
  let steps := #[mkStep .push 0 #[] #[], mkStep .assume 2 #[] #[0]]
  mkSundanceCert #[] #[] #[] #[] #[] steps [] 1 512

#guard activeScopesAt pushPopCert 1 == [⟨0, 0⟩]
#guard replayScopesTo? pushPopCert 2 == some ([], [(0, 1)])
#guard replayScopesTo? underflowPopCert 1 == none
#guard replayScopesTo? assumeInScopeCert 2 == none

-- S4-09: Canonical `decodeRealLit?` (`limbsToRat?`), `.varSym`-only `decodeBinderVars`,
-- `dagNatLitAt?`, and `bvextract` `hi < w` checking.
#guard (decodeRealLit? (R := Rat) #[] 0 0) == some 0
#guard (decodeRealLit? (R := Rat) #[2, 3, 2] 0 3) == some (mkRat 3 2)
#guard (decodeRealLit? (R := Rat) #[3, 3, 2] 0 3) == some (mkRat (-3) 2)
#guard (decodeRealLit? (R := Rat) #[2, 3, 0] 0 3) == none -- den = 0 rejected!
#guard (decodeRealLit? (R := Rat) #[2, 2, 4] 0 3) == none -- unreduced 2/4 rejected!

-- `.funSym` node in quantifier binder slot MUST fail closed (`none`)!
private def badFunBinderDag : DagTable :=
  { sorts := #[mkSort 0 .bool, mkSort 1 .int]
    syms  := #[mkSym 0 .funSym 0 1 0]
    nodes := #[mkNode .symRef .symRef 1 0 0]
    pool  := #[0]
    lits  := #[] }
#guard decodeBinderVars badFunBinderDag 0 1 == none

-- `SundanceWorkLayout` 8B alignment check.
#guard (computeSundanceWorkLayout 16 4 32 4096).totalBytes % 8 == 0

/-! ## 2. Concrete Non-Vacuity Soundness Checks (`Corpus.propProb` & `S4-04` Non-Vacuity) -/

/-- `S4-04` regression theorem (`<= std3`): 0-constructor datatype fails `ProbDagWf`. -/
private theorem emptyDtTrueProb_not_wf : ¬ ProbDagWf emptyDtTrueProb := by
  intro hwf
  have hdt : checkDtDeclsWf emptyDtTrueProb = true := hwf.2.2.2
  revert hdt
  decide

/-- `S4-04` regression theorem (`<= std3`): `(assert true)` with an empty 0-constructor `PROB.DT`
is SATISFIABLE (`¬ SundanceUnsat`), never vacuously UNSAT! -/
private theorem emptyDtTrueProb_not_unsat : ¬ SundanceUnsat emptyDtTrueProb := by
  intro hunsat
  rcases Model.nonempty (probToSig emptyDtTrueProb) with ⟨M⟩
  have hdtF : checkDtDeclsWf emptyDtTrueProb = false := by decide
  have hdts : probToDtDecls emptyDtTrueProb = [] := by simp only [probToDtDecls, hdtF]; rfl
  refine hunsat M ⟨hdts ▸ dtModelAxioms_nil _ M, ?_⟩
  intro tid hmem
  have hal : emptyDtTrueProb.asserts.toList = [0] := rfl
  rw [hal, List.mem_singleton] at hmem
  subst hmem
  unfold evalBoolNode
  have hn0 : (0 : UInt32).toNat = 0 := rfl
  rw [hn0]
  have hs0 : resolveSort (probToDag emptyDtTrueProb).sorts 0 = some .bool :=
    resolveSort_bool (r := mkSort 0 .bool) (by decide) rfl
  have hev := evalDagNode_boolTrue (probToDag emptyDtTrueProb) M (defaultVarEnv M)
    (i := 0) (n := mkNode .boolTrue .inline0 0 0 0) (by decide) (by decide) rfl hs0
  rw [hev]
  trivial

/-- `S4-04` regression theorem (`<= std3`): unproductive cyclic `Loop = MkLoop Loop` fails
`ProbDagWf` and is NOT vacuously `SundanceUnsat` on `(assert true)`. -/
private theorem loopDtTrueProb_not_wf_and_not_unsat :
    ¬ ProbDagWf loopDtTrueProb ∧ ¬ SundanceUnsat loopDtTrueProb := by
  have hrs1 : resolveSort loopDtTrueProb.sorts 1 = some (.dt 0) :=
    resolveSort_dt (r := mkSort 1 .dt 0) (by decide) rfl
  have hrl0 : resolveSortList loopDtTrueProb.sorts loopDtTrueProb.pool 0 1 = some [.dt 0] := by
    have hp0 : loopDtTrueProb.pool[0]? = some 1 := by decide
    unfold resolveSortList
    rw [hp0]
    dsimp only [bind, Option.bind]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, hrs1]
    rfl
  have hrl1 : resolveSortList loopDtTrueProb.sorts loopDtTrueProb.pool 1 1 = some [.dt 0] := by
    have hp1 : loopDtTrueProb.pool[1]? = some 1 := by decide
    unfold resolveSortList
    rw [hp1]
    dsimp only [bind, Option.bind]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, hrs1]
    rfl
  have hvc : validateDtCtorSorts? loopDtTrueProb 1 0 ⟨0, #[1]⟩ = some [.dt 0] := by
    have hsym0 : loopDtTrueProb.syms[0]? = some (mkSym 0 .ctorSym 1 1 0) := by decide
    have hsym1 : loopDtTrueProb.syms[1]? = some (mkSym 1 .selSym 1 1 1) := by decide
    have hpsz : loopDtTrueProb.pool.size = 2 := rfl
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have h0 : (0 : UInt32).toNat = 0 := rfl
    have hcsz : (#[1] : Array UInt32).size = 1 := rfl
    unfold validateDtCtorSorts?
    simp only [h0, h1, hsym0, bind, Option.bind, mkSym, hpsz, hrl0, hcsz,
      validateDtCtorSorts?.checkSels, hsym1, hrl1, hrs1]
    simp
  have hextr : extractValidatedDts? loopDtTrueProb loopDtTrueProb.dts.toList =
      some [(0, [[.dt 0]])] := by
    have hdl : loopDtTrueProb.dts.toList = [⟨1, #[⟨0, #[1]⟩]⟩] := by decide
    have hcl : (#[⟨0, #[1]⟩] : Array DtCtorWire).toList = [⟨0, #[1]⟩] := rfl
    have hne : (#[⟨0, #[1]⟩] : Array DtCtorWire).isEmpty = false := rfl
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [hdl]
    unfold extractValidatedDts?
    rw [hne, h1, hrs1, hcl]
    dsimp only [bind, Option.bind, List.mapM, List.mapM.loop, pure]
    rw [hvc]
    unfold extractValidatedDts?
    rfl
  have hdtF : checkDtDeclsWf loopDtTrueProb = false := by
    unfold checkDtDeclsWf
    rw [hextr]
    simp [loopDtTrueProb, mkSundanceProb, mkSort, computeInhabitedDts,
      sortInhabitedWith, natListNodupB]
  refine ⟨?_, ?_⟩
  · intro hwf
    have hdt : checkDtDeclsWf loopDtTrueProb = true := hwf.2.2.2
    rw [hdtF] at hdt
    cases hdt
  · intro hunsat
    rcases Model.nonempty (probToSig loopDtTrueProb) with ⟨M⟩
    have hdts : probToDtDecls loopDtTrueProb = [] := by simp only [probToDtDecls, hdtF]; rfl
    refine hunsat M ⟨hdts ▸ dtModelAxioms_nil _ M, ?_⟩
    intro tid hmem
    have hal : loopDtTrueProb.asserts.toList = [0] := rfl
    rw [hal, List.mem_singleton] at hmem
    subst hmem
    unfold evalBoolNode
    have hn0 : (0 : UInt32).toNat = 0 := rfl
    rw [hn0]
    have hs0 : resolveSort (probToDag loopDtTrueProb).sorts 0 = some .bool :=
      resolveSort_bool (r := mkSort 0 .bool) (by decide) rfl
    have hev := evalDagNode_boolTrue (probToDag loopDtTrueProb) M (defaultVarEnv M)
      (i := 0) (n := mkNode .boolTrue .inline0 0 0 0) (by decide) (by decide) rfl hs0
    rw [hev]
    trivial

/-- Non-vacuity check: `Corpus.propProb` (`(assert (and p (not p)))`) is genuinely
`SundanceUnsat` under `evalProb`! -/
private theorem propProb_unsat_nv : SundanceUnsat propProb := by
  intro M hprob
  have h2 : evalBoolNode (probToDag propProb) M (defaultVarEnv M) 2 :=
    hprob.2 2 (by decide)
  unfold evalBoolNode at h2
  have h2nat : (2 : UInt32).toNat = 2 := by decide
  rw [h2nat] at h2
  have hs0 : resolveSort (probToDag propProb).sorts 0 = some .bool :=
    resolveSort_bool (r := mkSort 0 .bool) (by decide) rfl
  have h1step := evalDagNode_inline1 (probToDag propProb) M (defaultVarEnv M) (i := 1)
    (n := mkNode .not .inline1 0 0 0) (op := .not) (resSort := .bool)
    (by decide) (by decide) hs0 rfl (by decide)
  have h2step := evalDagNode_inline2 (probToDag propProb) M (defaultVarEnv M) (i := 2)
    (n := mkNode .and .inline2 0 0 1) (op := .and) (resSort := .bool)
    (by decide) (by decide) hs0 rfl (by decide) (by decide)
  have ha0 : (mkNode .not .inline1 0 0 0).a0.toNat = 0 := by decide
  have hb0 : (mkNode .and .inline2 0 0 1).a0.toNat = 0 := by decide
  have hb1 : (mkNode .and .inline2 0 0 1).a1.toNat = 1 := by decide
  rw [ha0] at h1step
  rw [hb0, hb1] at h2step
  rw [h2step, h1step] at h2
  cases h0 : evalDagNode (probToDag propProb) M (defaultVarEnv M) 0 with
  | none => rw [h0] at h2; exact h2
  | some v =>
    rcases v with ⟨σ, val⟩
    cases σ with
    | bool =>
      rw [h0] at h2
      exact h2.2 h2.1
    | int | real | bv _ | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
      rw [h0] at h2
      exact h2

/-! ## 3. `#assert_std3` Audits on EVERY Headline Theorem -/

-- WireLemmas (`Sundance.Proofs.Lib.WireLemmas`)
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.routeAuxSubKind_toOpcFlags
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.auxSubKind_toOpcFlags_injective
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.bvp1_magic_disambiguated_by_opc
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.subLia_flags_partition
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.litMapEntry_ofBytesLE?_toBytesLE
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.bbTreeNode_ofBytesLE?_toBytesLE
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.decodeLitMap?_encodeLitMap
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.decodeBbTree?_encodeBbTree
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.workLayout_aligned
#assert_std3 LeanQbe.T.Examples.Sundance.Proofs.Lib.workLayout_ordered

-- SmtExt (`Sundance.Spec.SmtExt`)
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.varEnv_update_same
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.varEnv_update_ne
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.evalForall_inst
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.evalExists_intro
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.not_evalForall_iff_evalExists_not
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtSubtermChain_rank_lt
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtSubtermChain_irrefl
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.extendModel_symApply_orig
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtModelAxioms_nil
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.skolem_choice_exists
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.resolveSort_append
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.resolveSort_bool
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.resolveSort_dt
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.evalDagNode_boolTrue
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.evalDagNode_boolFalse
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.evalDagNode_inline1
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.evalDagNode_inline2

-- StepSound (`Sundance.Spec.StepSound`)
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.tseitin_rule_prop_valid
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.tseitin_22_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subLrat_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subLrat_premises_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.curryApply_eq_funVal_apply
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.curryApply_congr
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subCc_eq_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subCc_diseq_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subCc_clause_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subLfk_int_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subLfk_real_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subOrd_int_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subOrd_real_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.intTightUb_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.intTightLb_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.arithTrichotomy_int_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.arithTrichotomy_real_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.int_split_complete
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.real_isInt_split_complete
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.liaBbTree_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subLia_cutsat_reserved
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subBvp_eq_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subBvp_unsat_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subArt_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.subArt_words_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtSplit_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtInjective_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtClash_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtCollapseSelector_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtCollapseTester_pos_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtCollapseTester_neg_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtCycle_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtTesterSplit_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.dtConsEq_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.qi_inst_sound
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.skolem_conservativity
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.skolem_ext_conservativity
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.cert_replay_unsat_sound

-- Per-Function FrameCalc Check Specs (`Sundance.Spec.Check.*`)
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.sundanceStateView_toWords64_length
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.activeScopesHold_nil
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.sundanceUnsat_of_stepRefutes
#assert_std3 LeanQbeTest.T.SundanceSpecTest.emptyDtTrueProb_not_wf
#assert_std3 LeanQbeTest.T.SundanceSpecTest.emptyDtTrueProb_not_unsat
#assert_std3 LeanQbeTest.T.SundanceSpecTest.loopDtTrueProb_not_wf_and_not_unsat
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.scValidateProbSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.scValidateCertSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.scCheckTseitinSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.scCheckDtQuantSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.scCheckSubCcSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.scCheckSubLfkSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.scCheckSubBvpSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.scCheckSubLiaBbSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.scCheckSubLratSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.sundanceCheckBytesSpec_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.specs_nodup
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.specs_noExit
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.specs_xfree
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.Check.has_sundance_check_bytes
#assert_std3 LeanQbeTest.T.SundanceSpecTest.propProb_unsat_nv

end LeanQbeTest.T.SundanceSpecTest

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.Dag.Eval
public import LeanQbe.T.Examples.Cpc.Dag.Sound
public import LeanQbe.T.Examples.Cpc.Rare.Pat
public import LeanQbe.T.Examples.Cpc.Rare.Bytecode
public import LeanQbe.T.Examples.Cpc.Rare.Rom
public import LeanQbe.T.Examples.Cpc.Rare.Match
public import LeanQbe.T.Examples.Cpc.Rare.Sem
public import LeanQbe.T.Examples.Cpc.Ref.Validate
public import LeanQbe.T.Examples.Cpc.Ref.Replay
public import LeanQbe.T.Examples.Cpc.Ref.Check
public import LeanQbe.T.Examples.Cpc.Rules.Proof
public import LeanQbe.T.Examples.Cpc.Rules.RefSound
import Init.Omega

/-!
# Reference RARE VM Integration, `Rare.Matches` & End-to-End `Ref.Vm` Soundness (`Cpc.Ref.Vm`)

Connects the 17-opcode RARE bytecode matcher (`Cpc.Rare.Match` & `Cpc.Rare.Sem`) to the two-pass
`CPC1` reference checker (`Cpc.Ref.{Validate,Replay,Check}`) and L3 proof-replay soundness
(`Cpc.Rules.{Proof,RefSound}`), strictly within `<= std3`:

1. **Ruling 4 `Rare.Matches` & `match_sound`**:
   - `rareStepArgs?`: decodes `StepOp.rare` (`0x0080`) `StepRec` arguments `#[ruleId, hint_0, ...]`.
   - `RareMatches` / `RareMatchesWords`: relational matching predicates over `"CPCR"` ROM entries
     and single-rule word streams, with `rareMatches_sound` and `rareMatchesWords_sound`.
   - `rareStepRulePred`: L2/L3 `Rules.StepRulePred` for `StepOp.rare`.
2. **Computable `Ref.Vm` Reference Checkers**:
   - `checkRareStep`: computable `ExtraRuleChecker` dispatching `StepOp.rare` to `rareVmExecStep`.
   - `combineExtraRuleChecker` / `combineStepRulePred`: composable rule-checker combinators.
   - `replayWithRare`, `checkWithRare`, `checkBytesWithRare`, `checkByteArraysWithRare` (and
     `*WithRareAnd` variants) reading the pinned `"CPCR"` ROM tail directly from `in0 = PROB ‖ ROM`.
   - `execRareRewrite`: equational `lhs = rhs` convenience checker over `ValidatedDag`.
3. **End-to-End `Rules.Proof` ↔ `Dag.DagView` Bridge & `Unsat` Soundness (`<= std3`)**:
   - `rareStepRulePred_sound`, `checkRareStep_refines`, `checkWithRare_proofOk`,
     `checkWithRare_unsat`, `checkBytesWithRare_sound`, `checkByteArraysWithRare_sound`, and
     `execRareRewrite_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Ref

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. `StepOp.rare` Argument Decoding, `RareMatches` & Single-Rule ROM Wrapper -/

/-- Decode a `StepOp.rare` (`0x0080`) step's `(ruleId, hints)` from `step.args`:
`args[0]` is the ROM `ruleId`, and `args[1..]` are the list-variable length hints. -/
def rareStepArgs? (step : StepRec) : Option (Nat × Array Nat) :=
  if step.header.opc == StepOp.rare.toUInt16 &&
      step.header.flags == stepFlagNone &&
      step.frameValidB then
    match step.args.toList with
    | [] => none
    | ruleIdW :: hintWs => some (ruleIdW.toNat, (hintWs.map UInt32.toNat).toArray)
  else
    none

/-- Present a `ValidatedDag` as a combined `PROB ‖ CERT` `Dag.DagView`. -/
def vdToDagView (vd : ValidatedDag) : Dag.DagView :=
  { prob := vd.prob, cert := vd.cert }

/-- Present a `ValidatedDag` as a `Rare.DagView` for the 17-opcode RARE VM. -/
def vdToRareDagView (vd : ValidatedDag) : Rare.DagView :=
  Rare.toRareDagView (vdToDagView vd)

/-- Pack a single compiled rule word stream into a 1-rule `"CPCR"` ROM container. -/
def encodeSingleRuleRom (ruleWords : List UInt32) (nPrem nList : Nat) : Option ByteArray :=
  if ruleWords.length < 65536 && nPrem < 256 && nList < 256 then
    let hdr : RomHeader :=
      { magic := romMagic
        version := formatVersion
        nRules := 1
        codeWords := UInt32.ofNat ruleWords.length }
    let entry : RomIndexEntry :=
      { off := 0
        len := UInt16.ofNat ruleWords.length
        nPrem := UInt8.ofNat nPrem
        nList := UInt8.ofNat nList }
    some (Rare.wordsToBytesLE (hdr.toWords.toList ++ Rare.romIndexEntryToWords entry ++ ruleWords))
  else
    none

/-- Computable single-rule bytecode matcher over a `Dag.DagView` and raw `ruleWords`. -/
def rareMatchesWordsB (ruleWords : List UInt32) (d : Dag.DagView) (concl : Nat)
    (prems hints : Array Nat) : Bool :=
  match encodeSingleRuleRom ruleWords prems.size hints.size with
  | none => false
  | some rom => Rare.rareVmExecStep (Rare.toRareDagView d) rom 0 concl prems hints

/-- Relational Ruling 4 matching predicate over a single rule word stream `ruleWords`. -/
def RareMatchesWords (ruleWords : List UInt32) (d : Dag.DagView) (concl : Nat)
    (prems hints : Array Nat) : Prop :=
  rareMatchesWordsB ruleWords d concl prems hints = true

/-- Relational Ruling 4 matching predicate over a `"CPCR"` ROM `rom` and `ruleId`. -/
def RareMatches (rom : ByteArray) (d : Dag.DagView) (ruleId concl : Nat)
    (prems hints : Array Nat) : Prop :=
  Rare.rareVmExecStep (Rare.toRareDagView d) rom ruleId concl prems hints = true

/-- L2/L3 `Rules.StepRulePred` for `StepOp.rare` steps checked against `"CPCR"` ROM `rom`. -/
def rareStepRulePred (rom : ByteArray) : Rules.StepRulePred :=
  fun p c step premTerms =>
    let d : Dag.DagView := { prob := p, cert := c }
    step.header.concl.toNat < d.nNodes ∧
    (∀ t ∈ premTerms, t.toNat < d.nNodes) ∧
    ∃ ruleId hints,
      rareStepArgs? step = some (ruleId, hints) ∧
      RareMatches rom d ruleId step.header.concl.toNat
        (premTerms.map UInt32.toNat).toArray hints

/-- Disjunction of two L2/L3 `Rules.StepRulePred` rule sets. -/
def combineStepRulePred (R1 R2 : Rules.StepRulePred) : Rules.StepRulePred :=
  fun p c step premTerms => R1 p c step premTerms ∨ R2 p c step premTerms

/-! ## 2. Pure Computable `Ref.Vm` Reference RARE Checker & Replay Entrypoints -/

/-- Computable `ExtraRuleChecker` executing `StepOp.rare` (`0x0080`) steps via the 17-op RARE VM
against `"CPCR"` ROM `rom`. All non-`rare` or malformed steps fail closed (`false`). -/
def checkRareStep (rom : ByteArray) : ExtraRuleChecker :=
  fun vd step premTerms =>
    let d : Dag.DagView := vdToDagView vd
    let nNodes := d.nNodes
    if step.header.concl.toNat < nNodes &&
        premTerms.all (fun t => t.toNat < nNodes) then
      match rareStepArgs? step with
      | none => false
      | some (ruleId, hints) =>
        Rare.rareVmExecStep (Rare.toRareDagView d) rom ruleId
          step.header.concl.toNat (premTerms.map UInt32.toNat).toArray hints
    else
      false

/-- Compose two computable `ExtraRuleChecker`s (accept if either accepts). -/
def combineExtraRuleChecker (c1 c2 : ExtraRuleChecker) : ExtraRuleChecker :=
  fun vd step premTerms => c1 vd step premTerms || c2 vd step premTerms

/-- Pass-2 reference replayer supporting control opcodes + `StepOp.rare` against `rom`. -/
def replayWithRare (rom : ByteArray) (vd : ValidatedDag) : Bool :=
  replayWith (checkRareStep rom) vd

/-- Pass-2 reference replayer supporting control opcodes + `extra` + `StepOp.rare`. -/
def replayWithRareAnd (extra : ExtraRuleChecker) (rom : ByteArray) (vd : ValidatedDag) : Bool :=
  replayWith (combineExtraRuleChecker extra (checkRareStep rom)) vd

/-- Two-pass reference checker on decoded `(p, c)` with `"CPCR"` ROM `rom`. -/
def checkWithRare (rom : ByteArray) (p : Prob) (c : Cert) : Bool :=
  checkWith (checkRareStep rom) p c

/-- Two-pass reference checker on decoded `(p, c)` combining `extra` with `"CPCR"` ROM `rom`. -/
def checkWithRareAnd (extra : ExtraRuleChecker) (rom : ByteArray) (p : Prob) (c : Cert) : Bool :=
  checkWith (combineExtraRuleChecker extra (checkRareStep rom)) p c

/-- Two-pass byte-level reference checker on `in0 = PROB ‖ ROM` and `cert = CERT`, dispatching
`StepOp.rare` steps against the embedded `"CPCR"` ROM tail returned by `validateBytes`. -/
def checkBytesWithRare (in0 cert : List UInt8) : Bool :=
  match validateBytes in0 cert with
  | none => false
  | some (vd, rom) => replayWithRare (ByteArray.mk rom.toArray) vd

/-- Two-pass byte-level reference checker combining `extra` with the embedded `"CPCR"` ROM tail. -/
def checkBytesWithRareAnd (extra : ExtraRuleChecker) (in0 cert : List UInt8) : Bool :=
  match validateBytes in0 cert with
  | none => false
  | some (vd, rom) => replayWithRareAnd extra (ByteArray.mk rom.toArray) vd

/-- `ByteArray` wrapper for `checkBytesWithRare`. -/
def checkByteArraysWithRare (in0 cert : ByteArray) : Bool :=
  checkBytesWithRare in0.toList cert.toList

/-- `ByteArray` wrapper for `checkBytesWithRareAnd`. -/
def checkByteArraysWithRareAnd (extra : ExtraRuleChecker) (in0 cert : ByteArray) : Bool :=
  checkBytesWithRareAnd extra in0.toList cert.toList

/-- Direct equational (`lhs = rhs`) RARE VM check on a `ValidatedDag` with `eqOp = NodeOp.eq`. -/
def execRareRewrite (vd : ValidatedDag) (rom : ByteArray) (ruleId : Nat)
    (lhs rhs : TermId) (prems : List TermId := []) (hints : Array Nat := #[]) : Bool :=
  let d : Dag.DagView := vdToDagView vd
  let nNodes := d.nNodes
  lhs.toNat < nNodes &&
  rhs.toNat < nNodes &&
  prems.all (fun t => t.toNat < nNodes) &&
  Rare.rareVmExec (Rare.toRareDagView d) rom ruleId
    lhs.toNat rhs.toNat (prems.map UInt32.toNat).toArray hints NodeOp.eq.toUInt16

/-! ## 3. Step-Stripped Certificate & Signature-Preserving Model Cast Helpers -/

/-- Strip `CERT.STEP` from a `Cert` while keeping all `SORTX`/`SYMX`/`NODEX`/`POOLX`/`LITX`/`AUX`
tables intact so any Pass-1 `DagWfTables` immediately lifts to `Dag.DagView.Wf`. -/
def stripCertSteps (c : Cert) : Cert :=
  { c with
    header := { c.header with nSteps := 0, stepWords := 0 }
    steps := #[] }

/-- Helper transport of `List.get` along an equality of function-signature lists. -/
theorem funSigGetEq {f1 f2 : List FunSig} (h : f1 = f2) (i : Fin f2.length) :
    f1.get ⟨i.val, by rw [h]; exact i.isLt⟩ = f2.get i := by
  subst h; rfl

/-- Carrier-preserving model transport along an equality of `Sig.funs` lists.
Preserves `R`, `realField`, `U`, `D`, `divZ`, `modZ`, `divR`, `defaultVal`, and `toTheoryModel`
definitionally (`rfl`). -/
def castModelFuns {sig1 sig2 : Sig} (hFuns : sig1.funs = sig2.funs) (M : Model sig1) :
    Model sig2 where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun i =>
    let j : Fin sig1.funs.length := ⟨i.val, by rw [hFuns]; exact i.isLt⟩
    funSigGetEq hFuns i ▸ M.sym j
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

end

public section

/-! ## 4. Ruling 4 `match_sound` Theorems (`<= std3`) -/

private theorem u8_toNat_ofNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  have hm : (UInt8.ofNat n).toNat = n % 256 := UInt8.toNat_ofNat'
  omega

private theorem u16_toNat_ofNat_lt {n : Nat} (h : n < 65536) : (UInt16.ofNat n).toNat = n := by
  have hm : (UInt16.ofNat n).toNat = n % 65536 := UInt16.toNat_ofNat'
  omega

private theorem encodeSingleRuleRom_lookup {ruleWords : List UInt32} {nPrem nList : Nat}
    {rom : ByteArray} (henc : encodeSingleRuleRom ruleWords nPrem nList = some rom) :
    Rare.romLookupEntry rom 0 =
      some ({ off := 0, len := ruleWords.length, nPrem, nList }, ruleWords) := by
  unfold encodeSingleRuleRom at henc
  by_cases hbounds :
      (decide (ruleWords.length < 65536) && decide (nPrem < 256) && decide (nList < 256)) = true
  · simp only [hbounds, ↓reduceIte, Option.some.injEq] at henc
    subst henc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
    rcases hbounds with ⟨⟨hlen, hnp⟩, hnl⟩
    let hdr : RomHeader :=
      { magic := romMagic
        version := formatVersion
        nRules := 1
        codeWords := UInt32.ofNat ruleWords.length }
    let entry : RomIndexEntry :=
      { off := 0
        len := UInt16.ofNat ruleWords.length
        nPrem := UInt8.ofNat nPrem
        nList := UInt8.ofNat nList }
    have hhdrList :
        hdr.toWords.toList = [romMagic, formatVersion, 1, UInt32.ofNat ruleWords.length] := rfl
    have hhdr :
        RomHeader.ofWords? #[romMagic, formatVersion, 1, UInt32.ofNat ruleWords.length] =
          some hdr :=
      RomHeader.ofWords?_toWords hdr
    have hentry :
        Rare.romIndexEntryOfWords? entry.off (Rare.romIndexEntryWord1 entry) = some entry :=
      RomIndexEntry.ofBytesLE?_toBytesLE entry
    have hcw : hdr.codeWords.toNat = ruleWords.length :=
      Rare.u32_toNat_ofNat (by omega)
    have hlenNat : entry.len.toNat = ruleWords.length := u16_toNat_ofNat_lt hlen
    have hnpNat : entry.nPrem.toNat = nPrem := u8_toNat_ofNat_lt hnp
    have hnlNat : entry.nList.toNat = nList := u8_toNat_ofNat_lt hnl
    unfold Rare.romLookupEntry
    rw [Rare.bytesToWordsLE_wordsToBytesLE]
    change Rare.romLookupWords
        (hdr.toWords.toList ++ Rare.romIndexEntryToWords entry ++ ruleWords) 0 = _
    rw [hhdrList]
    simp only [Rare.romIndexEntryToWords, List.cons_append, List.nil_append, Rare.romLookupWords]
    rw [hhdr]
    have hnr : hdr.nRules.toNat = 1 := rfl
    have hmagic : hdr.magic = romMagic := rfl
    have hver : hdr.version = formatVersion := rfl
    have hbodyLen : (entry.off :: Rare.romIndexEntryWord1 entry :: ruleWords).length =
        2 * 1 + ruleWords.length := by
      simp; omega
    simp only [hmagic, hver, hnr, hcw, hbodyLen, beq_self_eq_true, Bool.and_self,
      Nat.mul_zero, List.drop_zero, List.take_succ_cons, List.take_zero]
    rw [hentry]
    simp only [Rare.RomEntryMeta.ofWire, hlenNat, hnpNat, hnlNat]
    have hoff0 : entry.off.toNat = 0 := rfl
    simp [hoff0, List.drop_succ_cons, List.take_length]
  · simp [hbounds] at henc

/-- Ruling 4 `match_sound` over a `"CPCR"` ROM (`<= std3`): whenever `RareMatches rom d ruleId
concl prems hints` holds on a well-formed `Dag.DagView`, there exists a matched `Rare.Subst`
satisfying both syntactic `PatMatch`/`PatListMatch`/`guardEval` and denotational
`PatDenotes`/`PatListDenotes`/`SemGuardHolds` for every `Model d.sig` and `VarEnv`. -/
theorem rareMatches_sound {rom : ByteArray} {d : Dag.DagView} (hwf : d.Wf)
    {ruleId concl : Nat} {prems hints : Array Nat} {r : Rare.Rule}
    (hmatch : RareMatches rom d ruleId concl prems hints)
    (hdec : Rare.decodeRomRule rom ruleId = some r)
    (htwf : r.theoryWf = true)
    (hconclLt : concl < d.nNodes)
    (hpremsLt : ∀ c ∈ prems.toList, c < d.nNodes) :
    ∃ σ : Rare.Subst,
      r.wf = true ∧
      Rare.PatMatch (Rare.toRareDagView d) σ r.concl concl ∧
      Rare.PatListMatch (Rare.toRareDagView d) σ r.prems prems.toList ∧
      (∀ g ∈ r.guards, Rare.guardEval (Rare.toRareDagView d) σ g = true) ∧
      ∀ (M : Model d.sig) (env : VarEnv M.R M.U M.D),
        Rare.PatDenotes (toTheoryModel M) (σ.toSemInst d M env) r.concl
          (d.evalDagNode M concl env) ∧
        Rare.PatListDenotes (toTheoryModel M) (σ.toSemInst d M env) r.prems
          (prems.toList.map fun c => d.evalDagNode M c env) ∧
        (∀ g ∈ r.guards, Rare.SemGuardHolds (toTheoryModel M) (σ.toSemInst d M env) g) := by
  rcases Rare.rareVmExecStep_sound hmatch with ⟨r', σ, hdec', hwfR, hcm, hpm, hgm⟩
  have hrEq : r' = r := Option.some.inj (hdec'.symm.trans hdec)
  subst r'
  simp only [Rare.Rule.theoryWf, Bool.and_eq_true] at htwf
  refine ⟨σ, hwfR, hcm, hpm, hgm, fun M env => ?_⟩
  exact ⟨Rare.patMatch_patDenotes hwf M env r.concl concl hconclLt htwf.1 hcm,
    Rare.patListMatch_patListDenotes hwf M env r.prems prems.toList hpremsLt htwf.2 hpm,
    fun g hg => Rare.guardEval_imp_semGuardHolds hwf M (hgm g hg)⟩

/-- Ruling 4 `match_sound` over a raw single-rule bytecode word stream (`<= std3`): whenever
`RareMatchesWords ruleWords d concl prems hints` holds and `ruleWords` decodes to `r`, yields a
substitution `σ` witnessing both syntactic matching and denotational `PatDenotes` agreement. -/
theorem rareMatchesWords_sound {ruleWords : List UInt32} {d : Dag.DagView} (hwf : d.Wf)
    {concl : Nat} {prems hints : Array Nat} {inss : List Rare.Instr} {r : Rare.Rule}
    (hmatch : RareMatchesWords ruleWords d concl prems hints)
    (hdw : Rare.decodeInstrsWords ruleWords = some inss)
    (hdr : Rare.decompileRuleInstrs inss = some r)
    (htwf : r.theoryWf = true)
    (hconclLt : concl < d.nNodes)
    (hpremsLt : ∀ c ∈ prems.toList, c < d.nNodes) :
    ∃ σ : Rare.Subst,
      r.wf = true ∧
      Rare.PatMatch (Rare.toRareDagView d) σ r.concl concl ∧
      Rare.PatListMatch (Rare.toRareDagView d) σ r.prems prems.toList ∧
      (∀ g ∈ r.guards, Rare.guardEval (Rare.toRareDagView d) σ g = true) ∧
      ∀ (M : Model d.sig) (env : VarEnv M.R M.U M.D),
        Rare.PatDenotes (toTheoryModel M) (σ.toSemInst d M env) r.concl
          (d.evalDagNode M concl env) ∧
        Rare.PatListDenotes (toTheoryModel M) (σ.toSemInst d M env) r.prems
          (prems.toList.map fun c => d.evalDagNode M c env) ∧
        (∀ g ∈ r.guards, Rare.SemGuardHolds (toTheoryModel M) (σ.toSemInst d M env) g) := by
  unfold RareMatchesWords rareMatchesWordsB at hmatch
  cases henc : encodeSingleRuleRom ruleWords prems.size hints.size with
  | none => simp [henc] at hmatch
  | some rom =>
    simp only [henc] at hmatch
    have hlu := encodeSingleRuleRom_lookup henc
    rcases Rare.rareVmExecStep_sound hmatch with ⟨r', σ, hdec', hwfR, hcm, hpm, hgm⟩
    have hrEq : r' = r := by
      unfold Rare.decodeRomRule at hdec'
      simp only [hlu, hdw, hdr] at hdec'
      split at hdec'
      · exact (Option.some.inj hdec').symm
      · cases hdec'
    subst hrEq
    exact rareMatches_sound hwf hmatch hdec' htwf hconclLt hpremsLt

/-- Semantic truth transfer for `RareMatchesWords` given `r.Sound` (`<= std3`). -/
theorem rareMatchesWords_holds {ruleWords : List UInt32} {d : Dag.DagView} (hwf : d.Wf)
    (M : Model d.sig) (env : VarEnv M.R M.U M.D)
    {concl : Nat} {prems hints : Array Nat} {inss : List Rare.Instr} {r : Rare.Rule}
    (hmatch : RareMatchesWords ruleWords d concl prems hints)
    (hdw : Rare.decodeInstrsWords ruleWords = some inss)
    (hdr : Rare.decompileRuleInstrs inss = some r)
    (htwf : r.theoryWf = true) (hsound : r.Sound)
    (hconclLt : concl < d.nNodes)
    (hpremsLt : ∀ c ∈ prems.toList, c < d.nNodes)
    (hpremsHold : ∀ c ∈ prems.toList, d.holdsNode M c env) :
    d.holdsNode M concl env := by
  rcases rareMatchesWords_sound hwf hmatch hdw hdr htwf hconclLt hpremsLt with
    ⟨σ, _, hcm, hpm, hgm, _⟩
  exact Rare.rule_sound_dag hwf M env htwf hsound hconclLt hpremsLt hcm hpm hgm hpremsHold

/-! ## 5. `Rules.Proof` ↔ `Dag.DagView` Equivalence Bridge (`<= std3`) -/

private theorem stripCertSteps_wellFramed {c : Cert} (hc : c.WellFramed) :
    (stripCertSteps c).WellFramed := by
  unfold Cert.WellFramed Cert.wellFramedB at hc ⊢
  simp only [stripCertSteps, CertHeader.headerValid] at hc ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hc ⊢
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, _⟩, _⟩, h15⟩, h16⟩, _⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, rfl⟩, rfl⟩, h15⟩, h16⟩, rfl⟩

private theorem dagView_wf_of_dagWfTables {p : Prob} {c : Cert}
    (hdag : Rules.DagWfTables p c) :
    (Dag.DagView.mk p (stripCertSteps c)).Wf := by
  rcases hdag with ⟨allSorts, allSyms, allNodes, hpw, hcw, pSorts, pSyms, pNodes,
    hvp, hs, hy, hn⟩
  rw [Dag.DagView.wf_iff_validateTables]
  have hcw' : (stripCertSteps c).wellFramedB = true := stripCertSteps_wellFramed hcw
  refine ⟨allSorts, allSyms, allNodes, ?_, rfl⟩
  unfold Dag.DagView.validateTables?
  dsimp only [stripCertSteps]
  simp only [stripCertSteps] at hcw'
  simp [hcw', hvp, hs, hy, hn]

private theorem rulesDagSig_funs_eq_dagViewSig_funs {p : Prob} {c : Cert} (hp : p.Wf) :
    (Rules.dagSig p c).funs = (Dag.DagView.mk p (stripCertSteps c)).sig.funs := by
  have htake := Rules.dagSig_funs_take (c := c) hp
  have hlen : p.sig.funs.length = p.syms.size := by simp [Prob.sig]
  have hsplit : (Rules.dagSig p c).funs =
      (Rules.dagSig p c).funs.take p.sig.funs.length ++
      (Rules.dagSig p c).funs.drop p.sig.funs.length :=
    (List.take_append_drop p.sig.funs.length (Rules.dagSig p c).funs).symm
  rw [hsplit, htake]
  have hdrop : (Rules.dagSig p c).funs.drop p.sig.funs.length =
      c.symsX.toList.map (Dag.DagView.mk p (stripCertSteps c)).certSymFunSig := by
    unfold Rules.dagSig
    dsimp only
    rw [List.drop_append]
    have hlenMap :
        (p.syms.toList.map (Rules.symFunSigWith (Rules.dagResolvedSorts p c) p.pool)).length =
          p.sig.funs.length := by
      simp [hlen]
    rw [← hlenMap, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append]
    rfl
  rw [hdrop]
  rfl

private theorem castModelFuns_symApply {sig1 sig2 : Sig} (hFuns : sig1.funs = sig2.funs)
    (M : Model sig1) {k : Nat} (hk1 : k < sig1.funs.length) (hk2 : k < sig2.funs.length)
    (vals : List (DynVal M.R M.U M.D)) :
    (castDynArgs? (sig1.funs.get ⟨k, hk1⟩).args vals).bind
      (fun a => some (⟨(sig1.funs.get ⟨k, hk1⟩).ret, M.symApply ⟨k, hk1⟩ a⟩ :
        DynVal M.R M.U M.D)) =
    (castDynArgs? (sig2.funs.get ⟨k, hk2⟩).args vals).bind
      (fun a => some (⟨(sig2.funs.get ⟨k, hk2⟩).ret,
        (castModelFuns hFuns M).symApply ⟨k, hk2⟩ a⟩ : DynVal M.R M.U M.D)) := by
  cases sig1 with
  | mk u1 d1 f1 =>
    cases sig2 with
    | mk u2 d2 f2 =>
      dsimp only at hFuns hk1 hk2
      subst hFuns
      rfl

private theorem rules_dagNodeAt?_eq (p : Prob) (c : Cert) (i : Nat) :
    let d : Dag.DagView := ⟨p, stripCertSteps c⟩
    Rules.dagNodeAt? p c i =
      (d.nodeRec? i).map fun r => (r, d.poolForNode i, d.litsForNode i) := by
  dsimp only
  unfold Rules.dagNodeAt? Dag.DagView.nodeRec? Dag.DagView.poolForNode Dag.DagView.litsForNode
  dsimp only [stripCertSteps]
  by_cases h1 : i < p.nodes.size
  · simp [h1]
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    by_cases h2 : i - p.nodes.size < c.nodesX.size
    · simp [h2]
    · simp [h2]

private theorem rules_dagNodeRec?_eq (p : Prob) (c : Cert) (i : Nat) :
    Rules.dagNodeRec? p c i = (Dag.DagView.mk p (stripCertSteps c)).nodeRec? i := by
  unfold Rules.dagNodeRec?
  rw [rules_dagNodeAt?_eq]
  cases (Dag.DagView.mk p (stripCertSteps c)).nodeRec? i <;> rfl

private theorem rules_dagNodeSort_eq (p : Prob) (c : Cert) (i : Nat) :
    Rules.dagNodeSort p c i = (Dag.DagView.mk p (stripCertSteps c)).nodeSort i := by
  unfold Rules.dagNodeSort Dag.DagView.nodeSort
  rw [rules_dagNodeRec?_eq]
  rfl

private theorem rules_dagSymAt?_eq (p : Prob) (c : Cert) (k : Nat) :
    let d : Dag.DagView := ⟨p, stripCertSteps c⟩
    Rules.dagSymAt? p c k = (d.symRec? k).map fun s => (s, d.poolForSym k) := by
  dsimp only
  unfold Rules.dagSymAt? Dag.DagView.symRec? Dag.DagView.poolForSym
  dsimp only [stripCertSteps]
  by_cases h1 : k < p.syms.size
  · simp [h1]
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    by_cases h2 : k - p.syms.size < c.symsX.size
    · simp [h2]
    · simp [h2]

private theorem rules_dagNatLitAt?_eq (p : Prob) (c : Cert) (tid : Nat) :
    Rules.dagNatLitAt? p c tid = (Dag.DagView.mk p (stripCertSteps c)).natLitAt? tid := by
  unfold Rules.dagNatLitAt? Dag.DagView.natLitAt?
  rw [rules_dagNodeAt?_eq]
  cases (Dag.DagView.mk p (stripCertSteps c)).nodeRec? tid <;> rfl

private theorem rules_dagVarBinderAt?_eq (p : Prob) (c : Cert) (tid : Nat) :
    Rules.dagVarBinderAt? p c tid = (Dag.DagView.mk p (stripCertSteps c)).varBinderAt? tid := by
  unfold Rules.dagVarBinderAt? Dag.DagView.varBinderAt?
  rw [rules_dagNodeRec?_eq]
  cases hr : (Dag.DagView.mk p (stripCertSteps c)).nodeRec? tid with
  | none => rfl
  | some r =>
    simp only [bind, Option.bind]
    split
    · rfl
    · rw [rules_dagSymAt?_eq]
      cases (Dag.DagView.mk p (stripCertSteps c)).symRec? r.a0.toNat <;> rfl

private theorem rules_dagResolveBinderVars?_eq (p : Prob) (c : Cert) :
    ∀ vs : List Nat,
      Rules.dagResolveBinderVars? p c vs =
        (Dag.DagView.mk p (stripCertSteps c)).resolveBinderVars? vs
  | [] => rfl
  | v :: vs => by
    simp only [Rules.dagResolveBinderVars?, Dag.DagView.resolveBinderVars?, bind, Option.bind,
      rules_dagVarBinderAt?_eq, rules_dagResolveBinderVars?_eq p c vs]

private theorem rules_evalDagPureOp?_eq {p : Prob} {c : Cert}
    {hFuns : (Rules.dagSig p c).funs = (Dag.DagView.mk p (stripCertSteps c)).sig.funs}
    (M : Model (Rules.dagSig p c)) (op : NodeOp) (declSort : SmtSort)
    (children : List Nat) (vals : List (DynVal M.R M.U M.D)) :
    Rules.evalDagPureOp? p c M op declSort children vals =
      Dag.evalDagPureOp? (Dag.DagView.mk p (stripCertSteps c)) (castModelFuns hFuns M)
        op declSort children vals := by
  have hnat : ∀ tid,
      Rules.dagNatLitAt? p c tid = (Dag.DagView.mk p (stripCertSteps c)).natLitAt? tid :=
    rules_dagNatLitAt?_eq p c
  cases op <;> try rfl
  · unfold Rules.evalDagPureOp? Dag.evalDagPureOp?
    rcases children with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨cX, _ | _⟩⟩⟩ <;>
      rcases vals with _ | ⟨v0, _ | ⟨v1, _ | ⟨⟨s2, x2⟩, _ | _⟩⟩⟩ <;>
      first | rfl | (cases s2 <;> first | rfl | (dsimp only; rw [hnat cHi, hnat cLo]; rfl))
  all_goals
    (unfold Rules.evalDagPureOp? Dag.evalDagPureOp?
     rcases children with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
       rcases vals with _ | ⟨v0, _ | ⟨⟨s1, x1⟩, _ | _⟩⟩ <;>
       first | rfl | (cases s1 <;> first | rfl | (dsimp only; rw [hnat cK]; rfl)))

private theorem rulesDagEvalNode_eq_dagViewEvalNode {p : Prob} {c : Cert}
    (hFuns : (Rules.dagSig p c).funs = (Dag.DagView.mk p (stripCertSteps c)).sig.funs)
    (M : Model (Rules.dagSig p c)) :
    ∀ (i : Nat) (env : VarEnv M.R M.U M.D),
      Rules.dagEvalNode p c M i env =
        (Dag.DagView.mk p (stripCertSteps c)).evalDagNode (castModelFuns hFuns M) i env := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro env
    rw [Rules.dagEvalNode_eq p c M i env,
        Dag.DagView.evalDagNode_eq ⟨p, stripCertSteps c⟩ (castModelFuns hFuns M) i env]
    unfold Rules.evalDagNodeStep Dag.evalDagStep
    have hsort : Rules.dagNodeSort p c i = (Dag.DagView.mk p (stripCertSteps c)).nodeSort i :=
      rules_dagNodeSort_eq p c i
    have hopt :
        Rules.evalDagNodeOpt p c M i (fun y _ env' => Rules.dagEvalNode p c M y env') env =
        Dag.evalDagStep? ⟨p, stripCertSteps c⟩ (castModelFuns hFuns M) i
          (fun y _ env' =>
            (Dag.DagView.mk p (stripCertSteps c)).evalDagNode (castModelFuns hFuns M) y env')
          env := by
      unfold Rules.evalDagNodeOpt Dag.evalDagStep?
      rw [rules_dagNodeAt?_eq]
      cases hr : (Dag.DagView.mk p (stripCertSteps c)).nodeRec? i with
      | none => rfl
      | some r =>
        simp only [Option.map_some, bind, Option.bind]
        cases hop : NodeOp.ofUInt16? r.op with
        | none => rfl
        | some op =>
          dsimp only
          cases har : r.ar with
          | symRef =>
            dsimp only
            cases hbad : (op != .symRef || r.a1 != 0) with
            | true => rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hSym : r.a0.toNat < Rules.dagTotalSyms p c
              · have hSymD : r.a0.toNat < (Dag.DagView.mk p (stripCertSteps c)).nSyms := hSym
                simp only [hSym, hSymD, ↓reduceDIte]
                rw [rules_dagSymAt?_eq]
                cases hsr : (Dag.DagView.mk p (stripCertSteps c)).symRec? r.a0.toNat with
                | none => rfl
                | some sym =>
                  simp only [Option.map_some]
                  cases harity : (sym.arity != 0) with
                  | true => rfl
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hvar : (sym.kind == .varSym) with
                    | true =>
                      simp only [↓reduceIte]
                      change some (⟨Rules.dagNodeSort p c i,
                          (env r.a0.toNat (Rules.dagNodeSort p c i)).getD
                            (M.defaultVal (Rules.dagNodeSort p c i))⟩ : DynVal M.R M.U M.D) =
                        some ⟨(Dag.DagView.mk p (stripCertSteps c)).nodeSort i,
                          (env r.a0.toNat ((Dag.DagView.mk p (stripCertSteps c)).nodeSort i)).getD
                            (M.defaultVal ((Dag.DagView.mk p (stripCertSteps c)).nodeSort i))⟩
                      rw [hsort]
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      cases hfun : (sym.kind == .funSym) with
                      | true =>
                        simp only [↓reduceIte]
                        have hk1 : r.a0.toNat < (Rules.dagSig p c).funs.length := by
                          simp [Rules.dagSig, Rules.dagTotalSyms] at hSym ⊢; exact hSym
                        have hk2 : r.a0.toNat <
                            (Dag.DagView.mk p (stripCertSteps c)).sig.funs.length := by
                          rw [(Dag.DagView.mk p (stripCertSteps c)).sig_funs_length]; exact hSymD
                        exact castModelFuns_symApply hFuns M hk1 hk2 []
                      | false => rfl
              · have hSymD : ¬ r.a0.toNat < (Dag.DagView.mk p (stripCertSteps c)).nSyms := hSym
                simp only [hSym, hSymD, ↓reduceDIte]
                rfl
          | symApp =>
            dsimp only
            cases hbad :
                (op != .symApp || decide (r.a1.toNat < 2) ||
                  decide (r.a0.toNat + r.a1.toNat >
                    ((Dag.DagView.mk p (stripCertSteps c)).poolForNode i).size)) with
            | true => rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hOff :
                  r.a0.toNat < ((Dag.DagView.mk p (stripCertSteps c)).poolForNode i).size
              · simp only [hOff, ↓reduceDIte]
                by_cases hSym :
                    (((Dag.DagView.mk p (stripCertSteps c)).poolForNode i)[r.a0.toNat]).toNat <
                      Rules.dagTotalSyms p c
                · have hSymD :
                      (((Dag.DagView.mk p (stripCertSteps c)).poolForNode i)[r.a0.toNat]).toNat <
                        (Dag.DagView.mk p (stripCertSteps c)).nSyms := hSym
                  simp only [hSym, hSymD, ↓reduceDIte]
                  cases hba : extractBoundedPoolChildren?
                      ((Dag.DagView.mk p (stripCertSteps c)).poolForNode i) i
                      (r.a0.toNat + 1) (r.a1.toNat - 1) with
                  | none => rfl
                  | some bArgs =>
                    dsimp only
                    have hvals :
                        (bArgs.map fun x => Rules.dagEvalNode p c M x.val env) =
                        (bArgs.map fun x =>
                          (Dag.DagView.mk p (stripCertSteps c)).evalDagNode
                            (castModelFuns hFuns M) x.val env) := by
                      apply List.map_congr_left
                      intro ⟨ch, hc⟩ _
                      exact ih ch hc env
                    rw [hvals]
                    have hk1 :
                        (((Dag.DagView.mk p (stripCertSteps c)).poolForNode i)[r.a0.toNat]).toNat <
                          (Rules.dagSig p c).funs.length := by
                      simp [Rules.dagSig, Rules.dagTotalSyms] at hSym ⊢; exact hSym
                    have hk2 :
                        (((Dag.DagView.mk p (stripCertSteps c)).poolForNode i)[r.a0.toNat]).toNat <
                          (Dag.DagView.mk p (stripCertSteps c)).sig.funs.length := by
                      rw [(Dag.DagView.mk p (stripCertSteps c)).sig_funs_length]; exact hSymD
                    exact castModelFuns_symApply hFuns M hk1 hk2
                      (bArgs.map fun x =>
                        (Dag.DagView.mk p (stripCertSteps c)).evalDagNode
                          (castModelFuns hFuns M) x.val env)
                · have hSymD :
                      ¬ (((Dag.DagView.mk p (stripCertSteps c)).poolForNode i)[r.a0.toNat]).toNat <
                          (Dag.DagView.mk p (stripCertSteps c)).nSyms := hSym
                  simp only [hSym, hSymD, ↓reduceDIte]
                  rfl
              · simp only [hOff, ↓reduceDIte]
                rfl
          | literal =>
            dsimp only
            cases extractLitLimbs? ((Dag.DagView.mk p (stripCertSteps c)).litsForNode i)
                r.a0.toNat r.a1.toNat with
            | none => rfl
            | some limbs =>
              dsimp only
              cases op <;> try rfl
              dsimp only
              rw [hsort]
              rfl
          | inline0 =>
            dsimp only
            rw [hsort]
            exact rules_evalDagPureOp?_eq (hFuns := hFuns) M op
              ((Dag.DagView.mk p (stripCertSteps c)).nodeSort i) [] []
          | inline1 =>
            dsimp only
            by_cases hc0 : r.a0.toNat < i
            · simp only [hc0, ↓reduceDIte]
              rw [hsort, ih r.a0.toNat hc0 env]
              exact rules_evalDagPureOp?_eq (hFuns := hFuns) M op
                ((Dag.DagView.mk p (stripCertSteps c)).nodeSort i) [r.a0.toNat]
                [(Dag.DagView.mk p (stripCertSteps c)).evalDagNode
                  (castModelFuns hFuns M) r.a0.toNat env]
            · simp only [hc0, ↓reduceDIte]
              rfl
          | inline2 =>
            dsimp only
            by_cases hc0 : r.a0.toNat < i
            · by_cases hc1 : r.a1.toNat < i
              · simp only [hc0, hc1, ↓reduceDIte]
                rw [hsort, ih r.a0.toNat hc0 env, ih r.a1.toNat hc1 env]
                exact rules_evalDagPureOp?_eq (hFuns := hFuns) M op
                  ((Dag.DagView.mk p (stripCertSteps c)).nodeSort i) [r.a0.toNat, r.a1.toNat]
                  [(Dag.DagView.mk p (stripCertSteps c)).evalDagNode
                    (castModelFuns hFuns M) r.a0.toNat env,
                   (Dag.DagView.mk p (stripCertSteps c)).evalDagNode
                    (castModelFuns hFuns M) r.a1.toNat env]
              · simp only [hc0, hc1, ↓reduceDIte]
                rfl
            · simp only [hc0, ↓reduceDIte]
              rfl
          | pooled =>
            dsimp only
            cases hbc : extractBoundedPoolChildren?
                ((Dag.DagView.mk p (stripCertSteps c)).poolForNode i) i r.a0.toNat r.a1.toNat with
            | none => rfl
            | some bChildren =>
              dsimp only
              cases hfa : (op == .forallOp) with
              | true =>
                simp only [↓reduceIte]
                cases hsp : splitBoundedInitLast? bChildren with
                | none => rfl
                | some pr =>
                  rcases pr with ⟨bVars, bBody⟩
                  simp only [rules_dagResolveBinderVars?_eq]
                  cases (Dag.DagView.mk p (stripCertSteps c)).resolveBinderVars?
                      (bVars.map Subtype.val) with
                  | none => rfl
                  | some vars =>
                    dsimp only
                    have hfn :
                        (fun env' => dynHolds (Rules.dagEvalNode p c M bBody.1 env')) =
                        (fun env' => dynHolds
                          ((Dag.DagView.mk p (stripCertSteps c)).evalDagNode
                            (castModelFuns hFuns M) bBody.1 env')) := by
                      funext env'
                      exact congrArg dynHolds (ih bBody.1 bBody.2 env')
                    rw [hfn]
                    rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hex : (op == .existsOp) with
                | true =>
                  simp only [↓reduceIte]
                  cases hsp : splitBoundedInitLast? bChildren with
                  | none => rfl
                  | some pr =>
                    rcases pr with ⟨bVars, bBody⟩
                    simp only [rules_dagResolveBinderVars?_eq]
                    cases (Dag.DagView.mk p (stripCertSteps c)).resolveBinderVars?
                        (bVars.map Subtype.val) with
                    | none => rfl
                    | some vars =>
                      dsimp only
                      have hfn :
                          (fun env' => dynHolds (Rules.dagEvalNode p c M bBody.1 env')) =
                          (fun env' => dynHolds
                            ((Dag.DagView.mk p (stripCertSteps c)).evalDagNode
                              (castModelFuns hFuns M) bBody.1 env')) := by
                        funext env'
                        exact congrArg dynHolds (ih bBody.1 bBody.2 env')
                      rw [hfn]
                      rfl
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hvals :
                      (bChildren.map fun x => Rules.dagEvalNode p c M x.val env) =
                      (bChildren.map fun x =>
                        (Dag.DagView.mk p (stripCertSteps c)).evalDagNode
                          (castModelFuns hFuns M) x.val env) := by
                    apply List.map_congr_left
                    intro ⟨ch, hc⟩ _
                    exact ih ch hc env
                  rw [hsort, hvals]
                  exact rules_evalDagPureOp?_eq (hFuns := hFuns) M op
                    ((Dag.DagView.mk p (stripCertSteps c)).nodeSort i)
                    (bChildren.map Subtype.val)
                    (bChildren.map fun x =>
                      (Dag.DagView.mk p (stripCertSteps c)).evalDagNode
                        (castModelFuns hFuns M) x.val env)
    rw [hopt]
    cases Dag.evalDagStep? ⟨p, stripCertSteps c⟩ (castModelFuns hFuns M) i
        (fun y _ env' =>
          (Dag.DagView.mk p (stripCertSteps c)).evalDagNode (castModelFuns hFuns M) y env')
        env with
    | some dv => rfl
    | none =>
      simp only [Option.getD_none]
      change (⟨Rules.dagNodeSort p c i, M.defaultVal (Rules.dagNodeSort p c i)⟩ :
          DynVal M.R M.U M.D) =
        ⟨(Dag.DagView.mk p (stripCertSteps c)).nodeSort i,
          M.defaultVal ((Dag.DagView.mk p (stripCertSteps c)).nodeSort i)⟩
      rw [hsort]

private theorem rulesDagHolds_iff_dagViewHoldsNode {p : Prob} {c : Cert}
    (hFuns : (Rules.dagSig p c).funs = (Dag.DagView.mk p (stripCertSteps c)).sig.funs)
    (M : Model (Rules.dagSig p c)) (tid : TermId) :
    Rules.dagHolds p c M tid ↔
      (Dag.DagView.mk p (stripCertSteps c)).holdsNode (castModelFuns hFuns M)
        tid.toNat VarEnv.empty := by
  unfold Rules.dagHolds Rules.dagEvalTerm Dag.DagView.holdsNode
  rw [rulesDagEvalNode_eq_dagViewEvalNode hFuns M tid.toNat VarEnv.empty]
  rfl

private theorem toRareDagView_stripCertSteps (p : Prob) (c : Cert) :
    Rare.toRareDagView (Dag.DagView.mk p (stripCertSteps c)) =
      Rare.toRareDagView (Dag.DagView.mk p c) := rfl

/-! ## 6. End-to-End `Ref.Vm` Refinement & `Prob.Unsat` Soundness Theorems (`<= std3`) -/

/-- `checkRareStep rom` refines the L2/L3 `StepRulePred` `rareStepRulePred rom` (`<= std3`). -/
theorem checkRareStep_refines (rom : ByteArray) :
    Rules.ExtraRuleRefines (checkRareStep rom) (rareStepRulePred rom) := by
  intro vd step premTerms _ hchk
  unfold checkRareStep at hchk
  by_cases hbounds :
      (decide (step.header.concl.toNat < (vdToDagView vd).nNodes) &&
        premTerms.all (fun t => decide (t.toNat < (vdToDagView vd).nNodes))) = true
  · simp only [hbounds, ↓reduceIte] at hchk
    cases hargs : rareStepArgs? step with
    | none => simp [hargs] at hchk
    | some pair =>
      rcases pair with ⟨ruleId, hints⟩
      simp only [hargs] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbounds
      exact ⟨hbounds.1, hbounds.2, ruleId, hints, hargs, hchk⟩
  · simp [hbounds] at hchk

/-- Semantic soundness of `rareStepRulePred rom` under `Rare.SemRomSound rom` (`<= std3`). -/
theorem rareStepRulePred_sound {rom : ByteArray} (hrom : Rare.SemRomSound rom) :
    Rules.StepRuleSound (rareStepRulePred rom) := by
  intro p c step premTerms hdag hpred M hpremsHold
  rcases hpred with ⟨hconclLt, hpremsLt, ruleId, hints, _, hmatch⟩
  rcases hdag with ⟨allSorts, allSyms, allNodes, hdt⟩
  have hpWf : p.Wf := Rules.dagTablesWf_probWf hdt
  have hwfD : (Dag.DagView.mk p (stripCertSteps c)).Wf :=
    dagView_wf_of_dagWfTables ⟨allSorts, allSyms, allNodes, hdt⟩
  have hFuns : (Rules.dagSig p c).funs = (Dag.DagView.mk p (stripCertSteps c)).sig.funs :=
    rulesDagSig_funs_eq_dagViewSig_funs hpWf
  let d : Dag.DagView := ⟨p, stripCertSteps c⟩
  let M' : Model d.sig := castModelFuns hFuns M
  have hmatch' : Rare.rareVmExecStep (Rare.toRareDagView d) rom ruleId
      step.header.concl.toNat (premTerms.map UInt32.toNat).toArray hints = true := by
    simpa [d, RareMatches, toRareDagView_stripCertSteps] using hmatch
  have hconclLt' : step.header.concl.toNat < d.nNodes := hconclLt
  have hpremsLt' : ∀ nid ∈ ((premTerms.map UInt32.toNat).toArray).toList, nid < d.nNodes := by
    intro nid hnid
    simp only [List.mem_map] at hnid
    rcases hnid with ⟨t, ht, rfl⟩
    exact hpremsLt t ht
  have hpremsHold' : ∀ nid ∈ ((premTerms.map UInt32.toNat).toArray).toList,
      d.holdsNode M' nid VarEnv.empty := by
    intro nid hnid
    simp only [List.mem_map] at hnid
    rcases hnid with ⟨t, ht, rfl⟩
    exact (rulesDagHolds_iff_dagViewHoldsNode hFuns M t).mp (hpremsHold t ht)
  have hconclHold' : d.holdsNode M' step.header.concl.toNat VarEnv.empty :=
    Rare.rareVmExecStep_rom_dag_sound hwfD M' hrom hconclLt' hpremsLt' hmatch'
      VarEnv.empty hpremsHold'
  exact (rulesDagHolds_iff_dagViewHoldsNode hFuns M step.header.concl).mpr hconclHold'

/-- Combining two refining extra-rule checkers refines their combined `StepRulePred` (`<= std3`). -/
theorem combineExtraRuleChecker_refines {c1 c2 : ExtraRuleChecker} {R1 R2 : Rules.StepRulePred}
    (h1 : Rules.ExtraRuleRefines c1 R1) (h2 : Rules.ExtraRuleRefines c2 R2) :
    Rules.ExtraRuleRefines (combineExtraRuleChecker c1 c2) (combineStepRulePred R1 R2) := by
  intro vd step premTerms hdag hchk
  unfold combineExtraRuleChecker at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with hL | hR
  · exact Or.inl (h1 vd step premTerms hdag hL)
  · exact Or.inr (h2 vd step premTerms hdag hR)

/-- Disjunction of two sound `StepRulePred`s is sound (`<= std3`). -/
theorem combineStepRulePred_sound {R1 R2 : Rules.StepRulePred}
    (h1 : Rules.StepRuleSound R1) (h2 : Rules.StepRuleSound R2) :
    Rules.StepRuleSound (combineStepRulePred R1 R2) := by
  intro p c step premTerms hdag hpred M hprems
  rcases hpred with hL | hR
  · exact h1 p c step premTerms hdag hL M hprems
  · exact h2 p c step premTerms hdag hR M hprems

/-- Acceptance by `replayWithRare` yields an L3 `ProofOk (rareStepRulePred rom)` derivation. -/
theorem replayWithRare_proofOk {rom : ByteArray} {vd : ValidatedDag}
    (hdag : Rules.DagTablesWf vd.prob vd.cert vd.allSorts vd.allSyms vd.allNodes)
    (hRep : replayWithRare rom vd = true) :
    Rules.ProofOk (rareStepRulePred rom) vd.prob vd.cert :=
  Rules.replayWith_proofOk (checkRareStep_refines rom) hdag hRep

/-- Acceptance by `checkWithRare` yields an L3 `ProofOk (rareStepRulePred rom)` derivation. -/
theorem checkWithRare_proofOk {rom : ByteArray} {p : Prob} {c : Cert}
    (hChk : checkWithRare rom p c = true) :
    Rules.ProofOk (rareStepRulePred rom) p c :=
  Rules.refCheckWith_proofOk (checkRareStep_refines rom) hChk

/-- End-to-end soundness of `checkWithRare` (`<= std3`): under `Rare.SemRomSound rom`,
acceptance proves `p.Wf ∧ p.Unsat`. -/
theorem checkWithRare_unsat {rom : ByteArray} (hrom : Rare.SemRomSound rom)
    {p : Prob} {c : Cert} (hChk : checkWithRare rom p c = true) :
    p.Wf ∧ p.Unsat :=
  Rules.refCheckWith_unsat (checkRareStep_refines rom) (rareStepRulePred_sound hrom) hChk

/-- End-to-end soundness of `checkWithRareAnd` composing `extra` with RARE VM (`<= std3`). -/
theorem checkWithRareAnd_unsat {extra : ExtraRuleChecker} {R : Rules.StepRulePred}
    (hRef : Rules.ExtraRuleRefines extra R) (hSound : Rules.StepRuleSound R)
    {rom : ByteArray} (hrom : Rare.SemRomSound rom)
    {p : Prob} {c : Cert} (hChk : checkWithRareAnd extra rom p c = true) :
    p.Wf ∧ p.Unsat :=
  Rules.refCheckWith_unsat
    (combineExtraRuleChecker_refines hRef (checkRareStep_refines rom))
    (combineStepRulePred_sound hSound (rareStepRulePred_sound hrom)) hChk

/-- End-to-end byte-level soundness of `checkBytesWithRare` matching Ruling 2 `cpcPost`
(`<= std3`): acceptance on `in0 = PROB ‖ ROM` and `cert` proves `splitIn0 in0 = some (p, rom)`,
`p.Wf`, and `Rare.SemRomSound (ByteArray.mk rom.toArray) → p.Unsat`. -/
theorem checkBytesWithRare_sound {in0 cert : List UInt8}
    (hChk : checkBytesWithRare in0 cert = true) :
    ∃ p rom, splitIn0 in0 = some (p, rom) ∧ p.Wf ∧
      (Rare.SemRomSound (ByteArray.mk rom.toArray) → p.Unsat) := by
  unfold checkBytesWithRare at hChk
  cases hvb : validateBytes in0 cert with
  | none => simp [hvb] at hChk
  | some pr =>
    rcases pr with ⟨vd, rom⟩
    simp only [hvb] at hChk
    rcases Rules.validateBytes_sound hvb with ⟨hsp, _, hdag⟩
    have hOk := replayWithRare_proofOk hdag hChk
    exact ⟨vd.prob, rom, hsp, Rules.ProofOk_probWf hOk,
      fun hrom => Rules.ProofOk_unsat (rareStepRulePred_sound hrom) hOk⟩

/-- End-to-end `ByteArray`-level soundness of `checkByteArraysWithRare` (`<= std3`). -/
theorem checkByteArraysWithRare_sound {in0 cert : ByteArray}
    (hChk : checkByteArraysWithRare in0 cert = true) :
    ∃ p rom, splitIn0 in0.toList = some (p, rom) ∧ p.Wf ∧
      (Rare.SemRomSound (ByteArray.mk rom.toArray) → p.Unsat) :=
  checkBytesWithRare_sound hChk

/-- End-to-end byte-level soundness of `checkBytesWithRareAnd` (`<= std3`). -/
theorem checkBytesWithRareAnd_sound {extra : ExtraRuleChecker} {R : Rules.StepRulePred}
    (hRef : Rules.ExtraRuleRefines extra R) (hSound : Rules.StepRuleSound R)
    {in0 cert : List UInt8} (hChk : checkBytesWithRareAnd extra in0 cert = true) :
    ∃ p rom, splitIn0 in0 = some (p, rom) ∧ p.Wf ∧
      (Rare.SemRomSound (ByteArray.mk rom.toArray) → p.Unsat) := by
  unfold checkBytesWithRareAnd at hChk
  cases hvb : validateBytes in0 cert with
  | none => simp [hvb] at hChk
  | some pr =>
    rcases pr with ⟨vd, rom⟩
    simp only [hvb] at hChk
    rcases Rules.validateBytes_sound hvb with ⟨hsp, _, hdag⟩
    have hOk := Rules.replayWith_proofOk
      (combineExtraRuleChecker_refines hRef (checkRareStep_refines (ByteArray.mk rom.toArray)))
      hdag hChk
    exact ⟨vd.prob, rom, hsp, Rules.ProofOk_probWf hOk,
      fun hrom => Rules.ProofOk_unsat
        (combineStepRulePred_sound hSound (rareStepRulePred_sound hrom)) hOk⟩

/-- End-to-end `ByteArray`-level soundness of `checkByteArraysWithRareAnd` (`<= std3`). -/
theorem checkByteArraysWithRareAnd_sound {extra : ExtraRuleChecker} {R : Rules.StepRulePred}
    (hRef : Rules.ExtraRuleRefines extra R) (hSound : Rules.StepRuleSound R)
    {in0 cert : ByteArray} (hChk : checkByteArraysWithRareAnd extra in0 cert = true) :
    ∃ p rom, splitIn0 in0.toList = some (p, rom) ∧ p.Wf ∧
      (Rare.SemRomSound (ByteArray.mk rom.toArray) → p.Unsat) :=
  checkBytesWithRareAnd_sound hRef hSound hChk

/-- Direct equational soundness of `execRareRewrite` over a validated DAG (`<= std3`): whenever
`execRareRewrite = true` for a sound rewrite rule `rr` at matching sorts, `lhs` and `rhs` denote
equal values in every `Model (Rules.dagSig vd.prob vd.cert)` satisfying the premises. -/
theorem execRareRewrite_sound {vd : ValidatedDag}
    (hdag : Rules.DagTablesWf vd.prob vd.cert vd.allSorts vd.allSyms vd.allNodes)
    {rom : ByteArray} {ruleId : Nat} {lhs rhs : TermId} {prems : List TermId}
    {hints : Array Nat} {rr : Rare.RewriteRule}
    (hdec : Rare.decodeRomRule rom ruleId = some (rr.toRule NodeOp.eq.toUInt16))
    (htwf : rr.theoryWf = true) (hsound : rr.Sound)
    (hsortEq : Rules.dagNodeSort vd.prob vd.cert lhs.toNat =
      Rules.dagNodeSort vd.prob vd.cert rhs.toNat)
    (hexec : execRareRewrite vd rom ruleId lhs rhs prems hints = true)
    (M : Model (Rules.dagSig vd.prob vd.cert))
    (hpremsHold : ∀ t ∈ prems, Rules.dagHolds vd.prob vd.cert M t) :
    Rules.dagEvalTerm vd.prob vd.cert M lhs = Rules.dagEvalTerm vd.prob vd.cert M rhs := by
  unfold execRareRewrite at hexec
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hexec
  rcases hexec with ⟨⟨⟨hlhsLt, hrhsLt⟩, hpremsLt⟩, hvm⟩
  have hpWf : vd.prob.Wf := Rules.dagTablesWf_probWf hdag
  have hwfD : (Dag.DagView.mk vd.prob (stripCertSteps vd.cert)).Wf :=
    dagView_wf_of_dagWfTables ⟨vd.allSorts, vd.allSyms, vd.allNodes, hdag⟩
  have hFuns : (Rules.dagSig vd.prob vd.cert).funs =
      (Dag.DagView.mk vd.prob (stripCertSteps vd.cert)).sig.funs :=
    rulesDagSig_funs_eq_dagViewSig_funs hpWf
  let d : Dag.DagView := ⟨vd.prob, stripCertSteps vd.cert⟩
  let M' : Model d.sig := castModelFuns hFuns M
  have hvm' : Rare.rareVmExec (Rare.toRareDagView d) rom ruleId lhs.toNat rhs.toNat
      (prems.map UInt32.toNat).toArray hints NodeOp.eq.toUInt16 = true := by
    simpa [d, vdToDagView, toRareDagView_stripCertSteps] using hvm
  have hpremsLt' : ∀ nid ∈ ((prems.map UInt32.toNat).toArray).toList, nid < d.nNodes := by
    intro nid hnid
    simp only [List.mem_map] at hnid
    rcases hnid with ⟨t, ht, rfl⟩
    exact hpremsLt t ht
  have hpremsHold' : ∀ nid ∈ ((prems.map UInt32.toNat).toArray).toList,
      d.holdsNode M' nid VarEnv.empty := by
    intro nid hnid
    simp only [List.mem_map] at hnid
    rcases hnid with ⟨t, ht, rfl⟩
    exact (rulesDagHolds_iff_dagViewHoldsNode hFuns M t).mp (hpremsHold t ht)
  have hsortEq' : d.nodeSort lhs.toNat = d.nodeSort rhs.toNat := by
    rw [← rules_dagNodeSort_eq, ← rules_dagNodeSort_eq]
    exact hsortEq
  have heqD := Rare.rareVmExec_dag_sound hwfD M' hdec htwf hsound hlhsLt hrhsLt hpremsLt'
    hvm' VarEnv.empty hpremsHold' hsortEq'
  unfold Rules.dagEvalTerm
  rw [rulesDagEvalNode_eq_dagViewEvalNode hFuns M lhs.toNat VarEnv.empty,
      rulesDagEvalNode_eq_dagViewEvalNode hFuns M rhs.toNat VarEnv.empty]
  exact heqD

end

end LeanQbe.T.Examples.Cpc.Ref

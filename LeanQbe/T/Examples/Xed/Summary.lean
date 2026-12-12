module

public import LeanQbe.T.Examples.Xed.Db.Semantics
public import LeanQbe.T.Examples.Xed.Db.Bridge

/-!
# Intel XED Decoder Semantics (`LeanQbe/T/Examples/Xed/Summary.lean`)

**Assurance Level:** **Assembly** (`metatheory_only` for the full `11,018`-form XED table;
`checkDbWf_sound` / `checkFormsDisjoint_sound` constructively prove `XedDb.Wf` (`≤ std3`), and
`4` concrete shards (`6`/`7`/`3`/`25` forms in `LeanQbeTest/T/XedDbD1KernelTest.lean`) discharge
`XedDb.Wf` in the Lean kernel).

## Plain-English Claim
For any lowered Intel XED database `db : LoweredXedDb`:
1. `decodes_deterministic` (assuming `hWf : XedDb.Wf db`): relational instruction decoding
   `XedDb.Decodes db mode bytes inst` produces a unique `XedDecodedInst`.
2. `decodes_append_tail` (compatibility alias `decodes_prefix_free`): **tail-extension stability**
   — any valid instruction decoding on `bs` remains valid when appending an arbitrary byte tail
   `tail` (`XedDb.Decodes db mode (bs ++ tail) inst`). Combined with `decodes_deterministic` (which
   requires `hWf : XedDb.Wf db`), this yields prefix-freeness; standalone it proves tail-extension
   stability only.
3. `decodeOne_sound` / `decodeOne_complete`: executable decoding `decodeOne? db mode bytes`
   agrees soundly (unconditionally) and completely (assuming `hWf : XedDb.Wf db`) with
   `XedDb.Decodes`.

## Trusted Definitions (TCB)
* `LoweredXedDb`, `XedMode`, `XedDecodedInst` (`LeanQbe.T.Examples.Xed.Db.Types`, `Spec.Ast`).
* `XedDb.Wf`, `checkDbWfStatic`, `XedDb.Decodes`, `decodeOne?`
  (`LeanQbe.T.Examples.Xed.Db.Semantics`, restated inline in `section KeyDefinitions` below via
  kernel-checked equivalences).

## Explicit Non-Claims / Known Gaps
* **`metatheory_only` for the full `11,018`-form XED table (`hWf : XedDb.Wf db`)**:
  `checkFormsDisjoint_sound` and `checkDbWf_sound` constructively prove `XedDb.Wf` (`≤ std3`),
  and `4` concrete shards (`6`/`7`/`3`/`25` forms in `LeanQbeTest/T/XedDbD1KernelTest.lean`:
  `shard1Db_wf`, `shard2Db_wf`, `shard3Db_wf`, `x64SubsetDb_wf`) discharge `XedDb.Wf` in the Lean
  kernel; however, the full `11,018`-form lowered XED DB is currently validated via `checkDbWf`
  in `IO` (`LeanQbeTest/T/XedDbD1Test.lean`) rather than via a single kernel proof, so the full
  table's `decodes_deterministic` and `decodeOne_complete` remain conditional on `hWf`.
* **`25/76` remaining no-op pattern nonterminals (`classifyNt` / `evalZeroWidthUpdates`)**:
  `classifyNt` (`LeanQbe/T/Examples/Xed/Db/DisjointSig.lean`) classifies `76` nonterminal names:
  `DF64` (including `REXW=1` override), `FORCE64`, `IMMUNE66`, `IMMUNE66_LOOP64`, `IMMUNE_REXW`,
  `REFINING66`, `IGNORE66`, `CR_WIDTH`, `EVAPX` (`MASK`/`NF` guards), `EVAPX_SCC`, `SAE`,
  `EVEXR4_ONE`, `BRANCH_HINT`, `CET_NO_TRACK`, `REMOVE_SEGMENT`, `FIX_ROUND_LEN128/512`,
  `AVX512_ROUND`, and `ESIZE_*_BITS` are modeled explicitly in `evalZeroWidthUpdates`, while
  `25` (`OSZ_NONTERM`/`ASZ_NONTERM` spine-handled, `OVERRIDE_SEG0/1` XED-empty, `PREFIX66`, and
  `20` `NELEM_*` EVEX disp8-scaling metadata NTs) remain `.noop`.
* **Pure-Lean lowering (`Db/Lower.lean`), unverified vendor text inputs**: Post-parse lowering from
  parsed XED datafiles into `LoweredXedDb` is pure total Lean (`Db/Lower.lean`: `lowerDb`), NOT
  Python preprocessing; however, the vendored Intel XED build-intermediate files (`all-dec-*`) are
  not SHA-256 verified in CI and `lowerDb` is not formally connected to `XedDb.Wf`.
* **Shared `XedCore` & Subset-to-DB Bridge (`Db/Lower.lean`, `Db/Semantics.lean`)**:
  `LeanQbe.T.XedCore` unifies the core XED types (`FieldEnv`, `XedSpace`, `XedMode`,
  `XedGuardOp`, `BitVal`), bit-stream/prefix-spine/ModRM helpers, and `parseXedBlock` across
  `Amd64/AsmV2/XedSpec` and `Examples/Xed`, and `lowerXedForm` / `lowerXedBlockStrings` +
  `xedDbDecodes_of_coreMatch_long64` formally connect `XedCore.matchFormAt` (`AsmV2`) to
  `XedDb.Decodes`; full `Kraken.X64` operational `XedMatchesKraken` stays arch-scoped in
  `LeanQbe.Claims.X64.AsmV2`.
* Standard Lean kernel axioms (`≤ std3`, checked below via `#guard_msgs in #print axioms`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Summary

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Db
open LeanQbe.T.Examples.Xed.Db.Semantics

public section

section KeyDefinitions

/-- Static database schema and nonterminal acyclicity check (`checkDbWfStatic db`):
every lowered form has `formId > 0`, non-empty `iclass`/`iform`, and `cpl ≤ 3`; every field has
a non-empty name and `bits > 0`; and `decNts` is either empty or topologically stratified. -/
theorem checkDbWfStatic_def (db : LoweredXedDb) :
    checkDbWfStatic db =
      ((db.decForms.toList.all fun f =>
          f.formId > 0 && !f.iclass.isEmpty && !f.iform.isEmpty && f.cpl ≤ 3) &&
       (db.fields.toList.all fun fd => !fd.name.isEmpty && fd.bits > 0) &&
       (db.decNts.isEmpty || checkNtStratified db.decNts (db.decNts.size + 1))) := rfl

/-- Well-formedness invariant `XedDb.Wf db`: `checkDbWfStatic db = true` plus the
`constraint_dict_t` disjointness invariant that at most one form `f ∈ db.decForms.toList` matches
at any prefix `(sp, mp, env₁, off₀)` decoded by `evalSpinePrefix mode bytes`. -/
theorem XedDb.Wf_def (db : LoweredXedDb) :
    XedDb.Wf db ↔
      checkDbWfStatic db = true ∧
      ∀ (mode : XedMode) (bytes : ByteArray)
        (f₁ f₂ : LoweredForm) (sp : XedSpace) (mp off₀ : Nat) (env₁ env₂₁ env₂₂ : FieldEnv)
        (len₁ len₂ : Nat),
        evalSpinePrefix mode bytes = some (sp, mp, env₁, off₀) →
        f₁ ∈ db.decForms.toList →
        f₂ ∈ db.decForms.toList →
        matchFormAt f₁ sp mp env₁ bytes off₀ = some (env₂₁, len₁) →
        matchFormAt f₂ sp mp env₁ bytes off₀ = some (env₂₂, len₂) →
        f₁ = f₂ :=
  ⟨fun h => ⟨h.staticOk, h.formsDisjoint⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Relational XED instruction decoding `XedDb.Decodes db mode bytes inst`:
`evalSpinePrefix` parses prefix/encoding-space state `(sp, mp, env₁, off₀)`, some
`form ∈ db.decForms.toList` matches with `matchFormAt` producing `(env₂, len)` in x86-64 bounds
`1 ≤ len ≤ 15` and `len ≤ bytes.size`, and `inst` packages `(len, formId, iclass, iform, env₂)`
together with `evalFormOperands form env₂`. -/
theorem XedDb.Decodes_iff (db : LoweredXedDb) (mode : XedMode) (bytes : ByteArray)
    (inst : XedDecodedInst) :
    XedDb.Decodes db mode bytes inst ↔
      ∃ (sp : XedSpace) (mp off₀ len : Nat) (env₁ env₂ : FieldEnv) (form : LoweredForm),
        evalSpinePrefix mode bytes = some (sp, mp, env₁, off₀) ∧
        form ∈ db.decForms.toList ∧
        matchFormAt form sp mp env₁ bytes off₀ = some (env₂, len) ∧
        1 ≤ len ∧ len ≤ 15 ∧ len ≤ bytes.size ∧
        inst = { len := len
               , formId := form.formId
               , iclass := form.iclass
               , iform := form.iform
               , env := env₂
               , ops := evalFormOperands form env₂ } := by
  constructor
  · rintro ⟨hsp, hf, hm, h1, h15, hsz⟩
    exact ⟨_, _, _, _, _, _, _, hsp, hf, hm, h1, h15, hsz, rfl⟩
  · rintro ⟨sp, mp, off₀, len, env₁, env₂, form, hsp, hf, hm, h1, h15, hsz, rfl⟩
    exact XedDb.Decodes.mk hsp hf hm h1 h15 hsz

/-- Executable reference decoder `decodeOne?`: runs `evalSpinePrefix` and returns the first
matching `LoweredForm` via `findMatchingForm`. -/
theorem decodeOne?_def (db : LoweredXedDb) (mode : XedMode) (bytes : ByteArray) :
    decodeOne? db mode bytes =
      match evalSpinePrefix mode bytes with
      | none => none
      | some (sp, mp, env₁, off₀) =>
        findMatchingForm sp mp env₁ bytes off₀ db.decForms.toList := rfl

end KeyDefinitions

/-- Relational XED decoding is deterministic for any well-formed `db` (`hWf : XedDb.Wf db`,
whose disjointness & static checks are restated in `XedDb.Wf_def` above). -/
theorem decodes_deterministic {db : LoweredXedDb} (hWf : XedDb.Wf db) {mode : XedMode}
    {bytes : ByteArray} {inst₁ inst₂ : XedDecodedInst}
    (h₁ : XedDb.Decodes db mode bytes inst₁) (h₂ : XedDb.Decodes db mode bytes inst₂) :
    inst₁ = inst₂ :=
  LeanQbe.T.Examples.Xed.Db.Semantics.decodes_deterministic hWf h₁ h₂

/-- Tail-extension stability: appending trailing bytes `tail` preserves `XedDb.Decodes`
(combined with `decodes_deterministic` under `hWf : XedDb.Wf db`, this makes decoding
prefix-free; standalone it asserts tail-extension stability only). -/
theorem decodes_append_tail {db : LoweredXedDb} {mode : XedMode} {bs tail : ByteArray}
    {inst : XedDecodedInst} (h : XedDb.Decodes db mode bs inst) :
    XedDb.Decodes db mode (bs ++ tail) inst :=
  LeanQbe.T.Examples.Xed.Db.Semantics.decodes_append_tail h

/-- Compatibility alias for `decodes_append_tail` (tail-extension stability; prefix-freeness
additionally requires `decodes_deterministic` under `hWf : XedDb.Wf db`). -/
theorem decodes_prefix_free {db : LoweredXedDb} {mode : XedMode} {bs tail : ByteArray}
    {inst : XedDecodedInst} (h : XedDb.Decodes db mode bs inst) :
    XedDb.Decodes db mode (bs ++ tail) inst :=
  decodes_append_tail h

/-- Executable `decodeOne?` soundness with respect to relational `XedDb.Decodes`
(`XedDb.Decodes_iff`, `decodeOne?_def`). -/
theorem decodeOne_sound {db : LoweredXedDb} {mode : XedMode} {bytes : ByteArray}
    {inst : XedDecodedInst} (h : decodeOne? db mode bytes = some inst) :
    XedDb.Decodes db mode bytes inst :=
  LeanQbe.T.Examples.Xed.Db.Semantics.decodeOne?_sound h

/-- Executable `decodeOne?` completeness for any well-formed `db` (`hWf : XedDb.Wf db`). -/
theorem decodeOne_complete {db : LoweredXedDb} (hWf : XedDb.Wf db) {mode : XedMode}
    {bytes : ByteArray} {inst : XedDecodedInst} (h : XedDb.Decodes db mode bytes inst) :
    decodeOne? db mode bytes = some inst :=
  LeanQbe.T.Examples.Xed.Db.Semantics.decodeOne?_complete hWf h

end

/-- Mode encoding sanity check (`long64` mode matches XED `MODE = 2`). -/
example : XedMode.long64.toNat = 2 := rfl

/-- info:
'LeanQbe.T.Examples.Xed.Summary.decodes_deterministic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Xed.Summary.decodes_deterministic

/-- info:
'LeanQbe.T.Examples.Xed.Summary.decodes_append_tail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Xed.Summary.decodes_append_tail

/-- info:
'LeanQbe.T.Examples.Xed.Summary.decodes_prefix_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Xed.Summary.decodes_prefix_free

/-- info:
'LeanQbe.T.Examples.Xed.Summary.decodeOne_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Xed.Summary.decodeOne_sound

/-- info:
'LeanQbe.T.Examples.Xed.Summary.decodeOne_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Xed.Summary.decodeOne_complete

end LeanQbe.T.Examples.Xed.Summary

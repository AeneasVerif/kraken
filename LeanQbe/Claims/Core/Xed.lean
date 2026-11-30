module

public import LeanQbe.T.Examples.Xed.Db.Semantics

/-!
# Intel XED Decoder Semantics (`LeanQbe/Claims/Core/Xed.lean`)

## Plain-English Claim
For any lowered Intel XED database `db : LoweredXedDb`:
1. `decodes_deterministic` (assuming `hWf : XedDb.Wf db`): relational instruction decoding
   `XedDb.Decodes db mode bytes inst` produces a unique `XedDecodedInst`.
2. `decodes_prefix_free` (via `decodes_append_tail`): any valid instruction decoding on `bs`
   remains valid when appending an arbitrary byte tail `tail` (with `decodes_deterministic`, making
   decoding prefix-free).
3. `decodeOne_sound` / `decodeOne_complete`: executable decoding `decodeOne? db mode bytes`
   agrees soundly (unconditionally) and completely (assuming `hWf : XedDb.Wf db`) with
   `XedDb.Decodes`.

## Trusted Definitions (TCB)
* `LoweredXedDb`, `XedMode`, `XedDecodedInst` (`LeanQbe.T.Examples.Xed.Db.Types`, `Spec.Ast`).
* `XedDb.Wf`, `checkDbWfStatic`, `XedDb.Decodes`, `decodeOne?`
  (`LeanQbe.T.Examples.Xed.Db.Semantics`, restated inline in `section KeyDefinitions` below via
  kernel-checked equivalences).

## Explicit Non-Claims / Known Gaps (at `d0ed72e5`)
* **CRITICAL GAP — `hWf : XedDb.Wf db` is NOT proved for the concrete XED database**: Neither the
  full `11,018`-form XED table nor its `3` lowered shard modules currently carry a proof of
  `XedDb.Wf`; `decodes_deterministic` and `decodeOne_complete` remain conditional on `hWf`.
* **No Python extraction proof**: Lowering from Intel XED datafiles into `LoweredXedDb` is Python
  preprocessing, unverified inside Lean.
* **No `Kraken.X64` equivalence in Core**: Semantic correspondence between `XedDb.Decodes` and
  `Kraken.X64` (`XedMatchesKraken`) belongs to ISA-specific workstreams, not `Claims/Core/`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Xed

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

/-- Appending trailing bytes preserves `XedDb.Decodes` (prefix closure / prefix-free basis). -/
theorem decodes_prefix_free {db : LoweredXedDb} {mode : XedMode} {bs tail : ByteArray}
    {inst : XedDecodedInst} (h : XedDb.Decodes db mode bs inst) :
    XedDb.Decodes db mode (bs ++ tail) inst :=
  LeanQbe.T.Examples.Xed.Db.Semantics.decodes_append_tail h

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

#print axioms LeanQbe.Claims.Core.Xed.decodes_deterministic
#print axioms LeanQbe.Claims.Core.Xed.decodes_prefix_free
#print axioms LeanQbe.Claims.Core.Xed.decodeOne_sound
#print axioms LeanQbe.Claims.Core.Xed.decodeOne_complete

end LeanQbe.Claims.Core.Xed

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
* `LoweredXedDb`, `XedMode`, `XedDecodedInst`, `XedDb.Wf`
  (`LeanQbe.T.Examples.Xed.Db.Types`, `Spec.Ast`).
* `XedDb.Decodes`, `decodeOne?` (`LeanQbe.T.Examples.Xed.Db.Semantics`).

## Explicit Non-Claims / Known Gaps (at `03105688`)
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

/-- Relational XED decoding is deterministic for any well-formed `db` (`hWf : XedDb.Wf db`). -/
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

/-- Executable `decodeOne?` soundness with respect to relational `XedDb.Decodes`. -/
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

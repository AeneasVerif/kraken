module

public import LeanQbe.T.Amd64.AsmV2.XedSubsetTextAlu
public import LeanQbe.T.Amd64.AsmV2.XedSubsetTextAlu2
public import LeanQbe.T.Amd64.AsmV2.XedSubsetTextCc
public import LeanQbe.T.Amd64.AsmV2.XedSubsetTextMisc1
public import LeanQbe.T.Amd64.AsmV2.XedSubsetTextMisc2
public import LeanQbe.T.Amd64.AsmV2.XedSubsetTextVec
public import LeanQbe.T.Amd64.AsmV2.XedSubsetTextEvex

/-!
# Verbatim Intel XED `v2026.08.23` Instruction Subset (`XedSubsetText`)

Combines the verbatim instruction blocks extracted from
`third_party/xed-v2026.08.23/dgen/all-dec-instructions.txt` covering all `Kraken.X64`
instructions emitted by LeanQbe's `AsmV2` encoder.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

/-- Structural line join (`"\n"`-separated), matching verbatim XED block text. -/
@[expose] def xedJoinLines : List String → String
  | [] => ""
  | [a] => a
  | a :: rest => a ++ "\n" ++ xedJoinLines rest

/-- Sharded raw line blocks (`21` chunks of `<= 25` blocks each) for fast kernel proofs. -/
@[expose] def xedSubsetRawChunks : List (List (String × List String)) :=
  [ xedBlocksAluRawChunk0
  , xedBlocksAluRawChunk1
  , xedBlocksAluRawChunk2
  , xedBlocksAluRawChunk3
  , xedBlocksAluRawChunk4
  , xedBlocksAluRawChunk5
  , xedBlocksCcRawChunk0
  , xedBlocksCcRawChunk1
  , xedBlocksCcRawChunk2
  , xedBlocksCcRawChunk3
  , xedBlocksMisc1RawChunk0
  , xedBlocksMisc1RawChunk1
  , xedBlocksMisc1RawChunk2
  , xedBlocksMisc1RawChunk3
  , xedBlocksMisc2RawChunk0
  , xedBlocksMisc2RawChunk1
  , xedBlocksMisc2RawChunk2
  , xedBlocksMisc2RawChunk3
  , xedBlocksVecF64Raw
  , xedBlocksVecAvx2BitRaw
  , xedBlocksVecAvx2PdRaw
  , xedBlocksVecEvexRaw ]

/-- Combined array of `(iclass, verbatimBlockText)` entries for our x86-64 subset. -/
@[expose] def xedSubsetBlocks : Array (String × String) :=
  (xedSubsetRawChunks.flatten.map fun p => (p.1, xedJoinLines p.2)).toArray

end LeanQbe.T.Amd64.AsmV2

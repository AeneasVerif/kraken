module

public import LeanQbe.T.XedCore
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

namespace LeanQbe.T.Amd64.AsmV2

export LeanQbe.T.XedCore (xedJoinLines)

/-- Sharded raw line blocks (`22` chunks) for fast kernel proofs. -/
@[expose] public def xedSubsetRawChunks : List (List (String × List String)) :=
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
@[expose] public def xedSubsetBlocks : Array (String × String) :=
  (xedSubsetRawChunks.flatten.map fun p => (p.1, xedJoinLines p.2)).toArray

end LeanQbe.T.Amd64.AsmV2

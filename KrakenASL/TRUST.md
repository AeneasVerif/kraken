# What KrakenASL trusts

The theorems (`Statement.lean`, proved in `Proofs/`) are about Lean definitions. This file lists the
definitions a reader must trust to mean what they say, because they are written by hand rather than
translated from Arm's files. Everything else is either generated from Arm's files or proved.

## Generated, trusted through the translator

- `Generated/Spec.lean`: Arm's ASL (the A64 instruction classes in `translate/roots.txt` and
  everything they reach), sliced and lowered to Lean by `translate/`. Checked by `aslref`'s
  type-checker before lowering, and against `aslref` by the differential test
  (`translate/difftest.py`). The translator (`translate/ocaml/lower.ml`) is trusted to preserve the
  meaning of what it lowers.
- `Generated/Encodings.lean`: each class's encodings and every A64 encoding (`Encoding.all`), read
  from Arm's instruction XML by `translate/encodings.py`.

## Hand-written, trusted

| File | What | Why it is believed |
| --- | --- | --- |
| `Asl/Runtime.lean` | ASL's values and operations | follows the ASL reference and `aslref`; differential test |
| `Asl/Env.lean` | the spec's monad; Kraken's memory in place of the spec's | differential test |
| `translate/asl/replacements.asl` | ASL replacing what the slice leaves out (memory, fetch) | reviewed; differential test |
| `translate/cuts.txt` | functions cut from the slice (a model failure if reached) | a proof cannot rely on a cut function |
| `Step.lean` | one instruction: check the word against its class, run, advance the PC | short; reviewed |
| `Encode.lean` | the encoder; `Instr.inScope`, `Instr.isEncodable`; for branches, `branchOffset` (a literal target is an offset, any other an address, as in Kraken's `evalBranchTarget` and assembler syntax); for logical immediates, `bitmaskImm` (the value of the fields, proved equal to the spec's `DecodeBitMasks` in `Proofs/Bitmask.lean`) and `logImmFields` (a search for fields standing for the constant at the operand width; at 32 bits the constant's upper half must be all zeros or all ones, as assemblers require); for `ADRP`, `adrpOffset` (a literal is the page offset, as clang reads `adrp x0, #4096`; any other target's page less the instruction's); for bitfield moves and `EXTR`, `bfmEnc` and the `EXTR` case (`immr`, `imms`, `lsb` must be below the operation size, as assemblers require); for extended registers, `extRegFits` (the register width clang requires, which the spec does not read; GNU as accepts more) | `decode_unique` checks it against the XML; `encode_ne_nil_iff` ties it to the scope; the words were compared with GNU as and clang (13 cases; move wide: 9 encodings and 7 rejected out-of-range operands; conditional selects: 7; `ADR`/`ADRP`: 10, incl. field boundaries and `XZR`; 12 `ADDS`/`SUB`/`SUBS`/`CMN`/`CMP` immediate cases; logical immediates: 14 cases, and every logical immediate at both widths; `ADC`/`ADCS`/`SBC`/`SBCS`/`CCMP`/`CCMN`: 9 encodings and 3 rejected out-of-range operands; multiply and divide: 17 cases, incl. `XZR` operands and the `MUL`/`MNEG`/`SMULL`/`UMULL`/`SMNEGL` aliases; logical (shifted register): 12 cases incl. `MOV`/`MVN`/`TST`, every shift type, amounts 0 and width-1, `XZR` in each operand, and 3 rejected out-of-range amounts (`shiftFits`); bitfield moves and `EXTR`: 7 words incl. aliases and `XZR`, and 3 rejected out-of-range `immr`/`lsb`; extended register: 14 `ADD`/`ADDS`/`SUB`/`SUBS`/`CMN` cases incl. `SP`, `XZR`/`WZR` and shift `#4`, and 3 rejected register widths; shifts by a register and `CLZ`/`CLS`/`RBIT`/`REV*`: 12 cases, incl. `XZR` in each operand and both `REV` widths; add/subtract (shifted register): 11 cases incl. `CMP`/`CMN`/`NEG`/`NEGS`, amounts 0 and width-1 and `XZR` operands, and 4 rejected operands (`ROR`, amounts of the width, 64 and -1)) |
| `Statement.lean` | `Inv` (with `Untagged`, `NoGcs`, `St.fixed`), `Rel`, `SoundFor`, `CompleteFor`, `MatchesASL`, `imprecise`, `Instr.excluded`, `Satisfiable` | the statement; reviewed |

**Step glue.** Arm's published ASL does not implement `ExecuteA64`. `step` is that loop for one
instruction: the class is the encoder's; the word is checked against the class's encodings (a
mismatch is a model failure, so the theorems prove the encoder's word belongs to its class); the PC
advances by 4 unless the instruction wrote it (`krakenBranched`, set by the translator on every
write of `_PC`); the differential test checks it against `aslref` with an independent PC rule
(`difftest.py --step`). `decode_unique` (`Proofs/Decode.lean`) proves that no other encoding in the XML
matches a word the encoder produces, so the class is the one Arm's decode tables give.

**Statement.** Changes to `Statement.lean` change what is proved, and need review by a person.

# The ratchet: completeness, exclusions, and disagreement with hardware

`KrakenASL` proves two things about each covered Kraken instruction `i` (definitions in
`Statement.lean`):

- `SoundWrtASL i`: whatever Kraken proves about `i` holds of every behaviour Arm's spec allows.
- `CompleteWrtASL i`: Kraken has no behaviour the spec lacks, and does not get stuck where the spec
  runs. With soundness, Kraken's semantics of `i` and the spec's are the same up to `Rel`.

The headline is

```lean
theorem kraken_matches_asl (i : Instr) (h : i.excluded = false) : MatchesASL i
def MatchesASL (i : Instr) : Prop := SoundWrtASL i ∧ (¬ Imprecise i → CompleteWrtASL i)
```

It says something only for instructions the encoder accepts (`Instr.inScope`, `Instr.isEncodable`
in `Encode.lean`; `encode_ne_nil_iff` proves they describe the encoder exactly), and holds vacuously
for the others. `witness_ok` proves its hypotheses can always be met.

## Three lists, each meant to shrink

| List | Meaning | Entry needs | Removing an entry |
| --- | --- | --- | --- |
| `Instr.inScope` (grows) | the encoder covers this shape | an encoder case and a proof | n/a: adding a shape makes the build fail until it is proved |
| `imprecise` | Kraken leaves undefined, or does not implement, something the spec defines; soundness only | a comment naming what, and the Kraken change that closes it | the build fails until the completeness proof exists |
| `Instr.excluded` | Kraken is unsound for it; no theorem | a `GAPS.md` entry, a Kraken issue, review by a person | the build fails until the proof exists |

Because `kraken_matches_asl` is proved by cases on `Instr.inScope`, widening the scope without a
proof breaks the build. A shape can only leave the headline by being listed in `excluded`, which is
visible in review.

## CONSTRAINED UNPREDICTABLE

Arm's spec leaves some behaviours to a set of allowed outcomes (`ConstrainUnpredictable`, an oracle
the theorems quantify over). Soundness must hold for every allowed outcome. Where Kraken picks one
outcome, it is unsound and the instruction goes in `excluded`; where Kraken rejects the encoding (its
parser refuses the writeback shapes), it is outside `inScope`.

## Disagreement with hardware

Divergence between real processors and the spec is never a reason for an `imprecise` entry. It is
handled by an errata override in the spec model, recorded in `TRUST.md` with evidence from real
processors. QEMU evidence alone never justifies an override (plan decision 11.4); a disagreement
seen only under QEMU is recorded in `ASL_FINDINGS.md` and nothing else changes.

## Current state

`inScope`: `ADD_e`, `ADDS_e`, `SUB_e`, `SUBS_e` with an immediate operand (so `CMN` and `CMP`
(immediate), `ADDS`/`SUBS` with `XZR` as the destination) or an extended register (every extension,
shift `#0` to `#4`, both widths; `CMN`/`CMP` (extended register) too); the branches `B`, `BL`, `B.cond`, `CBZ`, `CBNZ`,
`TBZ`, `TBNZ`, `BR`, `BLR`, `RET`; the move-wide immediates `MOVZ`, `MOVN`, `MOVK` (both widths,
every shift); the conditional selects `CSEL`, `CSINC`, `CSINV`, `CSNEG`; the PC-relative `ADR`,
`ADRP`; the logical immediates `AND_i`, `ORR_i`, `EOR_i`, `ANDS_i`; add/subtract with carry `ADC`,
`ADCS`, `SBC`, `SBCS` (so `NGC`, `NGCS`); the conditional compares `CCMP_reg`, `CCMP_imm`,
`CCMN_reg`, `CCMN_imm` (immediate 0 to 31, `nzcv` 0 to 15); the multiplies `MADD`, `MSUB` (both
widths), `SMULH`, `UMULH`, `SMADDL`, `SMSUBL`, `UMADDL`, `UMSUBL` (so `MUL`, `MNEG`, `SMULL`,
`UMULL`, `SMNEGL`, `UMNEGL`) and the divides `UDIV`, `SDIV` (both widths); the logical (shifted
register) `AND_s`, `BIC_s`, `ORR_s`, `ORN_s`, `EOR_s`, `EON_s`, `ANDS_s`, `BICS_s` (both widths,
every shift type incl. `ROR`, every amount below the width; so `MOV`, `MVN`, `TST` (register)); the
bitfield moves `SBFM`, `BFM`, `UBFM` and `EXTR` (so `ASR`/`LSL`/`LSR`/`ROR` immediate,
`SXT*`/`UXT*`, `SBFX`, `BFI`, `UBFX` ...); the shifts by a register `LSLV`, `LSRV`, `ASRV`, `RORV`
and the bit and byte operations `CLZ`, `CLS`, `RBIT`, `REV16`, `REV32`, `REV` (both widths where
Kraken has them); add/subtract (shifted register) `ADD_s`, `ADDS_s`, `SUB_s`, `SUBS_s` (`LSL`,
`LSR`, `ASR` by less than the width; so `CMP`, `CMN`, `NEG`, `NEGS` (shifted register)).
`imprecise`: empty.
`excluded`: empty.

Assembler forms with no encoding (the headline holds vacuously for them; coverage, not soundness):
an add/subtract immediate of 4096 or more without an explicit `LSL #12`, or a negative one, which
GNU as and clang rewrite (to the shifted form, or to the opposite operation); move-wide, `ADR` and
`ADRP` operands that are defined absolute symbols rather than literals are accepted by GNU as but
encoded here by value, as for every other constant. Kraken's extended-register operand carries its
register's width, which the spec does not read; the encoder accepts only the width clang requires
(`extRegFits`: `W` at 32 bits, and at 64 bits `X` exactly for `UXTX`/`SXTX`), so forms GNU as also
accepts, such as `add x0, x1, x2, uxtb`, have no encoding.

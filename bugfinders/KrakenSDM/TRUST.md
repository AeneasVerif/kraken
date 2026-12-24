# KrakenSDM trusted base

Everything a `SoundWrtSDM` proof relies on that is not translated mechanically from Intel's spec.
Each entry is a place where a mistake would make a proof say less than it seems to.
Changes to any of these need review against the SDM, and an entry here (or in `GAPS.md`) saying why.

Format, so that a diff of this file shows what changed: one sentence per line, and lists rather
than tables (one item per definition, one sub-item per column).

## The trusted base

The trusted base of the headline is exactly the import closure of
`bugfinders/KrakenSDMChallenge.lean`, the challenge `lake comparator` judges the proof against
(`README.md`, "Checking the headline independently"); no file under `Proofs/` is in it.
Its modules:

- `bugfinders/KrakenSDMChallenge.lean`: the headline and the ledger's two theorems, stated with
  `sorry`;
- `bugfinders/KrakenSDM/Scope.lean`: the ledger `Instr.knownGap`, everything the headline leaves
  out;
- `bugfinders/KrakenSDM/Statement.lean`, `Features.lean`: the statement (below);
- `bugfinders/KrakenSDM/Encodable.lean`, `Encode.lean`: the encoder and its scope (below);
- `bugfinders/KrakenSDM/Env.lean`, `Isa.lean`: the machine and the language the spec is written in
  (below);
- `bugfinders/KrakenSDM/Generated/Types.lean`, `Generated/Code.lean`: the spec model, from the
  translator (below) and Intel's XML at the pinned commit;
- `bugfinders/KrakenSDM/FormSimp.lean`: only declares simp sets; it defines nothing the statement
  uses;
- Kraken: `Kraken.X64.OmniSemantics`, `Kraken.X64.Semantics`, `Kraken.X64.Syntax`,
  `Kraken.X64.Monotonicity`, `Kraken.X64.LabelSet`, `Kraken.OmniSemantics`, `Kraken.Mem`,
  `Kraken.Layout`, `Kraken.ToBytes`, `Kraken.ForLean`, `Kraken.Attribute`: the semantics being
  validated, trusted as Kraken's own definition;
- Lean's `Init`, `Std` and `Lean` (the last only for metaprogramming).

`Coverage.lean` (`Instr.proved`) and `Lemmas.lean` are not in it: they are proof details.
Comparator checks that every constant the statement uses is identical in the challenge and in the
proof's environment, so this list is what a reader has to read.

## The translator

`translate/*.py` turns the spec into Lean.
Its output elaborates or the build fails; a translation mistake that still elaborates (for example,
the wrong operator) would be trusted.
Mitigations: unit tests (`translate/test_translate.py` for parsing; `translate/test_lowering.py`,
which translates hand-written ISA functions and has Lean evaluate them against expected values),
reading the generated code for the spike forms, and three-way fuzzing against hardware
(`bugfinders/KrakenSDM/tool/hw-diff.py`).

One lowering choice is not read off the spec: a declared bit-vector variable (`var r : Bits(8 * N)`)
starts as zeros of its declared width, since the language leaves its initial value to the
implementation.
Code that writes it a slice at a time (`Byte_Reverse`) needs the width; none of the translated code
reads a bit before writing it.

Scope exclusions in `generate.py` (`in_scope`), each a form the encoder never emits: forms not valid
in 64-bit mode, forms with a `LOCK` prefix (GAP-3), the MMX forms of the SSE files (`SSE_FILES`),
every VEX and EVEX form except those of Kraken's VEX and EVEX instructions (`VEX_FORMS`,
`EVEX_FORMS`), the legacy forms of the files used only for their VEX forms (`VEX_ONLY_FILES`), forms
with a leading `F2`/`F3` that is not a mandatory prefix (MOV's `XRELEASE` variants),
segment-register moves (Kraken has no segment registers), far `call`/`jmp`/`ret` (segments again),
`ret imm16` (Kraken's `ret` takes no operand), `push`/`pop` of `FS`/`GS`, and the `movs`/`stos`
forms other than the byte forms and the word, doubleword and quadword forms valid only in 64-bit
mode (`STRING_FORMS`; the others are for 16- and 32-bit modes, or are `rep` as `F2`, which the
encoder never emits).

Parser additions for the string forms: `!` as `not`, and a `for` loop closed by `end` as well as
`endfor`.
The encoding token `NFx` (no `F2`/`F3` may precede the opcode) adds no byte, like `NP`: the forms
raise #UD themselves on those prefixes (`REP_Not0`).

Two constructs the floating-point code needs are lowered by rule rather than read off the spec: a
record update `r with { f => v }` becomes Lean's `{ r with f := v }`, and a parameterised type
(`UFloat(E, N)`) is accepted only if the environment supplies it (`manifest.PARAMETERISED_TYPES`)
and is emitted without its arguments, as `Bits(N)` is.
A variable declared with a bitfield type and no value (`FP::Arithmetic`'s `exceptions`) starts as
that many zero bits, as a `Bits(N)` variable does.

`manifest.DEFAULT64` lists the forms whose operand size in 64-bit mode is 64 without REX.W: the
SDM's "d64" (`push`, `pop`) and "f64" (indirect near `call`/`jmp`, `ret`) opcode attributes (Volume
2, Appendix A.2.5), which the spec's metadata does not carry.
The generated `FormEncoding.default64` carries it to `decodeForm`.
A wrong entry gives the form a 32-bit operand size, which the differential run and the hardware
comparison would show as a different `rsp` or memory value.

## Interim specs: instructions Intel has not published

The pinned spec has no form (no instruction file and no `xed_iform`) for some instructions Kraken
has; Intel tracks them as https://github.com/intel/SDM/issues/11.
For these, `bugfinders/KrakenSDM/interim/` holds our own transcriptions of the SDM PDF (Order Number
325462-093US) in the spec's XML format, so that the same translator, decoder, environment and proofs
apply.
Each file's form code and metadata are trusted base in full: a transcription mistake would be proved
against.
`generate.py` translates the files in `INTERIM_FILES`, and fails if any `xed_iform` in
`bugfinders/KrakenSDM/interim/` appears in the spec's instruction files, so that a pin bump that
publishes one forces the interim file's deletion in favour of Intel's.
Each file starts with a comment giving its source pages and transcription notes.

- `NOP.xml` (`NOP_90`, `NOP_GPRv_0F1F`, `NOP_MEMv_0F1F`)
  - **Source:** Vol. 2B 4-160 (NOP), and the note on Vol. 2D 6-32 that `90` is NOP whatever the
    data-size prefix
  - **Translated:** yes
  - **What was checked:** The Operation section is prose ("performs no operation", no register or
    memory access, only the instruction pointer changes), so the forms only set `Next_IP`; the
    memory form computes the end of the instruction with `Effective_Address`, as LEA's form does.
    #UD on `LOCK`, as the page's Exceptions say.
    The PDF's "NP" is dropped from the encoding strings, since the same page lists `66 90` and
    `NOP r/m16` as NOPs; bytes the page does not describe as NOP (`90` with REX.B, which is `xchg`
    with `r8`; `F3 90`, which is `pause`; `F2`/`F3` before `90` or `0F 1F`) fail closed with a spec
    failure (`Unimplemented_Feature`), not #UD.
    Form names are XED's (`libxed` in the pinned SDE kit).
    The differential run, `check-encodings.py`, and `hw-diff.py` (natively and under SDE) on `90`,
    the one NOP the encoder emits (sized NOPs are directives since kraken#381; the `0F 1F` forms
    stay translated, unused).
- `VZEROUPPER.xml`
  - **Source:** Vol. 2C 5-776; Vol. 2A 2-32, Table 2-25 (Type 8 exceptions)
  - **Translated:** yes
  - **What was checked:** Read against the page; parsed by `sdm_data.load`.
- `VPRORD.xml` (12 forms: 128/256/512 bits, register or memory source, merging or zeroing)
  - **Source:** Vol. 2C 5-614
  - **Translated:** yes, the 6 merging-masking forms (`generate.EVEX_FORMS`)
  - **What was checked:** Read against the page; parsed by `sdm_data.load`.
- `VPRORQ.xml` (12 forms, as `VPRORD.xml`)
  - **Source:** Vol. 2C 5-614 and 5-615 (the same page: RIGHT_ROTATE_QWORDS, "VPRORQ (EVEX encoded
    versions)")
  - **Translated:** yes, the 6 merging-masking forms (`generate.EVEX_FORMS`)
  - **What was checked:** Written as `VPRORD.xml` with 64-bit elements, `EVEX.W1` and the
    `EVEX.W = 0` #UD (`VEX_W_0`), as the spec writes the `VPERMI2D`/`VPERMI2Q` pair; the differences
    from `VPRORD.xml` are only those (checked by a diff); parsed by `sdm_data.load`; the
    differential run, `check-encodings.py` and `hw-diff.py --sde`.

## `Isa.lean`: the language

- `Bits`, the arithmetic and bitwise instances, `Sliceable.slice`, `Isa.setSlice`, `Isa.matchMask`,
  `Isa.intRange`.
- `Outcome`: `UNSPECIFIED` is a nondeterministic choice (`choose`); a refinement proof must hold for
  every choice (`Outcome.All`).
- Checked mode (`Isa.checked`): width agreement of `Bits` `+`, `-`, `and`, `or`, `xor`, `==`
  (`IsaEq`), slice bounds, `Isa.setSlice` value width and bounds, and non-negative `Isa.pow`
  exponents.
  Executable runs panic on a violation; in proofs `checked` is the identity (`checked_eq`), so the
  proof model is total and gives such code a meaning.
  This follows Kraken's policy that malformed code is rejected before it reaches the semantics; the
  differential run (`Diff.lean`) is what shows the spike forms never hit these cases.
- `Isa.div`, `Isa.mod`: fail (`Outcome.fail`) on a negative operand or a zero divisor, as the
  language reference makes these a runtime error.
- The standard library (`Isa.Zero_Extend`, `Isa.Is_Parity_Even`, ...), which the spec publishes as
  signatures with prose.
  The mapping from spec names is `translate/manifest.py` (`PURE`).
- `Isa.Log2` (`Std::Integer::Log2`, used by `PSHUFD`/`PSHUFB` for the index width), which the
  language reference does not define (it has `Floor_Log2`/`Ceiling_Log2`): the exact logarithm of a
  power of two, where all three agree; checked mode rejects any other argument.
  The spec calls it on the literal element counts 4 and 16 only.
  `Isa.Align_Down` (`Std::Integer::Align_Down`): the greatest multiple of `alignment` not above `x`,
  as the language reference defines it; checked mode rejects `alignment < 1`.
  `VPERMI2*` (`Instr_PERMI2`) also calls `Log2` on its element counts, the powers of two 2 to 64,
  and `VPERMB`/`W`/`D`/`Q` (`Instr_PERM_reg`, `Instr_PERM_reg_m`, `Instr_PERMQ_reg_lanes_m`) on
  theirs, the powers of two 4 to 64.
- `Isa.Is_Even` (`Std::Integer::Is_Even`, used by the unpacks `PUNPCKL*`/`PUNPCKH*` to take even
  lanes from the first source): whether the integer is even, as the definition's prose and examples
  say (`4` and `-4` are, `5` and `-5` are not).
- `Isa.Shift_Left_Logical`, `Isa.Shift_Right_Logical`, `Isa.Shift_Right_Arithmetic`,
  `Isa.Rotate_Left`, `Isa.Rotate_Right`: the language reference's `Std::Bits::Shift_Left` (which the
  spec's code calls `Shift_Left_Logical`), `Shift_Right_Logical`, `Shift_Right_Arithmetic`,
  `Rotate_Left` and `Rotate_Right`, as Lean's `<<<`, `>>>`, `sshiftRight`, `rotateLeft` and
  `rotateRight`: a shift by at least the width gives zeros (copies of the sign bit for the
  arithmetic shift), and a rotate is by the amount modulo the width, as the reference says.
  A negative amount (outside the reference's `{0..}`) is a checked-mode violation.
  The SHA helpers (`Sigma0`, `Sigma1`, `SHA::S0`, `SHA::S1`) also use `Rotate_Right` and
  `Shift_Right_Logical`.
  Compiled code (the differential test) runs `Shift_Left_Logical` and `Shift_Right_Logical` as
  `Shift_Left_Logical_fast` and `Shift_Right_Logical_fast` (`@[csimp]`, proved equal), which give
  zeros for an amount of the width or more without computing it: the packed shifts' 64-bit counts
  (`PSLLW` ...) otherwise overflow the runtime's shift.
  The theorems use the definitions.
- `Isa.Count_Trailing_Zero_Bits`, `Isa.Count_Leading_Zero_Bits`, `Isa.Repeat` (EVEX, used by
  `Masked_Vector_Mem_Read`/`Write`; the counts also by `TZCNT`, `LZCNT`, `BSR` and `BSF`): the
  language reference's `Std::Bits` functions.
  The zero-bit counts are the length of the run of clear bits from bit 0 upward (trailing) or from
  the top bit downward (leading), the width for a zero value, as the reference says.
  `Repeat(a, count)` is `count` copies of `a` (Lean's `BitVec.replicate`; every copy is the same, so
  the order of the copies does not matter); a negative `count` (outside the reference's `{0..}`) is
  a checked-mode violation.
- `Isa.Count_Set_Bits` (`POPCNT`): the number of set bits, the reference's
  `Std::Bits::Count_Set_Bits`.
  The reference gives its result type as `{0..size-1}`, one short of the count of an all-ones value
  (`size`); the model returns the count, which `POPCNT` then truncates to the operand size
  (`count[0 +: operand_size]`), so the bound does not matter there.
- `Isa.Bits_Align_Down` (`Std::Bits::Align_Down`, called only by `Calculate_Bit_Offset`, `BT`,
  `BTS`, `BTR` and `BTC` with a memory operand and a register bit offset): not in the language
  reference, which has only `Std::Integer::Align_Down`.
  Modelled as clearing the low bits to a multiple of `alignment`, a power of two (checked; the spec
  passes the operand size in bytes, 2, 4 or 8).
  That is the greatest multiple not above `x` both as an unsigned and, in two's complement, as a
  signed number, so the model does not depend on which reading the spec means; the sign-extended
  offset is then added to the effective address modulo 2^64.
- `Isa.Truncated_Divide` and `Isa.Truncated_Remainder` (`Std::Integer::Truncated_Divide`,
  `Truncated_Remainder`, called only by `DIV` and `IDIV`), published as signatures with examples:
  division rounding towards zero (`5, -2` gives `-2`, `-5, 2` gives `-2`) and its remainder, which
  satisfies `x == Truncated_Divide(x, y) * y + Truncated_Remainder(x, y)`.
  Modelled as Lean's `Int.tdiv` and `Int.tmod`, which are exactly those.
  A zero divisor is a checked-mode violation; both callers raise #DE on one before calling them.

## `Env.lean`: the machine

- `St`, register accessors
  - **What it replaces:** Unpublished register declarations
  - **Notes:** GPR sub-registers (`AH`, `AX`, `DX` etc.) merge into the 64-bit register; `DX` (bits
    15:0 of `RDX`) is read and written by `DIV` and `IDIV`.
    `EAX` and `EDX` are published and translated
- `RFLAGS_Type`, `CR0_Type`, `CR3_Type`, `CR4_Type`, `IA32_EFER_Type`, `XCR0_Type`,
  `IA32_U_CET_Type`, `MXCSR_Type` fields
  - **What it replaces:** Unpublished bitfield layouts
  - **Notes:** Bit positions from the SDM; only the fields the spike uses
- `St.mxcsr`, `MXCSR`, `MXCSR_write`, `MXCSR_Type` (`Exception_Flags` 5:0, `DAZ` 6,
  `Exception_Masks` 12:7, `OM` 10, `UM` 11, `RC` 14:13, `FTZ` 15, `set_Exception_Flags`)
  - **What it replaces:** The SSE control and status register, unpublished state
  - **Notes:** Layout from SDM Volume 1, section 10.2.3.
    `DAZ16` and `FTZ16` have no accessor on purpose: the spec reads them only for 16-bit floating
    point (`FP::Get_DAZ`, `FP::Get_FTZ`, `Check_MXCSR_Reserved_Bits`), and their bit positions are
    published nowhere at the pin, so any use must fail rather than read a guessed bit.
    `Rel.mxcsr` constrains bits 6 to 15 (GAP-12)
- `IA32_CET`, `SSP`, `CET::Check_Return_RIP`, `CET::Shadow_Stack_Push`, `CET::Set_Tracker_Status`
  - **What it replaces:** CET state and shadow-stack operations
  - **Notes:** All fail.
    The spec reaches them only when `CR4.CET` is set (`CET::Is_Shadow_Stack_Enabled` and
    `Is_End_Branch_Enabled_And_Not_Suppressed`, translated); `Inv.noCet` keeps `CR4.CET` clear
    (GAP-5)
- `Translate_Linear_To_Physical`, `Physical_Mem_Read`, `Physical_Mem_Write`
  - **What it replaces:** Paging and physical memory (unpublished)
  - **Notes:** The spec's `Logical_Mem_Read`, `Logical_Mem_Write`, `Translate_Logical_To_Linear`
    (segmentation, canonicality with linear-address masking, alignment checking, LASS), `Push_Stack`
    and `Pop_Stack` are translated; only what lies below them is replaced.
    The physical address is the linear one, and an access faults (#PF) unless every byte is present
    in `St.mem` (for a write too).
    Memory types are not modelled
- `Check_Data_Read_Breakpoint`, `Check_Data_Write_Breakpoint`
  - **What it replaces:** Debug-register checks (unpublished)
  - **Notes:** Fail if any breakpoint is enabled in `DR7` (`L0`-`L3`, `G0`-`G3`);
    `Inv.noBreakpoints` rules that out
- `Check_UC_Lock`, `Check_Split_Lock`, `Check_Bus_Lock_Trap`, `Unimplemented_Feature`
  - **What it replaces:** Locked accesses; the spec's own "not specified here"
  - **Notes:** Fail.
    The spec reaches the lock checks only for a `lock` prefix, which the encoder never emits
- `Mem_Fetch`
  - **What it replaces:** Spec definition
  - **Notes:** 15-byte limit and canonicality as in the spec; bytes from `St.code`
- `inMode64`, `isCanonical`
  - **What it replaces:** `Is_64Bit_Code_Segment(CS)`, `Is_Canonical_Wrt_Paging_Mode(ignore_LAM)`
  - **Notes:** Restated for `Mem_Fetch` because the environment precedes the generated code
- `decodeForm` (`Statement.lean`)
  - **What it replaces:** The unpublished opcode tables
  - **Notes:** The prefix decoder is the spec's own (`Decode_Prefixes`, translated).
    The opcode and ModRM bytes are checked against the encoder's chosen form's encoding string
    (`FormName.encoding`, generated from the form's `<encoding>` metadata), and a mismatch fails.
    The string does not distinguish a register `r/m` from a memory one (`ADD_GPRv_GPRv_01` and
    `ADD_MEMv_GPRv` are both `01 /r`), so `mod` is checked against whether the form computes an
    effective address (`<callee>Effective_Address</callee>`).
    Across the whole spec that callee matches the memory forms except five out of scope (three AMX
    tile loads and stores without it, two `PREFETCHW` register forms with it).
    For a `+r` opcode (`B8+r`, `0F C8+r`; `plusR`) only the opcode's top five bits are checked,
    since the low three name the register the form reads from `opcode`; `FormName.valid` checks that
    all eight bytes are opcodes of the form's map (no prefix, no escape).
    The form's operand size, where its metadata fixes one, overrides the prefix decoder's; otherwise
    a d64/f64 form (`default64`, above) turns the prefix decoder's 32 into 64.
    `Stack_Address_Size` is 64, as in any 64-bit mode.
    The mandatory prefix is checked as a `66`, `F2` or `F3` prefix byte for a legacy form and as
    `VEX.pp`/`EVEX.pp` (`ppOf`) for a VEX or EVEX form; the decoder does not report a legacy
    `66`/`F2`/`F3` under VEX or EVEX (it raises #UD on one), so checking those instead would reject
    every VEX or EVEX form with a mandatory prefix.
    For VEX and EVEX forms `decodeForm` also checks `L` (`VEX.L`/`EVEX.L'L`), `W` and `EVEX.z`
    against `FormEncoding.vex` where the form fixes them, since some forms' code does not check `L`
    itself (`VPADDD_YMMqq_YMMqq_MEMqq`), and a 128-bit form must not run on the bytes of the 256-bit
    instruction.
    `vex` is `none` for legacy forms.
    For VEX forms the translator fills it from the encoding string's first token
    (`VEX.L0.F3.0F.WIG`: `L`, `pp` as the mandatory prefix, the map `0F`/`0F38`/`0F3A` as
    `Map_VEX_1`/`_2`/`_3`, `W`; `LIG` and `WIG` give `none`), with `z := none`.
    For EVEX forms the translator reads the first token the same way (`EVEX.L2.66.0F.W0`; `L2`/`512`
    give 2, the maps are `Map_EVEX_1`/`_2`/`_3`) and `z` from the form name, which the encoding
    string leaves out (`_ZERO` gives `some true`, `_MASK` `some false`, neither `none`).
    `EVEX.b` is not checked by `decodeForm`, and need not be for the forms in scope
    (`generate.EVEX_FORMS`): each either raises #UD itself unless `EVEX.b = 0` (every register form,
    and the memory forms without embedded broadcast: the moves, `vmovd`/`vmovq`, `vpshufb`,
    `vinserti64x4`), or reads `EVEX.b` as embedded broadcast in its own code (`vpaddd`,
    `vpternlogd`, `vpternlogq`, `vprord`, `vprorq`, the packed shifts by an immediate (`vpsllw` ...
    `vpsrlq`), `vshufps`, `vpermi2d`, `vpermi2q`, `vpermd`, `vpermq`'s memory forms; the packed
    shifts by an xmm or m128 count check `EVEX.b = 0` themselves); no two forms in scope differ only
    in `EVEX.b`.
    A form whose `_0`/`_1` variants differ in it (embedded rounding), or whose `L` is the rounding
    control when `EVEX.b` is set, would need a `b` field in `VexForm`
- `CPUID_SHA` (`St.cpuidSha`)
  - **What it replaces:** Unpublished state: `CPUID.(EAX=07H,ECX=0):EBX.SHA`
  - **Notes:** For the `CPUID(SHA)` exception condition of the `sha256*` forms; `Inv.sha` makes it
    true when the instruction needs SHA
- `CPUID_ADX` (`St.cpuidAdx`), `cond_CPUID(ADX)`
  - **What it replaces:** Unpublished state: `CPUID.(EAX=07H,ECX=0):EBX.ADX`; the `CPUID(ADX)`
    exception condition
  - **Notes:** #UD when the bit is clear, for the `adcx` and `adox` forms; `Inv.adx` makes it true
    when the instruction needs ADX (`Instr.features`)
- `CPUID_BMI2` (`St.cpuidBmi2`), `cond_CPUID(BMI2)`
  - **What it replaces:** Unpublished state: `CPUID.(EAX=07H,ECX=0):EBX.BMI2`; the `CPUID(BMI2)`
    exception condition
  - **Notes:** #UD when the bit is clear, for the `mulx`, `rorx`, `shlx`, `shrx`, `sarx`, `bzhi`,
    `pdep` and `pext` forms; `Inv.bmi2` makes it true when the instruction needs BMI2
    (`Instr.features`)
- `CPUID_BMI1` (`St.cpuidBmi1`), `cond_CPUID(BMI1)`
  - **What it replaces:** Unpublished state: `CPUID.(EAX=07H,ECX=0):EBX.BMI1`; the `CPUID(BMI1)`
    exception condition
  - **Notes:** Read by the `tzcnt` forms' decode check
    (`if not (CPUID_BMI1) then Report_Invalid_Opcode!()`), which is code, not an exception
    condition, and by the `CPUID(BMI1)` condition of the `andn`, `bextr`, `blsi`, `blsmsk` and
    `blsr` forms (#UD when the bit is clear); `Inv.bmi1` makes it true when the instruction needs
    BMI1 (`Instr.features`).
    Without BMI1, hardware runs `F3 0F BC` as `bsf`; the spec's #UD there is a model choice, and the
    theorems assume BMI1
- `CPUID_LZCNT` (`St.cpuidLzcnt`)
  - **What it replaces:** Unpublished state: `CPUID.(EAX=80000001H):ECX.LZCNT` (AMD's `ABM`)
  - **Notes:** As `CPUID_BMI1`, for the `lzcnt` forms (`F3 0F BD`, `bsr` on processors without it);
    `Inv.lzcnt`.
    `POPCNT`'s forms check no bit (their `cpuid-group` metadata names `POPCNT`, the code does not
    read it), so `popcnt` needs no feature
- `cond_VEX_L_1`
  - **What it replaces:** The `VEX_L_1` exception condition of the scalar VEX forms (`mulx`, `rorx`,
    `shlx`, `shrx`, `sarx`, `andn`, `bextr`, `blsi`, `blsmsk`, `blsr`, `bzhi`, `pdep`, `pext`)
  - **Notes:** #UD when `VEX.L` is 1 (read as `context.vex_LL`).
    The forms' own decode check already raises #UD unless `vex_LL` is 0
- `cond_CPUID(SHA)` (reads `CPUID_SHA`, `St.cpuidSha`)
  - **What it replaces:** The `CPUID(SHA)` exception condition
  - **Notes:** #UD when `CPUID.SHA` is clear, for the `sha256*` forms; `Inv.sha` makes it true when
    the instruction needs SHA (`Instr.features`)
- `cond_ModeRealOrVirtual`, `cond_CR4_OSXSAVE_0`, `cond_XCR0_AVX_0`, `CR4_Type.OSXSAVE` (bit 18),
  `XCR0_Type.SSE` (bit 1)
  - **What it replaces:** The VEX forms' exception conditions (SDM Volume 2, section 2.8, exception
    class tables)
  - **Notes:** #UD in real-address or virtual-8086 mode, read as the spec's `Current_Mode()`
    (`CR0.PE` clear, or `IA32_EFER.LMA` clear and `RFLAGS.VM` set); #UD with `CR4.OSXSAVE` clear;
    #UD unless `XCR0[2:1] = 11b` (the SDM's wording; `XSETBV` cannot set `XCR0.AVX` without
    `XCR0.SSE`, so this is `XCR0.AVX = 0` on any reachable state).
    `Inv.paging`/`Inv.longMode` rule out the first, `Inv.avx512` the other two
- `St.k`, `K` (EVEX)
  - **What it replaces:** The opmask registers `k0`–`k7`, unpublished state
  - **Notes:** `K[i]` for `0 ≤ i < 8`, otherwise a spec failure.
    Read only by `Read_Mask` and `Read_K`; Kraken never masks, and its EVEX instructions name `k0`,
    for which `Read_Mask` returns all ones without reading `K`, so `Rel` and `Inv` leave `St.k`
    unconstrained.
    No form in scope writes it (no `K_write`)
- `ES`, `FS`, `GS`, `CPUID_APX_F`
  - **What it replaces:** Unpublished state
  - **Notes:** Read by `Decode_Prefixes` (segment-override prefixes, EVEX/REX2).
    The encoder never emits those prefixes
- `CPL`, `CS`, `DS`, `SS` (`St.cpl`, `St.cs`, ...; the `Segment` type is generated)
  - **What it replaces:** Unpublished state
  - **Notes:** `Inv` fixes what the theorems need (`user`, `cs64`, `dataSegs`)
- `Config::MODEP5` (`Config.MODEP5`)
  - **What it replaces:** Unpublished configuration, read only by the decode checks of
    `LOOPE_RELBRb_2` and `LOOPNE_RELBRb_2` (`E1`, `E0`):
    `if not (not Config::MODEP5 and not context.rex2_prefix_present) then Report_Invalid_Opcode!()`
  - **Notes:** Fixed to false.
    `MODEP5` is the chip mode of Intel's XED for the original Pentium (P5), on which an `F2`/`F3`
    prefix before `E0`/`E1` picks the condition: with the SDE kit's decoder,
    `xed64 -32 -chip-check PENTIUM -d f3e000` (or `PENTIUMMMX`) gives `loope` and `-d f2e100` gives
    `loopne`, while with `I486`, `PENTIUMPRO`, `PENTIUM4` or no chip they give `loopne` and `loope`
    (the prefix is ignored); `e000` is `loopne` on every chip.
    Of the 74 chips `xed64` lists, only `PENTIUM`, `PENTIUMREAL`, `PENTIUMMMX` and `PENTIUMMMXREAL`
    decode `F3 E0 00` as `loope` and `F2 E1 00` as `loopne`; 69 decode them as `loopne` and `loope`,
    and VIA's rejects them (as invalid for that chip, an unrelated restriction).
    Hence XED's `MODEP5_REP_REX2` decode lookup, and the forms' `not MODEP5` pattern.
    No P5-family processor has 64-bit mode, which `Inv.longMode` requires, so this follows from the
    environment rather than being a separate assumption; the encoder emits no `F2`/`F3` before
    `E0`/`E1` in any case.
    The AMD host and Intel SDE (`-spr`, `-dmr`) run `loope` and `loopne`, with and without `67`,
    without #UD and as the spec predicts (`bugfinders/KrakenSDM/tool/hw-diff.py` restricted to the
    LOOP forms, runs of 2026-12-21: 69 native, 69 and 74 under SDE, no disagreement)
- `Config::Feature_LAM_Moffs_Displacement` (`St.lamMoffs`)
  - **What it replaces:** An implementation choice the spec leaves open
  - **Notes:** Whether `Direct_Memory_Offset` (the `moffs` forms `A0`-`A3`) applies linear-address
    masking to the address, with `CPUID_LAM`.
    Unconstrained by `Inv`: masking changes only an address no memory Kraken can access has, so both
    sides fault (`lam_moffs`, `load_moffs`, `Proofs/Moffs.lean`)
- `CPUID_LA57`, `CPUID_LAM`, `CPUID_LASS`, `Config::Feature_4G_Limit_Treated_As_Flat_Segment`
  (`St.cpuidLa57`, `cpuidLam`, `cpuidLass`, `flat4G`); `CR3_Type.LAM_U48`/`LAM_U57`,
  `CR4_Type.LA57`/`LAM_SUP`/`LASS`/`SMAP`
  - **What it replaces:** Unpublished state and bit positions
  - **Notes:** Read by the translated canonicality, linear-address-masking and LASS code.
    Unconstrained by `Inv`: the theorems hold for every value (`lam_low`,
    `Check_LASS_Violation_run`)
- `Default_Error_Code` (`St.defaultErrorCode`)
  - **What it replaces:** Unpublished state
  - **Notes:** Reset by `step`; no translated code in scope writes it
- `Bits.as`, `regIndex`
  - **What it replaces:** The spec's static typing
  - **Notes:** A value of the wrong width, or a register index outside 0..31, is a spec failure
    rather than a truncation
- `Decode`, `FormEncoding`, `VexForm`
  - **What it replaces:** The decoder's outputs, and what a form's encoding string says
  - **Notes:** `Decode` is what `decodeForm` passes to a form.
    `FormName.encoding` (generated from each form's `<encoding>`, `encoding-size` and callees, plus
    `manifest.DEFAULT64`) fills a `FormEncoding`, which `decodeForm` checks the bytes against.
    `FormEncoding.disp8n` (the scale of an EVEX compressed displacement, read by the translator from
    the form's `let disp8n` with `EVEX.b = 0`) is read only by the encoder, so it is not trusted:
    the form computes its own, and a wrong value makes the encoder lemmas fail
- `Isa.repeatFuel`
  - **What it replaces:** `repeat … until`
  - **Notes:** 16 iterations, then a spec failure.
    The prefix loop ends within 15 bytes because `Mem_Fetch` faults past the 15-byte limit
- `cond_*`
  - **What it replaces:** Unpublished `<exception_condition>` meanings
  - **Notes:** Each read from its name.
    The translator checks each form's `<callee>`/`<var-used>` metadata against its code plus the
    functions and variables declared per condition in `manifest.EXCEPTION_CONDITIONS`, so a
    condition whose unpublished code calls something else (for example, raises #NM rather than #UD)
    is reported.
    `generate.py` prints the conditions in scope (16 for the forms translated today: `LockPrefix`,
    `REP_Not0`, `VEX_W_0`, `VEX_W_1`, `OSZ_Prefix`, `CR4_OSFXSR_0`, `CR0_EM_1`, `CR0_TS_1`, the
    `CPUID(ADX)`, `CPUID(SHA)`, `CPUID(BMI2)`, `CPUID(BMI1)` and `VEX_L_1` rows above, and the VEX
    row above: `ModeRealOrVirtual`, `CR4_OSXSAVE_0`, `XCR0_AVX_0`).
    `CR4_OSFXSR_0` and `CR0_EM_1` raise #UD, `CR0_TS_1` #NM; `Inv.sse` rules all three out.
    The three added with `MOVSX`/`MOVZX` choose among forms that the encoding string does not
    distinguish: `VEX_W_0`/`VEX_W_1` raise #UD when `REX.W` is 0/1 (read as `context.rex_w`, which
    the prefix decoder sets for REX as well as VEX), and `OSZ_Prefix` when a `66` prefix is present;
    each form raises #UD under the condition that selects another, which is how the encoder's choice
    among `MOVSX_GPR16_MEMw`, `MOVSX_GPR32_MEMw_0` and `MOVSX_GPR64_MEMw_0` is checked.
- `step`
  - **What it replaces:** The spec's `Step` loop body
  - **Notes:** Resets `Branch_Taken` and the default error code, runs the form, commits
    `RIP := Next_IP` unless the form branched
- `Repeat_String_Operation` (`St.repeatString`)
  - **What it replaces:** Unpublished state
  - **Notes:** Set by a `rep` string form while iterations remain; read only by `repeatForm`
- `Get_Repeat_String_Stride`
  - **What it replaces:** Published as a signature only
  - **Notes:** How many of the `count` remaining iterations one step of a `rep` string form runs:
    UNSPECIFIED in 1..`count` (any 64-bit value modulo `count`, plus one, which reaches every value
    since `count < 2^64`).
    The spec calls it only with `count ≠ 0`; with `count ≤ 0` it is a spec failure.
    Its `<definition>` metadata (`manifest.OVERRIDE_USES`) names what its unpublished code reads
    (fast-string enabling, `RF` handling), none of which the model keeps
- `repeatForm`, `repeatLoop`
  - **What it replaces:** The string-repeat part of the spec's `Step`
  - **Notes:** See "String repeat" below
- `repeatFormErrata`, `repZeroCount32`
  - **What it replaces:** An errata override, then `repeatForm`
  - **Notes:** See "Errata overrides" below
- `Isa.unreachable`
  - **What it replaces:** `Std::Unreachable`
  - **Notes:** A spec failure
- `CR4_Type.OSXMMEXCPT`
  - **What it replaces:** Unpublished bitfield layout
  - **Notes:** Bit 10 (SDM Vol. 3A, 2.5).
    Read by `FP::Check_Exceptions` only on an unmasked SIMD floating-point exception
- `Clear_Debug_Traps`
  - **What it replaces:** Spec definition (debug-trap state, not modelled)
  - **Notes:** Fails.
    `FP::Check_Exceptions` reaches it only on the way to raising an unmasked SIMD floating-point
    exception, which the MXCSR clause of `Rel` (all exceptions masked, GAP-12) rules out
- `FP::Get_DAZ`, `FP::Get_FTZ` (`FP_Get_DAZ`, `FP_Get_FTZ`)
  - **What it replaces:** Spec definitions
  - **Notes:** The spec's code (`MXCSR.DAZ == 1`, `MXCSR.FTZ == 1`) for every size but 16; size 16
    reads `MXCSR.DAZ16`/`FTZ16`, whose bit positions the spec does not publish, and fails
- The IEEE 754 library: the types `Rounding_Mode`, `RoundingContext`, `UFloat`, `PFloat`;
  `IEEE754Context`, `PFloat(x, ctx)` (`pfloatOf`), `PFloatUnpack`, `ContextZero`, `FP::Pack`
  (`UFloat.pack`), `UFloatIsNaN`, `UFloatIsSNaN`, `UFloatIsInfinite`, `UFloatIsZero`,
  `UFloatIsSubnormal`, `UFloatIsInexact`, `UFloatRound`, `UFloatAdd`, `UFloatSub`, `UFloatMul`,
  `UFloatDiv`
  - **What it replaces:** Unpublished (`FP::Pack` is a bare signature; the rest are not declared at
    all)
  - **Notes:** See "Floating point" below

Where the environment meets something it does not model, it fails (`Outcome.fail`), which no
refinement proof can discharge, rather than guessing a behaviour.

`Inv` (`Statement.lean`) rules out the states in which the theorems would meet such a failure or a
feature Kraken lacks.
Since the memory path became the spec's own it no longer assumes linear-address masking (LAM) is
off: masking is the identity on the low addresses `Rel.memLow` requires, and at CPL 3 LASS allows
them, both proved over the spec's code (`lam_low`, `Check_LASS_Violation_run`).
It now assumes instead that no data breakpoint is enabled (`noBreakpoints`) and that `SS` is the
stack segment (`dataSegs`).

Processor features are per instruction.
`Inv σ F` takes a set of features `F` (`Features.lean`), and `MatchesSDM i` holds for every `F` with
`i.features ≤ F`, so each theorem assumes only the features its instruction needs (GAP-4).
`Instr.features` is ours, on Kraken's side, and trusted: an instruction given too few features would
have a theorem that its proof cannot discharge, not a wrong one, but one given too many would assume
more of the processor than it needs.
Four features exist.
With `avx512` (every VEX and EVEX vector instruction), `Inv` assumes `CR4.OSXSAVE` and `XCR0` bits
0, 1, 2, 5, 6 and 7: the spec's VEX and EVEX forms raise #UD unless `CR4.OSXSAVE` and `XCR0.AVX` are
set, and its `Write_XMM`/`Write_YMM` clear a register's upper bits only up to what `XCR0` enables,
while Kraken always clears them to bit 511, VEX writes included.
With `sha` (`sha256*`), `CPUID.SHA`; with `adx` (`adcx`, `adox`), `CPUID.ADX`; with `bmi2` (`mulx`,
`rorx`, `shlx`, `shrx`, `sarx`, `bzhi`, `pdep`, `pext`, VEX-encoded but on general-purpose
registers, whose forms check neither `CR4.OSXSAVE` nor `XCR0`), `CPUID.BMI2`; with `bmi1` (`tzcnt`,
`andn`, `bextr`, `blsi`, `blsmsk`, `blsr`), `CPUID.BMI1`; with `lzcnt` (`lzcnt`), `CPUID.LZCNT`.
Legacy and SSE instructions need neither, so their theorems hold on any processor in the
environment.
The spec checks no `CPUID` bit for SSE2, SSSE3, SSE4.1, AVX, AVX2 or AVX-512F/VL (only `CR4` and
`XCR0`, by name), so the theorems also assume, without saying so in `Inv`, a processor that has
those extensions; SHA, ADX, BMI1, BMI2 and LZCNT are the extensions the spec checks among those in
scope.
`Inv.sse` (SSE enabled) stays an unconditional clause: every processor in scope has SSE, and it
costs no theorem anything.

A step must keep `St.fixed` (code, `CR4`, `XCR0`, `CPUID.SHA`, `CPUID.ADX`, `CPUID.BMI2`,
`CPUID.BMI1`, `CPUID.LZCNT`), which `SoundFor` states; that is how a proof made without features
(`Inv σ {}`) gives one for every `F` (`MatchesSDM.ofBase`, `Proofs/Glue.lean`), so legacy proofs
never mention features.

### Floating point

`FP::Arithmetic`, `FP::Unpack`, `FP::Rounding_Context`, `FP::Decode_Rounding_Mode`,
`FP::Check_Exceptions` and `FP::Prioritize_Exceptions` are translated.
What they call is Intel's unpublished IEEE 754 library, modelled in `Env.lean` ("Floating point")
for **IEEE 754 binary32, round-to-nearest-even, no flushing of subnormals** (no DAZ, no FTZ).
Any other format (`IEEE754Context(E, N)` with `(E, N) ≠ (8, 32)`), rounding mode or flushing fails,
as do `UFloatMul` and `UFloatDiv`.
The translator emits the parameterised types `UFloat(E, N)` and `RoundingContext(E, N)` without
their arguments (`manifest.PARAMETERISED_TYPES`): the format is fixed by `IEEE754Context`, the only
constructor of a context.

A `UFloat` is a binary32 encoding (`bits`), which keeps a NaN's sign and payload, with the flags of
the operation that produced it.
Correspondence, function by function:

- `PFloat(x, ctx)`, `PFloatUnpack(px)`
  - **Model:** The encoding itself; `x` must be 32 bits
  - **Claim:** Unpacking loses nothing; `FP::Unpack`'s DAZ branch is translated
- `ContextZero(ctx, s)`
  - **Model:** `±0` with sign `s`
  - **Claim:** Definition
- `FP::Pack(u)`
  - **Model:** `u.bits`
  - **Claim:** The value is already a binary32 encoding
- `u.isnan`, `u.isinf`, `u.sign`, `UFloatIsNaN`, `UFloatIsInfinite`, `UFloatIsZero`,
  `UFloatIsSubnormal`, `UFloatIsSNaN`
  - **Model:** IEEE 754 binary32 bit patterns (exponent field all ones or zero, fraction zero or
    not; an SNaN has fraction bit 22 clear)
  - **Claim:** Definitions.
    `toFloat32_isNaN` (`Proofs/Fp.lean`) proves that the NaN pattern is Lean's `Float32.isNaN`,
    which Kraken uses
- `UFloatRound(u, ctx)`
  - **Model:** A NaN is quieted: bit 22 set, sign and payload kept.
    Any other value is a binary32 value already, so it is returned unchanged and exact (and the call
    fails outside round-to-nearest-even without flushing)
  - **Claim:** `FP::Arithmetic` calls it only on a NaN operand.
    SDM Vol. 1, 4.8.3.5 and Table 4-7: an SNaN operand is returned as a QNaN; with two NaN operands
    an SSE instruction returns the first
- `UFloatAdd(x, y, ctx)`, `UFloatSub` (`roundedOp`)
  - **Model:** The result bits are Lean core's `Float32.add`/`sub` (`Float.Model`, IEEE 754 binary32
    with round-to-nearest-even), except that a NaN result, which only `∞ − ∞` can give since NaN
    operands never get here, is the default NaN `0xFFC00000` ("QNaN floating-point indefinite", SDM
    Vol. 1, 4.8.3.7) with `invalid` set
  - **Claim:** Trusted: Lean's model is IEEE 754.
    `roundedOp_bits` proves the bits are exactly Kraken's `sseBinOp` result for every pair of
    non-NaN encodings, and `FP_Arithmetic_run` (`Proofs/Addps.lean`) that the translated
    `FP::Arithmetic` returns `sseBinOp`'s result for every pair of encodings, NaNs included.
    Kraken uses the same `Float32`, so these say the two sides agree, not that either is IEEE 754
- `ur.invalid`
  - **Model:** Set only for `∞ − ∞` (`∞ + −∞`)
  - **Claim:** IEEE 754 7.2 for addition and subtraction; SNaN operands are counted by
    `FP::Arithmetic` itself (`UFloatIsSNaN`)
- `ur.overflow`
  - **Model:** The result is infinite and neither operand is
  - **Claim:** With round-to-nearest-even, a finite exact value rounds to `±∞` exactly when, rounded
    with an unbounded exponent range, it exceeds the largest finite value (IEEE 754 7.4);
    `ur.inexact` is then set too, as the spec's comment on `UFloatRoundFinalize` says
- `ur.inexact`
  - **Model:** `f32Scaled(result) ≠ s`, where `s` is the exact sum or difference of the operands as
    an integer multiple of `2^-149`; or overflow; never with an infinite operand
  - **Claim:** Every finite binary32 value is `f32Scaled(b) · 2^-149` exactly (`f32Scaled`:
    `(1.f) · 2^(e-127)` is `(f + 2^23) · 2^(e-1) · 2^-149`, and a subnormal is `f · 2^-149`), so the
    exact sum of two is `s · 2^-149`, and a finite result is exact iff it equals that
- `ur.underflow`
  - **Model:** Inexact and tiny (`|s| < 2^23`, i.e. the exact value below `2^-126`)
  - **Claim:** Never true for addition or subtraction: a tiny exact sum of binary32 values is a
    multiple of `2^-149` below `2^-126`, which is a subnormal, so it is exact.
    So tininess before or after rounding (x86 detects it after) makes no difference here
- `ur.inexact_significand`
  - **Model:** `|s|` needs more than 24 significant bits
  - **Claim:** The precision lost with an unbounded exponent range.
    `FP::Arithmetic` reads it only when overflow or underflow is unmasked, which `Rel` excludes
- `UFloatIsInexact(u)`
  - **Model:** `u.inexact`
  - **Claim:** Definition
- `Rounding_Mode`, its four constants
  - **Model:** An enumeration (`manifest.PURE`)
  - **Claim:** `FP::Decode_Rounding_Mode` is translated

How the flags were checked.
The bit results are proved equal to Kraken's for all inputs, but the flags are not proved against an
independent definition of IEEE 754.
Instead:
- Kernel-evaluated spot checks (`Proofs/Fp.lean`, `decide +kernel`, standard axioms only) of results
  and flags: ties to even in both directions, exact sums, subnormal sums (including subnormal +
  subnormal = smallest normal, and cancellation to `+0`), signed zeros, overflow to `±∞` (including
  the tie at the top of the range, which rounds to `2^128`), a sum just below the overflow boundary,
  `∞ + 1`, `∞ − ∞`, `∞ + −∞`, QNaN and SNaN operands in either position.
- Hardware comparison (2026-12-05, not in the repo, not rerun by the build): 400,000 `addss`/`subss`
  cases on an AMD x86-64 machine with MXCSR = `0x1F80`, operands drawn from edge values (zeros,
  smallest and largest subnormal and normal, `±1`, `±∞`, ties), values near them, subnormals,
  near-cancelling pairs and random encodings.
  For each, the translated `FP::Arithmetic` (run with `lake env lean --run`) gave the same result
  bits and the same six exception flags as the processor's result and MXCSR status bits: 0
  mismatches.
  `lean --run` may evaluate `Float32` with its compiled implementation (the host's own arithmetic)
  rather than the kernel's model, so what this run checks is the flag derivation and the NaN
  handling around the sum; that the model's sum is IEEE 754's rests on Lean core and the spot checks
  above.
  The cases raised PE 272,148 times, DE 85,346, IE 9,843 (SNaN operands and `∞ − ∞`) and OE 3,486;
  13,368 had a NaN operand, 19,398 a subnormal result and 17,463 an infinite one.
  No case raised UE or ZE, which addition and subtraction cannot with UE masked.
  The first run of the comparison found a translator bug (a bitfield-typed variable started with
  width 0, so every flag `FP::Arithmetic` set was lost), fixed before the run reported here.

## `Statement.lean` and `Features.lean`: the statement

Every definition here is hand-written and is what the theorems mean; a mistake in one makes them say
something else.
Each, with what it stands for:

- `Reg64.fin`, `RegMm.fin` (from `Reg64.num`, `RegMm.num` in `Encode.lean`)
  - **Stands for:** Kraken's register to the spec's register-file slot
  - **Notes:** Encoding order (`rax` 0, `rcx` 1, … `r15` 15; `mm0` … `mm31` in order).
    The encoder uses the same numbers, so the proofs alone would not notice a consistent mistake;
    `bugfinders/KrakenSDM/tool/check-encodings.py` checks the encoder's register numbers against the
    assembler's
- `flagsOf`
  - **Stands for:** Kraken's six status flags as `RFLAGS` bits
  - **Notes:** CF 0, PF 2, AF 4, ZF 6, SF 7, OF 11 (SDM Vol. 1, 3.4.3)
- `Low`
  - **Stands for:** User-space address
  - **Notes:** Below 2^47: canonical under 4- and 5-level paging.
    Used for `Rel.memLow`, `Placed.low` and `SoundFor`'s user-space condition (GAP-1)
- `Cs64`, `Inv`
  - **Stands for:** The environment: 64-bit user mode under an operating system
  - **Notes:** One clause per assumption, each with its reason: `longMode`, `paging`, `cs64`,
    `user`, `dataSegs` (GAP-2), `noAlignmentCheck` (GAP-7), `sse` (GAP-4), `noBreakpoints`, `noCet`
    (GAP-5), and the feature clauses `avx512`, `sha`, `adx`, `bmi2`, `bmi1`, `lzcnt`, each assumed
    only when `F` has the feature (GAP-4)
- `Spec.St.fixed`
  - **Stands for:** What no instruction in scope changes
  - **Notes:** The code and the state the feature clauses read (`CR4`, `XCR0`, `CPUID.SHA`,
    `CPUID.ADX`, `CPUID.BMI2`, `CPUID.BMI1`, `CPUID.LZCNT`); `SoundFor` requires a step to keep it
- `mxcsrOf`
  - **Stands for:** Kraken's implicit `MXCSR`
  - **Notes:** `0x1F80` for every state; Kraken has no `MXCSR` (GAP-12)
- `Rel`
  - **Stands for:** The spec state looks like Kraken's
  - **Notes:** `gpr`, `zmm`, `flags`, `df`, `pc`, `mem` (the spec's present memory is Kraken's
    `dmem`), `memLow`, `mxcsr` (bits 6 to 15 only, GAP-12).
    Everything else in `St` is constrained only by `Inv`
- `Placed`
  - **Stands for:** The encoding's bytes are in code memory at the instruction's address
  - **Notes:** Its length is `p`'s, and it lies below 2^47
- `Kraken.run`
  - **Stands for:** One Kraken step of `i` at `p`
  - **Notes:** `Instr.interp`, falling through to `p.upper` or jumping
- `decodeForm`, `Sdm.run`
  - **Stands for:** The spec's decoder and `Step`
  - **Notes:** See `decodeForm` and `step` in the list above (`Env.lean`)
- `Setting`, `SoundFor`, `SoundWrtSDM`, `CompleteFor`, `CompleteWrtSDM`, `MatchesSDM`
  - **Stands for:** The claims
  - **Notes:** `MatchesSDM i` is soundness, and completeness unless `Imprecise i`, for every
    `F ≥ i.features`
- `imprecise`, `Imprecise`
  - **Stands for:** Instructions claimed sound only
  - **Notes:** See "Known imprecision" below
- `Instr.excluded`
  - **Stands for:** Instructions the encoder accepts with no theorem
  - **Notes:** The headline `kraken_matches_sdm` assumes `i.excluded = false`.
    Each entry names its `GAPS.md` entry and Kraken issue; today `addr32 rep movs`/`stos` (GAP-14,
    kraken#252)
- `Placeable`
  - **Stands for:** The theorems about `i` are not vacuous
  - **Notes:** Some length `n` such that, wherever `i` starts, if it is in scope and encodable with
    its constants valued for `n` bytes, the encoder gives an encoding of `n` bytes.
    It quantifies over `encode` and `Instr.inScope`/`isEncodable` too
- `Features`, its `≤`, `Features.all`
  - **Stands for:** Sets of processor features (`avx512`, `sha`, `adx`, `bmi2`, `bmi1`, `lzcnt`)
- `Instr.features`, `AvxOperation.features`
  - **Stands for:** The features each instruction needs
  - **Notes:** Ours, on Kraken's side (GAP-4): `adx` for `adcx`/`adox`, `bmi2` for `mulx`, `rorx`,
    `shlx`, `shrx`, `sarx`, `bzhi`, `pdep` and `pext`, `bmi1` for `tzcnt`, `andn`, `bextr`, `blsi`,
    `blsmsk` and `blsr`, `lzcnt` for `lzcnt`, `sha` for `sha256*`, `avx512` for every VEX and EVEX
    vector instruction, none otherwise.
    Too few makes a theorem unprovable, not wrong; too many makes it assume more than needed

The headline is `kraken_matches_sdm : i.excluded = false → MatchesSDM i ∧ Placeable i`
(`Proofs/Headline.lean`).
It holds vacuously outside the encoder's scope, so its scope is `Instr.inScope`/`AddrExpr.inScope`
and `Instr.isEncodable` (`Encodable.lean`, see below).
`Instr.proved` (`Coverage.lean`) is a proof detail: the shapes `proved_matches` covers, which
`proved_of_encodable` shows include every encodable instruction outside `Instr.excluded`.
`opCoverage`/`avxCoverage` are documentation, checked only to list Kraken's constructors.
`FormSimp.lean` declares the simp set `form_encoding`, whose lemmas are generated `rfl` proofs, so
nothing in it is trusted.

## `Encode.lean`: the instruction-to-form map

`encode` maps a Kraken `Instr` to the bytes and the form that decodes them.
The theorems quantify over its results, so it is part of what they mean.
It makes three claims, checked in different ways:

- The bytes are an encoding of the instruction
  - **Checked by:** `bugfinders/KrakenSDM/tool/check-encodings.py`: with its labels at the addresses
    the encoder assumed, the GNU assembler and linker's encoding is among them, and each one
    disassembles to the same instruction; an instruction the encoder rejects (a value out of range
    for its slot) the toolchain rejects too, rather than truncating it.
    Not proved.
- The form, given the decode fields, behaves like the instruction
  - **Checked by:** The proofs (`SoundWrtSDM`, `CompleteWrtSDM`) and the differential run.
- The bytes decode to that form
  - **Checked by:** Proved for the prefixes, and checked against the form's encoding string for the
    opcode and ModRM bytes: `Sdm.run` decodes the bytes in code memory with `decodeForm`, which
    fails if they are not the form's, and `Sdm.run_eq` (`Proofs/DecodeRun.lean`) proves it succeeds
    for every encoding the encoder produces of an instruction with 64-bit addresses (`Instr.addr64`,
    every instruction `Instr.proved` admits), with the fields the per-form proofs use.
    `Sdm.run_eqA` proves the same for every legacy encoding at either address size, with a `67`
    (`Enc.decodeA`), which the proofs at a 32-bit address size use; `Sdm.run_eq_vexA` and
    `Sdm.run_eq_evexA` (`Proofs/DecodeVex.lean`, `Proofs/DecodeEvex.lean`) do it for VEX and EVEX
    encodings with or without a `67` (`Enc.decodeVA`, `Enc.decodeEA`).
    What remains trusted is that the encoding string and operand kind identify the form, which is
    what the unpublished opcode tables would say.
    The check leaves undistinguished some forms with identical encoding strings: each `Jcc` form and
    its `_1` twin (`JZ_RELBRb_0` and `JZ_RELBRb_1`, ...), and MOV's, MOVSX's and MOVZX's numbered
    memory variants (`MOV_MEMv_GPRv_1` to `_4`, ...), whose generated code is identical up to
    exception conditions the encoder's prefixes do not meet; and
    `JCXZ_RELBRb`/`JECXZ_RELBRb_1`/`JRCXZ_RELBRb` (all `E3 cb`, chosen by address size), of which
    the encoder emits `JRCXZ_RELBRb` at a 64-bit address size and `JECXZ_RELBRb_1` with a `67` at a
    32-bit one (never `JCXZ`, which has no encoding in 64-bit mode); the generated code of the two
    is identical, each passing the decoded address size to `Instr_JCXZ`, so the choice between them
    does not matter.
    The encoder uses the `_1` (or `_0`) variant.

Kraken's `nop` is the one-byte `90` (`NOP_90`); sized NOPs are directives since kraken#381, so no
row sets `Fields.seg` or `Fields.osz2` or uses `Place.rmBytes`, which served the multi-byte NOPs
`0F 1F /0` with their `2E` and second `66` padding.
The only rows with a `67` (`Fields.asz`, `Row.withAsz`) are those at a 32-bit address size: `movs`
and `stos`, and the others' rows at 64 bits with a `67` (`rows32`), as GNU as emits it, before every
other prefix, including before a VEX or EVEX prefix (`Fields.aszBytes`:
`addr32 vmovdqu (%eax), %xmm1` is `67 C5 FA 6F 08`, `addr32 vmovdqu32 (%eax), %zmm1` is
`67 62 F1 7E 48 6F 08`).

Reviewing it: an instruction's encodings are its rows (`aluRows`, `mulRows`, `movRows`, `movxRows`,
...), each a form, its operand places, and whether it carries `66` and `REX.W` (`row`, or `row64`
for the forms that default to 64 bits, `row0` for those whose size the width does not choose).
The opcode bytes, `/digit`, a mandatory `66` and the operand size the decoder reports all come from
the form's encoding string (`formRow`), so what remains to check against the SDM's opcode table is
the choice of form; `rows_ok` proves the rest consistent with `decodeForm`.
Operands are encoded by the shared `Place.apply` and `memFields`.
The ALU operations share `aluRows`, which takes each one's form names from an `AluOp` (`AluOp.add`,
`AluOp.sub`, ...); those tables are what to check.

EVEX rows (`evexRow`) set `Fields.evex`, which replaces the legacy prefixes and REX by the four
bytes `62 P0 P1 P2` (`Fields.evexBytes`): `R`, `X`, `B`, `R'` inverted from the register numbers'
bits 3 and 4 (an `r/m` register's bit 4 goes in `EVEX.X`, as the SDM's `Calculate_RM` reads it),
`mmm` from the form's map, `W` and `L'L` from its encoding string, `pp` from its mandatory prefix,
`vvvv`/`V'` inverted, and always `U = 1`, `z = 0`, `b = 0`, `aaa = 0` (no masking, broadcast or
rounding).
Their memory operands use the compressed displacement (`Place.rmMemN`, `memFieldsN`): an 8-bit
displacement is scaled by the form's `FormEncoding.disp8n`.
EVEX rows exist for the instructions Kraken can only encode with EVEX (`vmovdqu32`, `vmovdqa32`,
`vpternlogd`, `vpternlogq`, `vprord`, `vprorq`, `vpermi2b`, `vpermi2w`, `vpermi2d`, `vpermi2q`,
`vinserti64x4`, `vpermb`, `vpermw`, `vpermq`; the spec's VEX forms of `vpermi2*`, `vpermb`, `vpermw`
and the vector-index `vpermq` are AVX10's, which assemblers do not emit) and, for `vmovdqu`,
`vmovups`, `vmovaps`, `vmovdqa`, `vmovd`, `vmovq`, `vpaddd`, `vpsrld`, `vpsll`, `vpsrl`, `vpshufb`,
`vpunpckl`, `vpunpckh`, `vshufps`, `vpclmulqdq` and `vpermd` (ymm only), only for the shapes VEX
does not reach (zmm, a register from 16 to 31, or a shift's memory source: `vmovupsRows`,
`vmovapsRows`, `vmovdqaRows`, `vmovInRows`, `vmovOutRows`, `vmovqRows`, `vpadddRows`, `vpsrldRows`,
`vshiftRows`, `avx3Rows`), so every VEX-encodable shape keeps its single VEX encoding, the one
assemblers emit.
`vmovdqa` and `vmovdqu` there are encoded as `vmovdqa32` and `vmovdqu32` (Kraken's printers print
`vmovdqa`/`vmovdqu`, which GNU as rejects there: GAP-16).
As with the other rows, `bugfinders/KrakenSDM/tool/check-encodings.py` checks the bytes against the
GNU assembler's.

The proofs about `add`, `adc`, `sub`, `sbb`, `and`, `or` and `xor` are stated once over `Alu`
(`Proofs/Alu.lean`).
That adds nothing to trust: the `alu_form` command derives each form's code with the operation
abstracted, and every `Alu` instance proves, by `rfl`, that each generated form is that code at its
own operation, and that its forms' encoding strings follow the opcode-base and `/digit` pattern the
shared proofs assume (`AluOp.Encodings`).

Constants: the encoder writes the value of each constant, which the theorems take from Kraken's own
evaluation (`ConstExpr.interp!`, which the statement calls directly) under Kraken's labels at the
instruction's address; an unresolved label has Kraken's opaque value `unresolvedLabel`, and the
theorems hold for whatever value that is.
So any `ConstExpr` anywhere a constant may appear is covered, and the trusted part is only that the
toolchain writes the same value: checked by `bugfinders/KrakenSDM/tool/check-encodings.py` on every
shape (literal; label; label plus literal; difference of labels, alone or nested; label minus either
end of the instruction; the end minus a label; either end alone), in every slot, `rip`-relative
displacements included, with labels placed so that the values cover the slot's range and its edges.
Labels are defined relative to the start of the instruction, so that a value depending on an address
goes through a relocation the linker resolves and range-checks, and a difference of labels is
resolved by the assembler.
A displacement may be encoded in its shortest form or in 32 bits; the toolchain uses 32 bits for a
constant it cannot compute when it picks the encoding (one naming a label defined later), and the
shortest form for one it can.

What the check does not show:

- The text it assembles is not Kraken's printed text.
  Each constant is written as a symbol defined by the constant's expression, fully parenthesized,
  with the ends of the instruction as labels around it.
  Kraken's printers differ in two ways, neither visible to the theorems, which never go through
  text: they spell both ends `.`, which the assembler reads as the start (GAP-8), and print
  `L-(M-4)` as `L-M-4`.
- One toolchain path is narrower than the encoder: a label used as a 32-bit operation's immediate is
  an `R_X86_64_32` relocation, which `ld` accepts for unsigned values only, while the assembler (and
  the encoder) also accept negative ones down to -2^31, with the same bytes.
  That only means the theorems cover a few encodings this path never produces.
  The check then defines every symbol as its number instead, and counts the case.
- GNU as checks an immediate's range when it parses the instruction only if the value is known then.
  For the count of `shl`, `shr`, `sar`, `rcl` and `rcr` at 16 bits and wider, `shld`, `shrd`, the
  packed shifts (`psll`, `psrl`, `vpsll`, `vpsrl`) and `palignr` it then takes 0 to 255 only: it
  rejects a negative literal (`shrq $-1, %rax`, "operand type mismatch"), and a symbol defined
  before the instruction with a negative value.
  A symbol defined after it, as for any constant derived from a later label, it accepts with any
  value and truncates to the low byte without a warning (`shrq $C, %rax` with `.set C, -1` after is
  `48 c1 e8 ff`; `C = -129` gives `7f`).
  The encoder follows the symbolic path, as the check writes every constant (`C{n}`): an 8-bit
  immediate from -128 to 255 for every family (`imm8Ok` and the shift-count arms of
  `Instr.isEncodable`), the same bytes and the same meaning on both sides (the spec reads the
  immediate byte, Kraken masks the count).
  Values below -128 or above 255 it rejects, where GNU as truncates them.
  `check-encodings.py --source fuzz --literal-imms` writes immediates as literals instead, and
  counts the instructions GNU as rejects only as a literal apart.
- The instructions it checks come from two generators
  (`bugfinders/KrakenSDM/tool/check-encodings.py --source own|fuzz`): the differential test's, and
  Kraken's fuzzer's, which draws any operands and constants for every constructor.
  A shape neither draws is unchecked.
- For an encoding of one length, the toolchain may pick another (a long displacement for a constant
  it could not compute); length-dependent constants then differ, and the check compares that
  encoding with the toolchain's under numeric definitions, which fix the values.

What it does not encode is not trusted: `Encodable.lean` says in Kraken's terms which instructions
are in scope (`Instr.inScope`) and which an assembler accepts (`Instr.isEncodable`: no two memory
operands, no index `rsp`, no `ah`..`dh` beside a REX prefix, immediates and displacements that fit),
and `Proofs/Encodable.lean` proves the encoder produces an encoding exactly when both hold.
Those two predicates are what a reviewer checks against the SDM's operand rules, instead of the
encoder's failure paths.

A constant can depend on the instruction's own length (`after_current_instruction`), and `Placed`
needs the encoding to have the length that valued it.
`Placeable i` (in `Statement.lean`) says some length is consistent wherever `i` starts, and
`kraken_matches_sdm` proves it for every instruction outside `Instr.excluded`: through
`proved_matches`, by the per-family `*_placeable` theorems, from the shared lemmas of
`Proofs/Placeable.lean` (for a form with a constant whose length depends on its value, the length of
one fixed choice, such as `jcc`'s `rel32` form or a 32-bit displacement).
With `witness_ok`, every hypothesis of the theorems can then be met.

Scope today: every memory operand with a ModRM encoding (base register or none, optional index, or
`rip`), with a displacement that fits in 32 bits, and `mov` between the accumulator and any 64-bit
absolute address (`moffs`, `A0`-`A3`); 64-bit address size; `movs` and `stos` also at a 32-bit
address size (`67`; with `rep` tested, not proved, GAP-14), and the instructions with a `rows32` arm
in `rows` with a memory operand naming a register (`AddrExpr.inScope32`; not `rip` or an absolute
address).

## String repeat

A `rep` string form (`REP_MOVSB_0` and the like) runs at most `Get_Repeat_String_Stride` iterations
and sets `Repeat_String_Operation` if the count register is not yet zero.
The spec's `Step` then leaves `RIP` alone, so the next `Step` decodes and runs the same instruction
again, until the flag is clear.
The model runs this inside one `step` instead: the translator wraps each form that writes
`Repeat_String_Operation` as `repeatForm (2 ^ address_size) body`, which clears the flag (as it is
between instructions), runs the body, and runs it again while the flag is set.
Interrupts and other events between iterations are out of scope.
What this relies on:

- **The same decode.** Each re-run uses the first run's decoder outputs.
  Decoding (`decodeForm`) reads `St.code`, `RIP`, `DS` and state that `Inv` fixes, and the string
  forms write none of these: `RIP` is unchanged while the flag is set (the forms write only
  `Next_IP`), and a write never changes `St.code` (see "Code memory").
  Proved: `rep_redecode` (`Proofs/String.lean`) shows that from every state a pass of the loop
  reaches, `decodeForm` returns the first decode's outputs.
- **Faults mid-loop.** If an iteration faults, the spec's `Step` delivers the exception with the
  earlier iterations' updates to memory and to `RCX`, `RSI` and `RDI` in place and `RIP` still at
  the instruction (it never moved), so that the instruction can resume.
  The model keeps this order: the earlier iterations' updates are made, the fault comes from the
  faulting iteration's access, and `RIP` is not written.
  But an exception (`Outcome.exc`) carries no state, for every instruction, so the partial updates
  are not observable: no theorem says anything about the state after an exception (soundness
  requires that nothing faults, and completeness is vacuous when the spec faults).
- **The per-`Step` resets.** The spec's `Step` resets `Branch_Taken` and the default error code
  before every iteration; `repeatForm` runs inside one `step`, which resets them once.
  They are unobservable here: no string form writes `Branch_Taken` (only branches do, through
  `Branch_Near`), and no translated code writes the default error code, so both still hold their
  reset values at each re-run (`RGood` carries `branchTaken = false` through the proofs).
- **Fuel.** `repeatLoop` fails (a spec failure, which no proof can discharge) after
  `2 ^ address_size` runs.
  Proved unreachable: `repeatLoop_fuel` (`Proofs/String.lean`) shows that from any state related to
  Kraken's with a count below the fuel, which `2 ^ 64` always is, the outcome is the same with any
  more fuel.
  Every normal return of a pass that leaves the flag set has a smaller count (`pass_ok`), whether or
  not Kraken's run faults.
- **Which forms are wrapped.** `lean_emit.repeats` wraps a form exactly when its code assigns
  `Repeat_String_Operation`, and fails the translation unless those are exactly the `REP_` forms, or
  if a function other than a form assigns it.

## Code memory

`St.code` and `St.mem` are separate maps, as Kraken's code and `dmem` are.
The model does not represent self-modifying code or reading instruction bytes as data: a write never
changes `St.code` (soundness theorems state `σ'.code = σ.code`), and Kraken's `require_exec_access`
and `require_write_access` effects, which a client can use to keep the two apart, are ignored by
`Kraken.Effects.All` and so by the theorems.

## Proof dependencies on Kraken internals

`Proofs/Memory.lean` uses `import all Kraken.Mem` to unfold `Mem.loadBytes` and `Mem.loadInt`, which
Kraken does not expose.
This trusts nothing new, but a change to those definitions can break the proofs.

## Known imprecision (`imprecise`)

Instructions for which only soundness is claimed (`Statement.lean`, `imprecise`; `RATCHET.md`).
Each weakens the headline for that instruction and is temporary.

- **`shl` and `shr` at 8 and 16 bits, every form, at any address size** (AeneasVerif/kraken#302).
  With a masked count of at least the operand size, Kraken leaves CF undefined; the spec defines it
  as the last bit shifted out, and hardware agrees (Intel N200, i7-7700K and Zen 3 all had 0
  mismatches against the spec over 1128 cases).
  Remove the entries when Kraken defines CF there.

## Errata overrides

Places where the spec model is deliberately weakened because real processors differ from the SDM
(see `RATCHET.md`, "Hardware divergence").
Each entry names the function or form, the value made unspecified (or the set of values allowed),
the vendor and processor on which each behaviour was seen (other vendors' processors are in scope,
so an entry may cover behaviour no Intel processor shows), and the evidence (a three-way fuzzing
result or a documented erratum).
The headline claims agreement with the SDM as amended by these entries.

- **Zero-count `rep movs`/`rep stos` at a 32-bit address size** (`repZeroCount32`, applied by
  `repeatFormErrata` to every `REP_MOVS*`/`REP_STOS*` form; `Env.lean`).
  The SDM: with `RCX[31:0]` zero the form writes no register.
  Allowed instead, as an UNSPECIFIED choice of exactly three outcomes:
  - nothing written: AMD (a Zen 5 processor, kraken PR #247; a Zen 3 processor,
    `probes/rep-addr32-zero.c`; AMD per Linux KVM commit 428e3d08574b);
  - `RCX` written back as a 32-bit register (upper half cleared): older Intel processors (KVM commit
    428e3d08574b; not observed directly);
  - `RCX` and the instruction's pointer registers (`RSI` and `RDI` for `movs`, `RDI` for `stos`)
    written back so: recent Intel processors (KVM commit 428e3d08574b), the GitHub CI runner (CPU
    model unknown, kraken PR #247), and an Intel Core i7-7700K and an Intel N200
    (`probes/rep-addr32-zero.c`).

  Any other count or address size is unchanged.
  The override runs before the form rather than in its zero-count branch; the form then writes only
  `Next_IP` and the flag, so this changes only the order relative to the form's own faults (a `LOCK`
  or `REX2` prefix, neither of which the encoder emits).
  Kraken lacks the second outcome, so it is unsound here until kraken#252 (`GAPS.md`, GAP-14).

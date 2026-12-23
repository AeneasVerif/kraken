module

/-
  Round-trip tests for the AArch64 printer: `parse (print p) = .ok p` for programs
  `p` produced by `parse`.
-/

import Kraken.AArch64.Parser
meta import Kraken.AArch64.Parser
import Kraken.AArch64.Print
meta import Kraken.AArch64.Print

open Lean Meta Kraken.AArch64 Kraken.AArch64.Parser Kraken.Parser

/-- `s` parses, and printing the result then re-parsing gives the same program. -/
def roundtrips (s : String) : MetaM Bool := do
  let p ← Meta.parse s
  let p' ← Meta.parse (print p)
  return p' == p

/-- One line per `Operation` constructor and operand form. -/
def corpus : List String := [
  -- loads and stores, all widths and addressing modes
  "ldr x0, [sp]", "ldr w1, [x2, #12]", "ldr x3, [sp, #-16]!", "ldr x4, [x5], #8",
  "ldr x0, [x1, x2, lsl #3]", "ldr x0, [x1, x2, sxtx #0]", "ldr w0, [x1, w2, uxtw #2]",
  "ldr x0, [x1, w2, sxtw #3]", "ldr x0, [x1, #:lo12:sym]", "ldr x0, sym", "ldr x0, =42",
  "str x0, [sp, #16]", "str w1, [x2, #-8]!", "str x3, [x4], #16",
  "ldur x0, [x1, #-8]", "stur w2, [x3, #13]",
  "ldp x0, x1, [sp, #16]", "ldp w2, w3, [x4, #-16]!", "stp x5, x6, [sp], #32",
  "ldrb w0, [x1, #5]", "ldurb w0, [x1, #-5]", "strb w0, [x1, #10]", "sturb w0, [x1, #-10]",
  "ldrsb w0, [x1, #5]", "ldrsb x0, [x1, #5]", "ldursb x0, [x1, #-5]",
  "ldrh w0, [x1, #6]", "ldurh w0, [x1, #-6]", "strh w0, [x1, #8]", "sturh w0, [x1, #-8]",
  "ldrsh w0, [x1, #6]", "ldrsh x0, [x1, #6]", "ldursh x0, [x1, #-6]",
  "ldrsw x0, [x1, #8]", "ldrsw x0, sym", "ldursw x0, [x1, #-8]", "ldpsw x0, x1, [sp, #8]",
  "str x0, [x1, x2, sxtx #3]", "str w0, [x1, w2, sxtw]", "strb w0, [x1], #1", "strh w0, [x1, #-2]!",
  "ldrsw x0, [x1, x2]", "ldrsh x0, [x1], #-2", "ldpsw x0, x1, [x2, #8]!", "stp w0, w1, [x2], #-8",
  -- arithmetic (extended, immediate, shifted)
  "add x0, x1, #42", "add x0, x1, #42, lsl #12", "add sp, sp, #16", "add x0, x0, :lo12:sym",
  "add x0, x1, w2, uxtw #2", "add sp, x1, x2", "add x0, x1, x2, sxtx #3",
  "add x0, x1, x2", "add x0, x1, x2, lsl #2", "add w0, w1, w2, lsr #3", "add x0, x1, x2, asr #4",
  "adds x0, x1, #42", "adds x0, sp, w2, sxtw #1", "adds x0, x1, x2, lsl #2", "cmn x1, #10",
  "sub x0, x1, #5", "sub sp, sp, w2, uxtb #1", "sub x0, x1, x2, lsr #1",
  "subs x0, x1, #5", "subs x0, sp, w2, sxth #2", "subs x0, x1, x2, asr #3",
  "cmp x1, x2", "neg x0, x1", "negs w0, w1",
  -- carry arithmetic, division, multiply
  "adc x0, x1, x2", "adcs w3, w4, w5", "sbc x6, x7, x8", "sbcs w9, w10, w11",
  "sdiv x0, x1, x2", "udiv w0, w1, w2",
  "madd x0, x1, x2, x3", "msub w0, w1, w2, w3", "mul x0, x1, x2", "mneg w0, w1, w2",
  "smulh x0, x1, x2", "umulh x0, x1, x2",
  "smaddl x0, w1, w2, x3", "umaddl x0, w1, w2, x3", "smsubl x0, w1, w2, x3", "umsubl x0, w1, w2, x3",
  -- logical
  "and x0, x1, #255", "and sp, x1, #15", "and x0, x1, x2, lsr #4",
  "ands w5, w6, #255", "ands x0, x1, x2", "tst x1, #255", "tst x1, x2",
  "orr w2, w3, #255", "orr x0, x1, x2, ror #4", "orn x0, x1, x2",
  "eor sp, x4, #255", "eor x0, x1, x2", "eon x0, x1, x2",
  "bic x0, x1, x2", "bics x0, x1, x2", "mov x0, x1", "mov sp, x0", "mvn x2, x3",
  -- bitfield, bit manipulation, move wide, variable shifts
  "bfm w0, w1, #4, #11", "sbfm x0, x1, #0, #15", "ubfm w0, w1, #4, #11",
  "ubfx w0, w1, #4, #8", "sbfx x0, x1, #0, #16", "bfi w0, w1, #8, #8", "sxtw x0, w1",
  "clz w0, w1", "cls x0, x1", "rbit w0, w1", "rev x0, x1", "rev16 w0, w1", "rev32 x0, x1",
  "extr w0, w1, w2, #8", "lsl x0, x1, #4", "ror w0, w1, #4",
  "movz x0, #1234, lsl #16", "movk w1, #5678, lsl #0", "movn x2, #65535, lsl #48",
  "lslv w0, w1, w2", "lsrv x0, x1, x2", "asrv x0, x1, x2", "rorv x0, x1, x2",
  -- conditional select & compare
  "csel x0, x1, x2, eq", "csinc x0, x1, x2, cs", "csinv x0, x1, x2, mi", "csneg w0, w1, w2, le",
  "ccmp x0, x1, #4, eq", "ccmp x0, #10, #2, ne", "ccmn w0, w1, #0, hs", "ccmn w0, #1, #0, lo",
  -- addressing, control flow, misc
  "adr x0, main", "adr x1, #4096", "adrp x0, main", "adrp x0, :pg_hi21:main",
  "adrp x0, :got:foo", "ldr x0, [x0, :got_lo12:foo]", "str x1, [x0, :got_lo12:foo]", "ldr w0, :got:foo",
  "add x0, x1, :tprel_hi12:tv, lsl #12", "add w0, w0, :tprel_lo12_nc:tv",
  "add x0, x1, :tprel_hi12:arr+12, lsl #12", "add x0, x0, :tprel_lo12_nc:arr-4, lsl #12",
  "ldrh w0, [x0, :tprel_lo12_nc:arr+2]", "add x0, x1, :lo12:main, lsl #12",
  "adrp x0, :gottprel:tv", "ldr x0, [x0, :gottprel_lo12:tv]", "ldrsw x0, :gottprel:tv",
  "adrp x0, :tlsdesc:tv", "ldr x1, [x0, :tlsdesc_lo12:tv]", "add x0, x0, :tlsdesc_lo12:tv",
  "adr x0, :tlsdesc:tv", "ldr x1, :tlsdesc:tv", "prfm pldl1keep, [x0, :got_lo12:foo]",
  "b main", "b #16", "b.eq loop", "b.nv exit", "bl foo", "blr x16", "br x30", "ret", "ret x19", "retaa", "retab",
  "cbz x0, target", "cbnz w1, loop", "tbz x2, #5, label", "tbnz w3, #31, exit",
  "nop", ".align 4", ".align 4, 0", ".nop", ".nop 4", ".nops 8", ".nops 0",
  "dmb sy", "dmb ishld", "dsb ish", "dsb oshst", "isb", "brk #0", "brk #1000", "udf #65535",
  "bti", "bti c", "bti j", "bti jc", "paciasp", "pacibsp", "autiasp", "autibsp",
  "mrs x0, tpidr_el0", "mrs xzr, tpidr_el0",
  "prfm pldl1keep, [sp]", "prfm pldl2strm, [x1, #64]", "prfm plil3keep, [x0, :lo12:sym]",
  "prfm pstl1keep, [x0, x2, lsl #3]", "prfm pstl2strm, [x0, x2, sxtx #0]",
  "prfm pldl3strm, [x0, w2, uxtw #3]", "prfm plil1strm, [x0, w2, sxtw #3]",
  "foo:\nbar: ret\n\nbaz:"
]

/-- info: [] -/
#guard_msgs in
#eval corpus.filterM (fun s => (!·) <$> roundtrips s)

-- Printed form is canonical AArch64.
run_meta do
  let p ← Meta.parse "ldr x0, [sp, #0]\nfoo: cmp x1, x2\nbne foo\nret lr"
  assert! print p == "ldr x0, [sp]\nfoo:\nsubs xzr, x1, x2\nb.ne foo\nret"

-- System register names parse in any case (Clang writes `TPIDR_EL0`) and print in lower case.
run_meta do
  assert! print (← Meta.parse "mrs x0, TPIDR_EL0") == "mrs x0, tpidr_el0"

-- `:tprel_hi12:` prints `lsl #12` even under shift `S0`, which GNU as cannot express.
#guard print [.instr ⟨.W64, .ADD_e .X0 .X1 (.imm { imm := .tprel_hi12 "tv" 0, shift := .S0 })⟩] ==
  "add x0, x1, :tprel_hi12:tv, lsl #12"

-- `stripDirectives` keeps a label written with a space before its colon, even `.tlsdesccall :`, and
-- drops the directive `.tlsdesccall` whatever its comment.
run_meta do
  let p ← Meta.parse (stripDirectives ".Ltarget :\nnop\n.tlsdesccall tv // note: marker\nb .Ltarget")
  assert! print p == ".Ltarget:\nnop\nb .Ltarget"
#guard stripDirectives ".quad 42 // note: value" == ".quad 42 // note: value"
run_meta do
  let p ← Meta.parse (stripDirectives "b .tlsdesccall\n.tlsdesccall :\nnop")
  assert! print p == "b .tlsdesccall\n.tlsdesccall:\nnop"

-- A GOT entry branch target prints with `#`, as GNU as requires for `b`, `bl` and `b.cond`.
#guard print [.instr ⟨.W64, .B_cond .EQ (.got_entry .got "v")⟩] == "b.eq #:got:v"

-- Every program in the hardware test corpus round-trips.
run_meta do
  for f in ← System.FilePath.readDir "Kraken/AArch64/Test/asm" do
    if f.path.extension == some "S" then
      unless ← roundtrips (stripDirectives (← IO.FS.readFile f.path)) do
        throwError s!"{f.path} does not round-trip"

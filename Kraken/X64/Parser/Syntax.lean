module

public import Kraken.Parser
public meta import Kraken.Parser

open Lean Kraken.Parser

namespace Kraken.X64.Parser

-- ============================================================================
-- Operand Syntax Categories & Productions
-- ============================================================================

/-- X64 assembly identifier (`main`, `and`, `.LBB0_1`, `aa.1.aa.1`, `.L.str.1.llvm.12345`). -/
declare_syntax_cat x64_ident
syntax asmIdentToken : x64_ident
/-- Label antiquotation -/
syntax (priority := low) "❰" term "❱" : x64_ident

/-- X64 constant expression (signed or unsigned integer, symbol with `+` or `-` offset). -/
declare_syntax_cat x64_const
syntax num : x64_const
syntax "-" num : x64_const
syntax "+" num : x64_const
syntax x64_ident "+" num : x64_const
syntax x64_ident "-" num : x64_const
syntax x64_ident "-" x64_ident : x64_const
syntax x64_ident : x64_const
/-- Constant expression antiquotation -/
syntax (priority := default - 1) "❰" term "❱" : x64_const

/-- X64 general-purpose register name (`rax`..`r15`, `eax`..`r15d`, `ax`..`r15w`, `al`..`r15b`, `ah`..`dh`). -/
declare_syntax_cat x64_reg_name (behavior := both)

declare_affixes reg_legacy_16
  | /-- Accumulator register. -/       "ax"
  | /-- Base register. -/              "bx"
  | /-- Counter register. -/           "cx"
  | /-- Data register. -/              "dx"
  | /-- Source index register. -/      "si"
  | /-- Destination index register. -/ "di"
  | /-- Stack pointer register. -/     "sp"
  | /-- Base pointer register. -/      "bp"

declare_affixes reg_ext_widths
  | /-- Full 64 bits. -/  ""
  | /-- Lower 32 bits. -/ "d"
  | /-- Lower 16 bits. -/ "w"
  | /-- Lower 8 bits. -/  "b"

declare_affixes reg_abcd_sub
  | /-- Lower 16 bits. -/                                  "x"
  | /-- Lower 8 bits. -/                                   "l"
  | /-- Upper 8 bits of the lower 16 bits (bits 8–15). -/  "h"

declare_affixes reg_index_sub
  | /-- Lower 16 bits. -/ ""
  | /-- Lower 8 bits. -/  "l"

/-- Full 64-bit general-purpose register. -/
syntax_affixed (suffixes := reg_legacy_16) "r" : x64_reg_name
/-- Lower 32-bit subregister. -/
syntax_affixed (suffixes := reg_legacy_16) "e" : x64_reg_name

/-- Extended general-purpose register (`r8`). -/
syntax_affixed (suffixes := reg_ext_widths) "r8" : x64_reg_name
/-- Extended general-purpose register (`r9`). -/
syntax_affixed (suffixes := reg_ext_widths) "r9" : x64_reg_name
/-- Extended general-purpose register (`r10`). -/
syntax_affixed (suffixes := reg_ext_widths) "r10" : x64_reg_name
/-- Extended general-purpose register (`r11`). -/
syntax_affixed (suffixes := reg_ext_widths) "r11" : x64_reg_name
/-- Extended general-purpose register (`r12`). -/
syntax_affixed (suffixes := reg_ext_widths) "r12" : x64_reg_name
/-- Extended general-purpose register (`r13`). -/
syntax_affixed (suffixes := reg_ext_widths) "r13" : x64_reg_name
/-- Extended general-purpose register (`r14`). -/
syntax_affixed (suffixes := reg_ext_widths) "r14" : x64_reg_name
/-- Extended general-purpose register (`r15`). -/
syntax_affixed (suffixes := reg_ext_widths) "r15" : x64_reg_name

/-- Subregister of accumulator register (`rax`). -/
syntax_affixed (suffixes := reg_abcd_sub) "a" : x64_reg_name
/-- Subregister of base register (`rbx`). -/
syntax_affixed (suffixes := reg_abcd_sub) "b" : x64_reg_name
/-- Subregister of counter register (`rcx`). -/
syntax_affixed (suffixes := reg_abcd_sub) "c" : x64_reg_name
/-- Subregister of data register (`rdx`). -/
syntax_affixed (suffixes := reg_abcd_sub) "d" : x64_reg_name

/-- Subregister of source index register (`rsi`). -/
syntax_affixed (suffixes := reg_index_sub) "si" : x64_reg_name
/-- Subregister of destination index register (`rdi`). -/
syntax_affixed (suffixes := reg_index_sub) "di" : x64_reg_name
/-- Subregister of stack pointer register (`rsp`). -/
syntax_affixed (suffixes := reg_index_sub) "sp" : x64_reg_name
/-- Subregister of base pointer register (`rbp`). -/
syntax_affixed (suffixes := reg_index_sub) "bp" : x64_reg_name
/-- Register antiquotation -/
syntax "❰" term "❱" : x64_reg_name

/-- X64 general-purpose register operand (`%rax`..`%r15`, `%eax`..`%r15d`, `%ax`..`%r15w`, `%al`..`%r15b`, `%ah`..`%dh`). -/
declare_syntax_cat x64_reg
syntax "%" noWs x64_reg_name : x64_reg

/-- X64 memory base register (`%rip` or a general-purpose register). -/
declare_syntax_cat x64_reg_or_rip
syntax "%" noWs &"rip" : x64_reg_or_rip
syntax x64_reg : x64_reg_or_rip

/-- X64 AVX vector register name (`xmm0`..`xmm31`, `ymm0`..`ymm31`, `zmm0`..`zmm31`). -/
declare_syntax_cat x64_avx_reg_name (behavior := both)

declare_affixes avx_indices
  | "0"  | "1"  | "2"  | "3"  | "4"  | "5"  | "6"  | "7"
  | "8"  | "9"  | "10" | "11" | "12" | "13" | "14" | "15"
  | "16" | "17" | "18" | "19" | "20" | "21" | "22" | "23"
  | "24" | "25" | "26" | "27" | "28" | "29" | "30" | "31"

/-- 128-bit XMM vector register. -/
syntax_affixed (suffixes := avx_indices) "xmm" : x64_avx_reg_name
/-- 256-bit YMM vector register. -/
syntax_affixed (suffixes := avx_indices) "ymm" : x64_avx_reg_name
/-- 512-bit ZMM vector register. -/
syntax_affixed (suffixes := avx_indices) "zmm" : x64_avx_reg_name
/-- Avx register antiquotation -/
syntax "❰" term "❱" : x64_avx_reg_name

/-- X64 AVX vector register operand (`%xmm0`..`%xmm31`, `%ymm0`..`%ymm31`, `%zmm0`..`%zmm31`). -/
declare_syntax_cat x64_avx_reg
syntax "%" noWs x64_avx_reg_name : x64_avx_reg

/-- X64 opmask register name (`k0`..`k7`). -/
declare_syntax_cat x64_kreg_name (behavior := both)

declare_affixes k_indices
  | "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7"

/-- AVX-512 opmask register. -/
syntax_affixed (suffixes := k_indices) "k" : x64_kreg_name

/-- X64 opmask register operand (`%k0`..`%k7`). -/
declare_syntax_cat x64_kreg
syntax "%" noWs x64_kreg_name : x64_kreg

/-- X64 immediate operand (`$42`, `$-1`, `$sym`, `$sym+8`). -/
declare_syntax_cat x64_imm
syntax "$" x64_const : x64_imm

/-- X64 shift count operand (`$imm` or `%cl`). -/
declare_syntax_cat x64_shift_count
syntax x64_imm : x64_shift_count
syntax "%" noWs &"cl" : x64_shift_count

/-- X64 memory addressing operand (`disp(%base, %idx, scale)`, `disp(, %idx, scale)` with no base
    register, or bare displacement). -/
declare_syntax_cat x64_mem
syntax (x64_const)? "(" x64_reg_or_rip (", " x64_reg (", " num)?)? ")" : x64_mem
syntax (x64_const)? "(" ", " x64_reg (", " num)? ")" : x64_mem
syntax x64_const : x64_mem

declare_syntax_cat x64_reg_or_mem
syntax x64_reg : x64_reg_or_mem
syntax x64_mem : x64_reg_or_mem

/-- X64 general instruction operand (register, immediate, memory, or Lean term antiquotation). -/
declare_syntax_cat x64_operand
syntax x64_reg_or_mem : x64_operand
syntax x64_imm : x64_operand
syntax "❰" term "❱" : x64_operand
/-- Symbolic immediate with an offset (`$sym+8`, `$sym-8`, `$b-a`). Lean parses `$sym` as an antiquotation
    node of this category rather than as an `x64_imm`, so the offset has to be attached here instead of in
    `x64_const`; the elaborator requires the left operand to be such a `$sym` node. -/
syntax x64_operand "+" num : x64_operand
syntax x64_operand "-" num : x64_operand
syntax x64_operand "-" x64_ident : x64_operand

declare_syntax_cat x64_target
syntax x64_reg_or_mem : x64_target
syntax "*" x64_reg_or_mem : x64_target
syntax "❰" term "❱" : x64_target

/-- AVX-512 embedded broadcast factor (`to2`, `to4`, `to8`, `to16`), after `1` in `{1toN}`. -/
declare_syntax_cat x64_avx_bcst_to (behavior := both)
syntax &"to2"  : x64_avx_bcst_to
syntax &"to4"  : x64_avx_bcst_to
syntax &"to8"  : x64_avx_bcst_to
syntax &"to16" : x64_avx_bcst_to

/-- AVX-512 embedded broadcast decorator on a memory source operand (`{1to2}`..`{1to16}`). -/
declare_syntax_cat x64_avx_bcst
syntax atomic("{" num) noWs x64_avx_bcst_to "}" : x64_avx_bcst

/-- X64 AVX instruction operand (AVX register, memory, or broadcast memory). -/
declare_syntax_cat x64_avx_operand
syntax x64_avx_reg : x64_avx_operand
syntax x64_mem     : x64_avx_operand
syntax withPosition(x64_mem lineEq x64_avx_bcst) : x64_avx_operand
syntax "❰" term "❱" : x64_avx_operand

/-- AVX-512 writemask on a destination operand: merging (`{%k1}`) or zeroing (`{%k1}{z}`). -/
declare_syntax_cat x64_avx_mask
syntax "{" x64_kreg "}" : x64_avx_mask
syntax "{" x64_kreg "}" "{" &"z" "}" : x64_avx_mask

/-- X64 opmask move operand: an opmask register, a general-purpose register, or memory. -/
declare_syntax_cat x64_koperand
syntax x64_kreg : x64_koperand
syntax x64_reg  : x64_koperand
syntax x64_mem  : x64_koperand

/-- X64 packed shift count operand (`$imm`, or an xmm register or memory). -/
declare_syntax_cat x64_avx_shift_count
syntax x64_imm : x64_avx_shift_count
syntax x64_avx_operand : x64_avx_shift_count

-- ============================================================================
-- Instruction Suffix Sets & Mnemonic Categories
-- ============================================================================

declare_affixes lq
  | /-- Operand width inferred from operands. -/ ""
  | /-- 32-bit (doubleword) operand width. -/    "l"
  | /-- 64-bit (quadword) operand width. -/      "q"

declare_affixes wlq extends lq
  | /-- 16-bit (word) operand width. -/          "w"

declare_affixes bwlq extends wlq
  | /-- 8-bit (byte) operand width. -/           "b"

declare_affixes cc
  | /-- Condition: overflow (`OF = 1`). -/                                                "o"
  | /-- Condition: not overflow (`OF = 0`). -/                                            "no"
  | /-- Condition: zero (`ZF = 1`; alias of `e`). -/                                      "z"
  | /-- Condition: equal (`ZF = 1`; alias of `z`). -/                                     "e"
  | /-- Condition: not zero (`ZF = 0`; alias of `ne`). -/                                 "nz"
  | /-- Condition: not equal (`ZF = 0`; alias of `nz`). -/                                "ne"
  | /-- Condition: below, unsigned (`CF = 1`; alias of `c`, `nae`). -/                    "b"
  | /-- Condition: carry (`CF = 1`; alias of `b`, `nae`). -/                              "c"
  | /-- Condition: not above or equal, unsigned (`CF = 1`; alias of `b`, `c`). -/         "nae"
  | /-- Condition: above or equal, unsigned (`CF = 0`; alias of `nc`, `nb`). -/           "ae"
  | /-- Condition: not carry (`CF = 0`; alias of `ae`, `nb`). -/                          "nc"
  | /-- Condition: not below, unsigned (`CF = 0`; alias of `ae`, `nc`). -/                "nb"
  | /-- Condition: above, unsigned (`CF = 0` and `ZF = 0`; alias of `nbe`). -/            "a"
  | /-- Condition: not below or equal, unsigned (`CF = 0` and `ZF = 0`; alias of `a`). -/ "nbe"
  | /-- Condition: below or equal, unsigned (`CF = 1` or `ZF = 1`; alias of `na`). -/     "be"
  | /-- Condition: not above, unsigned (`CF = 1` or `ZF = 1`; alias of `be`). -/          "na"
  | /-- Condition: sign / negative (`SF = 1`). -/                                         "s"
  | /-- Condition: not sign / non-negative (`SF = 0`). -/                                 "ns"
  | /-- Condition: parity / parity even (`PF = 1`; alias of `pe`). -/                     "p"
  | /-- Condition: parity even (`PF = 1`; alias of `p`). -/                               "pe"
  | /-- Condition: not parity / parity odd (`PF = 0`; alias of `po`). -/                  "np"
  | /-- Condition: parity odd (`PF = 0`; alias of `np`). -/                               "po"
  | /-- Condition: less, signed (`SF ≠ OF`; alias of `nge`). -/                           "l"
  | /-- Condition: not greater or equal, signed (`SF ≠ OF`; alias of `l`). -/             "nge"
  | /-- Condition: greater or equal, signed (`SF = OF`; alias of `nl`). -/                "ge"
  | /-- Condition: not less, signed (`SF = OF`; alias of `ge`). -/                        "nl"
  | /-- Condition: less or equal, signed (`ZF = 1` or `SF ≠ OF`; alias of `ng`). -/       "le"
  | /-- Condition: not greater, signed (`ZF = 1` or `SF ≠ OF`; alias of `le`). -/         "ng"
  | /-- Condition: greater, signed (`ZF = 0` and `SF = OF`; alias of `nle`). -/           "g"
  | /-- Condition: not less or equal, signed (`ZF = 0` and `SF = OF`; alias of `g`). -/   "nle"

declare_affixes ext_z
  | /-- 8-bit (byte) source to 16-bit (word) destination. -/              "bw"
  | /-- 8-bit (byte) source to 32-bit (doubleword) destination. -/        "bl"
  | /-- 8-bit (byte) source to 64-bit (quadword) destination. -/          "bq"
  | /-- 16-bit (word) source to 32-bit (doubleword) destination. -/       "wl"
  | /-- 16-bit (word) source to 64-bit (quadword) destination. -/         "wq"

declare_affixes ext_s extends ext_z
  | /-- 32-bit (doubleword) source to 64-bit (quadword) destination (alias of `xd`). -/ "lq"
  | /-- 32-bit (doubleword) source to 64-bit (quadword) destination (alias of `lq`). -/ "xd"

declare_affixes avx_ps
  | /-- Packed single-precision floating-point (32-bit lanes). -/         "ps"

declare_affixes avx_dqa
  | /-- Default aligned packed integer move. -/                           ""
  | /-- 32-bit doubleword elements. -/                                    "32"
  | /-- 64-bit quadword elements. -/                                      "64"

declare_affixes avx_dqu extends avx_dqa
  | /-- 8-bit byte elements. -/                                           "8"
  | /-- 16-bit word elements. -/                                          "16"

declare_affixes avx_dq
  | /-- 32-bit doubleword elements. -/                                    "d"
  | /-- 64-bit quadword elements. -/                                      "q"

declare_affixes avx_dq_opt extends avx_dq
  | /-- Default packed integer bitwise operation (VEX). -/                ""

declare_affixes avx_wdq extends avx_dq
  | /-- 16-bit word elements. -/                                          "w"

declare_affixes avx_bwdq extends avx_wdq
  | /-- 8-bit byte elements. -/                                           "b"

declare_affixes avx_ubwdq extends avx_bwdq
  | /-- Unsigned 8-bit byte elements. -/                                  "ub"
  | /-- Unsigned 16-bit word elements. -/                                 "uw"
  | /-- Unsigned 32-bit doubleword elements. -/                           "ud"
  | /-- Unsigned 64-bit quadword elements. -/                             "uq"

declare_affixes avx_unpack
  | /-- 8-bit byte elements, interleaved into words. -/                   "bw"
  | /-- 16-bit word elements, interleaved into doublewords. -/            "wd"
  | /-- 32-bit doubleword elements, interleaved into quadwords. -/        "dq"
  | /-- 64-bit quadword elements, interleaved into double quadwords. -/   "qdq"

/-- Binary ALU/move mnemonics taking `(src : Operand, dst : RegOrMem)`. -/
declare_syntax_cat x64_bin_op (behavior := both)
/-- Integer addition (`dst ← dst + src`). -/
syntax_affixed (suffixes := bwlq) "add" : x64_bin_op
/-- Integer addition with carry (`dst ← dst + src + CF`). -/
syntax_affixed (suffixes := bwlq) "adc" : x64_bin_op
/-- Integer subtraction (`dst ← dst - src`). -/
syntax_affixed (suffixes := bwlq) "sub" : x64_bin_op
/-- Integer subtraction with borrow (`dst ← dst - (src + CF)`). -/
syntax_affixed (suffixes := bwlq) "sbb" : x64_bin_op
/-- Move data (`dst ← src`). -/
syntax_affixed (suffixes := bwlq) "mov" : x64_bin_op
/-- Move data after swapping bytes. -/
syntax_affixed (suffixes := bwlq) "movbe" : x64_bin_op
/-- Move 64-bit immediate or data (`dst ← src`). -/
syntax_affixed (suffixes := bwlq) "movabs" : x64_bin_op
/-- Bitwise exclusive OR (`dst ← dst ^ src`). -/
syntax_affixed (suffixes := bwlq) "xor" : x64_bin_op
/-- Bitwise logical AND (`dst ← dst & src`). -/
syntax_affixed (suffixes := bwlq) "and" : x64_bin_op
/-- Bitwise inclusive OR (`dst ← dst | src`). -/
syntax_affixed (suffixes := bwlq) "or" : x64_bin_op
/-- Compare two operands (`dst - src`, setting flags). -/
syntax_affixed (suffixes := bwlq) "cmp" : x64_bin_op
/-- Logical compare (`dst & src`, setting flags). -/
syntax_affixed (suffixes := bwlq) "test" : x64_bin_op
/-- Bit test (`CF ← Bit(dst, src)`). -/
syntax_affixed (suffixes := bwlq) "bt" : x64_bin_op
/-- Bit test and set (`CF ← Bit(dst, src); Bit(dst, src) ← 1`). -/
syntax_affixed (suffixes := bwlq) "bts" : x64_bin_op
/-- Bit test and reset (`CF ← Bit(dst, src); Bit(dst, src) ← 0`). -/
syntax_affixed (suffixes := bwlq) "btr" : x64_bin_op
/-- Bit test and complement (`CF ← Bit(dst, src); Bit(dst, src) ← ~Bit(dst, src)`). -/
syntax_affixed (suffixes := bwlq) "btc" : x64_bin_op

/-- Binary mnemonics taking `(src : RegOrMem, dst : Reg)`. -/
declare_syntax_cat x64_rm_reg_op (behavior := both)
/-- Unsigned integer addition with carry flag (`CF`). -/
syntax_affixed (suffixes := lq) "adcx" : x64_rm_reg_op
/-- Unsigned integer addition with overflow flag (`OF`). -/
syntax_affixed (suffixes := lq) "adox" : x64_rm_reg_op
/-- Count the number of trailing zero bits. -/
syntax_affixed (suffixes := wlq) "tzcnt" : x64_rm_reg_op
/-- Count the number of leading zero bits. -/
syntax_affixed (suffixes := wlq) "lzcnt" : x64_rm_reg_op
/-- Bit scan forward (least significant set bit). -/
syntax_affixed (suffixes := wlq) "bsf" : x64_rm_reg_op
/-- Bit scan reverse (most significant set bit). -/
syntax_affixed (suffixes := wlq) "bsr" : x64_rm_reg_op
/-- Return the number of bits set to 1 (population count). -/
syntax_affixed (suffixes := wlq) "popcnt" : x64_rm_reg_op
/-- Extract lowest set isolated bit (`dst ← (-src) & src`). -/
syntax_affixed (suffixes := lq) "blsi" : x64_rm_reg_op
/-- Get mask up to lowest set bit (`dst ← (src - 1) ^ src`). -/
syntax_affixed (suffixes := lq) "blsmsk" : x64_rm_reg_op
/-- Reset lowest set bit (`dst ← (src - 1) & src`). -/
syntax_affixed (suffixes := lq) "blsr" : x64_rm_reg_op

/-- Conditional move (`cmov<cc>{w,l,q}`) mnemonics taking `(src : RegOrMem, dst : Reg)`. -/
declare_syntax_cat x64_cmov_op (behavior := both)
/-- Conditional move if condition holds. -/
syntax_affixed (suffixes := cc, wlq) "cmov" : x64_cmov_op

/-- Unary arithmetic/bitwise mnemonics taking `(dst : RegOrMem)`. -/
declare_syntax_cat x64_unary_op (behavior := both)
/-- Unsigned multiply (`%rdx:%rax ← %rax * src`). -/
syntax_affixed (suffixes := bwlq) "mul" : x64_unary_op
syntax_affixed (suffixes := bwlq) "div" : x64_unary_op
syntax_affixed (suffixes := bwlq) "idiv" : x64_unary_op
/-- Two's complement negation (`dst ← -dst`). -/
syntax_affixed (suffixes := bwlq) "neg" : x64_unary_op
/-- Decrement by 1 (`dst ← dst - 1`). -/
syntax_affixed (suffixes := bwlq) "dec" : x64_unary_op
/-- Increment by 1 (`dst ← dst + 1`). -/
syntax_affixed (suffixes := bwlq) "inc" : x64_unary_op
/-- Bitwise one's complement (`dst ← ~dst`). -/
syntax_affixed (suffixes := bwlq) "not" : x64_unary_op

/-- Conditional byte-set (`set<cc>`) mnemonics taking `(dst : RegOrMem)`. -/
declare_syntax_cat x64_set_op (behavior := both)
/-- Set byte to 1 if condition holds, 0 otherwise. -/
syntax_affixed (suffixes := cc) "set" : x64_set_op

/-- Signed multiply (`imul*`) mnemonics (1-, 2-, or 3-operand forms). -/
declare_syntax_cat x64_imul_op (behavior := both)
/-- Signed multiply. -/
syntax_affixed (suffixes := bwlq) "imul" : x64_imul_op

/-- BMI2 unsigned multiply (`mulx*`) mnemonics (3-operand form). -/
declare_syntax_cat x64_mulx_op (behavior := both)
/-- Unsigned multiply without affecting flags (`hi:lo ← %rdx * src`). -/
syntax_affixed (suffixes := lq) "mulx" : x64_mulx_op

/-- Sign- and zero-extending move mnemonics with explicit source and destination widths. -/
declare_syntax_cat x64_ext_mov_op (behavior := both)
/-- Move with sign extension. -/
syntax_affixed (suffixes := ext_s) "movs" : x64_ext_mov_op
/-- Move with zero extension. -/
syntax_affixed (suffixes := ext_z) "movz" : x64_ext_mov_op

/-- Load effective address (`lea*`) mnemonics. -/
declare_syntax_cat x64_lea_op (behavior := both)
/-- Load effective address (`dst ← addr(src)`). -/
syntax_affixed (suffixes := bwlq) "lea" : x64_lea_op

/-- AVX/SSE 2-operand vector instruction mnemonics (`src, dst`). -/
declare_syntax_cat x64_avx_op (behavior := both)
/-- Move unaligned packed values. -/
syntax_affixed (suffixes := avx_ps) "movu" : x64_avx_op
/-- AVX move unaligned packed values. -/
syntax_affixed (suffixes := avx_ps) "vmovu" : x64_avx_op
/-- Move aligned packed values. -/
syntax_affixed (suffixes := avx_ps) "mova" : x64_avx_op
/-- AVX move aligned packed values. -/
syntax_affixed (suffixes := avx_ps) "vmova" : x64_avx_op
/-- AVX move aligned packed integer values. -/
syntax_affixed (suffixes := avx_dqa) "vmovdqa" : x64_avx_op
/-- AVX move unaligned packed integer values. -/
syntax_affixed (suffixes := avx_dqu) "vmovdqu" : x64_avx_op
/-- Add packed floating-point values. -/
syntax_affixed (suffixes := avx_ps) "add" : x64_avx_op
/-- Subtract packed floating-point values. -/
syntax_affixed (suffixes := avx_ps) "sub" : x64_avx_op
/-- Move unaligned packed integer values (SSE2). -/
syntax &"movdqu" : x64_avx_op
/-- Move aligned packed integer values (SSE2). -/
syntax &"movdqa" : x64_avx_op
/-- Packed shuffle bytes (SSSE3). -/
syntax &"pshufb" : x64_avx_op
/-- Bitwise AND (SSE2). -/
syntax &"pand" : x64_avx_op
/-- Bitwise AND of the complement of the destination with the source (SSE2). -/
syntax &"pandn" : x64_avx_op
/-- Bitwise OR (SSE2). -/
syntax &"por" : x64_avx_op
/-- Bitwise XOR (SSE2). -/
syntax &"pxor" : x64_avx_op
/-- Perform an intermediate calculation for the next four SHA-256 message dwords. -/
syntax &"sha256msg1" : x64_avx_op
/-- Perform a final calculation for the next four SHA-256 message dwords. -/
syntax &"sha256msg2" : x64_avx_op

/-- SSE/AVX vector instruction mnemonics taking an 8-bit immediate (`$imm, src, dst`). -/
declare_syntax_cat x64_avx_imm_op (behavior := both)
/-- Shuffle packed doublewords (SSE2). -/
syntax &"pshufd" : x64_avx_imm_op
/-- Packed align right (SSSE3). -/
syntax &"palignr" : x64_avx_imm_op
/-- Variable blend packed words (SSE4.1). -/
syntax &"pblendw" : x64_avx_imm_op
/-- Carry-less multiplication of one quadword of each operand (PCLMULQDQ). -/
syntax &"pclmulqdq" : x64_avx_imm_op

/-- Lane-suffixed SSE 2-operand vector instruction mnemonics (`src, dst`). -/
declare_syntax_cat x64_avx_lane_op (behavior := both)
/-- Add packed integers (SSE2). -/
syntax_affixed (suffixes := avx_bwdq) "padd" : x64_avx_lane_op
/-- Compare packed integers for equality (SSE2/SSE4.1). -/
syntax_affixed (suffixes := avx_bwdq) "pcmpeq" : x64_avx_lane_op
/-- Compare packed signed integers for greater-than (SSE2/SSE4.2). -/
syntax_affixed (suffixes := avx_bwdq) "pcmpgt" : x64_avx_lane_op
/-- Unpack and interleave the low-order elements of the destination and the source (SSE2). -/
syntax_affixed (suffixes := avx_unpack) "punpckl" : x64_avx_lane_op
/-- Unpack and interleave the high-order elements of the destination and the source (SSE2). -/
syntax_affixed (suffixes := avx_unpack) "punpckh" : x64_avx_lane_op

/-- Lane-suffixed AVX 3-operand vector instruction mnemonics (`src2, src1, dst`). -/
declare_syntax_cat x64_avx3_lane_op (behavior := both)
/-- Add packed integers. -/
syntax_affixed (suffixes := avx_bwdq) "vpadd" : x64_avx3_lane_op
/-- Permute packed integers across lanes using index vector `src1` (AVX2/AVX-512). -/
syntax_affixed (suffixes := avx_bwdq) "vperm" : x64_avx3_lane_op
/-- Permute packed integers from two tables, overwriting the indices. -/
syntax_affixed (suffixes := avx_bwdq) "vpermi2" : x64_avx3_lane_op
/-- Unpack and interleave the low-order elements of the two sources, within each 16-byte block. -/
syntax_affixed (suffixes := avx_unpack) "vpunpckl" : x64_avx3_lane_op
/-- Unpack and interleave the high-order elements of the two sources, within each 16-byte block. -/
syntax_affixed (suffixes := avx_unpack) "vpunpckh" : x64_avx3_lane_op

/-- AVX/AVX-512 packed integer compare mnemonics (`src2, src1, dst`), writing either to a vector
    register (VEX `vpcmpeq*`/`vpcmpgt*`) or to an opmask register (EVEX `vpcmp<cc>{,u}{b,w,d,q}`). -/
declare_syntax_cat x64_vpcmp_op (behavior := both)
/-- Compare packed integers for equality. -/
syntax_affixed (suffixes := avx_ubwdq) "vpcmpeq" : x64_vpcmp_op
/-- Compare packed integers for less-than (AVX-512). -/
syntax_affixed (suffixes := avx_ubwdq) "vpcmplt" : x64_vpcmp_op
/-- Compare packed integers for less-than-or-equal (AVX-512). -/
syntax_affixed (suffixes := avx_ubwdq) "vpcmple" : x64_vpcmp_op
/-- Compare packed integers for not-equal (AVX-512). -/
syntax_affixed (suffixes := avx_ubwdq) "vpcmpneq" : x64_vpcmp_op
/-- Compare packed integers for not-less-than (AVX-512). -/
syntax_affixed (suffixes := avx_ubwdq) "vpcmpnlt" : x64_vpcmp_op
/-- Compare packed integers for not-less-than-or-equal (AVX-512). -/
syntax_affixed (suffixes := avx_ubwdq) "vpcmpnle" : x64_vpcmp_op
/-- Compare packed signed integers for greater-than. -/
syntax_affixed (suffixes := avx_bwdq) "vpcmpgt" : x64_vpcmp_op

/-- Lane-suffixed AVX vector instruction mnemonics taking an 8-bit immediate (`$imm, src, dst`). -/
declare_syntax_cat x64_avx_lane_imm_op (behavior := both)
/-- Rotate packed data right by immediate count (AVX-512). -/
syntax_affixed (suffixes := avx_dq) "vpror" : x64_avx_lane_imm_op

/-- Lane-suffixed AVX 3-operand vector instruction mnemonics taking an 8-bit immediate
    (`$imm, src2, src1, dst`). -/
declare_syntax_cat x64_avx3_lane_imm_op (behavior := both)
/-- Bitwise ternary logic, from a truth table (AVX-512). -/
syntax_affixed (suffixes := avx_dq) "vpternlog" : x64_avx3_lane_imm_op

/-- SSE packed shift mnemonics (`count, dst`). -/
declare_syntax_cat x64_sse_shift_op (behavior := both)
/-- Shift packed data left logical (SSE2). -/
syntax_affixed (suffixes := avx_wdq) "psll" : x64_sse_shift_op
/-- Shift packed data right logical (SSE2). -/
syntax_affixed (suffixes := avx_wdq) "psrl" : x64_sse_shift_op

/-- AVX packed shift mnemonics (`count, src, dst`). -/
declare_syntax_cat x64_avx_shift_op (behavior := both)
/-- Shift packed data left logical. -/
syntax_affixed (suffixes := avx_wdq) "vpsll" : x64_avx_shift_op
/-- Shift packed data right logical. -/
syntax_affixed (suffixes := avx_wdq) "vpsrl" : x64_avx_shift_op

/-- AVX 3-operand vector instruction mnemonics (`src2, src1, dst`). -/
declare_syntax_cat x64_avx3_op (behavior := both)
/-- Packed shuffle bytes, within each 16-byte block. -/
syntax &"vpshufb" : x64_avx3_op
/-- Bitwise AND. -/
syntax_affixed (suffixes := avx_dq_opt) "vpand" : x64_avx3_op
/-- Bitwise AND of the complement of the first source with the second. -/
syntax_affixed (suffixes := avx_dq_opt) "vpandn" : x64_avx3_op
/-- Bitwise OR. -/
syntax_affixed (suffixes := avx_dq_opt) "vpor" : x64_avx3_op
/-- Bitwise XOR. -/
syntax_affixed (suffixes := avx_dq_opt) "vpxor" : x64_avx3_op

/-- AVX 3-operand vector instruction mnemonics taking an 8-bit immediate (`$imm, src2, src1, dst`). -/
declare_syntax_cat x64_avx3_imm_op (behavior := both)
/-- Shuffle packed single-precision values from two sources. -/
syntax &"vshufps" : x64_avx3_imm_op
/-- Insert 256 bits of packed quadwords into one half of the first source. -/
syntax &"vinserti64x4" : x64_avx3_imm_op
/-- Permute the 128-bit halves of two 256-bit sources. -/
syntax &"vperm2i128" : x64_avx3_imm_op
/-- Carry-less multiplication of one quadword of each source, within each 16-byte block. -/
syntax &"vpclmulqdq" : x64_avx3_imm_op

/-- Opmask move (`kmov*`) mnemonics. -/
declare_syntax_cat x64_kmov_op (behavior := both)
/-- Move to or from an opmask register (AVX-512). -/
syntax_affixed (suffixes := avx_bwdq) "kmov" : x64_kmov_op

/-- Legacy SSE2 32/64-bit transfer mnemonics (`movd`, `movq`). -/
declare_syntax_cat x64_mov_gp_op (behavior := both)
/-- Move doubleword between XMM and 32-bit GPR/memory (preserving upper YMM/ZMM bits). -/
syntax &"movd" : x64_mov_gp_op
/-- Move quadword between XMM and 64-bit GPR/memory (preserving upper YMM/ZMM bits). -/
syntax &"movq" : x64_mov_gp_op

/-- VEX 32/64-bit transfer mnemonics (`vmovd`, `vmovq`). -/
declare_syntax_cat x64_vmov_gp_op (behavior := both)
/-- Move doubleword between XMM and 32-bit GPR/memory (zeroing upper bits). -/
syntax &"vmovd" : x64_vmov_gp_op
/-- Move quadword between XMM and 64-bit GPR/memory or XMM (zeroing upper bits). -/
syntax &"vmovq" : x64_vmov_gp_op

/-- Exchange register/memory with register (`xchg*`) mnemonics. -/
declare_syntax_cat x64_xchg_op (behavior := both)
/-- Exchange register/memory with register. -/
syntax_affixed (suffixes := bwlq) "xchg" : x64_xchg_op

/-- BMI2 rotate right logical without affecting flags (`rorx*`) mnemonics. -/
declare_syntax_cat x64_rorx_op (behavior := both)
/-- Rotate right logical without affecting flags. -/
syntax_affixed (suffixes := lq) "rorx" : x64_rorx_op

/-- BMI/BMI2 3-operand mnemonics taking `(src2 : Reg, src1 : RegOrMem, dst : Reg)`. -/
declare_syntax_cat x64_reg_rm_reg_op (behavior := both)
/-- Shift logical left without affecting flags. -/
syntax_affixed (suffixes := lq) "shlx" : x64_reg_rm_reg_op
/-- Shift logical right without affecting flags. -/
syntax_affixed (suffixes := lq) "shrx" : x64_reg_rm_reg_op
/-- Shift arithmetic right without affecting flags. -/
syntax_affixed (suffixes := lq) "sarx" : x64_reg_rm_reg_op
/-- Contiguous bit field extract using start and length in `src2`. -/
syntax_affixed (suffixes := lq) "bextr" : x64_reg_rm_reg_op
/-- Zero high bits starting at the bit position in `src2[7:0]`. -/
syntax_affixed (suffixes := lq) "bzhi" : x64_reg_rm_reg_op

/-- BMI/BMI2 3-operand mnemonics taking `(src2 : RegOrMem, src1 : Reg, dst : Reg)`. -/
declare_syntax_cat x64_rm_reg_reg_op (behavior := both)
/-- Bitwise logical AND of inverted `src1` with `src2`. -/
syntax_affixed (suffixes := lq) "andn" : x64_rm_reg_reg_op
/-- Parallel deposit of low bits of `src1` at bit positions set in `src2`. -/
syntax_affixed (suffixes := lq) "pdep" : x64_rm_reg_reg_op
/-- Parallel extract of bits of `src1` at bit positions set in `src2`. -/
syntax_affixed (suffixes := lq) "pext" : x64_rm_reg_reg_op

/-- Shift and rotate mnemonics (1- or 2-operand forms). -/
declare_syntax_cat x64_shift_op (behavior := both)
/-- Shift logical left. -/
syntax_affixed (suffixes := bwlq) "shl" : x64_shift_op
/-- Shift arithmetic left. -/
syntax_affixed (suffixes := bwlq) "sal" : x64_shift_op
/-- Shift logical right. -/
syntax_affixed (suffixes := bwlq) "shr" : x64_shift_op
/-- Shift arithmetic right. -/
syntax_affixed (suffixes := bwlq) "sar" : x64_shift_op
/-- Rotate left. -/
syntax_affixed (suffixes := bwlq) "rol" : x64_shift_op
/-- Rotate right. -/
syntax_affixed (suffixes := bwlq) "ror" : x64_shift_op
/-- Rotate through carry left. -/
syntax_affixed (suffixes := bwlq) "rcl" : x64_shift_op
/-- Rotate through carry right. -/
syntax_affixed (suffixes := bwlq) "rcr" : x64_shift_op

/-- Double-precision shift (`shld*`, `shrd*`) mnemonics (3-operand form). -/
declare_syntax_cat x64_shd_op (behavior := both)
/-- Double-precision shift left. -/
syntax_affixed (suffixes := wlq) "shld" : x64_shd_op
/-- Double-precision shift right. -/
syntax_affixed (suffixes := wlq) "shrd" : x64_shd_op

/-- Byte swap (`bswap*`) mnemonics (1 register operand). -/
declare_syntax_cat x64_bswap_op (behavior := both)
/-- Byte-order swap (endianness reversal). -/
syntax_affixed (suffixes := lq) "bswap" : x64_bswap_op

/-- Stack push (`push*`) mnemonics (1 operand). -/
declare_syntax_cat x64_push_op (behavior := both)
/-- Push operand onto stack. -/
syntax_affixed (suffixes := bwlq) "push" : x64_push_op

/-- Stack pop (`pop*`) mnemonics (1 operand). -/
declare_syntax_cat x64_pop_op (behavior := both)
/-- Pop value from stack into operand. -/
syntax_affixed (suffixes := bwlq) "pop" : x64_pop_op

declare_affixes string_widths
  | /-- 8-bit (byte) elements. -/        "b"
  | /-- 16-bit (word) elements. -/       "w"
  | /-- 32-bit (doubleword) elements. -/ "l"
  | /-- 64-bit (quadword) elements. -/   "q"

/-- String instruction (`movs*`, `stos*`) mnemonics, whose operands are implicit. -/
declare_syntax_cat x64_string_op (behavior := both)
/-- Move one element from `(%rsi)` to `(%rdi)`, stepping both pointers. -/
syntax_affixed (suffixes := string_widths) "movs" : x64_string_op
/-- Store the accumulator to `(%rdi)`, stepping the pointer. -/
syntax_affixed (suffixes := string_widths) "stos" : x64_string_op

/-- Loop (`loop*`, `loope*`/`loopz*`, `loopne*`/`loopnz*`) mnemonics taking a target label. -/
declare_syntax_cat x64_loop_op (behavior := both)
/-- Decrement `rcx`/`ecx`/`cx` and jump to label if nonzero. -/
syntax_affixed (suffixes := wlq) "loop" : x64_loop_op
/-- Decrement `rcx`/`ecx`/`cx` and jump to label if nonzero and `ZF = 1`. -/
syntax_affixed (suffixes := wlq) "loope" : x64_loop_op
/-- Decrement `rcx`/`ecx`/`cx` and jump to label if nonzero and `ZF = 1` (alias of `loope`). -/
syntax_affixed (suffixes := wlq) "loopz" : x64_loop_op
/-- Decrement `rcx`/`ecx`/`cx` and jump to label if nonzero and `ZF = 0`. -/
syntax_affixed (suffixes := wlq) "loopne" : x64_loop_op
/-- Decrement `rcx`/`ecx`/`cx` and jump to label if nonzero and `ZF = 0` (alias of `loopne`). -/
syntax_affixed (suffixes := wlq) "loopnz" : x64_loop_op

/-- Conditional jump (`j<cc>`) mnemonics taking a target label. -/
declare_syntax_cat x64_jcc_op (behavior := both)
/-- Conditional relative jump to label if condition holds. -/
syntax_affixed (suffixes := cc) "j" : x64_jcc_op

declare_syntax_cat x64_prefetch_op (behavior := both)
syntax &"prefetcht0" : x64_prefetch_op
syntax &"prefetcht1" : x64_prefetch_op
syntax &"prefetcht2" : x64_prefetch_op
syntax &"prefetchnta" : x64_prefetch_op

/-- No-operation (`nop`, `nopw`, `nopl`, `nopq`) mnemonics. -/
declare_syntax_cat x64_nop_op (behavior := both)
/-- No operation. -/
syntax_affixed (suffixes := wlq) "nop" : x64_nop_op

-- ============================================================================
-- Instruction, Directive & Program Syntax
-- ============================================================================

/-- X64 instruction statement with instruction-specific arity and operand categories. -/
declare_syntax_cat x64_instr (behavior := both)
syntax withPosition(x64_bin_op ppSpace lineEq x64_operand ", " lineEq x64_operand) : x64_instr
syntax withPosition(x64_rm_reg_op ppSpace lineEq x64_operand ", " lineEq x64_reg) : x64_instr
syntax withPosition(x64_cmov_op ppSpace lineEq x64_operand ", " lineEq x64_reg) : x64_instr
syntax withPosition(x64_unary_op ppSpace lineEq x64_operand) : x64_instr
syntax withPosition(x64_set_op ppSpace lineEq x64_operand) : x64_instr
syntax withPosition(x64_imul_op ppSpace lineEq x64_operand) : x64_instr
syntax withPosition(x64_imul_op ppSpace lineEq x64_operand ", " lineEq x64_operand) : x64_instr
syntax withPosition(x64_imul_op ppSpace lineEq x64_operand ", " lineEq x64_operand ", " lineEq x64_reg) : x64_instr
syntax withPosition(x64_mulx_op ppSpace lineEq x64_operand ", " lineEq x64_reg ", " lineEq x64_reg) : x64_instr
syntax withPosition(&"movsx" ppSpace lineEq x64_reg ", " lineEq x64_reg) : x64_instr
syntax withPosition(&"movzx" ppSpace lineEq x64_reg ", " lineEq x64_reg) : x64_instr
syntax withPosition(x64_ext_mov_op ppSpace lineEq x64_operand ", " lineEq x64_reg) : x64_instr
syntax withPosition(x64_lea_op ppSpace lineEq x64_mem ", " lineEq x64_reg) : x64_instr
syntax withPosition(x64_avx_op ppSpace lineEq x64_avx_operand ", " lineEq x64_avx_operand (lineEq x64_avx_mask)?) : x64_instr
syntax withPosition(&"sha256rnds2" ppSpace lineEq x64_avx_operand ", " lineEq x64_avx_operand) : x64_instr
syntax withPosition(&"sha256rnds2" ppSpace lineEq x64_avx_reg ", "  x64_avx_operand ", " lineEq x64_avx_operand) : x64_instr
syntax withPosition(x64_avx3_op ppSpace lineEq x64_avx_operand ", " lineEq x64_avx_operand ", " lineEq x64_avx_operand (lineEq x64_avx_mask)?) : x64_instr
syntax withPosition(x64_avx_imm_op ppSpace lineEq x64_imm ", " lineEq x64_avx_operand ", " lineEq x64_avx_operand) : x64_instr
syntax withPosition(x64_avx_lane_op ppSpace lineEq x64_avx_operand ", " lineEq x64_avx_operand) : x64_instr
syntax withPosition(x64_avx3_lane_op ppSpace lineEq x64_avx_operand ", " lineEq x64_avx_operand ", " lineEq x64_avx_operand (lineEq x64_avx_mask)?) : x64_instr
syntax withPosition(x64_vpcmp_op ppSpace lineEq x64_avx_operand ", " lineEq x64_avx_operand ", " lineEq x64_avx_reg (lineEq x64_avx_mask)?) : x64_instr
syntax withPosition(x64_vpcmp_op ppSpace lineEq x64_avx_operand ", " lineEq x64_avx_operand ", " lineEq x64_kreg (lineEq x64_avx_mask)?) : x64_instr
syntax withPosition(x64_avx_lane_imm_op ppSpace lineEq x64_imm ", " lineEq x64_avx_operand ", " lineEq x64_avx_operand (lineEq x64_avx_mask)?) : x64_instr
syntax withPosition(x64_sse_shift_op ppSpace lineEq x64_avx_shift_count ", " lineEq x64_avx_operand) : x64_instr
syntax withPosition(x64_avx_shift_op ppSpace lineEq x64_avx_shift_count ", " lineEq x64_avx_operand ", " lineEq x64_avx_operand (lineEq x64_avx_mask)?) : x64_instr
syntax withPosition(x64_avx3_imm_op ppSpace lineEq x64_imm ", " lineEq x64_avx_operand ", " lineEq x64_avx_operand ", " lineEq x64_avx_operand (lineEq x64_avx_mask)?) : x64_instr
syntax withPosition(x64_avx3_lane_imm_op ppSpace lineEq x64_imm ", " lineEq x64_avx_operand ", " lineEq x64_avx_operand ", " lineEq x64_avx_operand (lineEq x64_avx_mask)?) : x64_instr
syntax (priority := low) withPosition(x64_mov_gp_op ppSpace lineEq x64_avx_reg ", " lineEq x64_operand) : x64_instr
syntax (priority := low) withPosition(x64_mov_gp_op ppSpace lineEq x64_operand ", " lineEq x64_avx_reg) : x64_instr
syntax (priority := low) withPosition(x64_vmov_gp_op ppSpace lineEq x64_avx_reg ", " lineEq x64_avx_reg) : x64_instr
syntax withPosition(x64_vmov_gp_op ppSpace lineEq x64_avx_reg ", " lineEq x64_operand) : x64_instr
syntax withPosition(x64_vmov_gp_op ppSpace lineEq x64_operand ", " lineEq x64_avx_reg) : x64_instr
syntax &"vzeroupper" : x64_instr
syntax withPosition(x64_kmov_op ppSpace lineEq x64_koperand ", " lineEq x64_koperand) : x64_instr
syntax withPosition(x64_xchg_op ppSpace lineEq x64_operand ", " lineEq x64_operand) : x64_instr
syntax withPosition(x64_rorx_op ppSpace lineEq x64_operand ", " lineEq x64_operand ", " lineEq x64_reg) : x64_instr
syntax withPosition(x64_reg_rm_reg_op ppSpace lineEq x64_reg ", " lineEq x64_operand ", " lineEq x64_reg) : x64_instr
syntax withPosition(x64_rm_reg_reg_op ppSpace lineEq x64_operand ", " lineEq x64_reg ", " lineEq x64_reg) : x64_instr
syntax withPosition(x64_shift_op ppSpace lineEq x64_operand) : x64_instr
syntax withPosition(x64_shift_op ppSpace lineEq x64_shift_count ", " lineEq x64_operand) : x64_instr
syntax withPosition(x64_shd_op ppSpace lineEq x64_shift_count ", " lineEq x64_reg ", " lineEq x64_operand) : x64_instr
syntax withPosition(x64_bswap_op ppSpace lineEq x64_reg) : x64_instr
syntax withPosition(x64_push_op ppSpace lineEq x64_operand) : x64_instr
syntax withPosition(x64_pop_op ppSpace lineEq x64_operand) : x64_instr
syntax x64_string_op : x64_instr
syntax withPosition(&"rep" ppSpace lineEq x64_string_op) : x64_instr
/-- 32-bit addressing, which the implicit operands of a string instruction cannot show. -/
syntax withPosition(&"addr32" ppSpace lineEq x64_string_op) : x64_instr
syntax withPosition(&"addr32" ppSpace lineEq &"rep" ppSpace lineEq x64_string_op) : x64_instr
syntax &"ret"  : x64_instr
syntax &"retq" : x64_instr
syntax &"cld"  : x64_instr
syntax &"std"  : x64_instr
syntax &"cbw"  : x64_instr
syntax &"cbtw" : x64_instr
syntax &"cwde" : x64_instr
syntax &"cwtl" : x64_instr
syntax &"cdqe" : x64_instr
syntax &"cltq" : x64_instr
syntax &"cwd"  : x64_instr
syntax &"cwtd" : x64_instr
syntax &"cdq"  : x64_instr
syntax &"cltd" : x64_instr
syntax &"cqo"  : x64_instr
syntax &"cqto" : x64_instr
syntax withPosition(&"call"  ppSpace lineEq x64_target) : x64_instr
syntax withPosition(&"callq" ppSpace lineEq x64_target) : x64_instr
syntax withPosition(&"jmp"   ppSpace lineEq x64_target) : x64_instr
syntax withPosition(&"jmpq"  ppSpace lineEq x64_target) : x64_instr
syntax &"nop" : x64_instr
syntax withPosition(x64_nop_op ppSpace lineEq x64_reg_or_mem) : x64_instr
syntax withPosition(x64_prefetch_op ppSpace lineEq x64_mem) : x64_instr
syntax withPosition(&"jrcxz" ppSpace lineEq x64_ident) : x64_instr
syntax withPosition(&"jecxz" ppSpace lineEq x64_ident) : x64_instr
syntax withPosition(&"jcxz"  ppSpace lineEq x64_ident) : x64_instr
syntax withPosition(x64_loop_op ppSpace lineEq x64_ident) : x64_instr
syntax withPosition(&"addr32" ppSpace lineEq x64_loop_op ppSpace lineEq x64_ident) : x64_instr
syntax withPosition(x64_jcc_op ppSpace lineEq x64_ident) : x64_instr

/-- X64 directive (label declaration, instruction, data word, alignment, nop directive, or Lean term antiquotation). -/
declare_syntax_cat x64_directive (behavior := both)
syntax withPosition(atomic(x64_ident lineEq ":")) ";"? : x64_directive
syntax x64_instr ";" : x64_directive
syntax withPosition(x64_instr notFollowedBy(lineEq (x64_ident <|> "," <|> x64_operand))) : x64_directive
syntax "❰" term "❱" ";"? : x64_directive
/-- Data word: `.short`, `.long` or `.quad` followed by a constant. -/
syntax withPosition(".short" ppSpace lineEq x64_const) ";"? : x64_directive
syntax withPosition(".long"  ppSpace lineEq x64_const) ";"? : x64_directive
syntax withPosition(".quad"  ppSpace lineEq x64_const) ";"? : x64_directive
/-- Alignment directive: `.align alignment` or `.align alignment, pad`. -/
syntax withPosition("." noWs &"align" ppSpace lineEq num (", " lineEq num)?) ";"? : x64_directive
/-- Single-instruction or minimum-size nop directive: `.nop` or `.nop size`. -/
syntax "." noWs &"nop" ";" : x64_directive
syntax withPosition("." noWs &"nop" notFollowedBy(lineEq (x64_ident <|> "," <|> x64_operand))) : x64_directive
syntax withPosition("." noWs &"nop" ppSpace lineEq num) ";"? : x64_directive
/-- Multi-byte nop directive: `.nops bytes`. -/
syntax withPosition("." noWs &"nops"  ppSpace lineEq num) ";"? : x64_directive

/-- Embedding of directives -/
syntax "⸨dir| " x64_directive " ⸩" : term

/-- X64 assembly program (sequence of directives). -/
declare_syntax_cat x64_prog (behavior := both)
syntax ppDedent((ppLine x64_directive)*) : x64_prog

/-- Inline unquoted X64 assembly block (`⸨prog| ...⸩`). -/
syntax "⸨prog|" x64_prog "⸩" : term

/-- Embedding of instructions (`⸨instr| addq %rax, %rbx ⸩ : Instr`). -/
syntax "⸨instr| " x64_instr " ⸩" : term

/-- Embedding of operands (`⸨operand| $1 ⸩ : Operand w`). -/
syntax "⸨operand| " x64_operand " ⸩" : term

/-- Embedding of memory operands (`⸨mem| 8(%rax, %rbx, 4) ⸩ : AddrExpr`). -/
syntax "⸨mem| " x64_mem " ⸩" : term

/-- Embedding of general-purpose registers (`⸨reg| %eax ⸩ : Reg .W32`). -/
syntax "⸨reg| " x64_reg " ⸩" : term

/-- Embedding of AVX registers (`⸨reg| %xmm0 ⸩ : AvxReg .W128`). -/
syntax "⸨reg| " x64_avx_reg " ⸩" : term

/-- Embedding of constant expressions (`⸨const| lbl+8 ⸩ : ConstExpr`). -/
syntax "⸨const| " x64_const " ⸩" : term

end Kraken.X64.Parser

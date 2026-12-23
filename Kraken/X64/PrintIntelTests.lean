module

import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel

open Lean Meta Kraken.X64 Kraken.X64.Parser

#guard toString (ShiftCountExpr.cl) == "cl"
#guard toString (ShiftCountExpr.imm8 (.int64 3)) == "3"
#guard toString (ShiftCountExpr.imm8 (.int64 (-1))) == "-1"
#guard toString (ShiftCountExpr.imm8 (.label "L")) == "OFFSET L"
#guard toString (ShiftCountExpr.imm8 (.add (.label "L") (.int64 4))) == "OFFSET (L + 4)"
#guard toString (ShiftCountExpr.imm8 (.sub (.label "b") (.label "a"))) == "OFFSET (b - a)"

#guard (Operation.shl (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "shl rbx, OFFSET L"
#guard (Operation.shr (w := .W64) (.reg .rbx) (.imm8 (.sub (.label "b") (.label "a")))).toStr ==
  "shr rbx, OFFSET (b - a)"
#guard (Operation.sar (w := .W64) (.reg .rbx) (.imm8 (.int64 3))).toStr == "sar rbx, 3"
#guard (Operation.sar (w := .W64) (.reg .rbx) (.imm8 (.int64 (-1)))).toStr == "sar rbx, -1"
#guard (Operation.shld (w := .W64) (.reg .rbx) .rax (.imm8 (.label "L"))).toStr ==
  "shld rbx, rax, OFFSET L"
#guard (Operation.shrd (w := .W64) (.reg .rbx) .rax .cl).toStr == "shrd rbx, rax, cl"
#guard (Operation.rol (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "rol rbx, OFFSET L"
#guard (Operation.ror (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "ror rbx, OFFSET L"
#guard (Operation.rcl (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "rcl rbx, OFFSET L"
#guard (Operation.rcr (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "rcr rbx, OFFSET L"

#guard (Operation.rorx (w := .W64) .rbx (.reg .rax) (.label "L")).toStr ==
  "rorx rbx, rax, OFFSET L"
#guard (Operation.rorx (w := .W64) .rbx (.reg .rax) (.sub (.label "b") (.label "a"))).toStr ==
  "rorx rbx, rax, OFFSET (b - a)"
#guard (Operation.rorx (w := .W64) .rbx (.reg .rax) (.int64 7)).toStr == "rorx rbx, rax, 7"

#guard (AvxOperation.pshufd (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "pshufd xmm6, xmm5, OFFSET L"
#guard (AvxOperation.pshufd (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.int64 0x1b)).toStr ==
  "pshufd xmm6, xmm5, 27"
#guard (AvxOperation.palignr (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "palignr xmm6, xmm5, OFFSET L"
#guard (AvxOperation.pblendw (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "pblendw xmm6, xmm5, OFFSET L"
#guard (AvxOperation.pclmulqdq (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "pclmulqdq xmm6, xmm5, OFFSET L"
#guard (AvxOperation.vpror .W32 (w := .W512) (.avx (.zmm .mm8)) (.avx (.zmm .mm7)) (.label "L")).toStr ==
  "vprord zmm8, zmm7, OFFSET L"
#guard (AvxOperation.vpsrl .W32 (w := .W128) (.avx (.xmm .mm10)) (.avx (.xmm .mm9)) (.imm8 (.label "L"))).toStr ==
  "vpsrld xmm10, xmm9, OFFSET L"
#guard (AvxOperation.vpsrl .W32 (w := .W128) (.avx (.xmm .mm10)) (.avx (.xmm .mm9)) (.imm8 (.int64 3))).toStr ==
  "vpsrld xmm10, xmm9, 3"
#guard (AvxOperation.vpsll .W64 (w := .W256) (.avx (.ymm .mm10)) (.avx (.ymm .mm9)) (.imm8 (.label "L"))).toStr ==
  "vpsllq ymm10, ymm9, OFFSET L"
#guard (AvxOperation.vpternlogd (w := .W512) (.avx (.zmm .mm13)) (.avx (.zmm .mm12)) (.avx (.zmm .mm11))
  (.label "L")).toStr == "vpternlogd zmm13, zmm12, zmm11, OFFSET L"
#guard (AvxOperation.vshufps (w := .W512) (.avx (.zmm .mm7)) (.avx (.zmm .mm6)) (.avx (.zmm .mm5))
  (.label "L")).toStr == "vshufps zmm7, zmm6, zmm5, OFFSET L"
#guard (AvxOperation.vinserti64x4 (w := .W512) (.avx (.zmm .mm16)) (.avx (.zmm .mm15)) (.avx (.ymm .mm14))
  (.label "L")).toStr == "vinserti64x4 zmm16, zmm15, ymm14, OFFSET L"
#guard (AvxOperation.vpclmulqdq (w := .W256) (.avx (.ymm .mm7)) (.avx (.ymm .mm6)) (.avx (.ymm .mm5))
  (.label "L")).toStr == "vpclmulqdq ymm7, ymm6, ymm5, OFFSET L"

private def toIntel (s : String) : MetaM String := do
  let p ← Meta.parse s
  return "\n".intercalate (p.map toString)

run_meta do
  let cases : List (String × String) := [
    ("movq $L, %rax", "mov rax, OFFSET L"),
    ("movq $3, %rax", "mov rax, 3"),
    ("shlq $L, %rbx", "shl rbx, OFFSET L"),
    ("shrq $3, %rbx", "shr rbx, 3"),
    ("sarq %cl, %rbx", "sar rbx, cl"),
    ("shldq $L, %rax, %rbx", "shld rbx, rax, OFFSET L"),
    ("rolq $L, %rbx", "rol rbx, OFFSET L"),
    ("rorxq $L, %rax, %rbx", "rorx rbx, rax, OFFSET L"),
    ("rorxq $b-a, %rax, %rbx", "rorx rbx, rax, OFFSET (b - a)"),
    ("pshufd $L, %xmm5, %xmm6", "pshufd xmm6, xmm5, OFFSET L"),
    ("palignr $L, %xmm5, %xmm6", "palignr xmm6, xmm5, OFFSET L"),
    ("pblendw $L, %xmm5, %xmm6", "pblendw xmm6, xmm5, OFFSET L"),
    ("pclmulqdq $L, %xmm5, %xmm6", "pclmulqdq xmm6, xmm5, OFFSET L"),
    ("vprord $L, %zmm7, %zmm8", "vprord zmm8, zmm7, OFFSET L"),
    ("vpsrld $L, %xmm9, %xmm10", "vpsrld xmm10, xmm9, OFFSET L"),
    ("vpsllq $L, %ymm9, %ymm10", "vpsllq ymm10, ymm9, OFFSET L"),
    ("vpternlogd $L, %zmm11, %zmm12, %zmm13", "vpternlogd zmm13, zmm12, zmm11, OFFSET L"),
    ("vshufps $L, %zmm5, %zmm6, %zmm7", "vshufps zmm7, zmm6, zmm5, OFFSET L"),
    ("vinserti64x4 $L, %ymm14, %zmm15, %zmm16", "vinserti64x4 zmm16, zmm15, ymm14, OFFSET L"),
    ("vpclmulqdq $L, %zmm5, %zmm6, %zmm7", "vpclmulqdq zmm7, zmm6, zmm5, OFFSET L"),
    ("vpbroadcastb %xmm1, %ymm2", "vpbroadcastb ymm2, xmm1"),
    ("vpbroadcastb %eax, %ymm2", "vpbroadcastb ymm2, eax"),
    ("vpbroadcastb (%rax), %xmm2", "vpbroadcastb xmm2, BYTE PTR [rax+0]"),
    ("vpbroadcastw 4(%rsp), %ymm3", "vpbroadcastw ymm3, WORD PTR [rsp+4]"),
    ("vpbroadcastd (%rax), %zmm4", "vpbroadcastd zmm4, DWORD PTR [rax+0]"),
    ("vpbroadcastq %rax, %zmm5", "vpbroadcastq zmm5, rax"),
    ("vpbroadcastq 8(%rsp), %zmm5", "vpbroadcastq zmm5, QWORD PTR [rsp+8]"),
    ("vbroadcasti128 (%rax), %ymm6", "vbroadcasti128 ymm6, XMMWORD PTR [rax+0]"),
    ("vbroadcasti32x4 (%rax), %zmm7", "vbroadcasti32x4 zmm7, XMMWORD PTR [rax+0]"),
    ("vbroadcasti64x2 16(%rsp), %ymm8", "vbroadcasti64x2 ymm8, XMMWORD PTR [rsp+16]"),
    ("vbroadcasti32x8 (%rax), %zmm9", "vbroadcasti32x8 zmm9, YMMWORD PTR [rax+0]"),
    ("vbroadcasti64x4 32(%rsp), %zmm10", "vbroadcasti64x4 zmm10, YMMWORD PTR [rsp+32]")
  ]
  for (att, expected) in cases do
    let got ← toIntel att
    unless got == expected do
      throwError s!"{att}: expected '{expected}', got '{got}'"

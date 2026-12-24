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
#guard (AvxOperation.vpternlog .W32 (w := .W512) (.avx (.zmm .mm13)) (.avx (.zmm .mm12)) (.avx (.zmm .mm11))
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
    ("vpternlogq $L, %ymm11, %ymm12, %ymm13", "vpternlogq ymm13, ymm12, ymm11, OFFSET L"),
    ("vshufps $L, %zmm5, %zmm6, %zmm7", "vshufps zmm7, zmm6, zmm5, OFFSET L"),
    ("vinserti64x4 $L, %ymm14, %zmm15, %zmm16", "vinserti64x4 zmm16, zmm15, ymm14, OFFSET L"),
    ("vpclmulqdq $L, %zmm5, %zmm6, %zmm7", "vpclmulqdq zmm7, zmm6, zmm5, OFFSET L"),
    ("kmovb %eax, %k0", "kmovb k0, eax"),
    ("kmovw (%rsp), %k1", "kmovw k1, WORD PTR [rsp+0]"),
    ("kmovd %k2, 8(%rsp)", "kmovd DWORD PTR [rsp+8], k2"),
    ("kmovq %k3, %r9", "kmovq r9, k3"),
    ("vmovups %zmm0, 64(%rsp){%k1}", "vmovups ZMMWORD PTR [rsp+64]{k1}, zmm0"),
    ("vmovdqu8 (%rsp), %zmm0{%k2}{z}", "vmovdqu8 zmm0{k2}{z}, ZMMWORD PTR [rsp+0]"),
    ("vmovdqa64 %ymm1, %ymm2{%k3}", "vmovdqa64 ymm2{k3}, ymm1"),
    ("vpaddb %zmm1, %zmm2, %zmm3{%k4}{z}", "vpaddb zmm3{k4}{z}, zmm2, zmm1"),
    ("vpermb %xmm1, %xmm2, %xmm3{%k5}", "vpermb xmm3{k5}, xmm2, xmm1"),
    ("vpunpcklbw %zmm1, %zmm2, %zmm3{%k6}{z}", "vpunpcklbw zmm3{k6}{z}, zmm2, zmm1"),
    ("vpternlogd $L, %zmm11, %zmm12, %zmm13{%k1}{z}", "vpternlogd zmm13{k1}{z}, zmm12, zmm11, OFFSET L"),
    ("vpternlogq $0xca, 8(%rsp){1to8}, %zmm12, %zmm13{%k2}", "vpternlogq zmm13{k2}, zmm12, QWORD PTR [rsp+8]{1to8}, 202"),
    ("vpandd (%rax){1to16}, %zmm1, %zmm2{%k1}{z}", "vpandd zmm2{k1}{z}, zmm1, DWORD PTR [rax+0]{1to16}"),
    ("vpandq (%rax){1to4}, %ymm1, %ymm2{%k3}", "vpandq ymm2{k3}, ymm1, QWORD PTR [rax+0]{1to4}"),
    ("vpandnd 4(%rax){1to8}, %ymm1, %ymm2", "vpandnd ymm2, ymm1, DWORD PTR [rax+4]{1to8}"),
    ("vpandnq (%rax){1to2}, %xmm1, %xmm2{%k4}{z}", "vpandnq xmm2{k4}{z}, xmm1, QWORD PTR [rax+0]{1to2}"),
    ("vpord (%rax){1to4}, %xmm1, %xmm2{%k5}", "vpord xmm2{k5}, xmm1, DWORD PTR [rax+0]{1to4}"),
    ("vporq (%rax){1to8}, %zmm1, %zmm2", "vporq zmm2, zmm1, QWORD PTR [rax+0]{1to8}"),
    ("vpxord (%rax){1to16}, %zmm1, %zmm2{%k6}", "vpxord zmm2{k6}, zmm1, DWORD PTR [rax+0]{1to16}"),
    ("vpxorq (%rax){1to8}, %zmm1, %zmm2{%k7}{z}", "vpxorq zmm2{k7}{z}, zmm1, QWORD PTR [rax+0]{1to8}"),
    ("vinserti64x4 $1, %ymm14, %zmm15, %zmm16{%k7}", "vinserti64x4 zmm16{k7}, zmm15, ymm14, 1"),
    ("vpcmpeqd %ymm1, %ymm2, %ymm3", "vpcmpeqd ymm3, ymm2, ymm1"),
    ("vpcmpgtq %xmm1, %xmm2, %xmm3", "vpcmpgtq xmm3, xmm2, xmm1"),
    ("vpcmpeqb %zmm1, %zmm2, %k0", "vpcmpeqb k0, zmm2, zmm1"),
    ("vpcmpltub %ymm1, %ymm2, %k1{%k2}", "vpcmpltub k1{k2}, ymm2, ymm1"),
    ("vpcmplew (%rax), %xmm2, %k3", "vpcmplew k3, xmm2, XMMWORD PTR [rax+0]"),
    ("vpcmpnltd 8(%rsp){1to16}, %zmm2, %k6{%k7}", "vpcmpnltd k6{k7}, zmm2, DWORD PTR [rsp+8]{1to16}"),
    ("vpcmpnleuq (%rax){1to2}, %xmm2, %k0{%k1}", "vpcmpnleuq k0{k1}, xmm2, QWORD PTR [rax+0]{1to2}"),
    ("vpcmpgtd %zmm1, %zmm2, %k1", "vpcmpgtd k1, zmm2, zmm1"),
    ("vpcmpnled %zmm1, %zmm2, %k1", "vpcmpgtd k1, zmm2, zmm1")
  ]
  for (att, expected) in cases do
    let got ← toIntel att
    unless got == expected do
      throwError s!"{att}: expected '{expected}', got '{got}'"

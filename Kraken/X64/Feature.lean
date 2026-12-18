module

public import Kraken.X64.Syntax
public import Lean.ToExpr
meta import Lean.Elab.Deriving.ToExpr

@[expose] public section

/-!
The instruction-set extensions an instruction needs, as reported by `cpuid`.
The processor raises #UD on an instruction whose extension it lacks.

Baseline x86-64, which includes SSE and SSE2, needs no extension.
A list holds every flag the SDM's detection procedure checks: AVX2 also needs AVX,
and every AVX-512 group also needs AVX-512F.
-/

inductive Feature
  | ssse3 | sse4_1 | sha | adx | bmi1 | bmi2 | lzcnt | popcnt
  | avx | avx2 | avx512f | avx512vl | avx512bw | avx512vbmi
  deriving Repr, BEq, DecidableEq, Hashable, Lean.ToExpr

/-- xmm16-31, ymm16-31 and zmm16-31 have an EVEX encoding only. -/
def RegMm.isHigh : RegMm → Bool
  | .mm0 | .mm1 | .mm2 | .mm3 | .mm4 | .mm5 | .mm6 | .mm7
  | .mm8 | .mm9 | .mm10 | .mm11 | .mm12 | .mm13 | .mm14 | .mm15 => false
  | _ => true

def AvxReg.isHigh {w} : AvxReg w → Bool
  | .xmm r | .ymm r | .zmm r => r.isHigh

def AvxRegOrMem.isHigh {w} : AvxRegOrMem w → Bool
  | .avx r => r.isHigh
  | .mem _ => false

def AvxShiftCount.isHigh : AvxShiftCount → Bool
  | .regOrMem m => m.isHigh
  | .imm8 _ => false

namespace AvxOperation

/-- The EVEX encoding: AVX-512F, and AVX-512VL below 512 bits. -/
def evex (w : AvxWidth) (more : List Feature := []) : List Feature :=
  .avx512f :: (if w == .W512 then more else .avx512vl :: more)

/-- The assembler picks EVEX at 512 bits or with a register 16 to 31, and VEX otherwise. -/
def vexOrEvex (w : AvxWidth) (high : Bool) (vex : List Feature) (more : List Feature := []) :
    List Feature :=
  if w == .W512 || high then evex w more else vex

/-- VEX integer operations need AVX2 at 256 bits. -/
def vexInt (w : AvxWidth) : List Feature :=
  if w == .W128 then [.avx] else [.avx, .avx2]

/-- EVEX operations on byte and word lanes need AVX-512BW. -/
def bw (n : Width) : List Feature :=
  if n == .W8 || n == .W16 then [.avx512bw] else []

/--
The extensions the instruction needs, for the encoding the assembler picks.
A form with no encoding (legacy SSE on ymm, `vpand` on zmm) gets those of its nearest one.
-/
def features {w} : AvxOperation w → List Feature
  | .movups .. | .movaps .. | .subps .. | .addps .. => []
  | .movdqu .. | .movdqa .. | .padd .. | .pand .. | .pandn .. | .por .. | .pxor .. => []
  | .psll .. | .psrl .. | .punpckl .. | .punpckh .. | .pshufd .. => []
  | .pshufb .. | .palignr .. => [.ssse3]
  | .pblendw .. => [.sse4_1]
  | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 .. => [.sha]
  | .vzeroupper => [.avx]
  | .vperm2i128 .. => [.avx, .avx2]
  -- `vmovd` and `vmovq` exist at 128 bits only, so EVEX needs no AVX-512VL.
  | .vmovIn _ r _ | .vmovOut _ _ r => if w == .W512 || r.isHigh then [.avx512f] else [.avx]
  | .vmovq r₁ r₂ => if w == .W512 || r₁.isHigh || r₂.isHigh then [.avx512f] else [.avx]
  | .vmovups d m | .vmovaps d m | .vmovdqu d m | .vmovdqa d m => vexOrEvex w (d.isHigh || m.isHigh) [.avx]
  | .vshufps d m₁ m₂ _ => vexOrEvex w (d.isHigh || m₁.isHigh || m₂.isHigh) [.avx]
  | .vpand d m₁ m₂ | .vpandn d m₁ m₂ | .vpor d m₁ m₂ | .vpxor d m₁ m₂ =>
    vexOrEvex w (d.isHigh || m₁.isHigh || m₂.isHigh) (vexInt w)
  | .vpshufb d m₁ m₂ => vexOrEvex w (d.isHigh || m₁.isHigh || m₂.isHigh) (vexInt w) [.avx512bw]
  | .vpadd n d m₁ m₂ | .vpunpckl n d m₁ m₂ | .vpunpckh n d m₁ m₂ =>
    vexOrEvex w (d.isHigh || m₁.isHigh || m₂.isHigh) (vexInt w) (bw n)
  -- The VEX shifts by an immediate take a register source only.
  | .vpsll n _ (.mem _) (.imm8 _) | .vpsrl n _ (.mem _) (.imm8 _) => evex w (bw n)
  | .vpsll n d m c | .vpsrl n d m c => vexOrEvex w (d.isHigh || m.isHigh || c.isHigh) (vexInt w) (bw n)
  | .vmovdqu32 .. | .vmovdqa32 .. | .vpror .. | .vpternlogd .. | .vinserti64x4 .. => evex w
  | .vpermi2 .W8 .. => evex w [.avx512vbmi]
  | .vpermi2 n .. => evex w (bw n)

end AvxOperation

def Operation.features {w} : Operation w → List Feature
  | .adcx .. | .adox .. => [.adx]
  | .mulx .. | .rorx .. | .shlx .. | .shrx .. | .sarx .. => [.bmi2]
  -- A processor without the extension runs `tzcnt` as `bsf` and `lzcnt` as `bsr`, not modeled.
  | .tzcnt .. => [.bmi1]
  | .lzcnt .. => [.lzcnt]
  | .popcnt .. => [.popcnt]
  | .mov .. | .movsx .. | .movzx .. | .push .. | .pop .. | .setcc .. | .cmovcc .. | .movs .. | .stos ..
  | .lea .. | .add .. | .adc .. | .inc .. | .dec .. | .neg .. | .sub .. | .sbb .. | .cmp .. | .mul ..
  | .imul1 .. | .imul .. | .div .. | .idiv .. | .test .. | .and .. | .not .. | .or .. | .xor ..
  | .shl .. | .shr .. | .sar .. | .shld .. | .shrd .. | .rol .. | .ror .. | .rcl .. | .rcr .. | .bswap ..
  | .bsf .. | .bsr .. | .btc .. | .xchg .. | .cld | .std | .jcc .. | .jrcxz .. | .jmp .. | .call .. | .ret
  | .nop | .prefetch .. => []

def Instr.features : Instr → List Feature
  | .regular _ _ op => op.features
  | .avx _ _ op => op.features

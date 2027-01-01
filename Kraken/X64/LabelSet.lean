module

public import Kraken.X64.Syntax

@[expose] public section

namespace Kraken.X64

def ConstExpr.usedLabels : ConstExpr → List Label
  | .label l => [l]
  | .int64 _ | .after_current_instruction => []
  | .add a b | .sub a b => a.usedLabels ++ b.usedLabels

def AddrExpr.usedLabels (a : AddrExpr) : List Label := a.disp.usedLabels

def RegOrMem.usedLabels {w} : RegOrMem w → List Label
  | .reg _ => []
  | .mem a => a.usedLabels

def AvxRegOrMem.usedLabels {w} : AvxRegOrMem w → List Label
  | .avx _ => []
  | .mem a => a.usedLabels

def Operand.usedLabels {w} : Operand w → List Label
  | .regOrMem o => o.usedLabels
  | .imm c => c.usedLabels

def ShiftCountExpr.usedLabels : ShiftCountExpr → List Label
  | .cl => []
  | .imm8 c => c.usedLabels

def AvxShiftCount.usedLabels : AvxShiftCount → List Label
  | .regOrMem o => o.usedLabels
  | .imm8 c => c.usedLabels

def RelRegOrMem.usedLabels : RelRegOrMem → List Label
  | .rel c => c.usedLabels
  | .reg _ => []
  | .mem a => a.usedLabels

def Operation.usedLabels {w} : Operation w → List Label
  | .mov d o | .add d o | .adc d o | .sub d o | .sbb d o | .and d o | .or d o | .xor d o
  | .cmp d o | .test d o | .bt d o | .bts d o | .btr d o | .btc d o => d.usedLabels ++ o.usedLabels
  | .movbe d m | .movsx d m | .movzx d m => d.usedLabels ++ m.usedLabels
  | .push o => o.usedLabels
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d
  | .div d | .idiv d | .xchg d _ => d.usedLabels
  | .cmovcc _ _ m | .adcx _ m | .adox _ m | .mulx _ _ m
  | .tzcnt _ m | .lzcnt _ m | .bsf _ m | .bsr _ m | .popcnt _ m
  | .shlx _ m _ | .shrx _ m _ | .sarx _ m _
  | .andn _ _ m | .bextr _ m _ | .blsi _ m | .blsmsk _ m | .blsr _ m
  | .bzhi _ m _ | .pdep _ _ m | .pext _ _ m => m.usedLabels
  | .rorx _ m i => m.usedLabels ++ i.usedLabels
  | .imul d m o => (d.elim [] RegOrMem.usedLabels) ++ m.usedLabels ++ o.usedLabels
  | .lea _ a | .prefetch _ a => a.usedLabels
  | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .rcl d c | .rcr d c
  | .shld d _ c | .shrd d _ c => d.usedLabels ++ c.usedLabels
  | .jcc _ l | .jrcxz l | .loop _ l => [l]
  | .jmp t | .call t => t.usedLabels
  | .movs _ | .stos _ | .cbw | .cwd | .bswap _ | .cld | .std | .ret | .nop => []

def AvxOperation.usedLabels {w} : AvxOperation w → List Label
  | .movups d m | .vmovups d m | .movaps d m | .vmovaps d m | .vmovdqa d m | .subps d m | .addps d m | .movdqu d m
  | .movdqa d m | .padd _ d m | .pcmpeq _ d m | .pshufb d m | .pand d m | .pandn d m | .por d m | .pxor d m
  | .punpckl _ d m | .punpckh _ d m
  | .vmovdqu d m | .sha256rnds2 d m | .sha256msg1 d m
  | .sha256msg2 d m | .vmovdqu32 d m | .vmovdqa32 d m => d.usedLabels ++ m.usedLabels
  | .pshufd d m i | .palignr d m i | .pblendw d m i | .pclmulqdq d m i | .vpror _ d m i =>
    d.usedLabels ++ m.usedLabels ++ i.usedLabels
  | .vpadd _ d m₁ m₂ | .vpcmpeq _ d m₁ m₂ | .vperm _ d m₁ m₂ | .vpshufb d m₁ m₂ | .vpermi2 _ d m₁ m₂
  | .vpand d m₁ m₂ | .vpandn d m₁ m₂ | .vpor d m₁ m₂ | .vpxor d m₁ m₂
  | .vpunpckl _ d m₁ m₂ | .vpunpckh _ d m₁ m₂ =>
    d.usedLabels ++ m₁.usedLabels ++ m₂.usedLabels
  | .vpternlog _ d m₁ m₂ i | .vshufps d m₁ m₂ i | .vinserti64x4 d m₁ m₂ i | .vperm2i128 d m₁ m₂ i
  | .vpclmulqdq d m₁ m₂ i =>
    d.usedLabels ++ m₁.usedLabels ++ m₂.usedLabels ++ i.usedLabels
  | .psll _ d c | .psrl _ d c => d.usedLabels ++ c.usedLabels
  | .vpsll _ d m c | .vpsrl _ d m c => d.usedLabels ++ m.usedLabels ++ c.usedLabels
  | .movToAvx _ _ m | .vmovIn _ _ m => m.usedLabels
  | .movFromAvx _ d _ | .vmovOut _ d _ => d.usedLabels
  | .vmovq _ _ | .vzeroupper => []
  | .vaddsd _ _ m | .vsubsd _ _ m | .vmulsd _ _ m | .vdivsd _ _ m | .vsqrtsd _ _ m
  | .vfmadd231sd _ _ m | .vucomisd _ m | .vcvttsd2si _ _ m => m.usedLabels
  | .vcvtsi2sd _ _ _ m => m.usedLabels
  | .vaddpd _ _ m | .vsubpd _ _ m | .vmulpd _ _ m | .vfmadd231pd _ _ m
  | .vbroadcastsd _ m | .vcvtps2pd _ m | .vunpcklpd _ _ m | .vunpckhpd _ _ m => m.usedLabels
  | .vinsertf128 _ _ m i => m.usedLabels ++ i.usedLabels
  | .vextractf128 d _ i => d.usedLabels ++ i.usedLabels
  | .vmovupd d m => d.usedLabels ++ m.usedLabels
  | .vpandq _ _ m | .vpxorq _ _ m => m.usedLabels
  | .vinsertf64x4 _ _ m i => m.usedLabels ++ i.usedLabels
  | .vextractf64x4 d _ i => d.usedLabels ++ i.usedLabels

def Instr.usedLabels : Instr → List Label
  | .regular _ _ op => op.usedLabels
  | .avx _ _ op => op.usedLabels

def Directive.usedLabels : Directive → List Label
  | .instr i => i.usedLabels
  | .word _ e => e.usedLabels
  | .label _ | .byteArray _ | .align _ _ | .nop _ | .nops _ => []

def Program.usedLabels (p : Program) : List Label := p.flatMap Directive.usedLabels

abbrev Program.LabelClosed (p : Program) : Prop := p.usedLabels ⊆ Kraken.Program.labels p

end Kraken.X64

module

public import Kraken.X64.PrintIntel

public section
/-!
# AT&T printer
Prints Kraken x64 syntax in the AT&T dialect accepted by `Kraken.X64.Parser.parse`.
The intended property is `parse (toATT p) = .ok p` for every program `p` that `parse`
can produce (see `PrintATTTests.lean`). Values outside the parser's image (e.g. `ConstExpr`
arithmetic) are still printed, but won't round-trip.

Mnemonics carry a width suffix whenever the operands may not determine the width
(immediates, memory), and are unsuffixed when a register operand always does.
-/
namespace Kraken.X64.ATT

def suffix : Width → String | .W8 => "b" | .W16 => "w" | .W32 => "l" | .W64 => "q"

def reg {w} (r : Reg w) : String := "%" ++ r.toStr

def avxReg {w} (r : AvxReg w) : String := "%" ++ toString r

private def constAux (paren : Bool) : ConstExpr → String
  | .label l => l
  | .int64 i => toString i
  | .add a b => let s := s!"{constAux true a}+{constAux true b}"; if paren then s!"({s})" else s
  | .sub a b => let s := s!"{constAux true a}-{constAux true b}"; if paren then s!"({s})" else s
  | e => toString e

def const (e : ConstExpr) : String := constAux false e

def addr (aw : Width) (a : AddrExpr) : String :=
  let disp := match a.base, a.disp with
    | some .rip, .sub e .after_current_instruction => const e
    | _, .int64 0 => ""
    | _, d => const d
  let base := match a.base with
    | some (.reg r) => reg (.low r aw)
    | some .rip => "%rip"
    | none => ""
  let idx := match a.idx with
    | some ⟨r, s⟩ => s!",{reg (.low r aw)},{s.bytes}"
    | none => ""
  -- Without registers, the displacement alone is an absolute address.
  if a.base.isNone && a.idx.isNone then const a.disp else s!"{disp}({base}{idx})"

def rm {w} (aw : Width) : RegOrMem w → String
  | .reg r => reg r
  | .mem a => addr aw a

def avxRm {w} (aw : Width) : AvxRegOrMem w → String
  | .avx r => avxReg r
  | .mem a => addr aw a

def operand {w} (aw : Width) : Operand w → String
  | .regOrMem x => rm aw x
  | .imm e => "$" ++ const e

def count : ShiftCountExpr → String
  | .cl => "%cl"
  | .imm8 e => "$" ++ const e

def avxCount (aw : Width) : AvxShiftCount → String
  | .regOrMem x => avxRm aw x
  | .imm8 e => "$" ++ const e

def target (aw : Width) : RelRegOrMem → String
  | .rel (.sub e .after_current_instruction) => const e
  | .rel e => const e
  | .reg r => "*" ++ reg r
  | .mem a => "*" ++ addr aw a

def operation {w} (aw : Width) (op : Operation w) : String :=
  let s := suffix w
  let one (mn a : String) := s!"{mn}{s} {a}"
  let two (mn a b : String) := s!"{mn}{s} {a}, {b}"
  match op with
  | .mov d x => two "mov" (operand aw x) (rm aw d)
  | .movbe d x => two "movbe" (rm aw x) (rm aw d)
  -- A memory source needs the suffixed form (`movsbl`, `movzwq`, `movslq`, ...) for its width.
  | .movsx (w' := w') d x@(.mem _) => s!"movs{suffix w'}{s} {rm aw x}, {rm aw d}"
  | .movzx (w' := w') d x@(.mem _) => s!"movz{suffix w'}{s} {rm aw x}, {rm aw d}"
  | .movsx d x => s!"movsx {rm aw x}, {rm aw d}"
  | .movzx d x => s!"movzx {rm aw x}, {rm aw d}"
  | .cbw => cbwName w
  | .cwd => cwdName w
  | .push x => one "push" (operand aw x)
  | .pop d => one "pop" (rm aw d)
  | .movs rep => s!"{stringPrefix aw rep}movs{s}"
  | .stos rep => s!"{stringPrefix aw rep}stos{s}"
  | .setcc cc d => s!"set{cc} {rm aw d}"
  | .cmovcc cc d x => s!"cmov{cc} {rm aw x}, {reg d}"
  | .lea d a => s!"lea {addr aw a}, {reg d}"
  | .add d x => two "add" (operand aw x) (rm aw d)
  | .adc d x => two "adc" (operand aw x) (rm aw d)
  | .adcx d x => s!"adcx {rm aw x}, {reg d}"
  | .adox d x => s!"adox {rm aw x}, {reg d}"
  | .inc d => one "inc" (rm aw d)
  | .dec d => one "dec" (rm aw d)
  | .neg d => one "neg" (rm aw d)
  | .sub d x => two "sub" (operand aw x) (rm aw d)
  | .sbb d x => two "sbb" (operand aw x) (rm aw d)
  | .cmp a b => two "cmp" (operand aw b) (rm aw a)
  | .mul x => one "mul" (rm aw x)
  | .mulx hi lo x => s!"mulx {rm aw x}, {reg lo}, {reg hi}"
  | .imul1 x => one "imul" (rm aw x)
  | .imul none a b => two "imul" (operand aw b) (rm aw a)
  | .imul (some d) a b => s!"imul{s} {operand aw b}, {rm aw a}, {rm aw d}"
  | .div x => one "div" (rm aw x)
  | .idiv x => one "idiv" (rm aw x)
  | .test a b => two "test" (operand aw b) (rm aw a)
  | .and d x => two "and" (operand aw x) (rm aw d)
  | .not d => one "not" (rm aw d)
  | .or d x => two "or" (operand aw x) (rm aw d)
  | .xor d x => two "xor" (operand aw x) (rm aw d)
  | .shl d c => two "shl" (count c) (rm aw d)
  | .shr d c => two "shr" (count c) (rm aw d)
  | .sar d c => two "sar" (count c) (rm aw d)
  | .shld d x c => s!"shld {count c}, {reg x}, {rm aw d}"
  | .shrd d x c => s!"shrd {count c}, {reg x}, {rm aw d}"
  | .rol d c => two "rol" (count c) (rm aw d)
  | .ror d c => two "ror" (count c) (rm aw d)
  | .rcl d c => two "rcl" (count c) (rm aw d)
  | .rcr d c => two "rcr" (count c) (rm aw d)
  | .bswap d => s!"bswap {reg d}"
  | .tzcnt d x => s!"tzcnt {rm aw x}, {reg d}"
  | .lzcnt d x => s!"lzcnt {rm aw x}, {reg d}"
  | .bsf d x => s!"bsf {rm aw x}, {reg d}"
  | .bsr d x => s!"bsr {rm aw x}, {reg d}"
  | .popcnt d x => s!"popcnt {rm aw x}, {reg d}"
  | .bt a b => two "bt" (operand aw b) (rm aw a)
  | .bts d x => two "bts" (operand aw x) (rm aw d)
  | .btr d x => two "btr" (operand aw x) (rm aw d)
  | .btc d x => two "btc" (operand aw x) (rm aw d)
  | .xchg d x => two "xchg" (reg x) (rm aw d)
  | .rorx d x imm => s!"rorx ${const imm}, {rm aw x}, {reg d}"
  | .shlx d x c => s!"shlx {reg c}, {rm aw x}, {reg d}"
  | .shrx d x c => s!"shrx {reg c}, {rm aw x}, {reg d}"
  | .sarx d x c => s!"sarx {reg c}, {rm aw x}, {reg d}"
  | .andn d a b => s!"andn {rm aw b}, {reg a}, {reg d}"
  | .bextr d x c => s!"bextr {reg c}, {rm aw x}, {reg d}"
  | .blsi d x => s!"blsi {rm aw x}, {reg d}"
  | .blsmsk d x => s!"blsmsk {rm aw x}, {reg d}"
  | .blsr d x => s!"blsr {rm aw x}, {reg d}"
  | .bzhi d x i => s!"bzhi {reg i}, {rm aw x}, {reg d}"
  | .pdep d x m => s!"pdep {rm aw m}, {reg x}, {reg d}"
  | .pext d x m => s!"pext {rm aw m}, {reg x}, {reg d}"
  | .cld => "cld"
  | .std => "std"
  | .jcc cc l => s!"j{cc} {l}"
  | .jrcxz l => match aw with | .W16 => s!"jcxz {l}" | .W32 => s!"jecxz {l}" | _ => s!"jrcxz {l}"
  | .loop cond l =>
    let sfx := match aw with | .W16 => "w" | .W32 => "l" | _ => ""
    s!"loop{cond.elim "" toString}{sfx} {l}"
  | .jmp t => s!"jmp {target aw t}"
  | .call t => s!"call {target aw t}"
  | .ret => "ret"
  | .nop => "nop"
  | .prefetch h a => s!"prefetch{h} {addr aw a}"

def avxOperation {w} (aw : Width) (op : AvxOperation w) : String :=
  let two (mn : String) {w} (d x : AvxRegOrMem w) := s!"{mn} {avxRm aw x}, {avxRm aw d}"
  match op with
  | .movups d x => two "movups" d x
  | .vmovups d x => two "vmovups" d x
  | .movaps d x => two "movaps" d x
  | .vmovaps d x => two "vmovaps" d x
  | .vmovdqa d x => two "vmovdqa" d x
  | .subps d x => two "subps" d x
  | .addps d x => two "addps" d x
  | .movdqu d x => two "movdqu" d x
  | .movdqa d x => two "movdqa" d x
  | .movToAvx n d x => s!"{sseMovName n} {rm aw x}, {avxReg d}"
  | .movFromAvx n d x => s!"{sseMovName n} {avxReg x}, {rm aw d}"
  | .padd n d x => two s!"padd{laneSuffix n}" d x
  | .pcmpeq n d x => two s!"pcmpeq{laneSuffix n}" d x
  | .pshufb d x => two "pshufb" d x
  | .pand d x => two "pand" d x
  | .pandn d x => two "pandn" d x
  | .por d x => two "por" d x
  | .pxor d x => two "pxor" d x
  | .psll n d c => s!"psll{laneSuffix n} {avxCount aw c}, {avxRm aw d}"
  | .psrl n d c => s!"psrl{laneSuffix n} {avxCount aw c}, {avxRm aw d}"
  | .punpckl n d x => two s!"punpckl{unpackSuffix n}" d x
  | .punpckh n d x => two s!"punpckh{unpackSuffix n}" d x
  | .pshufd d x i => s!"pshufd ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .palignr d x i => s!"palignr ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .pblendw d x i => s!"pblendw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vmovdqu d x => two "vmovdqu" d x
  | .vmovIn n d x => s!"{vmovName n} {rm aw x}, {avxReg d}"
  | .vmovOut n d x => s!"{vmovName n} {avxReg x}, {rm aw d}"
  | .vmovq d x => s!"vmovq {avxReg x}, {avxReg d}"
  | .vzeroupper => "vzeroupper"
  | .sha256rnds2 d x => s!"sha256rnds2 %xmm0, {avxRm aw x}, {avxRm aw d}"
  | .sha256msg1 d x => two "sha256msg1" d x
  | .sha256msg2 d x => two "sha256msg2" d x
  | .vmovdqu32 d x => two "vmovdqu32" d x
  | .vmovdqa32 d x => two "vmovdqa32" d x
  | .vpadd n d a b => s!"vpadd{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpcmpeq n d a b => s!"vpcmpeq{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vperm n d a b => s!"vperm{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpror n d x i => s!"vpror{laneSuffix n} ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpternlog n d b c i => s!"vpternlog{laneSuffix n} ${const i}, {avxRm aw c}, {avxRm aw b}, {avxRm aw d}"
  | .vpshufb d a b => s!"vpshufb {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vshufps d a b i => s!"vshufps ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpermi2 n d a b => s!"vpermi2{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vinserti64x4 d a b i => s!"vinserti64x4 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpsll n d x c => s!"vpsll{laneSuffix n} {avxCount aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpsrl n d x c => s!"vpsrl{laneSuffix n} {avxCount aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpand d a b => s!"vpand {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpandn d a b => s!"vpandn {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpor d a b => s!"vpor {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpxor d a b => s!"vpxor {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpunpckl n d a b => s!"vpunpckl{unpackSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpunpckh n d a b => s!"vpunpckh{unpackSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vperm2i128 d a b i => s!"vperm2i128 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .pclmulqdq d x i => s!"pclmulqdq ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpclmulqdq d a b i => s!"vpclmulqdq ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vaddsd d a b => s!"vaddsd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vsubsd d a b => s!"vsubsd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vmulsd d a b => s!"vmulsd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vdivsd d a b => s!"vdivsd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vsqrtsd d a b => s!"vsqrtsd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vfmadd231sd d a b => s!"vfmadd231sd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vucomisd a b => s!"vucomisd {avxRm aw b}, {avxReg a}"
  | .vcvtsi2sd n d a b =>
    let suf := match n with | .W64 => "q" | _ => "l"
    s!"vcvtsi2sd{suf} {rm aw b}, {avxReg a}, {avxReg d}"
  | .vcvttsd2si n d a =>
    let suf := match n with | .W64 => "q" | _ => "l"
    s!"vcvttsd2si{suf} {avxRm aw a}, {reg d}"
  | .vpcmpeqd d a b => s!"vpcmpeqd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vpsrlq d a i => s!"vpsrlq ${const i}, {avxReg a}, {avxReg d}"
  | .vpsllq d a i => s!"vpsllq ${const i}, {avxReg a}, {avxReg d}"
  | .vaddpd d a b => s!"vaddpd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vsubpd d a b => s!"vsubpd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vmulpd d a b => s!"vmulpd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vfmadd231pd d a b => s!"vfmadd231pd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vbroadcastsd d a => s!"vbroadcastsd {avxRm aw a}, {avxReg d}"
  | .vcvtps2pd d a => s!"vcvtps2pd {avxRm aw a}, {avxReg d}"
  | .vunpcklpd d a b => s!"vunpcklpd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vunpckhpd d a b => s!"vunpckhpd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vinsertf128 d a b i => s!"vinsertf128 ${const i}, {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vextractf128 d a i => s!"vextractf128 ${const i}, {avxReg a}, {avxRm aw d}"
  | .vmovupd d x => two "vmovupd" d x
  | .vpandq d a b => s!"vpandq {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vpxorq d a b => s!"vpxorq {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vinsertf64x4 d a b i => s!"vinsertf64x4 ${const i}, {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vextractf64x4 d a i => s!"vextractf64x4 ${const i}, {avxReg a}, {avxRm aw d}"

def instr : Instr → String
  | .regular aw _ op => operation aw op
  | .avx aw _ op => avxOperation aw op

def directive : Directive → String
  | .instr i => instr i
  | .label l => s!"{l}:"
  | .byteArray bs => Kraken.PrintKit.byteArrayDirective bs
  | .word n e => s!"{dataWordDirective n} {const e}"
  | .align a none => s!".align {a}"
  | .align a (some p) => s!".align {a}, {p}"
  | .nop none => ".nop"
  | .nop (some n) => s!".nop {n}"
  | .nops n => s!".nops {n}"

end Kraken.X64.ATT

/-- Print a program in AT&T syntax, one directive per line. -/
def Kraken.X64.toATT (p : Program) : String :=
  Kraken.PrintKit.printProgram ATT.directive p

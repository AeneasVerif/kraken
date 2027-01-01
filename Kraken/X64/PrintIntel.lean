module

public import Kraken.PrintKit
public import Kraken.X64.Syntax

public section
/-!
# IntelPrinter
This file prints Kraken-supported x64 assembly in Intel syntax.
This is different from Parser.lean which expects AT&T syntax.
-/

open Kraken.PrintKit

namespace Kraken.X64

instance : ToString Reg64 where
  toString r := match r with
  | .rax => "rax" | .rbx => "rbx" | .rcx => "rcx" | .rdx => "rdx"
  | .rsi => "rsi" | .rdi => "rdi" | .rsp => "rsp" | .rbp => "rbp"
  | .r8  => "r8"  | .r9  => "r9"  | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

instance : ToString RegMm where
  toString r := match r with
  | .mm0  => "mm0"  | .mm1  => "mm1"  | .mm2  => "mm2"  | .mm3  => "mm3"
  | .mm4  => "mm4"  | .mm5  => "mm5"  | .mm6  => "mm6"  | .mm7  => "mm7"
  | .mm8  => "mm8"  | .mm9  => "mm9"  | .mm10 => "mm10" | .mm11 => "mm11"
  | .mm12 => "mm12" | .mm13 => "mm13" | .mm14 => "mm14" | .mm15 => "mm15"
  | .mm16 => "mm16" | .mm17 => "mm17" | .mm18 => "mm18" | .mm19 => "mm19"
  | .mm20 => "mm20" | .mm21 => "mm21" | .mm22 => "mm22" | .mm23 => "mm23"
  | .mm24 => "mm24" | .mm25 => "mm25" | .mm26 => "mm26" | .mm27 => "mm27"
  | .mm28 => "mm28" | .mm29 => "mm29" | .mm30 => "mm30" | .mm31 => "mm31"

def Reg.toStr {w} (r : Reg w) : String := match w, r with
  | .W64, .low r _ => toString r
  | .W32, .low r _ => match r with
    | .rax => "eax" | .rbx => "ebx" | .rcx => "ecx" | .rdx => "edx"
    | .rsi => "esi" | .rdi => "edi" | .rsp => "esp" | .rbp => "ebp"
    | .r8  => "r8d" | .r9  => "r9d" | .r10 => "r10d" | .r11 => "r11d"
    | .r12 => "r12d"| .r13 => "r13d"| .r14 => "r14d"| .r15 => "r15d"
  | .W16, .low r _ => match r with
    | .rax => "ax" | .rbx => "bx" | .rcx => "cx" | .rdx => "dx"
    | .rsi => "si" | .rdi => "di" | .rsp => "sp" | .rbp => "bp"
    | .r8  => "r8w" | .r9  => "r9w" | .r10 => "r10w" | .r11 => "r11w"
    | .r12 => "r12w"| .r13 => "r13w"| .r14 => "r14w"| .r15 => "r15w"
  | .W8, .low r _ => match r with
    | .rax => "al" | .rbx => "bl" | .rcx => "cl" | .rdx => "dl"
    | .rsi => "sil" | .rdi => "dil" | .rsp => "spl" | .rbp => "bpl"
    | .r8  => "r8b" | .r9  => "r9b" | .r10 => "r10b" | .r11 => "r11b"
    | .r12 => "r12b"| .r13 => "r13b"| .r14 => "r14b"| .r15 => "r15b"
  | .W8, .ah => "ah" | .W8, .bh => "bh" | .W8, .ch => "ch" | .W8, .dh => "dh"

instance {w} : ToString (Reg w) where toString := Reg.toStr

instance {w} : ToString (AvxReg w) where
  toString r := match r with
  | .xmm r => "x" ++ toString r
  | .ymm r => "y" ++ toString r
  | .zmm r => "z" ++ toString r

def RegOrRip.toStr (b : RegOrRip) (addr_w : Width := .W64) : String := match b with
  | .reg r => toString (Reg.low r addr_w)
  | .rip => "rip"
instance : ToString RegOrRip where toString b := b.toStr

def ConstExpr.toStr : ConstExpr → String
  | .label l => l
  | .int64 i => s!"{i}"
  | .after_current_instruction => "."
  | .add e1 e2 => parenAdd e1.toStr e2.toStr
  | .sub e1 e2 => parenSub e1.toStr e2.toStr
instance : ToString ConstExpr where toString := ConstExpr.toStr

def ConstExpr.toImmStr : ConstExpr → String
  | .int64 i => toString i
  | v => s!"OFFSET {v}"

/-- The assembler directive for a data word of `bytes` bytes. Sizes without a dedicated directive
use the GNU `.<n>byte` spelling. -/
def dataWordDirective : Nat → String :=
  dataWordDirectiveWith ".short" ".long" ".quad"

def AddrExpr.toStr (a : AddrExpr) (addr_w : Width := .W64) : String :=
  let dispStr := match a.base, a.disp with
    | .some .rip, .sub e .after_current_instruction => toString e
    | _, _ => toString a.disp
  "[" ++ "+".intercalate (
    (match a.base with | .some b => [b.toStr addr_w] | _ => [])
    ++ (match a.idx with | .some ⟨r, s⟩ => [s!"{Reg.low r addr_w}*{s.bytes}"] | _ => [])
    ++ [dispStr]
  ) ++ "]"

def RegOrMem.toStr {w} (rm : RegOrMem w) (addr_w : Width := .W64) : String := match rm with
  | .reg r => ToString.toString r
  | .mem a => match w with
    | .W64 => "QWORD PTR " ++ a.toStr addr_w
    | .W32 => "DWORD PTR " ++ a.toStr addr_w
    | .W16 => "WORD PTR " ++ a.toStr addr_w
    | .W8 => "BYTE PTR " ++ a.toStr addr_w
instance {w} : ToString (RegOrMem w) where toString rm := rm.toStr

def AvxRegOrMem.toStr {w} (rm : AvxRegOrMem w) (addr_w : Width := .W64) : String := match rm with
  | .avx r => ToString.toString r
  | .mem a => match w with
    | .W512 => "ZMMWORD PTR " ++ a.toStr addr_w
    | .W256 => "YMMWORD PTR " ++ a.toStr addr_w
    | .W128 => "XMMWORD PTR " ++ a.toStr addr_w
instance {w} : ToString (AvxRegOrMem w) where toString rm := rm.toStr

def Operand.toStr {w} (op : Operand w) (addr_w : Width := .W64) : String := match op with
  | .regOrMem rm => rm.toStr addr_w
  | .imm v => v.toImmStr
instance {w} : ToString (Operand w) where toString op := op.toStr

def RelRegOrMem.toStr (rel : RelRegOrMem) (addr_w : Width := .W64) : String := match rel with
  | .rel (.sub e .after_current_instruction) => toString e
  | .rel c => toString c
  | .reg r => toString r
  | .mem a => "QWORD PTR " ++ a.toStr addr_w
instance : ToString RelRegOrMem where toString rel := rel.toStr

instance : ToString CondCode where toString
  | .o => "o" | .no => "no" | .c => "b" | .nc => "ae" | .z => "e" | .nz => "ne" | .be => "be" | .a => "a"
  | .s => "s" | .ns => "ns" | .p => "p" | .np => "np" | .l => "l" | .ge => "ge" | .le => "le" | .g => "g"

instance : ToString ZfCond where toString
  | .e => "e" | .ne => "ne"

instance : ToString ShiftCountExpr where toString
  | .cl => "cl"
  | .imm8 v => v.toImmStr

def AvxShiftCount.toStr (c : AvxShiftCount) (addr_w : Width := .W64) : String := match c with
  | .regOrMem rm => rm.toStr addr_w
  | .imm8 v => v.toImmStr

instance : ToString PrefetchLevel where toString
  | .t0 => "t0" | .t1 => "t1" | .t2 => "t2" | .nta => "nta"

def stringSuffix : Width → String | .W8 => "b" | .W16 => "w" | .W32 => "d" | .W64 => "q"

/-- The mnemonic of `cbw`/`cwde`/`cdqe` at operand width `w`. -/
def cbwName : Width → String | .W16 => "cbw" | .W32 => "cwde" | _ => "cdqe"

/-- The mnemonic of `cwd`/`cdq`/`cqo` at operand width `w`. -/
def cwdName : Width → String | .W16 => "cwd" | .W32 => "cdq" | _ => "cqo"

/-- The prefixes of a string instruction: `addr32` for 32-bit addressing, which its implicit
    operands cannot show, then `rep` when repeated. -/
def stringPrefix (addr_w : Width) (rep : Bool) : String :=
  (if addr_w == .W32 then "addr32 " else "") ++ (if rep then "rep " else "")

def Operation.toStr {w} (op : Operation w) (addr_w : Width := .W64) : String :=
  let rm {u} (x : RegOrMem u) := x.toStr addr_w
  let opd {u} (x : Operand u) := x.toStr addr_w
  match op with
  | .mov dst src => op2 "mov" (rm dst) (opd src)
  | .movbe dst src => op2 "movbe" (rm dst) (rm src)
  | @Operation.movsx _ w' dst src =>
    -- Intel spells the 32-to-64-bit form `movsxd` (opcode 63 /r, AT&T `movslq`).
    op2 (if w == .W64 && w' == .W32 then "movsxd" else "movsx") (rm dst) (rm src)
  | .movzx dst src => op2 "movzx" (rm dst) (rm src)
  | .cbw => cbwName w
  | .cwd => cwdName w
  | .push src => op1 "push" (opd src)
  | .pop dst => op1 "pop" (rm dst)
  | .movs rep => s!"{stringPrefix addr_w rep}movs{stringSuffix w}"
  | .stos rep => s!"{stringPrefix addr_w rep}stos{stringSuffix w}"
  | .setcc cc dst => op1 s!"set{cc}" (rm dst)
  | .cmovcc cc dst src => op2 s!"cmov{cc}" (toString dst) (rm src)
  | .lea dst src => op2 "lea" (toString dst) (src.toStr addr_w)
  | .add dst src => op2 "add" (rm dst) (opd src)
  | .adc dst src => op2 "adc" (rm dst) (opd src)
  | .adcx dst src => op2 "adcx" (toString dst) (rm src)
  | .adox dst src => op2 "adox" (toString dst) (rm src)
  | .inc dst => op1 "inc" (rm dst)
  | .dec dst => op1 "dec" (rm dst)
  | .neg dst => op1 "neg" (rm dst)
  | .sub dst src => op2 "sub" (rm dst) (opd src)
  | .sbb dst src => op2 "sbb" (rm dst) (opd src)
  | .cmp a b => op2 "cmp" (rm a) (opd b)
  | .mul src => op1 "mul" (rm src)
  | .mulx hi lo src => op3 "mulx" (toString hi) (toString lo) (rm src)
  | .imul none src1 src2 => op2 "imul" (rm src1) (opd src2)
  | .imul (some dst) src1 src2 => op3 "imul" (rm dst) (rm src1) (opd src2)
  | .imul1 src => op1 "imul" (rm src)
  | .div src => op1 "div" (rm src)
  | .idiv src => op1 "idiv" (rm src)
  | .test a b => op2 "test" (rm a) (opd b)
  | .and dst src => op2 "and" (rm dst) (opd src)
  | .not dst => op1 "not" (rm dst)
  | .or dst src => op2 "or" (rm dst) (opd src)
  | .xor dst src => op2 "xor" (rm dst) (opd src)
  | .shl dst cnt => op2 "shl" (rm dst) (toString cnt)
  | .shr dst cnt => op2 "shr" (rm dst) (toString cnt)
  | .sar dst cnt => op2 "sar" (rm dst) (toString cnt)
  | .shld dst src cnt => op3 "shld" (rm dst) (toString src) (toString cnt)
  | .shrd dst src cnt => op3 "shrd" (rm dst) (toString src) (toString cnt)
  | .rol dst cnt => op2 "rol" (rm dst) (toString cnt)
  | .ror dst cnt => op2 "ror" (rm dst) (toString cnt)
  | .rcl dst cnt => op2 "rcl" (rm dst) (toString cnt)
  | .rcr dst cnt => op2 "rcr" (rm dst) (toString cnt)
  | .bswap dst => op1 "bswap" (toString dst)
  | .tzcnt dst src => op2 "tzcnt" (toString dst) (rm src)
  | .lzcnt dst src => op2 "lzcnt" (toString dst) (rm src)
  | .bsf dst src => op2 "bsf" (toString dst) (rm src)
  | .bsr dst src => op2 "bsr" (toString dst) (rm src)
  | .popcnt dst src => op2 "popcnt" (toString dst) (rm src)
  | .bt a b => op2 "bt" (rm a) (opd b)
  | .bts dst src => op2 "bts" (rm dst) (opd src)
  | .btr dst src => op2 "btr" (rm dst) (opd src)
  | .btc dst src => op2 "btc" (rm dst) (opd src)
  | .xchg dst src => op2 "xchg" (rm dst) (toString src)
  | .rorx dst src imm => op3 "rorx" (toString dst) (rm src) imm.toImmStr
  | .shlx dst src cnt => op3 "shlx" (toString dst) (rm src) (toString cnt)
  | .shrx dst src cnt => op3 "shrx" (toString dst) (rm src) (toString cnt)
  | .sarx dst src cnt => op3 "sarx" (toString dst) (rm src) (toString cnt)
  | .andn dst src1 src2 => op3 "andn" (toString dst) (toString src1) (rm src2)
  | .bextr dst src ctrl => op3 "bextr" (toString dst) (rm src) (toString ctrl)
  | .blsi dst src => op2 "blsi" (toString dst) (rm src)
  | .blsmsk dst src => op2 "blsmsk" (toString dst) (rm src)
  | .blsr dst src => op2 "blsr" (toString dst) (rm src)
  | .bzhi dst src idx => op3 "bzhi" (toString dst) (rm src) (toString idx)
  | .pdep dst src mask => op3 "pdep" (toString dst) (toString src) (rm mask)
  | .pext dst src mask => op3 "pext" (toString dst) (toString src) (rm mask)
  | .cld => "cld"
  | .std => "std"
  | .jcc cc l => op1 s!"j{cc}" l
  | .jrcxz l => match addr_w with | .W16 => op1 "jcxz" l | .W32 => op1 "jecxz" l | _ => op1 "jrcxz" l
  | .loop cond l =>
    let pfx := match addr_w with | .W16 => "addr16 " | .W32 => "addr32 " | _ => ""
    op1 s!"{pfx}loop{cond.elim "" toString}" l
  | .jmp tgt => op1 "jmp" (tgt.toStr addr_w)
  | .call tgt => op1 "call" (tgt.toStr addr_w)
  | .ret => "ret"
  | .nop => "nop"
  | .prefetch h src => op1 s!"prefetch{h}" s!"BYTE PTR {src.toStr addr_w}"
instance {w} : ToString (Operation w) where toString op := op.toStr

/-- The mnemonic of a legacy SSE move between a vector register and 32 or 64 bits elsewhere. -/
def sseMovName (n : Width) : String := if n == .W32 then "movd" else "movq"

/-- The mnemonic of a VEX move between a vector register and 32 or 64 bits elsewhere. -/
def vmovName (n : Width) : String := if n == .W32 then "vmovd" else "vmovq"

/-- The mnemonic suffix of packed `n`-bit lanes. -/
def laneSuffix : Width → String | .W8 => "b" | .W16 => "w" | .W32 => "d" | .W64 => "q"

/-- The mnemonic suffix of an unpack of `n`-bit lanes: the lane width, then that of a pair of lanes. -/
def unpackSuffix : Width → String | .W8 => "bw" | .W16 => "wd" | .W32 => "dq" | .W64 => "qdq"

def AvxOperation.toStr {w} (op : AvxOperation w) (addr_w : Width := .W64) : String :=
  let arm {u} (x : AvxRegOrMem u) := x.toStr addr_w
  let two (mn : String) {u} (d x : AvxRegOrMem u) := op2 mn (arm d) (arm x)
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
  | .movToAvx n d x => op2 (sseMovName n) (toString d) (x.toStr addr_w)
  | .movFromAvx n d x => op2 (sseMovName n) (d.toStr addr_w) (toString x)
  | .padd n d x => two s!"padd{laneSuffix n}" d x
  | .pcmpeq n d x => two s!"pcmpeq{laneSuffix n}" d x
  | .pshufb d x => two "pshufb" d x
  | .pand d x => two "pand" d x
  | .pandn d x => two "pandn" d x
  | .por d x => two "por" d x
  | .pxor d x => two "pxor" d x
  | .psll n d count => op2 s!"psll{laneSuffix n}" (arm d) (count.toStr addr_w)
  | .psrl n d count => op2 s!"psrl{laneSuffix n}" (arm d) (count.toStr addr_w)
  | .punpckl n d x => two s!"punpckl{unpackSuffix n}" d x
  | .punpckh n d x => two s!"punpckh{unpackSuffix n}" d x
  | .pshufd d x imm => op3 "pshufd" (arm d) (arm x) imm.toImmStr
  | .palignr d x imm => op3 "palignr" (arm d) (arm x) imm.toImmStr
  | .pblendw d x imm => op3 "pblendw" (arm d) (arm x) imm.toImmStr
  | .vmovdqu d x => two "vmovdqu" d x
  | .vmovIn n d x => op2 (vmovName n) (toString d) (x.toStr addr_w)
  | .vmovOut n d x => op2 (vmovName n) (d.toStr addr_w) (toString x)
  | .vmovq d x => op2 "vmovq" (toString d) (toString x)
  | .vzeroupper => "vzeroupper"
  | .sha256rnds2 d x => op3 "sha256rnds2" (arm d) (arm x) "xmm0"
  | .sha256msg1 d x => two "sha256msg1" d x
  | .sha256msg2 d x => two "sha256msg2" d x
  | .vmovdqu32 d x => two "vmovdqu32" d x
  | .vmovdqa32 d x => two "vmovdqa32" d x
  | .vpadd n d a b => op3 s!"vpadd{laneSuffix n}" (arm d) (arm a) (arm b)
  | .vpcmpeq n d a b => op3 s!"vpcmpeq{laneSuffix n}" (arm d) (arm a) (arm b)
  | .vperm n d a b => op3 s!"vperm{laneSuffix n}" (arm d) (arm a) (arm b)
  | .vpror n d x imm => op3 s!"vpror{laneSuffix n}" (arm d) (arm x) imm.toImmStr
  | .vpternlog n d b c imm => op4 s!"vpternlog{laneSuffix n}" (arm d) (arm b) (arm c) imm.toImmStr
  | .vpshufb d a b => op3 "vpshufb" (arm d) (arm a) (arm b)
  | .vshufps d a b imm => op4 "vshufps" (arm d) (arm a) (arm b) imm.toImmStr
  | .vpermi2 n d a b => op3 s!"vpermi2{laneSuffix n}" (arm d) (arm a) (arm b)
  | .vinserti64x4 d a b imm => op4 "vinserti64x4" (arm d) (arm a) (arm b) imm.toImmStr
  | .vpsll n d x count => op3 s!"vpsll{laneSuffix n}" (arm d) (arm x) (count.toStr addr_w)
  | .vpsrl n d x count => op3 s!"vpsrl{laneSuffix n}" (arm d) (arm x) (count.toStr addr_w)
  | .vpand d a b => op3 "vpand" (arm d) (arm a) (arm b)
  | .vpandn d a b => op3 "vpandn" (arm d) (arm a) (arm b)
  | .vpor d a b => op3 "vpor" (arm d) (arm a) (arm b)
  | .vpxor d a b => op3 "vpxor" (arm d) (arm a) (arm b)
  | .vpunpckl n d a b => op3 s!"vpunpckl{unpackSuffix n}" (arm d) (arm a) (arm b)
  | .vpunpckh n d a b => op3 s!"vpunpckh{unpackSuffix n}" (arm d) (arm a) (arm b)
  | .vperm2i128 d a b imm => op4 "vperm2i128" (arm d) (arm a) (arm b) imm.toImmStr
  | .pclmulqdq d x imm => op3 "pclmulqdq" (arm d) (arm x) imm.toImmStr
  | .vpclmulqdq d a b imm => op4 "vpclmulqdq" (arm d) (arm a) (arm b) imm.toImmStr
  | .vaddsd d a b => op3 "vaddsd" (toString d) (toString a) (arm b)
  | .vsubsd d a b => op3 "vsubsd" (toString d) (toString a) (arm b)
  | .vmulsd d a b => op3 "vmulsd" (toString d) (toString a) (arm b)
  | .vdivsd d a b => op3 "vdivsd" (toString d) (toString a) (arm b)
  | .vsqrtsd d a b => op3 "vsqrtsd" (toString d) (toString a) (arm b)
  | .vfmadd231sd d a b => op3 "vfmadd231sd" (toString d) (toString a) (arm b)
  | .vucomisd a b => op2 "vucomisd" (toString a) (arm b)
  | .vcvtsi2sd _ d a b => op3 "vcvtsi2sd" (toString d) (toString a) (b.toStr addr_w)
  | .vcvttsd2si _ d a => op2 "vcvttsd2si" (toString d) (arm a)
  | .vpcmpeqd d a b => op3 "vpcmpeqd" (toString d) (toString a) (arm b)
  | .vpsrlq d a imm => op3 "vpsrlq" (toString d) (toString a) imm.toImmStr
  | .vpsllq d a imm => op3 "vpsllq" (toString d) (toString a) imm.toImmStr
  | .vaddpd d a b => op3 "vaddpd" (toString d) (toString a) (arm b)
  | .vsubpd d a b => op3 "vsubpd" (toString d) (toString a) (arm b)
  | .vmulpd d a b => op3 "vmulpd" (toString d) (toString a) (arm b)
  | .vfmadd231pd d a b => op3 "vfmadd231pd" (toString d) (toString a) (arm b)
  | .vbroadcastsd d a => op2 "vbroadcastsd" (toString d) (arm a)
  | .vcvtps2pd d a => op2 "vcvtps2pd" (toString d) (arm a)
  | .vunpcklpd d a b => op3 "vunpcklpd" (toString d) (toString a) (arm b)
  | .vunpckhpd d a b => op3 "vunpckhpd" (toString d) (toString a) (arm b)
  | .vinsertf128 d a b imm => op4 "vinsertf128" (toString d) (toString a) (arm b) imm.toImmStr
  | .vextractf128 d a imm => op3 "vextractf128" (arm d) (toString a) imm.toImmStr
  | .vmovupd d x => two "vmovupd" d x
  | .vpandq d a b => op3 "vpandq" (toString d) (toString a) (arm b)
  | .vpxorq d a b => op3 "vpxorq" (toString d) (toString a) (arm b)
  | .vinsertf64x4 d a b imm => op4 "vinsertf64x4" (toString d) (toString a) (arm b) imm.toImmStr
  | .vextractf64x4 d a imm => op3 "vextractf64x4" (arm d) (toString a) imm.toImmStr

instance : ToString Instr where
  toString i := match i with
  | .regular a _ o => o.toStr a
  | .avx a _ o => o.toStr a

instance : ToString Directive where
  toString
  | .instr i => ToString.toString i
  | .label l => s!"{l}:"
  | .byteArray bs => byteArrayDirective bs
  | .word n e => s!"{dataWordDirective n} {e}"
  | .align a none => s!".align {a}"
  | .align a (some p) => s!".align {a}, {p}"
  | .nop none => ".nop"
  | .nop (some n) => s!".nop {n}"
  | .nops n => s!".nops {n}"

end Kraken.X64

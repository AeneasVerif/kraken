module

public import Kraken.X64.Syntax

public section
/-!
# IntelPrinter
This file prints Kraken-supported x64 assembly in Intel syntax.
This is different from Parser.lean which expects AT&T syntax.
-/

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
  | .add e1 e2 => s!"({e1.toStr} + {e2.toStr})"
  | .sub e1 e2 => s!"({e1.toStr} - {e2.toStr})"
instance : ToString ConstExpr where toString := ConstExpr.toStr

def ConstExpr.toImmStr : ConstExpr → String
  | .int64 i => toString i
  | v => s!"OFFSET {v}"

/-- The assembler directive for a data word of `bytes` bytes. Sizes without a dedicated directive
use the GNU `.<n>byte` spelling. -/
def dataWordDirective : Nat → String
  | 1 => ".byte" | 2 => ".short" | 4 => ".long" | 8 => ".quad"
  | n => s!".{n}byte"

def AddrExpr.toStr (a : AddrExpr) (addr_w : Width := .W64) : String :=
  let dispStr := match a.base, a.disp with
    -- Unwrap RIP-relative displacements back to just the label for printing
    -- (like RelRegOrMem.toStr below)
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
  | .bcst laneW a =>
    s!"{(RegOrMem.mem a : RegOrMem laneW).toStr addr_w}\{1to{w.bits / laneW.bits}}"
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

instance : ToString Signedness where toString
  | .signed => "" | .unsigned => "u"

/-- The condition-code and signedness stem of a `pcmp*`/`vpcmp*` mnemonic.
Signed `.nle` prints as `gt` (the dedicated 6-byte EVEX/VEX `vpcmpgt*` encoding emitted by
compilers), whereas unsigned `.nle` prints as `nleu` (`vpcmpgtu*` does not exist). -/
def PcmpCondCode.toStr (cc : PcmpCondCode) (s : Signedness) : String :=
  let stem := match cc, s with
    | .nle, .signed => "gt"
    | .nle, .unsigned => "nle"
    | .eq, _ => "eq" | .lt, _ => "lt" | .le, _ => "le" | .neq, _ => "neq" | .nlt, _ => "nlt"
  s!"{stem}{s}"

instance : ToString ShiftCountExpr where toString
  | .cl => "cl"
  | .imm8 v => v.toImmStr

instance : ToString RegK where toString
  | .k0 => "k0" | .k1 => "k1" | .k2 => "k2" | .k3 => "k3"
  | .k4 => "k4" | .k5 => "k5" | .k6 => "k6" | .k7 => "k7"

/-- The writemask suffix of a destination operand: empty, `{k1}`, or `{k1}{z}`. -/
def AvxMask.toStr : AvxMask → String
  | .none => ""
  | .merge k => s!"\{{k}}"
  | .zero k => s!"\{{k}}\{z}"

def AvxShiftCount.toStr (c : AvxShiftCount) (addr_w : Width := .W64) : String := match c with
  | .regOrMem rm => rm.toStr addr_w
  | .imm8 v => v.toImmStr

instance : ToString PrefetchLevel where toString
  | .t0 => "t0" | .t1 => "t1" | .t2 => "t2" | .nta => "nta"

/-- The width letter Intel syntax gives a string instruction. -/
def stringSuffix : Width → String | .W8 => "b" | .W16 => "w" | .W32 => "d" | .W64 => "q"

/-- The mnemonic of `cbw`/`cwde`/`cdqe` at operand width `w`. -/
def cbwName : Width → String | .W16 => "cbw" | .W32 => "cwde" | _ => "cdqe"

/-- The mnemonic of `cwd`/`cdq`/`cqo` at operand width `w`. -/
def cwdName : Width → String | .W16 => "cwd" | .W32 => "cdq" | _ => "cqo"

/-- The prefixes of a string instruction: `addr32` for 32-bit addressing, which its implicit
    operands cannot show, then `rep` when repeated. -/
def stringPrefix (addr_w : Width) (rep : Bool) : String :=
  (if addr_w == .W32 then "addr32 " else "") ++ (if rep then "rep " else "")

/-- The mnemonic suffix of packed `n`-bit lanes. -/
def laneSuffix : Width → String | .W8 => "b" | .W16 => "w" | .W32 => "d" | .W64 => "q"

/-- The general-purpose register operand of a `w`-bit opmask move: 64 bits wide for `kmovq`, else 32. -/
def kmovReg (w : Width) (r : Reg64) : Reg (if w == .W64 then .W64 else .W32) := .low r _

def KOperand.toStr (o : KOperand) (w : Width) (addr_w : Width := .W64) : String := match o with
  | .k r => toString r
  | .reg r => toString (kmovReg w r)
  | .mem a => (RegOrMem.mem a : RegOrMem w).toStr addr_w

def Operation.toStr {w} (op : Operation w) (addr_w : Width := .W64) : String := match op with
  | .mov dst src => s!"mov {dst.toStr addr_w}, {src.toStr addr_w}"
  | .movbe dst src => s!"movbe {dst.toStr addr_w}, {src.toStr addr_w}"
  | @Operation.movsx _ w' dst src =>
    -- Intel spells the 32-to-64-bit form `movsxd` (opcode 63 /r, AT&T `movslq`).
    let m := if w == .W64 && w' == .W32 then "movsxd" else "movsx"
    s!"{m} {dst.toStr addr_w}, {src.toStr addr_w}"
  | .movzx dst src => s!"movzx {dst.toStr addr_w}, {src.toStr addr_w}"
  | .cbw => cbwName w
  | .cwd => cwdName w
  | .push src => s!"push {src.toStr addr_w}"
  | .pop dst => s!"pop {dst.toStr addr_w}"
  | .movs rep => s!"{stringPrefix addr_w rep}movs{stringSuffix w}"
  | .stos rep => s!"{stringPrefix addr_w rep}stos{stringSuffix w}"
  | .setcc cc dst => s!"set{cc} {dst.toStr addr_w}"
  | .cmovcc cc dst src => s!"cmov{cc} {dst}, {src.toStr addr_w}"
  | .lea dst src => s!"lea {dst}, {src.toStr addr_w}"
  | .add dst src => s!"add {dst.toStr addr_w}, {src.toStr addr_w}"
  | .adc dst src => s!"adc {dst.toStr addr_w}, {src.toStr addr_w}"
  | .adcx dst src => s!"adcx {dst}, {src.toStr addr_w}"
  | .adox dst src => s!"adox {dst}, {src.toStr addr_w}"
  | .inc dst => s!"inc {dst.toStr addr_w}"
  | .dec dst => s!"dec {dst.toStr addr_w}"
  | .neg dst => s!"neg {dst.toStr addr_w}"
  | .sub dst src => s!"sub {dst.toStr addr_w}, {src.toStr addr_w}"
  | .sbb dst src => s!"sbb {dst.toStr addr_w}, {src.toStr addr_w}"
  | .cmp a b => s!"cmp {a.toStr addr_w}, {b.toStr addr_w}"
  | .mul src => s!"mul {src.toStr addr_w}"
  | .mulx hi lo src => s!"mulx {hi}, {lo}, {src.toStr addr_w}"
  | .imul none src1 src2 => s!"imul {src1.toStr addr_w}, {src2.toStr addr_w}"
  | .imul (some dst) src1 src2 => s!"imul {dst.toStr addr_w}, {src1.toStr addr_w}, {src2.toStr addr_w}"
  | .imul1 src => s!"imul {src.toStr addr_w}"
  | .div src => s!"div {src.toStr addr_w}"
  | .idiv src => s!"idiv {src.toStr addr_w}"
  | .test a b => s!"test {a.toStr addr_w}, {b.toStr addr_w}"
  | .and dst src => s!"and {dst.toStr addr_w}, {src.toStr addr_w}"
  | .not dst => s!"not {dst.toStr addr_w}"
  | .or dst src => s!"or {dst.toStr addr_w}, {src.toStr addr_w}"
  | .xor dst src => s!"xor {dst.toStr addr_w}, {src.toStr addr_w}"
  | .shl dst cnt => s!"shl {dst.toStr addr_w}, {cnt}"
  | .shr dst cnt => s!"shr {dst.toStr addr_w}, {cnt}"
  | .sar dst cnt => s!"sar {dst.toStr addr_w}, {cnt}"
  | .shld dst src cnt => s!"shld {dst.toStr addr_w}, {src}, {cnt}"
  | .shrd dst src cnt => s!"shrd {dst.toStr addr_w}, {src}, {cnt}"
  | .rol dst cnt => s!"rol {dst.toStr addr_w}, {cnt}"
  | .ror dst cnt => s!"ror {dst.toStr addr_w}, {cnt}"
  | .rcl dst cnt => s!"rcl {dst.toStr addr_w}, {cnt}"
  | .rcr dst cnt => s!"rcr {dst.toStr addr_w}, {cnt}"
  | .bswap dst => s!"bswap {dst}"
  | .tzcnt dst src => s!"tzcnt {dst}, {src.toStr addr_w}"
  | .lzcnt dst src => s!"lzcnt {dst}, {src.toStr addr_w}"
  | .bsf dst src => s!"bsf {dst}, {src.toStr addr_w}"
  | .bsr dst src => s!"bsr {dst}, {src.toStr addr_w}"
  | .popcnt dst src => s!"popcnt {dst}, {src.toStr addr_w}"
  | .bt a b => s!"bt {a.toStr addr_w}, {b.toStr addr_w}"
  | .bts dst src => s!"bts {dst.toStr addr_w}, {src.toStr addr_w}"
  | .btr dst src => s!"btr {dst.toStr addr_w}, {src.toStr addr_w}"
  | .btc dst src => s!"btc {dst.toStr addr_w}, {src.toStr addr_w}"
  | .xchg dst src => s!"xchg {dst.toStr addr_w}, {src}"
  | .rorx dst src imm => s!"rorx {dst}, {src.toStr addr_w}, {imm.toImmStr}"
  | .shlx dst src cnt => s!"shlx {dst}, {src.toStr addr_w}, {cnt}"
  | .shrx dst src cnt => s!"shrx {dst}, {src.toStr addr_w}, {cnt}"
  | .sarx dst src cnt => s!"sarx {dst}, {src.toStr addr_w}, {cnt}"
  | .andn dst src1 src2 => s!"andn {dst}, {src1}, {src2.toStr addr_w}"
  | .bextr dst src ctrl => s!"bextr {dst}, {src.toStr addr_w}, {ctrl}"
  | .blsi dst src => s!"blsi {dst}, {src.toStr addr_w}"
  | .blsmsk dst src => s!"blsmsk {dst}, {src.toStr addr_w}"
  | .blsr dst src => s!"blsr {dst}, {src.toStr addr_w}"
  | .bzhi dst src idx => s!"bzhi {dst}, {src.toStr addr_w}, {idx}"
  | .pdep dst src mask => s!"pdep {dst}, {src}, {mask.toStr addr_w}"
  | .pext dst src mask => s!"pext {dst}, {src}, {mask.toStr addr_w}"
  | .cld => "cld"
  | .std => "std"
  | .jcc cc l => s!"j{cc} {l}"
  | .jrcxz l => match addr_w with | .W16 => s!"jcxz {l}" | .W32 => s!"jecxz {l}" | _ => s!"jrcxz {l}"
  | .loop cond l =>
    let pfx := match addr_w with | .W16 => "addr16 " | .W32 => "addr32 " | _ => ""
    s!"{pfx}loop{cond.elim "" toString} {l}"
  | .jmp tgt => s!"jmp {tgt.toStr addr_w}"
  | .call tgt => s!"call {tgt.toStr addr_w}"
  | .ret => "ret"
  | .nop => "nop"
  | .prefetch h src => s!"prefetch{h} BYTE PTR {src.toStr addr_w}"
  | .kmov dst src => s!"kmov{laneSuffix w} {dst.toStr w addr_w}, {src.toStr w addr_w}"
instance {w} : ToString (Operation w) where toString op := op.toStr

/-- The mnemonic of a legacy SSE move between a vector register and 32 or 64 bits elsewhere. -/
def sseMovName (n : Width) : String := if n == .W32 then "movd" else "movq"

/-- The mnemonic of a VEX move between a vector register and 32 or 64 bits elsewhere. -/
def vmovName (n : Width) : String := if n == .W32 then "vmovd" else "vmovq"

/-- The mnemonic suffix of an unpack of `n`-bit lanes: the lane width, then that of a pair of lanes. -/
def unpackSuffix : Width → String | .W8 => "bw" | .W16 => "wd" | .W32 => "dq" | .W64 => "qdq"

def AvxOperation.toStr {w} (op : AvxOperation w) (addr_w : Width := .W64) : String := match op with
  | .movups dst src => s!"movups {dst.toStr addr_w}, {src.toStr addr_w}"
  | .vmovups dst src mask => s!"vmovups {dst.toStr addr_w}{mask.toStr}, {src.toStr addr_w}"
  | .movaps dst src => s!"movaps {dst.toStr addr_w}, {src.toStr addr_w}"
  | .vmovaps dst src mask => s!"vmovaps {dst.toStr addr_w}{mask.toStr}, {src.toStr addr_w}"
  | .vmovdqa dst src l mask =>
    s!"{match l with | some n => s!"vmovdqa{n.bits}" | none => "vmovdqa"} {dst.toStr addr_w}{mask.toStr}, {src.toStr addr_w}"
  | .subps dst src => s!"subps {dst.toStr addr_w}, {src.toStr addr_w}"
  | .addps dst src => s!"addps {dst.toStr addr_w}, {src.toStr addr_w}"
  | .movdqu dst src => s!"movdqu {dst.toStr addr_w}, {src.toStr addr_w}"
  | .movdqa dst src => s!"movdqa {dst.toStr addr_w}, {src.toStr addr_w}"
  | .movToAvx n dst src => s!"{sseMovName n} {dst}, {src.toStr addr_w}"
  | .movFromAvx n dst src => s!"{sseMovName n} {dst.toStr addr_w}, {src}"
  | .padd n dst src => s!"padd{laneSuffix n} {dst.toStr addr_w}, {src.toStr addr_w}"
  | .pcmp cc s n dst src => s!"pcmp{cc.toStr s}{laneSuffix n} {dst.toStr addr_w}, {src.toStr addr_w}"
  | .pshufb dst src => s!"pshufb {dst.toStr addr_w}, {src.toStr addr_w}"
  | .pand dst src => s!"pand {dst.toStr addr_w}, {src.toStr addr_w}"
  | .pandn dst src => s!"pandn {dst.toStr addr_w}, {src.toStr addr_w}"
  | .por dst src => s!"por {dst.toStr addr_w}, {src.toStr addr_w}"
  | .pxor dst src => s!"pxor {dst.toStr addr_w}, {src.toStr addr_w}"
  | .psll n dst count => s!"psll{laneSuffix n} {dst.toStr addr_w}, {count.toStr addr_w}"
  | .psrl n dst count => s!"psrl{laneSuffix n} {dst.toStr addr_w}, {count.toStr addr_w}"
  | .punpckl n dst src => s!"punpckl{unpackSuffix n} {dst.toStr addr_w}, {src.toStr addr_w}"
  | .punpckh n dst src => s!"punpckh{unpackSuffix n} {dst.toStr addr_w}, {src.toStr addr_w}"
  | .pshufd dst src imm => s!"pshufd {dst.toStr addr_w}, {src.toStr addr_w}, {imm.toImmStr}"
  | .palignr dst src imm => s!"palignr {dst.toStr addr_w}, {src.toStr addr_w}, {imm.toImmStr}"
  | .pblendw dst src imm => s!"pblendw {dst.toStr addr_w}, {src.toStr addr_w}, {imm.toImmStr}"
  | .vmovdqu dst src l mask =>
    s!"{match l with | some n => s!"vmovdqu{n.bits}" | none => "vmovdqu"} {dst.toStr addr_w}{mask.toStr}, {src.toStr addr_w}"
  | .vmovIn n dst src => s!"{vmovName n} {dst}, {src.toStr addr_w}"
  | .vmovOut n dst src => s!"{vmovName n} {dst.toStr addr_w}, {src}"
  | .vmovq dst src => s!"vmovq {dst}, {src}"
  | .vzeroupper => "vzeroupper"
  | .sha256rnds2 dst src => s!"sha256rnds2 {dst.toStr addr_w}, {src.toStr addr_w}, xmm0"
  | .sha256msg1 dst src => s!"sha256msg1 {dst.toStr addr_w}, {src.toStr addr_w}"
  | .sha256msg2 dst src => s!"sha256msg2 {dst.toStr addr_w}, {src.toStr addr_w}"
  | .vpadd n dst a b mask =>
    s!"vpadd{laneSuffix n} {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vpcmp cc s n (.avx dst) a b mask =>
    let m := mask.elim "" (s!"\{{·}}")
    s!"vpcmp{cc.toStr s}{laneSuffix n} {dst}{m}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vpcmp cc s n (.k dst) a b mask =>
    let m := mask.elim "" (s!"\{{·}}")
    s!"vpcmp{cc.toStr s}{laneSuffix n} {dst}{m}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vperm n dst a b mask =>
    s!"vperm{laneSuffix n} {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vpror n dst src imm mask =>
    s!"vpror{laneSuffix n} {dst.toStr addr_w}{mask.toStr}, {src.toStr addr_w}, {imm.toImmStr}"
  | .vpternlog n dst b c imm mask =>
    s!"vpternlog{laneSuffix n} {dst.toStr addr_w}{mask.toStr}, {b.toStr addr_w}, {c.toStr addr_w}, {imm.toImmStr}"
  | .vpshufb dst a b mask =>
    s!"vpshufb {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vshufps dst a b imm mask =>
    s!"vshufps {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}, {imm.toImmStr}"
  | .vpermi2 n dst a b mask =>
    s!"vpermi2{laneSuffix n} {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vinserti64x4 dst a b imm mask =>
    s!"vinserti64x4 {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}, {imm.toImmStr}"
  | .vpsll n dst src count mask =>
    s!"vpsll{laneSuffix n} {dst.toStr addr_w}{mask.toStr}, {src.toStr addr_w}, {count.toStr addr_w}"
  | .vpsrl n dst src count mask =>
    s!"vpsrl{laneSuffix n} {dst.toStr addr_w}{mask.toStr}, {src.toStr addr_w}, {count.toStr addr_w}"
  | .vpand dst a b l mask =>
    s!"vpand{l.elim "" laneSuffix} {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vpandn dst a b l mask =>
    s!"vpandn{l.elim "" laneSuffix} {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vpor dst a b l mask =>
    s!"vpor{l.elim "" laneSuffix} {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vpxor dst a b l mask =>
    s!"vpxor{l.elim "" laneSuffix} {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vpunpckl n dst a b mask =>
    s!"vpunpckl{unpackSuffix n} {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vpunpckh n dst a b mask =>
    s!"vpunpckh{unpackSuffix n} {dst.toStr addr_w}{mask.toStr}, {a.toStr addr_w}, {b.toStr addr_w}"
  | .vperm2i128 dst a b imm =>
    s!"vperm2i128 {dst.toStr addr_w}, {a.toStr addr_w}, {b.toStr addr_w}, {imm.toImmStr}"
  | .pclmulqdq dst src imm => s!"pclmulqdq {dst.toStr addr_w}, {src.toStr addr_w}, {imm.toImmStr}"
  | .vpclmulqdq dst a b imm =>
    s!"vpclmulqdq {dst.toStr addr_w}, {a.toStr addr_w}, {b.toStr addr_w}, {imm.toImmStr}"
instance {w} : ToString (Operation w) where toString op := op.toStr

instance : ToString Instr where
  toString i := match i with
  | .regular a _ o => o.toStr a
  | .avx a _ o => o.toStr a

instance : ToString Directive where
  toString
  | .instr i => ToString.toString i
  | .label l => s!"{l}:"
  | .byteArray bs => ".byte "++", ".intercalate (bs.toList.map (fun b => s!"{b}"))
  | .word n e => s!"{dataWordDirective n} {e}"
  | .align a none => s!".align {a}"
  | .align a (some p) => s!".align {a}, {p}"
  | .nop none => ".nop"
  | .nop (some n) => s!".nop {n}"
  | .nops n => s!".nops {n}"

end Kraken.X64

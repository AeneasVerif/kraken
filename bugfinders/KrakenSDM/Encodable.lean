module

public import KrakenSDM.Encode

open Kraken.X64

/-!
# Which instructions have an encoding

Kraken's syntax admits instructions no assembler accepts (two memory operands, an index register
`rsp`, `ah` next to `r8`), because a program that assembles cannot contain them. The theorems hold
for such an instruction vacuously. This file says, in Kraken's own terms, which instructions an
assembler accepts (`Instr.isEncodable`), separately from which ones `KrakenSDM` covers so far
(`Instr.inScope`). `Proofs/Encodable.lean` proves that the encoder produces an encoding exactly
when both hold, so neither the encoder nor this file can silently drop an instruction.

Constants: any constant is in scope, whatever its spelling (literal, label, `.`, sums).
`isEncodable i val` checks the value `val` gives it, which is what the assembler and linker write
into the instruction, against the slot's range. The statement values constants with Kraken's own
`ConstExpr.interp!`, under which an unresolved label has the opaque value `unresolvedLabel`: the
theorems hold there too, for whatever value that is.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- `r` can only be named with a REX prefix: `spl`, `bpl`, `sil`, `dil`, and `r8`..`r15` at any
width. -/
def _root_.Kraken.X64.Reg.needsRex {w} : Reg w → Bool
  | .low r .W8 => 4 ≤ r.num
  | .low r _ => 8 ≤ r.num
  | _ => false

/-- `ah`, `bh`, `ch` and `dh`, which cannot be named in an instruction with a REX prefix. -/
def _root_.Kraken.X64.Reg.isHigh {w} : Reg w → Bool
  | .low _ _ => false
  | _ => true

/-- The memory operands in scope: every memory operand x86-64 can encode, that is, a base register
with or without an index, no base (an absolute address, or an index alone) with or without an
index, or `rip` without an index. `rip` with an index has no encoding at all. -/
def _root_.Kraken.X64.AddrExpr.inScope (m : AddrExpr) : Bool :=
  match m.base, m.idx with
  | some .rip, some _ => false
  | _, _ => true

/-- An assembler accepts the memory operand: the index is not `rsp`, and the displacement's value
fits in 32 bits (for `rip`, its value is already relative to the end of the instruction). -/
def _root_.Kraken.X64.AddrExpr.ok (val : Val) (m : AddrExpr) : Bool :=
  m.idx.all (·.reg != .rsp) && fitsSigned 32 (val m.disp).toInt

/-- The memory operand names `r8`..`r15` as base or index, which takes a REX prefix. -/
def _root_.Kraken.X64.AddrExpr.needsRex (m : AddrExpr) : Bool :=
  (match m.base with | some (.reg b) => 8 ≤ b.num | _ => false) || m.idx.any (8 ≤ ·.reg.num)

def _root_.Kraken.X64.RegOrMem.inScope {w} : RegOrMem w → Bool | .reg _ => true | .mem m => m.inScope
def _root_.Kraken.X64.RegOrMem.ok {w} (val : Val) : RegOrMem w → Bool | .reg _ => true | .mem m => m.ok val
def _root_.Kraken.X64.RegOrMem.needsRex {w} : RegOrMem w → Bool | .reg r => r.needsRex | .mem m => m.needsRex
def _root_.Kraken.X64.RegOrMem.isHigh {w} : RegOrMem w → Bool | .reg r => r.isHigh | .mem _ => false

def _root_.Kraken.X64.RelRegOrMem.inScope : RelRegOrMem → Bool | .mem m => m.inScope | _ => true
/-- A relative target is a 32-bit offset from the end of the instruction. -/
def _root_.Kraken.X64.RelRegOrMem.ok (val : Val) : RelRegOrMem → Bool
  | .rel c => fitsSigned 32 (val c).toInt
  | .reg _ => true
  | .mem m => m.ok val

def _root_.Kraken.X64.AvxRegOrMem.inScope {w} : AvxRegOrMem w → Bool | .avx _ => true | .mem m => m.inScope
def _root_.Kraken.X64.AvxShiftCount.inScope : AvxShiftCount → Bool | .imm8 _ => true | .regOrMem r => r.inScope

/-- The lane widths of the packed logical shifts (`psll`, `psrl`, `vpsll`, `vpsrl`): words,
doublewords and quadwords (`pshiftForms`). -/
def shiftLane : Width → Bool
  | .W8 => false
  | _ => true

/-- The REX rule: an instruction naming `ah`..`dh` cannot have a REX prefix, which a 64-bit
operand size or any operand that `needsRex` requires. -/
def rexOk (w : Width) (needsRex isHigh : Bool) : Bool := !(isHigh && (w == .W64 || needsRex))

/-- `mov` between the accumulator and an absolute address whose displacement has a value, which
`A0`-`A3` encode with the full 64-bit address (`moffsAddr`). -/
def moffsOk (val : Val) {w : Width} : Dst w → RegOrMem w → Bool
  | .reg r, .mem m | .mem m, .reg r => (moffsAddr val r m).isSome
  | _, _ => false

/-- An immediate value an assembler accepts for an operation of width `w`: at 64 bits a
sign-extended 32-bit value; otherwise anything that fits in `w` bits, read as signed or unsigned. -/
def immOk (w : Width) (v : Int64) : Bool :=
  if w == .W64 then fitsSigned 32 v.toInt else -(2 ^ (w.bits - 1) : Int) ≤ v.toInt ∧ v.toInt < 2 ^ w.bits

/-- The instructions the encoder handles: the spike instructions at 64-bit address size, with memory
operands as above; and at a 32-bit one (`addr32`), `movs`, `stos`, `jecxz` and `loop*`, and the instructions whose
proofs cover it with a memory operand naming a register (`AddrExpr.inScope32`). These are encoded and run by the differential test; only those in
`Instr.proved` (`Coverage.lean`) have theorems. -/
def _root_.Kraken.X64.Instr.inScope : Instr → Bool
  | .regular .W64 _ (.add dst src) | .regular .W64 _ (.sub dst src) | .regular .W64 _ (.adc dst src)
  | .regular .W64 _ (.sbb dst src) | .regular .W64 _ (.and dst src) | .regular .W64 _ (.or dst src)
  | .regular .W64 _ (.xor dst src) | .regular .W64 _ (.cmp dst src) =>
    dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)
  | .regular .W64 _ (.mul src) | .regular .W64 _ (.inc src) | .regular .W64 _ (.dec src)
  | .regular .W64 _ (.neg src) | .regular .W64 _ (.not src) => src.inScope
  | .regular .W64 _ (.imul1 src) => src.inScope
  | .regular .W64 _ (.div src) | .regular .W64 _ (.idiv src) => src.inScope
  | .regular .W64 _ (.adcx _ src) | .regular .W64 _ (.adox _ src) => src.inScope
  | .regular .W64 _ (.mulx _ _ src) => src.inScope
  | .regular .W64 _ (.rorx _ src _) | .regular .W64 _ (.shlx _ src _) | .regular .W64 _ (.shrx _ src _)
  | .regular .W64 _ (.sarx _ src _) => src.inScope
  | .regular .W64 _ (.andn _ _ src) | .regular .W64 _ (.bextr _ src _) | .regular .W64 _ (.blsi _ src)
  | .regular .W64 _ (.blsmsk _ src) | .regular .W64 _ (.blsr _ src) | .regular .W64 _ (.bzhi _ src _)
  | .regular .W64 _ (.pdep _ _ src) | .regular .W64 _ (.pext _ _ src) => src.inScope
  | .regular .W64 _ (.imul _ src1 src2) =>
    src1.inScope && (match src2 with | .regOrMem s => s.inScope | .imm _ => true)
  | .regular .W64 _ (.test a b) => a.inScope && (match b with | .regOrMem s => s.inScope | .imm _ => true)
  | .regular .W64 _ (.shld dst _ _) => dst.inScope
  | .regular .W64 _ (.shrd dst _ _) => dst.inScope
  | .regular .W64 _ (.shl dst _) | .regular .W64 _ (.shr dst _) | .regular .W64 _ (.sar dst _) => dst.inScope
  | .regular .W64 _ (.rol dst _) | .regular .W64 _ (.ror dst _) => dst.inScope
  | .regular .W64 _ (.rcl dst _) | .regular .W64 _ (.rcr dst _) => dst.inScope
  | .regular .W64 _ (.jcc _ _) => true
  | .regular .W64 _ (.jrcxz _) => true
  | .regular .W64 _ (.loop _ _) => true
  | .regular .W64 _ (.mov dst src) => dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)
  | .regular .W64 _ (.movsx dst src) | .regular .W64 _ (.movzx dst src) => dst.inScope && src.inScope
  -- `movbe` at 16, 32 and 64 bits, between a register and memory (`Operation.noWidth`,
  -- `Operation.noOperands`).
  | .regular .W64 w (.movbe dst src) => w != .W8 && isMem dst != isMem src && dst.inScope && src.inScope
  | .regular .W64 _ (.lea _ m) => m.inScope
  | .regular .W64 _ (.cmovcc _ _ src) => src.inScope
  | .regular .W64 _ (.setcc _ dst) => dst.inScope
  | .regular .W64 _ (.bswap _) | .regular .W64 _ .cld | .regular .W64 _ .std => true
  -- `cbw` and `cwd` at 16, 32 and 64 bits; 8 bits has no encoding (`Operation.noWidth`).
  | .regular .W64 w .cbw | .regular .W64 w .cwd => w != .W8
  | .regular .W64 _ (.tzcnt _ src) | .regular .W64 _ (.lzcnt _ src) | .regular .W64 _ (.popcnt _ src)
  | .regular .W64 _ (.bsf _ src) | .regular .W64 _ (.bsr _ src) => src.inScope
  | .regular .W64 _ (.bt dst src) | .regular .W64 _ (.bts dst src) | .regular .W64 _ (.btr dst src)
  | .regular .W64 _ (.btc dst src) => dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)
  -- `xchg` with a memory operand locks implicitly (`acquire_lock` in the spec's form). Kraken models
  -- it as one atomic read-modify-write (kraken#368), but the spec's locked access is not connected
  -- to that yet (GAP-3): register destinations only, for now.
  | .regular .W64 _ (.xchg dst _) => !isMem dst
  | .regular .W64 _ (.push src) => match src with | .regOrMem s => s.inScope | .imm _ => true
  | .regular .W64 _ (.pop dst) => dst.inScope
  | .regular .W64 _ (.jmp t) | .regular .W64 _ (.call t) => t.inScope
  | .regular .W64 _ .ret => true
  | .regular .W64 _ .nop => true
  -- Kraken's generalized vector operations: only the lane widths (and shift counts) the encoder
  -- knows (`vprorRows`, ...); `padd` and `vpadd` at every lane width.
  | .avx .W64 _ (.padd _ dst src) | .avx .W64 _ (.pcmpeq _ dst src) => dst.inScope && src.inScope
  | .avx .W64 _ (.pand dst src) | .avx .W64 _ (.pandn dst src) | .avx .W64 _ (.por dst src)
  | .avx .W64 _ (.pxor dst src) => dst.inScope && src.inScope
  | .avx .W64 _ (.vpand dst a b) | .avx .W64 _ (.vpandn dst a b) | .avx .W64 _ (.vpor dst a b)
  | .avx .W64 _ (.vpxor dst a b) | .avx .W64 _ (.vpcmpeq _ dst a b) => dst.inScope && a.inScope && b.inScope
  | .avx .W64 _ (.movdqa dst src) | .avx .W64 _ (.movups dst src) | .avx .W64 _ (.movaps dst src)
  | .avx .W64 _ (.movdqu dst src) => dst.inScope && src.inScope
  | .avx .W64 _ (.vmovdqu dst src) | .avx .W64 _ (.vmovups dst src) => dst.inScope && src.inScope
  | .avx .W64 _ (.vmovaps dst src) | .avx .W64 _ (.vmovdqa dst src) => dst.inScope && src.inScope
  | .avx .W64 _ (.vmovIn _ _ src) | .avx .W64 _ (.movToAvx _ _ src) => src.inScope
  | .avx .W64 _ (.vmovOut _ dst _) | .avx .W64 _ (.movFromAvx _ dst _) => dst.inScope
  | .avx .W64 _ (.vmovq _ _) => true
  | .avx .W64 _ (.vpadd _ dst a b) => dst.inScope && a.inScope && b.inScope
  | .avx .W64 _ (.vpsrl n dst src c) | .avx .W64 _ (.vpsll n dst src c) =>
    shiftLane n && c.inScope && dst.inScope && src.inScope
  | .avx .W64 _ (.psll n dst c) | .avx .W64 _ (.psrl n dst c) => shiftLane n && c.inScope && dst.inScope
  | .avx .W64 _ .vzeroupper => true
  | .avx .W64 _ (.vmovdqu32 dst src) | .avx .W64 _ (.vmovdqa32 dst src) => dst.inScope && src.inScope
  | .avx .W64 _ (.vpternlog n dst a b _) =>
    match n with | .W32 | .W64 => dst.inScope && a.inScope && b.inScope | _ => false
  | .avx .W64 _ (.vpror n dst src _) => match n with | .W32 | .W64 => dst.inScope && src.inScope | _ => false
  | .avx .W64 _ (.vpermi2 _ dst a b) => dst.inScope && a.inScope && b.inScope
  | .avx .W64 w (.vperm n dst a b) => permWidth n w && dst.inScope && a.inScope && b.inScope
  | .avx .W64 _ (.vpunpckl _ dst a b) | .avx .W64 _ (.vpunpckh _ dst a b) => dst.inScope && a.inScope && b.inScope
  | .avx .W64 .W256 (.vperm2i128 dst a b _) => dst.inScope && a.inScope && b.inScope
  | .avx .W64 _ (.punpckl _ dst src) | .avx .W64 _ (.punpckh _ dst src) => dst.inScope && src.inScope
  | .avx .W64 _ (.vpshufb dst a b)
  | .avx .W64 _ (.vshufps dst a b _) | .avx .W64 _ (.vinserti64x4 dst a b _) => dst.inScope && a.inScope && b.inScope
  | .avx .W64 _ (.palignr dst src _) | .avx .W64 _ (.pblendw dst src _) => dst.inScope && src.inScope
  | .avx .W64 _ (.pclmulqdq dst src _) => dst.inScope && src.inScope
  | .avx .W64 _ (.vpclmulqdq dst a b _) => dst.inScope && a.inScope && b.inScope
  | .avx .W64 _ (.addps dst src) | .avx .W64 _ (.subps dst src) => dst.inScope && src.inScope
  | .avx .W64 _ (.pshufd dst src _) | .avx .W64 _ (.pshufb dst src) => dst.inScope && src.inScope
  | .avx .W64 _ (.sha256msg1 dst src) | .avx .W64 _ (.sha256msg2 dst src) | .avx .W64 _ (.sha256rnds2 dst src) =>
    dst.inScope && src.inScope
  | .regular .W64 _ (.movs _) | .regular .W64 _ (.stos _) => true
  -- At a 32-bit address size (`addr32`, prefix `67`): `movs` and `stos`, `jecxz`, `loopl`, and the
  -- instructions below with a memory operand naming a register (`memInScope32`). (`jcxz` and
  -- `loopw`, at a 16-bit address size, have no encoding in 64-bit mode.)
  | .regular .W32 _ (.movs _) | .regular .W32 _ (.stos _) => true
  | .regular .W32 _ (.jrcxz _) => true
  | .regular .W32 _ (.loop _ _) => true
  | .regular .W32 _ (.inc d) | .regular .W32 _ (.dec d) | .regular .W32 _ (.neg d)
  | .regular .W32 _ (.not d) => memInScope32 d.mem?
  | .regular .W32 _ (.mov dst src) => memInScope32 (memOf? dst src)
  | .regular .W32 _ (.movsx dst src) | .regular .W32 _ (.movzx dst src) => memInScope32 (movxMem? dst src)
  | .regular .W32 w (.movbe dst src) => w != .W8 && memInScope32 (movbeMem? dst src)
  | .regular .W32 _ (.lea _ m) => memInScope32 (some m)
  | .regular .W32 _ (.cmovcc _ _ src) => memInScope32 src.mem?
  | .regular .W32 _ (.setcc _ dst) => memInScope32 dst.mem?
  | .regular .W32 _ (.mul src) | .regular .W32 _ (.imul1 src) => memInScope32 src.mem?
  | .regular .W32 _ (.div src) | .regular .W32 _ (.idiv src) => memInScope32 src.mem?
  | .regular .W32 _ (.adcx _ src) | .regular .W32 _ (.adox _ src) => memInScope32 src.mem?
  | .regular .W32 _ (.push src) => memInScope32 src.mem?
  | .regular .W32 _ (.pop dst) => memInScope32 dst.mem?
  | .regular .W32 _ (.jmp t) | .regular .W32 _ (.call t) => memInScope32 t.mem?
  | .regular .W32 _ (.add dst src) | .regular .W32 _ (.sub dst src) | .regular .W32 _ (.adc dst src)
  | .regular .W32 _ (.sbb dst src) | .regular .W32 _ (.and dst src) | .regular .W32 _ (.or dst src)
  | .regular .W32 _ (.xor dst src) | .regular .W32 _ (.cmp dst src)
  | .regular .W32 _ (.test dst src) => memInScope32 (memOf? dst src)
  | .regular .W32 _ (.imul _ src1 src2) => memInScope32 (memOf? src1 src2)
  | .regular .W32 _ (.shl dst _) | .regular .W32 _ (.shr dst _) | .regular .W32 _ (.sar dst _)
  | .regular .W32 _ (.rol dst _) | .regular .W32 _ (.ror dst _)
  | .regular .W32 _ (.rcl dst _) | .regular .W32 _ (.rcr dst _) => memInScope32 dst.mem?
  | .avx .W32 _ (.vmovIn _ _ src) | .avx .W32 _ (.movToAvx _ _ src) => memInScope32 src.mem?
  | .avx .W32 _ (.vmovOut _ dst _) | .avx .W32 _ (.movFromAvx _ dst _) => memInScope32 dst.mem?
  | .regular .W32 _ (.shld dst _ _) | .regular .W32 _ (.shrd dst _ _) => memInScope32 dst.mem?
  | .avx .W32 _ (.padd _ dst src) | .avx .W32 _ (.pcmpeq _ dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.pand dst src) | .avx .W32 _ (.pandn dst src) | .avx .W32 _ (.por dst src)
  | .avx .W32 _ (.pxor dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.vpand dst a b) | .avx .W32 _ (.vpandn dst a b) | .avx .W32 _ (.vpor dst a b)
  | .avx .W32 _ (.vpxor dst a b) | .avx .W32 _ (.vpcmpeq _ dst a b) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.movdqa dst src) | .avx .W32 _ (.movups dst src)
  | .avx .W32 _ (.movaps dst src) | .avx .W32 _ (.movdqu dst src) => memInScope32 (avxMem? dst src)
  | .regular .W32 _ (.mulx _ _ src) => memInScope32 src.mem?
  | .regular .W32 _ (.tzcnt _ src) | .regular .W32 _ (.lzcnt _ src) | .regular .W32 _ (.popcnt _ src)
  | .regular .W32 _ (.bsf _ src) | .regular .W32 _ (.bsr _ src) => memInScope32 src.mem?
  | .regular .W32 _ (.bt dst src) | .regular .W32 _ (.bts dst src) | .regular .W32 _ (.btr dst src)
  | .regular .W32 _ (.btc dst src) => memInScope32 (memOf? dst src)
  | .regular .W32 _ (.rorx _ src _) | .regular .W32 _ (.shlx _ src _) | .regular .W32 _ (.shrx _ src _)
  | .regular .W32 _ (.sarx _ src _) => memInScope32 src.mem?
  | .regular .W32 _ (.andn _ _ src) | .regular .W32 _ (.bextr _ src _) | .regular .W32 _ (.blsi _ src)
  | .regular .W32 _ (.blsmsk _ src) | .regular .W32 _ (.blsr _ src) | .regular .W32 _ (.bzhi _ src _)
  | .regular .W32 _ (.pdep _ _ src) | .regular .W32 _ (.pext _ _ src) => memInScope32 src.mem?
  | .avx .W32 _ (.vmovdqu dst src) | .avx .W32 _ (.vmovups dst src) | .avx .W32 _ (.vmovdqu32 dst src)
  | .avx .W32 _ (.vmovdqa32 dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.vmovaps dst src) | .avx .W32 _ (.vmovdqa dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.addps dst src) | .avx .W32 _ (.subps dst src)
  | .avx .W32 _ (.sha256msg1 dst src) | .avx .W32 _ (.sha256msg2 dst src)
  | .avx .W32 _ (.sha256rnds2 dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.pshufb dst src) | .avx .W32 _ (.palignr dst src _) | .avx .W32 _ (.pblendw dst src _)
  | .avx .W32 _ (.pshufd dst src _) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.pclmulqdq dst src _) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.vpclmulqdq dst a b _) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.vpadd _ dst a b) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.vpternlog n dst a b _) =>
    match n with | .W32 | .W64 => memInScope32 (avxMem3? dst a b) | _ => false
  | .avx .W32 _ (.vpror n dst src _) =>
    match n with | .W32 | .W64 => memInScope32 (avxMem? dst src) | _ => false
  | .avx .W32 _ (.vpermi2 _ dst a b) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 w (.vperm n dst a b) => permWidth n w && memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.vpunpckl _ dst a b) | .avx .W32 _ (.vpunpckh _ dst a b) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 .W256 (.vperm2i128 dst a b _) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.punpckl _ dst src) | .avx .W32 _ (.punpckh _ dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.vpshufb dst a b)
  | .avx .W32 _ (.vshufps dst a b _) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.vinserti64x4 dst a b _) => memInScope32 (avxMemIns? dst a b)
  | .avx .W32 _ (.vpsrl n dst src c) | .avx .W32 _ (.vpsll n dst src c) =>
    shiftLane n && memInScope32 (vshiftMem? dst src c)
  | .avx .W32 _ (.psll n dst c) | .avx .W32 _ (.psrl n dst c) => shiftLane n && memInScope32 (psShiftMem? dst c)
  | _ => false

/-- An assembler accepts an SSE move between `xmm0`..`xmm15`, or between one of them and memory. -/
def sseMovOk (val : Val) : AvxDst .W128 → AvxRegOrMem .W128 → Bool
  | .avx (.xmm d), .avx (.xmm s) => d.num < 16 && s.num < 16
  | .avx (.xmm r), .mem m | .mem m, .avx (.xmm r) => r.num < 16 && m.ok val
  | _, _ => false

/-- The VEX moves an assembler accepts (`VexMov.rows`): between registers 0 to 15, or between one of
them and memory, on xmm or ymm. -/
def vexMovOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → Bool
  | .W128, .avx (.xmm d), .avx (.xmm s) | .W256, .avx (.ymm d), .avx (.ymm s) => d.num < 16 && s.num < 16
  | .W128, .avx (.xmm r), .mem m | .W128, .mem m, .avx (.xmm r)
  | .W256, .avx (.ymm r), .mem m | .W256, .mem m, .avx (.ymm r) => r.num < 16 && m.ok val
  | _, _, _ => false

/-- AVX `vmovd`/`vmovq` between an xmm register (VEX for `xmm0`..`xmm15`, EVEX above) and a 32- or
64-bit register or memory operand. -/
def vmovGprOk (val : Val) : (aw : AvxWidth) → (n : Width) → AvxReg aw → RegOrMem n → Bool
  | _, .W32, .xmm _, .reg (.low _ _) | _, .W64, .xmm _, .reg (.low _ _) => true
  | _, .W32, .xmm _, .mem m | _, .W64, .xmm _, .mem m => m.ok val
  | _, _, _, _ => false

/-- SSE2 `movd`/`movq` between `xmm0`..`xmm15` and a 32- or 64-bit register or memory operand. -/
def sseMovGprOk (val : Val) : (aw : AvxWidth) → (n : Width) → AvxReg aw → RegOrMem n → Bool
  | _, .W32, .xmm x, .reg (.low _ _) | _, .W64, .xmm x, .reg (.low _ _) => x.num < 16
  | _, .W32, .xmm x, .mem m | _, .W64, .xmm x, .mem m => x.num < 16 && m.ok val
  | _, _, _, _ => false

/-- AVX `vmovq` between two xmm registers (EVEX if either is above `xmm15`). -/
def vmovqOk : (aw : AvxWidth) → AvxReg aw → AvxReg aw → Bool
  | _, .xmm _, .xmm _ => true
  | _, _, _ => false

/-- AVX `vpaddd` (`vpadddRows`): any of the 32 registers at every vector length (EVEX for zmm or a
register above 15), the last source also an encodable memory operand. -/
def vpadddOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → Bool
  | _, .avx _, .avx _, .avx _ => true
  | _, .avx _, .avx _, .mem m => m.ok val
  | _, _, _, _ => false

/-- AVX2 `vpand`, `vpandn`, `vpor`, `vpxor` (`vex3Rows`): VEX only, so xmm or ymm registers 0 to 15,
the last source also an encodable memory operand. -/
def vex3Ok (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → Bool
  | .W128, .avx (.xmm d), .avx (.xmm a), .avx (.xmm b) | .W256, .avx (.ymm d), .avx (.ymm a), .avx (.ymm b) =>
    d.num < 16 && a.num < 16 && b.num < 16
  | .W128, .avx (.xmm d), .avx (.xmm a), .mem m | .W256, .avx (.ymm d), .avx (.ymm a), .mem m =>
    d.num < 16 && a.num < 16 && m.ok val
  | _, _, _, _ => false

/-- An 8-bit immediate an assembler accepts: from -128 to 255. -/
def imm8Ok (val : Val) (c : ConstExpr) : Bool :=
  decide (-128 ≤ (val c).toInt ∧ (val c).toInt < 256)

/-- AVX `vpsrld` (`vpsrldRows`): any of the 32 registers at every vector length (EVEX for zmm or a
register above 15), the source also an encodable memory operand (EVEX), and an immediate that fits a
byte. -/
def vpsrldOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → ConstExpr → Bool
  | _, .avx _, .avx _, c => imm8Ok val c
  | _, .avx _, .mem m, c => m.ok val && imm8Ok val c
  | _, _, _, _ => false

/-- A packed shift `vpsll n`/`vpsrl n` (`vshiftRows`): any of the 32 registers at every vector
length (EVEX for zmm or a register above 15), by an 8-bit immediate (the source also an encodable
memory operand, EVEX) or by an xmm register or an encodable 128-bit memory operand. -/
def vshiftOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxShiftCount → Bool
  | _, .avx _, .avx _, .imm8 c => imm8Ok val c
  | _, .avx _, .mem m, .imm8 c => m.ok val && imm8Ok val c
  | _, .avx _, .avx _, .regOrMem (.avx _) => true
  | _, .avx _, .avx _, .regOrMem (.mem m) => m.ok val
  | _, _, _, _ => false

/-- A legacy SSE2 packed shift `psll n`/`psrl n` (`sseShiftRows`): an xmm destination
`xmm0`..`xmm15`, by an 8-bit immediate, by one of `xmm0`..`xmm15`, or by an encodable 128-bit memory
operand. -/
def sseShiftOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxShiftCount → Bool
  | .W128, .avx (.xmm d), .imm8 c => d.num < 16 && imm8Ok val c
  | .W128, .avx (.xmm d), .regOrMem (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .avx (.xmm d), .regOrMem (.mem m) => d.num < 16 && m.ok val
  | _, _, _ => false

/-- An EVEX move (`EvexMov.rows`): between any two of the 32 registers, or between one of them and
memory, at any vector length. -/
def evexMovOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → Bool
  | _, .avx _, .avx _ => true
  | _, .avx _, .mem m | _, .mem m, .avx _ => m.ok val
  | _, .mem _, .mem _ => false

/-- AVX-512 `vpternlogd` and `vpternlogq` (`vpternlogRows`): registers as the destination and the second operand,
the third a register or memory, and an 8-bit immediate. -/
def vpternlogdOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → ConstExpr → Bool
  | _, .avx _, .avx _, .avx _, c => imm8Ok val c
  | _, .avx _, .avx _, .mem m, c => m.ok val && imm8Ok val c
  | _, _, _, _, _ => false

/-- AVX-512 `vprord` (`vprordRows`): a register destination, a register or memory source, and an
8-bit immediate. -/
def vprordOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → ConstExpr → Bool
  | _, .avx _, .avx _, c => imm8Ok val c
  | _, .avx _, .mem m, c => m.ok val && imm8Ok val c
  | _, _, _, _ => false

/-- AVX-512 `vinserti64x4` (`vinserti64x4Rows`): zmm registers as the destination and the first
source, a ymm register or memory as the second, and an 8-bit immediate. -/
def vinserti64x4Ok (val : Val) :
    (aw : AvxWidth) → AvxDst .W512 → AvxRegOrMem .W512 → AvxRegOrMem .W256 → ConstExpr → Bool
  | .W512, .avx _, .avx _, .avx _, c => imm8Ok val c
  | .W512, .avx _, .avx _, .mem m, c => m.ok val && imm8Ok val c
  | _, _, _, _, _ => false

/-- AVX2 `vperm2i128` (`vperm2i128Rows`): ymm registers 0 to 15 (VEX only), the second source also
an encodable memory operand, and an 8-bit immediate. -/
def vperm2i128Ok (val : Val) : AvxDst .W256 → AvxRegOrMem .W256 → AvxRegOrMem .W256 → ConstExpr → Bool
  | .avx (.ymm d), .avx (.ymm a), .avx (.ymm b), c => d.num < 16 && a.num < 16 && b.num < 16 && imm8Ok val c
  | .avx (.ymm d), .avx (.ymm a), .mem m, c => d.num < 16 && a.num < 16 && m.ok val && imm8Ok val c
  | _, _, _, _ => false

/-- An SSE `op dst, src, imm8` is encodable: `xmm0`..`xmm15`, an encodable memory operand, and an
immediate that fits a byte. -/
def sseImmOk (val : Val) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (c : ConstExpr) : Bool :=
  (match dst, src with
   | .avx (.xmm d), .avx (.xmm s) => d.num < 16 && s.num < 16
   | .avx (.xmm d), .mem m => d.num < 16 && m.ok val
   | _, _ => false) &&
  imm8Ok val c

/-- An assembler accepts `i`, with its constants valued by `val`. A `jcc` target is the constant
`relTo l`, the label's offset from the end of the instruction. Meaningful for instructions in
scope. -/
def _root_.Kraken.X64.Instr.isEncodable (i : Instr) (val : Val) : Bool :=
  match i with
  | .regular .W64 w (.add dst (.regOrMem src)) | .regular .W64 w (.sub dst (.regOrMem src))
  | .regular .W64 w (.adc dst (.regOrMem src)) | .regular .W64 w (.sbb dst (.regOrMem src))
  | .regular .W64 w (.and dst (.regOrMem src)) | .regular .W64 w (.or dst (.regOrMem src))
  | .regular .W64 w (.xor dst (.regOrMem src)) | .regular .W64 w (.cmp dst (.regOrMem src)) =>
    !(isMem dst && isMem src) && dst.ok val && src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.add dst (.imm c)) | .regular .W64 w (.sub dst (.imm c))
  | .regular .W64 w (.adc dst (.imm c)) | .regular .W64 w (.sbb dst (.imm c))
  | .regular .W64 w (.and dst (.imm c)) | .regular .W64 w (.or dst (.imm c))
  | .regular .W64 w (.xor dst (.imm c)) | .regular .W64 w (.cmp dst (.imm c)) =>
    immOk w (val c) && dst.ok val && rexOk w dst.needsRex dst.isHigh
  | .regular .W64 w (.mul src) | .regular .W64 w (.inc src) | .regular .W64 w (.dec src)
  | .regular .W64 w (.neg src) | .regular .W64 w (.not src) => src.ok val && rexOk w src.needsRex src.isHigh
  | .regular .W64 w (.imul1 src) => src.ok val && rexOk w src.needsRex src.isHigh
  | .regular .W64 w (.div src) | .regular .W64 w (.idiv src) => src.ok val && rexOk w src.needsRex src.isHigh
  -- `adcx` and `adox` exist at 32 and 64 bits only.
  | .regular .W64 w (.adcx _ src) | .regular .W64 w (.adox _ src) => (w == .W32 || w == .W64) && src.ok val
  -- `mulx` exists at 32 and 64 bits only.
  | .regular .W64 w (.mulx _ _ src) => (w == .W32 || w == .W64) && src.ok val
  -- `shlx`, `shrx`, `sarx` and `rorx` (BMI2) likewise; `rorx`'s immediate is a byte.
  | .regular .W64 w (.shlx _ src _) | .regular .W64 w (.shrx _ src _) | .regular .W64 w (.sarx _ src _) =>
    (w == .W32 || w == .W64) && src.ok val
  -- The BMI1 and BMI2 bit operations likewise (VEX.W0 and VEX.W1 forms only).
  | .regular .W64 w (.andn _ _ src) | .regular .W64 w (.bextr _ src _) | .regular .W64 w (.blsi _ src)
  | .regular .W64 w (.blsmsk _ src) | .regular .W64 w (.blsr _ src) | .regular .W64 w (.bzhi _ src _)
  | .regular .W64 w (.pdep _ _ src) | .regular .W64 w (.pext _ _ src) =>
    (w == .W32 || w == .W64) && src.ok val
  | .regular .W64 w (.rorx _ src c) => (w == .W32 || w == .W64) && src.ok val && imm8Ok val c
  -- Two- and three-operand `imul` have no 8-bit form, so no `ah`..`dh` and no REX conflict. The
  -- destination is a register, the first source too with two operands, and a third is an immediate.
  | .regular .W64 w (.imul none (.reg _) (.regOrMem src)) => w != .W8 && src.ok val
  | .regular .W64 w (.imul none (.reg _) (.imm c)) => w != .W8 && immOk w (val c)
  | .regular .W64 w (.imul (some (.reg _)) src (.imm c)) => w != .W8 && immOk w (val c) && src.ok val
  | .regular .W64 w (.test a (.regOrMem b)) =>
    !(isMem a && isMem b) && a.ok val && b.ok val && rexOk w (a.needsRex || b.needsRex) (a.isHigh || b.isHigh)
  | .regular .W64 w (.test a (.imm c)) => immOk w (val c) && a.ok val && rexOk w a.needsRex a.isHigh
  | .regular .W64 w (.shld dst src count) =>
    -- `shld` has no 8-bit form; its count is `cl` or an 8-bit immediate.
    w != .W8 && dst.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) &&
      (match count with
        | .cl => true
        | .imm8 c => (-128 ≤ (val c).toInt ∧ (val c).toInt < 256))
  | .regular .W64 w (.shrd dst src count) =>
    w != .W8 && dst.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) &&
      (match count with
        | .cl => true
        | .imm8 c => (-128 ≤ (val c).toInt ∧ (val c).toInt < 256))
  | .regular .W64 w (.shl dst count) | .regular .W64 w (.shr dst count) | .regular .W64 w (.sar dst count)
  | .regular .W64 w (.rol dst count) | .regular .W64 w (.ror dst count)
  | .regular .W64 w (.rcl dst count) | .regular .W64 w (.rcr dst count) =>
    dst.ok val && rexOk w dst.needsRex dst.isHigh &&
      (match count with
        | .cl => true
        | .imm8 c => (-128 ≤ (val c).toInt ∧ (val c).toInt < 256))
  | .regular .W64 _ (.jcc _ l) => fitsSigned 32 (val (relTo l)).toInt
  -- `jrcxz` and `jecxz` have only a `rel8` form: an assembler rejects a target out of its range.
  | .regular .W64 _ (.jrcxz l) | .regular .W32 _ (.jrcxz l) => fitsSigned 8 (val (relTo l)).toInt
  -- Likewise `loop`, `loope` and `loopne`.
  | .regular .W64 _ (.loop _ l) | .regular .W32 _ (.loop _ l) => fitsSigned 8 (val (relTo l)).toInt
  -- Between the accumulator and an absolute address, any 64-bit address (`moffsOk`, `movabs`).
  | .regular .W64 w (.mov dst (.regOrMem src)) =>
    !(isMem dst && isMem src) && (dst.ok val && src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) || moffsOk val dst src)
  -- Into a register, a 64-bit `mov` takes any 64-bit value (`movabs`).
  | .regular .W64 w (.mov dst (.imm c)) =>
    (w == .W64 && !isMem dst || immOk w (val c)) && dst.ok val &&
      rexOk w dst.needsRex dst.isHigh
  -- `movsx` and `movzx` widen from 8 or 16 bits into a register, and `movsx` also from 32 to 64
  -- bits (`movslq`). From a register to one of the same width, 16 bits for both and 32 bits for
  -- `movsx`, they copy (`66 0F BF`, `66 0F B7`, `63`); the memory forms exist too, but the assembler
  -- rejects Kraken's spelling of them (`movsww`, `movsll`).
  | .regular .W64 w (.movsx (w' := w') dst src) =>
    !isMem dst && (w'.bits < w.bits && (w' != .W32 || w == .W64) ||
      ((w' == .W16 && w == .W16 || w' == .W32 && w == .W32) && !isMem src)) &&
      src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.movzx (w' := w') dst src) =>
    !isMem dst && (w'.bits < w.bits && w' != .W32 || (w' == .W16 && w == .W16 && !isMem src)) && src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.movbe dst src) =>
    dst.ok val && src.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.lea dst m) => w != .W8 && m.ok val && rexOk w (dst.needsRex || m.needsRex) dst.isHigh
  | .regular .W64 w (.cmovcc _ dst src) =>
    w != .W8 && src.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.setcc _ dst) => w == .W8 && dst.ok val && rexOk w dst.needsRex dst.isHigh
  | .regular .W64 w (.bswap dst) => (w == .W32 || w == .W64) && rexOk w dst.needsRex dst.isHigh
  -- `tzcnt`, `lzcnt`, `popcnt`, `bsf`, `bsr` (`cntRows`) and `bt`, `bts`, `btr`, `btc` (`btRows`) have
  -- no 8-bit form; the bit tests take a register or an 8-bit immediate as their bit offset.
  | .regular .W64 w (.tzcnt dst src) | .regular .W64 w (.lzcnt dst src) | .regular .W64 w (.popcnt dst src)
  | .regular .W64 w (.bsf dst src) | .regular .W64 w (.bsr dst src) =>
    w != .W8 && src.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.bt dst (.regOrMem (.reg s))) | .regular .W64 w (.bts dst (.regOrMem (.reg s)))
  | .regular .W64 w (.btr dst (.regOrMem (.reg s)))
  | .regular .W64 w (.btc dst (.regOrMem (.reg s))) =>
    w != .W8 && dst.ok val && rexOk w (s.needsRex || dst.needsRex) (s.isHigh || dst.isHigh)
  | .regular .W64 w (.bt dst (.imm c)) | .regular .W64 w (.bts dst (.imm c)) | .regular .W64 w (.btr dst (.imm c))
  | .regular .W64 w (.btc dst (.imm c)) =>
    w != .W8 && dst.ok val && rexOk w dst.needsRex dst.isHigh && imm8Ok val c
  -- `xchg` (`xchgRows`) at every width, with a register or memory destination.
  | .regular .W64 w (.xchg dst src) => dst.ok val && rexOk w (src.needsRex || dst.needsRex) (src.isHigh || dst.isHigh)
  | .regular .W64 _ .cld | .regular .W64 _ .std => true
  | .regular .W64 _ .cbw | .regular .W64 _ .cwd => true
  | .regular .W64 w (.push (.regOrMem src)) | .regular .W64 w (.pop src) => (w == .W64 || w == .W16) && src.ok val
  | .regular .W64 w (.push (.imm c)) => (w == .W64 || w == .W16) && immOk w (val c)
  | .regular .W64 _ (.jmp t) | .regular .W64 _ (.call t) => t.ok val
  | .regular .W64 _ .ret => true
  | .regular .W64 _ .nop => true
  | .regular .W64 _ (.movs _) | .regular .W64 _ (.stos _) => true
  -- At a 32-bit address size (`addr32`, prefix `67`): as at 64 bits.
  | .regular .W32 _ (.movs _) | .regular .W32 _ (.stos _) => true
  | .regular .W32 w (.inc src) | .regular .W32 w (.dec src) | .regular .W32 w (.neg src)
  | .regular .W32 w (.not src) => src.ok val && rexOk w src.needsRex src.isHigh
  | .regular .W32 w (.mov dst (.regOrMem src)) =>
    !(isMem dst && isMem src) && (dst.ok val && src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) || moffsOk val dst src)
  | .regular .W32 w (.mov dst (.imm c)) =>
    (w == .W64 && !isMem dst || immOk w (val c)) && dst.ok val &&
      rexOk w dst.needsRex dst.isHigh
  | .regular .W32 w (.movsx (w' := w') dst src) =>
    !isMem dst && (w'.bits < w.bits && (w' != .W32 || w == .W64) ||
      ((w' == .W16 && w == .W16 || w' == .W32 && w == .W32) && !isMem src)) &&
      src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W32 w (.movzx (w' := w') dst src) =>
    !isMem dst && (w'.bits < w.bits && w' != .W32 || (w' == .W16 && w == .W16 && !isMem src)) && src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W32 w (.movbe dst src) =>
    dst.ok val && src.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W32 w (.lea dst m) => w != .W8 && m.ok val && rexOk w (dst.needsRex || m.needsRex) dst.isHigh
  | .regular .W32 w (.cmovcc _ dst src) =>
    w != .W8 && src.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W32 w (.setcc _ dst) => w == .W8 && dst.ok val && rexOk w dst.needsRex dst.isHigh
  | .regular .W32 w (.tzcnt dst src) | .regular .W32 w (.lzcnt dst src) | .regular .W32 w (.popcnt dst src)
  | .regular .W32 w (.bsf dst src) | .regular .W32 w (.bsr dst src) =>
    w != .W8 && src.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W32 w (.bt dst (.regOrMem (.reg s))) | .regular .W32 w (.bts dst (.regOrMem (.reg s)))
  | .regular .W32 w (.btr dst (.regOrMem (.reg s)))
  | .regular .W32 w (.btc dst (.regOrMem (.reg s))) =>
    w != .W8 && dst.ok val && rexOk w (s.needsRex || dst.needsRex) (s.isHigh || dst.isHigh)
  | .regular .W32 w (.bt dst (.imm c)) | .regular .W32 w (.bts dst (.imm c)) | .regular .W32 w (.btr dst (.imm c))
  | .regular .W32 w (.btc dst (.imm c)) =>
    w != .W8 && dst.ok val && rexOk w dst.needsRex dst.isHigh && imm8Ok val c
  | .regular .W32 w (.xchg dst src) => dst.ok val && rexOk w (src.needsRex || dst.needsRex) (src.isHigh || dst.isHigh)
  | .regular .W32 w (.mul src) => src.ok val && rexOk w src.needsRex src.isHigh
  | .regular .W32 w (.imul1 src) => src.ok val && rexOk w src.needsRex src.isHigh
  | .regular .W32 w (.div src) | .regular .W32 w (.idiv src) => src.ok val && rexOk w src.needsRex src.isHigh
  | .regular .W32 w (.adcx _ src) | .regular .W32 w (.adox _ src) => (w == .W32 || w == .W64) && src.ok val
  | .regular .W32 w (.mulx _ _ src) => (w == .W32 || w == .W64) && src.ok val
  | .regular .W32 w (.shlx _ src _) | .regular .W32 w (.shrx _ src _) | .regular .W32 w (.sarx _ src _) =>
    (w == .W32 || w == .W64) && src.ok val
  | .regular .W32 w (.andn _ _ src) | .regular .W32 w (.bextr _ src _) | .regular .W32 w (.blsi _ src)
  | .regular .W32 w (.blsmsk _ src) | .regular .W32 w (.blsr _ src) | .regular .W32 w (.bzhi _ src _)
  | .regular .W32 w (.pdep _ _ src) | .regular .W32 w (.pext _ _ src) =>
    (w == .W32 || w == .W64) && src.ok val
  | .regular .W32 w (.rorx _ src c) => (w == .W32 || w == .W64) && src.ok val && imm8Ok val c
  | .regular .W32 w (.push (.regOrMem src)) | .regular .W32 w (.pop src) => (w == .W64 || w == .W16) && src.ok val
  | .regular .W32 w (.push (.imm c)) => (w == .W64 || w == .W16) && immOk w (val c)
  | .regular .W32 _ (.jmp t) | .regular .W32 _ (.call t) => t.ok val
  | .regular .W32 w (.add dst (.regOrMem src)) | .regular .W32 w (.sub dst (.regOrMem src))
  | .regular .W32 w (.adc dst (.regOrMem src)) | .regular .W32 w (.sbb dst (.regOrMem src))
  | .regular .W32 w (.and dst (.regOrMem src)) | .regular .W32 w (.or dst (.regOrMem src))
  | .regular .W32 w (.xor dst (.regOrMem src)) | .regular .W32 w (.cmp dst (.regOrMem src)) =>
    !(isMem dst && isMem src) && dst.ok val && src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W32 w (.add dst (.imm c)) | .regular .W32 w (.sub dst (.imm c))
  | .regular .W32 w (.adc dst (.imm c)) | .regular .W32 w (.sbb dst (.imm c))
  | .regular .W32 w (.and dst (.imm c)) | .regular .W32 w (.or dst (.imm c))
  | .regular .W32 w (.xor dst (.imm c)) | .regular .W32 w (.cmp dst (.imm c)) =>
    immOk w (val c) && dst.ok val && rexOk w dst.needsRex dst.isHigh
  | .regular .W32 w (.test a (.regOrMem b)) =>
    !(isMem a && isMem b) && a.ok val && b.ok val && rexOk w (a.needsRex || b.needsRex) (a.isHigh || b.isHigh)
  | .regular .W32 w (.test a (.imm c)) => immOk w (val c) && a.ok val && rexOk w a.needsRex a.isHigh
  | .regular .W32 w (.imul none (.reg _) (.regOrMem src)) => w != .W8 && src.ok val
  | .regular .W32 w (.imul none (.reg _) (.imm c)) => w != .W8 && immOk w (val c)
  | .regular .W32 w (.imul (some (.reg _)) src (.imm c)) => w != .W8 && immOk w (val c) && src.ok val
  | .regular .W32 w (.shl dst count) | .regular .W32 w (.shr dst count) | .regular .W32 w (.sar dst count)
  | .regular .W32 w (.rol dst count) | .regular .W32 w (.ror dst count)
  | .regular .W32 w (.rcl dst count) | .regular .W32 w (.rcr dst count) =>
    dst.ok val && rexOk w dst.needsRex dst.isHigh &&
      (match count with
        | .cl => true
        | .imm8 c => (-128 ≤ (val c).toInt ∧ (val c).toInt < 256))
  | .regular .W32 w (.shld dst src count) =>
    w != .W8 && dst.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) &&
      (match count with
        | .cl => true
        | .imm8 c => (-128 ≤ (val c).toInt ∧ (val c).toInt < 256))
  | .regular .W32 w (.shrd dst src count) =>
    w != .W8 && dst.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) &&
      (match count with
        | .cl => true
        | .imm8 c => (-128 ≤ (val c).toInt ∧ (val c).toInt < 256))
  | .avx .W32 aw (.vmovdqu dst src) => evexMovOk val aw dst src
  | .avx .W32 aw (.vmovups dst src) | .avx .W32 aw (.vmovdqu32 dst src) | .avx .W32 aw (.vmovdqa32 dst src)
  | .avx .W32 aw (.vmovaps dst src) | .avx .W32 aw (.vmovdqa dst src) =>
    evexMovOk val aw dst src
  | .avx .W32 aw (.vpadd _ dst a b) => vpadddOk val aw dst a b
  | .avx .W32 aw (.vpand dst a b) | .avx .W32 aw (.vpandn dst a b) | .avx .W32 aw (.vpor dst a b)
  | .avx .W32 aw (.vpxor dst a b) | .avx .W32 aw (.vpcmpeq _ dst a b) => vex3Ok val aw dst a b
  | .avx .W32 aw (.vpternlog n dst a b c) =>
    match n with | .W32 | .W64 => vpternlogdOk val aw dst a b c | _ => false
  | .avx .W32 aw (.vpror n dst src c) => match n with | .W32 | .W64 => vprordOk val aw dst src c | _ => false
  | .avx .W32 aw (.vpermi2 _ dst a b) => vpadddOk val aw dst a b
  | .avx .W32 aw (.vperm _ dst a b) => vpadddOk val aw dst a b
  | .avx .W32 aw (.vpunpckl _ dst a b) | .avx .W32 aw (.vpunpckh _ dst a b) => vpadddOk val aw dst a b
  | .avx .W32 .W256 (.vperm2i128 dst a b c) => vperm2i128Ok val dst a b c
  | .avx .W32 aw (.vpshufb dst a b) => vpadddOk val aw dst a b
  | .avx .W32 aw (.vshufps dst a b c) => vpternlogdOk val aw dst a b c
  | .avx .W32 aw (.vinserti64x4 dst a b c) => vinserti64x4Ok val aw dst a b c
  | .avx .W32 aw (.vpsrl n dst src c) =>
    match n, c with | .W32, .imm8 c => vpsrldOk val aw dst src c | _, c => vshiftOk val aw dst src c
  | .avx .W32 aw (.vpsll _ dst src c) => vshiftOk val aw dst src c
  | .avx .W32 aw (.psll _ dst c) | .avx .W32 aw (.psrl _ dst c) => sseShiftOk val aw dst c
  -- SSE2 `padd` (`paddb`, `paddw`, `paddd`, `paddq`), `pand`, `pandn`, `por` and `pxor`, and
  -- `pcmpeq` (SSE4.1 for quadwords) have one form each, `xmm, xmm/m128`, and reach `xmm0`..`xmm15`
  -- only.
  | .avx .W64 .W128 (.padd _ (.avx (.xmm d)) src) | .avx .W64 .W128 (.pand (.avx (.xmm d)) src)
  | .avx .W64 .W128 (.pandn (.avx (.xmm d)) src) | .avx .W64 .W128 (.por (.avx (.xmm d)) src)
  | .avx .W64 .W128 (.pxor (.avx (.xmm d)) src) | .avx .W64 .W128 (.pcmpeq _ (.avx (.xmm d)) src) =>
    d.num < 16 && (match src with | .avx (.xmm s) => s.num < 16 | .mem m => m.ok val)
  -- SSE moves (`SseMov.rows`): between `xmm0`..`xmm15`, or between one of them and memory.
  | .avx .W64 .W128 (.movdqa dst src) | .avx .W64 .W128 (.movups dst src) | .avx .W64 .W128 (.movaps dst src)
  | .avx .W64 .W128 (.movdqu dst src) => sseMovOk val dst src
  -- `vmovdqu` (`vmovdquRows`): VEX where it reaches, EVEX elsewhere (as `vmovdqu32`).
  | .avx .W64 aw (.vmovdqu dst src) => evexMovOk val aw dst src
  -- `vmovups` (`vmovupsRows`): VEX where it reaches, EVEX elsewhere, as `vmovdqu32`.
  | .avx .W64 aw (.vmovups dst src) => evexMovOk val aw dst src
  -- `vmovaps` (`vmovapsRows`) and `vmovdqa` (`vmovdqaRows`, EVEX as `vmovdqa64`) likewise.
  | .avx .W64 aw (.vmovaps dst src) | .avx .W64 aw (.vmovdqa dst src) => evexMovOk val aw dst src
  -- AVX `vmovd`/`vmovq` (`vmovInRows`, `vmovOutRows`, `vmovqRows`): any xmm register, and a 32- or
  -- 64-bit register or memory operand.
  | .avx .W64 aw (.vmovIn n d src) => vmovGprOk val aw n d src
  | .avx .W64 aw (.vmovOut n dst s) => vmovGprOk val aw n s dst
  | .avx .W64 aw (.vmovq d s) => vmovqOk aw d s
  -- AVX `vpadd` (`vpaddRows`): VEX where it reaches, EVEX elsewhere.
  | .avx .W64 aw (.vpadd _ dst a b) => vpadddOk val aw dst a b
  -- AVX2 `vpand`, `vpandn`, `vpor`, `vpxor` (`vex3Rows`): VEX only.
  | .avx .W64 aw (.vpand dst a b) | .avx .W64 aw (.vpandn dst a b) | .avx .W64 aw (.vpor dst a b)
  | .avx .W64 aw (.vpxor dst a b) | .avx .W64 aw (.vpcmpeq _ dst a b) => vex3Ok val aw dst a b
  -- `vpshufb` (VEX where it reaches, EVEX elsewhere), `vpermi2d`, `vpermi2q` (EVEX): as `vpaddd`
  -- (`avx3Rows`); `vshufps` as `vpternlogd`, VEX where it reaches; `vinserti64x4` at zmm only.
  | .avx .W64 aw (.vpshufb dst a b) => vpadddOk val aw dst a b
  | .avx .W64 aw (.vpermi2 _ dst a b) => vpadddOk val aw dst a b
  -- `vperm` (`vpermRows`): as `vpaddd`, at the vector lengths it has (`Instr.inScope`).
  | .avx .W64 aw (.vperm _ dst a b) => vpadddOk val aw dst a b
  -- `vpunpckl`, `vpunpckh` (VEX where it reaches, EVEX elsewhere): as `vpaddd`; `vperm2i128`: VEX,
  -- ymm registers 0 to 15 only, at the operation width Kraken's parser gives it (`.W256`).
  | .avx .W64 aw (.vpunpckl _ dst a b) | .avx .W64 aw (.vpunpckh _ dst a b) => vpadddOk val aw dst a b
  | .avx .W64 .W256 (.vperm2i128 dst a b c) => vperm2i128Ok val dst a b c
  | .avx .W64 aw (.vshufps dst a b c) => vpternlogdOk val aw dst a b c
  | .avx .W64 aw (.vinserti64x4 dst a b c) => vinserti64x4Ok val aw dst a b c
  -- AVX `vpsrld` (`vpsrldRows`): VEX where it reaches, EVEX elsewhere (zmm, registers 16 to 31, memory).
  | .avx .W64 aw (.vpsrl n dst src c) =>
    match n, c with | .W32, .imm8 c => vpsrldOk val aw dst src c | _, c => vshiftOk val aw dst src c
  -- `vpsll` (`vshiftRows`), and legacy SSE2 `psll`, `psrl` (`sseShiftRows`).
  | .avx .W64 aw (.vpsll _ dst src c) => vshiftOk val aw dst src c
  | .avx .W64 aw (.psll _ dst c) | .avx .W64 aw (.psrl _ dst c) => sseShiftOk val aw dst c
  | .avx .W64 _ .vzeroupper => true
  -- AVX-512 (EVEX only): `vmovdqu32`, `vmovdqa32` (`EvexMov.rows`), `vpternlogd`/`q`, `vprord`/`q`.
  | .avx .W64 aw (.vmovdqu32 dst src) | .avx .W64 aw (.vmovdqa32 dst src) => evexMovOk val aw dst src
  | .avx .W64 aw (.vpternlog n dst a b c) =>
    match n with | .W32 | .W64 => vpternlogdOk val aw dst a b c | _ => false
  | .avx .W64 aw (.vpror n dst src c) => match n with | .W32 | .W64 => vprordOk val aw dst src c | _ => false
  | .avx .W64 .W128 (.palignr dst src c) | .avx .W64 .W128 (.pblendw dst src c)
  | .avx .W64 .W128 (.pshufd dst src c) => sseImmOk val dst src c
  -- PCLMULQDQ `pclmulqdq` as `palignr`; `vpclmulqdq` as `vshufps` (VEX where it reaches, EVEX
  -- elsewhere).
  | .avx .W64 .W128 (.pclmulqdq dst src c) | .avx .W32 .W128 (.pclmulqdq dst src c) => sseImmOk val dst src c
  | .avx .W64 aw (.vpclmulqdq dst a b c) | .avx .W32 aw (.vpclmulqdq dst a b c) => vpternlogdOk val aw dst a b c
  -- SSE `addps` and `subps`, SSSE3 `pshufb` and the SHA instructions likewise: one form each, `xmm, xmm/m128`, `xmm0`..`xmm15`.
  | .avx .W64 .W128 (.addps (.avx (.xmm d)) src) | .avx .W64 .W128 (.subps (.avx (.xmm d)) src)
  | .avx .W64 .W128 (.pshufb (.avx (.xmm d)) src) | .avx .W64 .W128 (.sha256msg1 (.avx (.xmm d)) src)
  | .avx .W64 .W128 (.sha256msg2 (.avx (.xmm d)) src) | .avx .W64 .W128 (.sha256rnds2 (.avx (.xmm d)) src) =>
    d.num < 16 && (match src with | .avx (.xmm s) => s.num < 16 | .mem m => m.ok val)
  -- Legacy SSE at a 32-bit address size: as at 64 bits.
  | .avx .W32 .W128 (.padd _ (.avx (.xmm d)) src) | .avx .W32 .W128 (.pand (.avx (.xmm d)) src)
  | .avx .W32 .W128 (.pandn (.avx (.xmm d)) src) | .avx .W32 .W128 (.por (.avx (.xmm d)) src)
  | .avx .W32 .W128 (.pxor (.avx (.xmm d)) src) | .avx .W32 .W128 (.pcmpeq _ (.avx (.xmm d)) src) =>
    d.num < 16 && (match src with | .avx (.xmm s) => s.num < 16 | .mem m => m.ok val)
  | .avx .W32 .W128 (.movdqa dst src) | .avx .W32 .W128 (.movups dst src) | .avx .W32 .W128 (.movaps dst src)
  | .avx .W32 .W128 (.movdqu dst src) => sseMovOk val dst src
  | .avx .W32 .W128 (.addps (.avx (.xmm d)) src) | .avx .W32 .W128 (.subps (.avx (.xmm d)) src)
  | .avx .W32 .W128 (.sha256msg1 (.avx (.xmm d)) src) | .avx .W32 .W128 (.sha256msg2 (.avx (.xmm d)) src)
  | .avx .W32 .W128 (.sha256rnds2 (.avx (.xmm d)) src) =>
    d.num < 16 && (match src with | .avx (.xmm s) => s.num < 16 | .mem m => m.ok val)
  | .avx .W32 .W128 (.pshufb (.avx (.xmm d)) src) =>
    d.num < 16 && (match src with | .avx (.xmm s) => s.num < 16 | .mem m => m.ok val)
  -- SSE2 `punpckl`, `punpckh` (`punpckRows`), at either address size: as `pshufb`.
  | .avx .W64 .W128 (.punpckl _ (.avx (.xmm d)) src) | .avx .W64 .W128 (.punpckh _ (.avx (.xmm d)) src)
  | .avx .W32 .W128 (.punpckl _ (.avx (.xmm d)) src) | .avx .W32 .W128 (.punpckh _ (.avx (.xmm d)) src) =>
    d.num < 16 && (match src with | .avx (.xmm s) => s.num < 16 | .mem m => m.ok val)
  | .avx .W32 .W128 (.palignr dst src c) | .avx .W32 .W128 (.pblendw dst src c)
  | .avx .W32 .W128 (.pshufd dst src c) => sseImmOk val dst src c
  -- AVX `vmovd`/`vmovq` at a 32-bit address size: as at 64 bits.
  | .avx .W32 aw (.vmovIn n d src) => vmovGprOk val aw n d src
  | .avx .W32 aw (.vmovOut n dst s) => vmovGprOk val aw n s dst
  -- SSE2 `movd`/`movq` (`movToAvxRows`, `movFromAvxRows`), at either address size: `xmm0`..`xmm15`.
  | .avx .W64 aw (.movToAvx n d src) | .avx .W32 aw (.movToAvx n d src) => sseMovGprOk val aw n d src
  | .avx .W64 aw (.movFromAvx n dst s) | .avx .W32 aw (.movFromAvx n dst s) => sseMovGprOk val aw n s dst
  | _ => false

end KrakenSDM.Spec

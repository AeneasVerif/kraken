module

public import KrakenSDM.Encodable

open Kraken.X64

/-!
# What is out of scope, and why

The headline `kraken_matches_sdm` is vacuous outside `Instr.inScope` (`Encodable.lean`). This file
lists the complement as a ledger of reasons: `Instr.knownGap`, with one commented line per reason,
each pointing to `GAPS.md`, `README.md` or the spec. `scope_total` (`Proofs/Scope.lean`) proves
that every instruction is in scope or in the ledger, and `knownGap_not_inScope` that nothing is in
both, so the ledger is exactly the complement of the scope. A new Kraken constructor, or a new
operand shape that falls outside `Instr.inScope`, breaks the build until it is either brought into
scope or listed here with its reason (`CONTRIBUTING.md`).

What is claimed is then: every instruction outside `Instr.knownGap` and `Instr.excluded` (in scope,
but Kraken is unsound there), for every value of its constants an assembler accepts. Which values
those are (`Instr.isEncodable`) is checked against the GNU assembler by
`bugfinders/KrakenSDM/tool/check-encodings.py`, not proved.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The memory operands of an operation whose memory operands `Instr.inScope` checks at a 64-bit
address size. No catch-all arm: a new constructor must be listed. `imul`'s destination is left
out: only a register destination has an encoding, and `Instr.inScope` does not look at it. -/
def _root_.Kraken.X64.Operation.memOperands {w} : Operation w → List AddrExpr
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s | .or d s
  | .xor d s | .bt d s | .bts d s | .btr d s | .btc d s => d.mem?.toList ++ s.mem?.toList
  | .movsx d s | .movzx d s | .movbe d s => d.mem?.toList ++ s.mem?.toList
  | .push s => s.mem?.toList
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d | .div d | .idiv d
  | .xchg d _ => d.mem?.toList
  | .cmovcc _ _ s | .adcx _ s | .adox _ s | .mulx _ _ s | .tzcnt _ s | .lzcnt _ s | .bsf _ s
  | .bsr _ s | .popcnt _ s | .rorx _ s _ | .shlx _ s _ | .shrx _ s _ | .sarx _ s _ | .andn _ _ s
  | .bextr _ s _ | .blsi _ s | .blsmsk _ s | .blsr _ s | .bzhi _ s _ | .pdep _ _ s | .pext _ _ s => s.mem?.toList
  | .imul _ s1 s2 => s1.mem?.toList ++ s2.mem?.toList
  | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _ | .rcl d _ | .rcr d _ | .shld d _ _
  | .shrd d _ _ => d.mem?.toList
  | .lea _ m | .prefetch _ m => [m]
  | .jmp t | .call t => t.mem?.toList
  | .movs _ | .stos _ | .bswap _ | .cld | .std | .jcc _ _ | .jrcxz _ | .loop _ _ | .ret | .nop
  | .cbw | .cwd => []

/-- The memory operands of a vector operation, as `Operation.memOperands`. -/
def _root_.Kraken.X64.AvxOperation.memOperands {w} : AvxOperation w → List AddrExpr
  | .movups d s | .vmovups d s | .movaps d s | .vmovaps d s | .vmovdqa d s | .subps d s | .addps d s
  | .movdqu d s | .movdqa d s | .padd _ d s | .pshufb d s | .pand d s | .pandn d s | .por d s
  | .pxor d s | .punpckl _ d s | .punpckh _ d s | .pshufd d s _ | .palignr d s _ | .pblendw d s _
  | .vmovdqu d s | .sha256rnds2 d s | .sha256msg1 d s | .sha256msg2 d s | .vmovdqu32 d s
  | .vmovdqa32 d s | .vpror _ d s _ | .pcmpeq _ d s | .pclmulqdq d s _ => d.mem?.toList ++ s.mem?.toList
  | .vpadd _ d a b | .vpternlog _ d a b _ | .vpshufb d a b | .vshufps d a b _ | .vpermi2 _ d a b
  | .vpand d a b | .vpandn d a b | .vpor d a b | .vpxor d a b | .vpunpckl _ d a b
  | .vpunpckh _ d a b | .vperm2i128 d a b _ | .vpcmpeq _ d a b | .vperm _ d a b
  | .vpclmulqdq d a b _ => d.mem?.toList ++ a.mem?.toList ++ b.mem?.toList
  | .vinserti64x4 d a b _ => d.mem?.toList ++ a.mem?.toList ++ b.mem?.toList
  | .psll _ d c | .psrl _ d c => c.mem?.toList ++ d.mem?.toList
  | .vpsll _ d s c | .vpsrl _ d s c => c.mem?.toList ++ d.mem?.toList ++ s.mem?.toList
  | .vmovIn _ _ s | .movToAvx _ _ s => s.mem?.toList
  | .vmovOut _ d _ | .movFromAvx _ d _ => d.mem?.toList
  | .vmovq _ _ | .vzeroupper => []

/-- The memory operand a `67` prefix (a 32-bit address size) applies to: the one the operation's
encoding puts in `ModRM.r/m` (`rows32`), if it has one. No catch-all arm. -/
def _root_.Kraken.X64.Operation.mem32? {w} : Operation w → Option AddrExpr
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s | .or d s
  | .xor d s | .bt d s | .bts d s | .btr d s | .btc d s => memOf? d s
  | .movsx d s | .movzx d s => movxMem? d s
  | .movbe d s => movbeMem? d s
  | .push s => s.mem?
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d | .div d | .idiv d
  | .xchg d _ => d.mem?
  | .cmovcc _ _ s | .adcx _ s | .adox _ s | .mulx _ _ s | .tzcnt _ s | .lzcnt _ s | .bsf _ s
  | .bsr _ s | .popcnt _ s | .rorx _ s _ | .shlx _ s _ | .shrx _ s _ | .sarx _ s _ | .andn _ _ s
  | .bextr _ s _ | .blsi _ s | .blsmsk _ s | .blsr _ s | .bzhi _ s _ | .pdep _ _ s | .pext _ _ s => s.mem?
  | .imul _ s1 s2 => memOf? s1 s2
  | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _ | .rcl d _ | .rcr d _ | .shld d _ _
  | .shrd d _ _ => d.mem?
  | .lea _ m | .prefetch _ m => some m
  | .jmp t | .call t => t.mem?
  | .movs _ | .stos _ | .bswap _ | .cld | .std | .jcc _ _ | .jrcxz _ | .loop _ _ | .ret | .nop
  | .cbw | .cwd => none

/-- The memory operand a `67` prefix applies to, as `Operation.mem32?`. -/
def _root_.Kraken.X64.AvxOperation.mem32? {w} : AvxOperation w → Option AddrExpr
  | .movups d s | .vmovups d s | .movaps d s | .vmovaps d s | .vmovdqa d s | .subps d s | .addps d s
  | .movdqu d s | .movdqa d s | .padd _ d s | .pshufb d s | .pand d s | .pandn d s | .por d s
  | .pxor d s | .punpckl _ d s | .punpckh _ d s | .pshufd d s _ | .palignr d s _ | .pblendw d s _
  | .vmovdqu d s | .sha256rnds2 d s | .sha256msg1 d s | .sha256msg2 d s | .vmovdqu32 d s
  | .vmovdqa32 d s | .vpror _ d s _ | .pcmpeq _ d s | .pclmulqdq d s _ => avxMem? d s
  | .vpadd _ d a b | .vpternlog _ d a b _ | .vpshufb d a b | .vshufps d a b _ | .vpermi2 _ d a b
  | .vpand d a b | .vpandn d a b | .vpor d a b | .vpxor d a b | .vpunpckl _ d a b
  | .vpunpckh _ d a b | .vperm2i128 d a b _ | .vpcmpeq _ d a b | .vperm _ d a b
  | .vpclmulqdq d a b _ => avxMem3? d a b
  | .vinserti64x4 d a b _ => avxMemIns? d a b
  | .psll _ d c | .psrl _ d c => psShiftMem? d c
  | .vpsll _ d s c | .vpsrl _ d s c => vshiftMem? d s c
  | .vmovIn _ _ s | .movToAvx _ _ s => s.mem?
  | .vmovOut _ d _ | .movFromAvx _ d _ => d.mem?
  | .vmovq _ _ | .vzeroupper => none

/-! ## The ledger

Each reason is one of three kinds, said in its docstring:

- **No encoding.** No byte sequence encodes the instruction in 64-bit mode, and GNU as rejects
  Kraken's spelling of it; the claim loses nothing.
- **Gap.** The toolchain encodes it, and it is out of scope until a `GAPS.md` entry is closed; its
  constructor is `.partial` or `.unmapped`.
- **By design.** The toolchain can encode it, but only from text Kraken never writes: Kraken's
  parser never produces the term, and its printer prints it as a different instruction. The
  headline quantifies over every `Instr` term, so these are real exclusions, chosen because no
  Kraken program contains them; `.proved` and `.partial` count only the shapes Kraken's parser
  produces, or else every constructor would be `.partial` for its `addr32` register forms. -/

/-- **Gap** (GAP-3). `xchg` with a memory operand: it locks implicitly, and the spec's locked access
is not connected to Kraken's atomic `rmw` yet. The toolchain encodes it, so `xchg` is `.partial`. -/
def _root_.Kraken.X64.Operation.lockedXchg {w} : Operation w → Bool
  | .xchg (.mem _) _ => true
  | _ => false

/-- **Gap** (GAPS.md, index, "Not mapped"). `prefetch` (kraken#336): the spec's `PREFETCHh` forms
are not translated yet, so it has no encoder rows (`.unmapped`). -/
def _root_.Kraken.X64.Operation.unmapped {w} : Operation w → Bool
  | .prefetch _ _ => true
  | _ => false

/-- **Gap** (GAPS.md, index, "Not mapped"). Vector shapes whose spec forms are not connected yet, so
they have no encoder rows: none at present. -/
def _root_.Kraken.X64.AvxOperation.unmapped {w} : AvxOperation w → Bool
  | _ => false

/-- **No encoding** (GAPS.md, index, "Not mapped"). `cbw` and `cwd` at 8 bits: Kraken's width is
that of the result (`16 <= w.bits`, `Kraken/X64/Syntax.lean`): `cbw`, `cwde` and `cdqe` (`98`) widen
AL, AX and EAX, and `cwd`, `cdq` and `cqo` (`99`) widen AX, EAX and RAX into DX, EDX and RDX. No
instruction widens a nibble or writes 4 bits of DL, and GNU as rejects `cbwb` and `cwdb`. Kraken's
parser never produces the term; its printer prints it as `cdqe` or `cqo` (`cbwName`, `cwdName`),
which are the 64-bit instructions. `movbe` at 8 bits: its forms (`0F 38 F0`, `0F 38 F1`) have
operand sizes 16, 32 and 64 only, a byte has no bytes to swap, and GNU as rejects `movbeb`. -/
def _root_.Kraken.X64.Operation.noWidth {w} : Operation w → Bool
  | .cbw | .cwd | .movbe .. => w == .W8
  | _ => false

/-- **No encoding** (GAPS.md, index, "Not mapped"). `movbe` between two registers or two memory
operands. Its legacy forms only load a register from memory (`0F 38 F0`) or store one to memory
(`0F 38 F1`), and Kraken leaves both shapes `unimplemented`. GNU as rejects two memory operands;
it encodes two registers only in APX's EVEX form (opcode map 4), which the spec does not have. -/
def _root_.Kraken.X64.Operation.noOperands {w} : Operation w → Bool
  | .movbe d s => isMem d == isMem s
  | _ => false

/-- **No encoding** (GAPS.md, index, "Not mapped"). Lane widths with no instruction: byte lanes of
the packed shifts (`psllb`, `vpsrlb`: no such mnemonic; the spec's AVX10.2 byte shifts are EVEX
only, and the toolchain rejects them), and `vpror` and `vpternlog` at byte and word lanes (AVX-512
has `vprord`, `vprorq`, `vpternlogd` and `vpternlogq` only). -/
def _root_.Kraken.X64.AvxOperation.noLane {w} : AvxOperation w → Bool
  | .psll .W8 _ _ | .psrl .W8 _ _ | .vpsll .W8 _ _ _ | .vpsrl .W8 _ _ _ => true
  | .vpror .W8 _ _ _ | .vpror .W16 _ _ _ => true
  | .vpternlog .W8 .. | .vpternlog .W16 .. => true
  | _ => false

/-- **No encoding** (GAPS.md, index, "Not mapped"). `vperm2i128` other than on ymm registers, and
`vperm` at doubleword and quadword lanes on xmm registers (`permWidth`: `vpermd` and `vpermq` have
no xmm form). -/
def _root_.Kraken.X64.AvxOperation.noWidth : (w : AvxWidth) → AvxOperation w → Bool
  | .W128, .vperm2i128 .. | .W512, .vperm2i128 .. => true
  | w, .vperm n .. => !permWidth n w
  | _, _ => false

/-- **No encoding** (`AddrExpr.inScope`). At a 64-bit address size, a memory operand with `rip` as
the base and an index. -/
def ripIndexed (ms : List AddrExpr) : Bool := ms.any (!·.inScope)

/-- A string operation, `jrcxz` or `loop*`: the address size picks the registers they use
(`RSI`/`ESI`, `RCX`/`ECX`, ...), so they have a `67` form without a memory operand. -/
def _root_.Kraken.X64.Operation.usesAddrSize {w} : Operation w → Bool
  | .movs _ | .stos _ | .jrcxz _ | .loop _ _ => true
  | _ => false

/-- **By design** (README, "What is claimed"). At a 32-bit address size, an instruction without a
memory operand (`mem32? = none`), other than those that `usesAddrSize`: GNU as encodes
`addr32 add %eax, %ebx` (`67 01 c3`), with a prefix that changes nothing, but Kraken's parser
takes the address size from a memory operand or `addr32` on a string operation or `loop`, and its
printer prints `addr32` only there, so no Kraken program has this term. -/
def addr32NoMem (m : Option AddrExpr) : Bool := m.isNone

/-- **By design** (README, "What is claimed"; GAPS.md, index, "Outside `Instr.inScope`"). At a
32-bit address size, a memory operand that names no register: `rip`-relative or absolute
(`AddrExpr.inScope32`). GNU as encodes `addr32 mov 4(%eip), %eax` and `addr32 mov 0x10, %eax`, but
Kraken's parser never produces these at that size, nor does its printer print them with `addr32`.
-/
def addr32NoReg (m : Option AddrExpr) : Bool := m.any (!·.inScope32)

/-- **No encoding.** 64-bit mode has no 16-bit address size (`jcxz`, `loopw`, `(%bx,%si)`), and 8
bits is no address size. -/
def noAddrSize : Width → Bool
  | .W16 | .W8 => true
  | .W64 | .W32 => false

/-- The gaps that depend on the address size, given the instruction's memory operands (`ms`, all
of them; `m32`, the one a `67` prefix applies to) and whether it `usesAddrSize`. -/
def addrGap (ms : List AddrExpr) (usesAddrSize : Bool) (m32 : Option AddrExpr) : Width → Bool
  | .W64 => ripIndexed ms
  | .W32 => !usesAddrSize && (addr32NoMem m32 || addr32NoReg m32)
  | aw => noAddrSize aw

/-- The instructions outside `Instr.inScope`, by reason: exactly the complement of the scope
(`scope_total`, `knownGap_not_inScope`, `Proofs/Scope.lean`). `Instr.excluded` is not here: those
instructions are in scope, and the headline leaves them out by its hypothesis. -/
def _root_.Kraken.X64.Instr.knownGap : Instr → Bool
  | .regular aw _ op =>
    op.lockedXchg ||                                        -- gap: GAP-3
    op.unmapped ||                                          -- gap: `prefetch`
    op.noWidth ||                                           -- no encoding: `cbw`, `cwd`, `movbe` at 8 bits
    op.noOperands ||                                        -- no encoding: `movbe` reg-reg, mem-mem
    addrGap op.memOperands op.usesAddrSize op.mem32? aw     -- by address size, above
  | .avx aw w op =>
    op.unmapped ||                                          -- gap: none at present
    op.noLane ||                                            -- no encoding: byte lanes, `vprorb/w`, `vpternlogb/w`
    op.noWidth w ||                                         -- no encoding: `vperm2i128`, `vpermd/q` on xmm
    addrGap op.memOperands false op.mem32? aw               -- by address size, above

end KrakenSDM.Spec

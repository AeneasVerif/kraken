module

public import LeanQbe.T.Main
public import LeanQbe.T.DebugAsmCommon
public import LeanQbe.T.Amd64.Frame
public import LeanQbe.T.Amd64.PrintATTAlign
public import Kraken.X64.PrintATT
import Std.Data.HashSet

/-!
# SysV x64 Debug Assembly & CFI Unwind Emitter

Transforms verified `List Kraken.X64.Directive` output from `LeanQbe.T.compile` into ELF-clean
AT&T assembly with **zero** machine-code changes in `.text`:
* ELF function metadata: `.globl fn`, `.type fn, %function`, `.size fn, .-fn`.
* Local label scrubbing: rewrites `{fn}.L{i}` definitions and internal branch/const-expr
  references to `.L{fn}.L{i}` so zero `NOTYPE LOCAL` block symbols leak into `.symtab`.
* Exact static-frame DWARF CFI: `.cfi_startproc`, `.cfi_def_cfa_offset`, `.cfi_offset` for
  `saveCs`, `.cfi_restore`, `.cfi_def_cfa_offset 8`, and `.cfi_remember_state` /
  `.cfi_restore_state` across multi-exit `ret` and tail-call `jmp` boundaries, closed by
  `.cfi_endproc`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open Std
open LeanQbe.T LeanQbe.T.DebugAsmCommon Kraken.X64

/-- Frame hints specialization for SysV x64 (`x64Target`). -/
abbrev X64Hints : Type := Hints Reg64 RegMm CondCode

private def dirLabel? : Directive → Option Sym | .label l => some l | _ => none

private def scrubConst (fn : Sym) (nonLocal : HashSet Sym) : ConstExpr → ConstExpr
  | .label l => .label (scrubSym fn nonLocal l)
  | .add a b => .add (scrubConst fn nonLocal a) (scrubConst fn nonLocal b)
  | .sub a b => .sub (scrubConst fn nonLocal a) (scrubConst fn nonLocal b)
  | e => e

private def scrubAddr (fn : Sym) (nonLocal : HashSet Sym) (a : AddrExpr) : AddrExpr :=
  { a with disp := scrubConst fn nonLocal a.disp }

private def scrubRM {w : Width} (fn : Sym) (nonLocal : HashSet Sym) : RegOrMem w → RegOrMem w
  | .reg r => .reg r | .mem a => .mem (scrubAddr fn nonLocal a)

private def scrubOpd {w : Width} (fn : Sym) (nonLocal : HashSet Sym) : Operand w → Operand w
  | .regOrMem rm => .regOrMem (scrubRM fn nonLocal rm) | .imm c => .imm (scrubConst fn nonLocal c)

private def scrubRelRM (fn : Sym) (nonLocal : HashSet Sym) : RelRegOrMem → RelRegOrMem
  | .rel c => .rel (scrubConst fn nonLocal c) | .reg r => .reg r
  | .mem a => .mem (scrubAddr fn nonLocal a)

private def scrubSC (fn : Sym) (nonLocal : HashSet Sym) : ShiftCountExpr → ShiftCountExpr
  | .cl => .cl | .imm8 c => .imm8 (scrubConst fn nonLocal c)

private def scrubAvxRM {w : AvxWidth} (fn : Sym) (nonLocal : HashSet Sym) :
    AvxRegOrMem w → AvxRegOrMem w
  | .avx r => .avx r | .mem a => .mem (scrubAddr fn nonLocal a)

private def scrubAvxSC (fn : Sym) (nonLocal : HashSet Sym) : AvxShiftCount → AvxShiftCount
  | .regOrMem rm => .regOrMem (scrubAvxRM fn nonLocal rm)
  | .imm8 c => .imm8 (scrubConst fn nonLocal c)

private def scrubOp {w : Width} (fn : Sym) (nonLocal : HashSet Sym) :
    Operation w → Operation w := fun op =>
  let sr := scrubRM fn nonLocal; let so := scrubOpd fn nonLocal
  let sc := scrubSC fn nonLocal; let kc := scrubConst fn nonLocal
  match op with
  | .mov d p => .mov (sr d) (so p)
  | .movbe d rm => .movbe (sr d) (sr rm)
  | .movsx d rm => .movsx (sr d) (scrubRM fn nonLocal rm)
  | .movzx d rm => .movzx (sr d) (scrubRM fn nonLocal rm)
  | .push p => .push (so p) | .pop d => .pop (sr d) | .setcc cc d => .setcc cc (sr d)
  | .cmovcc cc r rm => .cmovcc cc r (sr rm) | .lea r a => .lea r (scrubAddr fn nonLocal a)
  | .add d p => .add (sr d) (so p) | .adc d p => .adc (sr d) (so p)
  | .adcx r rm => .adcx r (sr rm) | .adox r rm => .adox r (sr rm)
  | .inc rm => .inc (sr rm) | .dec rm => .dec (sr rm) | .neg rm => .neg (sr rm)
  | .sub d p => .sub (sr d) (so p) | .sbb d p => .sbb (sr d) (so p)
  | .cmp rm p => .cmp (sr rm) (so p) | .mul rm => .mul (sr rm)
  | .mulx r1 r2 rm => .mulx r1 r2 (sr rm) | .imul1 rm => .imul1 (sr rm)
  | .imul d rm p => .imul (d.map sr) (sr rm) (so p) | .div rm => .div (sr rm)
  | .idiv rm => .idiv (sr rm) | .test rm p => .test (sr rm) (so p)
  | .and d p => .and (sr d) (so p) | .not d => .not (sr d) | .or d p => .or (sr d) (so p)
  | .xor d p => .xor (sr d) (so p) | .shl d s => .shl (sr d) (sc s)
  | .shr d s => .shr (sr d) (sc s) | .sar d s => .sar (sr d) (sc s)
  | .shld d r s => .shld (sr d) r (sc s) | .shrd d r s => .shrd (sr d) r (sc s)
  | .rol d s => .rol (sr d) (sc s) | .ror d s => .ror (sr d) (sc s)
  | .rcl d s => .rcl (sr d) (sc s) | .rcr d s => .rcr (sr d) (sc s)
  | .lzcnt r rm => .lzcnt r (sr rm) | .tzcnt r rm => .tzcnt r (sr rm)
  | .bsf r rm => .bsf r (sr rm) | .bsr r rm => .bsr r (sr rm) | .popcnt r rm => .popcnt r (sr rm)
  | .bt d p => .bt (sr d) (so p) | .bts d p => .bts (sr d) (so p)
  | .btr d p => .btr (sr d) (so p) | .btc d p => .btc (sr d) (so p)
  | .xchg d r => .xchg (sr d) r
  | .shlx r rm r2 => .shlx r (sr rm) r2
  | .shrx r rm r2 => .shrx r (sr rm) r2 | .sarx r rm r2 => .sarx r (sr rm) r2
  | .andn r r1 rm => .andn r r1 (sr rm) | .bextr r rm r2 => .bextr r (sr rm) r2
  | .blsi r rm => .blsi r (sr rm) | .blsmsk r rm => .blsmsk r (sr rm)
  | .blsr r rm => .blsr r (sr rm) | .bzhi r rm r2 => .bzhi r (sr rm) r2
  | .pdep r r1 rm => .pdep r r1 (sr rm) | .pext r r1 rm => .pext r r1 (sr rm)
  | .rorx r rm ce => .rorx r (sr rm) (kc ce) | .jcc cc l => .jcc cc (scrubSym fn nonLocal l)
  | .jrcxz l => .jrcxz (scrubSym fn nonLocal l)
  | .loop c l => .loop c (scrubSym fn nonLocal l)
  | .jmp rrm => .jmp (scrubRelRM fn nonLocal rrm) | .call rrm => .call (scrubRelRM fn nonLocal rrm)
  | .prefetch h a => .prefetch h (scrubAddr fn nonLocal a)
  | op => op

private def scrubAvx {w : AvxWidth} (fn : Sym) (nonLocal : HashSet Sym) :
    AvxOperation w → AvxOperation w := fun op =>
  let sa := scrubAvxRM fn nonLocal; let kc := scrubConst fn nonLocal
  let asc := scrubAvxSC fn nonLocal
  match op with
  | .movups d s => .movups (sa d) (sa s) | .vmovups d s => .vmovups (sa d) (sa s)
  | .movaps d s => .movaps (sa d) (sa s) | .vmovaps d s => .vmovaps (sa d) (sa s)
  | .subps d s => .subps (sa d) (sa s)
  | .addps d s => .addps (sa d) (sa s) | .movdqu d s => .movdqu (sa d) (sa s)
  | .movdqa d s => .movdqa (sa d) (sa s) | .vmovdqa d s => .vmovdqa (sa d) (sa s)
  | .movToAvx n d s => .movToAvx n d (scrubRM fn nonLocal s)
  | .movFromAvx n d s => .movFromAvx n (scrubRM fn nonLocal d) s
  | .padd n d s => .padd n (sa d) (sa s) | .pcmpeq n d s => .pcmpeq n (sa d) (sa s)
  | .pshufb d s => .pshufb (sa d) (sa s) | .pand d s => .pand (sa d) (sa s)
  | .pandn d s => .pandn (sa d) (sa s) | .por d s => .por (sa d) (sa s)
  | .pxor d s => .pxor (sa d) (sa s)
  | .psll n d c => .psll n (sa d) (asc c) | .psrl n d c => .psrl n (sa d) (asc c)
  | .punpckl n d s => .punpckl n (sa d) (sa s) | .punpckh n d s => .punpckh n (sa d) (sa s)
  | .pshufd d s c => .pshufd (sa d) (sa s) (kc c)
  | .palignr d s c => .palignr (sa d) (sa s) (kc c)
  | .pblendw d s c => .pblendw (sa d) (sa s) (kc c)
  | .vmovdqu d s => .vmovdqu (sa d) (sa s) | .vmovIn n d s => .vmovIn n d (scrubRM fn nonLocal s)
  | .vmovOut n d s => .vmovOut n (scrubRM fn nonLocal d) s
  | .sha256rnds2 d s => .sha256rnds2 (scrubAvxRM fn nonLocal d) (scrubAvxRM fn nonLocal s)
  | .sha256msg1 d s => .sha256msg1 (scrubAvxRM fn nonLocal d) (scrubAvxRM fn nonLocal s)
  | .sha256msg2 d s => .sha256msg2 (scrubAvxRM fn nonLocal d) (scrubAvxRM fn nonLocal s)
  | .vmovdqu32 d s => .vmovdqu32 (sa d) (sa s) | .vmovdqa32 d s => .vmovdqa32 (sa d) (sa s)
  | .vpadd n d s1 s2 => .vpadd n (sa d) (sa s1) (sa s2)
  | .vpcmpeq n d s1 s2 => .vpcmpeq n (sa d) (sa s1) (sa s2)
  | .vperm n d s1 s2 => .vperm n (sa d) (sa s1) (sa s2)
  | .vpshufb d s1 s2 => .vpshufb (sa d) (sa s1) (sa s2)
  | .vshufps d s1 s2 c => .vshufps (sa d) (sa s1) (sa s2) (kc c)
  | .vpermi2 n d s1 s2 => .vpermi2 n (sa d) (sa s1) (sa s2)
  | .vinserti64x4 d s1 s2 c =>
    .vinserti64x4 (scrubAvxRM fn nonLocal d) (scrubAvxRM fn nonLocal s1)
      (scrubAvxRM fn nonLocal s2) (kc c)
  | .vpror n d s c => .vpror n (sa d) (sa s) (kc c)
  | .vpsll n d s c => .vpsll n (sa d) (sa s) (asc c)
  | .vpsrl n d s c => .vpsrl n (sa d) (sa s) (asc c)
  | .vpternlog n d s1 s2 c => .vpternlog n (sa d) (sa s1) (sa s2) (kc c)
  | .vpand d s1 s2 => .vpand (sa d) (sa s1) (sa s2)
  | .vpandn d s1 s2 => .vpandn (sa d) (sa s1) (sa s2)
  | .vpor d s1 s2 => .vpor (sa d) (sa s1) (sa s2)
  | .vpxor d s1 s2 => .vpxor (sa d) (sa s1) (sa s2)
  | .vpunpckl n d s1 s2 => .vpunpckl n (sa d) (sa s1) (sa s2)
  | .vpunpckh n d s1 s2 => .vpunpckh n (sa d) (sa s1) (sa s2)
  | .vperm2i128 d s1 s2 c =>
    .vperm2i128 (scrubAvxRM fn nonLocal d) (scrubAvxRM fn nonLocal s1)
      (scrubAvxRM fn nonLocal s2) (kc c)
  | .pclmulqdq d s c => .pclmulqdq (sa d) (sa s) (kc c)
  | .vpclmulqdq d s1 s2 c => .vpclmulqdq (sa d) (sa s1) (sa s2) (kc c)
  | .vaddsd d s1 s2 => .vaddsd d s1 (sa s2) | .vsubsd d s1 s2 => .vsubsd d s1 (sa s2)
  | .vmulsd d s1 s2 => .vmulsd d s1 (sa s2) | .vdivsd d s1 s2 => .vdivsd d s1 (sa s2)
  | .vsqrtsd d s1 s2 => .vsqrtsd d s1 (sa s2) | .vfmadd231sd d s1 s2 => .vfmadd231sd d s1 (sa s2)
  | .vucomisd s1 s2 => .vucomisd s1 (sa s2)
  | .vcvtsi2sd n d s1 s2 => .vcvtsi2sd n d s1 (scrubRM fn nonLocal s2)
  | .vcvttsd2si n d s => .vcvttsd2si n d (sa s)
  | .vaddpd d s1 s2 => .vaddpd d s1 (sa s2) | .vsubpd d s1 s2 => .vsubpd d s1 (sa s2)
  | .vmulpd d s1 s2 => .vmulpd d s1 (sa s2) | .vfmadd231pd d s1 s2 => .vfmadd231pd d s1 (sa s2)
  | .vbroadcastsd d s => .vbroadcastsd d (scrubAvxRM fn nonLocal s)
  | .vcvtps2pd d s => .vcvtps2pd d (scrubAvxRM fn nonLocal s)
  | .vunpcklpd d s1 s2 => .vunpcklpd d s1 (sa s2)
  | .vunpckhpd d s1 s2 => .vunpckhpd d s1 (sa s2)
  | .vinsertf128 d s1 s2 c => .vinsertf128 d s1 (scrubAvxRM fn nonLocal s2) (kc c)
  | .vextractf128 d s c => .vextractf128 (scrubAvxRM fn nonLocal d) s (kc c)
  | .vmovupd d s => .vmovupd (sa d) (sa s)
  | .vpandq d s1 s2 => .vpandq d s1 (sa s2) | .vpxorq d s1 s2 => .vpxorq d s1 (sa s2)
  | .vinsertf64x4 d s1 s2 c => .vinsertf64x4 d s1 (scrubAvxRM fn nonLocal s2) (kc c)
  | .vextractf64x4 d s c => .vextractf64x4 (scrubAvxRM fn nonLocal d) s (kc c)
  | op => op

private def scrubDir (fn : Sym) (nonLocal : HashSet Sym) : Directive → Directive
  | .instr (.regular w ow op) => .instr (.regular w ow (scrubOp fn nonLocal op))
  | .instr (.avx w ow op) => .instr (.avx w ow (scrubAvx fn nonLocal op))
  | .label l => .label (scrubSym fn nonLocal l)
  | .byteArray bs => .byteArray bs | .word n e => .word n (scrubConst fn nonLocal e)
  | d@(.align _ _) | d@(.nop _) | d@(.nops _) => d

private def cfiReg : Reg64 → String
  | .rax => "%rax" | .rbx => "%rbx" | .rcx => "%rcx" | .rdx => "%rdx"
  | .rsi => "%rsi" | .rdi => "%rdi" | .rsp => "%rsp" | .rbp => "%rbp"
  | .r8  => "%r8"  | .r9  => "%r9"  | .r10 => "%r10" | .r11 => "%r11"
  | .r12 => "%r12" | .r13 => "%r13" | .r14 => "%r14" | .r15 => "%r15"

private def isTailDir (fn : Sym) (nonLocal : HashSet Sym) : Directive → Option String
  | .instr (.regular .W64 .W64 .ret) => some "ret"
  | .instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label sym) .after_current_instruction)))) =>
    if isLocalFnLabel fn nonLocal sym then none else some s!"jmp {sym}"
  | .instr (.regular .W64 .W64 (.jmp (.reg (.low r .W64)))) =>
    some s!"jmp *{cfiReg r}"
  | .instr (.regular .W64 .W64 (.jmp (.mem a))) =>
    some s!"jmp *{ATT.addr .W64 (scrubAddr fn nonLocal a)}"
  | _ => none

private def matchPushPrefix : List Reg64 → List Directive → List Reg64 × List Directive
  | acc, .instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64))))) :: rest =>
    if x64Frame.calleeSaved.contains r && !acc.contains r then
      matchPushPrefix (r :: acc) rest
    else
      (acc.reverse, .instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64))))) :: rest)
  | acc, ds => (acc.reverse, ds)

private def matchSubRem (body : List Directive) : Option (Nat × List Directive) :=
  match body with
  | .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 c)))) :: rest =>
    let rem := c.toInt.toNat
    if c.toInt >= 8 && rem % 8 == 0 && body.take 1 == emitClean (x64SubSpRemIns rem) then
      some (rem, rest)
    else none
  | .instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.imm (.int64 c)))) ::
    .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.reg (.low .r10 .W64)))) :: rest =>
    let rem := c.toUInt64.toNat
    if rem >= 8 && rem % 8 == 0 && body.take 2 == emitClean (x64SubSpRemIns rem) then
      some (rem, rest)
    else none
  | _ => none

private def addrUsesRsp (a : AddrExpr) : Bool :=
  a.base == some (.reg .rsp) || match a.idx with | some i => i.reg == .rsp | none => false

private def rmUsesRsp {w : Width} : RegOrMem w → Bool
  | .reg (.low .rsp _) => true | .mem a => addrUsesRsp a | _ => false

private def avxRmUsesRsp {w : AvxWidth} : AvxRegOrMem w → Bool
  | .mem a => addrUsesRsp a | _ => false

private def isNonLeafOrFrameDir : Directive → Bool
  | .instr (.regular _ _ (.call _)) | .instr (.regular _ _ (.push _))
  | .instr (.regular _ _ (.pop _)) | .instr (.regular _ _ (.lea (.low .rsp _) _)) => true
  | .instr (.regular _ _ (.jmp (.mem a))) => addrUsesRsp a
  | .instr (.regular _ _ (.sub d _)) | .instr (.regular _ _ (.add d _)) => rmUsesRsp d
  | .instr (.regular _ _ (.mov d op)) =>
    rmUsesRsp d || match op with | .regOrMem rm => rmUsesRsp rm | .imm _ => false
  | .instr (.avx _ _ (.vmovdqu32 d s)) | .instr (.avx _ _ (.vmovdqu d s))
  | .instr (.avx _ _ (.vmovups d s)) | .instr (.avx _ _ (.vmovupd d s)) =>
    avxRmUsesRsp d || avxRmUsesRsp s
  | .instr (.avx _ _ (.vmovIn _ _ s)) => rmUsesRsp s
  | .instr (.avx _ _ (.vmovOut _ d _)) => rmUsesRsp d
  | .instr (.avx _ _ (.vaddsd _ _ s)) | .instr (.avx _ _ (.vsubsd _ _ s))
  | .instr (.avx _ _ (.vmulsd _ _ s)) | .instr (.avx _ _ (.vdivsd _ _ s))
  | .instr (.avx _ _ (.vsqrtsd _ _ s)) | .instr (.avx _ _ (.vfmadd231sd _ _ s))
  | .instr (.avx _ _ (.vucomisd _ s)) | .instr (.avx _ _ (.vcvttsd2si _ _ s)) => avxRmUsesRsp s
  | .instr (.avx _ _ (.vcvtsi2sd _ _ _ s)) => rmUsesRsp s
  | .instr (.avx _ _ (.vpand d s1 s2)) | .instr (.avx _ _ (.vpxor d s1 s2))
  | .instr (.avx _ _ (.vpcmpeq _ d s1 s2)) =>
    avxRmUsesRsp d || avxRmUsesRsp s1 || avxRmUsesRsp s2
  | .instr (.avx _ _ (.vaddpd _ _ s))
  | .instr (.avx _ _ (.vsubpd _ _ s)) | .instr (.avx _ _ (.vmulpd _ _ s))
  | .instr (.avx _ _ (.vfmadd231pd _ _ s)) | .instr (.avx _ _ (.vunpcklpd _ _ s))
  | .instr (.avx _ _ (.vunpckhpd _ _ s)) => avxRmUsesRsp s
  | .instr (.avx _ _ (.vbroadcastsd _ s)) | .instr (.avx _ _ (.vcvtps2pd _ s))
  | .instr (.avx _ _ (.vinsertf128 _ _ s _))
  | .instr (.avx _ _ (.vextractf128 s _ _))
  | .instr (.avx _ _ (.vpandq _ _ s)) | .instr (.avx _ _ (.vpxorq _ _ s))
  | .instr (.avx _ _ (.vinsertf64x4 _ _ s _))
  | .instr (.avx _ _ (.vextractf64x4 s _ _)) => avxRmUsesRsp s
  | _ => false

private def inferFnFrame (fn : Sym) (_nonLocal : HashSet Sym) (body : List Directive) :
    Except String (FnFrameInfo Reg64) :=
  let (saved, afterPush) := matchPushPrefix [] body
  match matchSubRem afterPush with
  | some (rem, _) =>
    let sz := 8 * saved.length + rem
    if sz % 16 == 8 && saved.length <= sz / 8 then
      .ok ⟨false, sz / 8 - saved.length, saved⟩
    else .error s!"function '{fn}': misaligned x64 prologue size {sz}"
  | none =>
    if saved.isEmpty then
      if x64Frame.leafZeroFrame && !body.any isNonLeafOrFrameDir then .ok ⟨true, 0, []⟩
      else .error s!"function '{fn}': unrecognized x64 prologue"
    else if saved.length % 2 == 1 then
      .ok ⟨false, 0, saved⟩
    else .error s!"function '{fn}': misaligned x64 push-only prologue"

private def x64Cfg (fn : Sym) (nonLocal loopHdrs : HashSet Sym) (loopAlign : Bool) :
    DebugAsmCfg Directive Reg64 where
  commentPfx := "#"
  p2align? := none
  emitLtorg := false
  cfaDesc sz := s!"rsp+{8 + sz}"
  frameSize := x64FrameSize
  enterSteps fn info sz :=
    let ns := info.nslots + info.saved.length
    let rem := sz - 8 * info.saved.length
    let pushSteps : List (List Directive × List String × String) :=
      (List.range info.saved.length).zip info.saved |>.map fun (k, r) =>
        let off := 8 + 8 * (k + 1)
        ([x64PushD r], [s!"\t.cfi_def_cfa_offset {off}", s!"\t.cfi_offset {cfiReg r}, -{off}"],
          s!"function '{fn}': pushq mismatch for {cfiReg r}")
    let subSteps : List (List Directive × List String × String) :=
      if rem == 0 then []
      else [(emitClean (x64SubSpRemIns rem), [s!"\t.cfi_def_cfa_offset {8 + sz}"],
        s!"function '{fn}': prologue mismatch for totalSlots={ns}")]
    pushSteps ++ subSteps
  leaveSteps info sz :=
    let rem := sz - 8 * info.saved.length
    let addSteps : List (List Directive × List String) :=
      if rem == 0 then []
      else
        let off := 8 + 8 * info.saved.length
        [(emitClean (x64AddSpRemIns rem), [s!"\t.cfi_def_cfa_offset {off}"])]
    let popSteps : List (List Directive × List String) :=
      (List.range info.saved.length).zip info.saved.reverse |>.map fun (k, r) =>
        let off := 8 + 8 * (info.saved.length - 1 - k)
        ([x64PopD r], [s!"\t.cfi_restore {cfiReg r}", s!"\t.cfi_def_cfa_offset {off}"])
    addSteps ++ popSteps
  isTailDir := isTailDir fn nonLocal
  printDir d := ATT.directive (scrubDir fn nonLocal d)
  cfiReg := cfiReg
  preBodyDir d := match d with
    | .label l => if loopAlign && loopHdrs.contains l then some loopAlignDirective else none
    | _ => none

/-- Emit ELF + DWARF CFI + `.L`-scrubbed x64 assembly from compiled `fs` and `code`.
When `hints?` is supplied, exact `(nslots, saved)` values are enforced against `code`; otherwise
they are inferred and cross-checked across prologue and all exit tails. -/
def emitX64DebugAsmChecked (fs : List Fn) (code : List Directive)
    (hints? : Option (List X64Hints) := none) (exits : List Sym := [])
    (comments : Bool := false) (loopAlign : Bool := true) : Except String String :=
  emitDebugAsmChecked dirLabel? ATT.directive
    (fun fn body h => fnInfoOfHints x64Frame.leafZeroFrame (x64PushPrologue 0 []).1
      isNonLeafOrFrameDir s!"function '{fn}': prologue mismatch for totalSlots=0"
      h.nslots h.saved body)
    inferFnFrame (fun fn info nonLocal body out =>
      let loopHdrs : HashSet Sym :=
        if loopAlign then (detectLoopHeaders body).foldl (fun s l => s.insert l) {} else {}
      emitFnWithCfi (x64Cfg fn nonLocal loopHdrs loopAlign) fn info comments body out)
    fs code hints? exits

/-- Infallible wrapper around `emitX64DebugAsmChecked` for CLI assembly emission. -/
def emitX64DebugAsm (fs : List Fn) (code : List Directive)
    (hints? : Option (List X64Hints) := none) (exits : List Sym := [])
    (comments : Bool := false) (loopAlign : Bool := true) : String :=
  match emitX64DebugAsmChecked fs code hints? exits comments loopAlign with
  | .ok s => s | .error e => panic! s!"emitX64DebugAsm: {e}"

end LeanQbe.T.Amd64

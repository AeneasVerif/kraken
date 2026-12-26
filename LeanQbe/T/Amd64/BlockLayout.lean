module

public import LeanQbe.T.BlockLayout
public import LeanQbe.T.Amd64.Base

/-!
# x86-64 Profile-Free Block Placement & Branch-Polarity Layout (`Amd64/BlockLayout`)

Pure SysV x86-64 instantiation of `LeanQbe.T.BlockLayout` (`x64LayoutOps`, `x64LayoutDirs`) with
zero `*Lemmas*` imports so `Amd64/Isa` and executable drivers never link verification proofs.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Amd64

open LeanQbe.T
open LeanQbe.T.BlockLayout

/-- True iff `e : ConstExpr` is completely independent of PC (`p`) and `[Labels]`. -/
def x64ConstPure : ConstExpr → Bool
  | .int64 _ => true
  | .add e1 e2 | .sub e1 e2 => x64ConstPure e1 && x64ConstPure e2
  | .label _ | .before_current_instruction | .after_current_instruction => false

/-- True iff `a : AddrExpr` has no `%rip` base and a pure displacement. -/
def x64AddrPure (a : AddrExpr) : Bool :=
  a.base != some .rip && x64ConstPure a.disp

/-- True iff `rm : RegOrMem w` is PC- and label-independent. -/
def x64RmPure {w : Width} : RegOrMem w → Bool
  | .reg _ => true
  | .mem a => x64AddrPure a

/-- True iff `op : Operand w` is PC- and label-independent. -/
def x64OpdPure {w : Width} : Operand w → Bool
  | .regOrMem rm => x64RmPure rm
  | .imm e => x64ConstPure e

/-- True iff `sc : ShiftCountExpr` is PC- and label-independent. -/
def x64ShiftPure : ShiftCountExpr → Bool
  | .cl => true
  | .imm8 e => x64ConstPure e

/-- True iff `rm : AvxRegOrMem w` is PC- and label-independent. -/
def x64AvxRmPure {w : AvxWidth} : AvxRegOrMem w → Bool
  | .avx _ => true
  | .mem a => x64AddrPure a

/-- True iff an `Operation w` is straightline and PC/label-independent (no `jmp`/`jcc`/`call`/`ret`,
no `%rip`-relative address, no symbolic/PC `ConstExpr`). -/
def x64OpStraightPure {w : Width} : Operation w → Bool
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s
  | .test d s | .and d s | .or d s | .xor d s | .btc d s =>
    x64RmPure d && x64OpdPure s
  | .movsx d s | .movzx d s => x64RmPure d && x64RmPure s
  | .push s => x64OpdPure s
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d
  | .div d | .idiv d | .cmovcc _ _ d | .adcx _ d | .adox _ d | .mulx _ _ d
  | .lzcnt _ d | .tzcnt _ d | .bsr _ d | .popcnt _ d | .xchg d _
  | .shlx _ d _ | .shrx _ d _ | .sarx _ d _ =>
    x64RmPure d
  | .movs _ | .stos _ | .bswap _ | .cld | .std | .cwd | .nop _ | .nopalign _ _ => true
  | .lea _ a | .prefetch _ a => x64AddrPure a
  | .imul dst? s1 s2 =>
    (match dst? with | some d => x64RmPure d | none => true) && x64RmPure s1 && x64OpdPure s2
  | .shl d sc | .shr d sc | .sar d sc | .shld d _ sc | .shrd d _ sc
  | .rol d sc | .ror d sc | .rcl d sc | .rcr d sc =>
    x64RmPure d && x64ShiftPure sc
  | .rorx _ s imm => x64RmPure s && x64ConstPure imm
  | .jcc _ _ | .jmp _ | .call _ | .ret => false

/-- True iff an `AvxOperation w` is PC- and label-independent. -/
def x64AvxOpPure {w : AvxWidth} : AvxOperation w → Bool
  | .movups d s | .vmovups d s | .movaps d s | .vmovaps d s | .subps d s | .addps d s
  | .movdqu d s | .movdqa d s | .vmovdqa d s | .paddd d s | .pshufb d s | .vmovdqu d s
  | .sha256rnds2 d s | .sha256msg1 d s | .sha256msg2 d s
  | .vmovdqu32 d s | .vmovdqa32 d s =>
    x64AvxRmPure d && x64AvxRmPure s
  | .pshufd d s imm | .palignr d s imm | .pblendw d s imm
  | .vprord d s imm | .vpsrld d s imm =>
    x64AvxRmPure d && x64AvxRmPure s && x64ConstPure imm
  | .vmovIn _ _ s => x64RmPure s
  | .vmovOut _ d _ => x64RmPure d
  | .vmovq _ _ | .vzeroupper => true
  | .vpaddd d s1 s2 | .vpshufb d s1 s2 | .vpermi2q d s1 s2 | .vpermi2d d s1 s2 =>
    x64AvxRmPure d && x64AvxRmPure s1 && x64AvxRmPure s2
  | .vpternlogd d s2 s3 imm | .vshufps d s2 s3 imm | .vinserti64x4 d s2 s3 imm =>
    x64AvxRmPure d && x64AvxRmPure s2 && x64AvxRmPure s3 && x64ConstPure imm
  | .vaddsd _ _ s | .vsubsd _ _ s | .vmulsd _ _ s | .vdivsd _ _ s | .vsqrtsd _ _ s
  | .vfmadd231sd _ _ s | .vucomisd _ s | .vcvttsd2si _ _ s => x64AvxRmPure s
  | .vcvtsi2sd _ _ _ s => x64RmPure s
  | .vpand _ _ s | .vpxor _ _ s | .vpcmpeqd _ _ s
  | .vaddpd _ _ s | .vsubpd _ _ s | .vmulpd _ _ s | .vfmadd231pd _ _ s
  | .vunpcklpd _ _ s | .vunpckhpd _ _ s => x64AvxRmPure s
  | .vbroadcastsd _ s | .vcvtps2pd _ s => x64AvxRmPure s
  | .vpsrlq _ _ i | .vpsllq _ _ i => x64ConstPure i
  | .vinsertf128 _ _ s i => x64AvxRmPure s && x64ConstPure i
  | .vextractf128 d _ i => x64AvxRmPure d && x64ConstPure i
  | .vmovupd d s => x64AvxRmPure d && x64AvxRmPure s
  | .vpandq _ _ s | .vpxorq _ _ s => x64AvxRmPure s
  | .vinsertf64x4 _ _ s i => x64AvxRmPure s && x64ConstPure i
  | .vextractf64x4 d _ i => x64AvxRmPure d && x64ConstPure i

/-- True iff `d : Directive` is safely relocatable by `BlockLayout` (either a `.label`,
canonical relative `jmp`/`jcc`/`call`, `ret`, or PC/label-independent straightline instruction). -/
def x64DirRelocatable : Directive → Bool
  | .label _ => true
  | .byteArray _ | .word _ _ => false
  | .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label _) .after_current_instruction)))) => true
  | .instr (.regular .W64 .W64 (.jcc _ _)) => true
  | .instr (.regular .W64 .W64 (.call (.rel (.sub (.label _) .after_current_instruction)))) => true
  | .instr (.regular .W64 .W64 .ret) => true
  | .instr (.regular _ _ op) => x64OpStraightPure op
  | .instr (.avx _ _ op) => x64AvxOpPure op

/-- Back-compat alias for shared `BlockLayout.isColdCalleeName`. -/
abbrev isColdCalleeName : Sym → Bool := BlockLayout.isColdCalleeName

/-- Canonical x86-64 `jmp l` directive (matching `x64Gpr.jmp` and `x64Frame.exitJmp`). -/
def x64MkJmp (l : Sym) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction))))

/-- Canonical x86-64 `jcc cc l` directive (matching `x64Gpr.jcc`). -/
def x64MkCond (cc : CondCode) (l : Sym) : Directive :=
  .instr (.regular .W64 .W64 (.jcc cc l))

/-- Heuristic memory-operand detector (used only by untrusted planner `planOrder`). -/
def x64RmMem {w : Width} : RegOrMem w → Bool
  | .mem _ => true
  | .reg _ => false

def x64OpdMem {w : Width} : Operand w → Bool
  | .regOrMem rm => x64RmMem rm
  | .imm _ => false

def x64AvxRmMem {w : AvxWidth} : AvxRegOrMem w → Bool
  | .mem _ => true
  | .avx _ => false

def x64OpHasMem {w : Width} : Operation w → Bool
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s
  | .test d s | .and d s | .or d s | .xor d s =>
    x64RmMem d || x64OpdMem s
  | .movsx d s | .movzx d s => x64RmMem d || x64RmMem s
  | .push _ | .pop _ | .movs _ | .stos _ => true
  | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d
  | .div d | .idiv d | .cmovcc _ _ d | .adcx _ d | .adox _ d | .mulx _ _ d
  | .lzcnt _ d | .tzcnt _ d | .popcnt _ d | .shlx _ d _ | .shrx _ d _ | .sarx _ d _
  | .shl d _ | .shr d _ | .sar d _ | .shld d _ _ | .shrd d _ _
  | .rol d _ | .ror d _ | .rcl d _ | .rcr d _ | .rorx _ d _ =>
    x64RmMem d
  | .imul dst? s1 s2 =>
    (match dst? with | some d => x64RmMem d | none => false) || x64RmMem s1 || x64OpdMem s2
  | _ => false

def x64DirHasMem : Directive → Bool
  | .instr (.regular _ _ op) => x64OpHasMem op
  | .instr (.avx _ _ (.movups d s)) | .instr (.avx _ _ (.vmovups d s))
  | .instr (.avx _ _ (.movaps d s)) | .instr (.avx _ _ (.subps d s))
  | .instr (.avx _ _ (.addps d s)) | .instr (.avx _ _ (.movdqu d s))
  | .instr (.avx _ _ (.movdqa d s)) | .instr (.avx _ _ (.paddd d s))
  | .instr (.avx _ _ (.pshufb d s)) | .instr (.avx _ _ (.vmovdqu d s))
  | .instr (.avx _ _ (.vmovdqu32 d s)) | .instr (.avx _ _ (.vmovdqa32 d s))
  | .instr (.avx _ _ (.vmovupd d s)) =>
    x64AvxRmMem d || x64AvxRmMem s
  | .instr (.avx _ _ (.vaddsd _ _ s)) | .instr (.avx _ _ (.vsubsd _ _ s))
  | .instr (.avx _ _ (.vmulsd _ _ s)) | .instr (.avx _ _ (.vdivsd _ _ s))
  | .instr (.avx _ _ (.vsqrtsd _ _ s)) | .instr (.avx _ _ (.vfmadd231sd _ _ s))
  | .instr (.avx _ _ (.vucomisd _ s)) | .instr (.avx _ _ (.vcvttsd2si _ _ s)) => x64AvxRmMem s
  | .instr (.avx _ _ (.vcvtsi2sd _ _ _ s)) => x64RmMem s
  | .instr (.avx _ _ (.vpand _ _ s)) | .instr (.avx _ _ (.vpxor _ _ s))
  | .instr (.avx _ _ (.vpcmpeqd _ _ s)) | .instr (.avx _ _ (.vaddpd _ _ s))
  | .instr (.avx _ _ (.vsubpd _ _ s)) | .instr (.avx _ _ (.vmulpd _ _ s))
  | .instr (.avx _ _ (.vfmadd231pd _ _ s)) | .instr (.avx _ _ (.vunpcklpd _ _ s))
  | .instr (.avx _ _ (.vunpckhpd _ _ s)) => x64AvxRmMem s
  | .instr (.avx _ _ (.vbroadcastsd _ s)) | .instr (.avx _ _ (.vcvtps2pd _ s))
  | .instr (.avx _ _ (.vinsertf128 _ _ s _))
  | .instr (.avx _ _ (.vextractf128 s _ _))
  | .instr (.avx _ _ (.vpandq _ _ s)) | .instr (.avx _ _ (.vpxorq _ _ s))
  | .instr (.avx _ _ (.vinsertf64x4 _ _ s _))
  | .instr (.avx _ _ (.vextractf64x4 s _ _)) => x64AvxRmMem s
  | _ => false

/-- SysV x86-64 `LayoutOps` instantiation. -/
def x64LayoutOps : LayoutOps Directive CondCode where
  labelOf?
    | .label l => some l
    | _ => none
  mkLabel := .label
  jmpOf?
    | .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))) =>
      some l
    | _ => none
  mkJmp := x64MkJmp
  condOf?
    | .instr (.regular .W64 .W64 (.jcc cc l)) => some (cc, l)
    | _ => none
  mkCond := x64MkCond
  negCond := x64NegCond
  isNoFall
    | .instr (.regular _ _ .ret) => true
    | .instr (.regular _ _ (.jmp _)) => true
    | _ => false
  isCall
    | .instr (.regular _ _ (.call _)) => true
    | _ => false
  isColdCall
    | .instr (.regular .W64 .W64 (.call (.rel (.sub (.label sym) .after_current_instruction)))) =>
      BlockLayout.isColdCalleeName sym
    | _ => false
  hasMem := x64DirHasMem
  isRelocatable := x64DirRelocatable

/-- SysV x86-64 verified profile-free block-placement & branch-polarity layout pass. -/
def x64LayoutDirs (dirs : List Directive) : List Directive :=
  layoutDirs x64LayoutOps dirs

end LeanQbe.T.Amd64

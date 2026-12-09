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
  | .test d s | .and d s | .or d s | .xor d s =>
    x64RmPure d && x64OpdPure s
  | .movsx d s | .movzx d s => x64RmPure d && x64RmPure s
  | .push s => x64OpdPure s
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d
  | .div d | .idiv d | .cmovcc _ _ d | .adcx _ d | .adox _ d | .mulx _ _ d
  | .lzcnt _ d | .tzcnt _ d | .popcnt _ d | .shlx _ d _ | .shrx _ d _ | .sarx _ d _ =>
    x64RmPure d
  | .movs _ | .stos _ | .bswap _ | .cld | .std | .nop _ | .nopalign _ _ => true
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
  | .movups d s | .vmovups d s | .movaps d s | .subps d s | .addps d s
  | .movdqu d s | .movdqa d s | .paddd d s | .pshufb d s | .vmovdqu d s
  | .sha256rnds2 d s | .sha256msg1 d s | .sha256msg2 d s
  | .vmovdqu32 d s | .vmovdqa32 d s =>
    x64AvxRmPure d && x64AvxRmPure s
  | .pshufd d s imm | .palignr d s imm | .pblendw d s imm
  | .vprord d s imm | .vpsrld d s imm =>
    x64AvxRmPure d && x64AvxRmPure s && x64ConstPure imm
  | .vmovIn _ _ s => x64RmPure s
  | .vmovOut _ d _ => x64RmPure d
  | .vmovq _ _ | .vzeroupper => true
  | .vpaddd d s1 s2 => x64AvxRmPure d && x64AvxRmPure s1 && x64AvxRmPure s2
  | .vpternlogd d s2 s3 imm =>
    x64AvxRmPure d && x64AvxRmPure s2 && x64AvxRmPure s3 && x64ConstPure imm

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

/-- Pure kernel-reducible prefix check on `List Char` (delegates to `stripPrefixChars`). -/
def charsHasPrefix (hay needle : List Char) : Bool :=
  (stripPrefixChars needle hay).isSome

/-- Pure kernel-reducible substring check on `List Char`. -/
def charsHasSubstr : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: t, needle => if charsHasPrefix (h :: t) needle then true else charsHasSubstr t needle

/-- Heuristic cold-callee recognizer (`oom`, `abort`, `fatal`, `error`, `panic`, `die`,
`_slow`, `deactivate_variable`, `tiers_init`, `rescale_scores`, `overflow`). -/
def isColdCalleeName (sym : Sym) : Bool :=
  let cs := sym.toList
  sym == "die" ||
  charsHasSubstr cs ['o', 'o', 'm'] ||
  charsHasSubstr cs ['a', 'b', 'o', 'r', 't'] ||
  charsHasSubstr cs ['f', 'a', 't', 'a', 'l'] ||
  charsHasSubstr cs ['e', 'r', 'r', 'o', 'r'] ||
  charsHasSubstr cs ['p', 'a', 'n', 'i', 'c'] ||
  charsHasSubstr cs ['_', 'd', 'i', 'e'] ||
  charsHasSubstr cs ['_', 's', 'l', 'o', 'w'] ||
  charsHasSubstr cs ['d', 'e', 'a', 'c', 't', 'i', 'v', 'a', 't', 'e', '_',
    'v', 'a', 'r', 'i', 'a', 'b', 'l', 'e'] ||
  charsHasSubstr cs ['t', 'i', 'e', 'r', 's', '_', 'i', 'n', 'i', 't'] ||
  charsHasSubstr cs ['r', 'e', 's', 'c', 'a', 'l', 'e', '_', 's', 'c', 'o', 'r', 'e', 's'] ||
  charsHasSubstr cs ['o', 'v', 'e', 'r', 'f', 'l', 'o', 'w']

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
  | .instr (.avx _ _ (.vmovdqu32 d s)) | .instr (.avx _ _ (.vmovdqa32 d s)) =>
    x64AvxRmMem d || x64AvxRmMem s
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
      isColdCalleeName sym
    | _ => false
  hasMem := x64DirHasMem
  isRelocatable := x64DirRelocatable

/-- SysV x86-64 verified profile-free block-placement & branch-polarity layout pass. -/
def x64LayoutDirs (dirs : List Directive) : List Directive :=
  layoutDirs x64LayoutOps dirs

end LeanQbe.T.Amd64

import Kraken.AArch64.Parser

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536

open Lean Elab Term Kraken.AArch64.Parser

namespace P384AArch64.Asm

def fullProg : Program := include_aarch64 "P384AArch64/asm/p384-armv8-asm-linux.s"

private unsafe def evalFullProgImpl : MetaM Program :=
  Lean.Meta.evalExpr Program (mkConst ``Program) (mkConst ``fullProg)

@[implemented_by evalFullProgImpl]
private opaque evalFullProg : MetaM Program

elab "p384_slice" start:num len:num : term => do
  let prog ← evalFullProg
  return toExpr ((prog.drop start.getNat).take len.getNat)

end P384AArch64.Asm

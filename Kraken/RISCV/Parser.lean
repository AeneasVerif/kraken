module

public import Kraken.RISCV.Parser.Syntax
public meta import Kraken.RISCV.Parser.Syntax
public import Kraken.RISCV.Parser.Elab
public meta import Kraken.RISCV.Parser.Elab
public import Kraken.RISCV.Parser.Delab
public meta import Kraken.RISCV.Parser.Delab

/-!
RISC-V assembly parser and embedded Lean syntax (`⸨prog| ...⸩`, `⸨dir| ... ⸩`, `⸨instr| ... ⸩`,
`⸨mem| ... ⸩`, `⸨reg| ... ⸩`, `⸨const| ... ⸩`).

All term embeddings are declared as `scoped syntax` in `namespace Kraken.RISCV.Parser` so they do
not conflict with the `X64` or `AArch64` embeddings; use `open Kraken.RISCV.Parser` (or
`open scoped Kraken.RISCV.Parser`) to bring them into scope.

See `Kraken.RISCV.Parser.Syntax` for the grammar and `Kraken.RISCV.Parser.Elab` for elaboration,
pseudo-instruction expansion, immediate validation, and antiquotation rules.
-/

namespace Kraken.RISCV.Parser

open Lean Elab Term Kraken.Parser

/-- Inline unquoted RISC-V assembly directive elaborator (`⸨dir| ... ⸩`). -/
elab_rules : term
  | `(⸨dir| $d:riscv_directive⸩) => elabDirective d

/-- Inline unquoted RISC-V assembly block elaborator (`⸨prog| ...⸩`). -/
elab_rules : term
  | `(⸨prog| $p:riscv_prog⸩) => elabProgram p

/-- Standalone embeddings of the elements of a RISC-V program:
    * `⸨instr| ... ⸩ : Kraken.RISCV.Instr`
    * `⸨mem| ... ⸩ : Kraken.RISCV.MemExpr`
    * `⸨reg| ... ⸩ : Kraken.RISCV.Reg`
    * `⸨const| ... ⸩ : Kraken.RISCV.ConstExpr` -/
elab_rules : term <= expectedType?
  | `(⸨instr| $i:riscv_instr ⸩) => do ensureHasType expectedType? (← elabInstr i)
  | `(⸨mem| $m:riscv_mem ⸩)     => do ensureHasType expectedType? (← elabMem m)
  | `(⸨reg| $r:riscv_reg ⸩)     => do ensureHasType expectedType? (← elabReg r)
  | `(⸨const| $c:riscv_const ⸩) => do ensureHasType expectedType? (← elabConst c)

/-- Read a RISC-V assembly file, strip assembler directives (including `.ident` lines) and normalize
    tabs, parse via `runParserCategory`, and elaborate into a `Kraken.RISCV.Program`. -/
elab "include_riscv " path:str : term => do
  let content ← IO.FS.readFile path.getString
  withRef path <| elabRiscv (stripRiscvDirectives content)

/-- Function-call style `include_riscv("path")` alias. -/
elab "include_riscv(" path:str ")" : term => do
  let content ← IO.FS.readFile path.getString
  withRef path <| elabRiscv (stripRiscvDirectives content)

end Kraken.RISCV.Parser

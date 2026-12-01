module

public import LeanQbe.T.Amd64.CollatzAsmDemo
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Amd64.CollatzAsmDemo
public meta import Kraken.X64.PrintATT

/-!
# Trio #2 (Assembly-Level Trusted Interface): Compare-and-Contrast Runner (`CollatzAsmExec`)

Three trust boundaries for WP-guarded native execution of the exact same `collatz_check(n, fuel)`:
- **Trio #1 (Machine-Code-Level):** `CodeImage` bytes → `LeanQbe.Native`. Both the LeanQbe
  compiler AND verified assembler (`Amd64/Asm/*`) are **outside** the TCB; only the loader/CPU
  and non-unique byte-level observation axiom enter the TCB.
- **Trio #2 (THIS EXAMPLE — Assembly-Level):** `Kraken.X64` `Program` → untrusted AT&T printer
  + untrusted host assembler (`as`/`objcopy`) + `LeanQbe.Native`. **What leaves the proof
  burden:** ZERO verified assembler proofs (`0` `Amd64/Asm/*` imports). **What enters the TCB:**
  assembly printing (`Kraken.X64.toATT`) and the host assembler (`as`/`objcopy`), while LeanQbe's
  verified x86-64 compiler stays **outside** the TCB!
- **Trio #3 (QBE-IR-Level):** `LeanQbe.T.Module` → untrusted compiler + assembler + loader.
  Only the IR WP proof (`collatz_check_wp`, 0 ISA imports) is verified; compiler + assembler
  both enter the TCB.
- **Nondeterminism:** mints ONLY `AsmProgram.ObservedReturn ... 1#64` (one possible outcome,
  never uniqueness!), transferring `collatzPost` via `AsmProgram.post_of_observed h rfl obs rfl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.CollatzAsmExec

open LeanQbe.T.Amd64.CollatzAsmDemo

meta section
open Lean Elab Tactic Meta

private def std3Axioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Untrusted host assembler (IN TCB for Trio #2!): prints `prog.code` as AT&T x86-64 assembly
and assembles `.text` with host `as` + `objcopy -O binary -j .text` in a temporary directory. -/
private def assembleUntrusted (entry : String) (prog : AsmProgram) : IO ByteArray := do
  unless prog.code.head? == some (.label entry) do
    throw (IO.userError s!"assembleUntrusted: expected entry label `{entry}` at offset 0")
  let asmText := s!".text\n.globl {entry}\n" ++ Kraken.X64.toATT prog.code ++ "\n"
  IO.FS.withTempDir fun dir => do
    let sPath := dir / "prog.s"
    let oPath := dir / "prog.o"
    let binPath := dir / "prog.bin"
    IO.FS.writeFile sPath asmText
    let rAs ← IO.Process.output {
      cmd := "as", args := #["--64", "-o", oPath.toString, sPath.toString] }
    if rAs.exitCode != 0 then throw (IO.userError s!"as failed: {rAs.stderr}")
    let rObj ← IO.Process.output {
      cmd := "objcopy", args := #["-O", "binary", "-j", ".text", oPath.toString, binPath.toString] }
    if rObj.exitCode != 0 then throw (IO.userError s!"objcopy failed: {rObj.stderr}")
    IO.FS.readBinFile binPath

private def mkBv64Lit (n : Nat) : Lean.Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)

/-- WP-guarded assembly-level native-execution tactic (`native_collatz_asm`):
1. Checks `collatzAsm_spec : collatzAsmProg.Spec x64AsmSem "collatz_check" ⟨2⟩ collatzPost`
   and verifies it depends strictly on `std3` axioms before executing native code.
2. Emits & assembles `collatzAsmProg` via untrusted host `as`/`objcopy`, then runs natively via
   `LeanQbe.Native.Code.load` + `Code.run`.
3. On `rc = 1#64`, mints ONLY the non-unique assembly-level observation axiom
   `collatzAsmProg.ObservedReturn x64AsmSem "collatz_check" ⟨2⟩ [n, fuel] 1#64`.
4. Closes `collatzReachesOne fuel n` via `AsmProgram.post_of_observed collatzAsm_spec rfl obs`
   applied to `rfl`. -/
elab "native_collatz_asm" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let_expr collatzReachesOne fuelE nE := goal
    | throwError "native_collatz_asm: expected `collatzReachesOne fuel n`, got{indentExpr goal}"
  let some fuel ← getNatValue? (← whnf fuelE)
    | throwError "native_collatz_asm: `fuel` must be a concrete Nat literal"
  let some n ← getNatValue? (← whnf nE)
    | throwError "native_collatz_asm: `n` must be a concrete Nat literal"
  unless n < 2 ^ 64 && fuel < 2 ^ 64 do
    throwError "native_collatz_asm: inputs must fit in u64"
  -- 1. Check `h : collatzAsmProg.Spec x64AsmSem "collatz_check" ⟨2⟩ collatzPost` & `<= std3`.
  let hSpec := mkConst ``collatzAsm_spec
  let specTy ← inferType hSpec
  let expSpecTy ← mkAppM ``AsmProgram.Spec #[mkConst ``collatzAsmProg, mkConst ``x64AsmSem,
    mkStrLit "collatz_check", mkApp (mkConst ``SysVRegAbi.mk) (mkNatLit 2), mkConst ``collatzPost]
  unless ← isDefEq specTy expSpecTy do
    throwError "native_collatz_asm: `collatzAsm_spec` does not match expected assembly Spec"
  for ax in ← Lean.collectAxioms ``collatzAsm_spec do
    unless std3Axioms.contains ax do
      throwError s!"native_collatz_asm: WP proof uses non-std3 axiom `{ax}`"
  -- 2. Untrusted print + host assemble (`as`/`objcopy`) + native execution (`LeanQbe.Native`).
  let bytes ← liftM (m := IO) (assembleUntrusted "collatz_check" collatzAsmProg)
  let code ← liftM (m := IO) (LeanQbe.Native.Code.load .x86_64 bytes)
  let res ← liftM (m := IO) (code.run 0 #[] #[.imm n.toUInt64, .imm fuel.toUInt64])
  unless res.rc == 1 do
    throwError s!"native_collatz_asm: collatz_check({n}, {fuel}) returned {res.rc} (expected 1)"
  -- 3. Mint ONLY the non-unique assembly-level observation axiom.
  let insE ← mkListLit (mkApp (mkConst ``BitVec) (mkNatLit 64)) [mkBv64Lit n, mkBv64Lit fuel]
  let obsTy ← mkAppM ``AsmProgram.ObservedReturn #[mkConst ``collatzAsmProg, mkConst ``x64AsmSem,
    mkStrLit "collatz_check", mkApp (mkConst ``SysVRegAbi.mk) (mkNatLit 2), insE, mkBv64Lit 1]
  let obsNm ← mkAuxDeclName (Name.mkSimple s!"collatzAsm_obs_{n}_{fuel}")
  Lean.addDecl (.axiomDecl { name := obsNm, levelParams := [], type := obsTy, isUnsafe := false })
  -- 4. Derive `collatzReachesOne fuel n` in the kernel via `post_of_observed h rfl obs rfl`.
  let hdom ← mkEqRefl (← mkAppM ``List.length #[insE])
  let pf ← mkAppM ``AsmProgram.post_of_observed #[hSpec, hdom, mkConst obsNm]
  let pf ← mkAppM' pf #[← mkEqRefl (mkBv64Lit 1)]
  closeMainGoal `native_collatz_asm pf

end

public theorem collatz_27 : collatzReachesOne 200 27 := by native_collatz_asm
public theorem collatz_837799 : collatzReachesOne 1000 837799 := by native_collatz_asm

#print axioms collatz_27
#print axioms collatz_837799

/-- error: native_collatz_asm: collatz_check(27, 50) returned 0 (expected 1) -/
#guard_msgs in
theorem collatz_27_insufficient_fuel : collatzReachesOne 50 27 := by native_collatz_asm

end LeanQbe.T.Amd64.CollatzAsmExec

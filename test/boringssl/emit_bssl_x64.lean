/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.MainCertGen
import LeanQbe.T.MainGen
import LeanQbe.T.Spill
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.EmitElf
import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.Examples.BoringSsl.Src.Full

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Asm LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BoringSsl.Src.Full

def main (args : List String) : IO Unit := do
  let outPath := args.headD "bssl_qbe_x64.o"
  let mod := bsslTls13FullMod
  let roSyms := mod.roNames
  let ctx := CompileCtx.roInd [] roSyms (mod.fns.map Fn.name)
  let hints := mod.fns.map fun f => Spill.hints x64Isa f []
  let extIn : List (SigEntry × Nat) := []
  match compileModuleGenDirectAux ctx x64Isa x64Isa.frame.raBytes extIn [] 0 mod.fns hints with
  | .error e =>
      throw <| IO.userError s!"compileModuleGenDirectAux failed: {e}"
  | .ok (code, _bounds) =>
      let exports := mod.fns.map Fn.name
      match Amd64.AsmV2.lowerDirectives exports code false false with
      | .error e =>
          throw <| IO.userError s!"lowerDirectives failed: {e}"
      | .ok lm =>
          let r? := rodataDefsToElf64Input mod.rodata .x86_64
            lm.bytes lm.labels lm.relocs [] 16 none
          match r? with
          | .error e =>
              throw <| IO.userError s!"rodataDefsToElf64Input failed: {e}"
          | .ok inp =>
              match serializeElf64 inp with
              | .error e =>
                  throw <| IO.userError s!"serializeElf64 failed: {e}"
              | .ok bytes =>
                  IO.FS.writeBinFile outPath bytes
                  IO.println s!"wrote {bytes.size} bytes to {outPath}"

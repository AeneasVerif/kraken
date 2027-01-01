/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.EmitElf
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Amd64.Examples.NativeCecFd
import LeanQbe.T.Amd64.AriscaCert
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbeTest.T.Lk4fSingleFileCommon
import LeanQbeTest.T.Lk4fSingleFileX64Emit
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.EmitElf
meta import LeanQbe.T.AsmV2.ImageCheckElabCore
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd
meta import LeanQbe.T.Amd64.AriscaCert
meta import LeanQbe.T.Amd64.LratBytes
meta import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64TcPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Live x86-64 Silicon ELF64 Verification for the `1,514`-Fn 6-Binary `SingleFile` Image
(`Lk4fSingleFileMultiBinX64Test`)

Strictly X64-isolated leaf test (`checkEnvNoArm`, `0` `public import`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`):
1. Emits ONE single unified `1,514`-fn x86-64 ELF64 `ET_REL` object (`lk_sf_multibin_x64.o`) into
   `/tmp` (cleaned up in `finally`, never committed!) containing:
   - `SingleFile` (`899` fns, `0` re-lowering) +
   - `lkSfNativeBinMod` (`16` fns, `indBudget := 4096 B`) +
   - ALL `6` verified deduplicated native binaries (`599` unique solver fns: `bv_solve_bytes_buf`,
     `cec_check_bytes`, `cec_fd_check_bytes`, `arisca_check_bytes`, `lrat_check_bytes`,
     `order_check_unsat_bytes`) +
   - `.rodata` trigger strings (`6` symbols) + `.data.rel.ro` (`lk_sf_native_bin_table`, `240` B)
     + `.rela.data.rel.ro` (`12` `R_X86_64_64` relocations: `6` `.roPtr` + `6` `.fnPtr`) +
     NX `.note.GNU-stack`.
2. Inspects `readelf -h -S -rW` and `nm`: confirms `1,514` defined `T` symbols, `0` undefined `U`
   symbols, exact `12` `R_X86_64_64` relocations in `.rela.data.rel.ro`, and NX `.note.GNU-stack`.
3. Links a strict C11 harness (`-std=c11 -O2 -Wall -Wextra -Werror`, confirming `NEEDED` is ONLY
   `[libc.so.6]` with `0` `TEXTREL`, `0` `libleanshared.so`) and executes LIVE on x86-64 silicon:
   - Verifies all `6` relocated `.data.rel.ro` entries in `lk_sf_native_bin_table[0..5]`.
   - Runs end-to-end `lk_sf_decode_file` + `lk_sf_check_file_native` with `AccelHooks` wired to
     `lk_sf_native_bin_cb` + `.data.rel.ro` `lk_sf_native_bin_table` across ALL `6` binaries
     (Kissat UNSAT & XorSelf UNSAT, CEC equiv, CEC-FD comb & seq equiv, ARiSCA 2x2 mul, LRAT RUP
     & RAT accept, Order negative-cycle UNSAT), asserting **`rc = 0`, `hits = 1`, `leaked = 0`**!
   - Runs adversarial rejections through `lk_sf_native_bin_cb` (`bad_hdr`, `sorryAx`,
     `sat_forged`, `cec_cex_forged`, `lrat_reject_forged`, `order_sat_forged`, `unpinned_env`),
     asserting **`rc != 0`, `leaked = 0`**!
   - Runs `SingleFile/KissatWitness.lean`'s concrete streams (`bs_kissat_prelude`, `bs_kissat_cic`,
     `bs_cec_cic`, `bs_arisca_cic`, `bs_kissat`, `bs_cec`, `bs_arisca`, `bs_kissat_bad_hdr`,
     `bs_kissat_sorry`, `bs_kissat_sat_forged`, `bs_kissat_unpinned`, and `mv_kissat` pin check)
     directly through `lk_sf_check_arena_native` on the SAME single `.o`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileMultiBinX64Test

open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Amd64.AriscaCert
open LeanQbe.T.Amd64.LratBytes
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64TcPlan
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileX64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileMultiBinX64Test"

/-! ## 1. Certified `1,514`-Fn Code Extraction (`0` Re-Lowering) -/

private def lkSfNbX64CtxT : CompileCtx := CompileCtx.roInd [] [] [] 4096

private def lkSfNbX64BoundOfT (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 1536
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 7168
  else 7424

private def lkSfNbX64Ext0T : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfNativeBinExterns lkSfNbX64BoundOfT)

private def lkSfNbX64CodeT : List Kraken.X64.Directive :=
  by_elab
    let hs := lkSfNativeBin_fns.map fun f => Spill.hints lkSfAdX64Isa f []
    match compileModuleGenDirectAux lkSfNbX64CtxT lkSfAdX64Isa lkSfAdX64Isa.frame.raBytes
        lkSfNbX64Ext0T [] 0 lkSfNativeBin_fns hs with
    | .ok (code, _) => return Lean.toExpr code
    | .error e => throwError "lkSfNbX64CodeT failed: {e}"

private noncomputable def arDedupChunksT :
    List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  ariscaX64Cert.chunks.take 3 ++ ariscaX64Cert.chunks.drop 4

private noncomputable def arT0 : Kraken.X64.Program := chunksCode (arDedupChunksT.take 8)
private noncomputable def arT1 : Kraken.X64.Program := chunksCode ((arDedupChunksT.drop 8).take 8)
private noncomputable def arT2 : Kraken.X64.Program := chunksCode ((arDedupChunksT.drop 16).take 8)
private noncomputable def arT3 : Kraken.X64.Program := chunksCode ((arDedupChunksT.drop 24).take 8)
private noncomputable def arT4 : Kraken.X64.Program := chunksCode ((arDedupChunksT.drop 32).take 8)
private noncomputable def arT5 : Kraken.X64.Program := chunksCode (arDedupChunksT.drop 40)
private noncomputable def lratT : Kraken.X64.Program := lratCert.code
private noncomputable def orderT : Kraken.X64.Program := NativeGrindLinarith.orderCert.code

private meta def mkShardExprT (nm : Lean.Name) : Lean.MetaM Lean.Expr := do
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let consC := Lean.mkApp (Lean.mkConst ``List.cons [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let ds ← LeanQbe.T.AsmV2.ImageCheckElabCore.exprListOf "mbt" "shard" (Lean.mkConst nm)
  let mut parts : Array Lean.Expr := #[]
  let mut i := 0
  while i < ds.size do
    let hi := min ds.size (i + 16)
    let mut seg := nilE
    for j in [0 : hi - i] do
      seg := Lean.mkApp2 consC ds[hi - 1 - j]! seg
    parts := parts.push seg
    i := hi
  let rec merge (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => nilE
    | fuel' + 1 =>
      if hi ≤ lo then nilE
      else if lo + 1 < hi then
        let mid := (lo + hi) / 2
        Lean.mkApp2 appC (merge fuel' lo mid) (merge fuel' mid hi)
      else parts[lo]!
  return merge (parts.size + 1) 0 parts.size

run_cmd do
  let ns ← Lean.getCurrNamespace
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let nms : Array Lean.Name :=
    #[ ``NativeCec.ds0, ``NativeCec.ds1, ``NativeCec.ds2, ``NativeCec.ds3, ``NativeCec.ds4
     , ``NativeCec.ds5, ``NativeCec.ds6, ``NativeCec.ds7, ``NativeCec.ds8, ``NativeCec.ds9
     , ``NativeCec.ds10, ``NativeCec.ds11, ``NativeCec.ds12, ``NativeCec.ds13, ``NativeCec.ds14
     , ``NativeCec.ds15, ``NativeCec.ds16, ``NativeCec.ds17, ``NativeCec.ds18, ``NativeCec.ds19
     , ``NativeCec.ds20, ``NativeCec.ds21, ``NativeCec.ds22, ``NativeCec.ds23, ``NativeCec.ds24
     , ``NativeCec.ds25, ``NativeCec.ds26, ``NativeCec.ds27, ``NativeCec.ds28, ``NativeCec.ds29
     , ``NativeCec.ds30, ``NativeCec.ds31, ``NativeCec.ds32, ``NativeCec.ds33, ``NativeCec.ds34
     , ``NativeCec.ds35, ``NativeCec.ds36, ``NativeCec.ds37, ``NativeCec.ds38, ``NativeCec.ds39
     , ``NativeCec.ds40, ``NativeCec.ds41, ``NativeCec.ds42, ``NativeCec.ds43, ``NativeCec.ds44
     , ``NativeCec.ds45, ``NativeCec.ds46, ``NativeCec.ds47, ``NativeCec.ds48, ``NativeCec.ds49
     , ``NativeCec.ds50, ``NativeCec.ds51
     , ``NativeBvSolve.ds52, ``NativeBvSolve.ds53
     , ``NativeCec.ds52, ``NativeCec.ds53
     , ``NativeCecFd.ds54, ``NativeCecFd.ds55
     , ``arT0, ``arT1, ``arT2, ``arT3, ``arT4, ``arT5
     , ``lratT, ``orderT ]
  let mut sConsts : Array Lean.Expr := #[]
  for idx in [:nms.size] do
    let val ← Lean.Elab.Command.liftTermElabM (mkShardExprT nms[idx]!)
    let declNm ← Lean.Elab.Command.liftCoreM do
      let pnm := Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"mbtS{idx}")
      Lean.addAndCompile (Lean.Declaration.defnDecl {
        name := pnm, levelParams := [], type := listDirTy, value := val,
        hints := .abbrev, safety := .safe })
      pure pnm
    sConsts := sConsts.push (Lean.mkConst declNm)
  let rec mergeC (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => nilE
    | fuel' + 1 =>
      if hi ≤ lo then nilE
      else if lo + 1 < hi then
        let mid := (lo + hi) / 2
        Lean.mkApp2 appC (mergeC fuel' lo mid) (mergeC fuel' mid hi)
      else sConsts[lo]!
  let allVal := mergeC (sConsts.size + 1) 0 sConsts.size
  Lean.Elab.Command.liftCoreM do
    let pnm := Lean.mkPrivateName (← Lean.getEnv) (ns ++ `mbtSolverAllCode)
    Lean.addAndCompile (Lean.Declaration.defnDecl {
      name := pnm, levelParams := [], type := listDirTy, value := allVal,
      hints := .abbrev, safety := .safe })

private def all1514GlobalNames : List String :=
  lkSfRtLive_fns.map Fn.name ++
  lkSfAccHook_fns.map Fn.name ++
  lkSfTcEngine_fns.map Fn.name ++
  lkSfIndLayer_fns.map Fn.name ++
  lkSfAdLayer_fns.map Fn.name ++
  lkSfNativeBin_fns.map Fn.name ++
  KEmitData.fns.map Fn.name ++
  ["bv_solve_bytes_buf"] ++
  cecCoreModule.fns.map Fn.name ++
  cecFrontDoorPairModule.fns.map Fn.name ++
  cecFdWrapMod.fns.map Fn.name ++
  (ariscaModule.fns.filter (fun f => f.name != "u64_mul128")).map Fn.name ++
  lratBytesModule.fns.map Fn.name ++
  ordC0_module.fns.map Fn.name

/-! ## 2. Live x86-64 Silicon C11 Harness & ELF64 `.data.rel.ro` Execution -/

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "cc"
  | none => pure "cc"

private def cBytesInit (nm : String) (bs : List UInt8) : String :=
  let elems := String.intercalate "," (bs.map fun b => toString b.toNat)
  s!"static const uint8_t {nm}[{bs.length}] = \{{elems}};\n"

private def mkMultiBinSiliconArraysC : String :=
  let nb4Kissat := mkNb4LksfStream "bv_solve_bytes_buf" "kissat_unsat_ok"
    kissatUnsatProgBytes kissatFuelBytes kissatWorkCap 0 20
  let nb4KissatPins := mkNb4TrustedPinsBlob "bv_solve_bytes_buf"
    kissatUnsatProgBytes kissatFuelBytes kissatWorkCap
  let nb4XorSelf := mkNb4LksfStream "bv_solve_bytes_buf" "kissat_xorself_ok"
    kissatXorSelfProgBytes kissatFuelBytes kissatWorkCap 0 20
  let nb4XorPins := mkNb4TrustedPinsBlob "bv_solve_bytes_buf"
    kissatXorSelfProgBytes kissatFuelBytes kissatWorkCap
  let nb4Cec := mkNb4LksfStream "cec_check_bytes" "cec_equiv_ok"
    cecMiterBytes cecHintsBytes cecWorkCap 0 20
  let nb4CecPins := mkNb4TrustedPinsBlob "cec_check_bytes"
    cecMiterBytes cecHintsBytes cecWorkCap
  let nb4CecFdComb := mkNb4LksfStream "cec_fd_check_bytes" "cec_fd_comb_ok"
    cecFdCombPackBytes [] 16384 0 20
  let nb4CecFdCombPins := mkNb4TrustedPinsBlob "cec_fd_check_bytes"
    cecFdCombPackBytes [] 16384
  let nb4CecFdSeq := mkNb4LksfStream "cec_fd_check_bytes" "cec_fd_seq_ok"
    cecFdSeqPackBytes [] 16384 0 20
  let nb4CecFdSeqPins := mkNb4TrustedPinsBlob "cec_fd_check_bytes"
    cecFdSeqPackBytes [] 16384
  let nb4Arisca := mkNb4LksfStream "arisca_check_bytes" "arisca_mul2_ok"
    ariscaAigBytes ariscaPolyBytes ariscaWorkCap 0 20
  let nb4AriscaPins := mkNb4TrustedPinsBlob "arisca_check_bytes"
    ariscaAigBytes ariscaPolyBytes ariscaWorkCap
  let nb4LratRup := mkNb4LksfStream "lrat_check_bytes" "lrat_rup_ok"
    nvDimacsBytes nvLratAcceptBytes 512 0 1
  let nb4LratRupPins := mkNb4TrustedPinsBlob "lrat_check_bytes"
    nvDimacsBytes nvLratAcceptBytes 512
  let nb4LratRat := mkNb4LksfStream "lrat_check_bytes" "lrat_rat_ok"
    nvRatDimacsBytes nvRatAcceptBytes 1024 0 1
  let nb4LratRatPins := mkNb4TrustedPinsBlob "lrat_check_bytes"
    nvRatDimacsBytes nvRatAcceptBytes 1024
  let nb4Order := mkNb4LksfStream "order_check_unsat_bytes" "order_negcyc_ok"
    orderNegCycleBytes [] 64 0 1
  let nb4OrderPins := mkNb4TrustedPinsBlob "order_check_unsat_bytes"
    orderNegCycleBytes [] 64
  -- Adversarial 4-arg `.data.rel.ro` streams:
  let nb4BadHdr := [0xEF, 0xBE, 0xAD, 0xDE] ++ nb4Kissat.drop 4
  let nb4Sorry := mkNb4SorryStream "bv_solve_bytes_buf" "kissat_sorry_bad"
    kissatUnsatProgBytes kissatFuelBytes kissatWorkCap 20
  let nb4SatForged := mkNb4LksfStream "bv_solve_bytes_buf" "kissat_sat_forged"
    kissatSatProgBytes kissatFuelBytes kissatWorkCap 0 20
  let nb4SatPins := mkNb4TrustedPinsBlob "bv_solve_bytes_buf"
    kissatSatProgBytes kissatFuelBytes kissatWorkCap
  let nb4CecForged := mkNb4LksfStream "cec_check_bytes" "cec_cex_forged"
    cecBadMiterBytes cecBadHintsBytes cecWorkCap 0 20
  let nb4CecForgedPins := mkNb4TrustedPinsBlob "cec_check_bytes"
    cecBadMiterBytes cecBadHintsBytes cecWorkCap
  let nb4LratForged := mkNb4LksfStream "lrat_check_bytes" "lrat_rej_forged"
    nvDimacsBytes nvLratRejectBytes 512 0 1
  let nb4LratForgedPins := mkNb4TrustedPinsBlob "lrat_check_bytes"
    nvDimacsBytes nvLratRejectBytes 512
  let nb4OrderForged := mkNb4LksfStream "order_check_unsat_bytes" "order_sat_forged"
    orderSatBytes [] 64 0 1
  let nb4OrderForgedPins := mkNb4TrustedPinsBlob "order_check_unsat_bytes"
    orderSatBytes [] 64
  cBytesInit "g_nb4_kissat" nb4Kissat ++
  cBytesInit "g_nb4_kissat_pins" nb4KissatPins ++
  cBytesInit "g_nb4_xorself" nb4XorSelf ++
  cBytesInit "g_nb4_xorself_pins" nb4XorPins ++
  cBytesInit "g_nb4_cec" nb4Cec ++
  cBytesInit "g_nb4_cec_pins" nb4CecPins ++
  cBytesInit "g_nb4_cecfd_comb" nb4CecFdComb ++
  cBytesInit "g_nb4_cecfd_comb_pins" nb4CecFdCombPins ++
  cBytesInit "g_nb4_cecfd_seq" nb4CecFdSeq ++
  cBytesInit "g_nb4_cecfd_seq_pins" nb4CecFdSeqPins ++
  cBytesInit "g_nb4_arisca" nb4Arisca ++
  cBytesInit "g_nb4_arisca_pins" nb4AriscaPins ++
  cBytesInit "g_nb4_lrat_rup" nb4LratRup ++
  cBytesInit "g_nb4_lrat_rup_pins" nb4LratRupPins ++
  cBytesInit "g_nb4_lrat_rat" nb4LratRat ++
  cBytesInit "g_nb4_lrat_rat_pins" nb4LratRatPins ++
  cBytesInit "g_nb4_order" nb4Order ++
  cBytesInit "g_nb4_order_pins" nb4OrderPins ++
  cBytesInit "g_nb4_bad_hdr" nb4BadHdr ++
  cBytesInit "g_nb4_sorry" nb4Sorry ++
  cBytesInit "g_nb4_sat_forged" nb4SatForged ++
  cBytesInit "g_nb4_sat_pins" nb4SatPins ++
  cBytesInit "g_nb4_cec_forged" nb4CecForged ++
  cBytesInit "g_nb4_cec_forged_pins" nb4CecForgedPins ++
  cBytesInit "g_nb4_lrat_forged" nb4LratForged ++
  cBytesInit "g_nb4_lrat_forged_pins" nb4LratForgedPins ++
  cBytesInit "g_nb4_order_forged" nb4OrderForged ++
  cBytesInit "g_nb4_order_forged_pins" nb4OrderForgedPins ++
  cBytesInit "g_bs_kissat" bs_kissat ++
  cBytesInit "g_bs_kissat_prelude" bs_kissat_prelude ++
  cBytesInit "g_bs_kissat_cic" bs_kissat_cic ++
  cBytesInit "g_bs_cec" bs_cec ++
  cBytesInit "g_bs_cec_cic" bs_cec_cic ++
  cBytesInit "g_bs_arisca" bs_arisca ++
  cBytesInit "g_bs_arisca_cic" bs_arisca_cic ++
  cBytesInit "g_bs_kissat_bad_hdr" bs_kissat_bad_hdr ++
  cBytesInit "g_bs_kissat_sorry" bs_kissat_sorry ++
  cBytesInit "g_bs_kissat_sat_forged" bs_kissat_sat_forged ++
  cBytesInit "g_bs_kissat_unpinned" bs_kissat_unpinned ++
  cBytesInit "g_mv_kissat" mv_kissat

private def mkMultiBinSiliconHarnessC : String :=
  "#define _GNU_SOURCE\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include <stddef.h>\n#include <time.h>\n\n" ++
  "typedef uint64_t (*LkSfNativeBinFn)(uint64_t, uint64_t, uint64_t,\n" ++
  "                                    uint64_t, uint64_t, uint64_t);\n" ++
  "typedef struct {\n" ++
  "  uint8_t *trigger_name_ptr; uint64_t trigger_name_len;\n" ++
  "  LkSfNativeBinFn fn_ptr; uint64_t max_work_cap; uint64_t out_len;\n" ++
  "} LkSfNativeBinEntry;\n" ++
  "typedef struct {\n" ++
  "  uint64_t entry_idx, b0_nat, b1_nat, b0_len, b1_len, work_cap, proof_expr;\n" ++
  "} LkSfNativeBinTrig;\n" ++
  "typedef struct {\n" ++
  "  void *tc_st; void *pins; uint64_t num_pins;\n" ++
  "  LkSfNativeBinEntry *table; uint64_t num_entries;\n" ++
  "  LkSfNativeBinTrig *trig_buf; uint64_t *sing_heads;\n" ++
  "  uint64_t sized_to_ba_head, zero_ba_head, uint64_of_nat_head;\n" ++
  "  uint64_t max_rec_depth, fuel, _reserved;\n" ++
  "} LkSfNativeBinCtx;\n" ++
  "typedef struct {\n" ++
  "  uint64_t rsl_wp_name, eval_wp_name, res_ok_head, prod_mk_head;\n" ++
  "  uint64_t cs_within_head, cs_head; void *pins; uint64_t num_pins;\n" ++
  "  uint32_t enabled, _pad;\n" ++
  "} LkSfModeVSpec;\n" ++
  "typedef struct {\n" ++
  "  void *accel_cb; void *cb_ctx; uint32_t in_accel_hook, wp_mode_enabled;\n" ++
  "  uint64_t hits, misses, rejected;\n" ++
  "} AccelHooks;\n" ++
  "extern LkSfNativeBinEntry lk_sf_native_bin_table[6];\n" ++
  "extern uint64_t bv_solve_bytes_buf(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "extern uint64_t cec_check_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "extern uint64_t cec_fd_check_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "extern uint64_t arisca_check_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "extern uint64_t lrat_check_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "extern uint64_t order_check_unsat_bytes(\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "extern void lk_rt_init(void *rt);\n" ++
  "extern void lk_rt_destroy(void *rt);\n" ++
  "extern uint64_t lk_rt_add_region(void *rt, uint64_t base, uint64_t len);\n" ++
  "extern uint32_t lk_tc_state_init(void *st, void *rt, void *pool, void *env);\n" ++
  "extern void lk_tc_state_destroy(void *st);\n" ++
  "extern void lk_env_init(void *env, uint32_t trust);\n" ++
  "extern void lk_env_destroy(void *rt, void *env);\n" ++
  "extern uint32_t lk_sf_decode_file(void *rt, const uint8_t *p, uint64_t n,\n" ++
  "    uint64_t **od, uint64_t *on);\n" ++
  "extern uint32_t lk_sf_decode_mode_v_blob(void *rt, const uint8_t *p, LkSfModeVSpec *mv);\n" ++
  "extern void lk_sf_free_obj_array(void *rt, uint64_t *arr, uint64_t n);\n" ++
  "extern void lk_sf_free_mode_v_spec(void *rt, LkSfModeVSpec *mv);\n" ++
  "extern uint32_t lk_sf_check_decls(void *rt, void *pool, void *env,\n" ++
  "    uint64_t *d, uint64_t n);\n" ++
  "extern uint32_t lk_sf_verify_env_pinned(void *rt, void *env, void *pins, uint64_t n);\n" ++
  "extern void lk_cpp0_accel_hooks_init(AccelHooks *h, void *cb, void *ctx, uint32_t wp);\n" ++
  "extern uint64_t lk_sf_native_bin_cb(void *rt, void *wctx, uint64_t e, void *cb_ctx);\n" ++
  "extern uint64_t lk_sf_check_file_native(uint64_t rt, uint64_t pool,\n" ++
  "    uint64_t decls, uint64_t n, uint64_t hooks);\n" ++
  "extern uint64_t lk_sf_check_arena_native(uint64_t slab, uint64_t slen,\n" ++
  "    uint64_t f, uint64_t fl, uint64_t mv, uint64_t oh);\n\n" ++
  mkMultiBinSiliconArraysC ++ "\n" ++
  "static _Alignas(64) uint8_t g_slab[2 * 1024 * 1024];\n" ++
  "static _Alignas(16) uint8_t g_tc_st[256];\n" ++
  "static _Alignas(16) uint8_t g_env[128];\n\n" ++
  "static void check_relro_table(void) {\n" ++
  "  static const char *exp_trigs[6] = {\n" ++
  "    \"LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf\",\n" ++
  "    \"LeanQbe.Native.evalNativeBinRc.cec_check_bytes\",\n" ++
  "    \"LeanQbe.Native.evalNativeBinRc.cec_fd_check_bytes\",\n" ++
  "    \"LeanQbe.Native.evalNativeBinRc.arisca_check_bytes\",\n" ++
  "    \"LeanQbe.Native.evalNativeBinRc.lrat_check_bytes\",\n" ++
  "    \"LeanQbe.Native.evalNativeBinRc.order_check_unsat_bytes\"\n" ++
  "  };\n" ++
  "  LkSfNativeBinFn exp_fns[6] = {\n" ++
  "    bv_solve_bytes_buf, cec_check_bytes, cec_fd_check_bytes,\n" ++
  "    arisca_check_bytes, lrat_check_bytes, order_check_unsat_bytes\n" ++
  "  };\n" ++
  "  for (int i = 0; i < 6; i++) {\n" ++
  "    LkSfNativeBinEntry *e = &lk_sf_native_bin_table[i];\n" ++
  "    size_t elen = strlen(exp_trigs[i]);\n" ++
  "    if (!e->trigger_name_ptr || e->trigger_name_len != elen ||\n" ++
  "        memcmp(e->trigger_name_ptr, exp_trigs[i], elen) != 0 ||\n" ++
  "        e->fn_ptr != exp_fns[i] || e->out_len != 0ULL) {\n" ++
  "      fprintf(stderr, \"FAIL relro table entry %d\\n\", i); exit(1);\n" ++
  "    }\n" ++
  "  }\n" ++
  "  printf(\"RELRO_TABLE_6_ENTRIES_OK\\n\");\n" ++
  "}\n\n" ++
  "static void run_nb4_case(const char *nm, const uint8_t *file, size_t flen,\n" ++
  "    const uint8_t *pins_blob, int expect_ok, uint64_t exp_min_hits, int exp_dec_rc) {\n" ++
  "  memset(g_slab, 0, sizeof(g_slab));\n" ++
  "  void *rt = (void *)g_slab;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, (uint64_t)(uintptr_t)(g_slab + 1600),\n" ++
  "        sizeof(g_slab) - 1600) == 0ULL) {\n" ++
  "    fprintf(stderr, \"%s: add_region failed\\n\", nm); exit(1);\n" ++
  "  }\n" ++
  "  uint64_t *decls = NULL; uint64_t n_decls = 0;\n" ++
  "  uint32_t drc = lk_sf_decode_file(rt, file, (uint64_t)flen, &decls, &n_decls);\n" ++
  "  if (exp_dec_rc != 0) {\n" ++
  "    uint64_t leaked = *(uint64_t *)(g_slab + 1576);\n" ++
  "    lk_rt_destroy(rt);\n" ++
  "    printf(\"SILICON_NB4 %s dec_rc=%u leaked=%llu\\n\",\n" ++
  "        nm, drc, (unsigned long long)leaked);\n" ++
  "    if ((int)drc != exp_dec_rc || leaked != 0ULL) {\n" ++
  "      fprintf(stderr, \"FAIL %s\\n\", nm); exit(1);\n" ++
  "    }\n" ++
  "    return;\n" ++
  "  }\n" ++
  "  if (drc != 0u) { fprintf(stderr, \"%s: decode failed drc=%u\\n\", nm, drc); exit(1); }\n" ++
  "  LkSfModeVSpec mv; memset(&mv, 0, sizeof(mv));\n" ++
  "  uint32_t mrc = lk_sf_decode_mode_v_blob(rt, pins_blob, &mv);\n" ++
  "  if (mrc != 0u) { fprintf(stderr, \"%s: mv decode failed mrc=%u\\n\", nm, mrc); exit(1); }\n" ++
  "  memset(g_tc_st, 0, sizeof(g_tc_st));\n" ++
  "  if (lk_tc_state_init(g_tc_st, rt, NULL, NULL) == 0u) {\n" ++
  "    fprintf(stderr, \"%s: tc_init fail\\n\", nm); exit(1);\n" ++
  "  }\n" ++
  "  LkSfNativeBinTrig trig; memset(&trig, 0, sizeof(trig));\n" ++
  "  uint64_t sing_heads[6] = {\n" ++
  "    mv.cs_head, mv.cs_head, mv.cs_head, mv.cs_head, mv.cs_head, mv.cs_head\n" ++
  "  };\n" ++
  "  LkSfNativeBinCtx nctx; memset(&nctx, 0, sizeof(nctx));\n" ++
  "  nctx.tc_st = g_tc_st; nctx.pins = mv.pins; nctx.num_pins = mv.num_pins;\n" ++
  "  nctx.table = lk_sf_native_bin_table; nctx.num_entries = 6ULL;\n" ++
  "  nctx.trig_buf = &trig; nctx.sing_heads = sing_heads;\n" ++
  "  nctx.sized_to_ba_head = mv.res_ok_head; nctx.zero_ba_head = mv.prod_mk_head;\n" ++
  "  nctx.uint64_of_nat_head = mv.cs_within_head;\n" ++
  "  AccelHooks hooks; memset(&hooks, 0, sizeof(hooks));\n" ++
  "  lk_cpp0_accel_hooks_init(&hooks, (void *)lk_sf_native_bin_cb, &nctx, 1u);\n" ++
  "  struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);\n" ++
  "  uint64_t rc = lk_sf_check_file_native((uint64_t)(uintptr_t)rt, 0ULL,\n" ++
  "      (uint64_t)(uintptr_t)decls, n_decls, (uint64_t)(uintptr_t)&hooks);\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &t1);\n" ++
  "  long long us = (long long)(t1.tv_sec - t0.tv_sec) * 1000000LL +\n" ++
  "                 (long long)(t1.tv_nsec - t0.tv_nsec) / 1000LL;\n" ++
  "  lk_tc_state_destroy(g_tc_st);\n" ++
  "  lk_sf_free_mode_v_spec(rt, &mv);\n" ++
  "  lk_sf_free_obj_array(rt, decls, n_decls);\n" ++
  "  uint64_t leaked = *(uint64_t *)(g_slab + 1576);\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  printf(\"SILICON_NB4 %s rc=%llu hits=%llu leaked=%llu time_us=%lld\\n\",\n" ++
  "      nm, (unsigned long long)rc, (unsigned long long)hooks.hits,\n" ++
  "      (unsigned long long)leaked, us);\n" ++
  "  if (leaked != 0ULL) {\n" ++
  "    fprintf(stderr, \"FAIL %s leaked=%llu\\n\", nm, (unsigned long long)leaked); exit(1);\n" ++
  "  }\n" ++
  "  if (expect_ok && (rc != 0ULL || hooks.hits < exp_min_hits)) {\n" ++
  "    fprintf(stderr, \"FAIL %s exp rc=0 hits>=%llu\\n\",\n" ++
  "        nm, (unsigned long long)exp_min_hits); exit(1);\n" ++
  "  }\n" ++
  "  if (!expect_ok && rc == 0ULL) {\n" ++
  "    fprintf(stderr, \"FAIL %s unexpectedly accepted\\n\", nm); exit(1);\n" ++
  "  }\n" ++
  "  if (!expect_ok && exp_min_hits > 0ULL && hooks.hits < exp_min_hits) {\n" ++
  "    fprintf(stderr, \"FAIL %s exp hits>=%llu\\n\",\n" ++
  "        nm, (unsigned long long)exp_min_hits); exit(1);\n" ++
  "  }\n" ++
  "}\n\n" ++
  "static void run_arena_case(const char *nm, const uint8_t *file, size_t flen,\n" ++
  "    int expect_ok, int exp_rc) {\n" ++
  "  memset(g_slab, 0, sizeof(g_slab));\n" ++
  "  uint64_t hits = 0;\n" ++
  "  uint64_t rc = lk_sf_check_arena_native((uint64_t)(uintptr_t)g_slab, sizeof(g_slab),\n" ++
  "      (uint64_t)(uintptr_t)file, (uint64_t)flen, 0ULL, (uint64_t)(uintptr_t)&hits);\n" ++
  "  printf(\"SILICON_ARENA %s rc=%llu hits=%llu\\n\",\n" ++
  "      nm, (unsigned long long)rc, (unsigned long long)hits);\n" ++
  "  if (expect_ok && rc != 0ULL) {\n" ++
  "    fprintf(stderr, \"FAIL arena %s rc=%llu\\n\", nm, (unsigned long long)rc); exit(1);\n" ++
  "  }\n" ++
  "  if (!expect_ok && rc == 0ULL) {\n" ++
  "    fprintf(stderr, \"FAIL arena %s unexpected rc=0\\n\", nm); exit(1);\n" ++
  "  }\n" ++
  "  if (exp_rc >= 0 && (int)rc != exp_rc) {\n" ++
  "    fprintf(stderr, \"FAIL arena %s exp rc=%d\\n\", nm, exp_rc); exit(1);\n" ++
  "  }\n" ++
  "}\n\n" ++
  "static void check_mv_kissat_pins(void) {\n" ++
  "  memset(g_slab, 0, sizeof(g_slab));\n" ++
  "  void *rt = (void *)g_slab;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  (void)lk_rt_add_region(rt, (uint64_t)(uintptr_t)(g_slab + 1600),\n" ++
  "      sizeof(g_slab) - 1600);\n" ++
  "  uint64_t *decls = NULL; uint64_t n_decls = 0;\n" ++
  "  if (lk_sf_decode_file(rt, g_bs_kissat_prelude, sizeof(g_bs_kissat_prelude),\n" ++
  "        &decls, &n_decls) != 0u) exit(1);\n" ++
  "  LkSfModeVSpec mv; memset(&mv, 0, sizeof(mv));\n" ++
  "  if (lk_sf_decode_mode_v_blob(rt, g_mv_kissat, &mv) != 0u ||\n" ++
  "        mv.num_pins != 12ULL) exit(1);\n" ++
  "  memset(g_env, 0, sizeof(g_env)); lk_env_init(g_env, 0u);\n" ++
  "  if (lk_sf_verify_env_pinned(rt, g_env, mv.pins, mv.num_pins) != 0u) exit(1);\n" ++
  "  if (lk_sf_check_decls(rt, NULL, g_env, decls, n_decls) != 0u) exit(1);\n" ++
  "  uint32_t ok = lk_sf_verify_env_pinned(rt, g_env, mv.pins, mv.num_pins);\n" ++
  "  lk_env_destroy(rt, g_env);\n" ++
  "  lk_sf_free_mode_v_spec(rt, &mv);\n" ++
  "  lk_sf_free_obj_array(rt, decls, n_decls);\n" ++
  "  uint64_t leaked = *(uint64_t *)(g_slab + 1576);\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  printf(\"SILICON_MV_KISSAT_PINS ok=%u leaked=%llu\\n\", ok, (unsigned long long)leaked);\n" ++
  "  if (ok != 1u || leaked != 0ULL) exit(1);\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  check_relro_table();\n" ++
  "  /* Stage B: All 6 binaries dispatched via lk_sf_native_bin_cb + .data.rel.ro table */\n" ++
  "  run_nb4_case(\"kissat_unsat\", g_nb4_kissat, sizeof(g_nb4_kissat),\n" ++
  "      g_nb4_kissat_pins, 1, 1ULL, 0);\n" ++
  "  run_nb4_case(\"kissat_xorself8\", g_nb4_xorself, sizeof(g_nb4_xorself),\n" ++
  "      g_nb4_xorself_pins, 1, 1ULL, 0);\n" ++
  "  run_nb4_case(\"cec_equiv\", g_nb4_cec, sizeof(g_nb4_cec),\n" ++
  "      g_nb4_cec_pins, 1, 1ULL, 0);\n" ++
  "  run_nb4_case(\"cec_fd_comb\", g_nb4_cecfd_comb, sizeof(g_nb4_cecfd_comb),\n" ++
  "      g_nb4_cecfd_comb_pins, 1, 1ULL, 0);\n" ++
  "  run_nb4_case(\"cec_fd_seq\", g_nb4_cecfd_seq, sizeof(g_nb4_cecfd_seq),\n" ++
  "      g_nb4_cecfd_seq_pins, 1, 1ULL, 0);\n" ++
  "  run_nb4_case(\"arisca_mul2\", g_nb4_arisca, sizeof(g_nb4_arisca),\n" ++
  "      g_nb4_arisca_pins, 1, 1ULL, 0);\n" ++
  "  run_nb4_case(\"lrat_rup\", g_nb4_lrat_rup, sizeof(g_nb4_lrat_rup),\n" ++
  "      g_nb4_lrat_rup_pins, 1, 1ULL, 0);\n" ++
  "  run_nb4_case(\"lrat_rat\", g_nb4_lrat_rat, sizeof(g_nb4_lrat_rat),\n" ++
  "      g_nb4_lrat_rat_pins, 1, 1ULL, 0);\n" ++
  "  run_nb4_case(\"order_negcyc\", g_nb4_order, sizeof(g_nb4_order),\n" ++
  "      g_nb4_order_pins, 1, 1ULL, 0);\n" ++
  "  /* Stage C: Adversarial rejections through lk_sf_native_bin_cb */\n" ++
  "  run_nb4_case(\"adv_bad_hdr\", g_nb4_bad_hdr, sizeof(g_nb4_bad_hdr),\n" ++
  "      g_nb4_kissat_pins, 0, 0ULL, 13);\n" ++
  "  run_nb4_case(\"adv_sorry\", g_nb4_sorry, sizeof(g_nb4_sorry),\n" ++
  "      g_nb4_kissat_pins, 0, 0ULL, 0);\n" ++
  "  run_nb4_case(\"adv_sat_forged\", g_nb4_sat_forged, sizeof(g_nb4_sat_forged),\n" ++
  "      g_nb4_sat_pins, 0, 1ULL, 0);\n" ++
  "  run_nb4_case(\"adv_cec_forged\", g_nb4_cec_forged, sizeof(g_nb4_cec_forged),\n" ++
  "      g_nb4_cec_forged_pins, 0, 1ULL, 0);\n" ++
  "  run_nb4_case(\"adv_lrat_forged\", g_nb4_lrat_forged, sizeof(g_nb4_lrat_forged),\n" ++
  "      g_nb4_lrat_forged_pins, 0, 1ULL, 0);\n" ++
  "  run_nb4_case(\"adv_order_forged\", g_nb4_order_forged, sizeof(g_nb4_order_forged),\n" ++
  "      g_nb4_order_forged_pins, 0, 1ULL, 0);\n" ++
  "  run_nb4_case(\"adv_unpinned_env\", g_nb4_kissat, sizeof(g_nb4_kissat),\n" ++
  "      g_nb4_cec_pins, 0, 0ULL, 0);\n" ++
  "  /* Stage D: Direct SingleFile/KissatWitness streams on the SAME single .o */\n" ++
  "  run_arena_case(\"bs_kissat_prelude\", g_bs_kissat_prelude,\n" ++
  "      sizeof(g_bs_kissat_prelude), 1, 0);\n" ++
  "  run_arena_case(\"bs_kissat_cic\", g_bs_kissat_cic, sizeof(g_bs_kissat_cic), 1, 0);\n" ++
  "  run_arena_case(\"bs_cec_cic\", g_bs_cec_cic, sizeof(g_bs_cec_cic), 1, 0);\n" ++
  "  run_arena_case(\"bs_arisca_cic\", g_bs_arisca_cic, sizeof(g_bs_arisca_cic), 1, 0);\n" ++
  "  run_arena_case(\"bs_kissat_plain_ok\", g_bs_kissat, sizeof(g_bs_kissat), 1, 0);\n" ++
  "  run_arena_case(\"bs_cec_plain_rej\", g_bs_cec, sizeof(g_bs_cec), 0, -1);\n" ++
  "  run_arena_case(\"bs_arisca_plain_rej\", g_bs_arisca, sizeof(g_bs_arisca), 0, -1);\n" ++
  "  run_arena_case(\"bs_kissat_bad_hdr\", g_bs_kissat_bad_hdr,\n" ++
  "      sizeof(g_bs_kissat_bad_hdr), 0, 13);\n" ++
  "  run_arena_case(\"bs_kissat_sorry_v1_plain\", g_bs_kissat_sorry,\n" ++
  "      sizeof(g_bs_kissat_sorry), 1, 0);\n" ++
  "  run_arena_case(\"bs_kissat_sat_forged\", g_bs_kissat_sat_forged,\n" ++
  "      sizeof(g_bs_kissat_sat_forged), 0, -1);\n" ++
  "  run_arena_case(\"bs_kissat_unpinned\", g_bs_kissat_unpinned,\n" ++
  "      sizeof(g_bs_kissat_unpinned), 0, -1);\n" ++
  "  check_mv_kissat_pins();\n" ++
  "  printf(\"SF_C3A_MULTIBIN_X64_SILICON_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show Lean.CoreM Unit from do
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk4f_sf_multibin_x64_{stamp}"
  IO.FS.createDirAll dir
  try
    let t0 ← IO.monoMsNow
    let allDirs := lkSfX64AllCode ++ lkSfNbX64CodeT ++ mbtSolverAllCode
    let lm ← match lowerDirectives all1514GlobalNames allDirs true true with
      | .ok m => pure m
      | .error e => throwError "lowerDirectives failed on 1514-fn image: {e}"
    if !lm.relocs.isEmpty then
      throwError "expected 0 .rela.text relocs in closed 1514-fn image, got {lm.relocs.length}"
    let inp ← match mkElf64InputPartitionedRodata .x86_64 lm.bytes
        (if lm.loopAlign then 32 else 16) lm.bytes.size lm.labels lm.relocs
        multi6TableRoDefs [] none with
      | .ok i => pure i
      | .error e => throwError "mkElf64InputPartitionedRodata failed: {e}"
    let elfBytes ← match serializeElf64 inp with
      | .ok bs => pure bs
      | .error e => throwError "serializeElf64 failed: {e}"
    let t1 ← IO.monoMsNow
    let objPath := dir / "lk_sf_multibin_x64.o"
    IO.FS.writeBinFile objPath elfBytes
    let hdr ← runCmdChecked "readelf" #["-h", "-SW", "-rW", objPath.toString]
    if !hasSubstr hdr "REL (Relocatable file)" ||
       !hasSubstr hdr "Advanced Micro Devices X86-64" ||
       !hasSubstr hdr ".note.GNU-stack" ||
       !hasSubstr hdr ".rodata" ||
       !hasSubstr hdr ".data.rel.ro" ||
       !hasSubstr hdr ".rela.data.rel.ro" then
      throwError "invalid ELF64 sections/header in {objPath}"
    let relocLines := (hdr.splitOn "\n").filter fun l => hasSubstr l "R_X86_64_64"
    if relocLines.length != 12 then
      throwError "expected 12 R_X86_64_64 relocs in .rela.data.rel.ro, got {relocLines.length}"
    let nmOut ← runCmdChecked "nm" #[objPath.toString]
    let nmLines := nmOut.splitOn "\n"
    let defT := (nmLines.filter fun l => hasSubstr l " T ").length
    let undefU := nmLines.filter fun l => hasSubstr l " U "
    if defT != 1514 then
      throwError "expected 1514 defined T code symbols, got {defT}"
    if !undefU.isEmpty then
      throwError "unexpected undefined symbols in closed multi-bin .o: {undefU}"
    for sym in ["lk_sf_native_bin_cb", "lk_sf_check_arena_native", "lk_sf_check_file_native"] ++
        multi6EntrySyms do
      if !nmLines.any (fun l => l.trimAscii.toString.endsWith s!" T {sym}") then
        throwError "missing exported code symbol {sym}"
    if !nmLines.any (fun l => hasSubstr l " lk_sf_native_bin_table") then
      throwError "missing .data.rel.ro symbol lk_sf_native_bin_table"
    let archOut ← runCmdChecked "uname" #["-m"]
    if archOut.trimAscii.toString == "x86_64" then
      let harnessC := dir / "lk_sf_multibin_silicon.c"
      IO.FS.writeFile harnessC mkMultiBinSiliconHarnessC
      let bin := dir / "lk_sf_multibin_silicon"
      let cc ← resolveCc
      let _ ← runCmdChecked cc
        #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
         , harnessC.toString, objPath.toString, "-o", bin.toString ]
      let dynOut ← runCmdChecked "readelf" #["-d", bin.toString]
      let needed := (dynOut.splitOn "\n").filter fun l => hasSubstr l "(NEEDED)"
      if needed.length != 1 || !hasSubstr needed[0]! "[libc.so.6]" then
        throwError "unexpected NEEDED libraries: {needed}"
      if hasSubstr dynOut "TEXTREL" then
        throwError "unexpected TEXTREL in linked multi-bin binary"
      let runOut ← runCmdChecked bin.toString #[]
      if !runOut.trimAscii.toString.endsWith "SF_C3A_MULTIBIN_X64_SILICON_OK" then
        throwError "unexpected live x86-64 silicon output:\n{runOut}"
      Lean.logInfo m!"Lk4fSingleFileMultiBinX64Test LIVE SILICON OK (elf={elfBytes.size} B, \
        text={lm.bytes.size} B, rodata={inp.rodata.size} B, relro={inp.dataRelRo.size} B, \
        relocs={inp.dataRelRoRelocs.length}, emit={t1 - t0}ms):\n{runOut}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private theorem lkSfMultiBinX64Test_std3_bundle : True := by
  let _ := @bvSolve_nonvacuous_empty
  let _ := @cec_nonvacuous_empty
  let _ := @cecFd_nonvacuous_empty
  let _ := @arisca_nonvacuous_empty
  let _ := @lrat_nonvacuous_empty
  let _ := @order_nonvacuous_unaligned1
  trivial

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfMultiBinX64Test_std3_bundle
  , ``bvSolve_nonvacuous_empty
  , ``cec_nonvacuous_empty
  , ``cecFd_nonvacuous_empty
  , ``arisca_nonvacuous_empty
  , ``lrat_nonvacuous_empty
  , ``order_nonvacuous_unaligned1
  ]

#assert_std3 lkSfMultiBinX64Test_std3_bundle

end LeanQbeTest.T.Lk4fSingleFileMultiBinX64Test

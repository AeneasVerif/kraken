module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit
meta import LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Amd64.DebugAsm
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realization & DOIT Audit for Secp256k1 5×52 (`Amd64.Examples.FiatCrypto.NativeFe52`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, private `Amd64` import boundary so
downstream dual-arch tests can simultaneously import both `Amd64/.../NativeFe52` and
`Arm64/.../NativeFe52` with zero `_root_.Host` collision:
1. `fe52Cert` / `fe52CodeImage` / `fe52Real : Realization x64ByteSem fe52Unit`:
   single closed host-free x86-64 `byteSem` realization for all 10 functions of `fe52Unit.mod`
   exporting both raw C-ABI entries (`fe52_{mul,sqr,add,sub,carry}`) and `fe52_*_limbs` wrappers.
2. Kernel-checked `abiClean`, syntactic `x64ProgIsDoit` (`0` `.div`/`.idiv`/FP), and branchless
   straight-line certification (`x64ProgNoCtl`) on the 5 core C-ABI kernels.
3. Computable AT&T x86-64 `.s` emitter (`emitX64Fe52Asm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.Secp256k1
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Opaque Host-Free x86-64 `byteSem` Handle -/

/-- Host-free x86-64 byte-fetching machine semantics (`Amd64.Native.byteSem`), kept opaque across
module boundaries so x86-64 and AArch64 realizations compose in one downstream module. -/
public def x64ByteSem : NativeSem := byteSem

public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by
  unfold x64ByteSem
  rfl

/-! ## 2. Materialized Flat Module, `linked_seg_cert!`, & `x64_native_image` -/

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `fe52FlatMod `fe52FlatFns ``LeanQbe.T.Examples.FiatCrypto.Secp256k1.fe52NativeMod
    fe52NativeMod

end

private theorem fe52FlatMod_eq : fe52FlatMod = fe52Unit.mod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module)) fe52FlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! fe52FlatCert
  x64Target x64Layout x64LegalTarget x64LabelClean fe52FlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def fe52Cert :=
  fe52FlatCert.castModule (mod₂ := fe52Unit.mod) fe52FlatMod_eq

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image fe52Img := fe52Cert.code
  exports ["fe52_mul", "fe52_sqr", "fe52_add", "fe52_sub", "fe52_carry",
    "fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs", "fe52_carry_limbs"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true
  | _ => false

private theorem fe52_x64_abiClean_raw : abiClean fe52Cert.code = true := by
  t_kernel_rfl

private theorem fe52_x64_doit_raw : x64ProgIsDoit fe52Cert.code = true := by
  t_kernel_rfl

private theorem fe52_x64_core_fns_eq : chunksFns (fe52Cert.chunks.take 5) = fe52Module.fns :=
  calc
    chunksFns (fe52Cert.chunks.take 5) = (chunksFns fe52Cert.chunks).take 5 := rfl
    _ = fe52Unit.mod.fns.take 5 := congrArg (List.take 5) fe52Cert.fns_eq.symm
    _ = fe52Module.fns := rfl

private theorem fe52_x64_core_branchless_raw :
    x64ProgNoCtl ((chunksCode (fe52Cert.chunks.take 5)).filter (fun d => !isX64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem fe52_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + fe52Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (fe52Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck fe52Img.check base).prog = true
  rw [(checkImage_loaded fe52Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def fe52RealRaw : Realization x64ByteSem fe52Unit :=
  realizeLinked fe52Unit fe52Cert (by decide)
    fe52Img ["fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs",
      "fe52_carry_limbs"]
    (ImageOk.of_checkValidNat fe52Img.valid)
    fe52Img.hostOf fe52Img.loaded fe52_x64_abiClean_raw fe52_noBareRelLabel

/-! ## 3. Public Arch-Free Realization, DOIT Witnesses, & Assembly Emitter -/

fiat_realization_defs! fe52CodeImage fe52Real_lift fe52Real fe52Real_exports fe52Real_image
  x64ByteSem fe52Unit fe52Img fe52RealRaw
  ["fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs", "fe52_carry_limbs"]

/-- Opaque x86-64 `abiClean` boolean witness for `fe52Cert.code`. -/
public noncomputable def fe52X64AbiClean : Bool := abiClean fe52Cert.code

/-- Opaque syntactic x86-64 DOIT boolean witness (`0` `.div`/`.idiv`/FP) for `fe52Cert.code`. -/
public noncomputable def fe52X64DoitSafe : Bool := x64ProgIsDoit fe52Cert.code

/-- Opaque branchless witness (`0` branches/jumps/calls excluding `ret`) for `fe52Module`. -/
public noncomputable def fe52X64CoreBranchless : Bool :=
  x64ProgNoCtl ((chunksCode (fe52Cert.chunks.take 5)).filter (fun d => !isX64RetDir d))

public theorem fe52_x64_abiClean : fe52X64AbiClean = true := fe52_x64_abiClean_raw
public theorem fe52_x64_doit_syntactic : fe52X64DoitSafe = true := fe52_x64_doit_raw
public theorem fe52_x64_core_branchless : fe52X64CoreBranchless = true :=
  fe52_x64_core_branchless_raw

fiat_proc_spec! fe52_mul_x64_spec fe52CodeImage x64ByteSem fe52Dom "fe52_mul_limbs"
  fe52Abi fe52MulPost fe52Real_lift fe52Mul_callSpec
fiat_proc_spec! fe52_sqr_x64_spec fe52CodeImage x64ByteSem fe52UnaryDom "fe52_sqr_limbs"
  fe52UnaryAbi fe52SqrPost fe52Real_lift fe52Sqr_callSpec
fiat_proc_spec! fe52_add_x64_spec fe52CodeImage x64ByteSem fe52Dom "fe52_add_limbs"
  fe52Abi fe52AddPost fe52Real_lift fe52Add_callSpec
fiat_proc_spec! fe52_sub_x64_spec fe52CodeImage x64ByteSem fe52Dom "fe52_sub_limbs"
  fe52Abi fe52SubPost fe52Real_lift fe52Sub_callSpec
fiat_proc_spec! fe52_carry_x64_spec fe52CodeImage x64ByteSem fe52UnaryDom "fe52_carry_limbs"
  fe52UnaryAbi fe52CarryPost fe52Real_lift fe52Carry_callSpec

fiat_proc_consistent_bin! fe52_mul_x64_consistent fe52Unit "fe52_mul_limbs" fe52Abi fe52Dom
  fe52Real fe52Real_exports fe52MulProc fe52Dom_sized40
fiat_proc_consistent_unary! fe52_sqr_x64_consistent fe52Unit "fe52_sqr_limbs"
  fe52UnaryAbi fe52UnaryDom fe52Real fe52Real_exports fe52SqrProc fe52UnaryDom_sized40

fiat_proc_exists_bin! fe52_mul_x64_exists_returns 40 fe52CodeImage x64ByteSem "fe52_mul_limbs"
  fe52Abi fe52MulProc fe52MulPost fe52Real fe52Real_exports fe52Real_image fe52Dom_sized40
fiat_proc_exists_unary! fe52_sqr_x64_exists_returns 40 fe52CodeImage x64ByteSem "fe52_sqr_limbs"
  fe52UnaryAbi fe52SqrProc fe52SqrPost fe52Real fe52Real_exports fe52Real_image fe52UnaryDom_sized40
fiat_proc_exists_bin! fe52_add_x64_exists_returns 40 fe52CodeImage x64ByteSem "fe52_add_limbs"
  fe52Abi fe52AddProc fe52AddPost fe52Real fe52Real_exports fe52Real_image fe52Dom_sized40
fiat_proc_exists_bin! fe52_sub_x64_exists_returns 40 fe52CodeImage x64ByteSem "fe52_sub_limbs"
  fe52Abi fe52SubProc fe52SubPost fe52Real fe52Real_exports fe52Real_image fe52Dom_sized40
fiat_proc_exists_unary! fe52_carry_x64_exists_returns 40 fe52CodeImage x64ByteSem "fe52_carry_limbs"
  fe52UnaryAbi fe52CarryProc fe52CarryPost fe52Real fe52Real_exports fe52Real_image
  fe52UnaryDom_sized40

/-- Computable AT&T x86-64 assembly emitter for `fe52Module` using live hints. -/
public def emitX64Fe52Asm : Except String String := do
  let hs := fe52Module.fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)
  let code ← compile x64Target.toIsa x64LegalTarget fe52Module.fns hs
  pure (emitX64DebugAsm fe52Module.fns code (some hs))

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 x64ByteSem
#assert_std3 fe52_x64_abiClean_raw
#assert_std3 fe52_x64_doit_raw
#assert_std3 fe52_x64_core_fns_eq
#assert_std3 fe52_x64_core_branchless_raw
#assert_std3 fe52Real
#assert_std3 fe52_mul_x64_spec
#assert_std3 fe52_sqr_x64_spec
#assert_std3 fe52_add_x64_spec
#assert_std3 fe52_sub_x64_spec
#assert_std3 fe52_carry_x64_spec
#assert_std3 fe52_mul_x64_consistent
#assert_std3 fe52_sqr_x64_consistent
#assert_std3 fe52_mul_x64_exists_returns
#assert_std3 fe52_sqr_x64_exists_returns

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52

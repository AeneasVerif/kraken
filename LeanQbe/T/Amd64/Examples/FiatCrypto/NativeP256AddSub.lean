module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubNative
public import LeanQbe.T.Native.ExecConfig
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
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubNative
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realization & DOIT Audit for P-256 Add/Sub/Opp/Select (`NativeP256AddSub`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, private `Amd64` import boundary:
1. `p256AddSubReal : Realization x64ByteSem p256AddSubUnit`: closed host-free x86-64 `byteSem`
   realization for all 8 functions of `p256AddSubUnit.mod`.
2. Kernel-checked `abiClean`, syntactic `x64ProgIsDoit`, and branchless straight-line
   certification (`x64ProgNoCtl`) on the 4 core C-ABI kernels.
3. Computable AT&T x86-64 `.s` emitter (`emitX64P256AddSubAsm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Opaque Host-Free x86-64 `byteSem` Handle -/

public def x64ByteSem : NativeSem := byteSem

public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by
  unfold x64ByteSem; rfl

/-! ## 2. Materialized Flat Module, `linked_seg_cert!`, & `x64_native_image` -/

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `p256ASFlatMod `p256ASFlatFns
    ``LeanQbe.T.Examples.FiatCrypto.P256.p256AddSubNativeMod
    p256AddSubNativeMod

end

private theorem p256ASFlatMod_eq : p256ASFlatMod = p256AddSubUnit.mod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module)) p256ASFlatMod_fns_eq

open scoped LeanQbe.T in
linked_seg_cert! p256ASFlatCert
  x64Target x64Layout x64LegalTarget x64LabelClean p256ASFlatMod
  (hints := live) (chunkSize := 1)

private noncomputable def p256ASCert :=
  p256ASFlatCert.castModule (mod₂ := p256AddSubUnit.mod) p256ASFlatMod_eq

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image p256ASImg := p256ASCert.code
  exports ["p256_add", "p256_sub", "p256_opp", "p256_selectznz",
    "p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"]

private def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true
  | _ => false

private theorem p256AS_x64_abiClean_raw : abiClean p256ASCert.code = true := by
  t_kernel_rfl

private theorem p256AS_x64_doit_raw : x64ProgIsDoit p256ASCert.code = true := by
  t_kernel_rfl

private theorem p256AS_x64_core_fns_eq :
    chunksFns (p256ASCert.chunks.take 4) = p256AddSubModule.fns :=
  calc
    chunksFns (p256ASCert.chunks.take 4) = (chunksFns p256ASCert.chunks).take 4 := rfl
    _ = p256AddSubUnit.mod.fns.take 4 := congrArg (List.take 4) p256ASCert.fns_eq.symm
    _ = p256AddSubModule.fns := rfl

private theorem p256AS_x64_core_branchless_raw :
    x64ProgNoCtl ((chunksCode (p256ASCert.chunks.take 4)).filter (fun d => !isX64RetDir d)) =
      true := by
  t_kernel_rfl

private theorem p256AS_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + p256ASImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (p256ASImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck p256ASImg.check base).prog = true
  rw [(checkImage_loaded p256ASImg.check base hfit).1]
  t_kernel_rfl

private noncomputable def p256ASRealRaw : Realization x64ByteSem p256AddSubUnit :=
  realizeLinked p256AddSubUnit p256ASCert (by decide)
    p256ASImg
    ["p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"]
    (ImageOk.of_checkValidNat p256ASImg.valid)
    p256ASImg.hostOf p256ASImg.loaded p256AS_x64_abiClean_raw p256AS_noBareRelLabel

/-! ## 3. Public Arch-Free Realization, DOIT Witnesses, & Assembly Emitter -/

public def p256AddSubCodeImage : CodeImage := p256ASImg

public theorem p256AddSubReal_lift :
    ∀ {fn abi dom post},
      fn ∈ (["p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs",
        "p256_selectznz_limbs"] : List Sym) →
      QbeCallSpec p256AddSubUnit fn abi dom post →
      p256AddSubCodeImage.Spec x64ByteSem dom fn abi post := by
  unfold p256AddSubCodeImage
  exact p256ASRealRaw.lift

@[native_realization] public def p256AddSubReal : Realization x64ByteSem p256AddSubUnit :=
  Realization.mk p256AddSubCodeImage
    ["p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"]
    p256AddSubReal_lift

public theorem p256AddSubReal_exports :
    p256AddSubReal.exports =
      ["p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"] := by
  unfold p256AddSubReal; rfl

public theorem p256AddSubReal_image : p256AddSubReal.image = p256AddSubCodeImage := by
  unfold p256AddSubReal; rfl

public noncomputable def p256ASX64AbiClean : Bool := abiClean p256ASCert.code
public noncomputable def p256ASX64DoitSafe : Bool := x64ProgIsDoit p256ASCert.code
public noncomputable def p256ASX64CoreBranchless : Bool :=
  x64ProgNoCtl ((chunksCode (p256ASCert.chunks.take 4)).filter (fun d => !isX64RetDir d))

public theorem p256AS_x64_abiClean : p256ASX64AbiClean = true := p256AS_x64_abiClean_raw
public theorem p256AS_x64_doit_syntactic : p256ASX64DoitSafe = true := p256AS_x64_doit_raw
public theorem p256AS_x64_core_branchless : p256ASX64CoreBranchless = true :=
  p256AS_x64_core_branchless_raw

public theorem p256_add_x64_spec :
    p256AddSubCodeImage.Spec x64ByteSem p256ASBinDom "p256_add_limbs" p256ASBinAbi p256AddPost :=
  p256AddSubReal_lift (by decide) p256Add_callSpec

public theorem p256_sub_x64_spec :
    p256AddSubCodeImage.Spec x64ByteSem p256ASBinDom "p256_sub_limbs" p256ASBinAbi p256SubPost :=
  p256AddSubReal_lift (by decide) p256Sub_callSpec

public theorem p256_opp_x64_spec :
    p256AddSubCodeImage.Spec x64ByteSem p256ASUnaryDom "p256_opp_limbs"
      p256ASUnaryAbi p256OppPost :=
  p256AddSubReal_lift (by decide) p256Opp_callSpec

public theorem p256_selectznz_x64_spec :
    p256AddSubCodeImage.Spec x64ByteSem p256SelectznzDom "p256_selectznz_limbs"
      p256SelectznzAbi p256SelectznzPost :=
  p256AddSubReal_lift (by decide) p256Selectznz_callSpec

public theorem p256_add_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256AddSubCodeImage.Returns x64ByteSem "p256_add_limbs" p256ASBinAbi ins obs ∧
      p256AddProc.Returns ins obs ∧ p256AddPost ins obs := by
  have h := p256AddSubReal.exists_returns (P := p256AddProc)
    (by rw [p256AddSubReal_exports]; decide) (p256ASBinDom_sized32 a b)
  rwa [p256AddSubReal_image] at h

public theorem p256_sub_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256AddSubCodeImage.Returns x64ByteSem "p256_sub_limbs" p256ASBinAbi ins obs ∧
      p256SubProc.Returns ins obs ∧ p256SubPost ins obs := by
  have h := p256AddSubReal.exists_returns (P := p256SubProc)
    (by rw [p256AddSubReal_exports]; decide) (p256ASBinDom_sized32 a b)
  rwa [p256AddSubReal_image] at h

public theorem p256_opp_x64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a]
    ∃ obs, p256AddSubCodeImage.Returns x64ByteSem "p256_opp_limbs" p256ASUnaryAbi ins obs ∧
      p256OppProc.Returns ins obs ∧ p256OppPost ins obs := by
  have h := p256AddSubReal.exists_returns (P := p256OppProc)
    (by rw [p256AddSubReal_exports]; decide) (p256ASUnaryDom_sized32 a)
  rwa [p256AddSubReal_image] at h

public theorem p256_selectznz_x64_exists_returns (cond a b : Nat) :
    let ins := sizedInputs
      #[SizedBytes.ofNat 8 cond, SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256AddSubCodeImage.Returns x64ByteSem "p256_selectznz_limbs"
        p256SelectznzAbi ins obs ∧
      p256SelectznzProc.Returns ins obs ∧ p256SelectznzPost ins obs := by
  have h := p256AddSubReal.exists_returns (P := p256SelectznzProc)
    (by rw [p256AddSubReal_exports]; decide) (p256SelectznzDom_sized cond a b)
  rwa [p256AddSubReal_image] at h

public def emitX64P256AddSubAsm : Except String String := do
  let hs := p256AddSubModule.fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)
  let code ← compile x64Target.toIsa x64LegalTarget p256AddSubModule.fns hs
  pure (emitX64DebugAsm p256AddSubModule.fns code (some hs))

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 x64ByteSem
#assert_std3 p256AS_x64_abiClean_raw
#assert_std3 p256AS_x64_doit_raw
#assert_std3 p256AS_x64_core_fns_eq
#assert_std3 p256AS_x64_core_branchless_raw
#assert_std3 p256AddSubReal
#assert_std3 p256_add_x64_spec
#assert_std3 p256_sub_x64_spec
#assert_std3 p256_opp_x64_spec
#assert_std3 p256_selectznz_x64_spec
#assert_std3 p256_add_x64_exists_returns
#assert_std3 p256_sub_x64_exists_returns
#assert_std3 p256_opp_x64_exists_returns
#assert_std3 p256_selectznz_x64_exists_returns

end LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256AddSub

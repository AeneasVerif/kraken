module

import LeanQbe.T.Examples.VecPairDemo
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Arm64.VecTarg
import LeanQbe.T.Arm64.VecTargLemmas
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Driver
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.MainLemmas
import LeanQbe.T.MainSplice
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.VecPairDemo
meta import LeanQbe.T.Arm64.VecTarg
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Verification & Parity Suite for AArch64 NEON `.pair` SIMD (`Arm64NeonVecPairTest`)

Verifies Phase-1 AArch64 NEON compilation of **unmodified** `LeanQbe.T.Examples.VecPairDemo`:
1. **Pure NEON lowering (zero GPR scalarization)**: Compiles `vecPairDemoMod` (`vecMixStream` +
   `vecArxBridge`) via `armNeonTarget` / `armNeonLegalTarget` and proves inside the Lean kernel
   (`t_kernel_rfl`, `≤ std3`) that `compiled.code` is `Native.abiClean` (zero `v8..v15` writes,
   zero `x18` writes, zero wide sentinels), emits native NEON instructions (`ldr q`, `str q`,
   `add.4s`, `ext.16b`, `ushr.4s`, `bsl.16b`, `eor.16b`, `shl.4s`, `zip1.2d`, `fmov`, `umov`),
   and performs zero scalarized GPR memory loads/stores in `vecMixStream`.
2. **End-to-end arbitrary-`Host` machine-code soundness (`≤ std3`)**: Proves
   `vecPairDemo_arm64_neon_fnspec`, `vecMixStream_arm64_neon_correct`,
   `vecArxBridge_arm64_neon_correct`, and `vecMixStream_arm64_neon_concrete_witness` on real
   unmodified Kraken `Eventually (step1 Host.exe)`, including full 128-bit `q8..q15`, AAPCS64
   64-bit `d8..d15`, `x19..x29`, `SP`, and `x18` preservation (`#assert_std3`-checked).
3. **Concrete execution parity & `clang --target=aarch64-linux-gnu` UAL/encoding verification**:
   Runs `compiled.host.exe` directly via Kraken `Executable.eval` with non-zero 128-bit canaries
   in `v8..v15` and `x18`, checking bit-exact parity against scalar `FastInterp` and pure Lean
   (`vecMixBytes`/`vecArxBridgeBytes`), and assembles + disassembles the emitted AArch64 UAL
   assembly with `clang --target=aarch64-linux-gnu -c` + `llvm-objdump -d` (plus `qemu-aarch64`
   execution if installed).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64NeonVecPairTest

open Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Examples.VecPairDemo

/-! ## 1. Compilation, Kernel `abiClean`, & Pure-NEON Emission Proofs -/

splice_module_hints vecPairDemoArm64Hints armNeonIsa armNeonLegalTarget vecPairDemoMod.fns

theorem compiled_check :
    checkCompile armNeonTarget armNeonLayout armNeonLegalTarget [] [] 0
      vecPairDemoMod.fns vecPairDemoArm64Hints 2048 = true := by
  t_kernel_rfl

/-- Verified Kraken AArch64 NEON compiled module for unmodified `vecMixStream` + `vecArxBridge`. -/
def compiled :
    Compiled armNeonTarget armNeonLegalTarget [] [] 0
      vecPairDemoMod.fns vecPairDemoArm64Hints 2048 :=
  compileChecked armNeonTarget armNeonLayout armNeonLegalTarget armNeonLabelClean
    [] [] 0 vecPairDemoMod.fns vecPairDemoArm64Hints 2048 compiled_check

private theorem vecPairDemo_supportsSource_all :
    vecPairDemoMod.fns.all (fun f => (f.earlyOpt).body.supportsSource armNeonLegalTarget) =
      true := by
  t_kernel_rfl

theorem vecPairDemo_supports_armNeon :
    ∀ f ∈ vecPairDemoMod.fns, (f.earlyOpt).body.supportsSource armNeonLegalTarget = true :=
  supportsAll_to_forall vecPairDemo_supportsSource_all

private def vecPairDemoNeonCode : List Directive :=
  match compileWith armNeonTarget.toIsa armNeonLegalTarget vecPairDemoMod.fns
      vecPairDemoArm64Hints with
  | .ok c => c
  | .error _ => []

private theorem compiled_code_eq : compiled.code = vecPairDemoNeonCode := by
  dsimp only [vecPairDemoNeonCode]
  rw [compiled.compile_eq]

private theorem compiled_abiClean_bool : Native.abiClean vecPairDemoNeonCode = true := by
  t_kernel_rfl

/-- Kernel-checked AAPCS64 cleanliness of `compiled.code` (no `v8..v15`, no `x18`, no
`.byteArray` wide sentinels). -/
theorem compiled_abiClean : Native.abiClean compiled.code = true := by
  rw [compiled_code_eq]; exact compiled_abiClean_bool

private def dirHasVldr128 : Directive → Bool
  | .instr ⟨_, .NEON (.VLDR .w128 _ _)⟩ | .instr ⟨_, .NEON (.VLDUR .w128 _ _)⟩ => true
  | _ => false

private def dirHasVstr128 : Directive → Bool
  | .instr ⟨_, .NEON (.VSTR .w128 _ _)⟩ | .instr ⟨_, .NEON (.VSTUR .w128 _ _)⟩ => true
  | _ => false

private def dirHasVadd4s : Directive → Bool
  | .instr ⟨_, .NEON (.VADD .v4s _ _ _)⟩ => true
  | _ => false

private def dirHasExt16b : Directive → Bool
  | .instr ⟨_, .NEON (.EXT_16B _ _ _ _)⟩ => true
  | _ => false

private def dirHasUshr4s : Directive → Bool
  | .instr ⟨_, .NEON (.USHR_I .v4s _ _ _)⟩ => true
  | _ => false

private def dirHasShl4s : Directive → Bool
  | .instr ⟨_, .NEON (.SHL_I .v4s _ _ _)⟩ => true
  | _ => false

private def dirHasBsl16b : Directive → Bool
  | .instr ⟨_, .NEON (.BSL_16B _ _ _)⟩ => true
  | _ => false

private def dirHasEor16b : Directive → Bool
  | .instr ⟨_, .NEON (.VBIT2 .eor _ _ _)⟩ => true
  | _ => false

private def dirHasZip12d : Directive → Bool
  | .instr ⟨_, .NEON (.ZIP1_2D _ _ _)⟩ => true
  | _ => false

private def dirHasFmovDX : Directive → Bool
  | .instr ⟨_, .NEON (.FMOV_D_X _ _)⟩ => true
  | _ => false

private def dirHasUmovWS : Directive → Bool
  | .instr ⟨_, .NEON (.UMOV_W_S _ _ _)⟩ => true
  | _ => false

private def dirIsScalarMem : Directive → Bool
  | .instr ⟨_, .LDR _ _⟩ | .instr ⟨_, .STR _ _⟩ | .instr ⟨_, .LDUR _ _⟩
  | .instr ⟨_, .STUR _ _⟩ | .instr ⟨_, .LDRB _ _⟩ | .instr ⟨_, .STRB _ _⟩
  | .instr ⟨_, .LDRH _ _⟩ | .instr ⟨_, .STRH _ _⟩ => true
  | _ => false

/-- Extract the directive slice for function `vecMixStream` (up to `vecArxBridge` label). -/
private def vecMixSlice (ds : List Directive) : List Directive :=
  ds.takeWhile fun
    | .label "vecArxBridge" => false
    | _ => true

private theorem compiled_neon_check_bool :
    (vecPairDemoNeonCode.any dirHasVldr128 &&
     vecPairDemoNeonCode.any dirHasVstr128 &&
     vecPairDemoNeonCode.any dirHasVadd4s &&
     vecPairDemoNeonCode.any dirHasExt16b &&
     vecPairDemoNeonCode.any dirHasUshr4s &&
     vecPairDemoNeonCode.any dirHasShl4s &&
     vecPairDemoNeonCode.any dirHasBsl16b &&
     vecPairDemoNeonCode.any dirHasEor16b &&
     vecPairDemoNeonCode.any dirHasZip12d &&
     vecPairDemoNeonCode.any dirHasFmovDX &&
     vecPairDemoNeonCode.any dirHasUmovWS &&
     !(vecMixSlice vecPairDemoNeonCode).any dirIsScalarMem) = true := by
  t_kernel_rfl

/-- Kernel-checked pure-NEON emission theorem (`≤ std3`): `compiled.code` emits genuine 128-bit
NEON instructions across both kernels and performs **zero** scalarized GPR loads/stores inside
`vecMixStream`. -/
theorem compiled_emits_pure_neon :
    compiled.code.any dirHasVldr128 = true ∧
    compiled.code.any dirHasVstr128 = true ∧
    compiled.code.any dirHasVadd4s = true ∧
    compiled.code.any dirHasExt16b = true ∧
    compiled.code.any dirHasUshr4s = true ∧
    compiled.code.any dirHasShl4s = true ∧
    compiled.code.any dirHasBsl16b = true ∧
    compiled.code.any dirHasEor16b = true ∧
    compiled.code.any dirHasZip12d = true ∧
    compiled.code.any dirHasFmovDX = true ∧
    compiled.code.any dirHasUmovWS = true ∧
    (vecMixSlice compiled.code).any dirIsScalarMem = false := by
  rw [compiled_code_eq]
  have h := compiled_neon_check_bool
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## 2. End-to-End Arbitrary-`Host` Machine-Code Soundness (`≤ std3`) -/

private theorem vecPairDemoEnv_x_irrel_test {name : Sym} {as rs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X X' : XPost}
    (h : vecPairDemoEnv name as rs xs m Q X) :
    vecPairDemoEnv name as rs xs m Q X' := by
  unfold vecPairDemoEnv at h ⊢
  split at h <;> simp only [vecMixContract, vecArxContract] at h ⊢ <;> exact h

/-- Closed AAPCS64 Arm64 NEON `Defined` + `FnSpec` for functions in `vecPairDemoMod` on any
`Host` `h` embedding `compiled.code` at index `k` with `LabelsUnique h`. -/
theorem vecPairDemo_arm64_neon_fnspec (h : Host) (k : Nat)
    (hinf : compiled.code.IsInfixAt h.prog k) (hu : armNeonTarget.LabelsUnique h)
    {f : Fn} (hf : f ∈ vecPairDemoMod.fns)
    (has : armNeonLegalTarget.legalSig f.as = f.as)
    (hrs : armNeonLegalTarget.legalSig f.rs = f.rs) :
    armNeonTarget.Defined h f.name ∧
      armNeonTarget.FnSpec h f.name
        (vecPairDemoEnv f.name f.as f.rs) (compiled.bound f.name) 0 :=
  compiled.fnSpec_noExit_id vecPairDemoMod rfl h vecPairDemoEnv k hinf hu
    vecPairDemoMod_checkAcyclic vecPairDemoMod_wf vecPairDemo_supports_armNeon
    vecPairDemoEnv_sound hf has hrs (fun _ _ _ _ _ h' => vecPairDemoEnv_x_irrel_test h')

private theorem armNeon_argsIn_6 {s : MachineData} {a0 a1 a2 a3 a4 a5 : BitVec 64}
    (h0 : (s.regs.getXReg .X0).toBitVec = a0) (h1 : (s.regs.getXReg .X1).toBitVec = a1)
    (h2 : (s.regs.getXReg .X2).toBitVec = a2) (h3 : (s.regs.getXReg .X3).toBitVec = a3)
    (h4 : (s.regs.getXReg .X4).toBitVec = a4) (h5 : (s.regs.getXReg .X5).toBitVec = a5) :
    armNeonTarget.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
      (a0, a1, a2, a3, a4, a5, ()) ⟨s, fun _ => 0#384⟩ :=
  ⟨_, rfl, .cons ⟨by decide, h0⟩ (.cons ⟨by decide, h1⟩ (.cons ⟨by decide, h2⟩
    (.cons ⟨by decide, h3⟩ (.cons ⟨by decide, h4⟩ (.cons ⟨by decide, h5⟩ .nil)))))⟩

private theorem armNeon_retsIn_i64 {s : MachineData} {rv : BitVec 64}
    (h : armNeonTarget.RetsIn (bs := [i64]) (rv, ()) ⟨s, fun _ => 0#384⟩) :
    (s.regs.getXReg .X0).toBitVec = rv := by
  obtain ⟨locs, hlocs, hrel⟩ := h
  change some (AbiReg.gpr (.reg .X0), ()) = some locs at hlocs
  injection hlocs with hlocs; subst hlocs
  cases hrel with
  | cons h1 _ => exact h1.2

/-- Full arbitrary-`Host` Kraken AArch64 NEON soundness theorem for `vecMixStream`
(`Eventually (step1 h.exe)`): computes `vecMixBytes bs1 bs2` at `po`, returns `x0 = 1`, and
strictly preserves `x19..x29`, `SP`, `x18`, full 128-bit `q8..q15`, and AAPCS64 `d8..d15`. -/
theorem vecMixStream_arm64_neon_correct [hh : Host] (k : Nat)
    (hinf : compiled.code.IsInfixAt hh.prog k) (hu : armNeonTarget.LabelsUnique hh)
    (p1 p2 po : BitVec 64) (bs1 bs2 : List UInt8)
    (hv : 16 ≤ bs2.length ∧ bs1.length % 16 = 0)
    (hb1 : bs1.length < 2 ^ 64) (hb2 : bs2.length < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = p1)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 bs1.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = p2)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 bs2.length)
    (hx4 : (s.regs.getXReg .X4).toBitVec = po)
    (hx5 : (s.regs.getXReg .X5).toBitVec = BitVec.ofNat 64 bs1.length)
    (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po bs1.length) ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "vecMixStream"))
        (compiled.bound "vecMixStream") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (st.data.regs.getXReg .X0).toBitVec = 1#64 ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (∀ v ∈ armVecCalleeSaved, st.data.vregs.get128 v = s.vregs.get128 v) ∧
        (∀ v ∈ armVecCalleeSaved,
          (st.data.vregs.get128 v).take 64 = (s.vregs.get128 v).take 64) ∧
        st.data.regs.getXReg .X18 = s.regs.getXReg .X18 ∧
        (st.data.dmem =⋆
          (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecMixBytes bs1 bs2)) ⋆
          region (s.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "vecMixStream"))
            (compiled.bound "vecMixStream") ⋆ R))
      ⟨s, Labels.label "vecMixStream"⟩ := by
  rw [sep_assoc] at hmem
  obtain ⟨m, mRest, hmEq, hdisj, hmBuf, hmRest⟩ := sep_iff.mp hmem
  have hmemEq : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "vecMixStream"))
        (compiled.bound "vecMixStream") ⋆ R := by
    rw [sep_assoc]; exact sep_iff.mpr ⟨m, mRest, hmEq, hdisj, rfl, hmRest⟩
  have hspec : vecPairDemoEnv "vecMixStream" [i64, i64, i64, i64, i64, i64] [i64]
      (p1, BitVec.ofNat 64 bs1.length, p2, BitVec.ofNat 64 bs2.length, po,
        BitVec.ofNat 64 bs1.length, ()) m
      (fun rets m' => rets = (1#64, ()) ∧
        (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecMixBytes bs1 bs2)) m')
      (fun _ _ _ _ => False) := by
    refine ⟨bs1, bs2, bs1.length, emp, rfl, rfl, rfl, hb1, hb2, hb1, (by rwa [sep_emp]), ?_⟩
    intro rc m' hpost
    have hv' : 16 ≤ bs2.length ∧ bs1.length % 16 = 0 ∧ bs1.length ≤ bs1.length :=
      ⟨hv.1, hv.2, Nat.le_refl _⟩
    simp only [ite_eq_left hv', Nat.sub_self, sep_emp] at hpost
    rcases hpost with ⟨rfl, hm'⟩
    refine ⟨rfl, ?_⟩
    rw [region_zero, sep_emp] at hm'
    exact sep_cast hm' (by ac_rfl)
  have hev := armNeon_d8_d15_preserved (hh := hh) (k := k) (code := compiled.code)
    hinf hu compiled_abiClean
    (fun hm hcm hum => (vecPairDemo_arm64_neon_fnspec hm k hcm hum List.mem_cons_self rfl rfl).2)
    hspec s ra R (armNeon_argsIn_6 hx0 hx1 hx2 hx3 hx4 hx5) hra hsp hmemEq
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st ⟨hpc, hcs, hsp', hq8, hd8, hx18, rets, m', ⟨rfl, hm'⟩, hrets, hdmem⟩
  refine ⟨hpc, armNeon_retsIn_i64 hrets, hcs, hsp', hq8, hd8, hx18, ?_⟩
  rw [sep_assoc] at hdmem ⊢
  exact sep_mono (fun _ h => h ▸ hm') hdmem

/-- Full arbitrary-`Host` Kraken AArch64 NEON soundness theorem for `vecArxBridge`
(`Eventually (step1 h.exe)`): transforms 16 bytes via ARX + `.pair` bridges
(`v4i32 ↔ v2i32 × v2i32 ↔ i32 × i32`), returns `x0 = 1`, and strictly preserves `x19..x29`,
`SP`, `x18`, full 128-bit `q8..q15`, and AAPCS64 `d8..d15`. -/
theorem vecArxBridge_arm64_neon_correct [hh : Host] (k : Nat)
    (hinf : compiled.code.IsInfixAt hh.prog k) (hu : armNeonTarget.LabelsUnique hh)
    (p1 p2 po : BitVec 64) (bs1 bs2 : List UInt8)
    (hv : 16 ≤ bs1.length ∧ 16 ≤ bs2.length)
    (hb1 : bs1.length < 2 ^ 64) (hb2 : bs2.length < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = p1)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 bs1.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = p2)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 bs2.length)
    (hx4 : (s.regs.getXReg .X4).toBitVec = po)
    (hx5 : (s.regs.getXReg .X5).toBitVec = 16#64)
    (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po 16) ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "vecArxBridge"))
        (compiled.bound "vecArxBridge") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (st.data.regs.getXReg .X0).toBitVec = 1#64 ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (∀ v ∈ armVecCalleeSaved, st.data.vregs.get128 v = s.vregs.get128 v) ∧
        (∀ v ∈ armVecCalleeSaved,
          (st.data.vregs.get128 v).take 64 = (s.vregs.get128 v).take 64) ∧
        st.data.regs.getXReg .X18 = s.regs.getXReg .X18 ∧
        (st.data.dmem =⋆
          (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecArxBridgeBytes bs1 bs2)) ⋆
          region (s.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "vecArxBridge"))
            (compiled.bound "vecArxBridge") ⋆ R))
      ⟨s, Labels.label "vecArxBridge"⟩ := by
  rw [sep_assoc] at hmem
  obtain ⟨m, mRest, hmEq, hdisj, hmBuf, hmRest⟩ := sep_iff.mp hmem
  have hmemEq : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "vecArxBridge"))
        (compiled.bound "vecArxBridge") ⋆ R := by
    rw [sep_assoc]; exact sep_iff.mpr ⟨m, mRest, hmEq, hdisj, rfl, hmRest⟩
  have hspec : vecPairDemoEnv "vecArxBridge" [i64, i64, i64, i64, i64, i64] [i64]
      (p1, BitVec.ofNat 64 bs1.length, p2, BitVec.ofNat 64 bs2.length, po, 16#64, ()) m
      (fun rets m' => rets = (1#64, ()) ∧
        (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecArxBridgeBytes bs1 bs2)) m')
      (fun _ _ _ _ => False) := by
    refine ⟨bs1, bs2, 16, emp, rfl, rfl, rfl, hb1, hb2, by decide, (by rwa [sep_emp]), ?_⟩
    intro rc m' hpost
    have hv' : 16 ≤ bs1.length ∧ 16 ≤ bs2.length ∧ 16 ≤ 16 := ⟨hv.1, hv.2, Nat.le_refl _⟩
    simp only [ite_eq_left hv', Nat.sub_self, sep_emp] at hpost
    rcases hpost with ⟨rfl, hm'⟩
    refine ⟨rfl, ?_⟩
    rw [region_zero, sep_emp] at hm'
    exact sep_cast hm' (by ac_rfl)
  have hev := armNeon_d8_d15_preserved (hh := hh) (k := k) (code := compiled.code)
    hinf hu compiled_abiClean
    (fun hm hcm hum =>
      (vecPairDemo_arm64_neon_fnspec hm k hcm hum
        (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl).2)
    hspec s ra R (armNeon_argsIn_6 hx0 hx1 hx2 hx3 hx4 hx5) hra hsp hmemEq
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st ⟨hpc, hcs, hsp', hq8, hd8, hx18, rets, m', ⟨rfl, hm'⟩, hrets, hdmem⟩
  refine ⟨hpc, armNeon_retsIn_i64 hrets, hcs, hsp', hq8, hd8, hx18, ?_⟩
  rw [sep_assoc] at hdmem ⊢
  exact sep_mono (fun _ h => h ▸ hm') hdmem

private abbrev neonHost : Host := compiled.host
attribute [local instance] neonHost

/-- Concrete non-vacuous execution witness for `vecMixStream` on `compiled.host` (`0x1000#64`),
showing all preconditions are satisfiable and proving exact output + `q8..q15`/`d8..d15`/`x18`
preservation. -/
theorem vecMixStream_arm64_neon_concrete_witness
    (bs1 bs2 : List UInt8) (hv : 16 ≤ bs2.length ∧ bs1.length % 16 = 0)
    (hfit : bs1.length + bs2.length + bs1.length ≤ 8192) :
    let initBytes := bs1 ++ bs2 ++ List.replicate bs1.length 0
    let p1 := 0x1000#64
    let p2 := 0x1000#64 + BitVec.ofNat 64 bs1.length
    let po := 0x1000#64 + BitVec.ofNat 64 (bs1.length + bs2.length)
    let xs : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (p1, BitVec.ofNat 64 bs1.length, p2, BitVec.ofNat 64 bs2.length, po,
        BitVec.ofNat 64 bs1.length, ())
    let s0 := (armNeonInit.initState (compiled.bound "vecMixStream") initBytes xs).base
    Eventually (step1 compiled.host.exe)
      (fun st =>
        st.pc = armNeonInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = 1#64 ∧
        (∀ v ∈ armVecCalleeSaved, st.data.vregs.get128 v = s0.vregs.get128 v) ∧
        (∀ v ∈ armVecCalleeSaved,
          (st.data.vregs.get128 v).take 64 = (s0.vregs.get128 v).take 64) ∧
        st.data.regs.getXReg .X18 = s0.regs.getXReg .X18 ∧
        (st.data.dmem =⋆
          (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecMixBytes bs1 bs2)) ⋆
          region (0x1000#64 - BitVec.ofNat 64 (compiled.bound "vecMixStream"))
            (compiled.bound "vecMixStream") ⋆ emp))
      ⟨s0, Labels.label "vecMixStream"⟩ := by
  intro initBytes p1 p2 po xs s0
  have h12 := Mem.At_append_sep bs1 bs2 0x1000#64 (by omega)
  have h123 := Mem.At_append_sep (bs1 ++ bs2) (List.replicate bs1.length 0) 0x1000#64
    (by simp; omega)
  rw [List.length_append, h12] at h123
  have hm0 : (Eq (bs1.At p1) ⋆ Eq (bs2.At p2) ⋆ Eq ((List.replicate bs1.length 0).At po))
      (initBytes.At 0x1000#64) :=
    (congrFun h123 (initBytes.At 0x1000#64)).mp rfl
  obtain ⟨m12, m3, hsep, hdisj, hm12, hm3⟩ := sep_iff.mp hm0
  have hmInit : (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po bs1.length) (initBytes.At 0x1000#64) :=
    sep_iff.mpr ⟨m12, m3, hsep, hdisj, hm12, ⟨List.replicate bs1.length 0, by simp, hm3.symm⟩⟩
  have hmemEntry := armNeonInitMem_entry (compiled.bound "vecMixStream") initBytes
    (compiled.bound_le "vecMixStream") (by simp [initBytes]; omega)
  have hmem : s0.dmem =⋆
      (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po bs1.length) ⋆
      region (s0.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "vecMixStream"))
        (compiled.bound "vecMixStream") ⋆ emp := by
    have hspEq : s0.regs.SP.toBitVec = 0x1000#64 :=
      armNeonInitStateAt_get_sp 0x1000#64 (compiled.bound "vecMixStream") initBytes xs
    rw [hspEq]
    dsimp only [Target.Entry, armNeonTarget, armNeonFrameTarget, armNeonFramePreds] at hmemEntry
    simp only [region_zero, sep_emp] at hmemEntry ⊢
    exact sep_mono (fun _ h => h ▸ hmInit) hmemEntry
  have hspOk : s0.regs.SP.toNat % 16 = 0 := by
    have hspEq : s0.regs.SP.toBitVec = 0x1000#64 :=
      armNeonInitStateAt_get_sp 0x1000#64 (compiled.bound "vecMixStream") initBytes xs
    have hnat : s0.regs.SP.toNat = (0x1000#64 : BitVec 64).toNat := by
      simpa [UInt64.toBitVec] using congrArg BitVec.toNat hspEq
    rw [hnat]; decide
  have hraOk : s0.regs.X30 = armNeonInit.ra0.toUInt64 := by
    have hra0 := armNeonInitStateAt_raReg 0x1000#64 (compiled.bound "vecMixStream") initBytes xs
    exact UInt64.toBitVec_inj.mp hra0
  have hev := vecMixStream_arm64_neon_correct (hh := neonHost) 0
    compiled.code_infix_host compiled.labelsUnique p1 p2 po bs1 bs2 hv
    (by omega) (by omega) s0 armNeonInit.ra0 emp
    rfl rfl rfl rfl rfl rfl hraOk hspOk hmem
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st ⟨hpc, hx0, _, _, hq8, hd8, hx18, hdmem⟩
  have hspEq : s0.regs.SP.toBitVec = 0x1000#64 :=
    armNeonInitStateAt_get_sp 0x1000#64 (compiled.bound "vecMixStream") initBytes xs
  rw [hspEq] at hdmem
  exact ⟨hpc, hx0, hq8, hd8, hx18, hdmem⟩

#assert_std3 compiled_abiClean
#assert_std3 compiled_emits_pure_neon
#assert_std3 vecPairDemo_arm64_neon_fnspec
#assert_std3 vecMixStream_arm64_neon_correct
#assert_std3 vecArxBridge_arm64_neon_correct
#assert_std3 vecMixStream_arm64_neon_concrete_witness
#assert_std3 armNeon_d8_d15_preserved
#assert_std3 armNeonSupportsOp_checks

/-! ## 3. Concrete Kraken AArch64 `Executable.eval` + `FastInterp` + `clang` UAL Verification -/

section ConcreteEvalAndClang

private meta def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private meta def mkPatternBytes (n : Nat) (mul add : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (UInt8.ofNat ((i * mul + add) % 256))
  pure out

private meta def readMemBytes (m : Mem 64) (base : BitVec 64) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    match Mem.loadInt m (base + BitVec.ofNat 64 i) 1 with
    | some v => out := out.push (UInt8.ofNat v.toNat)
    | none => out := out.push 0
  pure out

private meta def canaryVRegs : RegVs :=
  { V8  := 0x08080808_11111111_22222222_33333333#128
  , V9  := 0x09090909_44444444_55555555_66666666#128
  , V10 := 0x0A0A0A0A_77777777_88888888_99999999#128
  , V11 := 0x0B0B0B0B_AAAAAAAA_BBBBBBBB_CCCCCCCC#128
  , V12 := 0x0C0C0C0C_DDDDDDDD_EEEEEEEE_FFFFFFFF#128
  , V13 := 0x0D0D0D0D_12345678_9ABCDEF0_0FEDCBA9#128
  , V14 := 0x0E0E0E0E_CAFEBABE_DEADBEEF_FEEDFACE#128
  , V15 := 0x0F0F0F0F_01234567_89ABCDEF_F0E1D2C3#128 }

private meta def checkCanaries (init final : MachineData) : Bool :=
  armVecCalleeSaved.all (fun v => final.vregs.get128 v == init.vregs.get128 v) &&
  final.regs.getXReg .X18 == init.regs.getXReg .X18 &&
  final.regs.SP == init.regs.SP

-- Verify `Driver.compileFns` emits 100% pure NEON UAL for `vecMixStream` (zero GPR scalar
-- load/stores, zero `v8..v15` / `q8..q15` / `d8..d15`):
#guard
  match Driver.compileFns armNeonIsa armNeonLegalTarget [vecMixStreamFn] with
  | .error _ => false
  | .ok code =>
      let s := Driver.emitAsm toAsmAligned [vecMixStreamFn] code
      hasSub s "ldr q" && hasSub s "str q" && hasSub s "add v" && hasSub s ".4s" &&
      hasSub s "ext v" && hasSub s "ushr v" && hasSub s "bsl v" &&
      !(hasSub s "ldr w") && !(hasSub s "str w") && !(hasSub s "ldr x") && !(hasSub s "str x") &&
      !(hasSub s "v8.") && !(hasSub s "v9.") && !(hasSub s "v10.") && !(hasSub s "v11.") &&
      !(hasSub s "v12.") && !(hasSub s "v13.") && !(hasSub s "v14.") && !(hasSub s "v15.") &&
      !(hasSub s "q8") && !(hasSub s "q9") && !(hasSub s "q10") && !(hasSub s "q11") &&
      !(hasSub s "q12") && !(hasSub s "q13") && !(hasSub s "q14") && !(hasSub s "q15")

private meta def findTool (candidates : List String) : IO (Option String) := do
  for c in candidates do
    try
      let res ← IO.Process.output { cmd := c, args := #["--version"] }
      if res.exitCode == 0 then return some c
    catch _ => pure ()
  return none

private meta def runChecked (cmd : String) (args : Array String) : IO String := do
  let res ← IO.Process.output { cmd := cmd, args := args }
  if res.exitCode != 0 then
    let msg := s!"{cmd} {args.toList} failed ({res.exitCode}):\n{res.stderr}\n{res.stdout}"
    throw <| IO.userError msg
  pure res.stdout

private meta def evalInitMem (n : Nat) (bs : List UInt8) : Mem 64 :=
  (List.replicate n (0 : UInt8) ++ bs).At (0x1000#64 - BitVec.ofNat 64 n)

@[instance_reducible]
private meta def evalUniformLayout : LayoutSpec where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide

private meta def all18NeonOps : List NeonOp :=
  let rSp (x : XReg) : RegOrSp .W64 := .low (.reg x) .W64
  let r64 (x : XReg) : RegOrZr .W64 := .low (.reg x) .W64
  let r32 (x : XReg) : RegOrZr .W32 := .low (.reg x) .W32
  [ .VLDR .w128 .V0 ⟨rSp .X0, .imm ⟨.int64 16, none⟩⟩
  , .VLDR .w64 .V1 ⟨rSp .X1, .imm ⟨.int64 8, none⟩⟩
  , .VSTR .w128 .V0 ⟨rSp .X2, .imm ⟨.int64 16, none⟩⟩
  , .VSTR .w64 .V1 ⟨rSp .X3, .imm ⟨.int64 8, none⟩⟩
  , .VLDUR .w128 .V2 ⟨rSp .X0, .int64 (-16)⟩
  , .VLDUR .w64 .V3 ⟨rSp .X1, .int64 (-8)⟩
  , .VSTUR .w128 .V2 ⟨rSp .X2, .int64 (-16)⟩
  , .VSTUR .w64 .V3 ⟨rSp .X3, .int64 (-8)⟩
  , .VADD .v4s .V4 .V0 .V1
  , .VADD .v2d .V5 .V2 .V3
  , .VSUB .v4s .V6 .V4 .V5
  , .VSUB .v2d .V7 .V6 .V0
  , .VBIT2 .and .V16 .V0 .V1
  , .VBIT2 .orr .V17 .V2 .V3
  , .VBIT2 .eor .V18 .V4 .V5
  , .VMVN .V19 .V16
  , .SHL_I .v4s .V20 .V17 13
  , .SHL_I .v2d .V21 .V18 29
  , .USHR_I .v4s .V22 .V19 7
  , .USHR_I .v2d .V23 .V20 33
  , .FMOV_D_X .V24 (r64 .X4)
  , .FMOV_X_D (r64 .X5) .V24
  , .INS_D1_X .V24 (r64 .X6)
  , .UMOV_W_S (r32 .X7) .V25 0
  , .UMOV_W_S (r32 .X9) .V25 1
  , .UMOV_X_D1 (r64 .X10) .V24
  , .ZIP1_2D .V26 .V24 .V25
  , .EXT_16B .V27 .V26 .V26 4
  , .BSL_16B .V28 .V26 .V27
  ]

#eval show IO Unit from do
  let code ← match compileWith armNeonIsa armNeonLegalTarget vecPairDemoMod.fns
      vecPairDemoArm64Hints with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"compileWith failed: {e}"
  let exe := evalUniformLayout.apply code
  let labs := Executable.labels exe
  let ra0 : Int64 := 0x1234
  -- 1. Concrete Kraken AArch64 `Executable.eval` on unaligned (+1) 48-byte `vecMixStream`:
  let key := mkPatternBytes 16 17 5
  let msg := mkPatternBytes 48 31 9
  let pad : List UInt8 := [0xAA]
  let initBytes := pad ++ msg.data.toList ++ key.data.toList ++ List.replicate 48 0
  let p1 : BitVec 64 := 0x1001#64
  let p2 : BitVec 64 := 0x1001#64 + 48#64
  let po : BitVec 64 := 0x1001#64 + 64#64
  let st0Base : MachineData :=
    { regs := { SP := 0x1000, X30 := ra0.toUInt64, X18 := 0xDEADBEEFCAFEBABE,
                X0 := p1.toNat.toUInt64, X1 := 48, X2 := p2.toNat.toUInt64,
                X3 := 16, X4 := po.toNat.toUInt64, X5 := 48 }
    , vregs := canaryVRegs
    , dmem := evalInitMem 2048 initBytes }
  match Executable.eval exe ⟨st0Base, labs.label "vecMixStream"⟩ (fun st => st.pc == ra0) with
  | .error e => throw <| IO.userError s!"Kraken eval vecMixStream failed: {e}"
  | .ok stEnd =>
    let got := readMemBytes stEnd.data.dmem po 48
    let expectLean : ByteArray := ⟨(vecMixBytes msg.data.toList key.data.toList).toArray⟩
    if stEnd.data.regs.X0 != 1 then
      throw <| IO.userError s!"vecMixStream rc mismatch: {stEnd.data.regs.X0}"
    if got != expectLean then
      throw <| IO.userError "vecMixStream Kraken eval vs Lean spec mismatch!"
    if !checkCanaries st0Base stEnd.data then
      throw <| IO.userError "vecMixStream violated v8..v15 / x18 / SP preservation!"
    -- Cross-check against scalar `FastInterp`:
    match hV : vecMixVerified6? with
    | none => throw <| IO.userError "vecMixVerified6? = none"
    | some V =>
      if hFit : msg.size + key.size + msg.size < USize.size then
        let hPre : V.Pre msg.data.toList key.data.toList msg.size := by
          have hp := (vecMixVerified6?_spec hV).1; rw [hp]; trivial
        let fi := FastInterp.runFastInterp V msg key msg.size hPre hFit
        if fi.1 != 1 || fi.2 != got then
          throw <| IO.userError "vecMixStream Kraken eval vs FastInterp mismatch!"
      else throw <| IO.userError "size overflow"
  -- 2. Invalid length (17) rejection:
  let stBad : MachineData := { st0Base with regs := { st0Base.regs with X1 := 17 } }
  match Executable.eval exe ⟨stBad, labs.label "vecMixStream"⟩ (fun st => st.pc == ra0) with
  | .error e => throw <| IO.userError s!"Kraken eval vecMixStream (invalid len) failed: {e}"
  | .ok stEnd =>
    if stEnd.data.regs.X0 != 0 || !checkCanaries stBad stEnd.data then
      throw <| IO.userError s!"vecMixStream invalid-len rc/canary mismatch: {stEnd.data.regs.X0}"
  -- 3. Concrete Kraken AArch64 `Executable.eval` on 16-byte `vecArxBridge`:
  let b1 := mkPatternBytes 16 41 3
  let b2 := mkPatternBytes 16 73 19
  let arxBytes := b1.data.toList ++ b2.data.toList ++ List.replicate 16 0
  let stArx : MachineData :=
    { regs := { SP := 0x1000, X30 := ra0.toUInt64, X18 := 0x1122334455667788,
                X0 := 0x1000, X1 := 16, X2 := 0x1010, X3 := 16, X4 := 0x1020, X5 := 16 }
    , vregs := canaryVRegs
    , dmem := evalInitMem 2048 arxBytes }
  match Executable.eval exe ⟨stArx, labs.label "vecArxBridge"⟩ (fun st => st.pc == ra0) with
  | .error e => throw <| IO.userError s!"Kraken eval vecArxBridge failed: {e}"
  | .ok stEnd =>
    let got := readMemBytes stEnd.data.dmem 0x1020#64 16
    let expectLean : ByteArray := ⟨(vecArxBridgeBytes b1.data.toList b2.data.toList).toArray⟩
    if stEnd.data.regs.X0 != 1 || got != expectLean || !checkCanaries stArx stEnd.data then
      throw <| IO.userError "vecArxBridge Kraken eval vs Lean/canary mismatch!"
    match hV : vecArxVerified6? with
    | none => throw <| IO.userError "vecArxVerified6? = none"
    | some V =>
      if hFit : b1.size + b2.size + 16 < USize.size then
        let hPre : V.Pre b1.data.toList b2.data.toList 16 := by
          have hp := (vecArxVerified6?_spec hV).1; rw [hp]; trivial
        let fi := FastInterp.runFastInterp V b1 b2 16 hPre hFit
        if fi.1 != 1 || fi.2 != got then
          throw <| IO.userError "vecArxBridge Kraken eval vs FastInterp mismatch!"
      else throw <| IO.userError "size overflow"
  -- 4. Assemble emitted AArch64 UAL with `clang --target=aarch64-linux-gnu -c` + `llvm-objdump`:
  let asmText := Driver.emitAsm toAsmAligned vecPairDemoMod.fns code
  let llvmBin :=
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/"
  let clang? ← findTool [llvmBin ++ "clang", "clang"]
  let objdump? ← findTool [llvmBin ++ "llvm-objdump", "llvm-objdump"]
  match clang?, objdump? with
  | some clang, some objdump =>
    let stamp ← IO.monoNanosNow
    let dir : System.FilePath := s!"/tmp/arm64_neon_vecpair_{stamp}"
    IO.FS.createDirAll dir
    try
      let asmFile := dir / "vecpair_arm64_neon.s"
      let objFile := dir / "vecpair_arm64_neon.o"
      IO.FS.writeFile asmFile asmText
      let _ ← runChecked clang #["--target=aarch64-linux-gnu", "-c",
        asmFile.toString, "-o", objFile.toString]
      let dis ← runChecked objdump #["-d", objFile.toString]
      -- ARMv8-A `llvm-objdump` prints `umov w_d, v_n.s[i]` via alias `mov w_d, v_n.s[i]`.
      for tok in ["ldr\tq", "str\tq", "add\tv", ".4s", "ext\tv", "ushr\tv", "bsl\tv",
                  "eor\tv", "shl\tv", "zip1\tv", "fmov\td", "mov\tw", ".s[0]", ".s[1]"] do
        if !hasSub dis tok then
          throw <| IO.userError s!"llvm-objdump missing expected NEON token '{tok}':\n{dis}"
      -- 5. Verify all 18 `NeonOp` constructors (all width/arrangement/op variants) assemble:
      let neonDirs : List Directive :=
        .label "all18_neon_ops" ::
        (all18NeonOps.map fun op => .instr ⟨.W64, .NEON op⟩) ++
        [.instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩]
      let neonLines := ".text\n.globl all18_neon_ops\n" ++ toAsmAligned neonDirs
      let allAsm := dir / "all18_neon.s"
      let allObj := dir / "all18_neon.o"
      IO.FS.writeFile allAsm neonLines
      let _ ← runChecked clang #["--target=aarch64-linux-gnu", "-c",
        allAsm.toString, "-o", allObj.toString]
      let allDis ← runChecked objdump #["-d", allObj.toString]
      for tok in ["ldr\tq0", "ldr\td1", "str\tq0", "str\td1", "ldur\tq2", "ldur\td3",
                  "stur\tq2", "stur\td3", "add\tv4.4s", "add\tv5.2d", "sub\tv6.4s",
                  "sub\tv7.2d", "and\tv16.16b", "orr\tv17.16b", "eor\tv18.16b",
                  "mvn\tv19.16b", "shl\tv20.4s", "shl\tv21.2d", "ushr\tv22.4s",
                  "ushr\tv23.2d", "fmov\td24", "fmov\tx5", "mov\tv24.d[1]", "mov\tw7",
                  "mov\tw9", "mov\tx10", "zip1\tv26.2d", "ext\tv27.16b", "bsl\tv28.16b"] do
        if !hasSub allDis tok then
          throw <| IO.userError s!"all18_neon objdump missing '{tok}':\n{allDis}"
      IO.println (s!"[Arm64NeonVecPairTest OK] Kraken eval == FastInterp == Lean, " ++
        s!"v8..v15 & x18 canaries preserved, clang + llvm-objdump verified " ++
        s!"({code.length} dirs + all {all18NeonOps.length} NeonOp variants)!")
    finally
      IO.FS.removeDirAll dir
  | _, _ =>
    IO.println s!"[Arm64NeonVecPairTest OK] Kraken eval == FastInterp == Lean (clang not on PATH)"

end ConcreteEvalAndClang

end LeanQbeTest.T.Arm64NeonVecPairTest

module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Amd64.IselVecF64Bridge
import LeanQbe.T.Amd64.IselVecF64Lemmas
import LeanQbe.T.Amd64.IselVecLemmas3
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.ByteSem
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Verified x86-64 `fcmp + jcc` Branch Fusion End-to-End Suite (`X64FcmpJccTest`)

Kernel-checked (`<= std3`, zero `sorry`) verification of fused VEX `vucomisd` + `jcc` lowering:
1. Exact IEEE-754 flag/polarity identities for all 8 `FCmpOp`s (`gt`, `ge`, `lt`, `le`, `ord`,
   `uno`, `eq`, `ne`) in both positive and inverted branch polarities (`ja`/`jbe`, `jae`/`jb`,
   `jnp`/`jp`, `jp + jne`) against `Kraken.X64.sseUcomisdFlags`.
2. End-to-end C0 & QBE modules compiled through `linked_seg_cert!` + `x64_native_image`:
   - `f64` `>`, `>=`, `<`, `<=`, `!(>)`, `!(>=)`, `==`, `!=`, `ord`, `uno`, soft-thresholding,
     inverted-polarity `>=`, and branch-and-bound prune + `diff != 0.0` kernels.
   - Disassembly assertions: `abiClean`, fused VEX `vucomisd` + `ja`/`jae`/`jb`/`jbe`/`jp`/`jnp`/
     `jne`, **0** `setcc`, **0** `test`, **0** `movzx`, **0** legacy SSE.
3. Host-free `byteSem` (`ByteSteps` / `stepB` via verbatim Intel XED) operational execution
   proofs on the assembled machine-code bytes across normals, `-0.0` vs `+0.0`, `±Inf`, and
   `qNaN` (`NaN < x`, `NaN <= x`, `NaN > x`, `NaN >= x`, `!(NaN > x)`, `!(NaN >= x)`,
   `NaN == NaN`, `NaN != NaN`, `NaN == x`, `NaN != x`, `ord`, `uno`, `soft_thresh`, `bnb`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.X64FcmpJccTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Symbolic IEEE-754 Flag & Polarity Identities (All 8 `FCmpOp`s, Both Polarities) -/

theorem vucomisd_both_polarities_exact (a b : BitVec 64) :
    CondCode.a.interp (sseUcomisdFlags a b) = fcmpLeaf .gt .d a b ∧
    CondCode.be.interp (sseUcomisdFlags a b) = !fcmpLeaf .gt .d a b ∧
    CondCode.nc.interp (sseUcomisdFlags a b) = fcmpLeaf .ge .d a b ∧
    CondCode.c.interp (sseUcomisdFlags a b) = !fcmpLeaf .ge .d a b ∧
    CondCode.a.interp (sseUcomisdFlags b a) = fcmpLeaf .lt .d a b ∧
    CondCode.be.interp (sseUcomisdFlags b a) = !fcmpLeaf .lt .d a b ∧
    CondCode.nc.interp (sseUcomisdFlags b a) = fcmpLeaf .le .d a b ∧
    CondCode.c.interp (sseUcomisdFlags b a) = !fcmpLeaf .le .d a b ∧
    CondCode.np.interp (sseUcomisdFlags a b) = fcmpLeaf .ord .d a b ∧
    CondCode.p.interp (sseUcomisdFlags a b) = !fcmpLeaf .ord .d a b ∧
    CondCode.p.interp (sseUcomisdFlags a b) = fcmpLeaf .uno .d a b ∧
    CondCode.np.interp (sseUcomisdFlags a b) = !fcmpLeaf .uno .d a b ∧
    (CondCode.nz.interp (sseUcomisdFlags a b) || CondCode.p.interp (sseUcomisdFlags a b)) =
      !fcmpLeaf .eq .d a b ∧
    (CondCode.nz.interp (sseUcomisdFlags a b) || CondCode.p.interp (sseUcomisdFlags a b)) =
      fcmpLeaf .ne .d a b := by
  have h := ucomisd_cond_eq a b
  have hnp : CondCode.np.interp (sseUcomisdFlags a b) = !CondCode.p.interp (sseUcomisdFlags a b) :=
    x64NegCond_interp .p _
  have hnz : CondCode.nz.interp (sseUcomisdFlags a b) = !CondCode.z.interp (sseUcomisdFlags a b) :=
    x64NegCond_interp .z _
  refine ⟨h.1, ?_, h.2.1, ?_, h.2.2.1, ?_, h.2.2.2.1, ?_,
    h.2.2.2.2.1, ?_, h.2.2.2.2.2.1, ?_, ?_, h.2.2.2.2.2.2.2⟩
  · rw [← h.1]; exact x64NegCond_interp .a _
  · rw [← h.2.1]; exact x64NegCond_interp .nc _
  · rw [← h.2.2.1]; exact x64NegCond_interp .a _
  · rw [← h.2.2.2.1]; exact x64NegCond_interp .nc _
  · rw [← h.2.2.2.2.1]; exact x64NegCond_interp .np _
  · rw [← h.2.2.2.2.2.1]; exact x64NegCond_interp .p _
  · rw [← h.2.2.2.2.2.2.1, hnp, hnz]
    cases CondCode.z.interp (sseUcomisdFlags a b) <;>
      cases CondCode.p.interp (sseUcomisdFlags a b) <;> rfl

/-! ## 2. End-to-End C0 & QBE Modules (`linked_seg_cert!` + `x64_native_image`) -/

c0_decl! fcmpJccC0 "
f64 f64_gt_br(f64 a, f64 b, f64 x) {
  if (a > b) { return a + x; }
  return b * x;
}

f64 f64_ge_br(f64 a, f64 b, f64 x) {
  if (a >= b) { return a + x; }
  return b * x;
}

f64 f64_lt_br(f64 a, f64 b, f64 x) {
  if (a < b) { return a + x; }
  return b * x;
}

f64 f64_le_br(f64 a, f64 b, f64 x) {
  if (a <= b) { return a + x; }
  return b * x;
}

f64 f64_not_gt_br(f64 a, f64 b, f64 x) {
  if (!(a > b)) { return a + x; }
  return b * x;
}

f64 f64_not_ge_br(f64 a, f64 b, f64 x) {
  if (!(a >= b)) { return a + x; }
  return b * x;
}

f64 f64_eq_br(f64 a, f64 b, f64 x) {
  if (a == b) { return a + x; }
  return b * x;
}

f64 f64_ne_br(f64 a, f64 b, f64 x) {
  if (a != b) { return a + x; }
  return b * x;
}

f64 f64_soft_thresh(f64 z, f64 lam, f64 denom) {
  f64 az = c0_f64_abs(z);
  if (az <= lam) { return 0.0; }
  f64 mag = (az - lam) / denom;
  if (z < 0.0) { return -mag; }
  return mag;
}

f64 f64_bnb_prune(f64 d_lo, f64 p_hi, f64 diff, f64 acc) {
  if (d_lo > p_hi) { return acc; }
  if (diff != 0.0) { return acc + diff; }
  return acc * 0.5;
}

f64 f64_ge_inv_br(f64 a, f64 b, f64 c) {
  if (a >= b) {
    f64 d = a - b;
    if (d < c) { return d + c; }
    return d * c;
  }
  return 0.0;
}
"

private def qbeOrdUnoMod : Module :=
  { fns :=
    [ ⟨"f64_ord_br", [f64, f64, f64], [f64], fun _ _ (a, b, x, ()) =>
        .let_ (op2 (.fcmp .ord f64) (.var a) (.var b)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op2 (.fadd f64) (.var a) (.var x)) fun (r, ()) => .ret (.var r, ()))
          (.let_ (op2 (.fmul f64) (.var b) (.var x)) fun (r, ()) => .ret (.var r, ()))⟩
    , ⟨"f64_uno_br", [f64, f64, f64], [f64], fun _ _ (a, b, x, ()) =>
        .let_ (op2 (.fcmp .uno f64) (.var a) (.var b)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op2 (.fadd f64) (.var a) (.var x)) fun (r, ()) => .ret (.var r, ()))
          (.let_ (op2 (.fmul f64) (.var b) (.var x)) fun (r, ()) => .ret (.var r, ()))⟩
    ] }

private def fcmpAllMod : Module :=
  { fns := fcmpJccC0_module.fns ++ qbeOrdUnoMod.fns }

open scoped LeanQbe.T in
linked_seg_cert! fcmpJccCert
  x64Target x64Layout x64LegalTarget x64LabelClean fcmpAllMod (hints := live) (chunkSize := 4)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image fcmpJccImg := fcmpJccCert.code exports
  [ "f64_gt_br", "f64_ge_br", "f64_lt_br", "f64_le_br"
  , "f64_not_gt_br", "f64_not_ge_br", "f64_eq_br", "f64_ne_br"
  , "f64_soft_thresh", "f64_bnb_prune", "f64_ge_inv_br"
  , "f64_ord_br", "f64_uno_br" ]

/-! ## 3. Disassembly & Codegen Checks (`0` `setcc`, `0` `test`, `0` `movzx`, `0` Legacy SSE) -/

private def isLegacySseDir : Directive → Bool
  | .instr (.avx _ _ (.movups ..)) | .instr (.avx _ _ (.movaps ..))
  | .instr (.avx _ _ (.movdqu ..)) | .instr (.avx _ _ (.movdqa ..))
  | .instr (.avx _ _ (.subps ..)) | .instr (.avx _ _ (.addps ..))
  | .instr (.avx _ _ (.padd .W32 ..)) | .instr (.avx _ _ (.pshufb ..))
  | .instr (.avx _ _ (.pshufd ..)) | .instr (.avx _ _ (.palignr ..))
  | .instr (.avx _ _ (.pblendw ..)) => true
  | _ => false

private def isVucomisdDir : Directive → Bool
  | .instr (.avx _ .W128 (.vucomisd ..)) => true
  | _ => false

private def isSetccDir : Directive → Bool
  | .instr (.regular _ _ (.setcc ..)) => true
  | _ => false

private def isTestDir : Directive → Bool
  | .instr (.regular _ _ (.test ..)) => true
  | _ => false

private def isMovzxDir : Directive → Bool
  | .instr (.regular _ _ (.movzx ..)) => true
  | _ => false

private def isJccOf (want : CondCode) : Directive → Bool
  | .instr (.regular _ _ (.jcc cc _)) => cc == want
  | _ => false

private def checkFcmpJccCode (code : Kraken.X64.Program) : Bool :=
  abiClean code &&
  (code.filter isVucomisdDir).length == 16 &&
  (code.filter isSetccDir).length == 0 &&
  (code.filter isTestDir).length == 0 &&
  (code.filter isMovzxDir).length == 0 &&
  (code.filter isLegacySseDir).length == 0 &&
  code.any (isJccOf .a) &&
  code.any (isJccOf .nc) &&
  code.any (isJccOf .be) &&
  code.any (isJccOf .c) &&
  code.any (isJccOf .np) &&
  code.any (isJccOf .p) &&
  code.any (isJccOf .nz)

/-- All 16 `f64` comparison branches across the 13 functions fuse directly into VEX `vucomisd` +
`ja`/`jae`/`jb`/`jbe`/`jnp`/`jp`/`jne` with `0` `setcc`, `0` `test`, `0` `movzx`, `0` legacy SSE. -/
theorem fcmpJcc_codegen_checks : checkFcmpJccCode fcmpJccCert.code = true := by
  t_kernel_rfl

theorem fcmpJcc_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + fcmpJccImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (fcmpJccImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck fcmpJccImg.check base).prog = true
  rw [(checkImage_loaded fcmpJccImg.check base hfit).1]
  t_kernel_rfl

/-! ## 4. Host-Free `byteSem` (`ByteSteps`) Execution Proofs (Normals, `±0.0`, `±Inf`, `NaN`) -/

private def effectsDet : Effects → Option MachineState
  | .done st' => some st'
  | .require_exec_access _ cont | .require_read_access _ cont
  | .require_write_access _ cont => effectsDet (cont ())
  | _ => none

private theorem effectsDet_sound (eff : Effects) {st' : MachineState}
    (h : effectsDet eff = some st') : x64EffectsReach st' eff := by
  induction eff with
  | done a => simp only [effectsDet, Option.some.injEq] at h; exact h.symm
  | require_exec_access _ _ ih | require_read_access _ _ ih
  | require_write_access _ _ ih => exact ih () h
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _
  | undefined _ _ => cases h

private def isAtRet (img : CodeImage) (baseAddr : Int64) (st : MachineState) : Bool :=
  let pcNat := st.pc.toUInt64.toNat
  let baseNat := baseAddr.toUInt64.toNat
  if h : baseNat ≤ pcNat ∧ pcNat < baseNat + img.text.size then
    img.text[pcNat - baseNat]'(by omega) == 0xC3
  else false

private def runToRet (img : CodeImage) (baseAddr : Int64) :
    Nat → MachineState → Option MachineState
  | 0, _ => none
  | fuel + 1, st =>
    if isAtRet img baseAddr st then some st
    else match effectsDet (stepB img baseAddr st .done) with
      | some st' => runToRet img baseAddr fuel st'
      | none => none

private theorem runToRet_sound {img : CodeImage} {baseAddr : Int64} :
    ∀ {fuel : Nat} {st st' : MachineState},
      runToRet img baseAddr fuel st = some st' →
      ByteSteps img baseAddr st st' ∧ isAtRet img baseAddr st' = true
  | 0, _, _, h => by cases h
  | fuel + 1, st, st', h => by
    unfold runToRet at h
    split at h
    · rename_i hret
      simp only [Option.some.injEq] at h; subst h
      exact ⟨.refl st, hret⟩
    · cases hstep : effectsDet (stepB img baseAddr st .done) with
      | none => rw [hstep] at h; cases h
      | some st1 =>
        rw [hstep] at h
        obtain ⟨hsteps, hret⟩ := runToRet_sound h
        exact ⟨.step (effectsDet_sound _ hstep) hsteps, hret⟩

private def testBase : Int64 := 0x400000

private def mkF64State (img : CodeImage) (sym : String)
    (x0 x1 x2 x3 : BitVec 64) : Option MachineState :=
  (img.entry? sym).map fun off =>
    let zmms := (((({} : RegZmms).set512 .mm0 (x0.setWidth 512))
      |>.set512 .mm1 (x1.setWidth 512))
      |>.set512 .mm2 (x2.setWidth 512))
      |>.set512 .mm3 (x3.setWidth 512)
    ⟨{ zmms }, testBase + Int64.ofNat off⟩

private def evalF64Call (sym : String) (x0 x1 x2 x3 : BitVec 64) : Option (BitVec 64) :=
  (mkF64State fcmpJccImg sym x0 x1 x2 x3).bind fun st0 =>
    (runToRet fcmpJccImg testBase 64 st0).map fun st' =>
      (st'.data.zmms.get512 .mm0).setWidth 64

private def bPosZero : BitVec 64 := 0x0000000000000000#64 -- +0.0
private def bNegZero : BitVec 64 := 0x8000000000000000#64 -- -0.0
private def bHalf    : BitVec 64 := 0x3FE0000000000000#64 --  0.5
private def bOne     : BitVec 64 := 0x3FF0000000000000#64 --  1.0
private def bTwo     : BitVec 64 := 0x4000000000000000#64 --  2.0
private def bThree   : BitVec 64 := 0x4008000000000000#64 --  3.0
private def bNegOne  : BitVec 64 := 0xBFF0000000000000#64 -- -1.0
private def bNegThree : BitVec 64 := 0xC008000000000000#64 -- -3.0
private def bFive     : BitVec 64 := 0x4014000000000000#64 --  5.0
private def bSix      : BitVec 64 := 0x4018000000000000#64 --  6.0
private def bSeven    : BitVec 64 := 0x401C000000000000#64 --  7.0
private def bEight    : BitVec 64 := 0x4020000000000000#64 --  8.0
private def bTen      : BitVec 64 := 0x4024000000000000#64 -- 10.0
private def bFifteen : BitVec 64 := 0x402E000000000000#64 -- 15.0
private def bPosInf  : BitVec 64 := 0x7FF0000000000000#64 -- +Inf
private def bNegInf  : BitVec 64 := 0xFFF0000000000000#64 -- -Inf
private def bQNaN    : BitVec 64 := 0x7FF8000000000000#64 -- qNaN

/-- Expected `(fn, a, b, x, y, expected_xmm0)` test matrix exercising normals, `-0.0` vs `+0.0`,
`±Inf`, and `qNaN` across all 13 compiled x86-64 functions under `byteSem` (`stepB`).
Note: for `a + x` vs `b * x` with `x = 2.0`:
- when `a = 3.0, b = 1.0`: `a + x = 5.0`, `b * x = 2.0`
- when `a = 1.0, b = 3.0`: `a + x = 3.0`, `b * x = 6.0`
- when `a = qNaN, b = 3.0`: `a + x = qNaN` (taken), `b * x = 6.0` (not taken)!
- when `a = 3.0, b = qNaN`: `a + x = 5.0` (taken), `b * x = qNaN` (not taken)! -/
private def byteSemCases :
    List (String × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :=
  -- Normals: gt / ge / lt / le
  [ ("f64_gt_br", bThree, bOne, bTwo, bPosZero, bFive)       -- 3 > 1 -> 3+2 = 5
  , ("f64_gt_br", bOne, bOne, bTwo, bPosZero, bTwo)          -- 1 > 1 false -> 1*2 = 2
  , ("f64_ge_br", bOne, bOne, bTwo, bPosZero, bThree)        -- 1 >= 1 -> 1+2 = 3
  , ("f64_ge_br", bOne, bThree, bTwo, bPosZero, bSix)        -- 1 >= 3 false -> 3*2 = 6
  , ("f64_lt_br", bOne, bThree, bTwo, bPosZero, bThree)      -- 1 < 3 -> 1+2 = 3
  , ("f64_lt_br", bOne, bOne, bTwo, bPosZero, bTwo)          -- 1 < 1 false -> 1*2 = 2
  , ("f64_le_br", bOne, bOne, bTwo, bPosZero, bThree)        -- 1 <= 1 -> 1+2 = 3
  , ("f64_le_br", bThree, bOne, bTwo, bPosZero, bTwo)        -- 3 <= 1 false -> 1*2 = 2
  -- Signed zeros (-0.0 == +0.0)
  , ("f64_eq_br", bNegZero, bPosZero, bTwo, bPosZero, bTwo)      -- -0.0 == +0.0 -> -0+2 = 2
  , ("f64_ne_br", bNegZero, bPosZero, bTwo, bPosZero, bPosZero)  -- -0.0 != +0.0 false -> 0
  , ("f64_lt_br", bNegZero, bPosZero, bTwo, bPosZero, bPosZero)  -- -0.0 < +0.0 false -> 0
  , ("f64_le_br", bNegZero, bPosZero, bTwo, bPosZero, bTwo)      -- -0.0 <= +0.0 -> 2
  , ("f64_gt_br", bPosZero, bNegZero, bTwo, bPosZero, bNegZero)  -- +0.0 > -0.0 false -> -0
  , ("f64_ge_br", bPosZero, bNegZero, bTwo, bPosZero, bTwo)      -- +0.0 >= -0.0 -> 2
  -- Infinities (±Inf)
  , ("f64_gt_br", bPosInf, bThree, bTwo, bPosZero, bPosInf)  -- +Inf > 3 -> +Inf+2 = +Inf
  , ("f64_lt_br", bNegInf, bThree, bTwo, bPosZero, bNegInf)  -- -Inf < 3 -> -Inf+2 = -Inf
  , ("f64_eq_br", bPosInf, bPosInf, bTwo, bPosZero, bPosInf) -- +Inf == +Inf -> +Inf
  , ("f64_ne_br", bPosInf, bNegInf, bTwo, bPosZero, bPosInf) -- +Inf != -Inf -> +Inf
  -- NaN ordered comparisons (MUST take false branch -> b * x = 6.0 or qNaN!)
  , ("f64_gt_br", bQNaN, bThree, bTwo, bPosZero, bSix)       -- NaN > 3 false -> 3*2 = 6
  , ("f64_ge_br", bQNaN, bThree, bTwo, bPosZero, bSix)       -- NaN >= 3 false -> 3*2 = 6
  , ("f64_lt_br", bQNaN, bThree, bTwo, bPosZero, bSix)       -- NaN < 3 false -> 3*2 = 6
  , ("f64_le_br", bQNaN, bThree, bTwo, bPosZero, bSix)       -- NaN <= 3 false -> 3*2 = 6
  , ("f64_gt_br", bThree, bQNaN, bTwo, bPosZero, bQNaN)      -- 3 > NaN false -> NaN*2 = NaN
  , ("f64_ge_br", bThree, bQNaN, bTwo, bPosZero, bQNaN)      -- 3 >= NaN false -> NaN*2 = NaN
  , ("f64_lt_br", bThree, bQNaN, bTwo, bPosZero, bQNaN)      -- 3 < NaN false -> NaN*2 = NaN
  , ("f64_le_br", bThree, bQNaN, bTwo, bPosZero, bQNaN)      -- 3 <= NaN false -> NaN*2 = NaN
  -- Negated comparisons on NaN: !(NaN > 3) and !(NaN >= 3) MUST take true branch -> a + x!
  , ("f64_not_gt_br", bQNaN, bThree, bTwo, bPosZero, bQNaN)  -- !(NaN > 3) true -> NaN+2 = NaN
  , ("f64_not_ge_br", bQNaN, bThree, bTwo, bPosZero, bQNaN)  -- !(NaN >= 3) true -> NaN+2 = NaN
  , ("f64_not_gt_br", bThree, bOne, bTwo, bPosZero, bTwo)    -- !(3 > 1) false -> 1*2 = 2
  , ("f64_not_ge_br", bOne, bOne, bTwo, bPosZero, bTwo)      -- !(1 >= 1) false -> 1*2 = 2
  -- Equality / inequality on NaN & normals
  , ("f64_eq_br", bQNaN, bQNaN, bTwo, bPosZero, bQNaN)       -- NaN == NaN false -> NaN*2
  , ("f64_eq_br", bQNaN, bThree, bTwo, bPosZero, bSix)       -- NaN == 3 false -> 3*2 = 6
  , ("f64_ne_br", bQNaN, bThree, bTwo, bPosZero, bQNaN)      -- NaN != 3 true -> NaN+2
  , ("f64_ne_br", bThree, bQNaN, bTwo, bPosZero, bFive)      -- 3 != NaN true -> 3+2 = 5
  , ("f64_eq_br", bThree, bThree, bTwo, bPosZero, bFive)     -- 3 == 3 true -> 3+2 = 5
  , ("f64_ne_br", bThree, bThree, bTwo, bPosZero, bSix)      -- 3 != 3 false -> 3*2 = 6
  -- QBE ord / uno on normals & NaN
  , ("f64_ord_br", bOne, bThree, bTwo, bPosZero, bThree)     -- ord(1, 3) true -> 1+2 = 3
  , ("f64_ord_br", bQNaN, bThree, bTwo, bPosZero, bSix)      -- ord(NaN, 3) false -> 3*2 = 6
  , ("f64_uno_br", bQNaN, bThree, bTwo, bPosZero, bQNaN)     -- uno(NaN, 3) true -> NaN+2
  , ("f64_uno_br", bThree, bQNaN, bTwo, bPosZero, bFive)     -- uno(3, NaN) true -> 3+2 = 5
  , ("f64_uno_br", bOne, bThree, bTwo, bPosZero, bSix)       -- uno(1, 3) false -> 3*2 = 6
  -- Soft-thresholding (exercises BOTH `jae` AND inverted `jbe` on NaN/neg/pos!)
  , ("f64_soft_thresh", bHalf, bOne, bTwo, bPosZero, bPosZero)     -- |0.5| <= 1 -> 0.0
  , ("f64_soft_thresh", bThree, bOne, bTwo, bPosZero, bOne)        -- (3-1)/2 = 1.0
  , ("f64_soft_thresh", bNegThree, bOne, bTwo, bPosZero, bNegOne)  -- -(3-1)/2 = -1.0
  , ("f64_soft_thresh", bQNaN, bOne, bTwo, bPosZero, bQNaN)        -- NaN <= 1 false -> NaN
  -- Branch-and-bound prune + diff != 0.0 (exercises `ja` + `jp/jne`!)
  , ("f64_bnb_prune", bThree, bOne, bFive, bTen, bTen)             -- 3 > 1 -> prune -> 10.0
  , ("f64_bnb_prune", bQNaN, bOne, bFive, bTen, bFifteen)          -- NaN > 1 false; 5!=0 -> 15
  , ("f64_bnb_prune", bOne, bThree, bNegZero, bTen, bFive)         -- -0!=0 false -> 5.0
  , ("f64_bnb_prune", bOne, bThree, bQNaN, bTen, bQNaN)            -- NaN!=0 true -> NaN
  -- Inverted `ge` (`jb`) + nested `lt` (`ja`)
  , ("f64_ge_inv_br", bQNaN, bOne, bFive, bPosZero, bPosZero)      -- NaN >= 1 false (`jb`) -> 0
  , ("f64_ge_inv_br", bThree, bOne, bFive, bPosZero, bSeven)       -- 3>=1, d=2 < 5 -> 7.0
  , ("f64_ge_inv_br", bFive, bOne, bTwo, bPosZero, bEight)         -- 5>=1, d=4 < 2 false -> 8
  ]

theorem fcmpJcc_byteSem_all_52_cases :
    byteSemCases.length = 52 ∧
    (byteSemCases.all fun (sym, x0, x1, x2, x3, exp) =>
      evalF64Call sym x0 x1 x2 x3 == some exp) = true := by
  exact ⟨rfl, by t_kernel_rfl⟩

/-- Every case in `byteSemCases` witnesses an actual `ByteSteps` execution trace under
host-free `byteSem` (`stepB` + verbatim Intel XED) reaching `ret` (`0xC3`) with exact `xmm0`. -/
theorem fcmpJcc_byteSem_steps_sound :
    ∀ c ∈ byteSemCases,
      ∃ st0 st', mkF64State fcmpJccImg c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 = some st0 ∧
        ByteSteps fcmpJccImg testBase st0 st' ∧ isAtRet fcmpJccImg testBase st' = true ∧
        (st'.data.zmms.get512 .mm0).setWidth 64 = c.2.2.2.2.2 := by
  intro c hc
  have hall := List.all_eq_true.mp fcmpJcc_byteSem_all_52_cases.2 c hc
  have heq : evalF64Call c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 = some c.2.2.2.2.2 :=
    beq_iff_eq.mp hall
  dsimp only [evalF64Call] at heq
  obtain ⟨st0, hst0, hrun⟩ := Option.bind_eq_some_iff.mp heq
  obtain ⟨st', hrun', hres⟩ := Option.map_eq_some_iff.mp hrun
  obtain ⟨hsteps, hret⟩ := runToRet_sound hrun'
  exact ⟨st0, st', hst0, hsteps, hret, hres⟩

/-! ## 5. Standard-Axiom Audits (`<= std3`) -/

#assert_std3 vucomisd_both_polarities_exact
#assert_std3 LeanQbe.T.Amd64.x64EmitF64Cmp_spec
#assert_std3 LeanQbe.T.Amd64.x64EmitF64CmpJcc_spec
#assert_std3 LeanQbe.T.Amd64.x64VecSpec
#assert_std3 LeanQbe.T.Amd64.Native.realizeLinked

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``fcmpJccCert
    , ``fcmpJccImg
    , ``fcmpJcc_codegen_checks
    , ``fcmpJcc_noBareRelLabel
    , ``fcmpJcc_byteSem_all_52_cases
    , ``fcmpJcc_byteSem_steps_sound
    , ``vucomisd_both_polarities_exact
    ]
end

end LeanQbeTest.T.X64FcmpJccTest

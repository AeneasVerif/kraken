/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf
public import LeanQbe.T.AsmV2.Elf64Sound
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.MemLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Single-File Native `byteSemRoRel` / `byteSem` Packaging & Interface-Satisfiability Bridge

100% architecture-free (`0` `Amd64` / `Arm64` / `Kraken.X64` / `Kraken.AArch64` imports, `0`
`sorry`, `0` custom axioms, `100% <= std3`) native packaging layer connecting:
- `SingleFile/{Decode,Kernel}.lean` (zero-`UpstreamEnv` single-file `c0++1` kernel, position-
  independent flat `LKSF` binary decoder, in-arena Mode-V hook init, and 5-stage acyclic DAG),
- `SingleFile/{Wp,Wp2,WpDecode}.lean` (100% FrameCalc V2.10 `wpRoInd` coverage for all single-file
  glue functions, direct local-`LkEnv` proof-gate/pin-verifier/decoder WPs, loop soundness
  induction `lkSfDeclLoopSpec_sound_{bounded,unbounded}`, and `upstream_env = 0`),
- `DirectCertGen` / `LinkedCertSccTables` / `AsmV2.Elf64Sound` (5-stage compiled DAG & ELF64),
- **`QbeCallSpecRoAt` / `RealizationRoAt` (`RoPortable.lean`)** — the exact relocated SLRO +
  `fnAddr` + `callInd` realization contract matching `Amd64.Native.realizeGenStratified` and
  `Arm64.Native.realizeGenStratified` (`Amd64.Native.byteSemRoRel` / `Arm64.Native.byteSemRoRel`),
- `NativeSem` / `CodeImage.Spec` and `Accel.JitWp.JitWpBackend`
  (`JitWpX64.jitWpX64Backend` & `JitWpA64.jitWpA64Backend`),
- `Spec/Consistency` & `Spec/CallSafeAdequacy` (bounded `Sort 0..8` with `0` extra hypotheses
  beyond `std3`, and unbounded `∀ u` parameterized ONLY by `H : OmegaInaccessible`).

## Candid Scope Separation (Track E6 vs. Wave 4f-1)
- **Proved in this file (`<= std3`, `#assert_std3`)**:
  1. Exact 6-arg position-independent native ABIs (`lkSfArenaAbi`, `lkSfArenaAbiModeV`) for
     `lk_sf_check_arena_native(slab_ptr, slab_len, file_ptr, file_len, trusted_mv_ptr,
     out_hits_ptr)` enforcing strict trusted-pin input separation (`LkSfArenaModeVDom`):
     `ins[0]` carries ONLY the untrusted `LKSF` declaration stream (`0` host ptrs, `0` Mode-V
     fields), while `ins[1]` (`trusted_mv_ptr := .ptr 1`) carries the separate caller-owned
     read-only `LKMV` trusted Mode-V heads/pins buffer, and exact `u64 hits` is written at
     offset `0` of dedicated 8-byte `scratch[1]`.
  2. Real `QbeCallSpecRoAt` / `RealizationRoAt` bridge (`qbeCallSpecRoAt_of_lkSfArenaWp`,
     `LkSingleFileWpCertBundleRoAt`, `LkSingleFileNativeCertRoAt`,
     `LkSingleFileDualWitnessCertRoAt`) matching `T.FnSpecGen host (some ro) ...` for the 5-stage
     cyclic + `fnAddr` + `callInd` single-file kernel!
  3. Master unconditional native soundness theorems over `RoNativeSem` (`byteSemRoRel`) and
     `NativeSem` (`byteSem`), plus strengthened dual-witness theorems coupling `B.sem = sem`,
     `B.compileMod progCopyXor`, `W.entry = lkSfArenaEntrySym`, `W.declsOf W.insPlain ≠ []`, and
     unconditional `e'.constants stdFalseName = some ⟨0, .sort .zero⟩` + `False` unprovability!
  4. **Abstract-Model Interface-Satisfiability Witnesses**
     (`nv_lkSingleFile_{x64,arm64}{,_roAt}_interface_satisfiable_abstractModel`): construct a
     1-byte model `CodeImage`/`RoCodeImage` and abstract model semantics to verify with `0`
     assumptions beyond `std3` that all contract hypotheses are jointly consistent and non-vacuous.
- **Explicitly deferred to Wave 4f-1**:
  Closed compilation and end-to-end realization of `lkSfFullMod` / `lkSfFullSwarMod` onto real
  x86-64 / AArch64 machine code executed under real `Amd64.Native.byteSemRoRel` /
  `Arm64.Native.byteSemRoRel`! The abstract-model witnesses below do **NOT** execute real
  `Amd64.Native.byteSem{,RoRel}` or `Arm64.Native.byteSem{,RoRel}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge

open _root_.Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.ByteSemBridge leaked arch imports: {arch.toList}"

public section

/-! ## 1. Canonical 6-Arg Position-Independent Single-File Native ABIs (`Plain` & `Mode-V`) -/

/-- Canonical exported single-file native arena entrypoint (`lk_sf_check_arena_native`). -/
@[expose] def lkSfArenaEntrySym : String := "lk_sf_check_arena_native"

/-- Canonical exported single-file file-from-empty native entrypoint. -/
@[expose] def lkSfFileEntrySym : String := "lk_sf_check_file_native"

/-- Canonical exported single-file decl-sequence native entrypoint. -/
@[expose] def lkSfDeclsEntrySym : String := "lk_sf_check_decls_native"

/-- Plain single-file `NativeAbi` for `lk_sf_check_arena_native` (`ins := #[fileBytes]`):
- Arg 0: `slab_ptr` (`scratch[0]`, size `slabLen ≥ 4096`)
- Arg 1: `slab_len` (`slabLen`)
- Arg 2: `file_ptr` (`ins[0]`, untrusted flat `LKSF` declaration stream — ZERO host pointers!)
- Arg 3: `file_len` (`ins[0].length`)
- Arg 4: `trusted_mv_ptr` (`0` = plain non-accelerated mode, `hooks == NULL`)
- Arg 5: `out_hits_ptr` (`0` = unused). -/
@[expose] def lkSfArenaAbi (slabLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .scratchLen 0, .ptr 0, .len 0, .imm 0, .imm 0]
    #[slabLen]
    #[]

/-- Live Mode-V `NativeAbi` for the **EXACT SAME** `lk_sf_check_arena_native` entrypoint
(`ins := #[fileBytes, trustedMvBytes]`), strictly separating untrusted declarations (`ins[0]`)
from caller-owned trusted Mode-V heads & pins (`ins[1]`):
- Arg 0..1: `slab_ptr`, `slab_len` (`scratch[0]`)
- Arg 2..3: `file_ptr`, `file_len` (`ins[0]`, untrusted flat `LKSF` declaration stream ONLY)
- Arg 4: `trusted_mv_ptr = .ptr 1` (`ins[1]`, separate caller-owned read-only `LKMV` buffer
  prefixed by 8-byte LE `total_len` + `LKMV` magic + trusted heads/pins; NEVER read from `ins[0]`!)
- Arg 5: `out_hits_ptr = .scratchPtr 1` (dedicated 8-byte output scratch buffer — exact `u64 hits`
  is written directly at **offset 0** and read back via `outs := #[(1, 8)]`!). -/
@[expose] def lkSfArenaAbiModeV (slabLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .scratchLen 0, .ptr 0, .len 0, .ptr 1, .scratchPtr 1]
    #[slabLen, 8]
    #[(1, 8)]

/-- Decode an 8-byte little-endian `u64` counter (e.g. `hooks->hits` at offset `0` of
`out_hits_ptr`) from a byte list. -/
@[expose] def decodeU64LE (bs : List UInt8) : Nat :=
  (bs.take 8).foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Encode a `Nat` into an 8-byte little-endian list (for `out_hits_ptr` scratch output). -/
@[expose] def encodeU64LE (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256)
  , UInt8.ofNat ((n / 4294967296) % 256)
  , UInt8.ofNat ((n / 1099511627776) % 256)
  , UInt8.ofNat ((n / 281474976710656) % 256)
  , UInt8.ofNat ((n / 72057594037927936) % 256) ]

/-- Extract the machine-observed Mode-V live hit counter (`*out_hits_ptr`) from `obs.outs[0]`. -/
@[expose] def decodeModeVHits (obs : NativeObs) : Nat :=
  match obs.outs[0]? with
  | some bs => decodeU64LE bs
  | none => 0

theorem decodeU64LE_encodeU64LE_one : decodeU64LE (encodeU64LE 1) = 1 := rfl

theorem lkSfArenaAbi_scratchWellFormed (slabLen : Nat) :
    (lkSfArenaAbi slabLen).scratchWellFormed = true := rfl

theorem lkSfArenaAbiModeV_scratchWellFormed (slabLen : Nat) :
    (lkSfArenaAbiModeV slabLen).scratchWellFormed = true := rfl

theorem lkSfArenaAbi_wellFormed_one (slabLen : Nat) :
    (lkSfArenaAbi slabLen).wellFormed 1 = true := rfl

theorem lkSfArenaAbiModeV_wellFormed_two (slabLen : Nat) :
    (lkSfArenaAbiModeV slabLen).wellFormed 2 = true := rfl

/-- Decidable single-file arena input domain guard (`nativeArenaDom` + minimum `4096`-byte runtime
slab). -/
@[expose] def lkSfArenaDom (abi : NativeAbi) (slabLen : Nat) (extra : NativeDom) : NativeDom :=
  fun ins => nativeArenaDom abi maxNativeArenaBytes ins && decide (4096 ≤ slabLen) && extra ins

/-- Decidable Mode-V single-file arena input domain guard (`LkSfArenaModeVDom`) enforcing strict
**trusted-pin input separation**:
- `ins[0]` is the untrusted flat `LKSF` declaration stream (`file_ptr`, `file_len`),
- `ins[1]` (`trusted_mv_ptr := .ptr 1`) is a **separate caller-owned read-only `LKMV` buffer**
  pinned to `trustedMvBytes` whose 8-byte LE `total_len` header equals `trustedMvBytes.length`
  (`32 ≤ len ≤ 16777216`), carrying trusted Mode-V trigger names, heads, and `pins[]` strictly
  outside the untrusted declaration stream! -/
@[expose] def LkSfArenaModeVDom (slabLen : Nat) (trustedMvBytes : List UInt8)
    (extra : NativeDom) : NativeDom :=
  lkSfArenaDom (lkSfArenaAbiModeV slabLen) slabLen fun ins =>
    decide (ins.size = 2 ∧
      ins[1]! = trustedMvBytes ∧
      32 ≤ trustedMvBytes.length ∧ trustedMvBytes.length ≤ 16777216 ∧
      decodeU64LE trustedMvBytes = trustedMvBytes.length) && extra ins

theorem lkSfArenaDom_implies_arenaDom {abi : NativeAbi} {slabLen : Nat} {extra : NativeDom}
    {ins : NativeInputs} (h : lkSfArenaDom abi slabLen extra ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true ∧ 4096 ≤ slabLen ∧ extra ins = true := by
  unfold lkSfArenaDom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem lkSfArenaDom_implies_wellFormed {abi : NativeAbi} {slabLen : Nat} {extra : NativeDom}
    {ins : NativeInputs} (h : lkSfArenaDom abi slabLen extra ins = true) :
    abi.wellFormed ins.size = true :=
  NativeAbi.wellFormed_of_guardDom (lkSfArenaDom_implies_arenaDom h).1

theorem lkSfArenaModeVDom_implies_trustedPin {slabLen : Nat} {trustedMvBytes : List UInt8}
    {extra : NativeDom} {ins : NativeInputs}
    (h : LkSfArenaModeVDom slabLen trustedMvBytes extra ins = true) :
    nativeArenaDom (lkSfArenaAbiModeV slabLen) maxNativeArenaBytes ins = true ∧
    ins.size = 2 ∧ ins[1]! = trustedMvBytes ∧
    32 ≤ trustedMvBytes.length ∧ trustedMvBytes.length ≤ 16777216 ∧
    decodeU64LE trustedMvBytes = trustedMvBytes.length ∧ extra ins = true := by
  unfold LkSfArenaModeVDom at h
  have h1 := lkSfArenaDom_implies_arenaDom h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, h1.2.2.1.1, h1.2.2.1.2.1, h1.2.2.1.2.2.1, h1.2.2.1.2.2.2.1, h1.2.2.1.2.2.2.2,
    h1.2.2.2⟩

/-! ## 2. Declarative Single-File Postconditions (`Bounded Sort 0..8` & `Unbounded ∀ u`) -/

/-- Bounded (`Sort 0 .. Sort 8`, **0 hypotheses beyond `std3`**) single-file native soundness
postcondition for a position-independent stream decoder `declsOf : NativeInputs → List LkDecl`:
whenever the compiled native binary returns `obs.rc = 0#64` (ACCEPTED!), the decoded single-file
declaration sequence admitted from empty `LkEnv` (`{}`, `upstream_env == NULL`) builds a valid
`LkSingleFileSeqB (fun k => k ≤ 8)` ending in `(bud', lk', e')` that is `WFStd3B (≤ 8)`, satisfies
`TrEnv' lk' e'`, and (whenever `False : Prop` is declared) provably **cannot inhabit `False`**! -/
@[expose] def LkSingleFileNativePostB8 (declsOf : NativeInputs → List LkDecl) : NativePost :=
  fun ins obs =>
    obs.rc = 0#64 →
      ∃ (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
        LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
          (declsOf ins) bud' lk' e' ∧
        WFStd3B (fun k => k ≤ 8) bud' e' ∧
        TrEnv' lk' e' ∧
        (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
          (¬ ∃ (e : LkExpr) (t : VExpr),
            TrExpr e' lk' [] .empty e t ∧
            HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName [])))

/-- Unbounded (`∀ u`, `WFStd3StdHooks`) single-file native soundness postcondition: whenever the
compiled native binary returns `obs.rc = 0#64` (ACCEPTED!), the decoded declaration sequence builds
a valid `LkSingleFileSeqStd3` from `{}` / `Spec.VEnv.empty` ending in `(lk', e')` with
`WFStd3StdHooks e'`, `e'.WFStd3`, and `TrEnv' lk' e'` (yielding unprovability of `False` and
rejection by `TcCheckRule` under `H : OmegaInaccessible`!). -/
@[expose] def LkSingleFileNativePostStd3 (declsOf : NativeInputs → List LkDecl) : NativePost :=
  fun ins obs =>
    obs.rc = 0#64 →
      ∃ (lk' : LkEnv) (e' : SpecVEnv),
        LkSingleFileSeqStd3 {} Spec.VEnv.empty (declsOf ins) lk' e' ∧
        WFStd3StdHooks e' ∧
        e'.WFStd3 ∧
        TrEnv' lk' e'

/-- Strengthened Mode-V postcondition combining bounded (`Sort 0..8`) & unbounded (`WFStd3StdHooks`)
single-file acceptance soundness with a live-hit witness `minHits ≤ decodeModeVHits obs` when
accepted (`obs.rc = 0#64`). -/
@[expose] def LkSingleFileNativePostModeV (declsOf : NativeInputs → List LkDecl)
    (minHits : Nat) : NativePost :=
  fun ins obs =>
    LkSingleFileNativePostB8 declsOf ins obs ∧
    LkSingleFileNativePostStd3 declsOf ins obs ∧
    (obs.rc = 0#64 → minHits ≤ decodeModeVHits obs)

/-- Declarative `LkSingleFileSeqB` automatically yields `LkSingleFileNativePostB8` (`<= std3`,
`0` extra hypotheses!). -/
theorem lkSingleFileNativePostB8_of_seq {declsOf : NativeInputs → List LkDecl}
    {ins : NativeInputs} {obs : NativeObs}
    (h : obs.rc = 0#64 → ∃ bud' lk' e',
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        (declsOf ins) bud' lk' e') :
    LkSingleFileNativePostB8 declsOf ins obs := by
  intro hrc
  obtain ⟨bud', lk', e', hseq⟩ := h hrc
  obtain ⟨hwf, htr, hnoF⟩ := lkSingleFile_seq_bounded_consistent hseq
  exact ⟨bud', lk', e', hseq, hwf, htr, hnoF⟩

/-- Declarative `LkSingleFileSeqStd3` automatically yields `LkSingleFileNativePostStd3`. -/
theorem lkSingleFileNativePostStd3_of_seq {declsOf : NativeInputs → List LkDecl}
    {ins : NativeInputs} {obs : NativeObs}
    (h : obs.rc = 0#64 → ∃ lk' e',
      LkSingleFileSeqStd3 {} Spec.VEnv.empty (declsOf ins) lk' e') :
    LkSingleFileNativePostStd3 declsOf ins obs := by
  intro hrc
  obtain ⟨lk', e', hseq⟩ := h hrc
  obtain ⟨hwf, hstd, htr, _⟩ := hseq.sound .empty trEnv'_empty
  exact ⟨lk', e', hseq, hwf, hstd, htr⟩

/-! ## 3. Relocated SLRO + `fnAddr` + `callInd` Bridge (`QbeCallSpecRoAt` / `RealizationRoAt`) -/

/-- **Real Wave 4f-1 Relocated SLRO + `fnAddr` + `callInd` WP Certificate Bundle** matching
`Amd64.Native.realizeGenStratified` / `Arm64.Native.realizeGenStratified` (`RealizationRoAt
byteSemRoRel`, `RoPortable.lean:507-542`)!

Unlike `QbeUnit`/`QbeUnitRo` (which cannot inhabit `lkSfFullMod` because `lkSfFullMod` uses
`fnAddr`, `callInd`, and cyclic Layer 2), `QbeCallSpecRoAt mod env codeSpec` quantifies over every
conforming relocated `ro : RoState` and directly matches `Func.wpRoInd ro (env ro) (codeSpec ro)`
and `T.FnSpecGen host (some ro) ...`! -/
structure LkSingleFileWpCertBundleRoAt where
  mod : Module
  env : RoState → Env
  codeSpec : RoState → CodeSpecEnv
  entry : Sym := lkSfArenaEntrySym
  abi : NativeAbi
  dom : NativeDom
  declsOf : NativeInputs → List LkDecl
  specB8 : QbeCallSpecRoAt mod env codeSpec entry abi dom (LkSingleFileNativePostB8 declsOf)
  specStd3 : QbeCallSpecRoAt mod env codeSpec entry abi dom (LkSingleFileNativePostStd3 declsOf)

/-- **Direct 6-arg `lk_sf_check_arena_native_wp` -> `QbeCallSpecRoAt` Bridge (`P0-5`)**:
lifts `SingleFile/Wp.lean`'s 6-arg `lk_sf_check_arena_native_wp ro (env ro) (codeSpec ro)` directly
into `QbeCallSpecRoAt M env codeSpec lkSfArenaEntrySym abi dom post` for ANY module `M` containing
`lk_sf_check_arena_native` (specifically `lkSfFullMod`, `lkSfFullSwarMod`, and `lkSfAdLayerMod`)
under non-empty `ro : RoState` and live `codeSpec : RoState → CodeSpecEnv`! -/
theorem qbeCallSpecRoAt_of_lkSfArenaWp
    {M : Module} {env : RoState → Env} {codeSpec : RoState → CodeSpecEnv}
    {abi : NativeAbi} {a0 a1 a2 a3 a4 a5 : NativeArg}
    {dom : NativeDom} {post : NativePost}
    {S_rtInit : RoState → Spec [i64] []}
    {S_addReg : RoState → Spec [i64, i64, i64] [i64]}
    {S_run : RoState → Spec [i64, i64, i64, i64, i64] [i64]}
    {S_rtDest : RoState → Spec [i64] []}
    (hMem : lk_sf_check_arena_native ∈ M.fns)
    (hArgs : abi.args.toList = [a0, a1, a2, a3, a4, a5])
    (hScr : abi.scratchWellFormed = true)
    (hDom : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hRi : ∀ ro, RoConformsAt M ro → SpecMono (S_rtInit ro))
    (hAr : ∀ ro, RoConformsAt M ro → SpecMono (S_addReg ro))
    (hRn : ∀ ro, RoConformsAt M ro → SpecMono (S_run ro))
    (hRd : ∀ ro, RoConformsAt M ro → SpecMono (S_rtDest ro))
    (hRtInit : ∀ ro, RoConformsAt M ro → (env ro).Has "lk_rt_init" (S_rtInit ro))
    (hAddReg : ∀ ro, RoConformsAt M ro → (env ro).Has "lk_rt_add_region" (S_addReg ro))
    (hRun : ∀ ro, RoConformsAt M ro → (env ro).Has "lk_sf_run_arena_decoded" (S_run ro))
    (hRtDest : ∀ ro, RoConformsAt M ro → (env ro).Has "lk_rt_destroy" (S_rtDest ro))
    (hPre : ∀ ro, RoConformsAt M ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          lkSfCheckArenaNativeSpec (S_rtInit ro) (S_addReg ro) (S_run ro) (S_rtDest ro)
            (evalNativeArg inBufs scrBufs a0, evalNativeArg inBufs scrBufs a1,
             evalNativeArg inBufs scrBufs a2, evalNativeArg inBufs scrBufs a3,
             evalNativeArg inBufs scrBufs a4, evalNativeArg inBufs scrBufs a5, ()) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    QbeCallSpecRoAt M env codeSpec lkSfArenaEntrySym abi dom post := by
  unfold QbeCallSpecRoAt
  rw [hArgs]
  refine ⟨lk_sf_check_arena_native.body, hMem, hScr, hDom, ?_⟩
  intro ro hro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
  exact lk_sf_check_arena_native_wp ro (env ro) (codeSpec ro)
    (hRi ro hro) (hAr ro hro) (hRn ro hro) (hRd ro hro)
    (hRtInit ro hro) (hAddReg ro hro) (hRun ro hro) (hRtDest ro hro)
    (evalNativeArg inBufs scrBufs a0, evalNativeArg inBufs scrBufs a1,
     evalNativeArg inBufs scrBufs a2, evalNativeArg inBufs scrBufs a3,
     evalNativeArg inBufs scrBufs a4, evalNativeArg inBufs scrBufs a5, ()) m
    (fun rets m' => ∃ outs : NativeOutputs,
      ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
    (fun _ _ _ _ => False)
    (hPre ro hro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj)

/-! ## 4. 5-Stage Stratified Compilation DAG & `Elf64Sound` Corollaries -/

/-- Modular 5-stage stratified compilation certificate bundle for the `SingleFile` kernel DAG
(`L1` Rt/Core/Env-local+WpHook+Decode -> `L1b` AccHook -> `L2` Tc cyclic Tarjan SCC -> `L3a` Ind ->
`L3b` Ad/Mode-V/SingleFile entrypoints, `0` `UpstreamEnv`, `0` C++17 shim). -/
structure LkSingleFileCompiledDag (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (useSwar : Bool)
    (ctx1 ctx1b ctx3a ctx3b : CompileCtx)
    (ext1b ext2 ext3a ext3b : List (SigEntry × Nat))
    (tbls2 : List CallTable)
    (b1 b1b b2 b3a b3b : Nat) : Type 1 where
  certL1 : DirectCertGen T ctx1 (if useSwar then lkSfRtLiveSwarMod else lkSfRtLiveMod)
    [] [] 0 b1
  certL1b : DirectCertGen T ctx1b lkSfAccHookMod ext1b [] 0 b1b
  certL2 : LinkedCertSccTables T L lt hcl lkSfTcEngineSccMod tbls2 ext2 [] 0 b2
  certL3a : DirectCertGen T ctx3a lkSfIndLayerMod ext3a [] 0 b3a
  certL3b : DirectCertGen T ctx3b lkSfAdLayerMod ext3b [] 0 b3b

/-- Lift Layer 3b (`lkSfAdLayerMod`, containing `lk_sf_check_{decls,file,arena}_native` and
`lk_sf_mode_v_cb`) of a compiled `LkSingleFileCompiledDag` directly to `Target.FnSpecGen`! -/
theorem lkSingleFile_layer3b_fnSpecGen {T : Target} [PostPairOkGen T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {useSwar : Bool}
    {ctx1 ctx1b ctx3a ctx3b : CompileCtx}
    {ext1b ext2 ext3a ext3b : List (SigEntry × Nat)} {tbls2 : List CallTable}
    {b1 b1b b2 b3a b3b : Nat}
    (dag : LkSingleFileCompiledDag T L lt hcl useSwar ctx1 ctx1b ctx3a ctx3b
      ext1b ext2 ext3a ext3b tbls2 b1 b1b b2 b3a b3b)
    {host : T.mach.Host} {ro : RoState} {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv}
    {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkSfAdLayerMod)
    (hconf : RoState.ConformsAt lkSfAdLayerMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : dag.certL3b.code.IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host)
    (htables : T.TablesOk host ctx3b.tables)
    (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcs : ctx3b.caps.allowCallInd = true → T.CodeSpecOk host ro (Ψ ro) ctx3b.indBudget 0)
    (hext : ∀ p ∈ ext3b, T.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ ext3b, ∀ q ∈ ext3b, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ ext3b, p.1.1 ∉ lkSfAdLayerMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfAdLayerMod.fns) :
    T.Defined host f.name ∧
      T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (dag.certL3b.bound f.name) 0 :=
  dag.certL3b.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ hg => nomatch hg) htables hro hca hcs hext hext_eq hext_disj hf

/-- `lk_sf_check_arena_native` is defined in Layer 3b (`lkSfAdLayerMod`). -/
theorem lk_sf_check_arena_native_mem_adLayer :
    lk_sf_check_arena_native ∈ lkSfAdLayerMod.fns := by
  dsimp only [lkSfAdLayerMod, lkSfAdLayer_fns]
  refine List.mem_append_right _ ?_
  dsimp only [lkSfEntrySrc_fns]
  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

/-- `lk_sf_check_arena_native` is defined in the complete x86-64 module `lkSfFullMod`. -/
theorem lk_sf_check_arena_native_mem_fullMod :
    lk_sf_check_arena_native ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod]
  refine List.mem_append_right _ ?_
  exact lk_sf_check_arena_native_mem_adLayer

/-- `lk_sf_check_arena_native` is defined in the complete AArch64 SWAR module `lkSfFullSwarMod`. -/
theorem lk_sf_check_arena_native_mem_fullSwarMod :
    lk_sf_check_arena_native ∈ lkSfFullSwarMod.fns := by
  dsimp only [lkSfFullSwarMod]
  refine List.mem_append_right _ ?_
  exact lk_sf_check_arena_native_mem_adLayer

/-- Constructive `<= std3` `Elf64SoundWitness` corollary for any serialized `SingleFile` ELF64
object (`0` `FullKernel.lean` dependency!). -/
theorem lkSingleFile_elf64_sound (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    Nonempty (Elf64SoundWitness inp elf) :=
  serializeElf64_sound inp elf h

/-- Exact `.text` byte embedding corollary (`elf[64 .. 64 + text.size) = inp.text`). -/
theorem lkSingleFile_elf64_text_exact (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    64 + inp.text.size ≤ elf.size ∧ elf.extract 64 (64 + inp.text.size) = inp.text :=
  serializeElf64_text_exact inp elf h

/-- Every global defined `STT_FUNC` symbol in a `SingleFile` ELF64 object sits at its exact
`.text` offset. -/
theorem lkSingleFile_elf64_global_func_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (s : ElfSymDef) (hmem : s ∈ inp.syms)
    (hdef : s.isDefined = true) (hgl : s.isGlobal = true) (hfn : s.isFunc = true) :
    ∃ (w : Elf64SoundWitness inp elf) (idx : Nat),
      w.symShInfo ≤ idx ∧ idx < w.symEntries.size ∧
      symBind w.symEntries[idx]!.stInfo = 1 ∧
      symType w.symEntries[idx]!.stInfo = 2 ∧
      w.symEntries[idx]!.stShndx = 1 ∧
      w.symEntries[idx]!.stValue = UInt64.ofNat s.textOff ∧
      w.symEntries[idx]!.stSize = UInt64.ofNat s.size ∧
      SymEntryAt elf (w.symOff + 24 * idx) w.symEntries[idx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName s.name :=
  serializeElf64_global_func_sym inp elf h s hmem hdef hgl hfn

/-- Every cross-object `.rela.text` relocation in a `SingleFile` ELF64 object binds cleanly to its
exact symbol table entry. -/
theorem lkSingleFile_elf64_reloc_to_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (j : Nat) (hj : j < inp.relocs.length)
    (s : ElfSymDef) (hs : s ∈ inp.syms) (heq : inp.relocs[j].sym = s.name) :
    ∃ (w : Elf64SoundWitness inp elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymEntryAt elf (w.symOff + 24 * symIdx) w.symEntries[symIdx]! ∧
      SymMatchesDef s w.symEntries[symIdx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[symIdx]!.stName s.name ∧
      RelaEntryAt elf (w.relaOff + 24 * j) (UInt64.ofNat inp.relocs[j].offset)
        ((UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode inp.relocs[j].kind))
        inp.relocs[j].addend :=
  serializeElf64_reloc_to_sym inp elf h j hj s hs heq

/-! ## 5. Master Unconditional Native `byteSemRoRel` (Primary) & `byteSem` Soundness Theorems -/

/-- **Primary Wave 4f-1 Relocated SLRO Native Realization Certificate (`RoNativeSem`)**:
instantiated directly via `LkSingleFileNativeCertRoAt.ofRealizationRoAt` from
`Amd64.Native.realizeGenStratified` (`Amd64.Native.byteSemRoRel`) or
`Arm64.Native.realizeGenStratified` (`Arm64.Native.byteSemRoRel`)! -/
structure LkSingleFileNativeCertRoAt (sem : RoNativeSem) where
  image : RoCodeImage
  entry : String := lkSfArenaEntrySym
  abi : NativeAbi
  dom : NativeDom
  declsOf : NativeInputs → List LkDecl
  specB8 : image.Spec sem dom entry abi (LkSingleFileNativePostB8 declsOf)
  specStd3 : image.Spec sem dom entry abi (LkSingleFileNativePostStd3 declsOf)

/-- Construct `LkSingleFileNativeCertRoAt sem` in 1 line from `LkSingleFileWpCertBundleRoAt` +
`RealizationRoAt sem C.mod C.env C.codeSpec`! -/
@[expose] def LkSingleFileNativeCertRoAt.ofRealizationRoAt {sem : RoNativeSem}
    (C : LkSingleFileWpCertBundleRoAt) (R : RealizationRoAt sem C.mod C.env C.codeSpec)
    (hexp : C.entry ∈ R.exports) : LkSingleFileNativeCertRoAt sem where
  image := R.image
  entry := C.entry
  abi := C.abi
  dom := C.dom
  declsOf := C.declsOf
  specB8 := R.lift hexp C.specB8
  specStd3 := R.lift hexp C.specStd3

/-- **Master Unconditional Bounded (`Sort 0..8`) `byteSemRoRel` Soundness Theorem (`0` hypotheses
beyond `std3`, `#assert_std3`):** for every `dom`-admitted input `ins` on `N.image : RoCodeImage`
under `sem : RoNativeSem`, `N.image.Spec` holds, is non-vacuous (`¬ Spec ... False`), terminates
with an observation `obs`, and whenever `obs.rc = 0#64` the decoded declaration sequence produces
a `WFStd3B (≤ 8)` environment where `False` is provably uninhabited! -/
theorem lkSingleFile_byteSemRoRel_of_certs_bounded {sem : RoNativeSem}
    (N : LkSingleFileNativeCertRoAt sem) {ins : NativeInputs} (hdom : N.dom ins = true) :
    N.image.Spec sem N.dom N.entry N.abi (LkSingleFileNativePostB8 N.declsOf) ∧
    (¬ N.image.Spec sem N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns sem N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      LkSingleFileNativePostB8 N.declsOf ins obs) := by
  obtain ⟨obs0, hret0, _⟩ := RoCodeImage.total_of_spec N.specB8 hdom
  exact ⟨N.specB8, fun hF => by obtain ⟨_, _, hf⟩ := RoCodeImage.total_of_spec hF hdom; exact hf,
    ⟨obs0, hret0⟩, fun obs hret _ => RoCodeImage.post_of_returns N.specB8 hdom hret⟩

/-- **Master Unbounded (`∀ u`) `byteSemRoRel` Soundness Theorem** (parameterized ONLY by
`H : OmegaInaccessible`, `<= std3`, `#assert_std3`). -/
theorem lkSingleFile_byteSemRoRel_of_certs_unbounded {sem : RoNativeSem}
    (H : OmegaInaccessible)
    (N : LkSingleFileNativeCertRoAt sem) {ins : NativeInputs} (hdom : N.dom ins = true) :
    N.image.Spec sem N.dom N.entry N.abi (LkSingleFileNativePostStd3 N.declsOf) ∧
    (¬ N.image.Spec sem N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns sem N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      ∃ lk' e',
        LkSingleFileSeqStd3 {} Spec.VEnv.empty (N.declsOf ins) lk' e' ∧
        WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧
        (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
          (¬ ∃ e : LkExpr, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])))) := by
  obtain ⟨obs0, hret0, _⟩ := RoCodeImage.total_of_spec N.specStd3 hdom
  refine ⟨N.specStd3, fun hF => by obtain ⟨_, _, hf⟩ := RoCodeImage.total_of_spec hF hdom; exact hf,
    ⟨obs0, hret0⟩, fun obs hret hrc => ?_⟩
  obtain ⟨lk', e', hseq, _, _, _⟩ := RoCodeImage.post_of_returns N.specStd3 hdom hret hrc
  obtain ⟨hwf, hstd, htr, hnoF⟩ := lkSingleFile_seq_unbounded_consistent H hseq
  exact ⟨lk', e', hseq, hwf, hstd, htr, hnoF⟩

/-- **Master x86-64 `byteSemRoRel` Single-File Soundness Theorem (`sem.arch = .x86_64`,
`B.arch = .x86_64`, `<= std3`, `#assert_std3`):**
Instantiate in Wave 4f-1 with `sem := Amd64.Native.byteSemRoRel` (via `realizeGenStratified`)
and `B := JitWpX64.jitWpX64Backend`! -/
theorem lkSingleFile_x64_byteSemRoRel_of_certs {sem : RoNativeSem}
    (hArch : sem.arch = .x86_64)
    (B : JitWpBackend) (hBArch : B.arch = .x86_64)
    (N : LkSingleFileNativeCertRoAt sem) {ins : NativeInputs} (hdom : N.dom ins = true) :
    N.image.arch = .x86_64 ∧
    B.arch = .x86_64 ∧
    N.image.Spec sem N.dom N.entry N.abi (LkSingleFileNativePostB8 N.declsOf) ∧
    (¬ N.image.Spec sem N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns sem N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      LkSingleFileNativePostB8 N.declsOf ins obs) ∧
    (OmegaInaccessible → ∀ obs : NativeObs,
      N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      ∃ lk' e',
        LkSingleFileSeqStd3 {} Spec.VEnv.empty (N.declsOf ins) lk' e' ∧
        WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧
        (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
          (¬ ∃ e : LkExpr, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])))) ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen) (hdomB : B.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        B.toSoundInterp.run prog inBuf scrLen hsafe hdomB) := by
  have hb := lkSingleFile_byteSemRoRel_of_certs_bounded N hdom
  refine ⟨N.specB8.1.trans hArch, hBArch, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
    fun H obs hret hrc => (lkSingleFile_byteSemRoRel_of_certs_unbounded H N hdom).2.2.2 obs hret
      hrc,
    fun prog inBuf scrLen hsafe hdomB => B.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdomB⟩

/-- **Master AArch64 `byteSemRoRel` Single-File Soundness Theorem (`sem.arch = .aarch64`,
`B.arch = .aarch64`, `<= std3`, `#assert_std3`):**
Instantiate in Wave 4f-1 with `sem := Arm64.Native.byteSemRoRel` (via `realizeGenStratified`)
and `B := JitWpA64.jitWpA64Backend`! -/
theorem lkSingleFile_arm64_byteSemRoRel_of_certs {sem : RoNativeSem}
    (hArch : sem.arch = .aarch64)
    (B : JitWpBackend) (hBArch : B.arch = .aarch64)
    (N : LkSingleFileNativeCertRoAt sem) {ins : NativeInputs} (hdom : N.dom ins = true) :
    N.image.arch = .aarch64 ∧
    B.arch = .aarch64 ∧
    N.image.Spec sem N.dom N.entry N.abi (LkSingleFileNativePostB8 N.declsOf) ∧
    (¬ N.image.Spec sem N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns sem N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      LkSingleFileNativePostB8 N.declsOf ins obs) ∧
    (OmegaInaccessible → ∀ obs : NativeObs,
      N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      ∃ lk' e',
        LkSingleFileSeqStd3 {} Spec.VEnv.empty (N.declsOf ins) lk' e' ∧
        WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧
        (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
          (¬ ∃ e : LkExpr, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])))) ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen) (hdomB : B.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        B.toSoundInterp.run prog inBuf scrLen hsafe hdomB) := by
  have hb := lkSingleFile_byteSemRoRel_of_certs_bounded N hdom
  refine ⟨N.specB8.1.trans hArch, hBArch, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
    fun H obs hret hrc => (lkSingleFile_byteSemRoRel_of_certs_unbounded H N hdom).2.2.2 obs hret
      hrc,
    fun prog inBuf scrLen hsafe hdomB => B.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdomB⟩

/-- Plain `NativeSem` single-file realization certificate (for flat `.text`-only wrappers). -/
structure LkSingleFileNativeCert (sem : NativeSem) where
  image : CodeImage
  entry : String := lkSfArenaEntrySym
  abi : NativeAbi
  dom : NativeDom
  declsOf : NativeInputs → List LkDecl
  specB8 : image.Spec sem dom entry abi (LkSingleFileNativePostB8 declsOf)
  specStd3 : image.Spec sem dom entry abi (LkSingleFileNativePostStd3 declsOf)

/-- Master bounded (`Sort 0..8`) `NativeSem` soundness theorem (`0` hypotheses beyond `std3`). -/
theorem lkSingleFile_byteSem_of_certs_bounded {sem : NativeSem}
    (N : LkSingleFileNativeCert sem) {ins : NativeInputs} (hdom : N.dom ins = true) :
    N.image.Spec sem N.dom N.entry N.abi (LkSingleFileNativePostB8 N.declsOf) ∧
    (¬ N.image.Spec sem N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns sem N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      LkSingleFileNativePostB8 N.declsOf ins obs) := by
  obtain ⟨obs0, hret0, _⟩ := CodeImage.exists_returns_of_spec N.specB8 hdom
  exact ⟨N.specB8, CodeImage.domOk_not_spec_false hdom, ⟨obs0, hret0⟩,
    fun obs hret _ => CodeImage.post_of_returns N.specB8 hdom hret⟩

/-- Master unbounded (`∀ u`) `NativeSem` soundness theorem (parameterized ONLY by
`H : OmegaInaccessible`). -/
theorem lkSingleFile_byteSem_of_certs_unbounded {sem : NativeSem}
    (H : OmegaInaccessible)
    (N : LkSingleFileNativeCert sem) {ins : NativeInputs} (hdom : N.dom ins = true) :
    N.image.Spec sem N.dom N.entry N.abi (LkSingleFileNativePostStd3 N.declsOf) ∧
    (¬ N.image.Spec sem N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns sem N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      ∃ lk' e',
        LkSingleFileSeqStd3 {} Spec.VEnv.empty (N.declsOf ins) lk' e' ∧
        WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧
        (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
          (¬ ∃ e : LkExpr, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])))) := by
  obtain ⟨obs0, hret0, _⟩ := CodeImage.exists_returns_of_spec N.specStd3 hdom
  refine ⟨N.specStd3, CodeImage.domOk_not_spec_false hdom, ⟨obs0, hret0⟩, fun obs hret hrc => ?_⟩
  obtain ⟨lk', e', hseq, _, _, _⟩ := CodeImage.post_of_returns N.specStd3 hdom hret hrc
  obtain ⟨hwf, hstd, htr, hnoF⟩ := lkSingleFile_seq_unbounded_consistent H hseq
  exact ⟨lk', e', hseq, hwf, hstd, htr, hnoF⟩

/-- Master x86-64 `NativeSem` soundness theorem coupling `B.sem = sem`. -/
theorem lkSingleFile_x64_byteSem_of_certs {sem : NativeSem}
    (hArch : sem.arch = .x86_64)
    (B : JitWpBackend) (hSemEq : B.sem = sem)
    (N : LkSingleFileNativeCert sem) {ins : NativeInputs} (hdom : N.dom ins = true) :
    N.image.arch = .x86_64 ∧
    B.sem = sem ∧
    N.image.Spec sem N.dom N.entry N.abi (LkSingleFileNativePostB8 N.declsOf) ∧
    (¬ N.image.Spec sem N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns sem N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      LkSingleFileNativePostB8 N.declsOf ins obs) ∧
    (OmegaInaccessible → ∀ obs : NativeObs,
      N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      ∃ lk' e',
        LkSingleFileSeqStd3 {} Spec.VEnv.empty (N.declsOf ins) lk' e' ∧
        WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧
        (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
          (¬ ∃ e : LkExpr, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])))) ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen) (hdomB : B.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        B.toSoundInterp.run prog inBuf scrLen hsafe hdomB) := by
  have hb := lkSingleFile_byteSem_of_certs_bounded N hdom
  refine ⟨N.specB8.1.1.trans hArch, hSemEq, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
    fun H obs hret hrc => (lkSingleFile_byteSem_of_certs_unbounded H N hdom).2.2.2 obs hret hrc,
    fun prog inBuf scrLen hsafe hdomB => B.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdomB⟩

/-- Master AArch64 `NativeSem` soundness theorem coupling `B.sem = sem`. -/
theorem lkSingleFile_arm64_byteSem_of_certs {sem : NativeSem}
    (hArch : sem.arch = .aarch64)
    (B : JitWpBackend) (hSemEq : B.sem = sem)
    (N : LkSingleFileNativeCert sem) {ins : NativeInputs} (hdom : N.dom ins = true) :
    N.image.arch = .aarch64 ∧
    B.sem = sem ∧
    N.image.Spec sem N.dom N.entry N.abi (LkSingleFileNativePostB8 N.declsOf) ∧
    (¬ N.image.Spec sem N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns sem N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      LkSingleFileNativePostB8 N.declsOf ins obs) ∧
    (OmegaInaccessible → ∀ obs : NativeObs,
      N.image.Returns sem N.entry N.abi ins obs → obs.rc = 0#64 →
      ∃ lk' e',
        LkSingleFileSeqStd3 {} Spec.VEnv.empty (N.declsOf ins) lk' e' ∧
        WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧
        (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
          (¬ ∃ e : LkExpr, TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])))) ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen) (hdomB : B.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        B.toSoundInterp.run prog inBuf scrLen hsafe hdomB) := by
  have hb := lkSingleFile_byteSem_of_certs_bounded N hdom
  refine ⟨N.specB8.1.1.trans hArch, hSemEq, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
    fun H obs hret hrc => (lkSingleFile_byteSem_of_certs_unbounded H N hdom).2.2.2 obs hret hrc,
    fun prog inBuf scrLen hsafe hdomB => B.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdomB⟩

/-! ## 6. Strengthened Dual-Witness Certificates (Coupled `B.sem`/`progCopyXor`, Non-Empty Decls) -/

/-! ### 6A. Closed `<= std3` `progCopyXor` Mode-V Zero-SFI Native Execution Proofs -/

/-- Exact 4-byte input payload `[0x10, 0x20, 0x30, 0x40]` matching `Accel.Cert.sampleInBuf`. -/
@[expose] def nvSfSampleInBytes : List UInt8 := [0x10, 0x20, 0x30, 0x40]

theorem nvSfSampleInBytes_enc : encodeBytesU8 nvSfSampleInBytes = sampleInBuf := rfl

theorem nv_progCopyXor_headerOk : headerOk progCopyXor = true := rfl

theorem nv_progCopyXor_decode : decodeMod0 (encodeMod0 progCopyXor) = some progCopyXor := rfl

/-- Closed `<= std3` `CallSafe` witness for `progCopyXor` on `nvSfSampleInBytes` (`scrLen = 8`). -/
theorem nv_progCopyXor_callSafe :
    CallSafe (encodeMod0 progCopyXor) (encodeBytesU8 nvSfSampleInBytes) 8 :=
  (callSafe_iff_exists_pow2_ok _ _ _).mpr ⟨6, by
    rw [nvSfSampleInBytes_enc, nv_progCopyXor_runSafe]; rfl⟩

/-- Closed `<= std3` `ModCallSpec` witness pinning `progCopyXor`'s exact output `(4, sampleOutBuf)`.
-/
theorem nv_progCopyXor_modCallSpec :
    ModCallSpec progCopyXor (encodeBytesU8 nvSfSampleInBytes) 8 (Eq (4, sampleOutBuf)) := by
  have hspec : CallSpec (encodeMod0 progCopyXor) (encodeBytesU8 nvSfSampleInBytes) 8
      (Eq (4, sampleOutBuf)) := by
    rw [nvSfSampleInBytes_enc]
    exact runSafeLqb0_complete nv_progCopyXor_runSafe
  obtain ⟨m', hdec', hmod⟩ := hspec
  have hEq : m' = progCopyXor := Option.some.inj (hdec'.symm.trans nv_progCopyXor_decode)
  exact hEq ▸ hmod

/-- **Live Mode-V Zero-SFI Native JIT Witness on `progCopyXor` (`<= std3`, `#assert_std3`):**
for ANY zero-SFI `JitWpBackend` `B` (`JitWpX64.jitWpX64Backend` or `JitWpA64.jitWpA64Backend`)
fitting `progCopyXor`, `B.compileMod progCopyXor = .ok jitImg` executes under `B.sem` producing
`decodeJitWpOk 4 progCopyXor.outLen jitObs = (4, sampleOutBuf)`, matching `B.toSoundInterp.run`
and `evalFuelFree`! -/
theorem nv_progCopyXor_jitWp_returns (B : JitWpBackend) (hfit : B.fits progCopyXor) :
    ∃ (jitImg : CodeImage) (jitObs : NativeObs),
      jitImg.arch = B.arch ∧
      B.compileMod progCopyXor = .ok jitImg ∧
      jitImg.Returns B.sem jitWpEntrySym
        (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
        #[nvSfSampleInBytes] jitObs ∧
      decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
      B.toSoundInterp.run (encodeMod0 progCopyXor) sampleInBuf 8
        (nvSfSampleInBytes_enc ▸ nv_progCopyXor_callSafe)
        ⟨progCopyXor, nv_progCopyXor_decode, hfit⟩ = (4, sampleOutBuf) := by
  obtain ⟨jitImg, hcomp⟩ := B.compile_ok nv_progCopyXor_headerOk hfit
  have harch := (B.compile_arch_entry hcomp).1
  obtain ⟨jitObs, hret, _⟩ := B.exists_returns hcomp nv_progCopyXor_modCallSpec
  have heq := B.returns_eq_evalFuelFree nv_progCopyXor_decode hcomp nv_progCopyXor_callSafe hret
  have hev : evalFuelFree (encodeMod0 progCopyXor) (encodeBytesU8 nvSfSampleInBytes) 8
      ((callSafe_iff_exists_pow2_ok _ _ _).mp nv_progCopyXor_callSafe) = (4, sampleOutBuf) := by
    simpa [nvSfSampleInBytes_enc] using
      nv_progCopyXor_evalFuelFree
        ((callSafe_iff_exists_pow2_ok _ _ _).mp (nvSfSampleInBytes_enc ▸ nv_progCopyXor_callSafe))
  have hrun : B.toSoundInterp.run (encodeMod0 progCopyXor) sampleInBuf 8
      (nvSfSampleInBytes_enc ▸ nv_progCopyXor_callSafe)
      ⟨progCopyXor, nv_progCopyXor_decode, hfit⟩ = (4, sampleOutBuf) := by
    have hi := B.interp_eq_evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8
      (nvSfSampleInBytes_enc ▸ nv_progCopyXor_callSafe)
      ⟨progCopyXor, nv_progCopyXor_decode, hfit⟩
    rw [← hi]
    exact nv_progCopyXor_evalFuelFree _
  exact ⟨jitImg, jitObs, harch, hcomp, hret, heq.trans hev, hrun⟩

/-- Exact operational predicate stating that `jitImg` compiled from `progCopyXor` runs under `B.sem`
and produces `(4, sampleOutBuf)`. -/
@[expose] def JitCopyXorExecOk (B : JitWpBackend) (jitImg : CodeImage) : Prop :=
  ∃ jitObs : NativeObs,
    jitImg.Returns B.sem jitWpEntrySym
      (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
      #[nvSfSampleInBytes] jitObs ∧
    decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf)

/-! ### 6B. Primary Relocated SLRO Dual-Witness Bundle (`LkSingleFileDualWitnessCertRoAt`) -/

/-- **Primary Wave 4f-1 Dual-Witness Bundle over `RoNativeSem` (`byteSemRoRel`)**:
shares the **EXACT SAME compiled `RoCodeImage`** across Witness 1 (plain `mode_v_flags = 0`) and
Witness 2 (live Mode-V `mode_v_flags = 1`, `hits ≥ 1`), with strict P0-6 coupling:
- `hArchEq : B.arch = semRo.arch`
- `hEntry : entry = lkSfArenaEntrySym`
- `hDeclsPlainNonEmpty : declsOf insPlain ≠ []` & `hDeclsModeVNonEmpty : declsOf insModeV ≠ []`
- `jitImgCopyXor` + `hCompileCopyXor : B.compileMod progCopyXor = .ok jitImgCopyXor` explicitly
  coupled into `specModeVAccepts` (`JitCopyXorExecOk B jitImgCopyXor`)
- Unconditional `e'.constants stdFalseName = some ⟨0, .sort .zero⟩` in both `specPlainAccepts` and
  `specModeVAccepts`! -/
structure LkSingleFileDualWitnessCertRoAt (semRo : RoNativeSem) (B : JitWpBackend) where
  image : RoCodeImage
  entry : String := lkSfArenaEntrySym
  hEntry : entry = lkSfArenaEntrySym
  hArchEq : B.arch = semRo.arch
  declsOf : NativeInputs → List LkDecl
  abiPlain : NativeAbi
  domPlain : NativeDom
  insPlain : NativeInputs
  hdomPlain : domPlain insPlain = true
  hDeclsPlainNonEmpty : declsOf insPlain ≠ []
  specPlainB8 : image.Spec semRo domPlain entry abiPlain (LkSingleFileNativePostB8 declsOf)
  specPlainStd3 : image.Spec semRo domPlain entry abiPlain (LkSingleFileNativePostStd3 declsOf)
  specPlainAccepts : image.Spec semRo domPlain entry abiPlain (fun ins obs =>
    ins = insPlain → obs.rc = 0#64 ∧
      ∃ bud' lk' e',
        LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
          (declsOf ins) bud' lk' e' ∧
        e'.constants stdFalseName = some ⟨0, .sort .zero⟩)
  abiModeV : NativeAbi
  domModeV : NativeDom
  insModeV : NativeInputs
  hdomModeV : domModeV insModeV = true
  hDeclsModeVNonEmpty : declsOf insModeV ≠ []
  hfitCopyXor : B.fits progCopyXor
  jitImgCopyXor : CodeImage
  hCompileCopyXor : B.compileMod progCopyXor = .ok jitImgCopyXor
  specModeV : image.Spec semRo domModeV entry abiModeV (LkSingleFileNativePostModeV declsOf 1)
  specModeVAccepts : image.Spec semRo domModeV entry abiModeV (fun ins obs =>
    ins = insModeV → obs.rc = 0#64 ∧ 1 ≤ decodeModeVHits obs ∧
      JitCopyXorExecOk B jitImgCopyXor ∧
      ∃ bud' lk' e',
        LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
          (declsOf ins) bud' lk' e' ∧
        e'.constants stdFalseName = some ⟨0, .sort .zero⟩)

@[expose] def LkSingleFileDualWitnessCertRoAt.toPlainCert {semRo : RoNativeSem} {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCertRoAt semRo B) : LkSingleFileNativeCertRoAt semRo where
  image := W.image
  entry := W.entry
  abi := W.abiPlain
  dom := W.domPlain
  declsOf := W.declsOf
  specB8 := W.specPlainB8
  specStd3 := W.specPlainStd3

@[expose] def LkSingleFileDualWitnessCertRoAt.toModeVCert {semRo : RoNativeSem} {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCertRoAt semRo B) : LkSingleFileNativeCertRoAt semRo where
  image := W.image
  entry := W.entry
  abi := W.abiModeV
  dom := W.domModeV
  declsOf := W.declsOf
  specB8 := ⟨W.specModeV.1, semRo.wp_mono (fun _ _ _ h => h.1) W.specModeV.2⟩
  specStd3 := ⟨W.specModeV.1, semRo.wp_mono (fun _ _ _ h => h.2.1) W.specModeV.2⟩

/-- **Witness 1 (`byteSemRoRel` Plain Single-File Acceptance, unconditional `False` unprovability,
`W.entry = lkSfArenaEntrySym`, `W.declsOf W.insPlain ≠ []`, `<= std3`, `#assert_std3`)**. -/
theorem nv_lkSingleFile_byteSemRoRel_accepts_concrete {semRo : RoNativeSem} {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCertRoAt semRo B) :
    W.entry = lkSfArenaEntrySym ∧
    W.declsOf W.insPlain ≠ [] ∧
    ∃ (obs : NativeObs) (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      W.image.Returns semRo W.entry W.abiPlain W.insPlain obs ∧
      obs.rc = 0#64 ∧
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        (W.declsOf W.insPlain) bud' lk' e' ∧
      WFStd3B (fun k => k ≤ 8) bud' e' ∧
      TrEnv' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (∃ lkU eU, LkSingleFileSeqStd3 {} Spec.VEnv.empty (W.declsOf W.insPlain) lkU eU ∧
        WFStd3StdHooks eU) := by
  have htop := lkSingleFile_byteSemRoRel_of_certs_bounded W.toPlainCert W.hdomPlain
  obtain ⟨obs, hret⟩ := htop.2.2.1
  obtain ⟨hrc, bud', lk', e', hseqB, hFalse⟩ :=
    RoCodeImage.post_of_returns W.specPlainAccepts W.hdomPlain hret rfl
  obtain ⟨hwfB, htrB, hnoF⟩ := lkSingleFile_seq_bounded_consistent hseqB
  obtain ⟨lkU, eU, hseqU, hwfU, _, _⟩ :=
    RoCodeImage.post_of_returns W.specPlainStd3 W.hdomPlain hret hrc
  exact ⟨W.hEntry, W.hDeclsPlainNonEmpty, obs, bud', lk', e', hret, hrc, hseqB, hwfB, htrB,
    hFalse, (hnoF hFalse).1, ⟨lkU, eU, hseqU, hwfU⟩⟩

/-- **Witness 2 (`byteSemRoRel` Live Mode-V JIT Acceptance on the EXACT SAME `RoCodeImage`,
coupled to `W.jitImgCopyXor` from `B.compileMod progCopyXor`, unconditional `False` unprovability,
`<= std3`, `#assert_std3`)**. -/
theorem nv_lkSingleFile_byteSemRoRel_modeV_live_fire {semRo : RoNativeSem} {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCertRoAt semRo B) :
    W.entry = lkSfArenaEntrySym ∧
    W.declsOf W.insModeV ≠ [] ∧
    W.jitImgCopyXor.arch = B.arch ∧
    B.compileMod progCopyXor = .ok W.jitImgCopyXor ∧
    (∃ (obs : NativeObs) (jitObs : NativeObs) (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      W.image.Returns semRo W.entry W.abiModeV W.insModeV obs ∧
      obs.rc = 0#64 ∧
      1 ≤ decodeModeVHits obs ∧
      W.jitImgCopyXor.Returns B.sem jitWpEntrySym
        (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
        #[nvSfSampleInBytes] jitObs ∧
      decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        (W.declsOf W.insModeV) bud' lk' e' ∧
      WFStd3B (fun k => k ≤ 8) bud' e' ∧
      TrEnv' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t
        (.const stdFalseName []))) := by
  have htop := lkSingleFile_byteSemRoRel_of_certs_bounded W.toModeVCert W.hdomModeV
  obtain ⟨obs, hret⟩ := htop.2.2.1
  obtain ⟨hrc, hhits, ⟨jitObs, hjRet, hjDec⟩, bud', lk', e', hseqB, hFalse⟩ :=
    RoCodeImage.post_of_returns W.specModeVAccepts W.hdomModeV hret rfl
  obtain ⟨hwfB, htrB, hnoF⟩ := lkSingleFile_seq_bounded_consistent hseqB
  exact ⟨W.hEntry, W.hDeclsModeVNonEmpty, (B.compile_arch_entry W.hCompileCopyXor).1,
    W.hCompileCopyXor, obs, jitObs, bud', lk', e', hret, hrc, hhits, hjRet, hjDec, hseqB,
    hwfB, htrB, hFalse, (hnoF hFalse).1⟩

/-! ### 6C. Strengthened Flat `NativeSem` Dual-Witness Bundle (`B.sem = sem` Coupled!) -/

/-- Strengthened flat `NativeSem` dual-witness bundle coupling **`B.sem = sem`**,
**`W.entry = lkSfArenaEntrySym`**, non-empty decls, `B.compileMod progCopyXor = .ok jitImgCopyXor`,
and unconditional `e'.constants stdFalseName = some ⟨0, .sort .zero⟩`! -/
structure LkSingleFileDualWitnessCert (sem : NativeSem) (B : JitWpBackend) where
  image : CodeImage
  entry : String := lkSfArenaEntrySym
  hEntry : entry = lkSfArenaEntrySym
  hSemEq : B.sem = sem
  declsOf : NativeInputs → List LkDecl
  abiPlain : NativeAbi
  domPlain : NativeDom
  insPlain : NativeInputs
  hdomPlain : domPlain insPlain = true
  hDeclsPlainNonEmpty : declsOf insPlain ≠ []
  specPlainB8 : image.Spec sem domPlain entry abiPlain (LkSingleFileNativePostB8 declsOf)
  specPlainStd3 : image.Spec sem domPlain entry abiPlain (LkSingleFileNativePostStd3 declsOf)
  specPlainAccepts : image.Spec sem domPlain entry abiPlain (fun ins obs =>
    ins = insPlain → obs.rc = 0#64 ∧
      ∃ bud' lk' e',
        LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
          (declsOf ins) bud' lk' e' ∧
        e'.constants stdFalseName = some ⟨0, .sort .zero⟩)
  abiModeV : NativeAbi
  domModeV : NativeDom
  insModeV : NativeInputs
  hdomModeV : domModeV insModeV = true
  hDeclsModeVNonEmpty : declsOf insModeV ≠ []
  hfitCopyXor : B.fits progCopyXor
  jitImgCopyXor : CodeImage
  hCompileCopyXor : B.compileMod progCopyXor = .ok jitImgCopyXor
  specModeV : image.Spec sem domModeV entry abiModeV (LkSingleFileNativePostModeV declsOf 1)
  specModeVAccepts : image.Spec sem domModeV entry abiModeV (fun ins obs =>
    ins = insModeV → obs.rc = 0#64 ∧ 1 ≤ decodeModeVHits obs ∧
      JitCopyXorExecOk B jitImgCopyXor ∧
      ∃ bud' lk' e',
        LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
          (declsOf ins) bud' lk' e' ∧
        e'.constants stdFalseName = some ⟨0, .sort .zero⟩)

@[expose] def LkSingleFileDualWitnessCert.toPlainCert {sem : NativeSem} {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCert sem B) : LkSingleFileNativeCert sem where
  image := W.image
  entry := W.entry
  abi := W.abiPlain
  dom := W.domPlain
  declsOf := W.declsOf
  specB8 := W.specPlainB8
  specStd3 := W.specPlainStd3

@[expose] def LkSingleFileDualWitnessCert.toModeVCert {sem : NativeSem} {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCert sem B) : LkSingleFileNativeCert sem where
  image := W.image
  entry := W.entry
  abi := W.abiModeV
  dom := W.domModeV
  declsOf := W.declsOf
  specB8 := W.specModeV.mono (fun _ _ _ h => h.1)
  specStd3 := W.specModeV.mono (fun _ _ _ h => h.2.1)

/-- Witness 1 (`NativeSem` Plain Single-File Acceptance, unconditional `False` unprovability,
`B.sem = sem`, `W.entry = lkSfArenaEntrySym`, `W.declsOf W.insPlain ≠ []`). -/
theorem nv_lkSingleFile_byteSem_accepts_concrete {sem : NativeSem} {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCert sem B) :
    W.entry = lkSfArenaEntrySym ∧
    W.declsOf W.insPlain ≠ [] ∧
    B.sem = sem ∧
    ∃ (obs : NativeObs) (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      W.image.Returns sem W.entry W.abiPlain W.insPlain obs ∧
      obs.rc = 0#64 ∧
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        (W.declsOf W.insPlain) bud' lk' e' ∧
      WFStd3B (fun k => k ≤ 8) bud' e' ∧
      TrEnv' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (∃ lkU eU, LkSingleFileSeqStd3 {} Spec.VEnv.empty (W.declsOf W.insPlain) lkU eU ∧
        WFStd3StdHooks eU) := by
  have htop := lkSingleFile_byteSem_of_certs_bounded W.toPlainCert W.hdomPlain
  obtain ⟨obs, hret⟩ := htop.2.2.1
  obtain ⟨hrc, bud', lk', e', hseqB, hFalse⟩ :=
    CodeImage.post_of_returns W.specPlainAccepts W.hdomPlain hret rfl
  obtain ⟨hwfB, htrB, hnoF⟩ := lkSingleFile_seq_bounded_consistent hseqB
  obtain ⟨lkU, eU, hseqU, hwfU, _, _⟩ :=
    CodeImage.post_of_returns W.specPlainStd3 W.hdomPlain hret hrc
  exact ⟨W.hEntry, W.hDeclsPlainNonEmpty, W.hSemEq, obs, bud', lk', e', hret, hrc, hseqB, hwfB,
    htrB, hFalse, (hnoF hFalse).1, ⟨lkU, eU, hseqU, hwfU⟩⟩

/-- Witness 2 (`NativeSem` Live Mode-V JIT Acceptance on the EXACT SAME `CodeImage`, coupled via
`B.sem = sem` and `B.compileMod progCopyXor = .ok W.jitImgCopyXor`, unconditional `False`
unprovability). -/
theorem nv_lkSingleFile_modeV_live_fire {sem : NativeSem} {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCert sem B) :
    B.sem = sem ∧
    W.entry = lkSfArenaEntrySym ∧
    W.declsOf W.insModeV ≠ [] ∧
    W.jitImgCopyXor.arch = B.arch ∧
    B.compileMod progCopyXor = .ok W.jitImgCopyXor ∧
    (∃ (obs : NativeObs) (jitObs : NativeObs) (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      W.image.Returns sem W.entry W.abiModeV W.insModeV obs ∧
      obs.rc = 0#64 ∧
      1 ≤ decodeModeVHits obs ∧
      W.jitImgCopyXor.Returns sem jitWpEntrySym
        (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
        #[nvSfSampleInBytes] jitObs ∧
      decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        (W.declsOf W.insModeV) bud' lk' e' ∧
      WFStd3B (fun k => k ≤ 8) bud' e' ∧
      TrEnv' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t
        (.const stdFalseName []))) := by
  have htop := lkSingleFile_byteSem_of_certs_bounded W.toModeVCert W.hdomModeV
  obtain ⟨obs, hret⟩ := htop.2.2.1
  obtain ⟨hrc, hhits, ⟨jitObs, hjRet, hjDec⟩, bud', lk', e', hseqB, hFalse⟩ :=
    CodeImage.post_of_returns W.specModeVAccepts W.hdomModeV hret rfl
  obtain ⟨hwfB, htrB, hnoF⟩ := lkSingleFile_seq_bounded_consistent hseqB
  have hjRetSem : W.jitImgCopyXor.Returns sem jitWpEntrySym
      (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
      #[nvSfSampleInBytes] jitObs := W.hSemEq ▸ hjRet
  exact ⟨W.hSemEq, W.hEntry, W.hDeclsModeVNonEmpty, (B.compile_arch_entry W.hCompileCopyXor).1,
    W.hCompileCopyXor, obs, jitObs, bud', lk', e', hret, hrc, hhits, hjRetSem, hjDec, hseqB,
    hwfB, htrB, hFalse, (hnoF hFalse).1⟩

/-- x86-64 Witness 1 (`NativeSem` plain acceptance, unconditional `False` unprovability). -/
theorem nv_lkSingleFile_x64_byteSem_accepts_concrete {sem : NativeSem}
    (hArch : sem.arch = .x86_64) {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCert sem B) :
    W.image.arch = .x86_64 ∧
    W.entry = lkSfArenaEntrySym ∧
    W.declsOf W.insPlain ≠ [] ∧
    ∃ (obs : NativeObs) (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      W.image.Returns sem W.entry W.abiPlain W.insPlain obs ∧
      obs.rc = 0#64 ∧ WFStd3B (fun k => k ≤ 8) bud' e' ∧ TrEnv' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName [])) := by
  obtain ⟨he, hne, _, obs, bud', lk', e', hret, hrc, _, hwfB, htrB, hF, hnoF, _⟩ :=
    nv_lkSingleFile_byteSem_accepts_concrete W
  exact ⟨W.specPlainB8.1.1.trans hArch, he, hne, obs, bud', lk', e', hret, hrc, hwfB, htrB, hF,
    hnoF⟩

/-- AArch64 Witness 1 (`NativeSem` plain acceptance, unconditional `False` unprovability). -/
theorem nv_lkSingleFile_arm64_byteSem_accepts_concrete {sem : NativeSem}
    (hArch : sem.arch = .aarch64) {B : JitWpBackend}
    (W : LkSingleFileDualWitnessCert sem B) :
    W.image.arch = .aarch64 ∧
    W.entry = lkSfArenaEntrySym ∧
    W.declsOf W.insPlain ≠ [] ∧
    ∃ (obs : NativeObs) (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      W.image.Returns sem W.entry W.abiPlain W.insPlain obs ∧
      obs.rc = 0#64 ∧ WFStd3B (fun k => k ≤ 8) bud' e' ∧ TrEnv' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t (.const stdFalseName [])) := by
  obtain ⟨he, hne, _, obs, bud', lk', e', hret, hrc, _, hwfB, htrB, hF, hnoF, _⟩ :=
    nv_lkSingleFile_byteSem_accepts_concrete W
  exact ⟨W.specPlainB8.1.1.trans hArch, he, hne, obs, bud', lk', e', hret, hrc, hwfB, htrB, hF,
    hnoF⟩

/-- x86-64 Witness 2 (`NativeSem` live Mode-V JIT acceptance on the SAME `CodeImage`, `B.sem = sem`,
unconditional `False` unprovability). -/
theorem nv_lkSingleFile_x64_byteSem_modeV_accepts_concrete {sem : NativeSem}
    (hArch : sem.arch = .x86_64) {B : JitWpBackend} (hBArch : B.arch = .x86_64)
    (W : LkSingleFileDualWitnessCert sem B) :
    W.image.arch = .x86_64 ∧
    B.arch = .x86_64 ∧
    B.sem = sem ∧
    W.entry = lkSfArenaEntrySym ∧
    W.declsOf W.insModeV ≠ [] ∧
    W.jitImgCopyXor.arch = .x86_64 ∧
    B.compileMod progCopyXor = .ok W.jitImgCopyXor ∧
    (∃ (obs : NativeObs) (jitObs : NativeObs) (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      W.image.Returns sem W.entry W.abiModeV W.insModeV obs ∧
      obs.rc = 0#64 ∧ 1 ≤ decodeModeVHits obs ∧
      W.jitImgCopyXor.Returns sem jitWpEntrySym
        (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
        #[nvSfSampleInBytes] jitObs ∧
      decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
      WFStd3B (fun k => k ≤ 8) bud' e' ∧ TrEnv' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t
        (.const stdFalseName []))) := by
  obtain ⟨hsem, he, hne, hjA, hcomp, obs, jitObs, bud', lk', e', hret, hrc, hhits, hjRet, hjDec,
    _, hwfB, htrB, hF, hnoF⟩ := nv_lkSingleFile_modeV_live_fire W
  exact ⟨W.specModeV.1.1.trans hArch, hBArch, hsem, he, hne, hjA.trans hBArch, hcomp,
    obs, jitObs, bud', lk', e', hret, hrc, hhits, hjRet, hjDec, hwfB, htrB, hF, hnoF⟩

/-- AArch64 Witness 2 (`NativeSem` live Mode-V JIT acceptance on the SAME `CodeImage`,
`B.sem = sem`, unconditional `False` unprovability). -/
theorem nv_lkSingleFile_arm64_byteSem_modeV_accepts_concrete {sem : NativeSem}
    (hArch : sem.arch = .aarch64) {B : JitWpBackend} (hBArch : B.arch = .aarch64)
    (W : LkSingleFileDualWitnessCert sem B) :
    W.image.arch = .aarch64 ∧
    B.arch = .aarch64 ∧
    B.sem = sem ∧
    W.entry = lkSfArenaEntrySym ∧
    W.declsOf W.insModeV ≠ [] ∧
    W.jitImgCopyXor.arch = .aarch64 ∧
    B.compileMod progCopyXor = .ok W.jitImgCopyXor ∧
    (∃ (obs : NativeObs) (jitObs : NativeObs) (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
      W.image.Returns sem W.entry W.abiModeV W.insModeV obs ∧
      obs.rc = 0#64 ∧ 1 ≤ decodeModeVHits obs ∧
      W.jitImgCopyXor.Returns sem jitWpEntrySym
        (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
        #[nvSfSampleInBytes] jitObs ∧
      decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
      WFStd3B (fun k => k ≤ 8) bud' e' ∧ TrEnv' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t
        (.const stdFalseName []))) := by
  obtain ⟨hsem, he, hne, hjA, hcomp, obs, jitObs, bud', lk', e', hret, hrc, hhits, hjRet, hjDec,
    _, hwfB, htrB, hF, hnoF⟩ := nv_lkSingleFile_modeV_live_fire W
  exact ⟨W.specModeV.1.1.trans hArch, hBArch, hsem, he, hne, hjA.trans hBArch, hcomp,
    obs, jitObs, bud', lk', e', hret, hrc, hhits, hjRet, hjDec, hwfB, htrB, hF, hnoF⟩

/-! ## 7. Candid Abstract-Model Interface-Satisfiability Checks (`0` hypotheses beyond `std3`)

**100% CANDOR:** The theorems in this section construct a 1-byte abstract model `CodeImage` /
`RoCodeImage` and custom model `NativeSem` / `RoNativeSem` (`nvSfModelSem`, `nvSfModelRoSem`) to
verify with `0` assumptions beyond `std3` that all contract hypotheses in `ByteSemBridge` are
**jointly satisfiable and non-vacuous** on a real non-empty `LkDecl` sequence (`[nvSfFalseDecl]`)
coupled to `progCopyXor -> (4, sampleOutBuf)`.

They are **interface-consistency / non-vacuity checks ONLY** — they do **NOT** execute real
`Amd64.Native.byteSem{,RoRel}` or `Arm64.Native.byteSem{,RoRel}` on compiled `lkSfFullMod` /
`lkSfFullSwarMod` machine code (which is Wave 4f-1!). -/

@[expose] def nvSfLkNmFalse : LkName := lkStrName1 "False"
@[expose] def nvSfLkNmFalseRec : LkName := .str nvSfLkNmFalse "rec".toUTF8.toList
@[expose] def nvSfLkNmU : LkName := lkStrName1 "u"
@[expose] def nvSfLkFalseType : LkInductiveType :=
  { name := nvSfLkNmFalse, type := .sort .zero, ctors := [], hasLargeElim := true }
private def nvSfLkFalseIndVal : LkInductiveVal :=
  { toConstantVal := { name := nvSfLkNmFalse, levelParams := [], type := .sort .zero }
  , numParams := 0, numIndices := 0, all := [nvSfLkNmFalse], ctors := []
  , numNested := 0, isRec := false, isUnsafe := false, hasLargeElim := true
  , isReflexive := false }
private def nvSfLkFalseRecVal : LkRecursorVal :=
  { toConstantVal :=
      { name := nvSfLkNmFalseRec, levelParams := [nvSfLkNmU]
      , type := .forallE (lkStrName1 "motive")
          (.forallE .anonymous (.const nvSfLkNmFalse []) (.sort (.param nvSfLkNmU)) .default)
          (.forallE (lkStrName1 "t") (.const nvSfLkNmFalse []) (.app (.bvar 1) (.bvar 0)) .default)
          .implicit }
  , all := [nvSfLkNmFalse], numParams := 0, numIndices := 0, numMotives := 1
  , numMinors := 0, rules := [], k := false, isUnsafe := false }
private def nvSfLkEnvFalse : LkEnv :=
  { constants :=
      [ (nvSfLkNmFalse, .inductInfo nvSfLkFalseIndVal)
      , (nvSfLkNmFalseRec, .recInfo nvSfLkFalseRecVal) ]
  , quotInit := false, trustLevel := 0 }

/-- Concrete non-empty single-file declaration (`inductive False : Prop`) from empty `LkEnv`
(`{}`) and `VEnv.empty`! -/
@[expose] def nvSfFalseDecl : LkDecl := .inductDecl [] 0 [nvSfLkFalseType] false

private theorem nvSf_canonFalse_wf : canonFalseDecl.WF Spec.VEnv.empty := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inr trivial, fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => False.elim h.2)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, canonFalseDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    exact VName.mkStr1_ne_mkStr2 "False" "False" "rec"
  · intro it hit
    simp only [canonFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc
    simp only [canonFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; cases hc

private theorem nvSf_false_respectsStdHooks : RespectsStdHooks (.induct canonFalseDecl) := by
  have hroot : ∀ nm ∈ declDeclaredNames (.induct canonFalseDecl),
      vNameRoot nm = some "False".toUTF8.toList := by
    intro nm h
    simp [declDeclaredNames, VInductDecl.allDeclaredNames, canonFalseDecl] at h
    rcases h with rfl | rfl <;> rfl
  have hne : ∀ s : String, s ≠ "False" → ∀ nm ∈ declDeclaredNames (.induct canonFalseDecl),
      vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
    rw [hroot nm hnm] at h1; injection h1 with heq
    exact hs (String.toUTF8_toList_inj heq).symm
  exact ⟨fun h => False.elim (hne "Eq" (by decide) _ h rfl),
    fun h => False.elim (hne "Iff" (by decide) _ h rfl),
    fun h => False.elim (hne "Nonempty" (by decide) _ h rfl),
    fun h => False.elim (hne "Quot" (by decide) _ h rfl),
    fun h => False.elim (hne "Quot" (by decide) _ h rfl),
    fun _ => rfl⟩

private theorem nvSf_false_const_lookup :
    (canonFalseDecl.addInduct Spec.VEnv.empty).constants stdFalseName =
      some ⟨0, .sort .zero⟩ := by
  have h := (addInduct_const_lookup nvSf_canonFalse_wf).1 0 (by simp [canonFalseDecl])
  simpa [canonFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls, stdFalseName] using h

private theorem nvSf_false_trConst_rec :
    let envF := canonFalseDecl.addInduct Spec.VEnv.empty
    TrConstVal envF nvSfLkEnvFalse nvSfLkFalseRecVal.toConstantVal
      ⟨1, canonFalseDecl.recTypeExpr 0 canonFalseDecl.types[0]⟩ := by
  intro envF
  have hFConst : envF.constants stdFalseName = some ⟨0, .sort .zero⟩ := nvSf_false_const_lookup
  have hFalseTy : ∀ Γ, envF.HasType 1 Γ (.const stdFalseName []) (.sort .zero) := fun Γ =>
    Spec.VEnv.IsDefEq.constDF hFConst rfl rfl (fun _ hm => by cases hm)
      (fun _ hm => by cases hm) .nil
  refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl, ?_, ?_⟩
  · have hSortU : lkLevelToVLevel nvSfLkFalseRecVal.toConstantVal.levelParams (.param nvSfLkNmU) =
        some canonFalseDecl.elimLevel := by
      simp [nvSfLkFalseRecVal, lkLevelToVLevel, lkLookupParamIdx,
        canonFalseDecl, VInductDecl.elimLevel]
    exact .forallE (.forallE (.const rfl) (.sort hSortU))
      (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))
  · have hMotiveTy : envF.HasType 1 []
        (.forallE (.const stdFalseName []) (.sort (.param 0)))
        (.sort (.imax .zero (.succ (.param 0)))) :=
      .forallEDF (hFalseTy []) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _))
    have hb1 : envF.HasType 1
        [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort (.param 0))]
        (.bvar 1) (.forallE (.const stdFalseName []) (.sort (.param 0))) := .bvar (.succ .zero)
    have hb0 : envF.HasType 1
        [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort (.param 0))]
        (.bvar 0) (.const stdFalseName []) := .bvar .zero
    have hAppTy : envF.HasType 1
        [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort (.param 0))]
        (.app (.bvar 1) (.bvar 0)) (.sort (.param 0)) := .appDF hb1 hb0
    have hInnerTy : envF.HasType 1
        [.forallE (.const stdFalseName []) (.sort (.param 0))]
        (.forallE (.const stdFalseName []) (.app (.bvar 1) (.bvar 0)))
        (.sort (.imax .zero (.param 0))) :=
      .forallEDF (hFalseTy _) hAppTy
    exact ⟨.imax (.imax .zero (.succ (.param 0))) (.imax .zero (.param 0)),
      .forallEDF hMotiveTy hInnerTy⟩

private theorem nvSf_addInduct_false :
    AddInduct {} Spec.VEnv.empty [] 0 [nvSfLkFalseType] false nvSfLkEnvFalse
      (canonFalseDecl.addInduct Spec.VEnv.empty) := by
  refine ⟨rfl, List.nodup_nil, canonFalseDecl, rfl, rfl, rfl, .induct nvSf_canonFalse_wf,
    rfl, rfl, fun _ _ hc => (by cases hc), ?_⟩
  intro d lkIt vIt hlk hv
  cases d with
  | succ _ => cases hlk
  | zero =>
    dsimp only [canonFalseDecl] at hv
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hlk hv
    subst hlk; subst hv
    refine ⟨rfl, rfl,
      ⟨.sort .zero, .succ .zero, .sort rfl, .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
      ⟨nvSfLkFalseIndVal, by simp [nvSfLkEnvFalse, LkEnv.find?, nvSfLkNmFalse, nvSfLkFalseType],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨List.nodup_nil, rfl, .sort rfl,
          ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩⟩,
      fun _ _ _ h1 => (by cases h1),
      ⟨nvSfLkFalseRecVal, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ _ _ h => (by cases h), nvSf_false_trConst_rec⟩⟩
    have hne : nvSfLkNmFalse ≠ vNameToLkName (VName.mkStr1 "False").mkRec := fun h => by
      injection h with hp _; cases hp
    have hbf : (nvSfLkNmFalse == vNameToLkName (VName.mkStr1 "False").mkRec) = false :=
      beq_false_of_ne hne
    have hrecEq : nvSfLkNmFalseRec = vNameToLkName (VName.mkStr1 "False").mkRec := rfl
    simp [nvSfLkEnvFalse, LkEnv.find?, hbf, hrecEq]

private theorem nvSf_false_trEnv' :
    TrEnv' nvSfLkEnvFalse (canonFalseDecl.addInduct Spec.VEnv.empty) := by
  let envF := canonFalseDecl.addInduct Spec.VEnv.empty
  have hwfF : envF.WF :=
    (Spec.VEnv.WFStd3.decl (d := .induct canonFalseDecl) .empty trivial
      (.induct nvSf_canonFalse_wf)).toWF
  have hlk := addInduct_const_lookup nvSf_canonFalse_wf
  have hFConst : envF.constants stdFalseName = some ⟨0, .sort .zero⟩ := nvSf_false_const_lookup
  have hRConst : envF.constants stdFalseName.mkRec =
      some ⟨1, canonFalseDecl.recTypeExpr 0 canonFalseDecl.types[0]⟩ :=
    hlk.2.2 0 (by simp [canonFalseDecl])
  have htrI : TrConstVal envF nvSfLkEnvFalse nvSfLkFalseIndVal.toConstantVal ⟨0, .sort .zero⟩ :=
    ⟨List.nodup_nil, rfl, .sort rfl,
      ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩
  refine ⟨hwfF, ?_, (fun hq => by cases hq), ?_⟩
  · intro nm ci hfind
    simp only [nvSfLkEnvFalse, LkEnv.find?, List.find?_cons] at hfind
    cases hc1 : (nvSfLkNmFalse == nm)
    · rw [hc1] at hfind; dsimp only at hfind
      cases hc2 : (nvSfLkNmFalseRec == nm)
      · rw [hc2] at hfind; simp at hfind
      · rw [hc2] at hfind; simp only [Option.map_some, Option.some.injEq] at hfind
        have hnm : nm = nvSfLkNmFalseRec := (beq_iff_eq.mp hc2).symm
        subst hnm; subst hfind
        exact ⟨_, hRConst, nvSf_false_trConst_rec⟩
    · rw [hc1] at hfind; simp only [Option.map_some, Option.some.injEq] at hfind
      have hnm : nm = nvSfLkNmFalse := (beq_iff_eq.mp hc1).symm
      subst hnm; subst hfind
      exact ⟨_, hFConst, htrI⟩
  · intro nm dv hfind
    unfold LkEnv.findDefn? at hfind
    simp only [nvSfLkEnvFalse, LkEnv.find?, List.find?_cons] at hfind
    cases hc1 : (nvSfLkNmFalse == nm)
    · rw [hc1] at hfind; dsimp only at hfind
      cases hc2 : (nvSfLkNmFalseRec == nm) <;> simp [hc2] at hfind
    · simp [hc1] at hfind

/-- Real non-empty single-file bounded (`Sort 0..8`) step sequence admitting `False : Prop`. -/
theorem nvSf_false_seqB8 :
    ∃ bud' lk' e',
      LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty
        [nvSfFalseDecl] bud' lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  have hB : AddDeclB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty (.induct canonFalseDecl)
      (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl (fun _ => True))
      (canonFalseDecl.addInduct Spec.VEnv.empty) :=
    .induct ⟨nvSf_canonFalse_wf, fun _ _ _ => ⟨show 0 ≤ 8 from by decide, .nil,
      fun it hit => by simp [canonFalseDecl] at hit; subst hit; exact .nil,
      fun it hit c hc => by simp [canonFalseDecl] at hit; subst hit; cases hc⟩⟩
      nvSf_false_respectsStdHooks
  exact ⟨_, nvSfLkEnvFalse, canonFalseDecl.addInduct Spec.VEnv.empty,
    .cons ⟨nvSf_addInduct_false, nvSf_false_trEnv', Or.inr ⟨.induct canonFalseDecl, hB⟩⟩ .nil,
    nvSf_false_const_lookup⟩

/-- Real non-empty single-file unbounded (`WFStd3StdHooks`) step sequence admitting
`False : Prop`. -/
theorem nvSf_false_seqStd3 :
    ∃ lk' e',
      LkSingleFileSeqStd3 {} Spec.VEnv.empty [nvSfFalseDecl] lk' e' ∧
      e'.constants stdFalseName = some ⟨0, .sort .zero⟩ :=
  ⟨nvSfLkEnvFalse, canonFalseDecl.addInduct Spec.VEnv.empty,
    .cons ⟨nvSf_addInduct_false, nvSf_false_trEnv',
      Or.inr ⟨.induct canonFalseDecl, trivial, nvSf_false_respectsStdHooks,
        .induct nvSf_canonFalse_wf⟩⟩ .nil,
    nvSf_false_const_lookup⟩

private theorem setNat_length_sf : ∀ (xs : List Nat) (i v : Nat),
    (setNat xs i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => by simp [setNat, setNat_length_sf xs i v]

private theorem storeLE_length_sf : ∀ (k : Nat) (mem : List Nat) (addr val : Nat),
    (storeLE mem addr val k).length = mem.length
  | 0, _, _, _ => rfl
  | k + 1, mem, addr, val => by
    simp only [storeLE, storeLE_length_sf k, setNat_length_sf]

private theorem stepInstr_cont_len {m : FlatMod0} {fn : FlatFn0} {st st' : ExecState}
    {ins : Instr0} (h : stepInstr m fn st ins = .cont st') :
    st'.mem.length = st.mem.length := by
  unfold stepInstr at h
  cases opKind ins.op <;> dsimp only at h
  all_goals
    repeat (first | split at h | cases h | rfl | exact storeLE_length_sf _ _ _ _)

private theorem stepInstr_halt_len {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
    {ins : Instr0} {rc : Nat} {mem' : List Nat}
    (h : stepInstr m fn st ins = .halt rc mem') :
    rc < 2 ^ 64 ∧ mem'.length = st.mem.length := by
  unfold stepInstr at h
  cases opKind ins.op <;> dsimp only at h
  all_goals
    repeat (first | split at h | cases h | exact ⟨Nat.mod_lt _ (by decide), rfl⟩)

private theorem stepInstr_mem_len (m : FlatMod0) (fn : FlatFn0) (st : ExecState) (ins : Instr0) :
    match stepInstr m fn st ins with
    | .cont st' => st'.mem.length = st.mem.length
    | .halt rc mem' => rc < 2 ^ 64 ∧ mem'.length = st.mem.length
    | .stuck => True := by
  cases h : stepInstr m fn st ins with
  | cont st' => exact stepInstr_cont_len h
  | halt rc mem' => exact stepInstr_halt_len h
  | stuck => trivial

private theorem lqb0_wp_det_obs {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {Q : Nat × Nat → Prop} (hwp : ModCallSpec m (encodeBytesU8 inBs) scrLen Q) :
    ∃ obs : NativeObs, ∀ Q', ModCallSpec m (encodeBytesU8 inBs) scrLen Q' →
      JitWpPost m inBs scrLen Q' obs := by
  obtain ⟨st0, inLen, hinit, hst⟩ := hwp
  obtain ⟨hh, hsz, hinLe, _⟩ := initState_bounds hinit
  have hlenEq : inLen = inBs.length := by
    have h1 : sizedBytesLen? (encodeBytesU8 inBs) = some inBs.length := by
      rw [encodeBytesU8_eq_native]
      have hdec := LeanQbe.T.Native.decodeBytes_encodeBytes inBs
      have hlenD := LeanQbe.T.Native.decodeBytes_length (LeanQbe.T.Native.encodeBytes inBs)
      rw [hdec] at hlenD
      have hlt : inBs.length < 2 ^ 28 := by
        have h3 := (sizedBytesLen?_iff_native.mp hsz).1
        have h4 := (sizedBytesLen?_iff_native.mp hsz).2.2
        rw [encodeBytesU8_eq_native] at h4
        omega
      exact sizedBytesLen?_iff_native.mpr
        ⟨hlenD ▸ hlt, LeanQbe.T.Native.isEncodedBytes_encodeBytes inBs, hlenD.symm⟩
    exact Option.some.inj (hsz.symm.trans h1)
  have hmemLen0 : st0.mem.length = inBs.length + m.outLen + scrLen := by
    unfold initState at hinit
    rw [hh] at hinit; simp only [↓reduceIte] at hinit
    cases hfs : m.fns with
    | nil => rw [hfs] at hinit; cases hinit
    | cons fn0 rest =>
      rw [hfs] at hinit
      cases hsz' : sizedBytesLen? (encodeBytesU8 inBs) with
      | none => rw [hsz'] at hinit; cases hinit
      | some iL =>
        rw [hsz'] at hinit; dsimp only at hinit
        split at hinit
        · injection hinit with hp; injection hp with hst0 hiL
          subst hst0; subst hiL; subst hlenEq
          have hiLt : inBs.length < 2 ^ 28 := by
            dsimp only [maxBufLen] at hinLe; omega
          have hmb := congrArg List.length
            (memToBytes_init (inBs := inBs) (k := m.outLen + scrLen) hiLt)
          rw [memToBytes_length] at hmb
          simpa [Nat.add_assoc] using hmb
        · cases hinit
  have hwpDet : ∀ {st : ExecState} {P : Nat × List Nat → Prop},
      Lqb0.Wp m st P → st.mem.length = inBs.length + m.outLen + scrLen →
      ∃ rc mem', rc < 2 ^ 64 ∧ mem'.length = inBs.length + m.outLen + scrLen ∧
        ∀ P', Lqb0.Wp m st P' → P' (rc, mem') := by
    intro st P h
    induction h with
    | @halt st rc mem' P hstep _ =>
      intro hml
      have hsm : rc < 2 ^ 64 ∧ mem'.length = st.mem.length := by
        unfold stepMod0 at hstep
        cases hf : getFn? m.fns st.fnIdx with
        | none => rw [hf] at hstep; cases hstep
        | some fn =>
          rw [hf] at hstep; dsimp only at hstep
          cases hi : getInstr? fn.code st.pc with
          | none => rw [hi] at hstep; cases hstep
          | some ins =>
            rw [hi] at hstep; dsimp only at hstep
            have h1 := stepInstr_mem_len m fn st ins
            rw [hstep] at h1; exact h1
      refine ⟨rc, mem', hsm.1, hsm.2.trans hml, fun P' hP' => ?_⟩
      cases hP' with
      | halt hstep' hp' => rw [hstep] at hstep'; injection hstep' with h1 h2; subst h1 h2; exact hp'
      | step hstep' _ => rw [hstep] at hstep'; cases hstep'
    | @step st st' P hstep _ ih =>
      intro hml
      have hml' : st'.mem.length = st.mem.length := by
        unfold stepMod0 at hstep
        cases hf : getFn? m.fns st.fnIdx with
        | none => rw [hf] at hstep; cases hstep
        | some fn =>
          rw [hf] at hstep; dsimp only at hstep
          cases hi : getInstr? fn.code st.pc with
          | none => rw [hi] at hstep; cases hstep
          | some ins =>
            rw [hi] at hstep; dsimp only at hstep
            have h1 := stepInstr_mem_len m fn st ins
            rw [hstep] at h1; exact h1
      obtain ⟨rc, mem', hrc, hm', hall⟩ := ih (hml'.trans hml)
      refine ⟨rc, mem', hrc, hm', fun P' hP' => ?_⟩
      cases hP' with
      | halt hstep' _ => rw [hstep] at hstep'; cases hstep'
      | step hstep' hnext =>
        rw [hstep] at hstep'; injection hstep' with hstEq; subst hstEq
        exact hall P' hnext
  obtain ⟨rc, mem', hrc, hml', hall⟩ := hwpDet hst hmemLen0
  let obs : NativeObs := ⟨BitVec.ofNat 64 rc, #[memToBytes mem']⟩
  refine ⟨obs, fun Q' ⟨st0', inLen', hinit', hst'⟩ => ?_⟩
  rw [hinit] at hinit'; injection hinit' with hp; injection hp with hsE hiE
  subst hsE; subst hiE
  have hQ' := hall _ hst'
  refine ⟨rfl, ?_, ?_⟩
  · simp [obs, memToBytes_length, hml']
  · dsimp only [decodeJitWpOk, obs]
    have hbv : (BitVec.ofNat 64 rc).toNat = rc := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrc]
    rw [hbv, ← hlenEq]
    simpa [encodeBytesU8_memToBytes_slice] using hQ'

private def nvSfModelImage (arch : NativeArch) : CodeImage where
  arch := arch
  text := ByteArray.mk #[0xC3]
  entries := [(lkSfArenaEntrySym, 0)]

private noncomputable def nvSfModelRoImage (arch : NativeArch) : RoCodeImage where
  arch := arch
  text := ByteArray.mk #[0xC3]
  codeSize := 1
  rodataOff := 1
  entries := [(lkSfArenaEntrySym, 0)]
  roEntries := []
  roRelocs := []

private def nvSfJitModelImage (arch : NativeArch) : CodeImage where
  arch := arch
  text := ByteArray.mk #[0xC3]
  entries := [(jitWpEntrySym, 0)]

private def nvSfModelPlainAbi : NativeAbi := lkSfArenaAbi 4096
private def nvSfModelModeVAbi : NativeAbi := lkSfArenaAbiModeV 4096
private def nvSfModelTrustedMvBytes : List UInt8 :=
  encodeU64LE 32 ++ [0x4C, 0x4B, 0x4D, 0x56] ++ List.replicate 20 0
private def nvSfModelPlainIns : NativeInputs := #[[0x4C, 0x4B, 0x53, 0x46, 0]]
private def nvSfModelModeVIns : NativeInputs :=
  #[[0x4C, 0x4B, 0x53, 0x46, 1], nvSfModelTrustedMvBytes]
private def nvSfModelObsPlain : NativeObs := ⟨0#64, #[]⟩
private def nvSfModelObsModeV : NativeObs := ⟨0#64, #[encodeU64LE 1]⟩

private theorem nvSfModelPlainAbi_ne_modeV : nvSfModelPlainAbi ≠ nvSfModelModeVAbi := fun h => by
  have h0 := congrArg (fun a : NativeAbi => a.outs.size) h
  simp [nvSfModelPlainAbi, nvSfModelModeVAbi, lkSfArenaAbi, lkSfArenaAbiModeV,
    NativeAbi.ofArgs] at h0

private def nvSfModelExec (arch : NativeArch) :
    CodeImage → String → NativeAbi → NativeInputs → NativeObs → Prop :=
  fun img entry abi ins obs =>
    (img = nvSfModelImage arch ∧ entry = lkSfArenaEntrySym ∧
      abi = nvSfModelPlainAbi ∧ ins = nvSfModelPlainIns ∧ obs = nvSfModelObsPlain) ∨
    (img = nvSfModelImage arch ∧ entry = lkSfArenaEntrySym ∧
      abi = nvSfModelModeVAbi ∧ ins = nvSfModelModeVIns ∧ obs = nvSfModelObsModeV) ∨
    (img = nvSfJitModelImage arch ∧ entry = jitWpEntrySym ∧
      ∃ scrLen, abi = jitWpAbi (ins[0]!).length progCopyXor.outLen scrLen progCopyXor.maxDepth ∧
        ∀ Q, ModCallSpec progCopyXor (encodeBytesU8 (ins[0]!)) scrLen Q →
          JitWpPost progCopyXor (ins[0]!) scrLen Q obs)

private def nvSfModelSem (arch : NativeArch) : NativeSem :=
  NativeSem.ofExec arch (fun _ _ _ _ => True) (nvSfModelExec arch)

private def nvSfModelRoExec (arch : NativeArch) :
    RoCodeImage → String → NativeAbi → NativeInputs → NativeObs → Prop :=
  fun img entry abi ins obs =>
    (img = nvSfModelRoImage arch ∧ entry = lkSfArenaEntrySym ∧
      abi = nvSfModelPlainAbi ∧ ins = nvSfModelPlainIns ∧ obs = nvSfModelObsPlain) ∨
    (img = nvSfModelRoImage arch ∧ entry = lkSfArenaEntrySym ∧
      abi = nvSfModelModeVAbi ∧ ins = nvSfModelModeVIns ∧ obs = nvSfModelObsModeV)

private def nvSfModelRoSem (arch : NativeArch) : RoNativeSem where
  arch := arch
  mayReturn := nvSfModelRoExec arch
  wp := fun img entry abi dom Q =>
    (∀ ins, dom ins = true → ∃ obs, nvSfModelRoExec arch img entry abi ins obs) ∧
    (∀ ins obs, dom ins = true → nvSfModelRoExec arch img entry abi ins obs → Q ins obs)
  wp_mono := fun himp h => ⟨h.1, fun ins obs hd hx => himp ins obs hd (h.2 ins obs hd hx)⟩
  wp_sound := fun h hd hx => h.2 _ _ hd hx
  wp_total := fun h hd => h.1 _ hd

private def nvSfModelJitBackend (arch : NativeArch) : JitWpBackend where
  arch := arch
  sem := nvSfModelSem arch
  fits := fun m => m = progCopyXor
  compileMod := fun m =>
    if m == progCopyXor then .ok (nvSfJitModelImage arch) else .error "unsupported"
  compile_ok := fun _ hfit => by subst hfit; exact ⟨nvSfJitModelImage arch, by simp⟩
  compile_arch_entry := fun hc => by
    split at hc
    · injection hc with heq; subst heq; exact ⟨rfl, rfl⟩
    · cases hc
  spec_wp := by
    intro m inBs scrLen Q img hc hwp
    split at hc
    · rename_i heq
      have hm : m = progCopyXor := beq_iff_eq.mp heq
      subst hm; injection hc with himg; subst himg
      refine ⟨⟨rfl, ⟨0, rfl, show 0 < 1 from by decide⟩, by
        simp [jitWpAbi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed,
          NativeAbi.outsWellFormed]⟩,
        fun ins hdom => NativeAbi.wellFormed_of_guardDom
          (by simp only [jitWpDom, Bool.and_eq_true] at hdom; exact hdom.1),
        trivial, ?_, ?_⟩
      · intro ins hdom
        have hin : ins[0]! = inBs := by
          simp only [jitWpDom, Bool.and_eq_true, decide_eq_true_eq] at hdom; exact hdom.2
        obtain ⟨obs, hall⟩ := lqb0_wp_det_obs hwp
        exact ⟨obs, Or.inr (Or.inr ⟨rfl, rfl, scrLen, by rw [hin], by rw [hin]; exact hall⟩)⟩
      · intro ins obs hdom hx
        have hin : ins[0]! = inBs := by
          simp only [jitWpDom, Bool.and_eq_true, decide_eq_true_eq] at hdom; exact hdom.2
        rcases hx with ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨_, _, scrLen', habi, hall⟩
        · exact absurd he (by decide)
        · exact absurd he (by decide)
        · have hscrEq : scrLen' = scrLen := by
            have h0 := congrArg (fun a : NativeAbi => a.scratch.toList[0]?) habi
            simp only [jitWpAbi, NativeAbi.ofArgs, List.toList_toArray,
              List.getElem?_cons_zero, Option.some.injEq, hin] at h0
            omega
          subst hscrEq; rw [hin] at hall; exact hall Q hwp
    · cases hc

private theorem nvSfModelJitCopyXor_ok (arch : NativeArch) :
    JitCopyXorExecOk (nvSfModelJitBackend arch) (nvSfJitModelImage arch) := by
  obtain ⟨jitImg, jitObs, _, hcomp, hret, hdec, _⟩ :=
    nv_progCopyXor_jitWp_returns (nvSfModelJitBackend arch) rfl
  have himg : jitImg = nvSfJitModelImage arch := by
    simp only [nvSfModelJitBackend, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hcomp
    exact hcomp.symm
  subst himg
  exact ⟨jitObs, hret, hdec⟩

private def nvSfModelDualWitness (arch : NativeArch) :
    LkSingleFileDualWitnessCert (nvSfModelSem arch) (nvSfModelJitBackend arch) where
  image := nvSfModelImage arch
  entry := lkSfArenaEntrySym
  hEntry := rfl
  hSemEq := rfl
  declsOf := fun _ => [nvSfFalseDecl]
  abiPlain := nvSfModelPlainAbi
  domPlain := lkSfArenaDom nvSfModelPlainAbi 4096 (fun ins => decide (ins = nvSfModelPlainIns))
  insPlain := nvSfModelPlainIns
  hdomPlain := by decide
  hDeclsPlainNonEmpty := by decide
  specPlainB8 := by
    refine ⟨⟨rfl, ⟨0, rfl, show 0 < 1 from by decide⟩, lkSfArenaAbi_scratchWellFormed 4096⟩,
      fun _ h => lkSfArenaDom_implies_wellFormed h, trivial, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelPlainIns :=
        of_decide_eq_true (lkSfArenaDom_implies_arenaDom hdom).2.2
      subst heq; exact ⟨nvSfModelObsPlain, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro ins obs _ hx
      rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, habi, _, _⟩ | ⟨_, he, _⟩
      · exact lkSingleFileNativePostB8_of_seq fun _ => by
          obtain ⟨bud', lk', e', hseq, _⟩ := nvSf_false_seqB8; exact ⟨bud', lk', e', hseq⟩
      · exact absurd habi nvSfModelPlainAbi_ne_modeV
      · exact absurd he (by decide)
  specPlainStd3 := by
    refine ⟨⟨rfl, ⟨0, rfl, show 0 < 1 from by decide⟩, lkSfArenaAbi_scratchWellFormed 4096⟩,
      fun _ h => lkSfArenaDom_implies_wellFormed h, trivial, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelPlainIns :=
        of_decide_eq_true (lkSfArenaDom_implies_arenaDom hdom).2.2
      subst heq; exact ⟨nvSfModelObsPlain, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro ins obs _ hx
      rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, habi, _, _⟩ | ⟨_, he, _⟩
      · exact lkSingleFileNativePostStd3_of_seq fun _ => by
          obtain ⟨lk', e', hseq, _⟩ := nvSf_false_seqStd3; exact ⟨lk', e', hseq⟩
      · exact absurd habi nvSfModelPlainAbi_ne_modeV
      · exact absurd he (by decide)
  specPlainAccepts := by
    refine ⟨⟨rfl, ⟨0, rfl, show 0 < 1 from by decide⟩, lkSfArenaAbi_scratchWellFormed 4096⟩,
      fun _ h => lkSfArenaDom_implies_wellFormed h, trivial, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelPlainIns :=
        of_decide_eq_true (lkSfArenaDom_implies_arenaDom hdom).2.2
      subst heq; exact ⟨nvSfModelObsPlain, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro ins obs _ hx _
      rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, habi, _, _⟩ | ⟨_, he, _⟩
      · exact ⟨rfl, nvSf_false_seqB8⟩
      · exact absurd habi nvSfModelPlainAbi_ne_modeV
      · exact absurd he (by decide)
  abiModeV := nvSfModelModeVAbi
  domModeV := LkSfArenaModeVDom 4096 nvSfModelTrustedMvBytes
    (fun ins => decide (ins = nvSfModelModeVIns))
  insModeV := nvSfModelModeVIns
  hdomModeV := by decide
  hDeclsModeVNonEmpty := by decide
  hfitCopyXor := rfl
  jitImgCopyXor := nvSfJitModelImage arch
  hCompileCopyXor := by simp [nvSfModelJitBackend]
  specModeV := by
    refine ⟨⟨rfl, ⟨0, rfl, show 0 < 1 from by decide⟩, lkSfArenaAbiModeV_scratchWellFormed 4096⟩,
      fun _ h => lkSfArenaDom_implies_wellFormed h, trivial, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelModeVIns :=
        of_decide_eq_true (lkSfArenaModeVDom_implies_trustedPin hdom).2.2.2.2.2.2
      subst heq; exact ⟨nvSfModelObsModeV, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩
    · intro ins obs _ hx
      rcases hx with ⟨_, _, habi, _, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, he, _⟩
      · exact absurd habi.symm nvSfModelPlainAbi_ne_modeV
      · refine ⟨lkSingleFileNativePostB8_of_seq fun _ => ?_,
          lkSingleFileNativePostStd3_of_seq fun _ => ?_, fun _ => by decide⟩
        · obtain ⟨bud', lk', e', hseq, _⟩ := nvSf_false_seqB8; exact ⟨bud', lk', e', hseq⟩
        · obtain ⟨lk', e', hseq, _⟩ := nvSf_false_seqStd3; exact ⟨lk', e', hseq⟩
      · exact absurd he (by decide)
  specModeVAccepts := by
    refine ⟨⟨rfl, ⟨0, rfl, show 0 < 1 from by decide⟩, lkSfArenaAbiModeV_scratchWellFormed 4096⟩,
      fun _ h => lkSfArenaDom_implies_wellFormed h, trivial, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelModeVIns :=
        of_decide_eq_true (lkSfArenaModeVDom_implies_trustedPin hdom).2.2.2.2.2.2
      subst heq; exact ⟨nvSfModelObsModeV, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩
    · intro ins obs _ hx _
      rcases hx with ⟨_, _, habi, _, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, he, _⟩
      · exact absurd habi.symm nvSfModelPlainAbi_ne_modeV
      · exact ⟨rfl, by decide, nvSfModelJitCopyXor_ok arch, nvSf_false_seqB8⟩
      · exact absurd he (by decide)

private noncomputable def nvSfModelDualWitnessRoAt (arch : NativeArch) :
    LkSingleFileDualWitnessCertRoAt (nvSfModelRoSem arch) (nvSfModelJitBackend arch) where
  image := nvSfModelRoImage arch
  entry := lkSfArenaEntrySym
  hEntry := rfl
  hArchEq := rfl
  declsOf := fun _ => [nvSfFalseDecl]
  abiPlain := nvSfModelPlainAbi
  domPlain := lkSfArenaDom nvSfModelPlainAbi 4096 (fun ins => decide (ins = nvSfModelPlainIns))
  insPlain := nvSfModelPlainIns
  hdomPlain := by decide
  hDeclsPlainNonEmpty := by decide
  specPlainB8 := by
    refine ⟨rfl, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelPlainIns :=
        of_decide_eq_true (lkSfArenaDom_implies_arenaDom hdom).2.2
      subst heq; exact ⟨nvSfModelObsPlain, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro ins obs _ hx
      rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, habi, _, _⟩
      · exact lkSingleFileNativePostB8_of_seq fun _ => by
          obtain ⟨bud', lk', e', hseq, _⟩ := nvSf_false_seqB8; exact ⟨bud', lk', e', hseq⟩
      · exact absurd habi nvSfModelPlainAbi_ne_modeV
  specPlainStd3 := by
    refine ⟨rfl, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelPlainIns :=
        of_decide_eq_true (lkSfArenaDom_implies_arenaDom hdom).2.2
      subst heq; exact ⟨nvSfModelObsPlain, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro ins obs _ hx
      rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, habi, _, _⟩
      · exact lkSingleFileNativePostStd3_of_seq fun _ => by
          obtain ⟨lk', e', hseq, _⟩ := nvSf_false_seqStd3; exact ⟨lk', e', hseq⟩
      · exact absurd habi nvSfModelPlainAbi_ne_modeV
  specPlainAccepts := by
    refine ⟨rfl, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelPlainIns :=
        of_decide_eq_true (lkSfArenaDom_implies_arenaDom hdom).2.2
      subst heq; exact ⟨nvSfModelObsPlain, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro ins obs _ hx _
      rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, habi, _, _⟩
      · exact ⟨rfl, nvSf_false_seqB8⟩
      · exact absurd habi nvSfModelPlainAbi_ne_modeV
  abiModeV := nvSfModelModeVAbi
  domModeV := LkSfArenaModeVDom 4096 nvSfModelTrustedMvBytes
    (fun ins => decide (ins = nvSfModelModeVIns))
  insModeV := nvSfModelModeVIns
  hdomModeV := by decide
  hDeclsModeVNonEmpty := by decide
  hfitCopyXor := rfl
  jitImgCopyXor := nvSfJitModelImage arch
  hCompileCopyXor := by simp [nvSfModelJitBackend]
  specModeV := by
    refine ⟨rfl, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelModeVIns :=
        of_decide_eq_true (lkSfArenaModeVDom_implies_trustedPin hdom).2.2.2.2.2.2
      subst heq; exact ⟨nvSfModelObsModeV, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro ins obs _ hx
      rcases hx with ⟨_, _, habi, _, _⟩ | ⟨_, _, _, _, rfl⟩
      · exact absurd habi.symm nvSfModelPlainAbi_ne_modeV
      · refine ⟨lkSingleFileNativePostB8_of_seq fun _ => ?_,
          lkSingleFileNativePostStd3_of_seq fun _ => ?_, fun _ => by decide⟩
        · obtain ⟨bud', lk', e', hseq, _⟩ := nvSf_false_seqB8; exact ⟨bud', lk', e', hseq⟩
        · obtain ⟨lk', e', hseq, _⟩ := nvSf_false_seqStd3; exact ⟨lk', e', hseq⟩
  specModeVAccepts := by
    refine ⟨rfl, ?_, ?_⟩
    · intro ins hdom
      have heq : ins = nvSfModelModeVIns :=
        of_decide_eq_true (lkSfArenaModeVDom_implies_trustedPin hdom).2.2.2.2.2.2
      subst heq; exact ⟨nvSfModelObsModeV, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro ins obs _ hx _
      rcases hx with ⟨_, _, habi, _, _⟩ | ⟨_, _, _, _, rfl⟩
      · exact absurd habi.symm nvSfModelPlainAbi_ne_modeV
      · exact ⟨rfl, by decide, nvSfModelJitCopyXor_ok arch, nvSf_false_seqB8⟩

/-- **Abstract-Model x86-64 Interface-Satisfiability Check (`0` hypotheses beyond `std3`,
`#assert_std3`):**
uses a 1-byte model `CodeImage` and abstract `nvSfModelSem .x86_64` to verify that all hypotheses
of `LkSingleFileDualWitnessCert` (including `B.sem = sem`, `W.entry = lkSfArenaEntrySym`,
`W.declsOf W.insPlain ≠ []`, `B.compileMod progCopyXor = .ok W.jitImgCopyXor`, unconditional
`e'.constants stdFalseName = some ⟨0, .sort .zero⟩`, and `False` unprovability) are jointly
satisfiable and non-vacuous.
**CANDID SCOPE:** Does NOT execute real `Amd64.Native.byteSem` on compiled `SingleFile` code
(real compiled-image realization under `Amd64.Native.byteSemRoRel` is Wave 4f-1!). -/
theorem nv_lkSingleFile_x64_interface_satisfiable_abstractModel :
    ∃ (sem : NativeSem) (B : JitWpBackend) (W : LkSingleFileDualWitnessCert sem B),
      W.image.arch = .x86_64 ∧ B.arch = .x86_64 ∧ B.sem = sem ∧
      W.entry = lkSfArenaEntrySym ∧ W.declsOf W.insPlain ≠ [] ∧ W.declsOf W.insModeV ≠ [] ∧
      W.jitImgCopyXor.arch = .x86_64 ∧ B.compileMod progCopyXor = .ok W.jitImgCopyXor ∧
      (∃ (obsP : NativeObs) (budP : VBudget) (lkP : LkEnv) (eP : SpecVEnv),
        W.image.Returns sem W.entry W.abiPlain W.insPlain obsP ∧
        obsP.rc = 0#64 ∧ WFStd3B (fun k => k ≤ 8) budP eP ∧ TrEnv' lkP eP ∧
        eP.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
        ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budP eP 0 (fun _ => 0) [] t
          (.const stdFalseName [])) ∧
      (∃ (obsV : NativeObs) (jitObs : NativeObs) (budV : VBudget) (lkV : LkEnv) (eV : SpecVEnv),
        W.image.Returns sem W.entry W.abiModeV W.insModeV obsV ∧
        obsV.rc = 0#64 ∧ 1 ≤ decodeModeVHits obsV ∧
        W.jitImgCopyXor.Returns sem jitWpEntrySym
          (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
          #[nvSfSampleInBytes] jitObs ∧
        decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
        WFStd3B (fun k => k ≤ 8) budV eV ∧ TrEnv' lkV eV ∧
        eV.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
        ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budV eV 0 (fun _ => 0) [] t
          (.const stdFalseName [])) := by
  let W := nvSfModelDualWitness .x86_64
  have h1 := nv_lkSingleFile_x64_byteSem_accepts_concrete rfl W
  have h2 := nv_lkSingleFile_x64_byteSem_modeV_accepts_concrete rfl rfl W
  exact ⟨nvSfModelSem .x86_64, nvSfModelJitBackend .x86_64, W,
    h1.1, h2.2.1, h2.2.2.1, h1.2.1, h1.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1,
    h1.2.2.2, h2.2.2.2.2.2.2.2⟩

/-- **Abstract-Model AArch64 Interface-Satisfiability Check (`0` hypotheses beyond `std3`,
`#assert_std3`):**
identical abstract-model joint-satisfiability check for `.aarch64` (does NOT execute real
`Arm64.Native.byteSem`; real compiled-image realization under `Arm64.Native.byteSemRoRel` is
Wave 4f-1!). -/
theorem nv_lkSingleFile_arm64_interface_satisfiable_abstractModel :
    ∃ (sem : NativeSem) (B : JitWpBackend) (W : LkSingleFileDualWitnessCert sem B),
      W.image.arch = .aarch64 ∧ B.arch = .aarch64 ∧ B.sem = sem ∧
      W.entry = lkSfArenaEntrySym ∧ W.declsOf W.insPlain ≠ [] ∧ W.declsOf W.insModeV ≠ [] ∧
      W.jitImgCopyXor.arch = .aarch64 ∧ B.compileMod progCopyXor = .ok W.jitImgCopyXor ∧
      (∃ (obsP : NativeObs) (budP : VBudget) (lkP : LkEnv) (eP : SpecVEnv),
        W.image.Returns sem W.entry W.abiPlain W.insPlain obsP ∧
        obsP.rc = 0#64 ∧ WFStd3B (fun k => k ≤ 8) budP eP ∧ TrEnv' lkP eP ∧
        eP.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
        ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budP eP 0 (fun _ => 0) [] t
          (.const stdFalseName [])) ∧
      (∃ (obsV : NativeObs) (jitObs : NativeObs) (budV : VBudget) (lkV : LkEnv) (eV : SpecVEnv),
        W.image.Returns sem W.entry W.abiModeV W.insModeV obsV ∧
        obsV.rc = 0#64 ∧ 1 ≤ decodeModeVHits obsV ∧
        W.jitImgCopyXor.Returns sem jitWpEntrySym
          (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
          #[nvSfSampleInBytes] jitObs ∧
        decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
        WFStd3B (fun k => k ≤ 8) budV eV ∧ TrEnv' lkV eV ∧
        eV.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
        ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budV eV 0 (fun _ => 0) [] t
          (.const stdFalseName [])) := by
  let W := nvSfModelDualWitness .aarch64
  have h1 := nv_lkSingleFile_arm64_byteSem_accepts_concrete rfl W
  have h2 := nv_lkSingleFile_arm64_byteSem_modeV_accepts_concrete rfl rfl W
  exact ⟨nvSfModelSem .aarch64, nvSfModelJitBackend .aarch64, W,
    h1.1, h2.2.1, h2.2.2.1, h1.2.1, h1.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1,
    h1.2.2.2, h2.2.2.2.2.2.2.2⟩

/-- **Abstract-Model x86-64 `RoAt` Interface-Satisfiability Check (`0` hypotheses beyond `std3`,
`#assert_std3`):**
verifies joint satisfiability of the primary `RoNativeSem` (`LkSingleFileDualWitnessCertRoAt`)
dual-witness contract using a 1-byte model `RoCodeImage` and abstract `nvSfModelRoSem .x86_64`.
**CANDID SCOPE:** Does NOT execute real `Amd64.Native.byteSemRoRel` on compiled `SingleFile`
machine code (Wave 4f-1!). -/
theorem nv_lkSingleFile_x64_roAt_interface_satisfiable_abstractModel :
    ∃ (semRo : RoNativeSem) (B : JitWpBackend) (W : LkSingleFileDualWitnessCertRoAt semRo B),
      W.image.arch = .x86_64 ∧ B.arch = .x86_64 ∧
      W.entry = lkSfArenaEntrySym ∧ W.declsOf W.insPlain ≠ [] ∧ W.declsOf W.insModeV ≠ [] ∧
      W.jitImgCopyXor.arch = .x86_64 ∧ B.compileMod progCopyXor = .ok W.jitImgCopyXor ∧
      (∃ (obsP : NativeObs) (budP : VBudget) (lkP : LkEnv) (eP : SpecVEnv),
        W.image.Returns semRo W.entry W.abiPlain W.insPlain obsP ∧
        obsP.rc = 0#64 ∧ WFStd3B (fun k => k ≤ 8) budP eP ∧ TrEnv' lkP eP ∧
        eP.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
        ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budP eP 0 (fun _ => 0) [] t
          (.const stdFalseName [])) ∧
      (∃ (obsV : NativeObs) (jitObs : NativeObs) (budV : VBudget) (lkV : LkEnv) (eV : SpecVEnv),
        W.image.Returns semRo W.entry W.abiModeV W.insModeV obsV ∧
        obsV.rc = 0#64 ∧ 1 ≤ decodeModeVHits obsV ∧
        W.jitImgCopyXor.Returns B.sem jitWpEntrySym
          (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
          #[nvSfSampleInBytes] jitObs ∧
        decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
        WFStd3B (fun k => k ≤ 8) budV eV ∧ TrEnv' lkV eV ∧
        eV.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
        ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budV eV 0 (fun _ => 0) [] t
          (.const stdFalseName [])) := by
  let W := nvSfModelDualWitnessRoAt .x86_64
  have h1 := nv_lkSingleFile_byteSemRoRel_accepts_concrete W
  have h2 := nv_lkSingleFile_byteSemRoRel_modeV_live_fire W
  obtain ⟨obsP, budP, lkP, eP, hretP, hrcP, _, hwfP, htrP, hFP, hnoFP, _⟩ := h1.2.2
  obtain ⟨obsV, jitObs, budV, lkV, eV, hretV, hrcV, hhitsV, hjRet, hjDec, _, hwfV, htrV, hFV,
    hnoFV⟩ := h2.2.2.2.2
  exact ⟨nvSfModelRoSem .x86_64, nvSfModelJitBackend .x86_64, W,
    rfl, rfl, h1.1, h1.2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1,
    ⟨obsP, budP, lkP, eP, hretP, hrcP, hwfP, htrP, hFP, hnoFP⟩,
    ⟨obsV, jitObs, budV, lkV, eV, hretV, hrcV, hhitsV, hjRet, hjDec, hwfV, htrV, hFV, hnoFV⟩⟩

/-- **Abstract-Model AArch64 `RoAt` Interface-Satisfiability Check (`0` hypotheses beyond `std3`,
`#assert_std3`):**
identical abstract-model `RoNativeSem` joint-satisfiability check for `.aarch64` (does NOT execute
real `Arm64.Native.byteSemRoRel`; Wave 4f-1!). -/
theorem nv_lkSingleFile_arm64_roAt_interface_satisfiable_abstractModel :
    ∃ (semRo : RoNativeSem) (B : JitWpBackend) (W : LkSingleFileDualWitnessCertRoAt semRo B),
      W.image.arch = .aarch64 ∧ B.arch = .aarch64 ∧
      W.entry = lkSfArenaEntrySym ∧ W.declsOf W.insPlain ≠ [] ∧ W.declsOf W.insModeV ≠ [] ∧
      W.jitImgCopyXor.arch = .aarch64 ∧ B.compileMod progCopyXor = .ok W.jitImgCopyXor ∧
      (∃ (obsP : NativeObs) (budP : VBudget) (lkP : LkEnv) (eP : SpecVEnv),
        W.image.Returns semRo W.entry W.abiPlain W.insPlain obsP ∧
        obsP.rc = 0#64 ∧ WFStd3B (fun k => k ≤ 8) budP eP ∧ TrEnv' lkP eP ∧
        eP.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
        ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budP eP 0 (fun _ => 0) [] t
          (.const stdFalseName [])) ∧
      (∃ (obsV : NativeObs) (jitObs : NativeObs) (budV : VBudget) (lkV : LkEnv) (eV : SpecVEnv),
        W.image.Returns semRo W.entry W.abiModeV W.insModeV obsV ∧
        obsV.rc = 0#64 ∧ 1 ≤ decodeModeVHits obsV ∧
        W.jitImgCopyXor.Returns B.sem jitWpEntrySym
          (jitWpAbi nvSfSampleInBytes.length progCopyXor.outLen 8 progCopyXor.maxDepth)
          #[nvSfSampleInBytes] jitObs ∧
        decodeJitWpOk nvSfSampleInBytes.length progCopyXor.outLen jitObs = (4, sampleOutBuf) ∧
        WFStd3B (fun k => k ≤ 8) budV eV ∧ TrEnv' lkV eV ∧
        eV.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
        ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budV eV 0 (fun _ => 0) [] t
          (.const stdFalseName [])) := by
  let W := nvSfModelDualWitnessRoAt .aarch64
  have h1 := nv_lkSingleFile_byteSemRoRel_accepts_concrete W
  have h2 := nv_lkSingleFile_byteSemRoRel_modeV_live_fire W
  obtain ⟨obsP, budP, lkP, eP, hretP, hrcP, _, hwfP, htrP, hFP, hnoFP, _⟩ := h1.2.2
  obtain ⟨obsV, jitObs, budV, lkV, eV, hretV, hrcV, hhitsV, hjRet, hjDec, _, hwfV, htrV, hFV,
    hnoFV⟩ := h2.2.2.2.2
  exact ⟨nvSfModelRoSem .aarch64, nvSfModelJitBackend .aarch64, W,
    rfl, rfl, h1.1, h1.2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1,
    ⟨obsP, budP, lkP, eP, hretP, hrcP, hwfP, htrP, hFP, hnoFP⟩,
    ⟨obsV, jitObs, budV, lkV, eV, hretV, hrcV, hhitsV, hjRet, hjDec, hwfV, htrV, hFV, hnoFV⟩⟩

end

/-! ## `#assert_std3` Axiom Hygiene Audit -/

private theorem lkSfByteSemBridge_std3_bundle : True := by
  let _ := @decodeU64LE_encodeU64LE_one
  let _ := @lkSfArenaAbi_scratchWellFormed
  let _ := @lkSfArenaAbiModeV_scratchWellFormed
  let _ := @lkSfArenaAbi_wellFormed_one
  let _ := @lkSfArenaAbiModeV_wellFormed_two
  let _ := @lkSfArenaDom_implies_arenaDom
  let _ := @lkSfArenaDom_implies_wellFormed
  let _ := @lkSfArenaModeVDom_implies_trustedPin
  let _ := @lkSingleFileNativePostB8_of_seq
  let _ := @lkSingleFileNativePostStd3_of_seq
  let _ := @qbeCallSpecRoAt_of_lkSfArenaWp
  let _ := @lkSingleFile_layer3b_fnSpecGen
  let _ := @lk_sf_check_arena_native_mem_adLayer
  let _ := @lk_sf_check_arena_native_mem_fullMod
  let _ := @lk_sf_check_arena_native_mem_fullSwarMod
  let _ := @lkSingleFile_elf64_sound
  let _ := @lkSingleFile_elf64_text_exact
  let _ := @lkSingleFile_elf64_global_func_sym
  let _ := @lkSingleFile_elf64_reloc_to_sym
  let _ := @lkSingleFile_byteSemRoRel_of_certs_bounded
  let _ := @lkSingleFile_byteSemRoRel_of_certs_unbounded.{0}
  let _ := @lkSingleFile_x64_byteSemRoRel_of_certs.{0}
  let _ := @lkSingleFile_arm64_byteSemRoRel_of_certs.{0}
  let _ := @lkSingleFile_byteSem_of_certs_bounded
  let _ := @lkSingleFile_byteSem_of_certs_unbounded.{0}
  let _ := @lkSingleFile_x64_byteSem_of_certs.{0}
  let _ := @lkSingleFile_arm64_byteSem_of_certs.{0}
  let _ := @nvSfSampleInBytes_enc
  let _ := @nv_progCopyXor_headerOk
  let _ := @nv_progCopyXor_decode
  let _ := @nv_progCopyXor_callSafe
  let _ := @nv_progCopyXor_modCallSpec
  let _ := @nv_progCopyXor_jitWp_returns
  let _ := @nv_lkSingleFile_byteSemRoRel_accepts_concrete
  let _ := @nv_lkSingleFile_byteSemRoRel_modeV_live_fire
  let _ := @nv_lkSingleFile_byteSem_accepts_concrete
  let _ := @nv_lkSingleFile_modeV_live_fire
  let _ := @nv_lkSingleFile_x64_byteSem_accepts_concrete
  let _ := @nv_lkSingleFile_arm64_byteSem_accepts_concrete
  let _ := @nv_lkSingleFile_x64_byteSem_modeV_accepts_concrete
  let _ := @nv_lkSingleFile_arm64_byteSem_modeV_accepts_concrete
  let _ := @nv_lkSingleFile_x64_interface_satisfiable_abstractModel
  let _ := @nv_lkSingleFile_arm64_interface_satisfiable_abstractModel
  let _ := @nv_lkSingleFile_x64_roAt_interface_satisfiable_abstractModel
  let _ := @nv_lkSingleFile_arm64_roAt_interface_satisfiable_abstractModel
  trivial

#assert_std3 lkSfByteSemBridge_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge

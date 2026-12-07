/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.NativeBridge
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# End-to-End x86-64 `byteSem` Native Realization of a C++0 Program (`Cpp0NativeX64Test`)

Strictly arch-isolated leaf test (`0` Arm64 / `Kraken.AArch64` imports, all private imports per M6,
`Cpp.Elab` privately imported per M3, `<= std3`, `0` `@[extern]`):
1. Compiles an idiomatic C++0 program via `cpp0_decl! (wf := true, prune_inline := true)` using
   `namespace`, `static constexpr`, `enum class`, an 8-byte `.regHandle` class `Word` with
   `private:` field + `const` method + `operator==`, a 2-field SROA RAII guard `ScopedScratch`
   restoring `*scratch` on BOTH normal and `TRY`-error paths, `expected<u64, Err>`, `TRY(...)`,
   and unmangled `extern "C" u64 cpp0_native_eval(u64 * scratch, u64 x)`.
2. Proves FrameCalc WP + `ModuleOk` + `QbeCallSpec` once at QBE level (`<= std3`).
3. Certifies SysV x86-64 machine code via `linked_seg_cert!` (`hints := live`) and builds a
   closed host-free `Realization Amd64.Native.byteSem` with `abiClean` and `noBareRelLabel`.
4. Proves end-to-end `eval_x64_end_to_end`, `eval_x64_consistent`, `eval_x64_exists_run`,
   assembler buildability (`#guard buildOk`), and `#assert_std3` on every headline theorem!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0NativeX64Test

open Std Std.ExtHashMap
open Kraken
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 Arm64 / Kraken.AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arm := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arm.isEmpty then
    throwError "Cpp0NativeX64Test leaked Arm64 imports: {arm.toList}"

/-! ## 1. Idiomatic C++0 Program Compiled via `cpp0_decl!` -/

cpp0_decl! (wf := true, prune_inline := true) native_cpp0 "
namespace cpp0_native {

static constexpr u64 ERR_ZERO = 0xDEAD0001ULL;
static constexpr u64 BIAS = 7ULL;

enum class Err : u32 {
  OK = 0,
  ZERO_INPUT = 1
};

class Word {
private:
  u64 m_v;
public:
  inline Word(u64 v) : m_v(v) {}
  inline u64 mix(void) const { return m_v * 3ULL + BIAS; }
  inline bool operator==(Word const & o) const { return m_v == o.m_v; }
};

class ScopedScratch {
private:
  u64 * m_ptr;
  u64 m_saved;
public:
  inline ScopedScratch(u64 * p, u64 temp_val) : m_ptr(p), m_saved(*p) {
    *m_ptr = temp_val;
  }
  inline ~ScopedScratch() {
    *m_ptr = m_saved;
  }
};

static inline expected<u64, Err> check_nonzero(Word const & w) {
  if (w == Word(0ULL)) {
    return expected<u64, Err>::err(Err::ZERO_INPUT);
  }
  return expected<u64, Err>::ok(w.mix());
}

static inline expected<u64, Err> eval_guarded(u64 * scratch, u64 x) {
  ScopedScratch guard(scratch, 0x55ULL);
  TRY(auto v, check_nonzero(Word(x)));
  return expected<u64, Err>::ok(v + *scratch - 0x55ULL);
}

extern \"C\" u64 cpp0_native_eval(u64 * scratch, u64 x) {
  auto res = eval_guarded(scratch, x);
  if (res.is_ok()) {
    return res.value_unchecked();
  }
  return ERR_ZERO;
}

} // namespace cpp0_native
"

/-! ## 2. FrameCalc WP Proof, `ModuleOk` & `QbeUnit` -/

def evalSpec (x : BitVec 64) : BitVec 64 :=
  if x = 0#64 then 0xDEAD0001#64 else x * 3#64 + 7#64

def evalEnv : Env
  | "cpp0_native_eval", [.bits 64, .bits 64], [.bits 64] => fun (p, x, ()) m Q _ =>
      ∃ (v0 : BitVec 64) (R : Mem 64 → Prop),
        (cell64 p v0 ⋆ R) m ∧
        ∀ m', (cell64 p v0 ⋆ R) m' → Q (evalSpec x, ()) m'
  | _, _, _ => fun _ _ _ _ => False

theorem eval_wp (Γ : Env) (p x v0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hm : (cell64 p v0 ⋆ R) m)
    (hQ : ∀ m', (cell64 p v0 ⋆ R) m' → Q (evalSpec x, ()) m') :
    Func.wp Γ cpp0_native_eval_body (p, x, ()) m Q X := by
  dsimp only [Func.wp, cpp0_native_eval_body]
  sym =>
    fsteps
    · tactic =>
        -- `x = 0` (`TRY` error branch, `~ScopedScratch()` restored `*p = v0`)
        have hx0 : x = 0#64 := by assumption
        have heq : (0xDEAD0001#64 : BitVec 64) = evalSpec x := by simp [evalSpec, hx0]
        change Q (0xDEAD0001#64, ()) _
        rw [heq]
        apply hQ
        framecalc
    · tactic =>
        -- `x ≠ 0` (normal return branch, `~ScopedScratch()` restored `*p = v0`)
        have hxne : x ≠ 0#64 := by assumption
        have hval : x * 3#64 + 7#64 + 0x55#64 - 0x55#64 = evalSpec x := by
          simp only [evalSpec, hxne, ↓reduceIte]
          bv_omega
        change Q (x * 3#64 + 7#64 + 0x55#64 - 0x55#64, ()) _
        rw [hval]
        apply hQ
        framecalc

private theorem native_cpp0_acyclic : native_cpp0_module.checkAcyclic = true := by t_kernel_rfl

private theorem native_cpp0_wp :
    ∀ f ∈ native_cpp0_module.fns, ∀ xs m Q X,
      evalEnv f.name f.as f.rs xs m Q X → Func.wp evalEnv f.body xs m Q X := by
  intro f hf
  simp only [native_cpp0_module, native_cpp0_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  intro ⟨p, x, ⟨⟩⟩ m Q X ⟨v0, R, hm, hQ⟩
  exact eval_wp evalEnv p x v0 R m Q X hm hQ

def cpp0Unit : QbeUnit :=
  ⟨native_cpp0_module, evalEnv,
    Module.moduleOk_of_checkAcyclic native_cpp0_acyclic native_cpp0_fns_wf native_cpp0_wp⟩

/-! ## 3. Arch-Free `NativeProc` (`(scratchPtr 0, imm x)` ABI) -/

def evalAbi (x : UInt64) : NativeAbi := .ofArgs #[.scratchPtr 0, .imm x] #[8]
def evalDom (x : UInt64) : NativeDom := nativeArenaDom (evalAbi x)
def evalPost (x : UInt64) : NativePost := fun _ obs => obs.rc = evalSpec x.toBitVec

private theorem scratch_one {scrBufs : List (BitVec 64 × List UInt8)}
    (h : ArenaMatchesScratch scrBufs #[8]) : ∃ p, scrBufs = [(p, List.replicate 8 0)] := by
  obtain ⟨hlen, hval⟩ := h
  rcases scrBufs with _ | ⟨⟨p, bs⟩, _ | ⟨_, _⟩⟩
  · simp at hlen
  · have h0 := hval 0 (by decide)
    simp only [List.getElem_cons_zero] at h0
    exact ⟨p, by rw [h0]; rfl⟩
  · simp at hlen

private theorem arena_cell {inBufs : List (BitVec 64 × List UInt8)} {p : BitVec 64} {m : Mem 64}
    (hm : (arenaMem inBufs ⋆ arenaMem [(p, List.replicate 8 (0 : UInt8))]) m) :
    m =⋆ cell64 p 0#64 ⋆ arenaMem inBufs := by
  have hz : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := by decide
  have h1 : (arenaMem inBufs ⋆ cell64 p 0#64) m := by
    simpa only [arenaMem, Std.ExtHashMap.sep_emp, cell64, hz] using hm
  rwa [sep_comm] at h1

theorem eval_callSpec (x : UInt64) :
    QbeCallSpec cpp0Unit "cpp0_native_eval" (evalAbi x) (evalDom x) (evalPost x) := by
  refine ⟨cpp0_native_eval.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ _ m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  exact eval_wp evalEnv p x.toBitVec 0#64 (arenaMem inBufs) m
    _ _ (arena_cell hm) (fun _ _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩)

def evalProc (x : UInt64) : NativeProc :=
  { unit := cpp0Unit, fn := "cpp0_native_eval", abi := evalAbi x, dom := evalDom x
    post := evalPost x, spec := eval_callSpec x }

theorem evalDom_empty (x : UInt64) : evalDom x #[] = true := rfl

/-! ## 4. SysV x86-64 Certificate & Closed Host-Free `byteSem` Realization -/

open scoped LeanQbe.T in
linked_seg_cert! cpp0X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean native_cpp0_module
  (hints := live) (chunkSize := 1) (compile := true)

def cpp0Exports : List Sym := ["cpp0_native_eval"]

theorem cpp0X64Cert_abiClean : abiClean cpp0X64Cert.code = true := by t_kernel_rfl
theorem cpp0X64Cert_noBareRelLabel : noBareRelLabelProg cpp0X64Cert.code = true := by t_kernel_rfl

noncomputable def cpp0X64Real (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Cert.code = .ok img) :
    Realization byteSem cpp0Unit :=
  realizeLinked cpp0Unit cpp0X64Cert (by decide) img cpp0Exports
    (ImageOk.of_build hbuild) _ (hostsImage_of_build _ _ _ _ hbuild)
    cpp0X64Cert_abiClean (noBareRelLabel_of_build _ _ _ _ hbuild cpp0X64Cert_noBareRelLabel)

/-- End to end on x86-64 `byteSem`: every machine run of the C++0 function returns `evalSpec x`. -/
theorem eval_x64_end_to_end (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Cert.code = .ok img)
    (x : UInt64) {ins : NativeInputs} {obs : NativeObs}
    (hdom : evalDom x ins = true)
    (r : img.Returns byteSem "cpp0_native_eval" (evalAbi x) ins obs) :
    obs.rc = evalSpec x.toBitVec :=
  NativeProc.post_of_returns
    ((cpp0X64Real img hbuild).returns (P := evalProc x) List.mem_cons_self hdom r)

/-- Consistency: no contract of `cpp0_native_eval` is vacuous on x86-64 `byteSem`. -/
theorem eval_x64_consistent (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Cert.code = .ok img)
    (x : UInt64) :
    ¬ QbeCallSpec cpp0Unit "cpp0_native_eval" (evalAbi x) (evalDom x) (fun _ _ => False) :=
  (cpp0X64Real img hbuild).consistent (P := evalProc x) List.mem_cons_self (evalDom_empty x)

/-- Totality: x86-64 `byteSem` has a real machine run returning `evalSpec x` (`x = 0` & `x ≠ 0`). -/
theorem eval_x64_exists_run (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Cert.code = .ok img)
    (x : UInt64) :
    ∃ obs, img.Returns byteSem "cpp0_native_eval" (evalAbi x) #[] obs ∧
      obs.rc = evalSpec x.toBitVec := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    (cpp0X64Real img hbuild).exists_returns (P := evalProc x) List.mem_cons_self (evalDom_empty x)
  exact ⟨obs, hret, hpost⟩

/-- The x86-64 assembler accepts the certified code and exports `cpp0_native_eval` in bounds. -/
def cpp0X64Code : _root_.Program := chunksCode cpp0X64Cert.chunks

def buildX64Ok : Bool :=
  match assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Code with
  | .ok img => img.hasValidEntry "cpp0_native_eval" &&
      img.arch == .x86_64 && decide (0 < img.text.size)
  | .error _ => false

#guard buildX64Ok

#assert_std3 eval_wp
#assert_std3 eval_callSpec
#assert_std3 cpp0X64Cert_abiClean
#assert_std3 cpp0X64Cert_noBareRelLabel
#assert_std3 eval_x64_end_to_end
#assert_std3 eval_x64_consistent
#assert_std3 eval_x64_exists_run

end LeanQbeTest.T.Cpp0NativeX64Test

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free C++0 Program, WP Proof, `QbeUnit`, & `Realization` Lifts (`Cpp0NativeDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `0` hub imports, `Cpp.Elab` privately
imported per M3, `<= std3`, `0` `@[extern]`):
1. Compiles the idiomatic C++0 program once via `cpp0_decl! (wf := true, prune_inline := true)`
   using `namespace`, `static constexpr`, `enum class`, an 8-byte `.regHandle` class `Word` with
   `private:` field + `const` method + `operator==`, a 2-field SROA RAII guard `ScopedScratch`
   restoring `*scratch` on BOTH normal and `TRY`-error paths, `expected<u64, Err>`, `TRY(...)`,
   and unmangled `extern "C" u64 cpp0_native_eval(u64 * scratch, u64 x)`.
2. Proves FrameCalc WP (`eval_wp`), `ModuleOk`, `cpp0Unit : QbeUnit`, and `QbeCallSpec`
   (`eval_callSpec`) once at QBE level (`<= std3`).
3. Exports generic `Realization` end-to-end, consistency, and totality corollaries shared by
   `Cpp0NativeX64Test` and `Cpp0NativeArm64Test`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0NativeDualCommon

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

/-! ## 0. Compile-Time Dual Arch-Isolation Guard (`0` Arm64 / `0` X64 / `0` Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "Cpp0NativeDualCommon"
  checkEnvNoX64OrVll "Cpp0NativeDualCommon"
end

/-! ## 1. Idiomatic C++0 Program Compiled via `elabCpp0Module` (`forceExpose := true`) -/

private meta def nativeCpp0Src : String := "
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

run_cmd
  elabCpp0Module (some `native_cpp0) nativeCpp0Src (forceExpose := true)
    (emitWf := true) (pruneInline := true)

/-! ## 2. FrameCalc WP Proof, `ModuleOk`, & `QbeUnit` -/

@[expose] public def evalSpec (x : BitVec 64) : BitVec 64 :=
  if x = 0#64 then 0xDEAD0001#64 else x * 3#64 + 7#64

public def evalEnv : Env
  | "cpp0_native_eval", [.bits 64, .bits 64], [.bits 64] => fun (p, x, ()) m Q _ =>
      ∃ (v0 : BitVec 64) (R : Mem 64 → Prop),
        (cell64 p v0 ⋆ R) m ∧
        ∀ m', (cell64 p v0 ⋆ R) m' → Q (evalSpec x, ()) m'
  | _, _, _ => fun _ _ _ _ => False

public theorem eval_wp (Γ : Env) (p x v0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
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

public theorem native_cpp0_moduleOk : ModuleOk evalEnv native_cpp0_module :=
  Module.moduleOk_of_checkAcyclic native_cpp0_acyclic native_cpp0_fns_wf native_cpp0_wp

@[expose] public section

def cpp0Unit : QbeUnit :=
  ⟨native_cpp0_module, evalEnv, native_cpp0_moduleOk⟩

/-! ## 3. Arch-Free `NativeProc` (`(scratchPtr 0, imm x)` ABI) & Generic `Realization` Lifts -/

def cpp0Exports : List Sym := ["cpp0_native_eval"]
def evalAbi (x : UInt64) : NativeAbi := .ofArgs #[.scratchPtr 0, .imm x] #[8]
def evalDom (x : UInt64) : NativeDom := nativeArenaDom (evalAbi x)
def evalPost (x : UInt64) : NativePost := fun _ obs => obs.rc = evalSpec x.toBitVec

end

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

public theorem eval_callSpec (x : UInt64) :
    QbeCallSpec cpp0Unit "cpp0_native_eval" (evalAbi x) (evalDom x) (evalPost x) := by
  refine ⟨cpp0_native_eval.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ _ m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  exact eval_wp evalEnv p x.toBitVec 0#64 (arenaMem inBufs) m
    _ _ (arena_cell hm) (fun _ _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩)

private def evalProc (x : UInt64) : NativeProc :=
  { unit := cpp0Unit, fn := "cpp0_native_eval", abi := evalAbi x, dom := evalDom x
    post := evalPost x, spec := eval_callSpec x }

private theorem evalDom_empty (x : UInt64) : evalDom x #[] = true := rfl

public section

theorem eval_end_to_end_of {sem : NativeSem} (R : Realization sem cpp0Unit)
    (hExp : "cpp0_native_eval" ∈ R.exports) (x : UInt64)
    {ins : NativeInputs} {obs : NativeObs}
    (hdom : evalDom x ins = true)
    (r : R.image.Returns sem "cpp0_native_eval" (evalAbi x) ins obs) :
    obs.rc = evalSpec x.toBitVec :=
  NativeProc.post_of_returns (R.returns (P := evalProc x) hExp hdom r)

theorem eval_consistent_of {sem : NativeSem} (R : Realization sem cpp0Unit)
    (hExp : "cpp0_native_eval" ∈ R.exports) (x : UInt64) :
    ¬ QbeCallSpec cpp0Unit "cpp0_native_eval" (evalAbi x) (evalDom x) (fun _ _ => False) :=
  R.consistent (P := evalProc x) hExp (evalDom_empty x)

theorem eval_exists_run_of {sem : NativeSem} (R : Realization sem cpp0Unit)
    (hExp : "cpp0_native_eval" ∈ R.exports) (x : UInt64) :
    ∃ obs, R.image.Returns sem "cpp0_native_eval" (evalAbi x) #[] obs ∧
      obs.rc = evalSpec x.toBitVec := by
  obtain ⟨obs, hret, _, hpost⟩ := R.exists_returns (P := evalProc x) hExp (evalDom_empty x)
  exact ⟨obs, hret, hpost⟩

end

#assert_std3 eval_wp
#assert_std3 eval_callSpec
#assert_std3 eval_end_to_end_of
#assert_std3 eval_consistent_of
#assert_std3 eval_exists_run_of

end LeanQbeTest.T.Cpp0NativeDualCommon

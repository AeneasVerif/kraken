/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Flat
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.PrintQbe
import LeanQbe.T.Frontend.C0.CompileSound
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbeTest.T.Common.StrUtil
import LeanQbeTest.T.Common.StackallocC0Sa2Common
import LeanQbeTest.T.Common.StackallocC0Sa2X64
import LeanQbeTest.T.Common.StackallocC0Sa2Arm64
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.PrintQbe
meta import LeanQbe.T.Frontend.C0.CompileSound
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StrUtil
meta import LeanQbeTest.T.Common.StackallocC0Sa2Common

/-!
# End-to-End SA-2 C0 / C++0 `.memOnly` Local Struct & Array Verification Suite

M6 private-import leaf test (`rdeps == 0`, `<= std3`, `0` `sorry`/`unsafe`/`native_decide`):
1. Frontend `CompileSound` & lowering coverage:
   - C0 `.memOnly` local array + `>8B` struct (`c0_sa2_arr_struct`), loop-scoped `.memOnly`
     struct/array with `break`/`continue` multi-exit `doneLbl` routing (`c0_sa2_loop_break_cont`),
     and caller-pointer spatial non-aliasing (`c0_sa2_caller_disjoint`).
   - C++0 `>7`-field `.memOnly` class + `const T &` + scoped fixed-array RAII guard
     (`cpp0_sa2_memonly_raii`), local array of RAII objects with reverse-order destruction
     (`cpp0_sa2_raii_array`), and stack-allocated polymorphic `.memOnly` hierarchy with dynamic
     `call_table` virtual dispatch (`cpp0_sa2_poly_stack`).
   - Direct exercise of `CompileSound` theorems (`emitZeroMemLExpr_wp`, `memOnly_frame_non_alias`,
     `reclaim_memOnly_frame`, `memOnly_stackalloc_zero_wp`, `lFnToTFlatFn_sound`,
     `lModuleToTFlatFns_sound`).
2. Fail-closed negative diagnostics (zero-length/incomplete stack arrays, `&scalar`, by-value
   `>8B` struct copy in C0, dangling reference to stack `.memOnly` local/array in C++0).
3. Verified `FlatInterp` (`interpFnStack_sound`) + live `#eval` execution vectors.
4. `FastInterp` clean rejection on `.stackalloc` + `Pack64VM` parity on companion pure reference.
5. Live `PrintC` ISO C99 compilation & execution under
   `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`
   verifying bit-exact parity with `FlatInterp`, plus `PrintCpp` and `PrintQbe` emission checks.
6. Dual-arch x86-64 & AArch64 closed host-free `byteSem` `CodeImage.Spec` and `Returns` totality
   theorems, guarded by `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.StackallocC0Sa2Test

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbeTest.T.Common.StrUtil
open LeanQbeTest.T.Common.StackallocC0Sa2Common
open LeanQbeTest.T.Common.StackallocC0Sa2X64
open LeanQbeTest.T.Common.StackallocC0Sa2Arm64

/-! ## 1. Extended C0 & C++0 `.memOnly` Programs (Loops, `break`/`continue`, Polymorphism, RAII) -/

c0_decl! (wf := true, prune_inline := true) c0_sa2_ext "
struct LoopFrame {
  u64 slot0;
  u64 slot1;
  u64 slot2;
};

u64 c0_sa2_loop_break_cont(u64 limit) {
  u64 acc = 0ULL;
  for (u64 i = 0ULL; i < 8ULL; i++) {
    struct LoopFrame fr = {0};
    u64 tmp[2] = {0};
    fr.slot0 = i + 1ULL;
    tmp[1] = i * 3ULL;
    if (i == 1ULL) {
      continue;
    }
    if (i >= limit) {
      break;
    }
    acc += fr.slot0 + tmp[1] + fr.slot2;
  }
  return acc;
}

u64 c0_sa2_caller_disjoint(u64 * caller_p, u64 x) {
  u64 orig = *caller_p;
  struct LoopFrame local_fr = {0};
  u64 local_arr[3] = {0};
  local_fr.slot0 = x + 100ULL;
  local_fr.slot1 = x + 200ULL;
  local_arr[0] = 777ULL;
  local_arr[2] = 888ULL;
  u64 after = *caller_p;
  *caller_p = orig + x;
  return (after - orig) + local_fr.slot0 + local_arr[2] + local_arr[1];
}
"

cpp0_decl! (wf := true, prune_inline := true) cpp0_sa2_ext "
class ElemRaii {
  u64 * m_log;
  u64 m_id;
public:
  inline ElemRaii() : m_log(nullptr), m_id(0ULL) {}
  inline void arm(u64 * log, u64 id) {
    m_log = log;
    m_id = id;
  }
  inline ~ElemRaii() {
    if (m_log != nullptr) {
      *m_log = (*m_log) * 10ULL + m_id;
    }
  }
};

extern \"C\" u64 cpp0_sa2_raii_array(u64 seed) {
  u64 log_box[1] = {0};
  log_box[0] = seed;
  {
    ElemRaii guards[3];
    guards[0].arm(&log_box[0], 1ULL);
    guards[1].arm(&log_box[0], 2ULL);
    guards[2].arm(&log_box[0], 3ULL);
  }
  return log_box[0];
}

class PolyBase {
protected:
  u64 m_bias;
  u64 m_pad[2];
public:
  inline PolyBase(u64 b) : m_bias(b) {
    m_pad[0] = 1ULL;
    m_pad[1] = 2ULL;
  }
  virtual ~PolyBase() {}
  virtual u64 eval(u64 x) const {
    return x + m_bias;
  }
};

class PolyMul : public PolyBase {
  u64 m_scale;
public:
  inline PolyMul(u64 b, u64 s) : PolyBase(b), m_scale(s) {}
  inline ~PolyMul() override {}
  inline u64 eval(u64 x) const override {
    return x * m_scale + m_bias + m_pad[1];
  }
};

static inline u64 invoke_poly_ref(const PolyBase & obj, u64 x) {
  return obj.eval(x);
}

extern \"C\" u64 cpp0_sa2_poly_stack(u64 which, u64 x) {
  if (which == 0ULL) {
    PolyBase base_obj(10ULL);
    return invoke_poly_ref(base_obj, x);
  }
  PolyMul mul_obj(10ULL, 4ULL);
  const PolyBase & base_ref = mul_obj;
  return invoke_poly_ref(base_ref, x);
}
"

/-! ## 2. Direct `CompileSound` Theorem Instantiations (`<= std3`) -/

private def tinyMemLfn : LFn := {
  name := "tiny_zero_sa"
  params := [{ id := 0, name := "x", ty := i64 }]
  rs := [i64]
  body :=
    .stackalloc 8 8 { id := 1, name := "p", ty := i64 } 0 [{ id := 2, name := "out", ty := i64 }]
      ((emitZeroMemLExpr (.var 1 i64) 8 3 1
        (.load i64 (.var 1 i64) { id := 10, name := "z", ty := i64 }
          (.let_ ⟨[i64], [i64, i64], .add i64, [.var 0 i64, .var 10 i64]⟩
            [{ id := 11, name := "sum", ty := i64 }]
            (.jump 0 [i64] [.var 11 i64])))).1)
      (.ret [i64] [.var 2 i64])
  shape := { name := "tiny_zero_sa", params := [("x", i64)], rets := [i64], groups := [] }
}

#guard (lFnToTFlatFn ["c0_abort"] tinyMemLfn).isOk

theorem tinyMem_compileSound_wp (x : BitVec 64) (m : Mem 64)
    {tf : Frontend.C0.TFlatFn}
    (hlfn : lFnToTFlatFn ["c0_abort"] tinyMemLfn = .ok tf) :
    tf.toFn.Wf ∧
    ∃ (has : tf.toFn.as = [i64]) (hrs : tf.toFn.rs = [i64]),
      Func.wp sa2Env tf.toFn.body (has ▸ (x, ())) m
        (hrs ▸ (fun (r, ()) m' => r = x ∧ m' = m : Post [i64]))
        (fun _ _ _ _ => False) := by
  obtain ⟨hwf, _, has0, hrs0, hwpFn⟩ := lFnToTFlatFn_sound hlfn
  cases tf
  dsimp only [Frontend.C0.TFlatFn.toFn, tinyMemLfn, List.map] at has0 hrs0 hwpFn ⊢
  subst has0 hrs0
  refine ⟨hwf, rfl, rfl, hwpFn sa2Env (fun f hf _ _ _ _ _ _ hΓ => by
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hf
    subst hf; nomatch hΓ) (x, ()) m _ _ ?_⟩
  refine memOnly_stackalloc_zero_wp (H := Eq m) rfl rfl (by decide) (by decide) rfl ?_
  intro p _ m_zero hm_zero done hdone ρ' J' hρ' hJ'
  have hz_cell : (cell64 p 0#64 ⋆ Eq m) m_zero := by
    have h1 : (Eq m ⋆ cell64 p (BitVec.ofInt 64 (Int.ofBytes (List.replicate 8 (0 : UInt8)))))
        m_zero :=
      Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ hb => LeanQbe.T.FC.cell64_of_bytes p _ rfl _ hb) hm_zero
    have h0 : BitVec.ofInt 64 (Int.ofBytes (List.replicate 8 (0 : UInt8))) = 0#64 := by decide
    rw [h0] at h1
    exact sep_cast h1 (by ac_rfl)
  have hp_eval : LArg.eval ρ' i64 (.var 1 i64) = some p := by
    dsimp only [LArg.eval, VEnv.get]; rw [hρ' 1 (by decide)]; rfl
  refine ⟨rfl, p, hp_eval, 0#64, loadVal_cell64 hz_cell, ?_⟩
  have hx_eval : LArg.eval (ρ'.set 10 i64 0#64) i64 (.var 0 i64) = some x := by
    dsimp only [LArg.eval, VEnv.get, VEnv.set]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [hρ' 0 (by decide)]; rfl
  have hz_eval : LArg.eval (ρ'.set 10 i64 0#64) i64 (.var 10 i64) = some 0#64 := rfl
  refine ⟨rfl, (x, 0#64, ()), by dsimp only [Frontend.C0.evalArgs]; rw [hx_eval, hz_eval], ?_⟩
  dsimp only [OpCode.wp, lift2, VEnv.bind]
  have hdone_get : J'.get 0 [i64] = some done := by
    dsimp only [JEnv.get]; rw [hJ' 0 (by decide)]; rfl
  refine ⟨done, (x + 0#64, ()), hdone_get, rfl, hdone (x + 0#64, ()) m_zero ?_⟩
  have hm_rev : (Eq m ⋆ bytes p (List.replicate 8 (0 : UInt8))) m_zero := hm_zero
  refine reclaim_memOnly_frame hm_rev rfl ?_
  intro m' hm'
  subst hm'
  exact ⟨rfl, (x + 0#64, ()), rfl, BitVec.add_zero x, rfl⟩

private def tinyMemLmod : LModule := { fns := [tinyMemLfn], externs := [], exits := [] }

#guard (tinyMemLmod.fns.mapM (lFnToTFlatFn ["c0_abort"])).isOk

theorem tinyMemLmod_sound (tfs : List Frontend.C0.TFlatFn)
    (h : tinyMemLmod.fns.mapM (lFnToTFlatFn ["c0_abort"]) = .ok tfs) :
    (∀ f ∈ tflatFnsToFns tfs, f.Wf) ∧
    ∃ tf, tfs = [tf] ∧ tf.name = "tiny_zero_sa" ∧
      lFnToTFlatFn ["c0_abort"] tinyMemLfn = .ok tf := by
  obtain ⟨hwf, hrel⟩ := lModuleToTFlatFns_sound h
  refine ⟨hwf, ?_⟩
  cases tfs with
  | nil => exact False.elim hrel
  | cons tf rest =>
    cases rest with
    | nil => exact ⟨tf, rfl, hrel.1.symm, hrel.2.1⟩
    | cons _ _ => exact False.elim hrel.2.2

private def c0SampleSrc : String :=
  "struct S16 { u64 a; u64 b; };
   u64 f(u64 x) { struct S16 s = {0}; u64 a[2] = {0}; s.a = x; a[1] = 3ULL;
                  return s.a + a[1]; }"

#guard (compileC0Source ["c0_abort"] c0SampleSrc).isOk

private def cpp0SampleSrc : String :=
  "struct Big9 { u64 a0,a1,a2,a3,a4,a5,a6,a7,a8; };
   extern \"C\" u64 g(u64 x) { Big9 b = {0}; b.a0 = x; b.a8 = 5ULL;
                               return b.a0 + b.a8; }"

#guard (compileCpp0ToFns cpp0SampleSrc).isOk

/-! ## 3. Fail-Closed Negative Diagnostics -/

#guard errContains (compileC0Source [] "u32 bad(void) { u32 a[0] = {0}; return 0u; }")
  "length must be positive"
#guard errContains (compileC0Source [] "u32 bad(void) { u32 a[] = {0}; return 0u; }")
  "explicit positive constant length"
#guard errContains (compileC0Source [] "u32 bad(u32 x) { u32 y = x; u32 *p = &y; return *p; }")
  "cannot take address of local variable"
#guard errContains (compileC0Source []
  "struct B { u64 a; u64 b; }; u64 bad(struct B *p) { struct B s = *p; return s.a; }")
  "requires '= {0}' initializer"

#guard errContains (compileCpp0ToC0 "u32 bad(void) { u32 a[0] = {0}; return 0u; }")
  "length must be positive"
#guard errContains (compileCpp0ToC0 "u32 bad(void) { u32 a[] = {0}; return 0u; }")
  "explicit constant length"
#guard errContains (compileCpp0ToC0 "u32 bad(u32 x) { u32 y = x; u32 *p = &y; return *p; }")
  "cannot take address of local variable"
#guard errContains (compileCpp0ToC0
  "const u32 & bad(void) { u32 a[4] = {0}; return a[1]; }")
  "dangling reference"
#guard errContains (compileCpp0ToC0
  "struct Big8 { u64 a,b,c,d,e,f,g,h; };
   const u64 & bad(void) { Big8 s = {0}; return s.a; }")
  "dangling reference"

/-! ## 4. Verified `FlatInterp` (`interpFnStack_sound`) & Live Execution Vectors -/

theorem flatInterp_sa2C0_sound (x : BitVec 64) (m : Mem 64) (fuel : Nat) :
    InterpOk (fun r m' => r = (3#64 * x + 27#64, ()) ∧ m' = m) (fun _ _ _ _ => False)
      (interpFnStack sa2Mod fuel sa2C0Fn (x, ()) m) :=
  interpFnStack_sound sa2Mod (Env.ofModule sa2Mod sa2Env) (sa2Mod_moduleOk.env_sound rfl)
    sa2C0Fn (x, ()) m _ _ sa2C0_wf
    (sa2C0_wp (Env.ofModule sa2Mod sa2Env) x m _ _ ⟨rfl, rfl⟩) fuel

theorem flatInterp_sa2Cpp0_sound (x : BitVec 64) (m : Mem 64) (fuel : Nat) :
    InterpOk (fun r m' => r = (2#64 * x + 43#64, ()) ∧ m' = m) (fun _ _ _ _ => False)
      (interpFnStack sa2Mod fuel sa2Cpp0Fn (x, ()) m) :=
  interpFnStack_sound sa2Mod (Env.ofModule sa2Mod sa2Env) (sa2Mod_moduleOk.env_sound rfl)
    sa2Cpp0Fn (x, ()) m _ _ sa2Cpp0_wf
    (sa2Cpp0_wp (Env.ofModule sa2Mod sa2Env) x m _ _ ⟨rfl, rfl⟩) fuel

private def sa2ExtMod : Module :=
  ⟨c0_sa2_ext_fns ++ cpp0_sa2_ext_fns, [], ["c0_abort"], []⟩

private def runSa2C0 (x : BitVec 64) : Option (BitVec 64) :=
  match interpFnStack sa2Mod 400 sa2C0Fn (x, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runSa2Cpp0 (x : BitVec 64) : Option (BitVec 64) :=
  match interpFnStack sa2Mod 400 sa2Cpp0Fn (x, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runLoopBreakCont (lim : BitVec 64) : Option (BitVec 64) :=
  match interpFnStack sa2ExtMod 2000 c0_sa2_loop_break_cont (lim, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runCallerDisjoint (initCell x : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  let cAddr : BitVec 64 := 0x4000_0000#64
  let m0 : Mem 64 := (Int.toBytes 8 initCell.toInt).At cAddr
  match interpFnStack sa2ExtMod 800 c0_sa2_caller_disjoint (cAddr, x, ()) m0 with
  | .ok (r, ()) mOut =>
    match loadVal mOut i64 cAddr with
    | some finalCell => some (r, finalCell)
    | none => none
  | _ => none

private def runRaiiArray (seed : BitVec 64) : Option (BitVec 64) :=
  match interpFnStack sa2ExtMod 1500 cpp0_sa2_raii_array (seed, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

private def runPolyStack (which x : BitVec 64) : Option (BitVec 64) :=
  match interpFnStack sa2ExtMod 1500 cpp0_sa2_poly_stack (which, x, ()) ∅ with
  | .ok (r, ()) _ => some r
  | _ => none

/-- info: (some 27#64, some 57#64, some 43#64, some 63#64) -/
#guard_msgs in
#eval (runSa2C0 0#64, runSa2C0 10#64, runSa2Cpp0 0#64, runSa2Cpp0 10#64)

/-- info: (some 1#64, some 23#64, some (993#64, 542#64), some 7321#64, some 15#64, some 32#64) -/
#guard_msgs in
#eval (runLoopBreakCont 2#64,
       runLoopBreakCont 4#64,
       runCallerDisjoint 537#64 5#64,
       runRaiiArray 7#64,
       runPolyStack 0#64 5#64,
       runPolyStack 1#64 5#64)

/-! ## 5. `FastInterp` Rejection & `Pack64VM` Companion Reference Parity -/

theorem fastInterp_rejects_sa2Mod :
    (match FastInterp.compile sa2Mod with
     | .error (.unsupportedConstruct "c0_sa2_arr_struct" "unsupported stackalloc") => true
     | _ => false) = true := by
  decide

private meta def sa2RefC0Fn : Fn where
  name := "c0_sa2_ref"
  as := [i64]
  rs := [i64]
  body _ _ := fun (x, ()) =>
    .let_ ⟨.mul i64, (.var x, .imm 3#64, ())⟩ fun (x3, ()) =>
    .let_ ⟨.add i64, (.var x3, .imm 27#64, ())⟩ fun (r, ()) =>
    .ret (.var r, ())

private meta def sa2RefCpp0Fn : Fn where
  name := "cpp0_sa2_ref"
  as := [i64]
  rs := [i64]
  body _ _ := fun (x, ()) =>
    .let_ ⟨.mul i64, (.var x, .imm 2#64, ())⟩ fun (x2, ()) =>
    .let_ ⟨.add i64, (.var x2, .imm 43#64, ())⟩ fun (r, ()) =>
    .ret (.var r, ())

private meta def sa2RefMod : Module := ⟨[sa2RefC0Fn, sa2RefCpp0Fn], [], [], []⟩

private meta def runFastInterpRef (fn : String) (x : BitVec 64) : Option (BitVec 64) :=
  match FastInterp.compile sa2RefMod with
  | .ok prog =>
    let progF := FastInterp.fuse (FastInterp.slotAlloc prog)
    match FastInterp.AVM.run progF 200
        (FastInterp.AVM.init progF fn [UInt64.ofBitVec x] ∅) with
    | .done rets _ => (rets[0]?).map (·.toBitVec)
    | _ => none
  | .error _ => none

/-- info: true -/
#guard_msgs in
#eval ([0#64, 1#64, 10#64, 99#64].all fun x =>
        runFastInterpRef "c0_sa2_ref" x == runSa2C0 x &&
        runFastInterpRef "cpp0_sa2_ref" x == runSa2Cpp0 x)

/-! ## 6. Live `PrintC` C99 ASan+UBSan Native Execution + `PrintCpp` & `PrintQbe` Checks -/

private meta def checkPrintersSa2 : Bool :=
  let cOk := match PrintC.ppTModule sa2Mod with
    | .ok cSrc =>
      strContains cSrc "TQBE_ALIGNED(8)" &&
      strContains cSrc "c0_sa2_arr_struct" &&
      strContains cSrc "cpp0_sa2_memonly_raii"
    | .error _ => false
  let cppOk := match PrintCpp.ppTModule sa2Mod with
    | .ok cppSrc =>
      strContains cppSrc "alignas(8)" &&
      strContains cppSrc "c0_sa2_arr_struct" &&
      strContains cppSrc "cpp0_sa2_memonly_raii"
    | .error _ => false
  let qbeOk := match PrintQbe.module sa2Mod with
    | .ok qbeSrc =>
      strContains qbeSrc "alloc8 32" &&
      strContains qbeSrc "alloc8 64" &&
      strContains qbeSrc "alloc8 24"
    | .error _ => false
  cOk && cppOk && qbeOk

/-- info: true -/
#guard_msgs in
#eval checkPrintersSa2

private def sa2AllCMod : Module :=
  ⟨sa2Mod.fns ++ c0_sa2_ext_fns ++ cpp0_sa2_ext_fns, [], ["c0_abort"], []⟩

private def sa2AsanDriverC : String :=
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "void c0_abort(uint32_t ln) { (void)ln; abort(); }\n" ++
  "extern uint64_t c0_sa2_arr_struct(uint64_t);\n" ++
  "extern uint64_t cpp0_sa2_memonly_raii(uint64_t);\n" ++
  "extern uint64_t c0_sa2_loop_break_cont(uint64_t);\n" ++
  "extern uint64_t c0_sa2_caller_disjoint(uint64_t, uint64_t);\n" ++
  "extern uint64_t cpp0_sa2_raii_array(uint64_t);\n" ++
  "extern uint64_t cpp0_sa2_poly_stack(uint64_t, uint64_t);\n" ++
  "int main(void) {\n" ++
  "  uint64_t cell = 537ULL;\n" ++
  "  uint64_t r_disj = c0_sa2_caller_disjoint((uint64_t)(uintptr_t)&cell, 5ULL);\n" ++
  "  printf(\"%llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu\\n\",\n" ++
  "    (unsigned long long)c0_sa2_arr_struct(0ULL),\n" ++
  "    (unsigned long long)c0_sa2_arr_struct(10ULL),\n" ++
  "    (unsigned long long)cpp0_sa2_memonly_raii(0ULL),\n" ++
  "    (unsigned long long)cpp0_sa2_memonly_raii(10ULL),\n" ++
  "    (unsigned long long)c0_sa2_loop_break_cont(2ULL),\n" ++
  "    (unsigned long long)c0_sa2_loop_break_cont(4ULL),\n" ++
  "    (unsigned long long)r_disj,\n" ++
  "    (unsigned long long)cell,\n" ++
  "    (unsigned long long)cpp0_sa2_raii_array(7ULL),\n" ++
  "    (unsigned long long)cpp0_sa2_poly_stack(0ULL, 5ULL),\n" ++
  "    (unsigned long long)cpp0_sa2_poly_stack(1ULL, 5ULL));\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show Lean.MetaM Unit from do
  let cSrc ← match PrintC.ppTModule sa2AllCMod with
    | .ok s => pure s
    | .error e => throwError "PrintC.ppTModule failed on sa2AllCMod: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sa2_c0_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "sa2_mod.c"
    let drvFile := dir / "sa2_drv.c"
    let binFile := dir / "sa2_asan_bin"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile sa2AsanDriverC
    let _ ← runCmdIO "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-Wno-unused-function", "-Wno-unused-label", "-Wno-unused-variable"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let outRaw ← runCmdIO binFile.toString #[]
    let got := outRaw.trimAscii.toString
    let expectedVals : List Nat :=
      [ (runSa2C0 0#64).getD 0#64 |>.toNat
      , (runSa2C0 10#64).getD 0#64 |>.toNat
      , (runSa2Cpp0 0#64).getD 0#64 |>.toNat
      , (runSa2Cpp0 10#64).getD 0#64 |>.toNat
      , (runLoopBreakCont 2#64).getD 0#64 |>.toNat
      , (runLoopBreakCont 4#64).getD 0#64 |>.toNat
      , ((runCallerDisjoint 537#64 5#64).map (·.1.toNat)).getD 0
      , ((runCallerDisjoint 537#64 5#64).map (·.2.toNat)).getD 0
      , (runRaiiArray 7#64).getD 0#64 |>.toNat
      , (runPolyStack 0#64 5#64).getD 0#64 |>.toNat
      , (runPolyStack 1#64 5#64).getD 0#64 |>.toNat ]
    let want := String.intercalate " " (expectedVals.map toString)
    unless got == want do
      throwError "PrintC ASan+UBSan mismatch:\n  got:  {got}\n  want: {want}"
  finally
    IO.FS.removeDirAll dir

/-! ## 7. Dual-Arch x86-64 & AArch64 Closed `byteSem` Summary Theorem -/

theorem dual_arch_sa2_byteSem_total :
    (∃ (img : CodeImage) (sem : NativeSem),
      img.arch = .x86_64 ∧ sem.arch = .x86_64 ∧
      (∀ x : UInt64,
        img.Spec sem (sa2Dom x) "c0_sa2_arr_struct" (sa2Abi x) (sa2C0Post x) ∧
        (∃ obs, img.Returns sem "c0_sa2_arr_struct" (sa2Abi x) #[] obs ∧ sa2C0Post x #[] obs) ∧
        img.Spec sem (sa2Dom x) "cpp0_sa2_memonly_raii" (sa2Abi x) (sa2Cpp0Post x) ∧
        (∃ obs, img.Returns sem "cpp0_sa2_memonly_raii" (sa2Abi x) #[] obs ∧
          sa2Cpp0Post x #[] obs))) ∧
    (∃ (img : CodeImage) (sem : NativeSem),
      img.arch = .aarch64 ∧ sem.arch = .aarch64 ∧
      (∀ x : UInt64,
        img.Spec sem (sa2Dom x) "c0_sa2_arr_struct" (sa2Abi x) (sa2C0Post x) ∧
        (∃ obs, img.Returns sem "c0_sa2_arr_struct" (sa2Abi x) #[] obs ∧ sa2C0Post x #[] obs) ∧
        img.Spec sem (sa2Dom x) "cpp0_sa2_memonly_raii" (sa2Abi x) (sa2Cpp0Post x) ∧
        (∃ obs, img.Returns sem "cpp0_sa2_memonly_raii" (sa2Abi x) #[] obs ∧
          sa2Cpp0Post x #[] obs))) :=
  ⟨sa2X64_byteSem_total, sa2Arm64_byteSem_total⟩

/-! ## 8. `#assert_std3` Kernel Axiom Guards -/

#assert_std3 LeanQbe.T.Frontend.C0.LExpr.wp_stackalloc
#assert_std3 LeanQbe.T.Frontend.C0.emitZeroMemStraight_wp
#assert_std3 LeanQbe.T.Frontend.C0.emitZeroMemLoop_wp
#assert_std3 LeanQbe.T.Frontend.C0.emitZeroMemLExpr_wp
#assert_std3 LeanQbe.T.Frontend.C0.memOnly_frame_non_alias
#assert_std3 LeanQbe.T.Frontend.C0.reclaim_memOnly_frame
#assert_std3 LeanQbe.T.Frontend.C0.memOnly_stackalloc_zero_wp
#assert_std3 LeanQbe.T.Frontend.C0.promoteExitCalls_wp
#assert_std3 LeanQbe.T.Frontend.C0.lFnToTFlatFn_sound
#assert_std3 LeanQbe.T.Frontend.C0.lModuleToTFlatFns_sound
#assert_std3 sa2C0_wf
#assert_std3 sa2Cpp0_wf
#assert_std3 sa2C0_wp
#assert_std3 sa2Cpp0_wp
#assert_std3 sa2Mod_moduleOk
#assert_std3 sa2C0_callSpec
#assert_std3 sa2Cpp0_callSpec
#assert_std3 c0_sa2_loop_break_cont_wf
#assert_std3 c0_sa2_caller_disjoint_wf
#assert_std3 cpp0_sa2_raii_array_wf
#assert_std3 cpp0_sa2_poly_stack_wf
#assert_std3 tinyMem_compileSound_wp
#assert_std3 tinyMemLmod_sound
#assert_std3 flatInterp_sa2C0_sound
#assert_std3 flatInterp_sa2Cpp0_sound
#assert_std3 fastInterp_rejects_sa2Mod
#assert_std3 dual_arch_sa2_byteSem_total

end LeanQbeTest.T.StackallocC0Sa2Test

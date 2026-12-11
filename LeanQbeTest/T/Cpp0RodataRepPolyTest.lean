/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.Rep.Tup
import LeanQbe.T.Logic.Rep.Core
import LeanQbe.T.Logic.Rep.Array
import LeanQbe.T.Logic.Rep.Slice
import LeanQbe.T.Logic.Rep.Owned
import LeanQbe.T.Logic.Rep.Functor
import LeanQbe.T.Logic.Rep.OpsRep
import LeanQbe.T.Logic.Rep.RcOwned
import LeanQbe.T.Logic.Rep.Containers
import LeanQbe.T.Logic.Rep.RoBridge
import LeanQbe.T.Logic.Rep.FrameCalcTactics
import LeanQbe.T.Logic.Rep.RecordElab
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.BlobElab
import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.Frontend.C0.RodataStructElab
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.Rodata
import LeanQbe.T.RodataLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Logic.Rep.FrameCalcTactics
meta import LeanQbe.T.Logic.Rep.RecordElab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.BlobElab
meta import LeanQbe.T.Frontend.C0.RodataModule
meta import LeanQbe.T.Frontend.C0.RodataStructElab
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End C++0 `.rodata`, Template Idioms & `RepPoly` Suite (`Cpp0RodataRepPolyTest`)

Leaf integration test (`rdeps == 0`, M6 private imports only, `<= std3`) covering:
1. Architecture-isolation & zero-meta import closure audit for ALL 10 pure `Rep` modules
   (`Tup`, `Core`, `Array`, `Slice`, `Owned`, `Functor`, `OpsRep`, `RcOwned`, `Containers`,
   `RoBridge`).
2. `RO-5` C++0 `.rodata` (`cpp0_rodata_cstr!`, `cpp0_rodata_and_record_bytes!`,
   `c0_rodata_blob!`, `cpp0_rodata_table!`), SLRO `wpRo` proofs (read-only lookup, mutable
   store + immutable `.rodata` framing, negative write-to-rodata UB rejection), PIC cleanliness,
   `FlatInterp` / `FastInterp` (over `RoDataImage`) / `PrintC` C99 ASan+UBSan 3-way parity.
3. `LeanQbe/T/Logic/Rep` (`RcOwnedRep`, `Containers`, `RoBridge`) algebraic & spatial laws,
   concrete `Func.wp` proof on nested `expected<optional<u64>, u32>` (`ExpArgPred` +
   `OptArgPred`), and concrete `Func.wpRo` proof via `rodataMem_arrayBy_of_bytesRep` +
   `wpRo_load_spanRo_scalar`.
4. Lean 4 `src/kernel/` C++0 template idioms stress suite (`buffer<T, N>`, `rb_map<K, V, Cmp>`,
   `list<T>`, `expr_map<T>`, `obj_ref<T>`, `for_each_fn<F>`, `replace_fn<F>`, lambdas,
   `std::expected<std::optional<u64>, KernelErr>`, `std::optional<std::span<[const] u32>>`,
   `enum class` NTTP, forward-declared explicit specialization, `const T*` vs `T*` ordering)
   linked with `c0AllocMod` with 3-way parity + 0-leak audit.
5. Headline `<= std3` theorem, `#assert_std3`, and `AxiomAudit.checkAllowedAxioms`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0RodataRepPolyTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind LeanQbe.T.Rep
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src.Slab
open scoped LeanQbe.T.FC

/-! ## 1. Architecture Isolation & Zero-Meta `Logic.Rep` Closure Guard -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show CoreM Unit from do
  checkEnvNoArmOrVll "Cpp0RodataRepPolyTest"
  checkEnvNoX64OrVll "Cpp0RodataRepPolyTest"
  let env ← getEnv
  let pureRepMods : List Name :=
    [ `LeanQbe.T.Logic.Rep.Tup
    , `LeanQbe.T.Logic.Rep.Core
    , `LeanQbe.T.Logic.Rep.Array
    , `LeanQbe.T.Logic.Rep.Slice
    , `LeanQbe.T.Logic.Rep.Owned
    , `LeanQbe.T.Logic.Rep.Functor
    , `LeanQbe.T.Logic.Rep.OpsRep
    , `LeanQbe.T.Logic.Rep.RcOwned
    , `LeanQbe.T.Logic.Rep.Containers
    , `LeanQbe.T.Logic.Rep.RoBridge
    ]
  for modName in pureRepMods do
    let some idx := env.header.moduleNames.idxOf? modName
      | throwError "missing module {modName} in import header"
    let mdata := env.header.moduleData[idx]!
    for imp in mdata.imports do
      if imp.module == `Lean || imp.module.toString.startsWith "Lean." then
        throwError "{modName} unexpectedly imports Lean meta module {imp.module}"

end

/-! ## 2. `RO-5` C++0 `.rodata` + SLRO `wpRo` + PIC + 3-Way Parity -/

/-! ### 2.1 `cpp0_rodata_cstr!` Lean Kernel Name Constants & Error Tags -/

cpp0_rodata_cstr! KernelNameInitCore (sym := "k_name_init_core") "Init.Core"
cpp0_rodata_cstr! KernelErrUnknownConst (sym := "k_err_unknown_const") "unknown_const"

theorem kernel_cstr_rodata_laws
    {ro : RoState} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base1 base2 : BitVec 64} {a1 a2 : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hdisj : m.inter ro.mem = ∅)
    (hro1 : (bytes base1 KernelNameInitCore.bytes ⋆ R1) ro.mem)
    (hro2 : (bytes base2 KernelErrUnknownConst.bytes ⋆ R2) ro.mem)
    (hi1 : i < KernelNameInitCore.len + 1)
    (hAddr1 : a1.val = base1 + BitVec.ofNat 64 i)
    (hAddr2 : a2.val = base2 + BitVec.ofNat 64 KernelErrUnknownConst.len)
    (hk1 : wpRo ro Γ Q X
      (k (BitVec.ofNat 8
        (KernelNameInitCore.bytes[i]'(KernelNameInitCore.bytes_length ▸ hi1)).toNat)) m)
    (hk2 : wpRo ro Γ Q X (k 0#8) m) :
    KernelNameInitCore.rodataDef.alignOk = true ∧
      KernelNameInitCore.bytes[KernelNameInitCore.len]? = some 0 ∧
      KernelErrUnknownConst.rodataDef.alignOk = true ∧
      KernelErrUnknownConst.bytes[KernelErrUnknownConst.len]? = some 0 ∧
      wpRo ro Γ Q X (.load i8 a1 k) m ∧
      wpRo ro Γ Q X (.load i8 a2 k) m :=
  ⟨KernelNameInitCore.rodataDef_alignOk,
   KernelNameInitCore.nul_at_end,
   KernelErrUnknownConst.rodataDef_alignOk,
   KernelErrUnknownConst.nul_at_end,
   KernelNameInitCore.loadByte_wpRo hdisj hro1 hi1 hAddr1 hk1,
   KernelErrUnknownConst.loadNul_wpRo hdisj hro2 hAddr2 hk2⟩

#guard KernelNameInitCore.rodataDef.name == "k_name_init_core"
#guard KernelNameInitCore.len == 9
#guard KernelErrUnknownConst.rodataDef.name == "k_err_unknown_const"
#guard KernelErrUnknownConst.len == 13

/-! ### 2.2 `cpp0_rodata!` Lean Kernel `.rodata` Module (`kernRo`) -/

cpp0_rodata_and_record_bytes! (wf := true) kernRo [KernelTag] "
static const u32 kKernelMix[20] = {
  0x428A2F98u, 0x71374491u, 0xB5C0FBCFu, 0xE9B5DBA5u,
  0x3956C25Bu, 0x59F111F1u, 0x923F82A4u, 0xAB1C5ED5u,
  0xD807AA98u, 0x12835B01u, 0x243185BEu, 0x550C7DC3u,
  0x72BE5D74u, 0x80DEB1FEu, 0x9BDC06A7u, 0xC19BF174u,
  0xE49B69C1u, 0xEFBE4786u, 0x0FC19DC6u, 0x240CA1CCu
};

struct KernelTag {
  u32 kind;
  u32 weight;
  u64 flags;
};

static const KernelTag kTags[4] = {
  { 1u, 10u, 100ULL },
  { 2u, 25u, 200ULL },
  { 3u, 50u, 400ULL },
  { 4u, 90u, 800ULL }
};

static const KernelTag kDefaultTag = { 0u, 1u, 0xCAFEULL };

const char * kernel_err_tag(u32 code) {
  if (code == 0u) {
    return \"ok\";
  } else if (code == 1u) {
    return \"unknown_const\";
  } else if (code == 2u) {
    return \"type_mismatch\";
  } else {
    return \"level_mismatch\";
  }
}

u8 kernel_err_first_byte(u32 code) {
  return static_cast<u8>(kernel_err_tag(code)[0]);
}

u32 kernel_cstr_len(const char * s) {
  u32 n = 0u;
  while (static_cast<u8>(s[n]) != 0u) {
    n += 1u;
  }
  return n;
}

u32 kernel_err_tag_len(u32 code) {
  return kernel_cstr_len(kernel_err_tag(code));
}

u32 kernel_mix_get(u32 i) {
  return kKernelMix[i];
}

u32 kernel_tag_weight(u32 i) {
  return kTags[i].weight;
}

u64 kernel_default_flags() {
  return kDefaultTag.flags;
}

u32 kernel_bump_and_mix(u32 * counter, u32 idx) {
  *counter += kKernelMix[idx];
  return *counter;
}
"

private def kernMixU32s : List UInt32 :=
  [ 0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5
  , 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5
  , 0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3
  , 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174
  , 0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC ]

private def kernMixBVs : List (BitVec 32) :=
  kernMixU32s.map (fun w => BitVec.ofNat 32 w.toNat)

private def kernMixVal (i : Nat) : BitVec 32 :=
  kernMixBVs.getD i 0#32

private def kernTagWeights : List UInt32 := [10, 25, 50, 90]

theorem kernRo_checks_std3 :
    (∀ f ∈ kernRo_fns, f.Wf) ∧
      kernRo_module.rodataWf ∧
      kernRo_module.rodataIsPic = true ∧
      (RoState.ofModule 0x1000#64 kernRo_module).isOk = true :=
  ⟨kernRo_fns_wf, kernRo_rodata_wf, kernRo_rodata_pic, by decide⟩

#guard kernRo_module.rodataIsPic == true
#guard kernRo_module.rodata.length >= 6
#guard (RoState.ofModule 0x1000#64 kernRo_module).isOk

/-! ### 2.3 `FlatInterp`, `FastInterp` (over `RoDataImage`) & `PrintC` ASan+UBSan 3-Way Parity -/

private def kernRoPackOrPanic : RoState :=
  match RoState.ofModule 0x1000#64 kernRo_module with
  | .ok ro => ro
  | .error _ => RoState.empty

-- `FlatInterp` parity on `kernRo_module` using `interpModuleRo` with `RoState.ofModule`
#guard (List.range 20).all fun i =>
  match interpModuleRo kernRo_module kernRoPackOrPanic 200 "kernel_mix_get"
      [i32] [i32] (BitVec.ofNat 32 i, ()) ∅ with
  | .ok (v, ()) _ => v == kernMixVal i
  | _ => false

#guard (List.range 4).all fun i =>
  match interpModuleRo kernRo_module kernRoPackOrPanic 200 "kernel_tag_weight"
      [i32] [i32] (BitVec.ofNat 32 i, ()) ∅ with
  | .ok (v, ()) _ => v == BitVec.ofNat 32 (kernTagWeights.getD i 0).toNat
  | _ => false

#guard match interpModuleRo kernRo_module kernRoPackOrPanic 200 "kernel_default_flags"
    [] [i64] () ∅ with
  | .ok (v, ()) _ => v == 0xCAFE#64
  | _ => false

#guard [(0, 'o'), (1, 'u'), (2, 't'), (3, 'l')].all fun (c, ch) =>
  match interpModuleRo kernRo_module kernRoPackOrPanic 200 "kernel_err_first_byte"
      [i32] [i8] (BitVec.ofNat 32 c, ()) ∅ with
  | .ok (v, ()) _ => v == BitVec.ofNat 8 ch.toNat
  | _ => false

#guard [(0, 2), (1, 13), (2, 13), (3, 14)].all fun (c, len) =>
  match interpModuleRo kernRo_module kernRoPackOrPanic 200 "kernel_err_tag"
      [i32] [i64] (BitVec.ofNat 32 c, ()) ∅ with
  | .ok (sp, ()) _ =>
    match interpModuleRo kernRo_module kernRoPackOrPanic 200 "kernel_cstr_len"
        [i64] [i32] (sp, ()) ∅ with
    | .ok (v, ()) _ => v == BitVec.ofNat 32 len
    | _ => false
  | _ => false

#guard
  let mCnt : Mem 64 := (Int.toBytes 4 (7 : Int)).At 0x8000#64
  match interpModuleRo kernRo_module kernRoPackOrPanic 200 "kernel_bump_and_mix"
      [i64, i32] [i32] (0x8000#64, 5#32, ()) mCnt with
  | .ok (v, ()) m' =>
    v == (7#32 + kernMixVal 5) && loadVal m' i32 0x8000#64 == some (7#32 + kernMixVal 5)
  | _ => false

-- Verify `FastInterp` fail-closed boundary on `.roAddr`, and check `FastInterp` parity over a
-- `RoDataImage`-backed companion module (mirroring `RodataWordLoopBoringSslTest`).
#guard match FastInterp.compile kernRo_module with
  | .error (.unsupportedConstruct _ "roAddr not supported") => true
  | _ => false

cpp0_decl! (wf := true) kernRoFast "
struct FastKernelTag {
  u32 kind;
  u32 weight;
  u64 flags;
};

u32 fast_mix_get(const u32 * mix, u32 i) {
  return mix[i];
}

u32 fast_tag_weight(const FastKernelTag * tags, u32 i) {
  return tags[i].weight;
}

u64 fast_default_flags(const FastKernelTag * dflt) {
  return dflt->flags;
}

u32 fast_cstr_len(const char * s) {
  u32 n = 0u;
  while (static_cast<u8>(s[n]) != 0u) {
    n += 1u;
  }
  return n;
}

u32 fast_bump_and_mix(const u32 * mix, u32 * counter, u32 idx) {
  *counter += mix[idx];
  return *counter;
}
"

private def kernFastImage : RoDataImage :=
  RoDataImage.pack
    [ .blob "mix" 4 kKernelMix_rodata.evalByteArray
    , .blob "tags" 8 kTags__ro_bytes_rodata.evalByteArray
    , .blob "dflt" 8 kDefaultTag__ro_bytes_rodata.evalByteArray
    , .blob "str_ok" 1 (cstrBytes "ok")
    , .blob "str_unk" 1 (cstrBytes "unknown_const")
    ]

private def runFastRoCheck (fused : Bool) : Bool := Id.run do
  let prog0 ← match FastInterp.compile kernRoFast_module with
    | .ok p => p
    | .error _ => return false
  let prog := if fused then FastInterp.fuse prog0 else prog0
  let offMix := (kernFastImage.offsetOf "mix").getD 0
  let offTags := (kernFastImage.offsetOf "tags").getD 0
  let offDflt := (kernFastImage.offsetOf "dflt").getD 0
  let offOk := (kernFastImage.offsetOf "str_ok").getD 0
  let offUnk := (kernFastImage.offsetOf "str_unk").getD 0
  let cntOff := kernFastImage.bytes.size + 16
  let m0 : Mem 64 := (kernFastImage.byteList ++ List.replicate 32 (0 : UInt8)).At 0#64
  let m1 := storeMem m0 i32 (BitVec.ofNat 64 cntOff) 7#32
  let run1 (fn : String) (args : List UInt64) (mem : Mem 64) : Option (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 5000 (FastInterp.AVM.init prog fn args mem) with
    | .done [r] m' => some (r, m')
    | _ => none
  let mut ok := true
  for i in [:20] do
    match run1 "fast_mix_get" [offMix.toUInt64, i.toUInt64] m1 with
    | some (r, _) => if r != (kernMixVal i).toNat.toUInt64 then ok := false
    | none => ok := false
  for i in [:4] do
    match run1 "fast_tag_weight" [offTags.toUInt64, i.toUInt64] m1 with
    | some (r, _) => if r != (kernTagWeights.getD i 0).toUInt64 then ok := false
    | none => ok := false
  match run1 "fast_default_flags" [offDflt.toUInt64] m1 with
  | some (r, _) => if r != 0xCAFE then ok := false
  | none => ok := false
  match run1 "fast_cstr_len" [offOk.toUInt64] m1,
        run1 "fast_cstr_len" [offUnk.toUInt64] m1 with
  | some (r0, _), some (r1, _) => if r0 != 2 || r1 != 13 then ok := false
  | _, _ => ok := false
  match run1 "fast_bump_and_mix" [offMix.toUInt64, cntOff.toUInt64, 5] m1 with
  | some (r, _) => if r != (7#32 + kernMixVal 5).toNat.toUInt64 then ok := false
  | none => ok := false
  return ok

#guard runFastRoCheck false
#guard runFastRoCheck true

-- `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule kernRo_module with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"PrintC.ppTModule kernRo_module failed: {e}")
  let hSrc ← match PrintC.ppTHeader kernRo_module with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"PrintC.ppTHeader kernRo_module failed: {e}")
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_cpp0_ro_reppoly_{stamp}"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "kern_ro.h"
    let cPath := tmpDir / "kern_ro.c"
    let dPath := tmpDir / "driver.c"
    let binPath := tmpDir / "kern_ro_bin"
    let mix5 := (kernMixVal 5).toNat
    let mix19 := (kernMixVal 19).toNat
    let bumpExp := (7#32 + kernMixVal 5).toNat
    let driver :=
      "#include <stdint.h>\n" ++
      "#include <stdio.h>\n" ++
      "#include <string.h>\n" ++
      "#include \"kern_ro.h\"\n" ++
      "#define ASSERT(c) do { if (!(c)) return __LINE__; } while (0)\n" ++
      "int main(void) {\n" ++
      s!"  ASSERT(kernel_mix_get(5U) == {mix5}U);\n" ++
      s!"  ASSERT(kernel_mix_get(19U) == {mix19}U);\n" ++
      "  ASSERT(kernel_tag_weight(0U) == 10U);\n" ++
      "  ASSERT(kernel_tag_weight(1U) == 25U);\n" ++
      "  ASSERT(kernel_tag_weight(2U) == 50U);\n" ++
      "  ASSERT(kernel_tag_weight(3U) == 90U);\n" ++
      "  ASSERT(kernel_default_flags() == 0xCAFEULL);\n" ++
      "  ASSERT(kernel_err_first_byte(0U) == (uint8_t)'o');\n" ++
      "  ASSERT(kernel_err_first_byte(1U) == (uint8_t)'u');\n" ++
      "  ASSERT(kernel_err_first_byte(2U) == (uint8_t)'t');\n" ++
      "  ASSERT(kernel_err_first_byte(3U) == (uint8_t)'l');\n" ++
      "  ASSERT(kernel_cstr_len(kernel_err_tag(0U)) == 2U);\n" ++
      "  ASSERT(kernel_cstr_len(kernel_err_tag(1U)) == 13U);\n" ++
      "  ASSERT(kernel_cstr_len(kernel_err_tag(2U)) == 13U);\n" ++
      "  ASSERT(kernel_cstr_len(kernel_err_tag(3U)) == 14U);\n" ++
      "  uint32_t cnt = 7U;\n" ++
      s!"  ASSERT(kernel_bump_and_mix((uint64_t)(uintptr_t)&cnt, 5U) == {bumpExp}U);\n" ++
      s!"  ASSERT(cnt == {bumpExp}U);\n" ++
      "  return 0;\n" ++
      "}\n"
    IO.FS.writeFile hPath hSrc
    IO.FS.writeFile cPath cSrc
    IO.FS.writeFile dPath driver
    let comp ← IO.Process.output {
      cmd := "/usr/bin/gcc"
      args := #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
               , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
               , "-I", tmpDir.toString, "-I", "LeanQbe/T/Runtime"
               , cPath.toString, dPath.toString, "-o", binPath.toString ]
    }
    if comp.exitCode != 0 then
      throw (IO.userError s!"gcc kernRo failed:\n{comp.stderr}")
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throw (IO.userError s!"kernRo ASan binary failed (rc={runOut.exitCode}):\n{runOut.stderr}")
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-! ### 2.4 Negative Write-to-Rodata UB Proof & SLRO `wpRo` Proofs (`<= std3`) -/

private def badRoWrite : Func [] [] := tqbe() {
  %p =l roaddr $kKernelMix
  store 0:w, %p
  ret
}

private def badRoWriteMod : Module :=
  { fns := [⟨"bad_ro_write", [], [], badRoWrite⟩], rodata := [kKernelMix_rodata] }

theorem badRoWrite_wf : badRoWrite.Wf := by t_wf_reify

theorem badRoWrite_rejected {ro : RoState} (hconf : RoState.Conforms badRoWriteMod ro)
    (Γ : Env) (m : Mem 64) (hdisj : m.inter ro.mem = ∅) (Q : Post []) (X : XPost) :
    ¬ Func.wpRo ro Γ badRoWrite () m Q X := by
  intro hwp
  obtain ⟨p, R, hp, _, _, _, hsep⟩ := hconf.lookup (d := kKernelMix_rodata) List.mem_cons_self
  dsimp only [Func.wpRo, badRoWrite, wpRo] at hwp
  rcases hwp with ⟨p', hp', hstore⟩
  have hpeq : p' = p := Option.some.inj (hp'.symm.trans hp)
  subst p'
  have hpMem : p ∈ ro.mem := by
    rw [sep_iff] at hsep
    rcases hsep with ⟨m₁, m₂, hu, _, hm₁, _⟩
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    left
    rw [← hm₁, mem_At_iff]
    exact ⟨0, by decide, by simp⟩
  exact storeOk_rodata_false hdisj hpMem (by decide) hstore.1

#guard match interpModuleRoAuto badRoWriteMod 64 "bad_ro_write" [] [] () ∅ with
  | .ub => true | _ => false

private theorem kernMix_slice_eq (i : Nat) (hi : i < 20) :
    BitVec.ofInt 32
      (Int.ofBytes ((kKernelMix_rodata.evalBytes.drop (4 * i)).take 4)) =
      kernMixVal i := by
  have hcases : ∀ k : Fin 20,
      BitVec.ofInt 32
        (Int.ofBytes ((kKernelMix_rodata.evalBytes.drop (4 * k.val)).take 4)) =
        kernMixVal k.val := by
    decide
  exact hcases ⟨i, hi⟩

private theorem kernMix_shl2_eq (idx : BitVec 32) (hi : idx.toNat < 20) :
    idx.setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  omega

/-- Direct SLRO `Func.wpRo` proof of `kernel_mix_get_body` from `RoState.Conforms`,
`kKernelMix_mem_rodata`, `wpRo_roAddr_step_of_conforms`, and `roBlob_load_wpRo` (`<= std3`). -/
theorem kernel_mix_get_wpRo {ro : RoState} (hconf : RoState.Conforms kernRo_module ro)
    (Γ : Env) (idx : BitVec 32) (hi : idx.toNat < 20) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅) (X : XPost) :
    Func.wpRo ro Γ kernel_mix_get_body (idx, ()) m
      (fun r m' => r.1 = kernMixVal idx.toNat ∧ m' = m) X := by
  dsimp only [Func.wpRo, kernel_mix_get_body]
  refine wpRo_roAddr_step_of_conforms hconf kKernelMix_mem_rodata ?_
  intro p R_ro _ _ _ _ hro
  have hlen : kKernelMix_rodata.evalBytes.length ≤ 2 ^ 64 := by decide
  have hoff : 4 * idx.toNat + (Ty.bits 32).bytes ≤ kKernelMix_rodata.evalBytes.length := by
    change 4 * idx.toNat + 4 ≤ 80
    omega
  refine roBlob_load_wpRo (bits := 32) rfl (by decide) hoff hlen hdisj hro ?_
    (kernMix_slice_eq idx.toNat hi) ⟨rfl, rfl⟩
  dsimp only [Arg.val, lift2]
  change p + idx.setWidth 64 <<< 2 = p + BitVec.ofNat 64 (4 * idx.toNat)
  rw [kernMix_shl2_eq idx hi]

/-- SLRO `Func.wpRo` proof of `kernel_bump_and_mix_body`: mutates `cell (t := i32) pCounter`
while keeping immutable `.rodata` disjoint via `storeMem_inter_empty_of_disjoint` (`<= std3`). -/
theorem kernel_bump_and_mix_wpRo {ro : RoState} (hconf : RoState.Conforms kernRo_module ro)
    (Γ : Env) (pCounter : BitVec 64) (oldVal idx : BitVec 32) (hi : idx.toNat < 20)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅)
    (hm : (cell (t := i32) pCounter oldVal ⋆ R) m) (X : XPost) :
    Func.wpRo ro Γ kernel_bump_and_mix_body (pCounter, idx, ()) m
      (fun r m' =>
        r.1 = oldVal + kernMixVal idx.toNat ∧
        (cell (t := i32) pCounter (oldVal + kernMixVal idx.toNat) ⋆ R) m') X := by
  dsimp only [Func.wpRo, kernel_bump_and_mix_body]
  have hloadOld : loadVal (roLoadMem ro.mem m) i32 pCounter = some oldVal :=
    loadVal_roLoadMem_of_mem (loadVal_cell (by decide) hm)
  refine ⟨oldVal, hloadOld, ?_⟩
  refine wpRo_roAddr_step_of_conforms hconf kKernelMix_mem_rodata ?_
  intro p R_ro _ _ _ _ hro
  have hlen : kKernelMix_rodata.evalBytes.length ≤ 2 ^ 64 := by decide
  have hoff : 4 * idx.toNat + (Ty.bits 32).bytes ≤ kKernelMix_rodata.evalBytes.length := by
    change 4 * idx.toNat + 4 ≤ 80
    omega
  refine roBlob_load_wpRo (bits := 32) rfl (by decide) hoff hlen hdisj hro ?_
    (kernMix_slice_eq idx.toNat hi) ?_
  · dsimp only [Arg.val, lift2]
    change p + idx.setWidth 64 <<< 2 = p + BitVec.ofNat 64 (4 * idx.toNat)
    rw [kernMix_shl2_eq idx hi]
  · have hst := store_cell (oldVal + kernMixVal idx.toNat) (by decide) hm
    refine ⟨hst.1, ?_⟩
    have hloadNew :
        loadVal (roLoadMem ro.mem (storeMem m i32 pCounter (oldVal + kernMixVal idx.toNat)))
          i32 pCounter = some (oldVal + kernMixVal idx.toNat) :=
      loadVal_roLoadMem_of_mem (loadVal_cell (by decide) hst.2)
    have hdisj' :
        (storeMem m i32 pCounter (oldVal + kernMixVal idx.toNat)).inter ro.mem = ∅ :=
      storeMem_inter_empty_of_disjoint hdisj hst.1
    exact ⟨oldVal + kernMixVal idx.toNat, hloadNew, rfl, hst.2⟩

/-- Demonstrate `wpRo_roFrame_arrayBy_pure`: framing a mutable `u32` array into `ro.mem` and
recovering it untouched alongside `kernel_mix_get_body`. -/
theorem kernel_mix_with_framed_array_wpRo
    {ro : RoState} (hconf : RoState.Conforms kernRo_module ro)
    (Γ : Env) (arrBase : BitVec 64) (xs : List (BitVec 32)) (idx : BitVec 32)
    (hi : idx.toNat < 20) (m : Mem 64) (hdisj : m.inter ro.mem = ∅)
    (harr : arrayBy Rep.u32 arrBase xs m) :
    Func.wpRo ro Γ kernel_mix_get_body (idx, ()) m
      (fun r m' => (pureSep (r.1 = kernMixVal idx.toNat) ⋆ arrayBy Rep.u32 arrBase xs) m')
      (fun _ _ _ _ => False) := by
  have hmEmp : (arrayBy Rep.u32 arrBase xs ⋆ emp) m := by rwa [sep_emp]
  have hframed :
      Func.wpRo ro Γ kernel_mix_get_body (idx, ()) m
        (fun vs m' => (pureSep (vs.1 = kernMixVal idx.toNat) ⋆ arrayBy Rep.u32 arrBase xs) m')
        (fun g cs exs m' => ((fun _ => False) ⋆ arrayBy Rep.u32 arrBase xs) m') := by
    refine wpRo_roFrame_arrayBy_pure Rep.u32 arrBase xs kernel_mix_get_wf hdisj hmEmp ?_
    intro r m₁ _ hm₁ _ hroDisj _
    have hconf' : RoState.Conforms kernRo_module { ro with mem := ro.mem.union r } := by
      refine ⟨hconf.1, ?_⟩
      obtain ⟨R₀, hR0⟩ := hconf.2
      refine ⟨R₀ ⋆ Eq r, ?_⟩
      exact sep_cast (sep_iff.mpr ⟨ro.mem, r, rfl, hroDisj, hR0, rfl⟩) (by ac_rfl)
    have hmDisj : m₁.inter { ro with mem := ro.mem.union r }.mem = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      exact ExtHashMap.not_mem_empty (emp_iff.mp hm₁ ▸ hk.1)
    have hwp := kernel_mix_get_wpRo hconf' (fun _ _ _ _ _ _ _ => False) idx hi m₁ hmDisj
      (fun _ _ _ _ => False)
    exact wpRo_mono (fun vs m' ⟨hr, hm'⟩ => ⟨hr, hm'.symm ▸ hm₁⟩)
      (fun _ _ _ _ h => h) _ _ hwp
  exact wpRo_mono (fun _ _ h => h)
    (fun _ _ _ _ h => by
      obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h
      exact hF) _ _ hframed

/-! ### 2.5 Enhanced `c0_rodata_blob!` and `cpp0_rodata_table!` Verification -/

c0_rodata_blob! (ty := u32) KernMixBlob
  (RodataDef.ofU32s "kern_mix_blob"
    [ 0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5
    , 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5
    , 0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3
    , 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174
    , 0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC ]).evalByteArray

cpp0_rodata_table! KernTagTable : KernelTag (sym := "k_tags_tbl") := #[
  { kind := 1, weight := 10, flags := 100 },
  { kind := 2, weight := 25, flags := 200 },
  { kind := 3, weight := 50, flags := 400 },
  { kind := 4, weight := 90, flags := 800 }
]

theorem enhanced_blob_and_table_rodata_laws
    {ro : RoState} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pBlob pTbl : BitVec 64} {aBlob aTbl : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} {R1 R2 : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hdisj : m.inter ro.mem = ∅)
    (hro1 : (bytes pBlob KernMixBlob.bytes ⋆ R1) ro.mem)
    (hro2 : (bytes pTbl KernTagTable.bytes ⋆ R2) ro.mem)
    (hiBlob : i < 20) (hiTbl : i < 4)
    (hAddrBlob : aBlob.val = pBlob + BitVec.ofNat 64 (4 * i))
    (hAddrTbl : aTbl.val = pTbl + BitVec.ofNat 64 (16 * i + 4))
    (hkBlob : wpRo ro Γ Q X (k (KernMixBlob.read i)) m)
    (hkTbl : wpRo ro Γ Q X (k (KernTagTable.field_weight i)) m) :
    (KernMixBlob.rodataDef).alignOk = true ∧
      KernTagTable.rodataDefs = [KernTagTable.rodataDef] ∧
      KernTagTable.rodataDef.alignOk = true ∧
      wpRo ro Γ Q X (.load i32 aBlob k) m ∧
      wpRo ro Γ Q X (.load i32 aTbl k) m :=
  ⟨KernMixBlob.rodataDef_alignOk,
   rfl,
   KernTagTable.rodataDef_alignOk,
   KernMixBlob.load_wpRo_nat_off KernMixBlob.bytes_wf hdisj hro1 i hiBlob hAddrBlob hkBlob,
   KernTagTable.load_weight_wpRo KernTagTable.bytes_wf hdisj hro2 i hiTbl hAddrTbl hkTbl⟩

#guard KernMixBlob.len == 20
#guard KernMixBlob.read 0 == 0x428A2F98#32
#guard KernTagTable.count == 4
#guard KernTagTable.field_weight 2 == 50#32

/-! ## 3. `LeanQbe/T/Logic/Rep` (`RcOwnedRep`, `Containers`, `RoBridge`) (`<= std3`) -/

/-! ### 3.1 `RcOwnedRep` / `lean_object*` RC Ownership & FBIP Lifecycle -/

theorem rc_owned_lifecycle_and_fbip
    (heapInv : RcObjHeap (BitVec 64) → Mem 64 → Prop)
    (H : RcObjHeap (BitVec 64)) (pFresh pPers pExcl : BitVec 64)
    (n : BitVec 63) (v0 v1 : BitVec 64) (csSz : BitVec 16) (other tag : BitVec 8)
    (ePers eExcl : RcObjEntry (BitVec 64))
    (hFresh : H pFresh = none)
    (hPers : pPers ≠ 0#64 ∧ isTaggedScalar pPers = false ∧
      H pPers = some ePers ∧ ePers.hdr.isPersistent = true)
    (hExcl : H pExcl = some eExcl ∧ eExcl.hdr.isExcl = true) :
    let O := rcObjRefOwnedRep heapInv
    let s := mkTaggedScalar n
    (O.shareRel H s H ∧ O.dropRel H s H) ∧
      (O.shareRel H pPers H ∧ O.dropRel H pPers H) ∧
      (∃ e', (H.setVal pExcl v1) pExcl = some e' ∧ e'.hdr.isExcl = true ∧ e'.val = v1) ∧
      (let e0 : RcObjEntry (BitVec 64) := { hdr := { rc := 1#32, csSz, other, tag }, val := v0 }
       (((H.insert pFresh e0).incAt pFresh).decAt pFresh).decAt pFresh = H) ∧
      (∀ r r₁ (a : BitVec 64) (P : Mem 64 → Prop),
        O.wf r a → O.shareRel r a r₁ →
        (RaiiStack.cons O.toOwnedRep a P .nil).unwindRel r₁ r) := by
  intro O s
  have hSc : O.isScalar s := isTaggedScalar_mkTaggedScalar n
  have hPr : O.isPersistent H pPers :=
    ⟨hPers.1, hPers.2.1, ePers, hPers.2.2.1, hPers.2.2.2⟩
  refine ⟨O.inc_dec_scalar_noop hSc, O.inc_dec_persistent_noop hPr,
    RcObjHeap.setVal_preserves_excl hExcl.1 hExcl.2 v1,
    RcObjHeap.alloc_inc_dec_drop_zero_leak hFresh,
    fun r r₁ a P hwf hsh => O.inc_dec_zero_leak P hwf hsh⟩

/-! ### 3.2 Representation-Polymorphic Container Specs & RB-Tree Laws -/

theorem rep_containers_laws
    (s : SpanState (BitVec 32)) (k : Nat) (hk : k ≤ s.xs.length) (hlen : s.xs.length < 2 ^ 64)
    (st : ArenaBufState (BitVec 32)) (hstLt : st.xs.length < st.cap)
    (hstFit : BytesRep.u32.size * st.cap ≤ 2 ^ 64)
    (C : CmpSpec Unit (BitVec 64))
    (hAntisym : ∀ a b, C.lt () a b = false → C.lt () b a = false → a = b)
    (t : RBTree (BitVec 64) (BitVec 32)) (hbst : t.BstInv (C.lt ()))
    (k1 k2 : BitVec 64) (v1 : BitVec 32) (hne : C.lt () k1 k2 = true ∨ C.lt () k2 k1 = true)
    (tRb : RBTree (BitVec 64) (BitVec 32)) (hrb : tRb.RbInv (C.lt ()))
    (lay : RBNodeLayout) (hLayEq : lay = RBNodeLayout.ofReps BytesRep.u64 BytesRep.u32)
    (res : LiveAllocMap → Mem 64 → Prop) (hHeap : BitVec 64) :
    (expRepSroa (optRepSroa Rep.u64 (by decide)) Rep.u32).abi.valTys =
      [.bool, .bool, i64, i32] ∧
      SpanArgPred Rep.u32 (s.data, BitVec.ofNat 64 s.xs.length, ()) s =
        (SpanArgPred Rep.u32 (s.data, BitVec.ofNat 64 k, ()) ⟨s.data, s.xs.take k⟩ ⋆
          SpanArgPred Rep.u32 (s.data + BitVec.ofNat 64 (Rep.u32.size * k),
            BitVec.ofNat 64 (s.xs.length - k), ())
            ⟨s.data + BitVec.ofNat 64 (Rep.u32.size * k), s.xs.drop k⟩) ∧
      (∀ F m, (ArenaBufPayload BytesRep.u32 st ⋆ F) m →
        ∃ slot, (BytesRep.u32.atPtr
          (st.data + BitVec.ofNat 64 (BytesRep.u32.size * st.xs.length)) slot ⋆
          (arrayBy Rep.u32 st.data st.xs ⋆
            region (st.data + BitVec.ofNat 64 (BytesRep.u32.size * (st.xs.length + 1)))
              (BytesRep.u32.size * (st.cap - (st.xs.length + 1))) ⋆ F)) m) ∧
      (∀ v F m, (BytesRep.u32.atPtr
          (st.data + BitVec.ofNat 64 (BytesRep.u32.size * st.xs.length)) v ⋆
          (arrayBy Rep.u32 st.data st.xs ⋆
            region (st.data + BitVec.ofNat 64 (BytesRep.u32.size * (st.xs.length + 1)))
              (BytesRep.u32.size * (st.cap - (st.xs.length + 1))) ⋆ F)) m →
        (ArenaBufPayload BytesRep.u32 { st with xs := st.xs ++ [v] } ⋆ F) m) ∧
      (∀ m, 0 < st.xs.length → st.xs.length ≤ st.cap →
        ArenaBufPayload BytesRep.u32 st m →
        ArenaBufPayload BytesRep.u32 { st with xs := st.xs.take (st.xs.length - 1) } m) ∧
      (∀ m, st.xs.length ≤ st.cap →
        ArenaBufPayload BytesRep.u32 st m → region st.data (BytesRep.u32.size * st.cap) m) ∧
      (t.insert (C.lt ()) k1 v1).BstInv (C.lt ()) ∧
      (t.insert (C.lt ()) k1 v1).find (C.lt ()) k1 = some v1 ∧
      (t.insert (C.lt ()) k1 v1).find (C.lt ()) k2 = t.find (C.lt ()) k2 ∧
      (t.find (C.lt ()) k1 = some v1 ↔ (k1, v1) ∈ t.entries) ∧
      (∃ bh, tRb.BlackHeight bh ∧ 2 ^ bh ≤ tRb.size + 1 ∧ tRb.size + 1 ≤ 4 ^ bh) ∧
      lay.Valid BytesRep.u64.size BytesRep.u32.size ∧
      (∀ p c kk vv pL pR pPar m,
        RBNodeAt BytesRep.u64 BytesRep.u32 lay p c kk vv pL pR pPar m →
        region p lay.nodeSize m) ∧
      (∀ parent p tt addrs m,
        RBTreeMem BytesRep.u64 BytesRep.u32 lay parent p tt addrs m →
        regionsList lay.nodeSize addrs m) ∧
      (rbMapOwnedRep BytesRep.u64 BytesRep.u32 lay res hHeap).rep.abi =
        .sroa [i64, i64, i64] := by
  subst hLayEq
  have hLayValid :
      (RBNodeLayout.ofReps BytesRep.u64 BytesRep.u32).Valid
        BytesRep.u64.size BytesRep.u32.size :=
    RBNodeLayout.ofReps_valid BytesRep.u64 BytesRep.u32 (by decide)
  refine ⟨expRepSroa_opt_u64_u32_valTys,
    span_split_at Rep.u32 s k hk hlen,
    fun F m hm => arenaBuf_open_push_slot BytesRep.u32 hstLt hstFit hm,
    fun v F m hm => arenaBuf_close_push_slot BytesRep.u32 hm,
    fun m hp hle hm => arenaBuf_pop_slot BytesRep.u32 hp hle hstFit hm,
    fun m hle hm => arenaBuf_to_region BytesRep.u32 hle hstFit hm,
    RBTree.BstInv_insert hbst,
    RBTree.find_insert_self C () t k1 v1,
    RBTree.find_insert_ne C () t v1 hne,
    RBTree.find_eq_entries_lookup C () hAntisym hbst k1 v1,
    RBTree.size_le_of_rbInv hrb,
    hLayValid,
    fun p c kk vv pL pR pPar m hm => RBNodeAt.to_region BytesRep.u64 BytesRep.u32 hLayValid hm,
    fun parent p tt addrs m hm => RBTreeMem_to_regions BytesRep.u64 BytesRep.u32 hLayValid hm,
    rfl⟩

/-! ### 3.3 Concrete `Func.wp` on Nested `expected<optional<u64>, u32>` & `RoBridge` `wpRo` -/

cpp0_decl! (wf := true) repExpOptMod "
expected<optional<u64>, u32> lookup_or_err(u32 err_code, u64 raw_val) {
  if (err_code != 0u) {
    return expected<optional<u64>, u32>::err(err_code);
  }
  if (raw_val == 0ULL) {
    return expected<optional<u64>, u32>::ok(optional<u64>::none());
  }
  return expected<optional<u64>, u32>::ok(optional<u64>::some(raw_val + 1ULL));
}
"

private def expectedLookupOrErr (errCode : BitVec 32) (rawVal : BitVec 64) :
    Except (BitVec 32) (Option (BitVec 64)) :=
  if errCode != 0#32 then .error errCode
  else if rawVal == 0#64 then .ok none
  else .ok (some (rawVal + 1#64))

/-- Concrete `Func.wp` proof (`framecalc.check true`, `<= std3`) of `lookup_or_err_body`
matching `ExpArgPred (optRepSroa Rep.u64 _) Rep.u32` (`[.bool, .bool, i64, i32]`). -/
theorem wp_lookup_or_err (Γ : Env) (X : XPost) (errCode : BitVec 32) (rawVal : BitVec 64)
    (R_fr : Mem 64 → Prop) (m : Mem 64) (hm : R_fr m) :
    Func.wp Γ lookup_or_err_body (errCode, rawVal, ()) m
      (fun r m' =>
        (ExpArgPred (optRepSroa Rep.u64 (by decide)) Rep.u32 r
          (expectedLookupOrErr errCode rawVal) ⋆ R_fr) m' ∧ m' = m) X := by
  dsimp only [Func.wp, lookup_or_err_body]
  sym =>
    fsteps
    · tactic =>
        have hne : errCode ≠ 0#32 := by bv_omega
        have hbeq : (errCode != 0#32) = true := bne_iff_ne.mpr hne
        refine ⟨?_, rfl⟩
        unfold expectedLookupOrErr
        rw [hbeq]
        simp only [↓reduceIte, ExpArgPred, Tup.split, BytesRep.u32, BytesRep.scalar, optRepSroa,
          sep_assoc, pureSep_sep_l]
        exact ⟨trivial, rfl, hm⟩
    · tactic =>
        have heq : errCode = 0#32 := by bv_omega
        have hval0 : rawVal = 0#64 := by bv_omega
        refine ⟨?_, rfl⟩
        unfold expectedLookupOrErr
        simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hval0, beq_self_eq_true,
          ExpArgPred, OptArgPred, Tup.split, optRepSroa, sep_assoc, pureSep_sep_l]
        exact ⟨trivial, trivial, hm⟩
    · tactic =>
        have heq : errCode = 0#32 := by bv_omega
        have hvne : rawVal ≠ 0#64 := by bv_omega
        have hvbeq : (rawVal == 0#64) = false := beq_false_of_ne hvne
        refine ⟨?_, rfl⟩
        unfold expectedLookupOrErr
        simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hvbeq,
          ExpArgPred, OptArgPred, Tup.split, BytesRep.u64, BytesRep.scalar, optRepSroa,
          sep_assoc, pureSep_sep_l]
        exact ⟨trivial, trivial, rfl, hm⟩

/-- Concrete `Func.wpRo` proof (`<= std3`) via `RoBridge.rodataMem_arrayBy_of_bytesRep` +
`wpRo_load_spanRo_scalar` reading `SpanRoAt Rep.u32` from `kernRo_module.rodata`. -/
theorem wpRo_roBridge_kernel_mix {ro : RoState} (hconf : RoState.Conforms kernRo_module ro)
    (Γ : Env) (idx : BitVec 32) (hi : idx.toNat < 20) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅) (X : XPost) :
    Func.wpRo ro Γ kernel_mix_get_body (idx, ()) m
      (fun r m' => r.1 = kernMixVal idx.toNat ∧ m' = m) X := by
  have hbytes : kKernelMix_rodata.evalBytes = kernMixBVs.flatMap BytesRep.u32.toBytes := by
    decide
  have hfit : BytesRep.u32.size * kernMixBVs.length ≤ 2 ^ 64 := by decide
  dsimp only [Func.wpRo, kernel_mix_get_body]
  refine wpRo_roAddr_spanRo BytesRep.u32 hconf kKernelMix_mem_rodata hbytes hfit ?_
  intro p _ hspan
  have hiLen : idx.toNat < kernMixBVs.length := by
    change idx.toNat < 20
    exact hi
  refine wpRo_load_spanRo_scalar (t := i32) rfl (by decide) (by decide) hdisj hspan hiLen ?_ ?_
  · dsimp only [Arg.val, lift2, Ty.bytes]
    change p + idx.setWidth 64 <<< 2 = p + BitVec.ofNat 64 (4 * idx.toNat)
    rw [kernMix_shl2_eq idx hi]
  · refine ⟨?_, rfl⟩
    change kernMixBVs[idx.toNat]'hiLen = kernMixVal idx.toNat
    simp only [kernMixVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLen,
      Option.getD_some]

/-! ### 3.4 `c0_rep_of_record! (ops := true)`, Nested `.sroa` `fromRegs`, & `@[rep_simp]` -/

c0_rep_of_record! KernelTag (ops := true)

c0_record_bytes! [InnerPair, OuterPair] "
struct InnerPair {
  u32 lo;
  u32 hi;
};
struct OuterPair {
  struct InnerPair pair;
  u64 tag;
};
"

c0_rep_of_record! InnerPair
c0_rep_of_record! OuterPair

/-- Exercise `c0_rep_of_record! (ops := true)`, nested `.sroa` `fromRegs_toRegs`, `genForEach`,
and `rep_simp` (`<= std3`). -/
theorem record_elab_ops_and_rep_simp_laws (s : OuterPair) (p : BitVec 64)
    (Γ : Env) (fnSym : Sym)
    (F : FunctorSpec Unit KernelTag Unit Unit)
    (hElem : F.rArg = KernelTag.opsRep.rep)
    (hCall : EnvHas Γ fnSym F.constVoidSpec) :
    KernelTag.bytesRep.size = 16 ∧
      OuterPair.fromRegs (OuterPair.toRegs s) = s ∧
      BytesRep.u32.size = 4 ∧
      arrayBy Rep.u64 p [] = emp ∧
      FuncSatisfies Γ (genForEach KernelTag.opsRep F fnSym) (forEachConstSpec F) := by
  refine ⟨by rep_simp, OuterPair.fromRegs_toRegs s, by rep_simp, by rep_simp,
    genForEach_spec KernelTag.opsRep F fnSym hElem Γ hCall⟩

/-! ## 4. Lean 4 `src/kernel/` C++0 Template Idioms Stress Suite -/

cpp0_decl! (wf := true, prune_inline := true) kernTmpl "
extern \"C\" {
  u64 c0_calloc(void * h, u64 count, u64 elem_size);
  void c0_free(void * h, u64 p);
}

enum class KernelErr : u32 {
  OK = 0u,
  UNKNOWN_CONST = 1u,
  TYPE_MISMATCH = 2u,
  LEVEL_MISMATCH = 3u
};

// 4.1 buffer<T, N>: const & non-const overloads, unsigned NTTP arithmetic,
//     static constexpr method, member template `for_each<F>` (external & internal calls)
template<typename T, u64 N>
struct buffer {
  static constexpr u64 CAP = N;
  static constexpr u64 CAP_MASK = (N > 0ULL) ? (N - 1ULL) : 0ULL;
  static constexpr u64 cap_words() { return N * 2ULL; }

  T m_data[N];
  u64 m_len;

  inline buffer() : m_len(0ULL) {}
  inline bool push(T v) {
    if (m_len >= N) { return false; }
    m_data[m_len] = v;
    m_len += 1ULL;
    return true;
  }
  inline u64 size() const { return m_len; }
  inline T & operator[](size_t i) { return m_data[i]; }
  inline const T & operator[](size_t i) const { return m_data[i]; }
  inline T * data() { return &m_data[0]; }
  inline const T * data() const { return &m_data[0]; }

  template<typename F>
  void for_each(F f) const {
    for (u64 i = 0ULL; i < m_len; i++) {
      f(m_data[i]);
    }
  }

  template<typename F>
  u64 run_twice_via_this_and_unqual(F f) const {
    for_each(f);
    this->for_each(f);
    return CAP + CAP_MASK + cap_words();
  }
};

// 4.2 rb_map<K, V, Cmp = DefaultLess<K>>: nested Node with methods + sizeof(Node),
//     self-referential Node* pointers, optional<V> find(K) const, iterative insert & 0-leak dtor
template<typename T>
struct DefaultLess {
  inline bool operator()(T a, T b) const { return a < b; }
};

template<typename K, typename V, typename Cmp = DefaultLess<K>>
class rb_map {
public:
  struct Node {
    K key;
    V val;
    Node * left;
    Node * right;
    Node * parent;
    u8 color;

    inline V read_val() const { return val; }
  };

  static constexpr u64 NODE_SZ = sizeof(Node);

private:
  void * m_heap;
  Node * m_root;
  u64 m_size;
  Cmp m_cmp;

public:
  inline rb_map(void * heap) : m_heap(heap), m_root(nullptr), m_size(0ULL) {}
  rb_map(const rb_map &) = delete;
  rb_map & operator=(const rb_map &) = delete;

  inline ~rb_map() {
    Node * cur = m_root;
    while (cur != nullptr) {
      if (cur->left != nullptr) {
        Node * nxt = cur->left;
        cur->left = nullptr;
        cur = nxt;
      } else if (cur->right != nullptr) {
        Node * nxt = cur->right;
        cur->right = nullptr;
        cur = nxt;
      } else {
        Node * par = cur->parent;
        c0_free(m_heap, reinterpret_cast<u64>(cur));
        cur = par;
      }
    }
    m_root = nullptr;
    m_size = 0ULL;
  }

  inline u64 size() const { return m_size; }

  inline bool insert(K k, V v) {
    Node * par = nullptr;
    Node * cur = m_root;
    bool goLeft = false;
    while (cur != nullptr) {
      if (m_cmp(k, cur->key)) {
        par = cur;
        cur = cur->left;
        goLeft = true;
      } else if (m_cmp(cur->key, k)) {
        par = cur;
        cur = cur->right;
        goLeft = false;
      } else {
        cur->val = v;
        return false;
      }
    }
    Node * n = reinterpret_cast<Node *>(c0_calloc(m_heap, 1ULL, sizeof(Node)));
    if (n == nullptr) { return false; }
    n->key = k;
    n->val = v;
    n->left = nullptr;
    n->right = nullptr;
    n->parent = par;
    n->color = static_cast<u8>(1u);
    if (par == nullptr) {
      m_root = n;
    } else if (goLeft) {
      par->left = n;
    } else {
      par->right = n;
    }
    m_size += 1ULL;
    return true;
  }

  inline std::optional<V> find(K k) const {
    Node * cur = m_root;
    while (cur != nullptr) {
      if (m_cmp(k, cur->key)) {
        cur = cur->left;
      } else if (m_cmp(cur->key, k)) {
        cur = cur->right;
      } else {
        return std::optional<V>::some(cur->read_val());
      }
    }
    return std::nullopt;
  }
};

// 4.3 list<T> with self-referential list_node<T>* next
template<typename T>
struct list_node {
  T head;
  list_node<T> * next;
};

template<typename T>
class list {
private:
  void * m_heap;
  list_node<T> * m_head;
  u64 m_len;

public:
  inline list(void * heap) : m_heap(heap), m_head(nullptr), m_len(0ULL) {}
  list(const list &) = delete;
  list & operator=(const list &) = delete;

  inline ~list() {
    list_node<T> * cur = m_head;
    while (cur != nullptr) {
      list_node<T> * nxt = cur->next;
      c0_free(m_heap, reinterpret_cast<u64>(cur));
      cur = nxt;
    }
    m_head = nullptr;
    m_len = 0ULL;
  }

  inline bool cons(T v) {
    list_node<T> * n = reinterpret_cast<list_node<T> *>(
      c0_calloc(m_heap, 1ULL, sizeof(list_node<T>)));
    if (n == nullptr) { return false; }
    n->head = v;
    n->next = m_head;
    m_head = n;
    m_len += 1ULL;
    return true;
  }

  inline u64 sum_u64() const {
    u64 acc = 0ULL;
    list_node<T> * cur = m_head;
    while (cur != nullptr) {
      acc += static_cast<u64>(cur->head);
      cur = cur->next;
    }
    return acc;
  }
};

// 4.4 expr_map<T> alias template + function template deduction through alias template
template<typename V>
using expr_map = rb_map<u64, V, DefaultLess<u64>>;

template<typename V>
std::optional<V> expr_map_lookup(const expr_map<V> & m, u64 key) {
  return m.find(key);
}

// 4.5 obj_ref<T>: 8-byte RAII RC smart pointer with T& operator*() AND const T& operator*() const
template<typename T>
struct RcBox {
  void * heap;
  u32 rc;
  T val;
};

template<typename T>
class obj_ref {
private:
  RcBox<T> * m_ptr;

public:
  inline obj_ref(void * heap, T v) : m_ptr(nullptr) {
    RcBox<T> * b = reinterpret_cast<RcBox<T> *>(c0_calloc(heap, 1ULL, sizeof(RcBox<T>)));
    if (b != nullptr) {
      b->heap = heap;
      b->rc = 1u;
      b->val = v;
      m_ptr = b;
    }
  }

  inline obj_ref(const obj_ref & other) : m_ptr(other.m_ptr) {
    if (m_ptr != nullptr) {
      m_ptr->rc += 1u;
    }
  }

  inline obj_ref(obj_ref && other) : m_ptr(other.m_ptr) {
    other.m_ptr = nullptr;
  }

  inline ~obj_ref() {
    if (m_ptr != nullptr) {
      m_ptr->rc -= 1u;
      if (m_ptr->rc == 0u) {
        c0_free(m_ptr->heap, reinterpret_cast<u64>(m_ptr));
      }
      m_ptr = nullptr;
    }
  }

  inline T & operator*() { return m_ptr->val; }
  inline const T & operator*() const { return m_ptr->val; }
  inline T & mut_val() const { return m_ptr->val; }
  inline u32 ref_count() const { return m_ptr != nullptr ? m_ptr->rc : 0u; }
};

void bump_mut_obj_ref(obj_ref<u64> & r) {
  *r += 5ULL;
}

u64 read_const_obj_ref(const obj_ref<u64> & r) {
  return *r + static_cast<u64>(r.ref_count());
}

// 4.6 for_each_fn<F> & replace_fn<F> + member templates inside template classes
template<typename F>
void for_each_fn(std::span<const u32> xs, F f) {
  for (size_t i = 0ULL; i < xs.size(); i++) {
    f(xs[i]);
  }
}

template<typename F>
void replace_fn(std::span<u32> xs, F f) {
  for (size_t i = 0ULL; i < xs.size(); i++) {
    xs[i] = f(xs[i]);
  }
}

struct ScaleBy {
  u32 k;
  inline ScaleBy(u32 c) : k(c) {}
  inline u32 operator()(u32 x) const { return x * k + 1u; }
};

template<typename T>
struct KernOps {
  T bias;
  inline KernOps(T b) : bias(b) {}

  template<typename U>
  inline U add_bias(U x, U extra) const {
    return x + static_cast<U>(bias) + extra;
  }

  template<typename U>
  inline U combine_calls(U x) const {
    U a = add_bias<U>(x, static_cast<U>(1));
    U b = this->add_bias<U>(x, static_cast<U>(2));
    return a + b;
  }
};

// 4.7 Nested std::expected<std::optional<u64>, KernelErr>, std::optional<std::optional<u64>>,
//     std::optional<std::span<const u32>> alongside std::optional<std::span<u32>>,
//     scoped enum class KernelErr NTTP, forward-declared explicit spec, const T* vs T* ordering
template<KernelErr E>
struct ErrTag {
  static constexpr u32 CODE = static_cast<u32>(E);
};

template<typename T>
struct KernCodec {
  static inline u64 tag() { return 1ULL; }
};

template<>
struct KernCodec<u64>;

template<>
struct KernCodec<u64> {
  static inline u64 tag() { return 42ULL; }
};

template<typename P>
struct PtrKind {
  static constexpr u64 VAL = 0ULL;
};

template<typename T>
struct PtrKind<T *> {
  static constexpr u64 VAL = 10ULL;
};

template<typename T>
struct PtrKind<const T *> {
  static constexpr u64 VAL = 20ULL;
};

template<typename T>
u64 ptr_overload_tag(T * p) {
  return p != nullptr ? 100ULL : 1ULL;
}

template<typename T>
u64 ptr_overload_tag(const T * p) {
  return p != nullptr ? 200ULL : 2ULL;
}

std::expected<std::optional<u64>, KernelErr> safe_lookup_nested_ref(const expr_map<u64> & m,
    u64 key, bool fail) {
  if (fail) {
    return std::expected<std::optional<u64>, KernelErr>::err(KernelErr::TYPE_MISMATCH);
  }
  return std::expected<std::optional<u64>, KernelErr>::ok(expr_map_lookup(m, key));
}

std::expected<std::optional<u64>, KernelErr> safe_lookup_nested(std::optional<u64> found,
    bool fail) {
  if (fail) {
    return std::expected<std::optional<u64>, KernelErr>::err(KernelErr::TYPE_MISMATCH);
  }
  return std::expected<std::optional<u64>, KernelErr>::ok(found);
}

u64 sum_const_opt_span(std::optional<std::span<const u32>> os) {
  if (!os.has_value()) { return 0ULL; }
  std::span<const u32> sp = os.value();
  u64 s = 0ULL;
  for (auto x : sp) {
    s += static_cast<u64>(x);
  }
  return s;
}

u64 bump_mut_opt_span(std::optional<std::span<u32>> os) {
  if (!os.has_value()) { return 0ULL; }
  std::span<u32> sp = os.value();
  u64 s = 0ULL;
  for (auto & x : sp) {
    x += 1u;
    s += static_cast<u64>(x);
  }
  return s;
}

u64 read_buf_const(const buffer<u32, 4ULL> & b) {
  return static_cast<u64>(b[0ULL]) + static_cast<u64>(*b.data());
}

u64 run_kernel_idioms(void * heap, u32 seed) {
  // 1. buffer<u32, 4ULL> + const/non-const []/data + member template for_each (external & this)
  buffer<u32, 4ULL> * bufPtr =
    reinterpret_cast<buffer<u32, 4ULL> *>(c0_calloc(heap, 1ULL, sizeof(buffer<u32, 4ULL>)));
  buffer<u32, 4ULL> & buf = *bufPtr;
  buf.push(seed + 1u);
  buf.push(seed + 2u);
  buf.push(seed + 3u);
  buf[0ULL] = buf[0ULL] + 10u;
  *buf.data() += 1u;
  u64 constRead = read_buf_const(buf);

  obj_ref<u32> accCell(heap, 0u);
  u32 & accRef = accCell.mut_val();
  auto lamAdd = [&](u32 x) { accRef += x; };
  buf.for_each(lamAdd);
  u64 metaSum = buf.run_twice_via_this_and_unqual(lamAdd);

  // 2. replace_fn<ScaleBy> + direct lambda [&] passed to for_each_fn
  std::span<u32> spMut(buf.data(), buf.size());
  replace_fn(spMut, ScaleBy(2u));
  std::span<const u32> spConst = spMut;
  obj_ref<u32> lamAcc(heap, 0u);
  u32 & lamAccRef = lamAcc.mut_val();
  for_each_fn(spConst, [&](u32 x) { lamAccRef += x; });

  // 3. expr_map<u64> (alias to rb_map<u64, u64, DefaultLess<u64>>) + 0-leak RAII
  expr_map<u64> em(heap);
  em.insert(10ULL, 100ULL);
  em.insert(20ULL, 200ULL);
  em.insert(10ULL, 150ULL);
  auto rOk = safe_lookup_nested(em.find(10ULL), false);
  auto rNone = safe_lookup_nested(em.find(99ULL), false);
  auto rErr = safe_lookup_nested(em.find(10ULL), true);
  u64 expScore =
    rOk.value_or(std::optional<u64>::none()).value_or(0ULL) +
    rNone.value_or(std::optional<u64>::some(5ULL)).value_or(7ULL) +
    (rErr.is_err() ? static_cast<u64>(rErr.error()) : 0ULL) +
    (expr_map<u64>::NODE_SZ > 0ULL ? 1ULL : 0ULL);

  // 4. list<u32> 0-leak RAII
  list<u32> lst(heap);
  lst.cons(4u);
  lst.cons(9u);
  u64 listSum = lst.sum_u64();

  // 5. obj_ref<u64> copy/move + const/non-const operator*
  u64 objScore = 0ULL;
  {
    obj_ref<u64> r1(heap, 30ULL);
    u64 & r1v = r1.mut_val();
    r1v += 5ULL;
    obj_ref<u64> r2(r1);
    obj_ref<u64> r3(std::move(r2));
    objScore = read_const_obj_ref(r3) + static_cast<u64>(sizeof(obj_ref<u64>));
  }

  // 6. Template member functions inside template class (`obj.meth<U>`, `this->`, unqualified)
  KernOps<u32> ko(3u);
  u64 koScore = static_cast<u64>(ko.add_bias<u32>(4u, 5u) + ko.combine_calls<u32>(10u));

  // 7. Nested optional ==, optional<span<const u32>> & optional<span<u32>>, enum class NTTP,
  //    forward-declared explicit spec, const T* vs T* ordering
  auto oo1 = std::optional<std::optional<u64>>::some(std::optional<u64>::some(8ULL));
  auto oo2 = std::optional<std::optional<u64>>::some(std::optional<u64>::some(8ULL));
  auto oo3 = std::optional<std::optional<u64>>::some(std::optional<u64>::none());
  u64 ooScore = (oo1 == oo2 ? 10ULL : 0ULL) + (oo1 == oo3 ? 100ULL : 1ULL);

  u64 optSpanScore =
    sum_const_opt_span(std::optional<std::span<const u32>>::some(spConst)) +
    bump_mut_opt_span(std::optional<std::span<u32>>::some(spMut));

  u64 miscScore =
    static_cast<u64>(ErrTag<KernelErr::LEVEL_MISMATCH>::CODE) +
    KernCodec<u32>::tag() + KernCodec<u64>::tag() +
    PtrKind<u32 *>::VAL + PtrKind<const u32 *>::VAL +
    ptr_overload_tag(buf.data()) + ptr_overload_tag(spConst.data());

  c0_free(heap, reinterpret_cast<u64>(bufPtr));

  return constRead + static_cast<u64>(accCell.mut_val()) + metaSum +
    static_cast<u64>(lamAcc.mut_val()) +
    expScore + listSum + objScore + koScore + ooScore + optSpanScore + miscScore;
}
"

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def allKernTmplFns : List Fn := c0AllocMod.fns ++ kernTmpl_fns

private def kernTmplFullMod : LeanQbe.T.Module :=
  { fns := topoSortFns allKernTmplFns.length [] allKernTmplFns
    externs := []
    exits := ["c0_abort"] }

#guard kernTmplFullMod.checkAcyclic == true
#guard kernTmplFullMod.externs.isEmpty
#guard (PrintC.ppTModule kernTmplFullMod).isOk
#guard (PrintC.ppTHeader kernTmplFullMod).isOk

private def expectedRunKernelIdioms (seed : Nat) : BitVec 64 :=
  let b0 := seed + 1 + 10 + 1
  let b1 := seed + 2
  let b2 := seed + 3
  let constRead := b0 + b0
  let accP := 3 * (b0 + b1 + b2)
  let metaSum := 4 + 3 + 8
  let s0 := b0 * 2 + 1
  let s1 := b1 * 2 + 1
  let s2 := b2 * 2 + 1
  let lamAccP := s0 + s1 + s2
  let expScore := 150 + 7 + 2 + 1
  let listSum := 4 + 9
  let objScore := (35 + 2) + 8
  let koScore := (4 + 3 + 5) + ((10 + 3 + 1) + (10 + 3 + 2))
  let ooScore := 10 + 1
  let optSpanScore := (s0 + s1 + s2) + ((s0 + 1) + (s1 + 1) + (s2 + 1))
  let miscScore := 3 + 1 + 42 + 10 + 20 + 100 + 200
  BitVec.ofNat 64 (constRead + accP + metaSum + lamAccP + expScore + listSum +
    objScore + koScore + ooScore + optSpanScore + miscScore)

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def leToU32 (m : Mem 64) (addr : Nat) : BitVec 32 :=
  BitVec.ofNat 32 <| (List.range 4).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

private def leToU64 (m : Mem 64) (addr : Nat) : BitVec 64 :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

-- `FlatInterp` parity + 0-leak `C0Heap` audit
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let m0 := zeroMemRegion 0#64 (poolCap + 256)
  let (hAddr, mh0) ← match interpModule kernTmplFullMod 600000 "c0_heap_init"
      [i64, i64] [i64] (0#64, BitVec.ofNat 64 poolCap, ()) m0 with
    | .ok (h, ()) m' => pure (h, m')
    | _ => throw (IO.userError "c0_heap_init failed")
  if hAddr == 0#64 then throw (IO.userError "c0_heap_init returned null")
  let free0 := loadVal mh0 i32 (hAddr + 76#64)
  for seed in [5, 17] do
    match interpModule kernTmplFullMod 600000 "run_kernel_idioms"
        [i64, i32] [i64] (hAddr, BitVec.ofNat 32 seed, ()) mh0 with
    | .ok (r, ()) mh1 =>
      if r != expectedRunKernelIdioms seed then
        throw (IO.userError s!"FlatInterp run_kernel_idioms({seed})={r}")
      if loadVal mh1 i64 (hAddr + 56#64) != some 0#64 ||
         loadVal mh1 i64 (hAddr + 64#64) != some 0#64 ||
         loadVal mh1 i32 (hAddr + 76#64) != free0 then
        throw (IO.userError s!"C0Heap leak detected for seed={seed}")
    | .outOfFuel => throw (IO.userError s!"FlatInterp run_kernel_idioms({seed}) outOfFuel")
    | .ub => throw (IO.userError s!"FlatInterp run_kernel_idioms({seed}) ub")
    | .exit f _ _ => throw (IO.userError s!"FlatInterp run_kernel_idioms({seed}) exit {f}")

-- Unfused & Fused `FastInterp` parity + 0-leak `C0Heap` check
private def runFastInterpKernTmpl (fused : Bool) : Option (Bool × BitVec 64 × BitVec 64) := do
  let prog0 ← (FastInterp.compile kernTmplFullMod).toOption
  let prog := if fused then FastInterp.fuse prog0 else prog0
  let poolCap : Nat := 65536
  let m0 : Mem 64 := (List.replicate (poolCap + 256) (0 : UInt8)).At 0#64
  let stInit := FastInterp.AVM.init prog "c0_heap_init" [0, poolCap.toUInt64] m0
  let (hU64, m1) ← match FastInterp.AVM.run prog 500000 stInit with
    | .done [h] m' => some (h, m')
    | _ => none
  let hNat := hU64.toNat
  let free0 := leToU32 m1 (hNat + 76)
  let st1 := FastInterp.AVM.init prog "run_kernel_idioms" [hU64, 5] m1
  let (r1, m2) ← match FastInterp.AVM.run prog 500000 st1 with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m')
    | _ => none
  let st2 := FastInterp.AVM.init prog "run_kernel_idioms" [hU64, 17] m2
  let (r2, m3) ← match FastInterp.AVM.run prog 500000 st2 with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m')
    | _ => none
  let cleanHeap :=
    leToU64 m3 (hNat + 56) == 0#64 &&
    leToU64 m3 (hNat + 64) == 0#64 &&
    leToU32 m3 (hNat + 76) == free0
  some (cleanHeap, r1, r2)

#guard runFastInterpKernTmpl false ==
  some (true, expectedRunKernelIdioms 5, expectedRunKernelIdioms 17)

#guard runFastInterpKernTmpl true ==
  some (true, expectedRunKernelIdioms 5, expectedRunKernelIdioms 17)

-- `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule kernTmplFullMod with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"PrintC.ppTModule kernTmplFullMod failed: {e}")
  let hSrc ← match PrintC.ppTHeader kernTmplFullMod with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"PrintC.ppTHeader kernTmplFullMod failed: {e}")
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_cpp0_tmpl_reppoly_{stamp}"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "kern_tmpl.h"
    let cPath := tmpDir / "kern_tmpl.c"
    let dPath := tmpDir / "driver.c"
    let binPath := tmpDir / "kern_tmpl_bin"
    let exp5 := (expectedRunKernelIdioms 5).toNat
    let exp17 := (expectedRunKernelIdioms 17).toNat
    let driver :=
      "#include <stdint.h>\n" ++
      "#include <stdio.h>\n" ++
      "#include <string.h>\n" ++
      "#include \"kern_tmpl.h\"\n" ++
      "#define ASSERT(c) do { if (!(c)) return __LINE__; } while (0)\n" ++
      "int main(void) {\n" ++
      "  static uint8_t pool[65536];\n" ++
      "  memset(pool, 0, sizeof(pool));\n" ++
      "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)sizeof(pool));\n" ++
      "  ASSERT(h != 0ULL);\n" ++
      s!"  ASSERT(run_kernel_idioms(h, 5U) == {exp5}ULL);\n" ++
      s!"  ASSERT(run_kernel_idioms(h, 17U) == {exp17}ULL);\n" ++
      "  ASSERT(*(uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
      "  ASSERT(*(uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
      "  return 0;\n" ++
      "}\n"
    IO.FS.writeFile hPath hSrc
    IO.FS.writeFile cPath cSrc
    IO.FS.writeFile dPath driver
    let comp ← IO.Process.output {
      cmd := "/usr/bin/gcc"
      args := #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
               , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
               , "-I", tmpDir.toString, "-I", "LeanQbe/T/Runtime"
               , cPath.toString, dPath.toString, "-o", binPath.toString ]
    }
    if comp.exitCode != 0 then
      throw (IO.userError s!"gcc kernTmpl failed:\n{comp.stderr}")
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throw (IO.userError s!"kernTmpl ASan binary failed (rc={runOut.exitCode}):\n{runOut.stderr}")
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-! ## 5. Headline `#assert_std3` & `AxiomAudit.checkAllowedAxioms` -/

theorem kernTmpl_all_wf : ∀ f ∈ kernTmpl_fns, f.Wf :=
  kernTmpl_fns_wf

theorem repExpOptMod_all_wf : ∀ f ∈ repExpOptMod_fns, f.Wf :=
  repExpOptMod_fns_wf

theorem kernRoFast_all_wf : ∀ f ∈ kernRoFast_fns, f.Wf :=
  kernRoFast_fns_wf

/-- Headline `<= std3` certification theorem bundling all C++0 `.rodata`, SLRO `wpRo`,
`RcOwnedRep`/`Containers`/`RoBridge`, and template idiom `Wf` + WP guarantees. -/
theorem cpp0_rodata_reppoly_m2_std3 :
    (∀ f ∈ kernRo_fns, f.Wf) ∧
      kernRo_module.rodataWf ∧
      kernRo_module.rodataIsPic = true ∧
      (RoState.ofModule 0x1000#64 kernRo_module).isOk = true ∧
      badRoWrite.Wf ∧
      (∀ f ∈ kernRoFast_fns, f.Wf) ∧
      (∀ f ∈ repExpOptMod_fns, f.Wf) ∧
      (∀ f ∈ kernTmpl_fns, f.Wf) ∧
      (∀ {ro : RoState}, RoState.Conforms kernRo_module ro →
        ∀ (Γ : Env) (idx : BitVec 32), idx.toNat < 20 →
        ∀ (m : Mem 64), m.inter ro.mem = ∅ → ∀ X,
          Func.wpRo ro Γ kernel_mix_get_body (idx, ()) m
            (fun r m' => r.1 = kernMixVal idx.toNat ∧ m' = m) X) ∧
      (∀ (Γ : Env) (X : XPost) (errCode : BitVec 32) (rawVal : BitVec 64)
          (R_fr : Mem 64 → Prop) (m : Mem 64), R_fr m →
        Func.wp Γ lookup_or_err_body (errCode, rawVal, ()) m
          (fun r m' =>
            (ExpArgPred (optRepSroa Rep.u64 (by decide)) Rep.u32 r
              (expectedLookupOrErr errCode rawVal) ⋆ R_fr) m' ∧ m' = m) X) :=
  ⟨kernRo_fns_wf, kernRo_rodata_wf, kernRo_rodata_pic, kernRo_checks_std3.2.2.2,
   badRoWrite_wf, kernRoFast_all_wf, repExpOptMod_all_wf, kernTmpl_all_wf,
   fun hconf Γ idx hi m hdisj X => kernel_mix_get_wpRo hconf Γ idx hi m hdisj X,
   fun Γ X errCode rawVal R_fr m hm => wp_lookup_or_err Γ X errCode rawVal R_fr m hm⟩

#assert_std3 kernel_cstr_rodata_laws
#assert_std3 kernRo_checks_std3
#assert_std3 badRoWrite_wf
#assert_std3 badRoWrite_rejected
#assert_std3 kernel_mix_get_wpRo
#assert_std3 kernel_bump_and_mix_wpRo
#assert_std3 kernel_mix_with_framed_array_wpRo
#assert_std3 enhanced_blob_and_table_rodata_laws
#assert_std3 rc_owned_lifecycle_and_fbip
#assert_std3 rep_containers_laws
#assert_std3 wp_lookup_or_err
#assert_std3 wpRo_roBridge_kernel_mix
#assert_std3 record_elab_ops_and_rep_simp_laws
#assert_std3 kernTmpl_all_wf
#assert_std3 repExpOptMod_all_wf
#assert_std3 kernRoFast_all_wf
#assert_std3 cpp0_rodata_reppoly_m2_std3

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``kernel_cstr_rodata_laws
    , ``kernRo_checks_std3
    , ``badRoWrite_wf
    , ``badRoWrite_rejected
    , ``kernel_mix_get_wpRo
    , ``kernel_bump_and_mix_wpRo
    , ``kernel_mix_with_framed_array_wpRo
    , ``enhanced_blob_and_table_rodata_laws
    , ``rc_owned_lifecycle_and_fbip
    , ``rep_containers_laws
    , ``wp_lookup_or_err
    , ``wpRo_roBridge_kernel_mix
    , ``record_elab_ops_and_rep_simp_laws
    , ``kernTmpl_all_wf
    , ``repExpOptMod_all_wf
    , ``kernRoFast_all_wf
    , ``cpp0_rodata_reppoly_m2_std3
    ]

end

end LeanQbeTest.T.Cpp0RodataRepPolyTest

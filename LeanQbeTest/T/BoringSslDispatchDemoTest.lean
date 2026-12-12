/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslDispatchDemoCommon
import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Portable
import LeanQbe.T.Native.Interp
import LeanQbe.T.Det.Reloc
import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.RelocLockstep
import LeanQbe.T.Det.RelocBoundary
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.BoringSslDispatchDemoCommon
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL End-to-End 4-Subsystem C++0 Polymorphic Dispatch Demo (`exp/CO-3`, Core)
Arch-free (`0` `Amd64` / `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`)
core verification wrapper importing `LeanQbeTest.T.BoringSslDispatchDemoCommon`:
1. Intrinsic machine-free `Native.Interp` totality & consistency
   (`bssl_interp_totality_and_consistency`).
2. `Det/Reloc` Theorem B (`bsslDemoMod_opsDet`, `Module.relocCheck`, `detOutcome`).
3. 3-way parity: `FlatInterp` vs `FastInterp` (`Pack64` `131`) vs `PrintC` ASan/UBSan.
4. Strict `<= std3` axiom audit across all shared `CoreProof` & core suite theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslDispatchDemoTest

open Std Std.ExtHashMap
open LeanQbe.T hiding TFlatFn
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbeTest.T.BoringSslDispatchDemoCommon

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let archMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !archMods.isEmpty then
    throwError "BoringSslDispatchDemoTest leaked arch imports: {archMods.toList}"

/-! ## 1. Intrinsic Machine-Free `Native.Interp` Totality & Consistency -/

set_option maxRecDepth 32768 in
private theorem bsslDemoMod_opsDet : bsslDemoMod_module.opsDet = true := rfl

private theorem bssl_interp_totality_and_consistency (mTag aTag dTag : UInt64) :
    (¬ QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
        (bsslAbi mTag aTag dTag) (bsslDom mTag aTag dTag) (fun _ _ => False)) ∧
    ∃ obs, (bsslProc mTag aTag dTag).Returns #[] obs ∧
      obs.rc = bsslExpectedForTags mTag aTag dTag := by
  haveI : ModuleNoStackAlloc (bsslProc mTag aTag dTag).unit.mod :=
    ModuleNoStackAlloc.of_opsDet bsslDemoMod_opsDet
  exact ⟨(nativeProc_consistent_closed (P := bsslProc mTag aTag dTag) rfl
      (bsslDom_empty mTag aTag dTag)).1,
   interpModule_exists_returns (P := bsslProc mTag aTag dTag) rfl
      (bsslDom_empty mTag aTag dTag)⟩

/-! ## 2. `Det/Reloc` Theorem B (`bsslDemoMod_opsDet`, `Module.relocCheck`, `detOutcome`) -/
private def bsslEvpRelocCfg : RelocCfg where
  regions := [⟨4, none⟩, ⟨4, none⟩, ⟨3, none⟩, ⟨3, none⟩]
private theorem bsslEvpRelocCfg_fieldRangesScalar : bsslEvpRelocCfg.fieldRangesScalar = true := rfl
private def sigEvpInit : RelocSig := ⟨[.ptr 0 .unbnd, .ptr 1 .unbnd], []⟩
private def sigEvpUpdate : RelocSig :=
  ⟨[.ptr 0 .unbnd, .ptr 1 .unbnd, .ptr 2 .unbnd, .scal .any], []⟩
private def sigEvpFinal : RelocSig := ⟨[.ptr 0 .unbnd, .ptr 1 .unbnd, .ptr 3 .unbnd], []⟩
private def sigEvpDigest : RelocSig :=
  ⟨[.optPtr 0 false, .ptr 1 .unbnd, .ptr 2 .unbnd, .scal .any, .ptr 3 .unbnd], [.scal .any]⟩
private def bsslEvpRelocSigs : SigTable := [ ("bssl__Sha256Md__0__init__vthunk", sigEvpInit)
  , ("bssl__Sha384Md__0__init__vthunk", sigEvpInit)
  , ("bssl__Sha256Md__1__update__vthunk", sigEvpUpdate)
  , ("bssl__Sha384Md__1__update__vthunk", sigEvpUpdate)
  , ("bssl__Sha256Md__2__final_md__vthunk", sigEvpFinal)
  , ("bssl__Sha384Md__2__final_md__vthunk", sigEvpFinal)
  , ("bssl__evp_digest", sigEvpDigest) ]
private def bsslEvpRelocMod : Module :=
  { fns := [ bssl__Sha256Md__0__init__vthunk, bssl__Sha384Md__0__init__vthunk
           , bssl__Sha256Md__1__update__vthunk, bssl__Sha384Md__1__update__vthunk
           , bssl__Sha256Md__2__final_md__vthunk, bssl__Sha384Md__2__final_md__vthunk
           , bssl__evp_digest ] }
private theorem bsslEvpRelocMod_evpDigest_mem :
    bssl__evp_digest ∈ bsslEvpRelocMod.fns := by
  dsimp only [bsslEvpRelocMod]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))))
set_option maxRecDepth 32768 in
private theorem bsslEvpRelocMod_checked :
    bsslEvpRelocMod.relocCheck bsslEvpRelocCfg bsslEvpRelocSigs (fun _ => .empty) = true := rfl
private theorem bssl_evp_digest_reloc_sound :
    FnRelocOK bsslEvpRelocCfg bsslEvpRelocMod bssl__evp_digest sigEvpDigest :=
  Module.relocCheck_sound bsslEvpRelocMod_checked bsslEvpRelocMod_evpDigest_mem rfl
private theorem bssl_evp_digest_detOutcome_any_valid
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement bsslEvpRelocCfg ρ₁)
    (hV₂ : ValidPlacement bsslEvpRelocCfg ρ₂)
    (hsz : ∀ r < bsslEvpRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit bsslEvpRelocCfg ρ₁)
    {fuel : Nat} {args₁ args₂ : Tup Val bssl__evp_digest.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val bssl__evp_digest.rs} {m₁' : Mem 64}
    (hargs : TupValRel bsslEvpRelocCfg ρ₁ ρ₂ sigEvpDigest.argKinds bssl__evp_digest.as args₁ args₂)
    (hm : MemRel bsslEvpRelocCfg ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn bsslEvpRelocMod fuel bssl__evp_digest args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val bssl__evp_digest.as) (m : Mem 64),
      ValidPlacement bsslEvpRelocCfg ρ →
      (∀ r < bsslEvpRelocCfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel bsslEvpRelocCfg ρ₁ ρ sigEvpDigest.argKinds bssl__evp_digest.as args₁ args →
      MemRel bsslEvpRelocCfg ρ₁ ρ m₁ m →
      interpFn bsslEvpRelocMod fuel bssl__evp_digest args m ≠ .ub) : ∃ r₂ m₂',
      interpFn bsslEvpRelocMod fuel bssl__evp_digest args₂ m₂ = .ok r₂ m₂' ∧
      detOutcome bsslEvpRelocMod bssl__evp_digest args₁ m₁ = (r₁, m₁') ∧
      detOutcome bsslEvpRelocMod bssl__evp_digest args₂ m₂ = (r₂, m₂') ∧ r₁.1 = r₂.1 ∧
      MemRel bsslEvpRelocCfg ρ₁ ρ₂ m₁' m₂' := by
  have hlock : FnRelocLockstep bsslEvpRelocCfg bsslEvpRelocMod bssl__evp_digest sigEvpDigest :=
    Module.relocCheck_lockstep bsslEvpRelocMod_checked bsslEvpRelocMod_evpDigest_mem rfl
  obtain ⟨r₂, m₂', h2, hd1, hd2, hret, hm'⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hV₁ hV₂ hsz hfit bsslEvpRelocCfg_fieldRangesScalar
      rfl rfl hargs hm h1 hno_ub
  exact ⟨r₂, m₂', h2, hd1, hd2, hret.1.1, hm'⟩

/-! ## 3. 3-Way Parity: `FlatInterp` vs `FastInterp` (`Pack64` `131`) vs `PrintC` ASan/UBSan -/

private theorem memRefines_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemRefines mem (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p b hget
  have hmem : p ∈ mem.data.toList.At 0#64 := by
    rw [ExtHashMap.get?_eq_getElem?] at hget
    exact (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hget]))
  obtain ⟨j, hj, rfl⟩ := (mem_At_iff mem.data.toList 0#64 p).mp hmem
  rw [get?_At_idx mem.data.toList 0#64 j (by omega) (by omega), List.getElem?_eq_getElem hj,
    Option.some.injEq] at hget
  have hp : (0#64 + BitVec.ofNat 64 j).toNat = j := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  refine ⟨by rw [hp]; omega, ?_⟩
  have heq : mem[(0#64 + BitVec.ofNat 64 j).toNat]'(by rw [hp]; omega) =
      mem.data.toList[j]'hj := by simp only [hp]; rfl
  exact heq.trans hget
private def countOpcodeByte (pp : PackedProg) (op : UInt8) : Nat := Id.run do
  let n := pp.words.size / 8
  let mut cnt := 0
  for i in [:n] do if pp.words[i * 8]! == op then cnt := cnt + 1
  return cnt
private def runFlatDispatch (mT aT dT : UInt64) (fuel : Nat := 50000) :
    Option (UInt64 × ByteArray) :=
  let baseOff : Nat := 64
  let totalSz := baseOff + bsslArenaBytes
  let m0 : Mem 64 := (List.replicate totalSz (0 : UInt8)).At 0#64
  match interpModule bsslDemoMod_module fuel "bssl_tls_checked_dispatch"
      [i64, i64, i64, i64] [i64]
      (BitVec.ofNat 64 baseOff, mT.toBitVec, aT.toBitVec, dT.toBitVec, ()) m0 with
  | .ok (retBv, ()) mOut =>
    let outArr : Array UInt8 := (List.range totalSz).toArray.map fun i =>
      (mOut.get? (BitVec.ofNat 64 i)).getD 0
    some (retBv.toNat.toUInt64, ByteArray.mk outArr)
  | _ => none
private def runFastDispatch (mT aT dT : UInt64) (fuel : Nat := 50000) :
    Option (UInt64 × ByteArray × Nat) :=
  match FastInterp.compile bsslDemoMod_module with
  | .error _ => none
  | .ok P0 =>
    let Pf := P0
    let pp := packProg Pf
    let op131Cnt := countOpcodeByte pp callTableOpcode
    let args : List UInt64 := [64, mT, aT, dT]
    let mem0 := ByteArray.mk (Array.replicate (64 + bsslArenaBytes) 0)
    if hwf : Pf.wf = true then
      if hcl : progClosed Pf = true then
        if hchk : checkPacked Pf pp = true then
          if hmem : mem0.size < USize.size then
            match hfind : Pf.findFn "bssl_tls_checked_dispatch" with
            | none => none
            | some idx => match hfn : Pf.fns[idx]? with
              | none => none
              | some fn => if hargs : args.length ≤ fn.arity.toNat then
                  let m0 := mem0.data.toList.At 0#64
                  let a0 := AVM.init Pf "bssl_tls_checked_dispatch" args m0
                  match hrun : AVM.run Pf fuel a0 with
                  | .done [retVal] _ =>
                    have hcl' : Pf.closed = true := (progClosed_eq_closed Pf).symm.trans hcl
                    have hrel : StateRel Pf a0 (initVMState fn args mem0) :=
                      stateRel_of_init hwf hcl' hfind hfn hargs hmem (memRefines_at0 mem0 hmem)
                    have hs : VM.SafeHalts Pf (initVMState fn args mem0) :=
                      (vm_refines hwf hrel hrun).choose
                    let s0 := initVMState fn args mem0
                    let (rsPack, memPack) :=
                      runPackedSafe Pf pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
                    let (rsVm, memVm) :=
                      VM.runSafe Pf s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
                    if rsPack == [retVal] && rsVm == [retVal] && memPack == memVm then
                      some (retVal, memPack, op131Cnt)
                    else none
                  | _ => none
                else none
          else none
        else none
      else none
    else none
private def bsslParityVectors : List (UInt64 × UInt64 × UInt64 × UInt64) :=
  [ (0, 0, 0, 0x000a01050070207a)
  , (1, 1, 1, 0x01140206007a6954)
  , (0, 1, 1, 0x010a010500706954)
  , (1, 0, 0, 0x00140206007a207a)
  , (2, 0, 0, 0) ]
private def testBsslFlatAndFastParity : Bool := bsslParityVectors.all fun (mT, aT, dT, want) =>
    match runFlatDispatch mT aT dT, runFastDispatch mT aT dT with
    | some (rFlat, mFlat), some (rFast, mFast, op131Cnt) =>
      rFlat == want && rFast == want && mFlat == mFast && op131Cnt >= 10
    | _, _ => false
/-- info: true -/
#guard_msgs in #eval testBsslFlatAndFastParity
private def strHas (hay needle : String) : Bool := (hay.splitOn needle).length >= 2
#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule bsslDemoMod_module, PrintC.ppTHeader bsslDemoMod_module with
    | .ok c, .ok h => do
      if !strHas c "TQBE_C_UB(\"callTable out of bounds\")" ||
         !strHas h "bssl_tls_checked_dispatch" then
        throw <| IO.userError "PrintC missing callTable guard or entry prototype"
      pure c
    | .error e, _ => throw <| IO.userError s!"PrintC.ppTModule failed: {e}"
    | _, .error e => throw <| IO.userError s!"PrintC.ppTHeader failed: {e}"
  let harness := cSrc ++ "
#include <stdio.h>
#include <string.h>
int main(void) {
  static const uint64_t cases[5][4] = {
    {0, 0, 0, 0x000a01050070207aULL},
    {1, 1, 1, 0x01140206007a6954ULL},
    {0, 1, 1, 0x010a010500706954ULL},
    {1, 0, 0, 0x00140206007a207aULL},
    {2, 0, 0, 0ULL}
  };
  for (int i = 0; i < 5; ++i) {
    uint8_t arena[336];
    memset(arena, 0, sizeof(arena));
    uint64_t r = bssl_tls_checked_dispatch((uint64_t)(uintptr_t)arena,
      cases[i][0], cases[i][1], cases[i][2]);
    if (r != cases[i][3]) {
      fprintf(stderr, \"case %d mismatch: got 0x%llx want 0x%llx\\n\",
        i, (unsigned long long)r, (unsigned long long)cases[i][3]);
      return 1;
    }
  }
  return 0;
}
"
  IO.FS.withTempDir fun dir => do
    let cPath := dir / "bssl_demo_printc.c"
    let binPath := dir / "bssl_demo_printc.bin"
    IO.FS.writeFile cPath harness
    let sanFlags := #[
      "-std=c99", "-O2", "-Wall", "-Werror", "-ILeanQbe/T/Runtime",
      "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
      cPath.toString, "-o", binPath.toString
    ]
    let mut linked := false
    for cc in ["clang", "gcc"] do
      if !linked then
        let comp ← IO.Process.output { cmd := cc, args := sanFlags }
        if comp.exitCode == 0 then linked := true
    if !linked then
      let compGcc ← IO.Process.output { cmd := "gcc", args := sanFlags }
      throw <| IO.userError s!"PrintC C99 ASan+UBSan compile failed:\n{compGcc.stderr}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"PrintC sanitized binary failed:\n{runOut.stderr}"

/-! ## 4. Strict `<= std3` Axiom Audit & Public Headline Witness -/

private theorem co3_boringssl_core_suite_std3 : True := by
  have _ := @bsslDemoMod_ok
  have _ := @bssl_callSpec
  have _ := @bssl_tls13_callSpec
  have _ := @bssl_dtls13_callSpec
  have _ := @bssl_reject_callSpec
  have _ := @bssl_interp_totality_and_consistency
  have _ := @bssl_evp_digest_reloc_sound
  have _ := @bssl_evp_digest_detOutcome_any_valid
  exact trivial
#assert_std3 bsslDemoMod_checkAcyclic
#assert_std3 bsslDemoMod_fns_wf
#assert_std3 evp_digest_spec
#assert_std3 aead_seal_and_clean_spec
#assert_std3 bio_scoped_session_ok_spec
#assert_std3 bio_scoped_session_try_fail_spec
#assert_std3 send_handshake_flight_spec
#assert_std3 exec_flight_session_spec
#assert_std3 bssl_tls_checked_dispatch_spec
#assert_std3 bsslEnv_hasUniform_evpInit
#assert_std3 bsslEnv_hasUniform_evpUpdate
#assert_std3 bsslEnv_hasUniform_evpFinal
#assert_std3 bsslDemoMod_ok
#assert_std3 bssl_callSpec
#assert_std3 bssl_tls13_callSpec
#assert_std3 bssl_dtls13_callSpec
#assert_std3 bssl_reject_callSpec
#assert_std3 bssl_interp_totality_and_consistency
#assert_std3 bsslDemoMod_opsDet
#assert_std3 bsslEvpRelocMod_checked
#assert_std3 bssl_evp_digest_reloc_sound
#assert_std3 bssl_evp_digest_detOutcome_any_valid
#assert_std3 co3_boringssl_core_suite_std3
end LeanQbeTest.T.BoringSslDispatchDemoTest

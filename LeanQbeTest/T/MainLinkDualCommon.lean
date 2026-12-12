/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.MainLinkFixtures
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Target-Generic Multi-Chunk Linking Helpers (`MainLinkDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken-ISA imports, `<= std3`) target-support lemmas,
multi-chunk `FnSpec` derivations, `LinkedRunRet1Sep` execution corollaries, and negative-test
callee fixtures shared by `MainLinkAmd64Test` and `MainLinkArm64Test` over `MainLinkFixtures`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.MainLinkDualCommon

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbeTest.T.Common.MemFixtures
open LeanQbeTest.T.MainLinkFixtures

@[expose] def parBumpExt : List (SigEntry × Nat) := [(("bump", [i64, i64], [i64]), 0)]
@[expose] def dupChunkFns : List Fn := [{ fnDoubleBump with name := "bump" }]
@[expose] def badBumpExt (b : Nat) : List (SigEntry × Nat) :=
  [(("bump", [i64, i64], [i64]), b + 8)]

theorem twoChunkMod_supp_of (lt : LegalTarget)
    (hall : [fnBump, fnDoubleBump, fnTop].all (·.earlyOpt.body.supportsSource lt) = true) :
    ∀ f ∈ twoChunkMod.fns, (f.earlyOpt).body.supportsSource lt = true := by
  have h := supportsAll_to_forall hall
  intro f hf
  simp only [twoChunkMod, chunk1Fns, chunk2Fns, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact h _ (by simp)

theorem threeChunkMod_supp_of (lt : LegalTarget)
    (hall : [fnBump, fnDoubleBump, fnTop].all (·.earlyOpt.body.supportsSource lt) = true) :
    ∀ f ∈ threeChunkMod.fns, (f.earlyOpt).body.supportsSource lt = true := by
  have h := supportsAll_to_forall hall
  intro f hf
  simp only [threeChunkMod, chunk1Fns, chunk2Fns, chunk3Fns, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact h _ (by simp)

theorem twoChunk_doubleBump_fnSpec_of {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} (hcl : Rega.LabelClean T.toIsa) {h1 h2 : List T.toIsa.Hints}
    (M1 : Compiled T lt [] [] 0 chunk1Fns h1 2048)
    (M2 : Compiled T lt (M1.sigBounds ++ []) [] 0 chunk2Fns h2 2048)
    (hchk : checkLink L M1 M2 = true)
    (hsupp : ∀ f ∈ twoChunkMod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hl_as : lt.legalSig fnDoubleBump.as = fnDoubleBump.as := by rfl)
    (hl_rs : lt.legalSig fnDoubleBump.rs = fnDoubleBump.rs := by rfl) :
    let linked := linkCompiled L hcl M1 M2 hchk
    T.Defined linked.host "doubleBump" ∧
      T.FnSpec linked.host "doubleBump" doubleBumpSpec (linked.bound "doubleBump") 0 := by
  have h := linkCompiled_fnSpec hcl M1 M2 hchk twoChunkMod rfl linkΓ
    twoChunkMod_acyclic twoChunkMod_wf hsupp twoChunkMod_wp
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (f := fnDoubleBump) (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h.1, fnSpec_of_legalEnv_legalSig_eq_noExit hl_as hl_rs
    (by simp [twoChunkMod, Module.sigs, chunk1Fns, chunk2Fns, Fn.sig]) (fun _ _ _ _ _ hs => hs) h.2⟩

@[expose] def mkThreeChunks {T : Target} {lt : LegalTarget}
    {h1 h2 h3 : List T.toIsa.Hints} {ext3 : List (SigEntry × Nat)}
    (M1 : Compiled T lt [] [] 0 chunk1Fns h1 2048)
    (M2Par : Compiled T lt parBumpExt [] 0 chunk2Fns h2 2048)
    (M3 : Compiled T lt ext3 [] 0 chunk3Fns h3 2048) : List (CompiledChunk T lt [] 0) :=
  [ ⟨[], chunk1Fns, h1, 2048, M1⟩, ⟨parBumpExt, chunk2Fns, h2, 2048, M2Par⟩,
    ⟨ext3, chunk3Fns, h3, 2048, M3⟩ ]

theorem threeChunk_top_fnSpec_of {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} (hcl : Rega.LabelClean T.toIsa) (chunks : List (CompiledChunk T lt [] 0))
    (hchk : checkLinkList L [] chunks = true) (hfs : threeChunkMod.fns = chunksFns chunks)
    (hsupp : ∀ f ∈ threeChunkMod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hl_as : lt.legalSig fnTop.as = fnTop.as := by rfl)
    (hl_rs : lt.legalSig fnTop.rs = fnTop.rs := by rfl) :
    let linked := linkCompiledList L hcl [] chunks hchk
    T.Defined linked.host "top" ∧ T.FnSpec linked.host "top" topSpec (linked.bound "top") 0 := by
  have h := linkCompiledList_fnSpec hcl [] chunks hchk threeChunkMod hfs linkΓ
    threeChunkMod_acyclic threeChunkMod_wf hsupp threeChunkMod_wp
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (f := fnTop) (by simp [threeChunkMod, chunk1Fns, chunk2Fns, chunk3Fns])
  exact ⟨h.1, fnSpec_of_legalEnv_legalSig_eq_noExit hl_as hl_rs
    (by simp [threeChunkMod, Module.sigs, chunk1Fns, chunk2Fns, chunk3Fns, Fn.sig])
    (fun _ _ _ _ _ hs => hs) h.2⟩

abbrev LinkedRunRet1Sep {T : Target} {maxStack : Nat}
    (I : TargetInit T maxStack 8192) {lt : LegalTarget}
    {ext : List (SigEntry × Nat)} {fs : List Fn} {hints : List T.toIsa.Hints} {maxB : Nat}
    (M : Compiled T lt ext [] 0 fs hints maxB) (nm : Sym) (retVal : BitVec 64) : Prop :=
  Eventually (T.mach.step M.host)
    (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [i64]) (retVal, ()) (T.mach.data st) ∧
      (T.mach.mem (T.mach.data st) =⋆
        (cell64 0x1000#64 21#64 ⋆ emp) ⋆ T.Exit I.sp0 (M.bound nm) ⋆ emp))
    (T.mach.mkState (I.initState (as := [i64, i64]) (M.bound nm) initMemBytes (0x1000#64, 5#64, ()))
      (T.mach.labelAddr M.host nm))

theorem twoChunk_run_ret1_sep_of {T : Target} {maxStack : Nat} (I : TargetInit T maxStack 8192)
    {lt : LegalTarget} {fs : List Fn} {hints : List T.toIsa.Hints} {maxB : Nat}
    (M : Compiled T lt [] [] 0 fs hints maxB)
    (hf : T.FnSpec M.host "doubleBump" doubleBumpSpec (M.bound "doubleBump") 0)
    (hargs : (T.toIsa.assignArgs [i64, i64]).isSome = true) (hbound : maxB ≤ maxStack) :
    LinkedRunRet1Sep I M "doubleBump" 36#64 :=
  I.run_ret1_sep M hf initMemBytes (0x1000#64, 5#64, ()) 36#64 (cell64 0x1000#64 21#64 ⋆ emp)
    initMemBytes_len hargs ⟨10#64, emp, initMemBytes_cell, fun _ hm' => ⟨rfl, by simpa using hm'⟩⟩
    (fun _ _ h => h) hbound

theorem threeChunk_run_ret1_sep_of {T : Target} {maxStack : Nat} (I : TargetInit T maxStack 8192)
    {lt : LegalTarget} {fs : List Fn} {hints : List T.toIsa.Hints} {maxB : Nat}
    (M : Compiled T lt [] [] 0 fs hints maxB)
    (hf : T.FnSpec M.host "top" topSpec (M.bound "top") 0)
    (hargs : (T.toIsa.assignArgs [i64, i64]).isSome = true) (hbound : maxB ≤ maxStack) :
    LinkedRunRet1Sep I M "top" 37#64 :=
  I.run_ret1_sep M hf initMemBytes (0x1000#64, 5#64, ()) 37#64 (cell64 0x1000#64 21#64 ⋆ emp)
    initMemBytes_len hargs ⟨10#64, emp, initMemBytes_cell, fun _ hm' => ⟨rfl, by simpa using hm'⟩⟩
    (fun _ _ h => h) hbound

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``twoChunkMod_supp_of, ``threeChunkMod_supp_of,
  ``twoChunk_doubleBump_fnSpec_of, ``threeChunk_top_fnSpec_of,
  ``twoChunk_run_ret1_sep_of, ``threeChunk_run_ret1_sep_of]

end LeanQbeTest.T.MainLinkDualCommon

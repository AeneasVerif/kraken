module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
import LeanQbeTest.T.MainLinkFixtures
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Amd64.AsmV2.NativeBridge
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.MainLinkFixtures
meta import LeanQbe.T.MainHints

/-!
# End-to-End Tests for `Amd64.Native.realize` (`Amd64NativeRealizeTest`)

x86-64 only (`<= std3`, `0` `@[extern]`, `0` custom axioms, `0` Arm64, `0` legacy `Amd64/Asm/*`):

1. `twoUnit`: a verified two-function `QbeUnit` (`bump(p, d)`: `*p += d; return *p`, and
   `doubleBump(p, x)`, which calls `bump` twice), compiled in two chunks.
2. Two families of arch-free `NativeProc`s over it, one per entry point, each taking a pointer
   to an 8-byte zero-filled scratch buffer and an immediate. Their `QbeCallSpec`s are proved
   once, at QBE level, with no machine-level obligation.
3. `twoCert` (`compile_linked_chunks!`, acyclic `LinkedCert`) and `twoCertScc` (the same
   certificate as an all-acyclic `LinkedCertScc`).
4. `twoReal` (`realizeLinked`) and `twoRealScc` (`realize`): one `Realization byteSem twoUnit`
   exporting BOTH entry points of one image, with `abiClean` checked, for every
   `assembleX64CodeImage` build of the certificate's code.
5. End to end, per entry point: machine run under `byteSem` -> `Realization.returns` ->
   `NativeProc.Returns` -> `NativeProc.post_of_returns`; `Realization.consistent`;
   `Realization.exists_returns`; plus pinned-host `realizeLinked_pinned` reflection.
6. The build hypothesis is satisfiable: the assembler accepts the certificate's code.
7. `#assert_std3` on every new headline theorem and on the procedures and realizations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64NativeRealizeTest

open Std Std.ExtHashMap
open Kraken
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.MainLinkFixtures

/-! ## 1. The Verified Unit -/

def twoUnit : QbeUnit :=
  ⟨twoChunkMod, linkΓ,
    Module.moduleOk_of_checkAcyclic twoChunkMod_acyclic twoChunkMod_wf twoChunkMod_wp⟩

/-! ## 2. Arch-Free Procedures: One Scratch Pointer and One Immediate -/

/-- `(scratch pointer, immediate)` with one 8-byte zero-filled scratch buffer. -/
def cellAbi (v : UInt64) : NativeAbi := .ofArgs #[.scratchPtr 0, .imm v] #[8]

def cellDom (v : UInt64) : NativeDom := nativeArenaDom (cellAbi v)

/-- `bump` on a zero cell returns the increment. -/
def bumpPost (d : UInt64) : NativePost := fun _ obs => obs.rc = d.toBitVec

/-- `doubleBump` on a zero cell returns `x + (x + (x + 1))`. -/
def doubleBumpPost (x : UInt64) : NativePost := fun _ obs =>
  obs.rc = x.toBitVec + (x.toBitVec + (x.toBitVec + 1#64))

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

theorem bump_callSpec (d : UInt64) :
    QbeCallSpec twoUnit "bump" (cellAbi d) (cellDom d) (bumpPost d) := by
  refine ⟨fnBump.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ _ m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  refine twoChunkMod_wp fnBump List.mem_cons_self _ m _ _ ?_
  exact ⟨0#64, arenaMem inBufs, arena_cell hm, fun _ _ => ⟨#[], ArenaReadsOuts.empty, by
    change 0#64 + d.toBitVec = d.toBitVec; rw [BitVec.zero_add]⟩⟩

theorem doubleBump_callSpec (x : UInt64) :
    QbeCallSpec twoUnit "doubleBump" (cellAbi x) (cellDom x) (doubleBumpPost x) := by
  refine ⟨fnDoubleBump.body, List.mem_cons_of_mem _ List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ _ m hm
  obtain ⟨p, rfl⟩ := scratch_one hscr
  refine twoChunkMod_wp fnDoubleBump (List.mem_cons_of_mem _ List.mem_cons_self) _ m _ _ ?_
  exact ⟨0#64, arenaMem inBufs, arena_cell hm, fun _ _ => ⟨#[], ArenaReadsOuts.empty, by
    change 0#64 + x.toBitVec + (0#64 + x.toBitVec + (x.toBitVec + 1#64)) = _
    rw [BitVec.zero_add]⟩⟩

def bumpProc (d : UInt64) : NativeProc :=
  { unit := twoUnit, fn := "bump", abi := cellAbi d, dom := cellDom d, post := bumpPost d
    spec := bump_callSpec d }

def doubleBumpProc (x : UInt64) : NativeProc :=
  { unit := twoUnit, fn := "doubleBump", abi := cellAbi x, dom := cellDom x
    post := doubleBumpPost x, spec := doubleBump_callSpec x }

/-- The empty input array is admitted (the procedures take no input buffers). -/
theorem cellDom_empty (v : UInt64) : cellDom v #[] = true := rfl

/-! ## 3. Compiler Certificates: Acyclic `LinkedCert` and All-Acyclic `LinkedCertScc` -/

open scoped LeanQbe.T in
linked_seg_cert! twoCert
  x64Target x64Layout x64LegalTarget x64LabelClean twoChunkMod
  (hints := live) (chunkSize := 1) (compile := true)

/-- Two chunks: `doubleBump` is linked against the separately compiled `bump`. -/
example : twoCert.numChunks = 2 := rfl

/-- The same certificate as a `LinkedCertScc`. -/
noncomputable def twoCertScc :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean twoChunkMod :=
  LinkedCertScc.ofLinkedCert twoCert rfl (by exact Eq.refl true)

theorem twoCertScc_allAcyc : twoCertScc.AllAcyc :=
  LinkedCertScc.allAcyc_ofLinkedCert twoCert rfl _

/-! ## 4. One Realization, Two Entry Points -/

/-- Both functions are entry points of the one image. -/
def twoExports : List Sym := ["bump", "doubleBump"]

theorem twoCert_abiClean : abiClean twoCert.code = true := by t_kernel_rfl

theorem twoCert_noBareRelLabel : noBareRelLabelProg twoCert.code = true := by t_kernel_rfl

theorem twoCertScc_abiClean : abiClean twoCertScc.code = true := by t_kernel_rfl

theorem twoCertScc_noBareRelLabel : noBareRelLabelProg twoCertScc.code = true := by t_kernel_rfl

/-- `realizeLinked`: from the acyclic `LinkedCert`, targeting host-free `byteSem` (`abiClean`). -/
noncomputable def twoReal (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 twoExports twoCert.code = .ok img) :
    Realization byteSem twoUnit :=
  realizeLinked twoUnit twoCert (by decide) img twoExports
    (ImageOk.of_build hbuild) _ (hostsImage_of_build _ _ _ _ hbuild)
    twoCert_abiClean (noBareRelLabel_of_build _ _ _ _ hbuild twoCert_noBareRelLabel)

/-- `realize`: from the all-acyclic `LinkedCertScc`, targeting host-free `byteSem` (`abiClean`). -/
noncomputable def twoRealScc (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 twoExports twoCertScc.code = .ok img) :
    Realization byteSem twoUnit :=
  realize twoUnit twoCertScc twoCertScc_allAcyc (by decide) img twoExports
    (ImageOk.of_build hbuild) _ (hostsImage_of_build _ _ _ _ hbuild)
    twoCertScc_abiClean (noBareRelLabel_of_build _ _ _ _ hbuild twoCertScc_noBareRelLabel)

theorem twoReal_exports (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 twoExports twoCert.code = .ok img) :
    (twoReal img hbuild).exports = ["bump", "doubleBump"] := rfl

theorem twoReal_image (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 twoExports twoCert.code = .ok img) :
    (twoReal img hbuild).image = img := rfl

/-! ## 5. End to End -/

section EndToEnd

variable (img : CodeImage)
  (hbuild : assembleX64CodeImage .allRel32 twoExports twoCert.code = .ok img)

include hbuild in
/-- Entry 1: every machine-level return value of `bump` is a `NativeProc.Returns` observation. -/
theorem bump_returns (d : UInt64) {ins : NativeInputs} {obs : NativeObs}
    (hdom : cellDom d ins = true)
    (r : img.Returns byteSem "bump" (cellAbi d) ins obs) :
    (bumpProc d).Returns ins obs :=
  (twoReal img hbuild).returns (P := bumpProc d) List.mem_cons_self hdom r

include hbuild in
/-- Entry 1, end to end: a machine run of `bump` returns the increment. -/
theorem bump_end_to_end (d : UInt64) {ins : NativeInputs} {obs : NativeObs}
    (hdom : cellDom d ins = true)
    (r : img.Returns byteSem "bump" (cellAbi d) ins obs) :
    obs.rc = d.toBitVec :=
  NativeProc.post_of_returns (bump_returns img hbuild d hdom r)

include hbuild in
/-- Entry 2 of the same image, end to end: `doubleBump` runs `bump` twice. -/
theorem doubleBump_end_to_end (x : UInt64) {ins : NativeInputs} {obs : NativeObs}
    (hdom : cellDom x ins = true)
    (r : img.Returns byteSem "doubleBump" (cellAbi x) ins obs) :
    obs.rc = x.toBitVec + (x.toBitVec + (x.toBitVec + 1#64)) :=
  NativeProc.post_of_returns
    ((twoReal img hbuild).returns (P := doubleBumpProc x)
      (List.mem_cons_of_mem _ List.mem_cons_self) hdom r)

include img hbuild in
/-- `Realization.consistent`: the realized procedures have no vacuous contract. -/
theorem bump_consistent (d : UInt64) :
    ¬ QbeCallSpec twoUnit "bump" (cellAbi d) (cellDom d) (fun _ _ => False) :=
  (twoReal img hbuild).consistent (P := bumpProc d) List.mem_cons_self (cellDom_empty d)

include img hbuild in
theorem doubleBump_consistent (x : UInt64) :
    ¬ QbeCallSpec twoUnit "doubleBump" (cellAbi x) (cellDom x) (fun _ _ => False) :=
  (twoReal img hbuild).consistent (P := doubleBumpProc x)
    (List.mem_cons_of_mem _ List.mem_cons_self) (cellDom_empty x)

/-- Totality: `byteSem` has a run of `doubleBump` on the empty input, returning
`x + (x + (x + 1))`, and reflecting to a loaded pinned host. -/
theorem doubleBump_exists_run (x : UInt64) :
    ∃ obs, img.Returns byteSem "doubleBump" (cellAbi x) #[] obs ∧
      obs.rc = x.toBitVec + (x.toBitVec + (x.toBitVec + 1#64)) ∧
      ∃ base : Int64, X64V2CodeLoaded XedKrakenDecodeRel img base
        (x64V2HostOfBuild .allRel32 twoExports twoCert.code img hbuild base) := by
  obtain ⟨obs, hret, _, hpost⟩ := (twoReal img hbuild).exists_returns (P := doubleBumpProc x)
    (List.mem_cons_of_mem _ List.mem_cons_self) (cellDom_empty x)
  have hpSpec := spec_of_linkedCert twoUnit twoCert (by decide) (ImageOk.of_build hbuild)
    (hostsImage_of_build _ _ _ _ hbuild) (List.mem_cons_of_mem _ List.mem_cons_self)
    (doubleBump_callSpec x)
  have hpin := returns_pinned_of_byteSem hpSpec (cellDom_empty x)
    (noBareRelLabel_of_build _ _ _ _ hbuild twoCert_noBareRelLabel) hret
  exact ⟨obs, hret, hpost, pinnedSem_returns_loaded hpin⟩

end EndToEnd

/-- The `LinkedCertScc` realization gives the same end-to-end statement. -/
theorem doubleBump_end_to_end_scc (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 twoExports twoCertScc.code = .ok img)
    (x : UInt64) {ins : NativeInputs} {obs : NativeObs} (hdom : cellDom x ins = true)
    (r : img.Returns byteSem "doubleBump" (cellAbi x) ins obs) :
    obs.rc = x.toBitVec + (x.toBitVec + (x.toBitVec + 1#64)) :=
  NativeProc.post_of_returns
    ((twoRealScc img hbuild).returns (P := doubleBumpProc x)
      (List.mem_cons_of_mem _ List.mem_cons_self) hdom r)

/-! ## 6. The Build Hypothesis Is Satisfiable -/

/-- The certificate's code as its literal chunk directives (computable). -/
def twoCode : _root_.Program := chunksCode twoCert.chunks

theorem twoCert_code_eq : twoCert.code = twoCode := rfl

/-- The assembler accepts the certificate's code and exports both entries in bounds. -/
def buildOk : Bool :=
  match assembleX64CodeImage .allRel32 twoExports twoCode with
  | .ok img => img.hasValidEntry "bump" && img.hasValidEntry "doubleBump" &&
      img.arch == .x86_64 && decide (0 < img.text.size)
  | .error _ => false

#guard buildOk

/-! ## 6b. `qbe_realize` Regression: `(staged := true)`, `(cert := ...)`, `(imageShards := 2)` -/

qbe_realize twoUnit exports ["bump", "doubleBump"] (name := twoStaged) (staged := true)

qbe_realize twoUnit exports ["bump", "doubleBump"]
  (name := twoReuseSharded) (cert := twoCert) (imageShards := 2)

theorem twoStaged_consistent (d : UInt64) :
    ¬ QbeCallSpec twoUnit "bump" (cellAbi d) (cellDom d) (fun _ _ => False) :=
  twoStagedReal.consistent (P := bumpProc d) List.mem_cons_self (cellDom_empty d)

theorem twoReuseSharded_consistent (x : UInt64) :
    ¬ QbeCallSpec twoUnit "doubleBump" (cellAbi x) (cellDom x) (fun _ _ => False) :=
  twoReuseShardedReal.consistent (P := doubleBumpProc x)
    (List.mem_cons_of_mem _ List.mem_cons_self) (cellDom_empty x)

#guard twoStagedImg.text == twoReuseShardedImg.text

section RealizeMetaChecks
meta section
open Lean Meta
#eval show MetaM Unit from do
  let env ← getEnv
  for nm in [``twoReuseShardedImg ++ `shards ++ `ds0,
             ``twoReuseShardedImg ++ `shards ++ `ds1,
             ``twoReuseShardedImg ++ `shards ++ `code_eq_flatten,
             ``twoReuseShardedImg ++ `shards ++ `abiClean_prog,
             ``twoReuseShardedImg ++ `shards ++ `noBareRel_prog] do
    if !env.contains nm then
      throwError "expected sharded qbe_realize declaration '{nm}'"
  let autoDef := Lean.mkPrivateName env (``twoStagedCert ++ `aux ++ `autoFlat ++ `flat ++ `f0)
  if !env.contains autoDef then
    throwError "expected auto-materialized private TFlatFn '{autoDef}'"
  if !Lean.isNoncomputable env autoDef then
    throwError "expected auto-materialized TFlatFn '{autoDef}' to be noncomputable"
end
end RealizeMetaChecks

/-! ## 7. `<= std3` Audits -/

-- Arch-free certificate bridge.
#assert_std3 LeanQbe.T.Native.nativeSig_legalSig
#assert_std3 LeanQbe.T.Native.QbeCallSpec.nativeSpec
#assert_std3 LeanQbe.T.Native.QbeUnit.bodyEnv_of_nativeSpec
#assert_std3 LeanQbe.T.Native.semChunks_of_moduleOk
#assert_std3 LeanQbe.T.LinkedCertScc.allAcyc_ofLinkedCert
#assert_std3 LeanQbe.T.LinkedCertScc.sem_of_moduleOk
#assert_std3 LeanQbe.T.Native.fnSpec_native_of_linkedCert
#assert_std3 LeanQbe.T.Native.fnSpec_native_of_linkedCertScc
-- x86-64 pinned semantics and realization.
#assert_std3 LeanQbe.T.Amd64.Native.pinnedSem
#assert_std3 LeanQbe.T.Amd64.Native.pinnedSem_mayReturn_iff
#assert_std3 LeanQbe.T.Amd64.Native.pinnedSem_returns_loaded
#assert_std3 LeanQbe.T.Amd64.Native.ImageOk.of_checkValid
#assert_std3 LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat
#assert_std3 LeanQbe.T.Amd64.Native.ImageOk.of_build
#assert_std3 LeanQbe.T.Amd64.Native.hostsImage_of_build
#assert_std3 LeanQbe.T.Amd64.Native.x64_argsIn_nativeArgs
#assert_std3 LeanQbe.T.Amd64.AsmV2.NativeBridge.X64ConformingCall.argsIn_nativeArgs
#assert_std3 LeanQbe.T.Amd64.Native.spec_of_nativeFnSpec
#assert_std3 LeanQbe.T.Amd64.Native.spec_of_linkedCertScc
#assert_std3 LeanQbe.T.Amd64.Native.spec_of_linkedCert
#assert_std3 LeanQbe.T.Amd64.Native.realize
#assert_std3 LeanQbe.T.Amd64.Native.realizeLinked
-- Portable interface used end to end.
#assert_std3 LeanQbe.T.Native.Realization.returns
#assert_std3 LeanQbe.T.Native.Realization.consistent
#assert_std3 LeanQbe.T.Native.Realization.exists_returns
#assert_std3 LeanQbe.T.Native.NativeProc.post_of_returns
-- This test: procedures, certificates, realizations, end-to-end theorems.
#assert_std3 bump_callSpec
#assert_std3 doubleBump_callSpec
#assert_std3 bumpProc
#assert_std3 doubleBumpProc
#assert_std3 twoCert
#assert_std3 twoCertScc
#assert_std3 twoReal
#assert_std3 twoRealScc
#assert_std3 bump_returns
#assert_std3 bump_end_to_end
#assert_std3 doubleBump_end_to_end
#assert_std3 bump_consistent
#assert_std3 doubleBump_consistent
#assert_std3 doubleBump_exists_run
#assert_std3 doubleBump_end_to_end_scc
#assert_std3 twoStagedReal
#assert_std3 twoStaged_abiClean
#assert_std3 twoStaged_noBareRelLabel
#assert_std3 twoStaged_consistent
#assert_std3 twoReuseShardedReal
#assert_std3 twoReuseSharded_abiClean
#assert_std3 twoReuseSharded_noBareRelLabel
#assert_std3 twoReuseSharded_consistent

end LeanQbeTest.T.Amd64NativeRealizeTest

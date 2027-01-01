module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbeTest.T.Common.Fixtures
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbe.T.MainHints

/-!
# End-to-End Test of `Arm64.Native.realize` (`Arm64NativeRealizeTest`)

Arch-isolated (`0` x86-64 imports), `<= std3`, `0` `@[extern]`, `0` custom axioms:

1. A verified QBE unit `certUnit` (the six-function fixture module `certMod` with its contract
   environment `certΓ`) and its AArch64 compiler certificate (`compile_linked_chunks!`, plus the
   same certificate lifted to `LinkedCertScc`).
2. Two arch-free `NativeProc`s over two different entry points: `scale` on a buffer length
   (pure) and `inc` on a zeroed scratch cell and a buffer length (loads and stores scratch).
3. `certReal` / `certRealScc`: ONE realization at the pinned host-free type
   `Realization Arm64.Native.byteSem certUnit` with two exports, built by
   `realizeLinked` / `realize` (with `abiClean` checked) and no per-procedure machine-level
   obligation.
4. End to end, for both entries of the one image: `Realization.consistent`,
   `Realization.returns` (every machine-level return value satisfies the QBE postcondition),
   `Realization.exists_returns` (a machine run exists and returns the specified value), the
   loaded image recovered from a `Returns` fact, and `ImageOk` of a `Nat`-literal image.
5. Literal pool: a pool load accepted by `ArmXmlKrakenDecodeRel` reads eight image bytes that
   hold the literal; `arm64EvalWord` on data words.
6. `#assert_std3` on every new headline theorem and on the terms the hook would guard.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64NativeRealizeTest

open Kraken.AArch64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Native
open LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbeTest.T.Common.Fixtures

/-! ## 1. A Verified Unit and its AArch64 Certificates -/

linked_seg_cert! armCert
  armTarget armLayout armLegalTarget armLabelClean certMod (hints := live) (chunkSize := 2)

theorem certModOk : ModuleOk certΓ certMod :=
  Module.moduleOk_of_checkAcyclic certMod_acyclic certMod_wf certMod_wp

/-- The unit of compilation and of `mmap`: six functions, one contract environment. -/
def certUnit : QbeUnit := ⟨certMod, certΓ, certModOk⟩

/-- The same certificate as a `LinkedCertScc` (all chunks acyclic). -/
noncomputable def armCertScc :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean certMod [] [] 0 2048 [] :=
  LinkedCertScc.ofLinkedCert armCert rfl (by t_kernel_rfl)

theorem armCertScc_allAcyc : armCertScc.AllAcyc :=
  LinkedCertScc.allAcyc_ofLinkedCert armCert rfl _

/-- Two entry points of the one image. -/
def certExports : List Sym := ["scale", "inc"]

/-! ## 2. Two Arch-Free Procedures over Two Entry Points -/

private theorem snd_getD_of_matches {inBufs : List (BitVec 64 × List UInt8)}
    {ins : NativeInputs} (h : ArenaMatchesInputs inBufs ins) {i : Nat} (hi : i < ins.size) :
    (inBufs.getD i (0#64, [])).2 = ins.getD i [] := by
  obtain ⟨hlen, hget⟩ := h
  have hi' : i < inBufs.length := hlen ▸ hi
  have h1 : inBufs.getD i (0#64, []) = inBufs[i] := by simp [List.getD, hi']
  have h2 : ins.getD i [] = ins[i] := by simp [Array.getD, hi]
  rw [h1, h2, hget i hi]

private theorem size_pos_of_len0 {abi : NativeAbi} {ins : NativeInputs}
    (h0 : NativeArg.len 0 ∈ abi.args.toList)
    (hdom : nativeArenaDom abi maxNativeArenaBytes ins = true) : 0 < ins.size := by
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  simp only [NativeAbi.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
  simpa using hwf.2.1 _ h0

/-- `scale(x) = x + x`, called with the byte length of input buffer `0`. -/
def scaleAbi : NativeAbi := NativeAbi.ofArgs #[.len 0]

def scalePost : NativePost := fun ins obs =>
  obs.rc = BitVec.ofNat 64 (ins.getD 0 []).length + BitVec.ofNat 64 (ins.getD 0 []).length

theorem scale_spec :
    QbeCallSpec certUnit "scale" scaleAbi (nativeArenaDom scaleAbi) scalePost := by
  refine ⟨fnScale.body, List.mem_cons_of_mem _ List.mem_cons_self, by decide, fun _ h => h,
    fun ins hdom inBufs scrBufs hin _ _ _ m _ => ?_⟩
  have hpos : 0 < ins.size := size_pos_of_len0 (by simp [scaleAbi, NativeAbi.ofArgs]) hdom
  refine scale_wp (xs := nativeArgs inBufs scrBufs [.len 0]) ?_
  have hb := snd_getD_of_matches hin hpos
  refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
  change BitVec.ofNat 64 (inBufs.getD 0 (0#64, [])).2.length +
      BitVec.ofNat 64 (inBufs.getD 0 (0#64, [])).2.length =
    BitVec.ofNat 64 (ins.getD 0 []).length + BitVec.ofNat 64 (ins.getD 0 []).length
  rw [hb]

def scaleProc : NativeProc :=
  { unit := certUnit, fn := "scale", abi := scaleAbi, dom := nativeArenaDom scaleAbi
    post := scalePost, spec := scale_spec }

/-- `inc(p, d)` adds `d` to the 64-bit cell at `p`, stores it back and returns it. Called with a
zeroed 8-byte scratch cell and the byte length of input buffer `0`, it returns that length. -/
def incAbi : NativeAbi := NativeAbi.ofArgs #[.scratchPtr 0, .len 0] #[8]

def incPost : NativePost := fun ins obs => obs.rc = BitVec.ofNat 64 (ins.getD 0 []).length

theorem inc_spec : QbeCallSpec certUnit "inc" incAbi (nativeArenaDom incAbi) incPost := by
  refine ⟨fnInc.body, List.mem_cons_self, by decide, fun _ h => h,
    fun ins hdom inBufs scrBufs hin hscr _ _ m hm => ?_⟩
  have hpos : 0 < ins.size := size_pos_of_len0 (List.mem_cons_of_mem _ List.mem_cons_self) hdom
  have hb := snd_getD_of_matches hin hpos
  obtain ⟨hlen, hget⟩ := hscr
  rcases scrBufs with _ | ⟨⟨p, b⟩, _ | ⟨_, _⟩⟩
  · cases hlen
  · have hz : b = List.replicate 8 0 := hget 0 (by decide)
    subst hz
    refine inc_wp (xs := nativeArgs inBufs [(p, List.replicate 8 0)] [.scratchPtr 0, .len 0])
      ⟨0#64, arenaMem inBufs, ?_, fun m' _ => ⟨#[], ArenaReadsOuts.empty, ?_⟩⟩
    · rw [sep_comm]
      change (arenaMem inBufs ⋆ Eq ((List.replicate 8 (0 : UInt8)).At p)) m
      simpa only [arenaMem, Std.ExtHashMap.sep_emp] using hm
    · change (0#64 + BitVec.ofNat 64 (inBufs.getD 0 (0#64, [])).2.length) =
        BitVec.ofNat 64 (ins.getD 0 []).length
      rw [hb, BitVec.zero_add]
  · cases hlen

def incProc : NativeProc :=
  { unit := certUnit, fn := "inc", abi := incAbi, dom := nativeArenaDom incAbi
    post := incPost, spec := inc_spec }

/-! ## 3. One Realization at the Pinned Type, Two Exports -/

/-- The assembler equation for the certificate's code: the one hypothesis the image validator
closes by kernel evaluation. -/
abbrev Built (code : Kraken.AArch64.Program) (img : CodeImage) : Prop :=
  assembleArm64CodeImage {} certExports code = .ok img

theorem armCert_abiClean : abiClean armCert.code = true := by t_kernel_rfl

theorem armCert_noLitAddr : noLitAddrProg armCert.code = true := by t_kernel_rfl

theorem armCertScc_abiClean : abiClean armCertScc.code = true := by t_kernel_rfl

theorem armCertScc_noLitAddr : noLitAddrProg armCertScc.code = true := by t_kernel_rfl

/-- From the acyclic `LinkedCert`, targeting host-free `byteSem` (`abiClean` checked). -/
noncomputable def certReal {img : CodeImage} (hbuild : Built armCert.code img) :
    Realization byteSem certUnit :=
  realizeLinked certUnit armCert (by decide) img certExports (ImageOk.of_build hbuild) _
    (hostsImage_of_build _ _ _ hbuild) armCert_abiClean
    (noLitAddr_of_build _ _ _ hbuild armCert_noLitAddr)

/-- From the `LinkedCertScc`, targeting host-free `byteSem` (`abiClean` checked). -/
noncomputable def certRealScc {img : CodeImage} (hbuild : Built armCertScc.code img) :
    Realization byteSem certUnit :=
  realize certUnit armCertScc armCertScc_allAcyc (by decide) img certExports
    (ImageOk.of_build hbuild) _ (hostsImage_of_build _ _ _ hbuild) armCertScc_abiClean
    (noLitAddr_of_build _ _ _ hbuild armCertScc_noLitAddr)

theorem certReal_image {img : CodeImage} (hbuild : Built armCert.code img) :
    (certReal hbuild).image = img := rfl

theorem certReal_exports {img : CodeImage} (hbuild : Built armCert.code img) :
    (certReal hbuild).exports = ["scale", "inc"] := rfl

theorem scale_exported {img : CodeImage} (hbuild : Built armCert.code img) :
    scaleProc.fn ∈ (certReal hbuild).exports := List.mem_cons_self

theorem inc_exported {img : CodeImage} (hbuild : Built armCert.code img) :
    incProc.fn ∈ (certReal hbuild).exports := List.mem_cons_of_mem _ List.mem_cons_self

/-! ## 4. End to End on Both Entries of the One Image -/

def insABC : NativeInputs := #[[0x61, 0x62, 0x63]]

theorem scale_dom : scaleProc.dom insABC = true := by decide

theorem inc_dom : incProc.dom insABC = true := by decide

/-- No contract of `scale` is vacuous on an admitted input. -/
theorem scale_consistent {img : CodeImage} (hbuild : Built armCert.code img) :
    ¬ QbeCallSpec certUnit "scale" scaleAbi (nativeArenaDom scaleAbi) (fun _ _ => False) :=
  (certReal hbuild).consistent (P := scaleProc) (scale_exported hbuild) scale_dom

theorem inc_consistent {img : CodeImage} (hbuild : Built armCert.code img) :
    ¬ QbeCallSpec certUnit "inc" incAbi (nativeArenaDom incAbi) (fun _ _ => False) :=
  (certReal hbuild).consistent (P := incProc) (inc_exported hbuild) inc_dom

/-- Every value a machine run of `scale` returns on a 3-byte input is `6`. -/
theorem scale_returns_6 {img : CodeImage} (hbuild : Built armCert.code img) {obs : NativeObs}
    (r : (certReal hbuild).image.Returns byteSem "scale" scaleAbi insABC obs) :
    scaleProc.Returns insABC obs ∧ obs.rc = 6#64 := by
  have h := (certReal hbuild).returns (P := scaleProc) (scale_exported hbuild) scale_dom r
  exact ⟨h, NativeProc.post_of_returns h⟩

/-- Every value a machine run of `inc` returns on a 3-byte input is `3`. -/
theorem inc_returns_3 {img : CodeImage} (hbuild : Built armCert.code img) {obs : NativeObs}
    (r : (certReal hbuild).image.Returns byteSem "inc" incAbi insABC obs) :
    incProc.Returns insABC obs ∧ obs.rc = 3#64 := by
  have h := (certReal hbuild).returns (P := incProc) (inc_exported hbuild) inc_dom r
  exact ⟨h, NativeProc.post_of_returns h⟩

/-- A machine run of each entry exists under `byteSem` and returns the specified value: the
realization is not vacuous. -/
theorem both_entries_run {img : CodeImage} (hbuild : Built armCert.code img) :
    (∃ obs, img.Returns byteSem "scale" scaleAbi insABC obs ∧ obs.rc = 6#64) ∧
    (∃ obs, img.Returns byteSem "inc" incAbi insABC obs ∧ obs.rc = 3#64) := by
  obtain ⟨obs₁, hr₁, _, hp₁⟩ :=
    (certReal hbuild).exists_returns (P := scaleProc) (scale_exported hbuild) scale_dom
  obtain ⟨obs₂, hr₂, _, hp₂⟩ :=
    (certReal hbuild).exists_returns (P := incProc) (inc_exported hbuild) inc_dom
  exact ⟨⟨obs₁, hr₁, hp₁⟩, ⟨obs₂, hr₂, hp₂⟩⟩

/-- The `LinkedCertScc` realization serves the same procedures. -/
theorem scale_returns_6_scc {img : CodeImage} (hbuild : Built armCertScc.code img)
    {obs : NativeObs}
    (r : (certRealScc hbuild).image.Returns byteSem "scale" scaleAbi insABC obs) :
    obs.rc = 6#64 :=
  NativeProc.post_of_returns
    ((certRealScc hbuild).returns (P := scaleProc) List.mem_cons_self scale_dom r)

/-- A `Returns` fact under the pinned semantics is a statement about the image bytes: the run
starts in `img` loaded as the pinned host, with a sound literal-pool table. -/
theorem returns_states_loaded_image {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {entry : String} {abi : NativeAbi} {ins : NativeInputs} {obs : NativeObs}
    (r : img.Returns (pinnedSem hostOf) entry abi ins obs) :
    ∃ base : Int64, Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img base (hostOf base) ∧
      ∃ poolAddr, Arm64PoolSound img.text poolAddr := by
  obtain ⟨base, hload⟩ := pinnedSem_returns_loaded r
  obtain ⟨_, poolAddr, hpool, _⟩ := hload.refines_prog
  exact ⟨base, hload, poolAddr, hpool⟩

/-- An entry that is not exported is not served. -/
theorem main_entry_not_exported {img : CodeImage} (hbuild : Built armCert.code img) :
    "main_entry" ∉ (certReal hbuild).exports := by
  rw [certReal_exports]; decide

/-- The `Nat`-literal route to `ImageOk`: a 4-byte image (`ret`) with one entry, validated by
kernel evaluation of `CodeImage.checkValidNat` on the literal. -/
theorem retImage_ok :
    ImageOk (CodeImage.ofNat .aarch64 0x01d65f03c0 [("f", 0)]) ["f"] :=
  ImageOk.of_checkValidNat (len := 4) (by decide)

/-! ## 5. Literal Pool and Data Words -/

/-- A literal-pool load accepted by the decode relation, against a pool table that is sound for
the image bytes, reads eight in-bounds image bytes that hold the literal, at the image offset
the instruction addresses. -/
theorem pool_load_reads_image {base : Int64} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {bs : List UInt8} {rt : RegOrZr .W64} {c : Int64}
    {pc : Int64} {labels : Kraken.Label → Int64} {text : ByteArray}
    (hdec : ArmXmlKrakenDecodeRel base labelsNat poolAddr bs 4
      ⟨.W64, .LDR rt (.lit (.pool ⟨.int64 c⟩))⟩ pc labels)
    (hpool : Arm64PoolSound text poolAddr) :
    ∃ (pcOff a : Nat) (delta : Int),
      pc = base + Int64.ofNat pcOff ∧ (pcOff : Int) + delta = (a : Int) ∧
      a + 8 ≤ text.size ∧ readU64LE text a = UInt64.ofBitVec (BitVec.ofInt 64 c.toInt) := by
  obtain ⟨_, _, dec, pcOff, _, _, hpc, _, hm⟩ := hdec
  obtain ⟨_, _, _, v, hv, a, ha, hdelta⟩ := hm
  have hvc : v = c.toInt := by simpa [evalConstInt] using hv.symm
  subst hvc
  obtain ⟨hin, hrd⟩ := hpool _ a ha
  exact ⟨pcOff, a, _, hpc, hdelta, hin, hrd⟩

#guard arm64EvalWord 8 (.int64 0x1122334455667788) ==
  some [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]
#guard arm64EvalWord 4 (.add (.int64 1) (.int64 2)) == some [3, 0, 0, 0]
#guard arm64EvalWord 8 (.int64 (-1)) == some [255, 255, 255, 255, 255, 255, 255, 255]
#guard arm64EvalWord 3 (.int64 1) == none          -- unsupported width
#guard arm64EvalWord 8 (.label "f") == none        -- no relocations

/-! ## 5b. `qbe_realize` Regression: `(staged := true)`, `(cert := ...)`, `(imageShards := 2)` -/

qbe_realize certUnit exports ["scale", "inc"] (name := certStaged) (staged := true)

qbe_realize certUnit exports ["scale", "inc"]
  (name := certReuseSharded) (cert := armCert) (imageShards := 2)

theorem certStaged_consistent :
    ¬ QbeCallSpec certUnit "scale" scaleAbi (nativeArenaDom scaleAbi) (fun _ _ => False) :=
  certStagedReal.consistent (P := scaleProc) List.mem_cons_self scale_dom

theorem certReuseSharded_consistent :
    ¬ QbeCallSpec certUnit "inc" incAbi (nativeArenaDom incAbi) (fun _ _ => False) :=
  certReuseShardedReal.consistent (P := incProc)
    (List.mem_cons_of_mem _ List.mem_cons_self) inc_dom

#guard certStagedImg.text == certReuseShardedImg.text

section RealizeMetaChecks
meta section
open Lean Meta
#eval show MetaM Unit from do
  let env ← getEnv
  for nm in [``certReuseShardedImg ++ `shards ++ `ds0,
             ``certReuseShardedImg ++ `shards ++ `ds1,
             ``certReuseShardedImg ++ `shards ++ `code_eq_flatten,
             ``certReuseShardedImg ++ `shards ++ `abiClean_prog,
             ``certReuseShardedImg ++ `shards ++ `noLitAddr_prog] do
    if !env.contains nm then
      throwError "expected sharded Arm64 qbe_realize declaration '{nm}'"
  let autoDef := Lean.mkPrivateName env (``certStagedCert ++ `aux ++ `autoFlat ++ `flat ++ `f0)
  if !env.contains autoDef then
    throwError "expected auto-materialized private TFlatFn '{autoDef}'"
  if !Lean.isNoncomputable env autoDef then
    throwError "expected auto-materialized TFlatFn '{autoDef}' to be noncomputable"
end
end RealizeMetaChecks

/-! ## 6. `std3` Audit -/

-- `Arm64/Native/Realize.lean`
#assert_std3 LeanQbe.T.Arm64.Native.pinnedSem
#assert_std3 LeanQbe.T.Arm64.Native.pinnedSem_arch
#assert_std3 LeanQbe.T.Arm64.Native.pinnedSem_mayReturn_iff
#assert_std3 LeanQbe.T.Arm64.Native.pinnedSem_returns_loaded
#assert_std3 LeanQbe.T.Arm64.Native.ImageOk.of_checkValid
#assert_std3 LeanQbe.T.Arm64.Native.ImageOk.of_checkValidNat
#assert_std3 LeanQbe.T.Arm64.Native.ImageOk.of_build
#assert_std3 LeanQbe.T.Arm64.Native.hostsImage_of_build
#assert_std3 LeanQbe.T.Arm64.Native.arm64_argsIn_nativeArgs
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.Arm64ConformingCall.argsIn_nativeArgs
#assert_std3 LeanQbe.T.Arm64.Native.spec_of_nativeFnSpec
#assert_std3 LeanQbe.T.Arm64.Native.spec_of_linkedCertScc
#assert_std3 LeanQbe.T.Arm64.Native.spec_of_linkedCert
#assert_std3 LeanQbe.T.Arm64.Native.realize
#assert_std3 LeanQbe.T.Arm64.Native.realizeLinked
-- `Arm64/AsmV2/{CodeImageBridge,NativeBridge}.lean`: literal pool and loaded-image conjunct
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.assembleArm64_poolSound
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.Arm64V2CodeLoaded.mono
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.Arm64V2CodeLoaded.text_size_eq
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2HostOfBuild_loaded
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2HostNativeSem
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2HostNativeSem_returns_to_arm64V2NativeSem
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2_returns_of_eventually
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2_hostSpec_of_fnSpec
-- Arch-free pieces the realization rests on
#assert_std3 LeanQbe.T.Native.fnSpec_native_of_linkedCert
#assert_std3 LeanQbe.T.Native.fnSpec_native_of_linkedCertScc
#assert_std3 LeanQbe.T.Native.Realization.consistent
#assert_std3 LeanQbe.T.Native.Realization.returns
#assert_std3 LeanQbe.T.Native.Realization.exists_returns
-- This file: the terms the hook would guard, and the end-to-end theorems
#assert_std3 certReal
#assert_std3 certRealScc
#assert_std3 scaleProc
#assert_std3 incProc
#assert_std3 scale_consistent
#assert_std3 inc_consistent
#assert_std3 scale_returns_6
#assert_std3 inc_returns_3
#assert_std3 both_entries_run
#assert_std3 scale_returns_6_scc
#assert_std3 returns_states_loaded_image
#assert_std3 retImage_ok
#assert_std3 pool_load_reads_image
#assert_std3 certStagedReal
#assert_std3 certStaged_abiClean
#assert_std3 certStaged_noLitAddr
#assert_std3 certStaged_consistent
#assert_std3 certReuseShardedReal
#assert_std3 certReuseSharded_abiClean
#assert_std3 certReuseSharded_noLitAddr
#assert_std3 certReuseSharded_consistent

end LeanQbeTest.T.Arm64NativeRealizeTest

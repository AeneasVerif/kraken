/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Exec.Core
import LeanQbe.T.Exec.Abi
import LeanQbe.T.Exec.InterpAdapter
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Exec.Core
meta import LeanQbe.T.Exec.Abi
meta import LeanQbe.T.Exec.InterpAdapter
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bignum
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.Native.LratBytes
meta import LeanQbe.T.Examples.Native.Curve25519Limbs
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module

/-!
# Verification & Parity Test Suite for `LeanQbe.T.Exec.{Core,Abi,InterpAdapter}`

Pure M6 private-import leaf test (`0` `public import`, `0` `*Hub`, `0` ISA/`FastInterp`/`Native`
backend imports):
1. `NativeAbi.ofBufArgs` & presets (`buf2Work`, `buf2Out`, `outBuf2`, `buf1`, `imms`) reduction +
   `nativeArenaDomBA` equivalence.
2. Minimal verified `QbeUnit` exercising `QbeCallSpec.{ofBuf1,ofBuf2Work,ofBuf2Out,ofOutBuf2}`,
   `arenaUnpack_{1_1,2_1,3_1}`, `arenaReadsOuts_prefix`, and `ExecCert.{ofRealization,ofInterp,
   post_of_run,consistent,exists_post,agree_of_func}` (`<= std3`).
3. `#assert_std3` checks across every `Exec.Core`, `Exec.Abi`, and local theorem/proc.
4. Runtime `InterpAdapter` parity, `probe`, `runBatch`, `runBothAndVerify`, `benchEngines`,
   `renderParityBenchTable`, and diagnostic error coverage on `Collatz`, `LratBytes`, and
   `Curve25519Limbs`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ExecCoreTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## 1. `NativeAbi.ofBufArgs` & `nativeArenaDomBA` Unit Checks -/

theorem buf2Work_eq_lratAbi (workLen : Nat) :
    NativeAbi.buf2Work workLen = lratAbi workLen := rfl

theorem outBuf2_eq_curve25519Abi (outBytes : Nat) :
    NativeAbi.outBuf2 outBytes = curve25519Abi outBytes := rfl

theorem imms_eq_collatzAbi (n fuel : UInt64) :
    NativeAbi.imms #[n, fuel] = collatzAbi n fuel := rfl

theorem buf2Out_eq (scrLen outLen : Nat) :
    NativeAbi.buf2Out scrLen outLen =
      NativeAbi.ofArgs
        #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
        #[scrLen] #[(0, outLen)] := rfl

theorem buf1_eq :
    NativeAbi.buf1 = NativeAbi.ofArgs #[.ptr 0, .len 0] #[] #[] := rfl

theorem mixed_ofBufArgs_eq :
    NativeAbi.ofBufArgs
        #[.val 7, .roPtrLen, .scratchPtr 32 (some 16), .roPtr, .scratchPtrLen 64 none, .val 9] =
      NativeAbi.ofArgs
        #[.imm 7, .ptr 0, .len 0, .scratchPtr 0, .ptr 1, .scratchPtr 1, .scratchLen 1, .imm 9]
        #[32, 64] #[(0, 16)] := rfl

example : nativeArenaDomBA (NativeAbi.buf2Work 512)
    #[ByteArray.mk #[1, 2], ByteArray.mk #[3, 4]] = true := rfl
example : nativeArenaDomBA (NativeAbi.buf2Work 512) #[ByteArray.mk #[1]] = false := rfl
example : nativeArenaDomBA NativeAbi.buf1 #[ByteArray.mk #[1, 2, 3]] = true := rfl
example : nativeArenaDomBA (NativeAbi.imms #[6, 8]) #[] = true := rfl

theorem domBA_equiv_sample :
    nativeArenaDom (NativeAbi.buf2Work 512) maxNativeArenaBytes
      (baInputs #[ByteArray.mk #[1, 2], ByteArray.mk #[3]]) = true :=
  nativeArenaDom_of_ba (by decide)

/-! ## 2. Unpack Combinators, `QbeCallSpec.of*`, & `ExecCert` Semantic Tests (`<= std3`) -/

theorem unpack1_sample {ins : NativeInputs}
    (h1 : 1 ≤ ins.size) (hs : (ins.toList.map List.length).sum + 16 ≤ maxNativeArenaBytes)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hi : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[16])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 inRest ps bs,
      inBufs = (p0, b0) :: inRest ∧ scrBufs = [(ps, bs)] ∧ b0.length ≤ maxNativeArenaBytes ∧
      (∃ _ : 0 < ins.size, b0 = ins[0]) ∧ bs = List.replicate 16 0 ∧
      (Eq (b0.At p0) ⋆ Eq ((List.replicate 16 0).At ps) ⋆ arenaMem inRest) m := by
  obtain ⟨p0, b0, inRest, ps, bs, rfl, rfl, h0, _, hi0, hbs, hm'⟩ :=
    arenaUnpack_1_1 h1 hs hi hscr hm
  exact ⟨p0, b0, inRest, ps, bs, rfl, rfl, h0, hi0, hbs, hm'⟩

theorem unpack3_sample {ins : NativeInputs}
    (h3 : 3 ≤ ins.size) (hs : (ins.toList.map List.length).sum + 32 ≤ maxNativeArenaBytes)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hi : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[32])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 p2 b2 inRest ps bs,
      inBufs = (p0, b0) :: (p1, b1) :: (p2, b2) :: inRest ∧ scrBufs = [(ps, bs)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      b2.length ≤ maxNativeArenaBytes ∧
      (∃ _ : 2 < ins.size, b0 = ins[0] ∧ b1 = ins[1] ∧ b2 = ins[2]) ∧
      bs = List.replicate 32 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆
        Eq ((List.replicate 32 0).At ps) ⋆ arenaMem inRest) m := by
  obtain ⟨p0, b0, p1, b1, p2, b2, inRest, ps, bs, rfl, rfl, h0, h1, h2, _, hi012, hbs, hm'⟩ :=
    arenaUnpack_3_1 h3 hs hi hscr hm
  exact ⟨p0, b0, p1, b1, p2, b2, inRest, ps, bs, rfl, rfl, h0, h1, h2, hi012, hbs, hm'⟩

theorem readsOuts_prefix_sample {m' : Mem 64} {ps : BitVec 64} {bs outBs tailBs : List UInt8}
    {R : Mem 64 → Prop} (htot : outBs.length + tailBs.length ≤ 2 ^ 64)
    (hm' : (Eq ((outBs ++ tailBs).At ps) ⋆ R) m') :
    ArenaReadsOuts m' [(ps, bs)] #[(0, outBs.length)] #[outBs] :=
  arenaReadsOuts_prefix htot hm'

private def toyRet42Fn : Fn where
  name := "toy_ret42"
  as := []
  rs := [i64]
  body := fun _ _ _ => .ret (.imm (BitVec.ofNat 64 42), ())

private def toyBuf1Fn : Fn where
  name := "toy_buf1"
  as := [i64, i64]
  rs := [i64]
  body := fun _ _ xs => .ret (.var xs.2.1, ())

private def toyBuf2WorkFn : Fn where
  name := "toy_buf2_work"
  as := [i64, i64, i64, i64, i64, i64]
  rs := [i64]
  body := fun _ _ xs => .ret (.var xs.2.1, ())

private def toyBuf2OutFn : Fn where
  name := "toy_buf2_out"
  as := [i64, i64, i64, i64, i64, i64]
  rs := [i64]
  body := fun _ _ xs => .ret (.var xs.2.2.2.1, ())

private def toyOutBuf2Fn : Fn where
  name := "toy_out_buf2"
  as := [i64, i64, i64, i64, i64]
  rs := [i64]
  body := fun _ _ xs => .ret (.var xs.2.2.1, ())

private def toyMod : Module where
  fns := [toyRet42Fn, toyBuf1Fn, toyBuf2WorkFn, toyBuf2OutFn, toyOutBuf2Fn]

private def toyEnv : Env := fun _ _ _ _ _ _ _ => False

private theorem toyMod_ok : ModuleOk toyEnv toyMod := by
  refine Module.moduleOk_of_checkAcyclic (by decide) ?_ ?_
  · intro fn hmem
    simp only [toyMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Fn.Wf, Func.Wf, toyRet42Fn, toyBuf1Fn, toyBuf2WorkFn, toyBuf2OutFn, toyOutBuf2Fn]
       t_wf_tac)
  · intro _ _ _ _ _ _ hc; exact False.elim hc

def toyExecUnit : QbeUnit where
  mod := toyMod
  env := toyEnv
  modOk := toyMod_ok

def toyRet42Post : NativePost := fun _ obs => obs = ⟨BitVec.ofNat 64 42, #[]⟩

theorem toyRet42_callSpec :
    QbeCallSpec toyExecUnit "toy_ret42" (NativeAbi.imms #[])
      (nativeArenaDom (NativeAbi.imms #[]) maxNativeArenaBytes) toyRet42Post := by
  refine ⟨toyRet42Fn.body, by dsimp [toyExecUnit, toyMod]; left, rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ _ m _
  rcases hscr with ⟨hscrLen, _⟩
  have hscr0 : scrBufs.length = 0 := by
    simpa [NativeAbi.imms, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] using hscrLen
  rcases scrBufs with _ | ⟨_, _⟩
  · refine ⟨#[], ArenaReadsOuts.empty, rfl⟩
  · simp at hscr0

def toyRet42Proc : NativeProc where
  unit := toyExecUnit
  fn := "toy_ret42"
  abi := NativeAbi.imms #[]
  dom := nativeArenaDom (NativeAbi.imms #[]) maxNativeArenaBytes
  post := toyRet42Post
  spec := toyRet42_callSpec

theorem toyBuf1_callSpec :
    QbeCallSpec toyExecUnit "toy_buf1" NativeAbi.buf1
      (nativeArenaDom NativeAbi.buf1 maxNativeArenaBytes)
      (fun ins obs => ∃ _ : 0 < ins.size, obs = ⟨BitVec.ofNat 64 ins[0].length, #[]⟩) := by
  refine QbeCallSpec.ofBuf1 (body := toyBuf1Fn.body)
    (by dsimp [toyExecUnit, toyMod]; right; left) (fun _ h => h) ?_
  intro ins _ hi _ _ _ _ _
  exact ⟨hi, rfl⟩

def toyBuf1Proc : NativeProc where
  unit := toyExecUnit
  fn := "toy_buf1"
  abi := NativeAbi.buf1
  dom := nativeArenaDom NativeAbi.buf1 maxNativeArenaBytes
  post := fun ins obs => ∃ _ : 0 < ins.size, obs = ⟨BitVec.ofNat 64 ins[0].length, #[]⟩
  spec := toyBuf1_callSpec

theorem toyBuf2Work_callSpec :
    QbeCallSpec toyExecUnit "toy_buf2_work" (NativeAbi.buf2Work 16)
      (nativeArenaDom (NativeAbi.buf2Work 16) maxNativeArenaBytes)
      (fun ins obs => ∃ _ : 1 < ins.size, obs = ⟨BitVec.ofNat 64 ins[0].length, #[]⟩) := by
  refine QbeCallSpec.ofBuf2Work (body := toyBuf2WorkFn.body)
    (by dsimp [toyExecUnit, toyMod]; right; right; left) (fun _ h => h) ?_
  intro ins _ hi _ _ _ _ _ _ _ _ _
  exact ⟨hi, rfl⟩

def toyBuf2WorkProc : NativeProc where
  unit := toyExecUnit
  fn := "toy_buf2_work"
  abi := NativeAbi.buf2Work 16
  dom := nativeArenaDom (NativeAbi.buf2Work 16) maxNativeArenaBytes
  post := fun ins obs => ∃ _ : 1 < ins.size, obs = ⟨BitVec.ofNat 64 ins[0].length, #[]⟩
  spec := toyBuf2Work_callSpec

theorem toyBuf2Out_callSpec :
    QbeCallSpec toyExecUnit "toy_buf2_out" (NativeAbi.buf2Out 8 4)
      (nativeArenaDom (NativeAbi.buf2Out 8 4) maxNativeArenaBytes)
      (fun ins obs => ∃ _ : 1 < ins.size,
        obs = ⟨BitVec.ofNat 64 ins[1].length, #[List.replicate 4 0]⟩) := by
  refine QbeCallSpec.ofBuf2Out (body := toyBuf2OutFn.body) (by decide : 4 ≤ 8)
    (by dsimp [toyExecUnit, toyMod]; right; right; right; left) (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m _ _ _ hm
  have hrep : (List.replicate 8 (0 : UInt8)).At ps =
      ((List.replicate 4 (0 : UInt8) ++ List.replicate 4 (0 : UInt8)).At ps) := by
    have h8 : List.replicate 8 (0 : UInt8) =
        List.replicate 4 (0 : UInt8) ++ List.replicate 4 (0 : UInt8) := by decide
    rw [h8]
  have hmSplit : (Eq ((List.replicate 4 0).At ps) ⋆
      (Eq ((List.replicate 4 0).At (ps + BitVec.ofNat 64 4)) ⋆
        Eq (ins[0].At p0) ⋆ Eq (ins[1].At p1) ⋆ R)) m := by
    rw [hrep, eq_append_At ps (List.replicate 4 0) (List.replicate 4 0) (by decide)] at hm
    exact sep_ac hm
  exact ⟨List.replicate 4 0,
    Eq ((List.replicate 4 0).At (ps + BitVec.ofNat 64 4)) ⋆
      Eq (ins[0].At p0) ⋆ Eq (ins[1].At p1) ⋆ R,
    by simp, hmSplit, ⟨hi, rfl⟩⟩

def toyBuf2OutProc : NativeProc where
  unit := toyExecUnit
  fn := "toy_buf2_out"
  abi := NativeAbi.buf2Out 8 4
  dom := nativeArenaDom (NativeAbi.buf2Out 8 4) maxNativeArenaBytes
  post := fun ins obs => ∃ _ : 1 < ins.size,
    obs = ⟨BitVec.ofNat 64 ins[1].length, #[List.replicate 4 0]⟩
  spec := toyBuf2Out_callSpec

theorem toyOutBuf2_callSpec :
    QbeCallSpec toyExecUnit "toy_out_buf2" (NativeAbi.outBuf2 8 4)
      (nativeArenaDom (NativeAbi.outBuf2 8 4) maxNativeArenaBytes)
      (fun ins obs => ∃ _ : 1 < ins.size,
        obs = ⟨BitVec.ofNat 64 ins[0].length, #[List.replicate 4 0]⟩) := by
  refine QbeCallSpec.ofOutBuf2 (body := toyOutBuf2Fn.body) (by decide : 4 ≤ 8)
    (by dsimp [toyExecUnit, toyMod]; right; right; right; right; left) (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m _ _ _ hm
  have hrep : List.replicate 8 (0 : UInt8) =
      List.replicate 4 (0 : UInt8) ++ List.replicate 4 (0 : UInt8) := by decide
  have hmSplit : (Eq ((List.replicate 4 0).At ps) ⋆
      (Eq ((List.replicate 4 0).At (ps + BitVec.ofNat 64 4)) ⋆
        Eq (ins[0].At p0) ⋆ Eq (ins[1].At p1) ⋆ R)) m := by
    rw [hrep, eq_append_At ps (List.replicate 4 0) (List.replicate 4 0) (by decide)] at hm
    exact sep_ac hm
  exact ⟨List.replicate 4 0,
    Eq ((List.replicate 4 0).At (ps + BitVec.ofNat 64 4)) ⋆
      Eq (ins[0].At p0) ⋆ Eq (ins[1].At p1) ⋆ R,
    by simp, hmSplit, ⟨hi, rfl⟩⟩

def toyOutBuf2Proc : NativeProc where
  unit := toyExecUnit
  fn := "toy_out_buf2"
  abi := NativeAbi.outBuf2 8 4
  dom := nativeArenaDom (NativeAbi.outBuf2 8 4) maxNativeArenaBytes
  post := fun ins obs => ∃ _ : 1 < ins.size,
    obs = ⟨BitVec.ofNat 64 ins[0].length, #[List.replicate 4 0]⟩
  spec := toyOutBuf2_callSpec

private theorem toyRet42_callSpec_eval {abi : NativeAbi} {dom : NativeDom} {Q : NativePost}
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m : Mem 64}
    (hspec : QbeCallSpec toyExecUnit "toy_ret42" abi dom Q) (hdom : dom ins = true)
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs abi.scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ outs, ArenaReadsOuts m scrBufs abi.outs outs ∧ Q ins ⟨BitVec.ofNat 64 42, outs⟩ := by
  obtain ⟨body, hmem, _, _, hwp⟩ := hspec
  have ht := hwp ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  simp only [toyExecUnit, toyMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · have has : nativeSig abi.args.toList = [] := congrArg Fn.as h
    rcases abi with ⟨⟨argsList⟩, scr, outs⟩
    dsimp [nativeSig] at has
    cases argsList with
    | nil =>
      cases h
      dsimp only [toyRet42Fn, Func.wp, wp] at ht
      exact ht
    | cons _ _ => simp at has
  all_goals exact False.elim (by
    have hname := congrArg Fn.name h
    simp [toyBuf1Fn, toyBuf2WorkFn, toyBuf2OutFn, toyOutBuf2Fn] at hname)

/-- Pure reference semantics for `toyExecUnit`'s zero-arg `toy_ret42` entry, demonstrating
`ExecCert.ofRealization` and `ExecCert.agree_of_func` with zero extra axioms. -/
private def toyRet42Exec (_ : CodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs)
    (obs : NativeObs) : Prop :=
  entry = "toy_ret42" ∧
    ∃ inBufs scrBufs m,
      ArenaMatchesInputs inBufs ins ∧ ArenaMatchesScratch scrBufs abi.scratch ∧
      ArenaNoWrap inBufs ∧ ArenaNoWrap scrBufs ∧ (arenaMem inBufs ⋆ arenaMem scrBufs) m ∧
      obs.rc = BitVec.ofNat 64 42 ∧ ArenaReadsOuts m scrBufs abi.outs obs.outs

private def toySem : NativeSem where
  arch := .x86_64
  mayReturn := toyRet42Exec
  wp := fun _ entry abi dom Q => entry = "toy_ret42" ∧ QbeCallSpec toyExecUnit entry abi dom Q
  wp_mono := fun himpl ⟨hent, hspec⟩ => ⟨hent, hspec.mono himpl⟩
  wp_sound := by
    intro _ entry abi dom Q ins obs ⟨hent, hspec⟩ hdom
      ⟨_, inBufs, scrBufs, m, hin, hscr, hnwi, hnws, hm, hrc, hro⟩
    subst hent
    obtain ⟨outs', hro', hQ⟩ := toyRet42_callSpec_eval hspec hdom hin hscr hnwi hnws hm
    have houts : outs' = obs.outs := ArenaReadsOuts.unique hro' hro
    rcases obs with ⟨rc, outs⟩
    dsimp only at hrc houts
    subst hrc; subst houts
    exact hQ
  wp_total := by
    intro _ entry abi dom Q ins ⟨hent, hspec⟩ hdom
    subst hent
    obtain ⟨inBufs, scrBufs, m, hin, hscr, hnwi, hnws, hm⟩ :=
      exists_arena_of_nativeArenaDom (Nat.le_refl _) (hspec.arenaDom_of_dom hdom)
    obtain ⟨outs, hro, _⟩ := toyRet42_callSpec_eval hspec hdom hin hscr hnwi hnws hm
    exact ⟨⟨BitVec.ofNat 64 42, outs⟩, rfl, inBufs, scrBufs, m,
      hin, hscr, hnwi, hnws, hm, rfl, hro⟩

def toyReal : Realization toySem toyExecUnit where
  image := { arch := .x86_64, text := ByteArray.mk #[0], entries := [("toy_ret42", 0)] }
  exports := ["toy_ret42"]
  lift := fun {fn} _ _ _ hmem hspec => by
    have hent : fn = "toy_ret42" := by simp at hmem; exact hmem
    subst hent
    exact ⟨⟨rfl, ⟨0, rfl, by decide⟩, hspec.scratchWellFormed⟩,
      fun _ hd => hspec.abi_wellFormed_of_dom hd, ⟨rfl, hspec⟩⟩

def toyCertR : ExecCert toyExecUnit := ExecCert.ofRealization toyReal
def toyCertI : ExecCert toyExecUnit := ExecCert.ofInterp (InterpRealization.ofUnit toyExecUnit rfl)

theorem toy_post_of_run {ins : NativeInputs} {obs : NativeObs}
    (hdom : toyRet42Proc.dom ins = true)
    (hrun : toyCertR.mayReturn "toy_ret42" toyRet42Proc.abi ins obs) :
    toyRet42Proc.post ins obs :=
  toyCertR.post_of_run rfl
    (by simp [toyCertR, ExecCert.ofRealization, toyReal, toyRet42Proc]) hdom hrun

theorem toy_consistent {ins : NativeInputs} (hdom : toyRet42Proc.dom ins = true) :
    ¬ QbeCallSpec toyExecUnit "toy_ret42" toyRet42Proc.abi toyRet42Proc.dom (fun _ _ => False) :=
  toyCertR.consistent rfl
    (by simp [toyCertR, ExecCert.ofRealization, toyReal, toyRet42Proc]) hdom

theorem toy_exists_post {ins : NativeInputs} (hdom : toyRet42Proc.dom ins = true) :
    ∃ obs, toyCertI.mayReturn "toy_ret42" toyRet42Proc.abi ins obs ∧
      toyRet42Proc.Returns ins obs ∧ toyRet42Proc.post ins obs :=
  toyCertI.exists_post rfl
    (by simp [toyCertI, ExecCert.ofInterp, toyExecUnit, toyMod, toyRet42Proc, toyRet42Fn]) hdom

theorem toy_agree_of_func {ins : NativeInputs} {obs₁ obs₂ : NativeObs}
    (hdom : toyRet42Proc.dom ins = true)
    (h₁ : toyCertR.mayReturn "toy_ret42" toyRet42Proc.abi ins obs₁)
    (h₂ : toyCertI.mayReturn "toy_ret42" toyRet42Proc.abi ins obs₂) :
    obs₁ = obs₂ :=
  ExecCert.agree_of_func toyCertR toyCertI rfl
    (by decide)
    (by simp [toyCertI, ExecCert.ofInterp, toyExecUnit, toyMod, toyRet42Proc, toyRet42Fn])
    (fun _ => ⟨BitVec.ofNat 64 42, #[]⟩)
    (fun _ _ _ h => h) hdom h₁ h₂

def collatzInterpReal : InterpRealization collatzUnit :=
  InterpRealization.ofUnit collatzUnit rfl

def collatzExecCert : ExecCert collatzUnit :=
  ExecCert.ofInterp collatzInterpReal

theorem collatz_exec_post_6_8 {obs : NativeObs}
    (hrun : collatzExecCert.mayReturn "collatz_check" (collatzAbi 6 8) #[] obs) :
    (collatzProc 6 8).post #[] obs :=
  collatzExecCert.post_of_run rfl
    (by decide)
    (collatzDom_empty 6 8) hrun

/-! ## 3. Strict `std3` Audits (`<= std3`, 0 `unsafe`, 0 extra axioms) -/

#assert_std3 ExecCert
#assert_std3 ExecCert.ofRealization
#assert_std3 QbeCallSpec.monoDom
#assert_std3 ExecCert.post_of_run
#assert_std3 ExecCert.consistent
#assert_std3 ExecCert.exists_post
#assert_std3 ExecCert.agree_of_func
#assert_std3 ExecCert.ofInterp
#assert_std3 ExecCert.ofInterp_mayReturn_of_ok
#assert_std3 ExecCert.ofInterp_mayReturn_iff_of_fits

#assert_std3 BufArg
#assert_std3 NativeAbi.ofBufArgs
#assert_std3 NativeAbi.buf2Work
#assert_std3 NativeAbi.buf2Out
#assert_std3 NativeAbi.outBuf2
#assert_std3 NativeAbi.buf1
#assert_std3 NativeAbi.imms
#assert_std3 baInputs
#assert_std3 nativeArenaDomBA
#assert_std3 nativeArenaDom_baInputs
#assert_std3 nativeArenaDom_of_ba
#assert_std3 nativeArenaDom_sum_scratch
#assert_std3 arenaUnpack_1_1
#assert_std3 arenaUnpack_2_1
#assert_std3 arenaUnpack_3_1
#assert_std3 arenaReadsOuts_at
#assert_std3 arenaReadsOuts_prefix
#assert_std3 QbeCallSpec.ofBuf1
#assert_std3 QbeCallSpec.ofBuf2Work
#assert_std3 QbeCallSpec.ofBuf2Out
#assert_std3 QbeCallSpec.ofOutBuf2

#assert_std3 buf2Work_eq_lratAbi
#assert_std3 outBuf2_eq_curve25519Abi
#assert_std3 imms_eq_collatzAbi
#assert_std3 buf2Out_eq
#assert_std3 buf1_eq
#assert_std3 mixed_ofBufArgs_eq
#assert_std3 domBA_equiv_sample
#assert_std3 unpack1_sample
#assert_std3 unpack3_sample
#assert_std3 readsOuts_prefix_sample
#assert_std3 toyRet42Proc
#assert_std3 toyBuf1Proc
#assert_std3 toyBuf2WorkProc
#assert_std3 toyBuf2OutProc
#assert_std3 toyOutBuf2Proc
#assert_std3 toyCertR
#assert_std3 toyCertI
#assert_std3 toy_post_of_run
#assert_std3 toy_consistent
#assert_std3 toy_exists_post
#assert_std3 toy_agree_of_func
#assert_std3 collatzInterpReal
#assert_std3 collatzExecCert
#assert_std3 collatz_exec_post_6_8

/-! ## 4. Runtime `InterpAdapter` Parity, Probes, Batch, Bench & Negative Tests -/

private def expectOk {α : Type} (label : String) : Except ExecError α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{label}: unexpected error {reprStr e}")

private def expectErr {α : Type} (label : String) (okPred : ExecError → Bool) :
    Except ExecError α → IO Unit
  | .ok _ => throw (IO.userError s!"{label}: expected error, got .ok")
  | .error e =>
    if !okPred e then
      throw (IO.userError s!"{label}: unexpected error variant {reprStr e}")
    else pure ()

private def expectEq {α : Type} [BEq α] [Repr α] (label : String) (got want : α) : IO Unit := do
  if got != want then
    throw (IO.userError s!"{label}: expected {reprStr want}, got {reprStr got}")

private def mkBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def strContains (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def runToyRuntimeTests : IO Unit := do
  let pLoad ← expectOk "toy loadInterpProgram" =<< loadInterpProgram toyExecUnit
  let pIR := (InterpRealization.ofUnit toyExecUnit rfl).toCompiledProgram (initNs := 1)
  let b0 := mkBA [10, 20, 30]
  let b1 := mkBA [40, 50, 60, 70, 80]
  let z4 := ByteArray.mk (Array.replicate 4 0)
  let cases : Array ExecCase := #[
    { label := "toy_ret42", fn := toyRet42Proc.fn, abi := toyRet42Proc.abi, inputs := #[],
      expectedRc? := some 42, expectedOutputs? := some #[] },
    { label := "toy_buf1", fn := toyBuf1Proc.fn, abi := toyBuf1Proc.abi, inputs := #[b0],
      expectedRc? := some 3, expectedOutputs? := some #[] },
    { label := "toy_buf2_work", fn := toyBuf2WorkProc.fn, abi := toyBuf2WorkProc.abi,
      inputs := #[b0, b1], expectedRc? := some 3, expectedOutputs? := some #[] },
    { label := "toy_buf2_out", fn := toyBuf2OutProc.fn, abi := toyBuf2OutProc.abi,
      inputs := #[b0, b1], expectedRc? := some 5, expectedOutputs? := some #[z4] },
    { label := "toy_out_buf2", fn := toyOutBuf2Proc.fn, abi := toyOutBuf2Proc.abi,
      inputs := #[b0, b1], expectedRc? := some 3, expectedOutputs? := some #[z4] }
  ]
  let rows ← match ← runBothAndVerify pLoad pIR cases with
    | .ok rs => pure rs
    | .error msg => throw (IO.userError s!"toy parity failed: {msg}")
  expectEq "toy parity row count" rows.size 5

private def runCollatzRuntimeTests : IO Unit := do
  let pLoad ← expectOk "collatz loadInterpProgram" =<< loadInterpProgram collatzUnit
  let pIR ← expectOk "collatz loadInterpRealization" =<<
    loadInterpRealization collatzInterpReal
  expectEq "collatz engine" pLoad.engine ExecEngine.interpVM
  if !pLoad.exports.contains "collatz_check" then
    throw (IO.userError "collatz missing export collatz_check")
  let cases : Array ExecCase := #[
    { label := "collatz(6,8)", fn := "collatz_check", abi := collatzAbi 6 8, inputs := #[],
      expectedRc? := some 1, expectedOutputs? := some #[] },
    { label := "collatz(27,111)", fn := "collatz_check", abi := collatzAbi 27 111, inputs := #[],
      expectedRc? := some 1, expectedOutputs? := some #[] },
    { label := "collatz(27,110)", fn := "collatz_check", abi := NativeAbi.imms #[27, 110],
      inputs := #[], expectedRc? := some 0, expectedOutputs? := some #[] }
  ]
  let rows ← match ← runBothAndVerify pLoad pIR cases with
    | .ok rs => pure rs
    | .error msg => throw (IO.userError s!"collatz parity failed: {msg}")
  expectEq "collatz row count" rows.size 3

private def runLratRuntimeTests : IO Unit := do
  let pLoad ← expectOk "lrat loadInterpProgram" =<< loadInterpProgram lratUnit
  let pIR := (InterpRealization.ofUnit lratUnit rfl).toCompiledProgram
  let dimacs := mkBA nvDimacsBytes
  let accept := mkBA nvLratAcceptBytes
  let reject := mkBA nvLratRejectBytes
  let ratDimacs := mkBA nvRatDimacsBytes
  let ratAccept := mkBA nvRatAcceptBytes
  let cases : Array ExecCase := #[
    { label := "lrat_accept", fn := (lratProc 512).fn, abi := lratAbi 512,
      inputs := #[dimacs, accept], expectedRc? := some 1, expectedOutputs? := some #[] },
    { label := "lrat_reject", fn := (lratProc 512).fn, abi := NativeAbi.buf2Work 512,
      inputs := #[dimacs, reject], expectedRc? := some 0, expectedOutputs? := some #[] },
    { label := "rat_accept", fn := (lratProc 1024).fn, abi := lratAbi 1024,
      inputs := #[ratDimacs, ratAccept], expectedRc? := some 1, expectedOutputs? := some #[] }
  ]
  let rows ← match ← runBothAndVerify pLoad pIR cases with
    | .ok rs => pure rs
    | .error msg => throw (IO.userError s!"lrat parity failed: {msg}")
  expectEq "lrat row count" rows.size 3
  let batchOut ← expectOk "lrat runBatch" =<<
    pLoad.runBatch (lratProc 512) #[#[dimacs, accept], #[dimacs, reject]] 2
  expectEq "lrat batch size" batchOut.size 2
  expectEq "lrat batch[0] rc" batchOut[0]!.rc 1
  expectEq "lrat batch[1] rc" batchOut[1]!.rc 0

private def runCurve25519RuntimeTests : IO Unit := do
  let pLoad ← expectOk "curve25519 loadInterpProgram" =<< loadInterpProgram curve25519Unit
  let pIR := (InterpRealization.ofUnit curve25519Unit rfl).toCompiledProgram
  let aVal := p25519 - 1
  let bVal := p25519 - 2
  let aBA := (SizedBytes.ofNat 32 aVal).toByteArray
  let bBA := (SizedBytes.ofNat 32 bVal).toByteArray
  let wantMul := (SizedBytes.ofNat 64 (aVal * bVal)).toByteArray
  let wantAdd := (SizedBytes.ofNat 32 ((aVal + bVal) % p25519)).toByteArray
  let wantSub := (SizedBytes.ofNat 32 ((aVal + p25519 - (bVal % p25519)) % p25519)).toByteArray
  let cases : Array ExecCase := #[
    { label := "mul4x4", fn := mul4x4Proc.fn, abi := mul4x4Proc.abi, inputs := #[aBA, bBA],
      expectedRc? := some 1, expectedOutputs? := some #[wantMul] },
    { label := "addMod25519", fn := addMod25519Proc.fn, abi := addMod25519Proc.abi,
      inputs := #[aBA, bBA], expectedRc? := some 1, expectedOutputs? := some #[wantAdd] },
    { label := "subMod25519", fn := subMod25519Proc.fn, abi := NativeAbi.outBuf2 32,
      inputs := #[aBA, bBA], expectedRc? := some 1, expectedOutputs? := some #[wantSub] }
  ]
  let rows ← match ← benchEngines pLoad pIR cases 2 2 2 with
    | .ok rs => pure rs
    | .error msg => throw (IO.userError s!"curve25519 parity/bench failed: {msg}")
  expectEq "curve25519 row count" rows.size 3
  let table := renderParityBenchTable "Curve25519Limbs Parity (InterpAdapter)" rows
  if !strContains table "Geomean" || !strContains table "OK" then
    throw (IO.userError s!"unexpected bench table:\n{table}")
  let probeOut ← expectOk "curve25519 probe" =<<
    pLoad.probe addMod25519Proc #[aBA, bBA] #[(0, 0, 16), (0, 16, 16)]
  expectEq "probe slice count" probeOut.outputs.size 2
  expectEq "probe concat" (probeOut.outputs[0]! ++ probeOut.outputs[1]!).data wantAdd.data
  expectEq "probe le decode"
    (littleEndian (probeOut.outputs[0]! ++ probeOut.outputs[1]!).data.toList)
    ((aVal + bVal) % p25519)

private def runErrorPathTests : IO Unit := do
  let pCol ← expectOk "err collatz load" =<< loadInterpProgram collatzUnit
  expectErr "unknownEntry" (fun | .unknownEntry "no_such_fn" => true | _ => false) =<<
    pCol.runRaw "no_such_fn" (collatzAbi 6 8) #[] none
  expectErr "signature mismatch badAbi" (fun | .badAbi _ => true | _ => false) =<<
    pCol.runRaw "collatz_check" (lratAbi 512) #[ByteArray.empty, ByteArray.empty] none
  let pLrat ← expectOk "err lrat load" =<< loadInterpProgram lratUnit
  expectErr "arity badAbi" (fun | .badAbi _ => true | _ => false) =<<
    pLrat.run (lratProc 512) #[ByteArray.empty]
  let pC ← expectOk "err curve load" =<< loadInterpProgram curve25519Unit
  let z32 := (SizedBytes.ofNat 32 1).toByteArray
  expectErr "badProbe idx" (fun | .badProbe 1 0 4 0 => true | _ => false) =<<
    pC.probe addMod25519Proc #[z32, z32] #[(1, 0, 4)]
  expectErr "badProbe bounds" (fun | .badProbe 0 24 16 32 => true | _ => false) =<<
    pC.probe addMod25519Proc #[z32, z32] #[(0, 24, 16)]
  let pTinyFuel ← expectOk "tiny fuel load" =<< loadInterpProgram collatzUnit (fuel := 1)
  expectErr "outOfFuel" (fun | .outOfFuel 1 => true | _ => false) =<<
    pTinyFuel.run (collatzProc 27 111) #[]
  let mismatchRes ← runBothAndVerify pCol pCol #[{
    label := "bad_expect", fn := "collatz_check", abi := collatzAbi 6 8, inputs := #[],
    expectedRc? := some 99
  }]
  match mismatchRes with
  | .ok _ => throw (IO.userError "expected runBothAndVerify mismatch error")
  | .error _ => pure ()

#eval show IO Unit from do
  runToyRuntimeTests
  runCollatzRuntimeTests
  runLratRuntimeTests
  runCurve25519RuntimeTests
  runErrorPathTests

end LeanQbeTest.T.ExecCoreTest

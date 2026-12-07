/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.DetBridgeLemmas
import LeanQbe.T.Examples.FastInterp.SolverInstances
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Notation
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.DetBridgeLemmas
meta import LeanQbe.T.Examples.FastInterp.SolverInstances
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Notation

/-!
# Fuel-Free Base-0 `FastInterp` Entry & Solver Bridge Test Suite (`FastInterpEntryTest`)

Exercises and audits all `PR-FI6` deliverables (`<= std3` axioms, zero `Nat`-fuel execution,
direct `base = 0` layout, runtime compilation `hc : FastInterp.compile M = .ok P`):
1. Live `Verified6.ofSpec` + `runFastInterpRc` / `runFastInterpWith` on `lratBytesModule`
   (`accept = 1`, `reject = 0`).
2. Live `Verified6.ofSpec` + `runFastInterpRc` / `runFastInterpWith` on `ariscaFiMod`
   (`2×2` unsigned multiplier -> `rc = 20`).
3. Live `Verified6.ofSpec` + `runFastInterpRc` on `519`-fn `bvFiModOf (kbPlanLinkedMod
   kissatUnsatPkg)` (`BCONST false` -> `rc = 20`, runtime-compiled in `#guard`).
4. Live `Verified6.ofSpec` + `runFastInterpRc` / `runFastInterp` / `runFastInterp_eq_expected` on
   verified `collatzMod` (`collatz(6, 8) = 1`, `collatz(27, 200) = 1`, `collatz(27, 50) = 0`) and
   a functional memory-writing mock module.
5. Single-line `#print axioms` audit (`<= std3`) on EVERY exported theorem in `FastInterp.Entry`,
   `FastInterp.DetBridgeLemmas`, and `Examples.FastInterp.SolverInstances`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpEntryTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Native.Collatz

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

/-! ## 1. Live `Verified6` Execution: `lratBytesModule` -/

#guard
  match hc : FastInterp.compile lratBytesModule with
  | .error _ => false
  | .ok _ =>
    let V := lratBytes_verified6 hc
    let cnf := toBA nvDimacsBytes
    let prfOk := toBA nvLratAcceptBytes
    let prfBad := toBA nvLratRejectBytes
    if hOk : cnf.size + prfOk.size + 512 < USize.size then
      if hBad : cnf.size + prfBad.size + 512 < USize.size then
        let rcOk := runFastInterpRc V cnf prfOk 512 trivial hOk
        let rcBad := runFastInterpRc V cnf prfBad 512 trivial hBad
        let withOk := runFastInterpWith V cnf prfOk 512 trivial hOk
          fun rc mem' => rc == 1 && mem'.size == cnf.size + prfOk.size + 512
        rcOk == 1 && rcBad == 0 && withOk
      else false
    else false

/-! ## 2. Live `Verified6` Execution: `ariscaFiMod` (`2×2` Multiplier -> `rc = 20`) -/

private def mul2AigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

private def mul2ArtBytes : List UInt8 :=
  ([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
   , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
   , 0, 1, 2, 3, 8, 18, 22, 20
   , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
   , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
   , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE

#guard
  match hc : FastInterp.compile ariscaFiMod with
  | .error _ => false
  | .ok _ =>
    let V := ariscaFi_verified6 hc
    let bs1 := ariscaFiInput1 (toBA mul2AigBytes)
    let bs2 := toBA mul2ArtBytes
    if hFit : bs1.size + bs2.size + 16384 < USize.size then
      let rc := runFastInterpRc V bs1 bs2 16384 trivial hFit
      let chk := runFastInterpWith V bs1 bs2 16384 trivial hFit
        fun r mem' => r == 20 && mem'.size == bs1.size + bs2.size + 16384
      rc == 20 && chk
    else false

/-! ## 3. Live `Verified6` Execution: `519`-Fn `bvFi` (`BCONST false` -> `rc = 20`) -/

private def trivUnsatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

#guard
  match hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) with
  | .error _ => false
  | .ok _ =>
    let V := bvFi_verified6 hc
    let bs1 := bvFiInput1 16 (toBA trivUnsatProgBytes)
    if hFit : bs1.size + ByteArray.empty.size + 4096 < USize.size then
      runFastInterpRc V bs1 ByteArray.empty 4096 trivial hFit == 20
    else false

/-! ## 4. Live `Verified6.ofSpec` on Verified Collatz Wrapper & Functional Mock Module -/

private def collatzFiFn : Fn :=
  tqbe $collatz_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %r =l call $collatz_check(%len1, %len2)
    ret %r
  }

private def collatzFiExtern : Extern :=
  ⟨"collatz_check", [i64, i64], [i64]⟩

private def collatzFiMod : Module :=
  linkEntry collatzMod collatzFiFn collatzFiExtern

private def collatzFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (_, len1, _, len2, _, _, ()) m Q _ =>
    ∀ rc : BitVec 64, (rc = 1#64 → collatzReachesOne len2.toNat len1.toNat) → Q (rc, ()) m

private def collatzFiEnv : Env :=
  linkEntryEnv collatzMod collatzEnv collatzFiFn collatzFiExtern collatzFiSpec

private theorem collatzFi_wf : collatzFiFn.Wf := by t_wf_reify

private theorem collatzFi_callsOk : collatzFiFn.callsOk [collatzFiExtern.sig] [] := by
  dsimp only [Fn.callsOk, collatzFiFn, Expr.callsOk, Tup.units]
  simp [collatzFiExtern, Extern.sig]

private theorem collatzFi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      collatzEnv "collatz_check" [i64, i64] [i64] xs m Q X →
      Γ "collatz_check" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, collatzFiSpec xs m Q X → Func.wp Γ collatzFiFn.body xs m Q X := by
  rintro ⟨_, len1, _, len2, _, _, ⟨⟩⟩ m Q X hQ
  unfold Func.wp collatzFiFn
  c0_hstraight
  refine ⟨fun rs m' =>
      m' = m ∧ (rs.1 = 1#64 → collatzReachesOne len2.toNat len1.toNat),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · change Γ "collatz_check" [i64, i64] [i64] (len1, len2, ()) m _ X
    exact hExt (len1, len2, ()) m _ X (fun rc h => ⟨rfl, h⟩)
  · rintro ⟨rc, ⟨⟩⟩ m' ⟨rfl, h⟩
    c0_hstraight
    exact hQ rc h

private theorem collatzFiMod_ok : ModuleOk collatzFiEnv collatzFiMod := by
  refine moduleOk_linkEntry collatzMod_ok rfl
    (by simp [collatzFiFn, collatzMod, collatzCheckFn, Module.names])
    (by simp [collatzMod, collatzCheckFn, collatzFiExtern, Module.sigs, Fn.sig, Extern.sig])
    collatzFi_wf collatzFi_callsOk ?_
  refine collatzFi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext collatzFiFn collatzFiExtern collatzFiSpec _ xs m Q X hsp

private theorem collatzFi_spec6At :
    Spec6At collatzFiEnv collatzFiMod collatzFiFn (fun _ _ _ => True)
      (fun bs1 bs2 _ rc _ => rc = 1#64 → collatzReachesOne bs2.length bs1.length) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmem : collatzFiFn ∈ collatzFiMod.fns :=
    entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern
  refine collatzFiMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem),
      linkEntryEnv_entry (fun rc h => ?_)⟩
  have hl1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change rc = 1#64 → collatzReachesOne (BitVec.ofNat 64 bs2.length).toNat
    (BitVec.ofNat 64 bs1.length).toNat at h
  rwa [hl1, hl2] at h

#guard
  match hc : FastInterp.compile collatzFiMod with
  | .error _ => false
  | .ok _ =>
    let V := Verified6.ofSpec collatzFiMod_ok rfl
      (entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern) collatzFi_spec6At hc
    let z6 := toBA (List.replicate 6 0)
    let z8 := toBA (List.replicate 8 0)
    let z27 := toBA (List.replicate 27 0)
    let z200 := toBA (List.replicate 200 0)
    let z50 := toBA (List.replicate 50 0)
    if h1 : z6.size + z8.size + 0 < USize.size then
      if h2 : z27.size + z200.size + 0 < USize.size then
        if h3 : z27.size + z50.size + 0 < USize.size then
          runFastInterpRc V z6 z8 0 trivial h1 == 1 &&
          runFastInterpRc V z27 z200 0 trivial h2 == 1 &&
          runFastInterpRc V z27 z50 0 trivial h3 == 0
        else false
      else false
    else false

private def mockTagFn : Fn :=
  tqbe $mock_tag(%p1:l, %l1:l, %p2:l, %l2:l, %po:l, %n:l) -> l {
    store l 171, %po
    %s:l = add %l1, %l2
    ret %s
  }

private def mockTagMod : Module :=
  ⟨[mockTagFn], [], []⟩

private def mockTagExpected (bs1 bs2 : List UInt8) (n : Nat) : BitVec 64 × List UInt8 :=
  (BitVec.ofNat 64 (bs1.length + bs2.length), 171 :: List.replicate (n - 1) 0)

private def mockTagSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (_, len1, _, len2, po, _, ()) m Q _ =>
    ∃ (bs1 bs2 : List UInt8) (nout : Nat),
      len1 = BitVec.ofNat 64 bs1.length ∧
      len2 = BitVec.ofNat 64 bs2.length ∧
      po = BitVec.ofNat 64 (bs1.length + bs2.length) ∧
      8 ≤ nout ∧ bs1.length + bs2.length + nout < 2 ^ 64 ∧
      m = (bs1 ++ bs2 ++ List.replicate nout 0).At 0#64 ∧
      let exp := mockTagExpected bs1 bs2 nout
      ∀ m', m'.loadBytes po nout = some exp.2 → Q (exp.1, ()) m'

private def mockTagEnv : Env
  | "mock_tag", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      mockTagSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem mockTag_wf : mockTagFn.Wf := by t_wf_reify
private theorem mockTagMod_acyclic : mockTagMod.checkAcyclic = true := by t_kernel_rfl

private theorem mockTag_store_lemma (bs1 bs2 : List UInt8) (nout : Nat)
    (hn : 8 ≤ nout) (hfit : bs1.length + bs2.length + nout < 2 ^ 64) :
    let po := BitVec.ofNat 64 (bs1.length + bs2.length)
    let m := (bs1 ++ bs2 ++ List.replicate nout 0).At 0#64
    (∃ i, Mem.loadInt m po 8 = some i) ∧
    (Mem.storeInt m po 8 171).loadBytes po nout = some (171 :: List.replicate (nout - 1) 0) := by
  intro po m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsplit : bs1 ++ bs2 ++ List.replicate (k + 8) (0 : UInt8) =
      (bs1 ++ bs2) ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate k 0) := rfl
  have hp2 : po = 0#64 + BitVec.ofNat 64 (bs1 ++ bs2).length := by
    simp [po, List.length_append]
  have hm0 : (Eq ((bs1 ++ bs2).At 0#64) ⋆
      Eq (([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).At po) ⋆
      Eq ((List.replicate k 0).At (po + 8#64))) m := by
    have hsep1 := Mem.At_append_sep (bs1 ++ bs2)
      ([0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate k 0) 0#64 (by
      simp; omega)
    have hsep2 := Mem.At_append_sep ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8)
      (List.replicate k 0) po (by simp; omega)
    have h8 : BitVec.ofNat 64 ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).length = 8#64 := rfl
    rw [← hp2, hsep2, h8] at hsep1
    have hr : Eq (((bs1 ++ bs2) ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate k 0)).At 0#64)
        m := by
      simp only [m, hsplit]
    rw [hsep1] at hr
    exact sep_cast hr (by ac_rfl)
  have hm_rot : (Eq (([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).At po) ⋆
      (Eq ((bs1 ++ bs2).At 0#64) ⋆ Eq ((List.replicate k 0).At (po + 8#64)))) m :=
    sep_cast hm0 (by ac_rfl)
  have hok : ∃ i, Mem.loadInt m po 8 = some i :=
    ⟨_, Mem.loadInt_sep [0, 0, 0, 0, 0, 0, 0, 0] po 8 _ m hm_rot rfl (by omega)⟩
  have hst := Mem.storeInt_sep po 8 [0, 0, 0, 0, 0, 0, 0, 0] _ m ⟨hm_rot, rfl⟩ 171
  have hto : Int.toBytes 8 171 = [171, 0, 0, 0, 0, 0, 0, 0] := by decide
  rw [hto] at hst
  have hcat := Mem.At_append_sep ([171, 0, 0, 0, 0, 0, 0, 0] : List UInt8)
    (List.replicate k 0) po (by simp; omega)
  have hlen8 : BitVec.ofNat 64 ([171, 0, 0, 0, 0, 0, 0, 0] : List UInt8).length = 8#64 := rfl
  rw [hlen8] at hcat
  have hm'_cat : (Eq ((171 :: List.replicate (k + 8 - 1) 0).At po) ⋆
      Eq ((bs1 ++ bs2).At 0#64)) (Mem.storeInt m po 8 171) := by
    have h171 : ([171, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate k (0 : UInt8)) =
        171 :: List.replicate (k + 8 - 1) 0 := rfl
    rw [← h171, hcat]
    exact sep_cast hst (by ac_rfl)
  have hload := loadBytes_sep_At (by simp; omega) hm'_cat
  exact ⟨hok, by simpa using hload⟩

private theorem mockTagMod_ok : ModuleOk mockTagEnv mockTagMod := by
  refine Module.moduleOk_of_checkAcyclic mockTagMod_acyclic
    (fun _ h => by simp [mockTagMod] at h; subst h; exact mockTag_wf) ?_
  intro f h xs m Q X hc
  simp [mockTagMod] at h; subst h
  rcases xs with ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩
  rcases hc with ⟨bs1, bs2, nout, rfl, rfl, rfl, hn, hfit, rfl, hQ⟩
  obtain ⟨hok, hload⟩ := mockTag_store_lemma bs1 bs2 nout hn hfit
  unfold Func.wp mockTagFn
  t_wp_unfold
  refine ⟨hok, ?_⟩
  have hadd : BitVec.ofNat 64 bs1.length + BitVec.ofNat 64 bs2.length =
      BitVec.ofNat 64 (bs1.length + bs2.length) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hst : storeMem ((bs1 ++ bs2 ++ List.replicate nout 0).At 0#64) i64
      (BitVec.ofNat 64 (bs1.length + bs2.length)) 171#64 =
      Mem.storeInt ((bs1 ++ bs2 ++ List.replicate nout 0).At 0#64)
        (BitVec.ofNat 64 (bs1.length + bs2.length)) 8 171 := rfl
  change Q (BitVec.ofNat 64 bs1.length + BitVec.ofNat 64 bs2.length, ())
    (storeMem ((bs1 ++ bs2 ++ List.replicate nout 0).At 0#64) i64
      (BitVec.ofNat 64 (bs1.length + bs2.length)) 171#64)
  rw [hadd, hst]
  exact hQ _ hload

private theorem mockTag_spec6At :
    Spec6At mockTagEnv mockTagMod mockTagFn (fun _ _ n => 8 ≤ n)
      (fun bs1 bs2 n rc m' =>
        ∃ out, m'.loadBytes (po bs1.length bs2.length) n = some out ∧
          (rc, out) = mockTagExpected bs1 bs2 n) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n hn hfit => ?_⟩
  have hmem : mockTagFn ∈ mockTagMod.fns := List.mem_cons_self
  exact mockTagMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem),
      ⟨bs1, bs2, n, rfl, rfl, rfl, hn, hfit, rfl, fun m' hl => ⟨_, hl, rfl⟩⟩⟩

private theorem mockTag_runFastInterp_eq {P : Prog} (hc : FastInterp.compile mockTagMod = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hn : 8 ≤ n) (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := Verified6.ofSpec mockTagMod_ok rfl List.mem_cons_self mockTag_spec6At hc
    runFastInterp V bs1 bs2 n hn hFit =
      (UInt64.ofBitVec (mockTagExpected bs1.data.toList bs2.data.toList n).1,
        ⟨(mockTagExpected bs1.data.toList bs2.data.toList n).2.toArray⟩) :=
  runFastInterp_eq_expected _ bs1 bs2 n hn hFit mockTagExpected (fun _ _ h => h)

#guard
  match hc : FastInterp.compile mockTagMod with
  | .error _ => false
  | .ok _ =>
    let V := Verified6.ofSpec mockTagMod_ok rfl List.mem_cons_self mockTag_spec6At hc
    let Vf := V.fuse
    let bs1 := toBA [10, 20, 30]
    let bs2 := toBA [40, 50]
    if hFit : bs1.size + bs2.size + 10 < USize.size then
      let res := runFastInterp V bs1 bs2 10 (show 8 ≤ 10 by decide) hFit
      let resF := runFastInterp Vf bs1 bs2 10 (show 8 ≤ 10 by decide) hFit
      res.1 == 5 && res.2.toList == [171, 0, 0, 0, 0, 0, 0, 0, 0, 0] &&
      resF.1 == res.1 && resF.2.toList == res.2.toList
    else false

/-! ## 4b. Live `Verified6.fuse` Execution Across Solvers -/

#guard
  match hc : FastInterp.compile lratBytesModule with
  | .error _ => false
  | .ok _ =>
    let V0 := lratBytes_verified6 hc
    let Vf := V0.fuse
    let cnf := toBA nvDimacsBytes
    let prfOk := toBA nvLratAcceptBytes
    let prfBad := toBA nvLratRejectBytes
    if hOk : cnf.size + prfOk.size + 512 < USize.size then
      if hBad : cnf.size + prfBad.size + 512 < USize.size then
        Vf.P.code.size < V0.P.code.size &&
        runFastInterpRc Vf cnf prfOk 512 trivial hOk == 1 &&
        runFastInterpRc Vf cnf prfBad 512 trivial hBad == 0
      else false
    else false

#guard
  match hc : FastInterp.compile collatzFiMod with
  | .error _ => false
  | .ok _ =>
    let V0 := Verified6.ofSpec collatzFiMod_ok rfl
      (entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern) collatzFi_spec6At hc
    let Vf := V0.fuse
    let z27 := toBA (List.replicate 27 0)
    let z200 := toBA (List.replicate 200 0)
    let z50 := toBA (List.replicate 50 0)
    if h2 : z27.size + z200.size + 0 < USize.size then
      if h3 : z27.size + z50.size + 0 < USize.size then
        Vf.P.code.size < V0.P.code.size &&
        runFastInterpRc Vf z27 z200 0 trivial h2 == 1 &&
        runFastInterpRc Vf z27 z50 0 trivial h3 == 0
      else false
    else false

/-! ## 4c. Multi-Signature `Verified Sig`, `out`-Less `Spec4At`, & Multi-Entry `VerifiedMod` -/

-- Direct 2-argument stateless `Spec0At [i64, i64]` on `collatzCheckFn` (zero 6-arg wrapper!):
private theorem collatzDirect_spec0At :
    Spec0At [i64, i64] collatzEnv collatzMod collatzCheckFn
      (fun _ => True)
      (fun (n, fuel, ()) rc _ => rc = 1#64 → collatzReachesOne fuel.toNat n.toNat) := by
  refine ⟨⟨rfl, rfl⟩, fun ⟨n, fuel, ⟨⟩⟩ bs ⟨rfl, _⟩ _ => ?_⟩
  have hmem : collatzCheckFn ∈ collatzMod.fns := List.mem_cons_self
  exact collatzMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem), fun rc h => h⟩

-- `out`-less 4-argument 2-buffer function (`[i64, i64, i64, i64] -> [i64]`, zero workspace):
private def mockLenDiff4Fn : Fn :=
  tqbe $mock_len_diff4(%p1:l, %l1:l, %p2:l, %l2:l) -> l {
    %s:l = add %l1, %l2
    %r:l = add %s, %p2
    ret %r
  }

private def multiEntryMod : Module :=
  ⟨[collatzCheckFn, mockLenDiff4Fn], [], []⟩

private def multiEntryEnv : Env
  | "collatz_check", [.bits 64, .bits 64], [.bits 64] =>
      collatzEnv "collatz_check" [i64, i64] [i64]
  | "mock_len_diff4", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fun (_, l1, p2, l2, ()) m Q _ => Q (l1 + l2 + p2, ()) m
  | _, _, _ => fun _ _ _ _ => False

private theorem mockLenDiff4_wf : mockLenDiff4Fn.Wf := by t_wf_reify
private theorem multiEntryMod_acyclic : multiEntryMod.checkAcyclic = true := by t_kernel_rfl

private theorem multiEntryMod_ok : ModuleOk multiEntryEnv multiEntryMod := by
  refine Module.moduleOk_of_checkAcyclic multiEntryMod_acyclic
    (fun fn h => by
      simp only [multiEntryMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact (collatzMod_ok.fnsOk [] collatzCheckFn [] rfl).1
      · exact mockLenDiff4_wf) ?_
  intro fn h xs m Q X hsp
  simp only [multiEntryMod, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · have hbase := (collatzMod_ok.fnsOk [] collatzCheckFn [] rfl).2.2 xs m Q X hsp
    exact Func.spec_env_mono
      (fun g as bs ys m0 Q0 X0 hg => by
        by_cases hnm : g = "collatz_check" ∧ as = [i64, i64] ∧ bs = [i64]
        · rcases hnm with ⟨rfl, rfl, rfl⟩; exact hg
        · exfalso
          dsimp only [collatzEnv] at hg
          split at hg
          · exact hnm ⟨rfl, rfl, rfl⟩
          · exact hg)
      hbase
  · rcases xs with ⟨p1, l1, p2, l2, ⟨⟩⟩
    unfold Func.wp mockLenDiff4Fn
    t_wp_unfold
    exact hsp

private theorem multiCollatz_specAt :
    Spec0At [i64, i64] multiEntryEnv multiEntryMod collatzCheckFn
      (fun _ => True)
      (fun (n, fuel, ()) rc _ => rc = 1#64 → collatzReachesOne fuel.toNat n.toNat) := by
  refine ⟨⟨rfl, rfl⟩, fun ⟨n, fuel, ⟨⟩⟩ bs ⟨rfl, _⟩ _ => ?_⟩
  have hmem : collatzCheckFn ∈ multiEntryMod.fns := List.mem_cons_self
  exact multiEntryMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem), fun rc h => h⟩

private theorem multiLen4_spec4At :
    Spec4At multiEntryEnv multiEntryMod mockLenDiff4Fn
      (fun _ _ => True)
      (fun bs1 bs2 rc _ => rc = BitVec.ofNat 64 (2 * bs1.length + bs2.length)) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 _ hfit => ?_⟩
  have hmem : mockLenDiff4Fn ∈ multiEntryMod.fns := List.mem_cons_of_mem _ List.mem_cons_self
  refine multiEntryMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem), ?_⟩
  change p2 bs1.length + BitVec.ofNat 64 bs2.length + p2 bs1.length =
    BitVec.ofNat 64 (2 * bs1.length + bs2.length)
  apply BitVec.eq_of_toNat_eq
  simp [p2, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

-- Compile, fuse, and pack `multiEntryMod` ONCE, then run BOTH `[i64, i64]` and `[i64×4]` entries:
#guard
  match hc : FastInterp.compile multiEntryMod with
  | .error _ => false
  | .ok _ =>
    let VM := (VerifiedMod.ofCompile hc).fuse
    let pp := VM.pack64
    let Vcol := VM.entry multiEntryMod_ok rfl List.mem_cons_self multiCollatz_specAt
    let Vlen4 := VM.entry multiEntryMod_ok rfl
      (List.mem_cons_of_mem _ List.mem_cons_self) multiLen4_spec4At.toSpecAt
    let rc27 := runVerified0Rc Vcol (27#64, 200#64, ()) ⟨rfl, trivial⟩
    let rcBad := runVerified0Rc Vcol (27#64, 50#64, ()) ⟨rfl, trivial⟩
    let ba1 := toBA [1, 2, 3, 4]
    let ba2 := toBA [10, 20, 30]
    if hFit4 : ba1.size + ba2.size < USize.size then
      let rc4 := runVerified4Rc Vlen4 ba1 ba2
        ⟨ba1.data.toList, ba2.data.toList, by simp, rfl, trivial⟩ hFit4
      let rc4P := runVerifiedPackedRc Vlen4 pp (canon4Args ba1.size ba2.size) (ba1 ++ ba2)
        ⟨ba1.data.toList, ba2.data.toList, by simp, rfl, trivial⟩
        (by rw [ByteArray.size_append]; exact hFit4)
      rc27 == 1 && rcBad == 0 && rc4 == 11 && rc4P == 11
    else false

/-! ## 5. Single-Line Axiom Audit (`<= std3`) -/

#print axioms LeanQbe.T.FastInterp.VM.stepSafe_mem_size
#print axioms LeanQbe.T.FastInterp.Spec6At.ofAllAddrs
#print axioms LeanQbe.T.FastInterp.compile_closed
#print axioms LeanQbe.T.FastInterp.runSafe_irrel
#print axioms LeanQbe.T.FastInterp.runSafe_mem_size
#print axioms LeanQbe.T.FastInterp.VerifiedProg.ofSpec
#print axioms LeanQbe.T.FastInterp.VerifiedProg.fuse
#print axioms LeanQbe.T.FastInterp.verifiedProg_halts
#print axioms LeanQbe.T.FastInterp.verifiedProg_sound
#print axioms LeanQbe.T.FastInterp.ofSpec_halts
#print axioms LeanQbe.T.FastInterp.ofSpec_sound
#print axioms LeanQbe.T.FastInterp.ofSpec_findFn
#print axioms LeanQbe.T.FastInterp.ofSpec_entryInfo
#print axioms LeanQbe.T.FastInterp.fuse_findFn
#print axioms LeanQbe.T.FastInterp.fuse_entryInfo
#print axioms LeanQbe.T.FastInterp.fuseWith_entryInfo
#print axioms LeanQbe.T.FastInterp.runFastInterpWith_sound
#print axioms LeanQbe.T.FastInterp.runFastInterpRc_post
#print axioms LeanQbe.T.FastInterp.runFastInterp_post
#print axioms LeanQbe.T.FastInterp.runFastInterp_eq_expected
#print axioms LeanQbe.T.FastInterp.byteArray_refines_at0
#print axioms LeanQbe.T.FastInterp.Spec4At.toSpecAt
#print axioms LeanQbe.T.FastInterp.Spec6At.toSpecAt
#print axioms LeanQbe.T.FastInterp.VerifiedModProp.ofCompile
#print axioms LeanQbe.T.FastInterp.VerifiedModProp.fuse
#print axioms LeanQbe.T.FastInterp.VerifiedMod.progAt
#print axioms LeanQbe.T.FastInterp.VerifiedProgAt.fuse
#print axioms LeanQbe.T.FastInterp.verifiedProgAt_halts
#print axioms LeanQbe.T.FastInterp.verifiedProgAt_sound
#print axioms LeanQbe.T.FastInterp.runVerifiedWith_sound
#print axioms LeanQbe.T.FastInterp.runVerifiedRc_post
#print axioms LeanQbe.T.FastInterp.runVerifiedPackedWith_eq
#print axioms LeanQbe.T.FastInterp.runVerifiedPackedWith_sound
#print axioms LeanQbe.T.FastInterp.runVerifiedPackedRc_post

#print axioms LeanQbe.T.FastInterp.runFastInterpWith_eq_detOutcome
#print axioms LeanQbe.T.FastInterp.runFastInterp_eq_detOutcome
#print axioms LeanQbe.T.FastInterp.runFastInterp_eq_detOutcome_of_spec
#print axioms LeanQbe.T.FastInterp.runFastInterp_out_eq_detOutcome
#print axioms LeanQbe.T.FastInterp.runFastInterpWith_wp_unique
#print axioms LeanQbe.T.FastInterp.runFastInterp_eq_detOutcome_mono_mod
#print axioms LeanQbe.T.FastInterp.runFastInterp_inner_frame_detOutcome
#print axioms LeanQbe.T.FastInterp.Spec6At.ofQbeCallSpec
#print axioms LeanQbe.T.FastInterp.runFastInterp_qbeCallSpec_post
#print axioms LeanQbe.T.FastInterp.runFastInterp_eq_interpFlatCallBA_of_func

#print axioms LeanQbe.T.Examples.FastInterp.lratBytes_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.lratBytes_runFastInterpRc_exact
#print axioms LeanQbe.T.Examples.FastInterp.lratBytes_runFastInterpRc_unsat
#print axioms LeanQbe.T.Examples.FastInterp.lratBytes_runFastInterpRc_encoded_unsat
#print axioms LeanQbe.T.Examples.FastInterp.lratBytes_runFastInterpRc_eq_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.ariscaFi_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.ariscaFi_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.ariscaFi_runFastInterpRc_eq_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.cecFi_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.cecFi_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.cecFi_runFastInterpRc_eq_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.cecFdFi_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.cecFdFi_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.cecFdFi_runFastInterpRc_eq_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_runFastInterpRc_unsat
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_runFastInterpWith_unsat
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_runFastInterpRc_eq_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiDual_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiDual_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.bvFi_spec6At_pkg
#print axioms LeanQbe.T.Examples.FastInterp.bvFi_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.bvFi_runFastInterpRc_unsat
#print axioms LeanQbe.T.Examples.FastInterp.bvFi_runFastInterpRc_eq_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFi_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFi_runFastInterpRc_unsat
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFi_runFastInterpRc_eq_detOutcome

end LeanQbeTest.T.FastInterpEntryTest

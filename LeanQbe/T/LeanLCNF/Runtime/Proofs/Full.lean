/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Full
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Composed Core Runtime Certificate Hub (`Runtime.Proofs.Full`)

Upward-only composition of the `4` segment certificates (`Rt.cert`, `BigNum.cert`,
`Containers.cert`, `Strings.cert`) into the canonical `80`-function closed module proof
`rtC0CoreMod_moduleOk : ModuleOk rtC0CoreEnv rtC0CoreMod` (`0` externs, `0` `public section`,
`0` `maxHeartbeats`, `0` legacy `LcnfC0*Proof/Spec` imports), together with `LcnfC0FullInv`
and cross-module concrete `Mem 64` non-vacuity (`XPost := False`) witnesses.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Unified 80-Row Specification Table & Environment (`rtC0CoreEnv`) -/

/-- Canonical `80`-row specification table for `rtC0CoreMod`
(`R0` `5` + `R1` `34` + `R2` `22` + `R2b` `19`). -/
@[expose] public def rtC0CoreSpecEntries : List SpecEntry :=
  Runtime.Spec.Rt.specs ++ Runtime.Spec.BigNum.specs ++
    Runtime.Spec.Containers.specs ++ Runtime.Spec.Strings.specs

/-- Canonical `80`-row environment for `rtC0CoreMod`. -/
@[expose] public def rtC0CoreEnv : Env := Env.ofTable rtC0CoreSpecEntries

/-- Signature list of `rtC0CoreSpecEntries` matches `rtC0CoreMod.fns` 1-to-1. -/
public theorem rtC0CoreSpecEntries_sigs :
    rtC0CoreSpecEntries.map SpecEntry.sig = rtC0CoreMod.fns.map Fn.sig := by
  have h1 := Rt.specs_sigs
  have h2 := BigNum.specs_sigs
  have h3 := Containers.specs_sigs
  have h4 := Strings.specs_sigs
  simp only [rtC0CoreSpecEntries, rtC0CoreMod, rtC0CoreFns, List.map_append]
  rw [h1, h2, h3, h4]

/-- All `80` function names in `rtC0CoreSpecEntries` are distinct. -/
public theorem rtC0CoreSpecEntries_nodup :
    (rtC0CoreSpecEntries.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclic rtC0CoreMod_checkAcyclic (names_eq_of_sigs_eq rtC0CoreSpecEntries_sigs)

/-- `rtC0CoreEnv` satisfies all `80` specification rows. -/
public theorem rtC0CoreEnv_sat : rtC0CoreEnv.Sat rtC0CoreSpecEntries :=
  Env.Sat.ofTable_self rtC0CoreSpecEntries_nodup

public theorem rtC0CoreEnv_sat_rt : rtC0CoreEnv.Sat Runtime.Spec.Rt.specs :=
  rtC0CoreEnv_sat.left.left.left

public theorem rtC0CoreEnv_sat_bignum : rtC0CoreEnv.Sat Runtime.Spec.BigNum.specs :=
  rtC0CoreEnv_sat.left.left.right

public theorem rtC0CoreEnv_sat_containers : rtC0CoreEnv.Sat Runtime.Spec.Containers.specs :=
  rtC0CoreEnv_sat.left.right

public theorem rtC0CoreEnv_sat_strings : rtC0CoreEnv.Sat Runtime.Spec.Strings.specs :=
  rtC0CoreEnv_sat.right

public theorem rtC0CoreEnv_lcnf_alloc {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfAllocRemSpec xs m Q X) :
    rtC0CoreEnv "lcnf_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Rt.has_lcnf_alloc rtC0CoreEnv_sat_rt xs m Q X h

public theorem rtC0CoreEnv_lcnf_alloc_rem {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfAllocRemSpec xs m Q X) :
    rtC0CoreEnv "lcnf_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Rt.has_lcnf_alloc rtC0CoreEnv_sat_rt xs m Q X h

public theorem rtC0CoreEnv_lcnf_alloc_basic {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfAllocSpec xs m Q X) :
    rtC0CoreEnv "lcnf_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Rt.has_lcnf_alloc_basic rtC0CoreEnv_sat_rt xs m Q X h

public theorem rtC0CoreEnv_lcnf_free_obj {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post []} {X : XPost} (h : lcnfFreeObjSpec xs m Q X) :
    rtC0CoreEnv "lcnf_free_obj" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Rt.has_lcnf_free_obj rtC0CoreEnv_sat_rt xs m Q X h

public theorem rtC0CoreEnv_lcnf_dec_ref_cold {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post []} {X : XPost} (h : lcnfDecRefColdSpec xs m Q X) :
    rtC0CoreEnv "lcnf_dec_ref_cold" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Rt.has_lcnf_dec_ref_cold rtC0CoreEnv_sat_rt xs m Q X h

public theorem rtC0CoreEnv_lcnf_mark_persistent {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post []} {X : XPost} (h : lcnfMarkPersistentSpec xs m Q X) :
    rtC0CoreEnv "lcnf_mark_persistent" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Rt.has_lcnf_mark_persistent rtC0CoreEnv_sat_rt xs m Q X h

public theorem rtC0CoreEnv_lcnf_clo_under {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfCloUnderSpec xs m Q X) :
    rtC0CoreEnv "lcnf_clo_under" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Rt.has_lcnf_clo_under rtC0CoreEnv_sat_rt xs m Q X h

/-! ## 2. Unified `Mem 64` Runtime State Invariant (`LcnfC0FullInv`) -/

/-- Unified `Mem 64` runtime state invariant for compiled LeanLCNF + R0 + R1 + R2 + R2b C0
programs, covering `LcnfC0FullRt` (`rt + 0..33687`) and the trailing scratch limb buffer. -/
@[expose] public def LcnfC0FullInv (rt : BitVec 64) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) : Mem 64 → Prop :=
  rtC0Inv rt st ⋆
  cell64 (rt + 33672#64) scr ⋆
  cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
  array64 scr scrLimbs

/-- `LcnfC0FullInv` is definitionally identical to R1's `bigNumRtInv`. -/
public theorem LcnfC0FullInv_eq_bigNumRtInv (rt : BitVec 64) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) :
    LcnfC0FullInv rt st scr scrLimbs = bigNumRtInv rt st scr scrLimbs := by
  unfold LcnfC0FullInv bigNumRtInv; rfl

/-! ## 3. `SegCert` Composition & Closed `ModuleOk` (`rtC0CoreMod_moduleOk`) -/

private theorem sat_bn_externs {Γ : Env} (hRt : Γ.Sat Runtime.Spec.Rt.specs) :
    Γ.Sat Runtime.Spec.BigNum.externSpecs := by
  intro e he xs m Q X hs
  simp only [Runtime.Spec.BigNum.externSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact Runtime.Spec.Rt.has_lcnf_alloc hRt xs m Q X hs
  · exact Runtime.Spec.Rt.has_lcnf_dec_ref_cold hRt xs m Q X hs

private theorem sat_c_externs {Γ : Env} (hRt : Γ.Sat Runtime.Spec.Rt.specs) :
    Γ.Sat Runtime.Spec.Containers.externSpecs := by
  intro e he
  apply hRt
  simp only [Runtime.Spec.Containers.externSpecs, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Runtime.Spec.Rt.mem_lcnf_alloc
  · exact Runtime.Spec.Rt.mem_lcnf_free_obj
  · exact Runtime.Spec.Rt.mem_lcnf_dec_ref_cold
  · exact Runtime.Spec.Rt.mem_lcnf_mark_persistent

private theorem sat_s_externs {Γ : Env} (hRt : Γ.Sat Runtime.Spec.Rt.specs)
    (hC : Γ.Sat Runtime.Spec.Containers.specs) :
    Γ.Sat Runtime.Spec.Strings.externSpecs := by
  intro e he
  simp only [Runtime.Spec.Strings.externSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hRt _ Runtime.Spec.Rt.mem_lcnf_alloc
  · exact hRt _ Runtime.Spec.Rt.mem_lcnf_free_obj
  · exact hRt _ Runtime.Spec.Rt.mem_lcnf_dec_ref_cold
  · exact hRt _ Runtime.Spec.Rt.mem_lcnf_mark_persistent
  · exact hC _ Runtime.Spec.Containers.mem_r2_inc_obj
  · exact hC _ Runtime.Spec.Containers.mem_r2_dec_obj
  · exact hC _ Runtime.Spec.Containers.mem_r2_mem_copy_bytes
  · exact hC _ Runtime.Spec.Containers.mem_r2_cmp_byte_slices
  · exact hC _ Runtime.Spec.Containers.mem_r2_alloc_sarray
  · exact hC _ Runtime.Spec.Containers.mem_r2_alloc_array

/-- `Γ`-parametric segment certificate composition across all `80` core runtime functions. -/
public theorem rtC0Core_cert :
    ∀ Γ : Env, Γ.Sat rtC0CoreSpecEntries →
      TableImpl Γ rtC0CoreMod.fns rtC0CoreSpecEntries := by
  intro Γ hSat
  have hRt : Γ.Sat Runtime.Spec.Rt.specs := hSat.left.left.left
  have hBn : Γ.Sat Runtime.Spec.BigNum.specs := hSat.left.left.right
  have hC : Γ.Sat Runtime.Spec.Containers.specs := hSat.left.right
  have hS : Γ.Sat Runtime.Spec.Strings.specs := hSat.right
  have t0 := Rt.cert Γ (Env.Sat.nil Γ) hRt
  have t1 := BigNum.cert Γ (sat_bn_externs hRt) hBn
  have t2 := Containers.cert Γ (sat_c_externs hRt) hC
  have t3 := Strings.cert Γ (sat_s_externs hRt hC) hS
  have h01 := TableImpl.append_sigs t0 Rt.specs_sigs t1
  have h01_sigs :
      (Runtime.Spec.Rt.specs ++ Runtime.Spec.BigNum.specs).map SpecEntry.sig =
        (rtR0Mod.fns ++ rtR1Mod.fns).map Fn.sig := by
    simp only [List.map_append, Rt.specs_sigs, BigNum.specs_sigs]
  have h012 := TableImpl.append_sigs h01 h01_sigs t2
  have h012_sigs :
      (Runtime.Spec.Rt.specs ++ Runtime.Spec.BigNum.specs ++
        Runtime.Spec.Containers.specs).map SpecEntry.sig =
        (rtR0Mod.fns ++ rtR1Mod.fns ++ rtR2Mod.fns).map Fn.sig := by
    simp only [List.map_append, Rt.specs_sigs, BigNum.specs_sigs, Containers.specs_sigs]
  have h0123 := TableImpl.append_sigs h012 h012_sigs t3
  simpa only [rtC0CoreMod, rtC0CoreFns, rtC0CoreSpecEntries, List.append_assoc] using h0123

/-- Whole-module table implementation witness for `rtC0CoreMod` under `rtC0CoreEnv`. -/
public theorem rtC0CoreMod_tableImpl :
    TableImpl rtC0CoreEnv rtC0CoreMod.fns rtC0CoreSpecEntries :=
  rtC0Core_cert rtC0CoreEnv rtC0CoreEnv_sat

/-- Closed whole-module soundness certificate (`0` externs, `≤ std3` axioms) for all `80`
functions of `rtC0CoreMod` under `rtC0CoreEnv`. -/
public theorem rtC0CoreMod_moduleOk : ModuleOk rtC0CoreEnv rtC0CoreMod :=
  ModuleOk.ofCanonicalSigs rtC0CoreMod_checkAcyclic rtC0CoreMod_allFns_wf
    rtC0CoreSpecEntries_sigs rtC0Core_cert

/-- Universal function soundness extractor for any `fn ∈ rtC0CoreMod.fns` under `rtC0CoreEnv`. -/
public theorem rtC0CoreMod_fn_sound {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : rtC0CoreEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp rtC0CoreEnv fn.body xs m Q X :=
  Env.ofTable_sound rtC0CoreMod_fns_names_nodup rtC0CoreMod_tableImpl fn hfn xs m Q X hspec

/-! ## 4. Concrete `Mem 64` Cross-Module Non-Vacuity Witnesses (`XPost := False`) -/

private theorem fn_sound_core {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns)
    {S : Spec fn.as fn.rs} (hget : Env.Has rtC0CoreEnv fn.name S) :
    ∀ xs m Q X, S xs m Q X → Func.wp rtC0CoreEnv fn.body xs m Q X :=
  fun xs m Q X hs => rtC0CoreMod_fn_sound hfn (hget xs m Q X hs)

/-- Concrete `Mem 64` image `nvBnMem` satisfies the unified `LcnfC0FullInv` invariant. -/
public theorem nvFullMem_ok :
    (LcnfC0FullInv nvBnRtBase nvBnRtState nvBnScr nvBnScrLimbs ⋆ lcnfHeap nvBnObjs) nvBnMem :=
  nvBnMem_ok

/-- Cross-module NV 1 (`XPost := False`): `lcnf_nat_slow` (`add` on 2-limb MPZs) in
`rtC0CoreEnv`. -/
public theorem nv_full_nat_add_carry :
    Func.wp rtC0CoreEnv lcnf_nat_slow.body
      (nvBnRtBase, 1#64, nvBnAddrNatA, nvBnAddrNatB, ()) nvBnMem
      (fun r m' =>
        ∃ st' scrLimbs' objs' obj,
          (r.1 &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = r.1 ∧
          obj.tag = mpzTag ∧ obj.other = 0 ∧ obj.arrSize = 2 ∧
          obj.limbs = [4#64, 4#64] ∧
          (LcnfC0FullInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m')
      (fun _ _ _ _ => False) :=
  nv_bn_nat_add_carry_of <| @fn_sound_core lcnf_nat_slow
    (by
      have h : rtC0CoreMod.fns = rtR0Mod.fns ++ rtR1Mod.fns ++ rtR2Mod.fns ++ rtR2bMod.fns := rfl
      rw [h]; simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr (by simp [rtR1Mod, rtR1_fns]))))
    lcnfNatSlowSpec (has_lcnf_nat_slow rtC0CoreEnv_sat_bignum)

/-- Cross-module NV 2 (`XPost := False`): `lcnf_nat_to_str` boxed case on `nvBnMem` inside
`rtC0CoreEnv`, preserving `LcnfC0FullInv`. -/
public theorem nv_full_nat_to_str_boxed :
    Func.wp rtC0CoreEnv lcnf_nat_to_str.body (nvBnRtBase, boxNat 42, ()) nvBnMem
      (fun (s, _) m' =>
        s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
        ∃ st', (LcnfC0FullInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆
          lcnfObjMem (mkStrObj s 1#32 3 [52, 50] 2) ⋆ lcnfHeap nvBnObjs) m')
      (fun _ _ _ _ => False) := by
  have hmemFn : lcnf_nat_to_str ∈ rtC0CoreMod.fns := by
    have h : rtC0CoreMod.fns = rtR0Mod.fns ++ rtR1Mod.fns ++ rtR2Mod.fns ++ rtR2bMod.fns := rfl
    have h2 : rtR2bMod.fns =
        [r2b_alloc_mpz, r2b_str_alloc_cap, r2b_utf8_len, r2b_utf8_write, r2b_utf8_decode_step,
         r2b_utf8_decode_cp, lcnf_str_alloc, lcnf_char_op, lcnf_string_push, lcnf_string_append,
         lcnf_string_cmp_op, lcnf_string_pos_op, lcnf_string_to_list, lcnf_string_mk,
         lcnf_ba_data, lcnf_array_mk, lcnf_array_to_list, lcnf_array_replicate,
         lcnf_nat_to_str] := rfl
    rw [h, h2]; simp
  have hwp := @fn_sound_core lcnf_nat_to_str hmemFn lcnfNatToStrSpec
    (has_lcnf_nat_to_str rtC0CoreEnv_sat_strings)
  apply hwp
  have hm0 : (rtC0Inv nvBnRtBase nvBnRtState ⋆ lcnfHeap [] ⋆
      (cell64 (nvBnRtBase + 33672#64) nvBnScr ⋆
        cell64 (nvBnRtBase + 33680#64) (BitVec.ofNat 64 nvBnScrLimbs.length) ⋆
        array64 nvBnScr nvBnScrLimbs ⋆ lcnfHeap nvBnObjs)) nvBnMem := by
    have hmem := nvBnMem_ok
    unfold bigNumRtInv at hmem
    simp only [lcnfHeap]
    framecalc using hmem
  refine ⟨nvBnRtState, 42, [], _, by simp [NatInHeap]; decide,
    (fun _ h => nomatch h), hm0, ?_⟩
  · have h42 : natToDecimalBytes 42 = [52, 50] := by
      rw [natToDecimalBytes, ite_eq_right (by decide), natDigitsRev.eq_def,
        dite_eq_right (by decide), natDigitsRev.eq_def, dite_eq_right (by decide),
        natDigitsRev.eq_def, dite_eq_left (by decide)]
      decide
    rw [ite_eq_left (by decide), h42]
    refine ⟨Or.inr (by
        have hrem : nvBnRtState.rem = 256 := rfl
        have hs : strAllocBytes ([52, 50].length + 1) = 40 := by decide
        omega),
      fun s st' m' hs0 hs8 _ _ _ hm' => ?_⟩
    refine ⟨hs0, hs8, st', ?_⟩
    simp only [lcnfHeap, sep_emp] at hm'
    unfold LcnfC0FullInv
    framecalc using hm'

/-- Cross-module NV 3 (`XPost := False`): `lcnf_str_alloc` followed by `lcnf_array_replicate`
on `nvBnMem` inside `rtC0CoreEnv`, preserving `LcnfC0FullInv`. -/
public theorem nv_full_str_alloc_then_array_replicate :
    Func.wp rtC0CoreEnv lcnf_str_alloc.body (nvBnRtBase, 0#64, 0#64, ()) nvBnMem
      (fun (s, _) m1 =>
        Func.wp rtC0CoreEnv lcnf_array_replicate.body (nvBnRtBase, boxNat 3, s, ()) m1
          (fun (arr, _) m2 =>
            arr ≠ 0#64 ∧ arr.toNat % 8 = 0 ∧
            ∃ st2, (LcnfC0FullInv nvBnRtBase st2 nvBnScr nvBnScrLimbs ⋆
              lcnfObjMem (mkArrObj arr 1#32 3 [s, s, s]) ⋆
              lcnfObjMem (mkStrObj s 3#32 1 [] 0) ⋆ lcnfHeap nvBnObjs) m2)
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  have h2b : rtR2bMod.fns =
      [r2b_alloc_mpz, r2b_str_alloc_cap, r2b_utf8_len, r2b_utf8_write, r2b_utf8_decode_step,
       r2b_utf8_decode_cp, lcnf_str_alloc, lcnf_char_op, lcnf_string_push, lcnf_string_append,
       lcnf_string_cmp_op, lcnf_string_pos_op, lcnf_string_to_list, lcnf_string_mk,
       lcnf_ba_data, lcnf_array_mk, lcnf_array_to_list, lcnf_array_replicate,
       lcnf_nat_to_str] := rfl
  have hsMem : lcnf_str_alloc ∈ rtC0CoreMod.fns := by
    have h : rtC0CoreMod.fns = rtR0Mod.fns ++ rtR1Mod.fns ++ rtR2Mod.fns ++ rtR2bMod.fns := rfl
    rw [h, h2b]; simp
  have haMem : lcnf_array_replicate ∈ rtC0CoreMod.fns := by
    have h : rtC0CoreMod.fns = rtR0Mod.fns ++ rtR1Mod.fns ++ rtR2Mod.fns ++ rtR2bMod.fns := rfl
    rw [h, h2b]; simp
  have hStr := @fn_sound_core lcnf_str_alloc hsMem lcnfStrAllocSpec
    (has_lcnf_str_alloc rtC0CoreEnv_sat_strings)
  have hArr := @fn_sound_core lcnf_array_replicate haMem lcnfArrayReplicateSpec
    (has_lcnf_array_replicate rtC0CoreEnv_sat_strings)
  apply hStr
  dsimp only [lcnfStrAllocSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨nvBnRtState, _, Or.inr (by
      have hrem : nvBnRtState.rem = 256 := rfl
      have hs : strAllocBytes ((0#64 : BitVec 64).toNat + 1) = 40 := by decide
      omega),
    by have hmem := nvBnMem_ok; unfold bigNumRtInv at hmem; framecalc using hmem,
    fun s st1 m1 hs0 hs8 _ _ hrem1 hm1 => ?_⟩
  apply hArr
  dsimp only [lcnfArrayReplicateSpec]
  rw [ite_eq_right (by decide)]
  have hsEven : s &&& 1#64 = 0#64 := by
    have : s.toNat % 2 = 0 := by omega
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, Nat.and_one_is_mod, this]
  let sObj := mkStrObj s 1#32 1 [] 0
  have hsCanon : StrCanon sObj := by
    refine ⟨hs0, hs8, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp only [sObj, mkStrObj] <;> decide
  have hsHeader : sObj.header = strHeaderWord := by
    simp only [sObj, mkStrObj, LcnfObj.header, strHeaderWord, stringTag]; decide
  have hsTot : sObj.totalBytes = 40 := by
    simp only [sObj, mkStrObj, LcnfObj.totalBytes, stringTag, align8]; decide
  have hstrEq : lcnfObjMem sObj =
      (cell64 s strHeaderWord ⋆ cell64 (s + 8#64) 1#64 ⋆
        cell64 (s + 16#64) 1#64 ⋆ cell64 (s + 24#64) 0#64 ⋆
        bytes (s + 32#64) [0] ⋆ region (s + 33#64) (40 - 33)) := by
    have h0 := lcnfObjMem_string_eq (o := sObj) rfl
    rw [hsHeader, hsTot] at h0
    simpa only [sObj, mkStrObj, List.length_nil, List.nil_append, List.length_singleton] using h0
  have hm1' : (rtC0Inv nvBnRtBase st1 ⋆ lcnfHeap [sObj] ⋆
      (cell64 (nvBnRtBase + 33672#64) nvBnScr ⋆
        cell64 (nvBnRtBase + 33680#64) (BitVec.ofNat 64 nvBnScrLimbs.length) ⋆
        array64 nvBnScr nvBnScrLimbs ⋆ lcnfHeap nvBnObjs)) m1 := by
    simp only [show (0#64 : BitVec 64) + 1#64 = 1#64 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      show strAllocBytes 1 = 40 from by decide,
      BitVec.add_zero, BitVec.add_assoc] at hm1
    simp only [lcnfHeap, sep_emp]
    rw [hstrEq]
    have hm1'' : (rtC0Inv nvBnRtBase st1 ⋆ cell64 s strHeaderWord ⋆ cell64 (s + 8#64) 1#64 ⋆
        cell64 (s + 16#64) 1#64 ⋆ cell64 (s + 24#64) 0#64 ⋆
        bytes (s + 32#64) [0] ⋆ region (s + 33#64) (40 - 33) ⋆
        (cell64 (nvBnRtBase + 33672#64) nvBnScr ⋆
          cell64 (nvBnRtBase + 33680#64) (BitVec.ofNat 64 nvBnScrLimbs.length) ⋆
          array64 nvBnScr nvBnScrLimbs ⋆ lcnfHeap nvBnObjs)) m1 := by
      rw [show region (s + 32#64) 0 = emp from region_zero] at hm1
      framecalc using hm1
    framecalc using hm1''
  refine ⟨st1, [sObj], _, Or.inr (by
      have hrem0 : nvBnRtState.rem = 256 := rfl
      have hs : strAllocBytes ((0#64 : BitVec 64).toNat + 1) = 40 := by decide
      have ha : arrAllocBytes ((boxNat 3 >>> 1).toNat) = 48 := by decide
      omega),
    fun o ho => by simp at ho; subst ho; exact hsCanon.wf,
    fun ⟨h0, _⟩ => by simp [boxNat] at h0,
    fun _ => ⟨sObj, List.mem_singleton_self _, rfl, fun ⟨_, hbad⟩ => by
      simp [boxNat, sObj, mkStrObj] at hbad⟩,
    hm1', fun arr st2 objs2 m2 ha0 ha8 _ _ _ _ _ h1lt hm2 => ?_⟩
  have h1c : (1 : Nat) < (boxNat 3 >>> 1).toNat := by decide
  have hcnt : (boxNat 3 >>> 1).toNat = 3 := by decide
  have hif := h1lt h1c
  have hnf : ¬ (s = 0#64 ∨ s &&& 1#64 ≠ 0#64) := fun h => h.elim hs0 (· hsEven)
  rw [ite_eq_right hnf] at hif
  rcases hif with ⟨o0, ho0, hoa0, hrcOk⟩
  simp only [List.mem_singleton] at ho0; subst ho0
  have hbranch : sObj.rc = 0#32 ∨ sObj.rc.toNat + ((boxNat 3 >>> 1).toNat - 1) ≤ 2147483647 :=
    Or.inr (by simp [sObj, mkStrObj, hcnt])
  rw [ite_eq_left hbranch] at hrcOk
  rw [hrcOk, hcnt] at hm2
  have hadd : addRcObjList s 2 [sObj] = [mkStrObj s 3#32 1 [] 0] := by
    simp [addRcObjList, sObj, mkStrObj, LcnfObj.withRc]
  rw [hadd] at hm2
  simp only [lcnfHeap, sep_emp, List.replicate_succ, List.replicate_zero] at hm2
  refine ⟨ha0, ha8, st2, ?_⟩
  unfold LcnfC0FullInv
  framecalc using hm2

/-- Cross-module NV 4 (`XPost := False`): `lcnf_ba_empty` in `rtC0CoreEnv` on `nvBnMem`. -/
public theorem nv_full_ba_empty :
    Func.wp rtC0CoreEnv lcnf_ba_empty.body (nvBnRtBase, ()) nvBnMem
      (fun (p, _) m' =>
        p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧
        ∃ st' : RtC0State, st'.hdr.s_ba_empty = p ∧
          (LcnfC0FullInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆
            lcnfObjMem (mkBaObj p 0#32 0 []) ⋆ lcnfHeap nvBnObjs) m')
      (fun _ _ _ _ => False) := by
  have hmemFn : lcnf_ba_empty ∈ rtC0CoreMod.fns := by
    have h : rtC0CoreMod.fns = rtR0Mod.fns ++ rtR1Mod.fns ++ rtR2Mod.fns ++ rtR2bMod.fns := rfl
    rw [h]; simp [rtR2Mod, rtR2_fns]
  have hwp := @fn_sound_core lcnf_ba_empty hmemFn lcnfBaEmptySpec
    (has_lcnf_ba_empty rtC0CoreEnv_sat_containers)
  apply hwp
  refine ⟨nvBnRtState, (cell64 (nvBnRtBase + 33672#64) nvBnScr ⋆
      cell64 (nvBnRtBase + 33680#64) (BitVec.ofNat 64 nvBnScrLimbs.length) ⋆
      array64 nvBnScr nvBnScrLimbs ⋆ lcnfHeap nvBnObjs),
    by have hmem := nvBnMem_ok; unfold bigNumRtInv at hmem; framecalc using hmem, ?_⟩
  have h0 : ¬ (nvBnRtState.hdr.s_ba_empty ≠ 0#64) := fun h => h rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  refine ⟨by decide, Or.inr (by decide), fun p st' m' hp0 hp8 _ _ hba hm' => ?_⟩
  refine ⟨hp0, hp8, st', hba, ?_⟩
  unfold LcnfC0FullInv
  framecalc using hm'

/-- Cross-module NV 5 (`XPost := False`): `lcnf_dec_ref_cold` on `nvDagMem` in `rtC0CoreEnv`. -/
public theorem nv_full_dec_ref_cold :
    Func.wp rtC0CoreEnv lcnf_dec_ref_cold.body (nvRtBase, nvAddrA, ()) nvDagMem
      (fun () m' =>
        ∃ st' objs', st'.PreservesMeta nvRtState ∧ st'.rem = nvRtState.rem ∧
          DecColdRel nvAddrA nvDagObjs objs' ∧ (rtC0Inv nvRtBase st' ⋆ lcnfHeap objs') m')
      (fun _ _ _ _ => False) := by
  have hmemFn : lcnf_dec_ref_cold ∈ rtC0CoreMod.fns := by
    have h : rtC0CoreMod.fns = rtR0Mod.fns ++ rtR1Mod.fns ++ rtR2Mod.fns ++ rtR2bMod.fns := rfl
    rw [h]; simp [rtR0Mod, rtR0_fns]
  apply @fn_sound_core lcnf_dec_ref_cold hmemFn lcnfDecRefColdSpec
    (Runtime.Spec.Rt.has_lcnf_dec_ref_cold rtC0CoreEnv_sat_rt)
  refine ⟨by decide, nvRtState, nvDagObjs, emp, by decide,
    by rw [sep_emp]; exact nvDagMem_ok, ⟨nvObjA, by simp [nvDagObjs], rfl, rfl⟩,
    nvDagObjs_wf, nvDagObjs_closed, nvDagObjs_rcSound, fun st' objs' m' hmeta hrem hrel hm' => ?_⟩
  rw [sep_emp] at hm'; exact ⟨st', objs', hmeta, hrem, hrel, hm'⟩

/-- Concrete `Mem 64` NV (`XPost := False`) for `lcnf_clo_under` inside `rtC0CoreEnv`. -/
public theorem nv_lcnf_clo_under :
    Func.wp rtC0CoreEnv lcnf_clo_under.body (nvRtAddr, nvStr1Addr, 1#64, ())
      nvCloSlabMem
      (fun (c, _) m' => c ≠ 0#64 ∧ c.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆
            cell64 c (1#64 ||| BitVec.ofNat 64 40 <<< 32 |||
              BitVec.ofNat 64 closureTag <<< 56) ⋆
            cell64 (c + 8#64) 1024#64 ⋆
            cell64 (c + 16#64) (cloMetaWord 2 2) ⋆
            array64 (c + 24#64) [1#64] ⋆
            region (c + 32#64) 8) m')
      (fun _ _ _ _ => False) :=
  nv_lcnf_clo_under_of <| @fn_sound_core lcnf_clo_under
    (by
      have h : rtC0CoreMod.fns = rtR0Mod.fns ++ rtR1Mod.fns ++ rtR2Mod.fns ++ rtR2bMod.fns := rfl
      rw [h]; simp [rtR0Mod, rtR0_fns])
    lcnfCloUnderSpec (Runtime.Spec.Rt.has_lcnf_clo_under rtC0CoreEnv_sat_rt)

/-- Concrete address immediately after `nvBnObjs` for a 24-byte single-limb MPZ witness. -/
@[expose] public def nvMpz24Addr : BitVec 64 := nvBnHeapBase + 128#64

/-- Canonical single-limb (`2^63`) boxed MPZ object with `csSz = 24` (`S3-24` witness). -/
@[expose] public def nvMpz24Obj : LcnfObj :=
  { addr := nvMpz24Addr, rc := 2#32, csSz := 24, other := 0, tag := mpzTag,
    cap := 1, arrSize := 1, limbs := [0x8000000000000000#64] }

/-- Concrete `Mem 64` image extending `nvBnMem` with `nvMpz24Obj` (`24B` at `nvMpz24Addr`). -/
@[expose] public def nvMpz24Mem : Mem 64 :=
  ((nvBnRtBytes ++ nvBnHeapBytes) ++
    bytes64 (nvMpz24Obj.header :: nvMpz24Obj.mpzMeta :: nvMpz24Obj.limbs)).At nvBnRtBase

/-- `MpzCanon` accepts single-limb MPZ objects with object byte-size `csSz = 24`. -/
public theorem nvMpz24Obj_canon : MpzCanon nvMpz24Obj :=
  ⟨by decide, by decide, by decide, by decide, rfl, rfl, by decide, by decide, by decide⟩

/-- Cross-module NV 6 (`XPost := False`, `S3-24`): `lcnf_nat_to_str` on a boxed `csSz = 24`
(`1`-limb, `2^63`) MPZ inside `rtC0CoreEnv`, preserving `LcnfC0FullInv`. -/
public theorem nv_full_nat_to_str_mpz24 :
    Func.wp rtC0CoreEnv lcnf_nat_to_str.body (nvBnRtBase, nvMpz24Addr, ()) nvMpz24Mem
      (fun (s, _) m' =>
        s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
        let dec := natToDecimalBytes (2 ^ 63)
        ∃ st' objs', DecObjRel nvMpz24Addr (nvMpz24Obj :: nvBnObjs) objs' ∧
          (LcnfC0FullInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆
            lcnfObjMem (mkStrObj s 1#32 (dec.length + 1) dec dec.length) ⋆
            lcnfHeap objs') m')
      (fun _ _ _ _ => False) := by
  have hmemFn : lcnf_nat_to_str ∈ rtC0CoreMod.fns := by
    have h : rtC0CoreMod.fns = rtR0Mod.fns ++ rtR1Mod.fns ++ rtR2Mod.fns ++ rtR2bMod.fns := rfl
    have h2 : rtR2bMod.fns =
        [r2b_alloc_mpz, r2b_str_alloc_cap, r2b_utf8_len, r2b_utf8_write, r2b_utf8_decode_step,
         r2b_utf8_decode_cp, lcnf_str_alloc, lcnf_char_op, lcnf_string_push, lcnf_string_append,
         lcnf_string_cmp_op, lcnf_string_pos_op, lcnf_string_to_list, lcnf_string_mk,
         lcnf_ba_data, lcnf_array_mk, lcnf_array_to_list, lcnf_array_replicate,
         lcnf_nat_to_str] := rfl
    rw [h, h2]; simp
  have hwp := @fn_sound_core lcnf_nat_to_str hmemFn lcnfNatToStrSpec
    (has_lcnf_nat_to_str rtC0CoreEnv_sat_strings)
  apply hwp
  have hrtLen : nvBnRtBytes.length = 34264 := by
    dsimp only [nvBnRtBytes]
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, List.length_append, bytes64_length, bytes64_length,
      bytes64_length, bytes64_length, bytes64_length, bytes64_length, bytes64_length,
      List.length_replicate, nvBnRtState.extraLen, nvBnRtState.globalsLen,
      nvBnRtState.freeListLen, nvBnRtState.workLen]
    decide
  have hheapLen : nvBnHeapBytes.length = 128 := by
    simp [nvBnHeapBytes, nvBnObjBytes, nvBnNatA, nvBnNatB, nvBnIntNegA, nvBnIntPosB,
      bytes64_length]
  have hpreLen : (nvBnRtBytes ++ nvBnHeapBytes).length = 34392 := by
    rw [List.length_append, hrtLen, hheapLen]
  let mpzBytes := bytes64 (nvMpz24Obj.header :: nvMpz24Obj.mpzMeta :: nvMpz24Obj.limbs)
  have hmpzLen : mpzBytes.length = 24 := by simp [mpzBytes, nvMpz24Obj, bytes64_length]
  have hadr : nvBnRtBase + BitVec.ofNat 64 34392 = nvMpz24Addr := by decide
  have hs := (congrFun (Mem.At_append_sep (nvBnRtBytes ++ nvBnHeapBytes) mpzBytes nvBnRtBase
    (by rw [hpreLen, hmpzLen]; decide)) nvMpz24Mem).mp rfl
  have hobjMem : lcnfObjMem nvMpz24Obj (mpzBytes.At nvMpz24Addr) := by
    have ha := array64_bytes nvMpz24Addr
      (nvMpz24Obj.header :: nvMpz24Obj.mpzMeta :: nvMpz24Obj.limbs) (by decide)
    unfold lcnfObjMem
    simp only [nvMpz24Obj, show mpzTag ≠ closureTag by decide, show mpzTag ≠ arrayTag by decide,
      show mpzTag ≠ sarrayTag by decide, show mpzTag ≠ stringTag by decide, ite_false, ite_true]
    simp only [array64, BitVec.add_assoc] at ha
    exact sep_cast ha (by ac_rfl)
  have hbnMem :
      (bigNumRtInv nvBnRtBase nvBnRtState nvBnScr nvBnScrLimbs ⋆ lcnfHeap nvBnObjs)
        ((nvBnRtBytes ++ nvBnHeapBytes).At nvBnRtBase) := nvBnMem_ok
  have hfull := sep_mono (fun _ h => h ▸ hbnMem)
    (sep_mono_r (fun _ h => h ▸ (hpreLen ▸ (hadr ▸ hobjMem))) hs)
  have hm0 : (rtC0Inv nvBnRtBase nvBnRtState ⋆ lcnfHeap (nvMpz24Obj :: nvBnObjs) ⋆
      (cell64 (nvBnRtBase + 33672#64) nvBnScr ⋆
        cell64 (nvBnRtBase + 33680#64) (BitVec.ofNat 64 nvBnScrLimbs.length) ⋆
        array64 nvBnScr nvBnScrLimbs)) nvMpz24Mem := by
    unfold bigNumRtInv at hfull
    simp only [lcnfHeap]
    framecalc using hfull
  refine ⟨nvBnRtState, 2 ^ 63, nvMpz24Obj :: nvBnObjs, _, ?_, ?_, hm0, ?_⟩
  · rw [NatInHeap, ite_eq_right (by decide)]
    exact ⟨nvMpz24Obj, List.mem_cons_self, rfl, nvMpz24Obj_canon, by decide⟩
  · intro o ho
    simp only [nvBnObjs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> (unfold LcnfObj.Wf LcnfObj.totalBytes; decide)
  · rw [ite_eq_right (by decide)]
    refine ⟨nvMpz24Obj, List.mem_cons_self, rfl, nvMpz24Obj_canon, ?_⟩
    have hcn : trimZeroLimbsLen nvMpz24Obj.limbs nvMpz24Obj.arrSize = 1 := by decide
    rw [hcn]
    refine ⟨fun h => absurd h (by decide), ?_⟩
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨by
        have hrem : nvBnRtState.rem = 256 := rfl
        have hn : mpzAllocBytes 1 + sarrayAllocBytes (20 * 1) + strAllocBytes (20 * 1 + 1) =
            128 := by decide
        omega,
      fun s st' objs' m' hs0 hs8 _ _ _ hrel hm' => ?_⟩
    refine ⟨hs0, hs8, st', objs', hrel, ?_⟩
    unfold LcnfC0FullInv
    framecalc using hm'

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

namespace LeanQbe.T.LeanLCNF

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Full (
  rtC0CoreSpecEntries rtC0CoreEnv rtC0CoreSpecEntries_sigs rtC0CoreSpecEntries_nodup
  rtC0CoreEnv_sat rtC0CoreEnv_sat_rt rtC0CoreEnv_sat_bignum rtC0CoreEnv_sat_containers
  rtC0CoreEnv_sat_strings rtC0CoreEnv_lcnf_alloc rtC0CoreEnv_lcnf_alloc_rem
  rtC0CoreEnv_lcnf_free_obj rtC0CoreEnv_lcnf_dec_ref_cold rtC0CoreEnv_lcnf_mark_persistent
  rtC0CoreEnv_lcnf_clo_under LcnfC0FullInv LcnfC0FullInv_eq_bigNumRtInv
  rtC0Core_cert rtC0CoreMod_tableImpl rtC0CoreMod_moduleOk rtC0CoreMod_fn_sound
  nvFullMem_ok nv_full_nat_add_carry nv_full_nat_to_str_boxed
  nv_full_str_alloc_then_array_replicate nv_full_ba_empty nv_full_dec_ref_cold
  nv_lcnf_clo_under nvMpz24Addr nvMpz24Obj nvMpz24Mem nvMpz24Obj_canon nv_full_nat_to_str_mpz24)

end LeanQbe.T.LeanLCNF

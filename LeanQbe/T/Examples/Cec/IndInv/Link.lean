/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Cec.Src.Module
public import LeanQbe.T.Examples.Cec.KissatLinkSpec
public import LeanQbe.T.Examples.Cec.Proofs.Full
public import LeanQbe.T.Examples.Cec.Proofs.BvLink
public import LeanQbe.T.Examples.Cec.IndInv.Model
public import LeanQbe.T.Examples.Cec.IndInv.Proofs.Full
import LeanQbe.T.Examples.Cec.KissatLink
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes

/-!
# Closed Linked AIGER 1.9 Inductive-Invariant Checker + CEC + Bitblast + Kissat (`IndInv/Link.lean`)

Composes:
1. Closed `520`-fn base `indInvBaseMod := (kissatModule.link bbCoreModule).link cecCoreModule`
   (`418` Kissat + `63` Bitblast + `39` CEC, `0` externs, `0` exits) from `full_moduleOk`,
   `bbCoreX_moduleOk`, and `cec_moduleOk`.
2. `aigIndInvModule` (`27` fns, sole extern `cec_check_bytes`) linked onto `indInvBaseMod` via
   `ModuleOk.link` into closed `547`-fn `aigIndInvLinkedMod` (`0` externs, `0` exits, `0` new SAT
   proofs).
3. Top-level closed soundness `aiger_indinv_linked_sound`: `20#64` implies `IndInvInit`,
   `IndInvConsec`, `IndInvSafety`, and unbounded safety `g.Safe ci.prop` (`∀ k : Nat, ¬
   g.BadReachableAt ci.prop k`), plus `k = 1` `k`-induction monitor corollary.
4. Direct zero-wrapper base-0 `FastInterp` integration (`aigIndInv_spec6At`, `aigIndInv_verified6`,
   `aigIndInv_runFastInterpRc_sound`, `aigIndInv_runFastInterpPackedRc_sound`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.IndInv.Link

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.BvLink
open LeanQbe.T.Examples.Cec.KissatLink (kissatFullEnv)
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Src.Module
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Proofs.Full

/-! ## 1. Closed `520`-Fn Base Engine (`Kissat + Bitblast + CEC`) -/

/-- Intermediate `481`-fn module `kissatModule.link bbCoreModule`. -/
@[expose] public def indInvKbMod : Module :=
  kissatModule.link bbCoreModule

/-- Closed `520`-fn base engine `(kissatModule.link bbCoreModule).link cecCoreModule`. -/
@[expose] public def indInvBaseMod : Module :=
  indInvKbMod.link cecCoreModule

/-- Intermediate linked environment for `indInvKbMod`. -/
@[expose] public def indInvKbEnv : Env :=
  Env.linkUnion kissatModule kissatFullEnv bbCoreModule bbCoreEnvX

/-- Closed linked environment for `indInvBaseMod`. -/
@[expose] public def indInvBaseEnv : Env :=
  Env.linkUnion indInvKbMod indInvKbEnv cecCoreModule cecEnv

/-- Closed `ModuleOk` for `indInvBaseMod` (`520` fns, `0` externs, `0` exits). -/
public theorem indInvBase_moduleOk : ModuleOk indInvBaseEnv indInvBaseMod :=
  KissatLink.cecLinked_uninl_moduleOk

private theorem cecCheckBytesFn_mem_base : cecCheckBytesFn ∈ indInvBaseMod.fns :=
  KissatLink.cecCheckBytesFn_mem_linked kissatModule

private theorem indInvBaseEnv_cecCheckBytesSpec
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : cecCheckBytesSpec xs m Q X) :
    indInvBaseEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
  KissatLink.cecLinkedEnvOf_cecCheckBytesSpec kissatModule h

/-! ## 2. Closed `547`-Fn Linked Inductive-Invariant Checker Module -/

/-- Closed `547`-fn CEC + Bitblast + Kissat + AIGER 1.9 Inductive-Invariant Checker `Module`. -/
@[expose] public def aigIndInvLinkedMod : Module :=
  indInvBaseMod.link aigIndInvModule

/-- Closed linked environment for `aigIndInvLinkedMod`. -/
@[expose] public def aigIndInvLinkedEnv : Env :=
  Env.linkUnion indInvBaseMod indInvBaseEnv aigIndInvModule aigIndInvEnv

/-- `aigIndInvLinkedMod` contains exactly `547` functions (`418 + 63 + 39 + 27`). -/
public theorem aigIndInvLinkedMod_fns_length : aigIndInvLinkedMod.fns.length = 547 := by
  have hK : kissatModule.fns.length = 418 := by t_kernel_rfl
  have hB : bbCoreModule.fns.length = 63 := rfl
  have hC : cecCoreModule.fns.length = 39 := rfl
  have hI : aigIndInvModule.fns.length = 27 := rfl
  simp only [aigIndInvLinkedMod, indInvBaseMod, indInvKbMod, Module.link, List.length_append,
    hK, hB, hC, hI]

/-- `aigIndInvLinkedMod` is closed (`externs = []`). -/
public theorem aigIndInvLinkedMod_noExterns : aigIndInvLinkedMod.externs = [] := rfl

/-- `aigIndInvLinkedMod` has no exit calls (`exits = []`). -/
public theorem aigIndInvLinkedMod_noExits : aigIndInvLinkedMod.exits = [] := rfl

private theorem ofTable_elim_nodup {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · rcases h with ⟨_, hs⟩ | ⟨hne, _⟩
      · exact hs
      · exact absurd ⟨rfl, rfl, rfl⟩ hne
    · have hne : a.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      rcases h with ⟨hnm, _⟩ | ⟨_, htail⟩
      · exact absurd hnm.1 hne
      · exact ih hmem hnd.2 htail

private theorem indInv_disj_kissat_bool :
    (aigIndInvModule.fns.map Fn.name).all
      (fun s => !(fullSpecs.map SpecEntry.name).elem s) = true := by
  t_kernel_rfl

private theorem indInv_disj_bb_cec_bool :
    (aigIndInvModule.fns.map Fn.name).all
      (fun s => !(bbCoreModule.fns.map Fn.name).elem s &&
                !(cecCoreModule.fns.map Fn.name).elem s) = true := by
  t_kernel_rfl

private theorem indInv_base_disjoint :
    ∀ s ∈ aigIndInvModule.fns.map Fn.name, s ∉ indInvBaseMod.names := by
  intro s hs hmem
  simp only [indInvBaseMod, indInvKbMod, Module.link, Module.names, kissatModule,
    List.map_nil, List.append_nil, List.map_append, List.mem_append] at hmem
  rcases hmem with (hK | hB) | hC
  · change s ∈ kissatModule.fns.map Fn.name at hK
    rw [← fullSpecs_names] at hK
    have hall := List.all_eq_true.mp indInv_disj_kissat_bool s hs
    have hel : (fullSpecs.map SpecEntry.name).elem s = true := List.elem_eq_true_of_mem hK
    rw [hel] at hall; cases hall
  · have hall := List.all_eq_true.mp indInv_disj_bb_cec_bool s hs
    have hel : (bbCoreModule.fns.map Fn.name).elem s = true := List.elem_eq_true_of_mem hB
    simp only [Bool.and_eq_true] at hall
    rw [hel] at hall; cases hall.1
  · have hall := List.all_eq_true.mp indInv_disj_bb_cec_bool s hs
    have hel : (cecCoreModule.fns.map Fn.name).elem s = true := List.elem_eq_true_of_mem hC
    simp only [Bool.and_eq_true] at hall
    rw [hel] at hall; cases hall.2

private theorem indInv_extern_sub :
    ∀ s ∈ aigIndInvModule.externs.map Extern.sig, s ∈ indInvBaseMod.sigs := by
  intro s hs
  rcases List.mem_singleton.mp hs with rfl
  change cecCheckBytesFn.sig ∈ indInvBaseMod.sigs
  exact List.mem_append_left _ (List.mem_map_of_mem cecCheckBytesFn_mem_base)

private theorem indInv_extern_ref :
    ∀ e ∈ aigIndInvModule.externs, ∀ xs m Q X,
      aigIndInvEnv e.name e.as e.rs xs m Q X →
      indInvBaseEnv e.name e.as e.rs xs m Q X := by
  intro e he xs m Q X h
  rcases List.mem_singleton.mp he with rfl
  change aigIndInvEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X at h
  change indInvBaseEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X
  let row : SpecEntry :=
    ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩
  have heff := ofTable_elim_nodup (e := row)
    (List.mem_of_getElem? (i := 27) (by rfl)) aigIndInvSpecs_nodup h
  dsimp only [row, SpecEntry.eff] at heff
  exact indInvBaseEnv_cecCheckBytesSpec heff

/-- Closed `ModuleOk` certificate for `aigIndInvLinkedMod` (`547` fns, `0` externs, `0` exits). -/
public theorem aigIndInvLinked_moduleOk : ModuleOk aigIndInvLinkedEnv aigIndInvLinkedMod :=
  ModuleOk.link indInvBase_moduleOk aigIndInv_moduleOk rfl rfl
    indInv_base_disjoint indInv_extern_sub indInv_extern_ref

/-- `aigIndInvFn` lies in `aigIndInvLinkedMod.fns`. -/
public theorem aigIndInvLinkedMod_fn_mem : aigIndInvFn ∈ aigIndInvLinkedMod.fns :=
  List.mem_append_right _ aigIndInvFn_mem

/-- Every function of `aigIndInvLinkedMod` is well-formed (`Fn.Wf`). -/
public theorem aigIndInvLinkedMod_wf : ∀ f ∈ aigIndInvLinkedMod.fns, Fn.Wf f :=
  fun _ hf => aigIndInvLinked_moduleOk.wf_mem hf

/-! ## 3. Closed Top-Level Unbounded Safety Soundness (`Func.wp`) -/

/-- Closed top-level WP soundness for `aiger_indinv_check_bytes` under
`Env.ofModule aigIndInvLinkedMod aigIndInvLinkedEnv` (`0` externs, `0` exits, `XPost := False`):
returns `20#64 | 0#64`, preserves AIGER and `INV1` memory, and `20#64` proves **Initiation**,
**Consecution**, **Safety**, and **unbounded sequential safety** `g.Safe ci.prop`
(`∀ k : Nat, ¬ g.BadReachableAt ci.prop k`). -/
public theorem aiger_indinv_linked_sound
    (aigPtr aigLen invPtr invLen workPtr workCap : BitVec 64)
    (aigBs invBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hA : aigBs.length = aigLen.toNat)
    (hI : invBs.length = invLen.toNat)
    (hW : workBs.length = workCap.toNat)
    (hm : (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs ⋆ R) m) :
    Func.wp (Env.ofModule aigIndInvLinkedMod aigIndInvLinkedEnv)
      aiger_indinv_check_bytes_body
      (aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = workCap.toNat ∧
          (res = indInvAccept64 ∨ res = indInvReject64) ∧
          (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs' ⋆ R) m' ∧
          (res = indInvAccept64 →
            ∃ (g : Aiger19) (ci : IndInv),
              parseAiger19 aigBs = some g ∧
              parseIndInv invBs g.base.L = some ci ∧
              ci.prop < g.badLits.size ∧
              IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
              g.Safe ci.prop))
      (fun _ _ _ _ => False) := by
  have hMod := aigIndInvLinked_moduleOk.ofModule
  have hmem := aigIndInvLinkedMod_fn_mem
  have hsig : aigIndInvFn.sig ∈ aigIndInvLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hmem)
  have hTop : aigIndInvEnv "aiger_indinv_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = workCap.toNat ∧
          (res = indInvAccept64 ∨ res = indInvReject64) ∧
          (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs' ⋆ R) m' ∧
          (res = indInvAccept64 →
            ∃ (g : Aiger19) (ci : IndInv),
              parseAiger19 aigBs = some g ∧
              parseIndInv invBs g.base.L = some ci ∧
              ci.prop < g.badLits.size ∧
              IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
              g.Safe ci.prop))
      (fun _ _ _ _ => False) := by
    refine Env.ofTable_of_mem (List.mem_of_getElem? (i := 26) (by rfl)) aigIndInvSpecs_nodup ?_
    refine ⟨aigBs, invBs, workBs, R, hA, hI, hW, hm, ?_⟩
    intro res workBs' m' hLen hRes hAcc hm'
    refine ⟨workBs', hLen, hRes, hm', fun hEq => ?_⟩
    obtain ⟨g, ci, p, hP, hCi, hProb, hMeq⟩ := hAcc hEq
    have hwf := parseAiger19_wf hP
    have hCiWf := parseIndInv_wf hCi
    have hProp := (IndInv.ok_iff.mp (IndInv.indInvProb_eq hProb).1).1
    obtain ⟨hInit, hConsec, hSafe, hAllSafe⟩ :=
      IndInv.indInvProb_miterEquiv_implies_all hwf hCiWf hProb hMeq
    exact ⟨g, ci, hP, hCi, hProp, hInit, hConsec, hSafe, hAllSafe⟩
  have hTopSig : aigIndInvFn.sig ∈ aigIndInvModule.fns.map Fn.sig :=
    List.mem_map_of_mem aigIndInvFn_mem
  exact hMod.wp_mem hmem ⟨hsig, Env.linkUnion_inr hTopSig hTop⟩

/-- Corollary: `20#64` also proves the `k = 1` `k`-induction monitor theorem (`TraceEquiv` between
`g.monitor ci.prop` and `zeroCirc g.base.I`). -/
public theorem aiger_indinv_linked_kInduction
    (aigPtr aigLen invPtr invLen workPtr workCap : BitVec 64)
    (aigBs invBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hA : aigBs.length = aigLen.toNat)
    (hI : invBs.length = invLen.toNat)
    (hW : workBs.length = workCap.toNat)
    (hm : (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs ⋆ R) m) :
    Func.wp (Env.ofModule aigIndInvLinkedMod aigIndInvLinkedEnv)
      aiger_indinv_check_bytes_body
      (aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ()) m
      (fun (res, ()) _ =>
        res = indInvAccept64 →
          ∃ (g : Aiger19) (ci : IndInv),
            parseAiger19 aigBs = some g ∧
            parseIndInv invBs g.base.L = some ci ∧
            TraceEquiv (g.monitor ci.prop) (zeroCirc g.base.I) rfl rfl (fun _ _ => True))
      (fun _ _ _ _ => False) := by
  refine wp_mono (fun (res, ()) _ h => ?_) (fun _ _ _ _ h => h)
    (aiger_indinv_check_bytes_body Val Cont
      (aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ())) m
    (aiger_indinv_linked_sound aigPtr aigLen invPtr invLen workPtr workCap aigBs invBs workBs R m
      hA hI hW hm)
  intro hEq
  obtain ⟨_, _, _, _, hAcc⟩ := h
  obtain ⟨g, ci, hP, hCi, hProp, hInit, hConsec, hSafe, _⟩ := hAcc hEq
  have hK := indInv_implies_kInduction_monitor hProp hInit hConsec hSafe
  exact ⟨g, ci, hP, hCi, hK.2.2⟩

/-! ## 4. Direct Zero-Wrapper Base-0 `FastInterp` Integration (`Verified6` + `Pack64`) -/

/-- Canonical base-0 postcondition for `aiger_indinv_check_bytes` at `(0, l1, l1, l2, l1+l2, n)`. -/
@[expose] public def AigIndInvBase0Post (aigBs invBs : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  (r = indInvAccept64 ∨ r = indInvReject64) ∧
  (r = indInvAccept64 →
    ∃ (g : Aiger19) (ci : IndInv),
      parseAiger19 aigBs = some g ∧
      parseIndInv invBs g.base.L = some ci ∧
      ci.prop < g.badLits.size ∧
      IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
      g.Safe ci.prop) ∧
  (∃ workBs' : List UInt8, workBs'.length = n ∧
    (bytesMem p1 aigBs ⋆ bytesMem (p2 aigBs.length) invBs ⋆
      bytesMem (po aigBs.length invBs.length) workBs') m')

/-- Direct zero-wrapper `Spec6At` contract for `aigIndInvLinkedMod` at base `0`. -/
public theorem aigIndInv_spec6At :
    Spec6At aigIndInvLinkedEnv aigIndInvLinkedMod aigIndInvFn
      (fun _ _ _ => True) AigIndInvBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun aigBs invBs n _ hfit => ?_⟩
  have hAt : bytesMem 0#64 (aigBs ++ invBs ++ List.replicate n 0)
      ((aigBs ++ invBs ++ List.replicate n 0).At 0#64) := by
    rw [bytesMem_eq_At _ _ (by simp; omega)]
  rw [bytesMem_append, bytesMem_append] at hAt
  have h1 : (0#64 : BitVec 64) + BitVec.ofNat 64 aigBs.length = p2 aigBs.length :=
    BitVec.zero_add _
  have h2 : (0#64 : BitVec 64) + BitVec.ofNat 64 (aigBs ++ invBs).length =
      po aigBs.length invBs.length := by
    rw [BitVec.zero_add, List.length_append]; rfl
  rw [h1, h2] at hAt
  have hreg : (bytesMem p1 aigBs ⋆ bytesMem (p2 aigBs.length) invBs ⋆
      bytesMem (po aigBs.length invBs.length) (List.replicate n 0) ⋆ emp)
      ((aigBs ++ invBs ++ List.replicate n 0).At 0#64) := by
    simpa [p1, sep_emp] using hAt
  have hA : aigBs.length = (p2 aigBs.length).toNat := by
    rw [p2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hI : invBs.length = (BitVec.ofNat 64 invBs.length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hW : (List.replicate n (0 : UInt8)).length = (BitVec.ofNat 64 n).toNat := by
    rw [List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwp := aiger_indinv_linked_sound p1 (p2 aigBs.length) (p2 aigBs.length)
    (BitVec.ofNat 64 invBs.length) (po aigBs.length invBs.length) (BitVec.ofNat 64 n)
    aigBs invBs (List.replicate n 0) emp ((aigBs ++ invBs ++ List.replicate n 0).At 0#64)
    hA hI hW hreg
  refine wp_mono (fun r m' h => ?_) (fun _ _ _ _ h => h) _ _ hwp
  rcases r with ⟨r, ⟨⟩⟩
  obtain ⟨workBs', hWL, hRes, hm', hAcc⟩ := h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hWL
  rw [sep_emp] at hm'
  exact ⟨hRes, hAcc, workBs', hWL, hm'⟩

/-- Runtime-compiled `Verified6` bundle for `aigIndInvLinkedMod` (`547` fns, `0` kernel compile). -/
@[expose] public def aigIndInv_verified6 {P : Prog}
    (hc : FastInterp.compile aigIndInvLinkedMod = .ok P) : Verified6 :=
  Verified6.ofSpec aigIndInvLinked_moduleOk aigIndInvLinkedMod_noExterns
    aigIndInvLinkedMod_fn_mem aigIndInv_spec6At hc

/-- End-to-end unbounded safety soundness of `runFastInterpRc` on `aigIndInv_verified6 hc`:
if execution returns `20`, the AIGER 1.9 circuit is safe for ALL clock cycles `k : Nat`. -/
public theorem aigIndInv_runFastInterpRc_sound {P : Prog}
    (hc : FastInterp.compile aigIndInvLinkedMod = .ok P)
    (aig inv : ByteArray) (n : Nat) (hFit : aig.size + inv.size + n < USize.size)
    (h20 : runFastInterpRc (aigIndInv_verified6 hc) aig inv n trivial hFit = 20) :
    ∃ (g : Aiger19) (ci : IndInv),
      parseAiger19 aig.data.toList = some g ∧
      parseIndInv inv.data.toList g.base.L = some ci ∧
      IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
      g.Safe ci.prop := by
  obtain ⟨_, _, _, _, _, hAcc, _⟩ :=
    runFastInterpRc_post (aigIndInv_verified6 hc) aig inv n trivial hFit
  obtain ⟨g, ci, hP, hCi, _, hI, hC, hS, hAll⟩ := hAcc (congrArg UInt64.toBitVec h20)
  exact ⟨g, ci, hP, hCi, hI, hC, hS, hAll⟩

/-- End-to-end unbounded safety soundness of `runFastInterpPackedRc` on fused `aigIndInv_verified6`
(or any packed `pp`): returning `20` guarantees unbounded sequential safety `g.Safe ci.prop`. -/
public theorem aigIndInv_runFastInterpPackedRc_sound {P : Prog}
    (hc : FastInterp.compile aigIndInvLinkedMod = .ok P)
    (pp : PackedProg) (aig inv : ByteArray) (n : Nat)
    (hFit : aig.size + inv.size + n < USize.size)
    (h20 : runFastInterpPackedRc (aigIndInv_verified6 hc).fuse pp aig inv n trivial hFit = 20) :
    ∃ (g : Aiger19) (ci : IndInv),
      parseAiger19 aig.data.toList = some g ∧
      parseIndInv inv.data.toList g.base.L = some ci ∧
      IndInvInit g ci ∧ IndInvConsec g ci ∧ IndInvSafety g ci ∧
      g.Safe ci.prop := by
  obtain ⟨_, _, _, _, _, hAcc, _⟩ :=
    runFastInterpPackedRc_post (aigIndInv_verified6 hc).fuse pp aig inv n trivial hFit
  obtain ⟨g, ci, hP, hCi, _, hI, hC, hS, hAll⟩ := hAcc (congrArg UInt64.toBitVec h20)
  exact ⟨g, ci, hP, hCi, hI, hC, hS, hAll⟩

end LeanQbe.T.Examples.Cec.IndInv.Link

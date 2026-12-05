/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_bytes
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Bmc.Src.Module
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Core
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Stages
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterA
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Parse19
import LeanQbe.T.Examples.Cec.Witness.Proofs.InitLayout
import LeanQbe.T.Examples.Cec.Witness.Proofs.LoadAig
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Common
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Init
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Emit
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Frame
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Build

/-!
# AIGER 1.9 `k`-Step BMC Module Composition (`Cec/Bmc/Proofs/Full.lean`)

Proves:
- `aig_bmc_wp`: FrameCalc V2 WP soundness for `aig_bmc` against `aigBmcSpec` (given
  `bmc_build` and the extern `cec_check_bytes`).
- `aigBmcSpecs` & `aigBmcEnv`: canonical `25`-row table (`24` own fns + extern
  `cec_check_bytes`).
- `aigBmc_moduleOk : ModuleOk aigBmcEnv aigBmcModule`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs.Full

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
open LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Proofs

/-! ## 1. `aig_bmc_wp` -/

/-- FrameCalc V2 WP soundness for `aig_bmc`. -/
public theorem aig_bmc_wp (Γ : Env)
    (hBuild : Γ.Has "bmc_build" bmcBuildSpec)
    (hCheck : Γ.Has "cec_check_bytes" cecCheckBytesSpec) :
    ∀ xs m Q X, aigBmcSpec xs m Q X → Func.wp Γ aig_bmc_body xs m Q X := by
  rintro ⟨descPtr, hintsPtr, hintsLen, ⟨⟩⟩ m Q X
    ⟨d, aigBs, hintsBs, workBs, R, hDescNz, hA, hH, hW, hm, hQ⟩
  simp only [bmcDescMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    ftactic =>
      have hmB : (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.work_ptr workBs ⋆
          (bytesMem hintsPtr hintsBs ⋆ R)) m := by
        rw [bmcDescMem_eq_At]; framecalc using hm
      apply wp_call_of_spec; apply hBuild
      dsimp only [vals, Arg.val]
      refine ⟨d, aigBs, workBs, bytesMem hintsPtr hintsBs ⋆ R, hDescNz, hA, hW, hmB, ?_⟩
      intro ok pp pl m1 hF hT
      cases ok
      · obtain ⟨workBs', hW', hm1⟩ := hF rfl
        rw [bmcDescMem_eq_At] at hm1
        sym =>
          fsteps
          ftactic =>
            exact hQ 0#64 workBs' m1 hW' (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
              (fun h => absurd h (by decide)) (by framecalc using hm1)
      · obtain ⟨g, p, pre, post, hP, hProb, hPl, hPp, hLen, hFit, hm1⟩ := hT rfl
        have hwf := parseAiger19_wf hP
        have hRound := parseCecProb_encodeCecProbOf (bmcProb_wf hwf hProb)
        have hPreLe : pre.length ≤ d.work_cap.toNat := by omega
        have hppN : pp.toNat = d.work_ptr.toNat + pre.length := by
          rw [hPp, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pre.length < 2 ^ 64)]
          omega
        have hplEq : pl = BitVec.ofNat 64 (encodeCecProbOf p).length := by
          apply BitVec.eq_of_toNat_eq; rw [hPl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hEnd : pp + pl = d.work_ptr + BitVec.ofNat 64 (pre ++ encodeCecProbOf p).length := by
          rw [hPp, hplEq, List.length_append, BitVec.add_assoc, BitVec.ofNat_add]
        have hJoin : (bytesMem d.work_ptr pre ⋆ bytesMem pp (encodeCecProbOf p) ⋆
            bytesMem (pp + pl) post) = bytesMem d.work_ptr (pre ++ encodeCecProbOf p ++ post) := by
          rw [bytesMem_join hPp, bytesMem_join hEnd]
        rw [bmcDescMem_eq_At] at hm1
        sym =>
          fsteps
          · ftactic =>
              refine hQ 0#64 (pre ++ encodeCecProbOf p ++ post) m1 (by simp; omega)
                (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
                (fun h => absurd h (by decide)) ?_
              rw [← hJoin] at *
              framecalc using hm1
          · ftactic =>
              have h8 : (8 : BitVec 64).toNat = 8 := rfl
              rw [h8, hppN, hPl] at hc
              have hPostGt : 8 < post.length := by omega
              have hEL : (pre ++ encodeCecProbOf p).length =
                  pre.length + (encodeCecProbOf p).length := List.length_append
              have hE64 : pp + pl = BitVec.ofNat 64
                  (d.work_ptr.toNat + (pre ++ encodeCecProbOf p).length) := by
                rw [hEnd]; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
              have hENat : d.work_ptr.toNat + (pre ++ encodeCecProbOf p).length + 7 < 2 ^ 64 := by
                omega
              have hCw : (pp + pl + 7 &&& 18446744073709551608) = BitVec.ofNat 64
                  (align8Nat (d.work_ptr.toNat + (pre ++ encodeCecProbOf p).length)) := by
                rw [hE64]; exact align8_bv64 _ hENat
              have hA1 := align8Nat_le (d.work_ptr.toNat + (pre ++ encodeCecProbOf p).length)
              have hA2 := align8Nat_le_add7 (d.work_ptr.toNat + (pre ++ encodeCecProbOf p).length)
              let padN := align8Nat (d.work_ptr.toNat + (pre ++ encodeCecProbOf p).length) -
                (d.work_ptr.toNat + (pre ++ encodeCecProbOf p).length)
              have hPadLe : padN ≤ post.length := by omega
              have hSplit := bytesMem_split (pp + pl) post hPadLe
              have hCwEq : pp + pl + BitVec.ofNat 64 padN = BitVec.ofNat 64
                  (align8Nat (d.work_ptr.toNat + (pre ++ encodeCecProbOf p).length)) := by
                rw [hE64, ← BitVec.ofNat_add]; congr 1; omega
              have hRestLen : (post.drop padN).length = (d.work_ptr + d.work_cap - BitVec.ofNat 64
                  (align8Nat (d.work_ptr.toNat + (pre ++ encodeCecProbOf p).length))).toNat := by
                rw [List.length_drop, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : align8Nat (d.work_ptr.toNat +
                    (pre ++ encodeCecProbOf p).length) < 2 ^ 64)]
                omega
              rw [hCw]
              rw [hSplit, hCwEq] at hm1
              apply wp_call_of_spec; apply hCheck
              dsimp only [vals, Arg.val]
              refine ⟨encodeCecProbOf p, hintsBs, post.drop padN,
                bytesMem d.work_ptr pre ⋆ bytesMem (pp + pl) (post.take padN) ⋆
                  Eq ((toBmcDesc d).toBytes.At descPtr) ⋆ bytesMem d.aig_ptr aigBs ⋆ R,
                hPl.symm, hH, hRestLen, by framecalc using hm1, ?_⟩
              intro resC rest' m2 hRest' hResC hAcc hSat hm2
              rw [wp_ret]
              have hPadL : (post.take padN).length = padN := by
                simp only [List.length_take]; omega
              have hCw' : BitVec.ofNat 64 (align8Nat (d.work_ptr.toNat +
                  (pre ++ encodeCecProbOf p).length)) =
                  pp + pl + BitVec.ofNat 64 (post.take padN).length := by
                rw [hPadL, hCwEq]
              refine hQ resC (pre ++ encodeCecProbOf p ++ (post.take padN ++ rest')) m2 ?_ hResC
                ?_ ?_ ?_
              · rw [List.length_append, List.length_append, List.length_append, hPadL, hRest',
                  ← hRestLen, List.length_drop]
                omega
              · intro hEq
                obtain ⟨p', hP', hMeq⟩ := hAcc hEq
                rw [hRound, Option.some.injEq] at hP'
                subst hP'
                exact ⟨g, p, hP, hProb, hMeq⟩
              · intro hEq
                obtain ⟨p', hP', hMne⟩ := hSat hEq
                rw [hRound, Option.some.injEq] at hP'
                subst hP'
                exact ⟨g, p, hP, hProb, hMne⟩
              · rw [← bytesMem_join (a := d.work_ptr) (xs := pre ++ encodeCecProbOf p) hEnd,
                  ← bytesMem_join (a := d.work_ptr) (xs := pre) hPp,
                  ← bytesMem_join (a := pp + pl) (xs := post.take padN) hCw']
                framecalc using hm2

/-! ## 2. Canonical `25`-Row Specification Table & `ModuleOk` -/

/-- Own `24`-row specification table matching `aigBmcModule.fns` 1-to-1. -/
@[expose] public def aigBmcOwnSpecs : List SpecEntry :=
  [ ⟨"fd_pch", [i64, i64, i64, i8], [.bool, i64], fdPchSpec, true⟩
  , ⟨"fd_pnum", [i64, i64, i64], [.bool, i64, i32], fdPnumSpec, true⟩
  , ⟨"fd_pvarint", [i64, i64, i64], [.bool, i64, i32], fdPvarintSpec, true⟩
  , ⟨"fd19_hdr_tail", [i64, i64, i64, i32], [.bool, i64, i32], fd19HdrTailSpec, true⟩
  , ⟨"fd19_skip_lits", [i64, i64, i64, i64, i32], [.bool, i64], fd19SkipLitsSpec, true⟩
  , ⟨"fd19_sum_sizes", [i64, i64, i64, i32], [.bool, i64, i64], fd19SumSizesSpec, true⟩
  , ⟨"wc_init", [i64], [i64], wcInitSpec, true⟩
  , ⟨"wc_parse_hdr", [i64], [.bool], wcParseHdrSpec, true⟩
  , ⟨"wc_layout", [i64], [.bool], wcLayoutSpec, true⟩
  , ⟨"wc_load_latches", [i64], [.bool], wcLoadLatchesSpec, true⟩
  , ⟨"wc_load_lits", [i64, i64, i32], [.bool], wcLoadLitsSpec, true⟩
  , ⟨"wc_skip_jf", [i64], [.bool], wcSkipJfSpec, true⟩
  , ⟨"wc_load_ands", [i64], [.bool], wcLoadAndsSpec, true⟩
  , ⟨"wc_load_aiger", [i64], [.bool], wcLoadAigerSpec, true⟩
  , ⟨"bmc_init", [i64], [i64], bmcInitSpec, true⟩
  , ⟨"bmc_setup", [i64, i64], [i64], bmcSetupSpec, true⟩
  , ⟨"bmc_lmap0", [i64, i64], [], bmcLmap0Spec, true⟩
  , ⟨"bmc_remap", [i64, i64, i32, i32, i32], [i32], bmcRemapSpec, true⟩
  , ⟨"bmc_emit_ands", [i64, i64, i32, i32, i64], [], bmcEmitAndsSpec, true⟩
  , ⟨"bmc_emit_guard", [i64, i64, i64, i32, i32, i32], [i32], bmcEmitGuardSpec, true⟩
  , ⟨"bmc_advance", [i64, i64, i32, i32, i64], [], bmcAdvanceSpec, true⟩
  , ⟨"bmc_frame", [i64, i64, i32, i32, i64, i64], [i32], bmcFrameSpec, true⟩
  , ⟨"bmc_build", [i64], [.bool, i64, i64], bmcBuildSpec, true⟩
  , ⟨"aig_bmc", [i64, i64, i64], [i64], aigBmcSpec, true⟩ ]

/-- Full `25`-row canonical table for `aigBmcModule` (`24` own + extern `cec_check_bytes`). -/
@[expose] public def aigBmcSpecs : List SpecEntry :=
  aigBmcOwnSpecs ++
    [ ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩ ]

/-- Canonical `Env` for `aigBmcModule`. -/
@[expose] public def aigBmcEnv : Env := Env.ofTable aigBmcSpecs

public theorem aigBmcSpecs_nodup : (aigBmcSpecs.map SpecEntry.name).Nodup := by
  decide

private theorem bmc_has_at {Γ : Env} (hSat : Γ.Sat aigBmcSpecs)
    (i : Nat) {n : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : aigBmcSpecs[i]? = some ⟨n, as, rs, S, true⟩ := by rfl)
    (hX : Spec.XFree S := by xfree) :
    Γ.Has n S :=
  hSat.has (List.mem_of_getElem? hi) hX

private theorem tableImpl_append_trailing {Γ : Env} :
    ∀ {fs : List Fn} {r₁ r₂ : List SpecEntry},
      fs.length = r₁.length → TableImpl Γ fs r₁ → TableImpl Γ fs (r₁ ++ r₂)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, ⟨h, t⟩ =>
    ⟨h, tableImpl_append_trailing (Nat.succ.inj hl) t⟩

private theorem aigBmc_ownImpl :
    TableImpl aigBmcEnv aigBmcModule.fns aigBmcOwnSpecs := by
  have hSat : aigBmcEnv.Sat aigBmcSpecs := Env.Sat.ofTable_self aigBmcSpecs_nodup
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, fd_pch_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pnum_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pvarint_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_hdr_tail_wp aigBmcEnv
        (bmc_has_at hSat 0) (bmc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_skip_lits_wp aigBmcEnv
        (bmc_has_at hSat 0) (bmc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_sum_sizes_wp aigBmcEnv
        (bmc_has_at hSat 0) (bmc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_init_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_parse_hdr_wp aigBmcEnv
        (bmc_has_at hSat 0) (bmc_has_at hSat 1) (bmc_has_at hSat 3)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_layout_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_latches_wp aigBmcEnv
        (bmc_has_at hSat 0) (bmc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_lits_wp aigBmcEnv
        (bmc_has_at hSat 0) (bmc_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_skip_jf_wp aigBmcEnv
        (bmc_has_at hSat 5) (bmc_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_ands_wp aigBmcEnv (bmc_has_at hSat 2)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_aiger_wp aigBmcEnv
        (bmc_has_at hSat 9) (bmc_has_at hSat 10) (bmc_has_at hSat 4)
        (bmc_has_at hSat 11) (bmc_has_at hSat 12)⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_init_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_setup_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_lmap0_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_remap_wp aigBmcEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_emit_ands_wp aigBmcEnv (bmc_has_at hSat 17)⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_emit_guard_wp aigBmcEnv (bmc_has_at hSat 17)⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_advance_wp aigBmcEnv (bmc_has_at hSat 17)⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_frame_wp aigBmcEnv
        (bmc_has_at hSat 18) (bmc_has_at hSat 19) (bmc_has_at hSat 20)⟩
    , ⟨⟨rfl, rfl, rfl⟩, bmc_build_wp aigBmcEnv
        (bmc_has_at hSat 14) (bmc_has_at hSat 7) (bmc_has_at hSat 8) (bmc_has_at hSat 13)
        (bmc_has_at hSat 15) (bmc_has_at hSat 16) (bmc_has_at hSat 21)⟩
    , ⟨⟨rfl, rfl, rfl⟩, aig_bmc_wp aigBmcEnv (bmc_has_at hSat 22) (bmc_has_at hSat 24)⟩
    , trivial ⟩

/-- All `24` C0 functions of `aigBmcModule` implement `aigBmcSpecs`. -/
public theorem aigBmc_tableImpl : TableImpl aigBmcEnv aigBmcModule.fns aigBmcSpecs :=
  tableImpl_append_trailing (show aigBmcModule.fns.length = aigBmcOwnSpecs.length from rfl)
    aigBmc_ownImpl

private theorem aigBmcModule_fns_nodup : (aigBmcModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic aigBmcModule_checkAcyclic

/-- Closed-to-extern `ModuleOk` certificate for `aigBmcModule` (sole extern
`cec_check_bytes`). -/
public theorem aigBmc_moduleOk : ModuleOk aigBmcEnv aigBmcModule :=
  Module.moduleOk_of_checkAcyclic aigBmcModule_checkAcyclic aigBmcFns_wf
    (Env.ofTable_sound aigBmcModule_fns_nodup aigBmc_tableImpl)

/-- Top-level `Fn` of `aig_bmc` (last slot of `aigBmcModule.fns`). -/
@[expose] public def aigBmcFn : Fn :=
  ⟨"aig_bmc", [i64, i64, i64], [i64], aig_bmc_body⟩

public theorem aigBmcModule_fns_split :
    aigBmcModule.fns = aigBmcBuildFns ++ [aigBmcFn] := rfl

public theorem aigBmcFn_mem : aigBmcFn ∈ aigBmcModule.fns := by
  rw [aigBmcModule_fns_split]; exact List.mem_append_right _ List.mem_cons_self

end LeanQbe.T.Examples.Cec.Bmc.Proofs.Full

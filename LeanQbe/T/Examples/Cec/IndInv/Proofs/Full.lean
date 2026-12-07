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
public import LeanQbe.T.Examples.Cec.IndInv.Src.Module
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Core
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Stages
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
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Common
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Scan
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Emit
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Build

/-!
# Inductive-Invariant Checker Module Composition (`Cec/IndInv/Proofs/Full.lean`)

Proves:
- `aiger_indinv_check_bytes_wp`: FrameCalc V2 WP soundness for `aiger_indinv_check_bytes` against
  `aigerIndInvCheckBytesSpec` (given `ii_build` and the sole extern `cec_check_bytes`).
- `aigIndInvSpecs` & `aigIndInvEnv`: canonical `28`-row table (`27` own fns + extern
  `cec_check_bytes`).
- `aigIndInv_moduleOk : ModuleOk aigIndInvEnv aigIndInvModule`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.IndInv.Proofs.Full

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
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Src.Module
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Proofs

/-! ## 1. `aiger_indinv_check_bytes_wp` -/

/-- FrameCalc V2 WP soundness for `aiger_indinv_check_bytes`. -/
public theorem aiger_indinv_check_bytes_wp (Γ : Env)
    (hBuild : Γ.Has "ii_build" iiBuildSpec)
    (hCheck : Γ.Has "cec_check_bytes" cecCheckBytesSpec) :
    ∀ xs m Q X, aigerIndInvCheckBytesSpec xs m Q X →
      Func.wp Γ aiger_indinv_check_bytes_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨aigBs, invBs, workBs, R, hA, hI, hW, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hBuild
      dsimp only [vals, Arg.val]
      refine ⟨aigBs, invBs, workBs, R, hA, hI, hW, hm, ?_⟩
      intro ok pp pl m1 hF hT
      cases ok
      · obtain ⟨workBs', hW', hm1⟩ := hF rfl
        sym =>
          fsteps
          ftactic =>
            exact hQ 0#64 workBs' m1 hW' (Or.inr rfl) (fun h => absurd h (by decide)) hm1
      · obtain ⟨g, ci, p, pre, post, hP, hCi, hProb, hPl, hPp, hLen, hFit, hm1⟩ := hT rfl
        have hwf := parseAiger19_wf hP
        have hCiWf := parseIndInv_wf hCi
        have hRound := parseCecProb_encodeCecProbOf (IndInv.indInvProb_wf hwf hCiWf hProb)
        have hPreLe : pre.length ≤ workCap.toNat := by omega
        have hppN : pp.toNat = workPtr.toNat + pre.length := by
          rw [hPp, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pre.length < 2 ^ 64)]
          omega
        have hplEq : pl = BitVec.ofNat 64 (encodeCecProbOf p).length := by
          apply BitVec.eq_of_toNat_eq
          rw [hPl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hEnd : pp + pl = workPtr + BitVec.ofNat 64 (pre ++ encodeCecProbOf p).length := by
          rw [hPp, hplEq, List.length_append, BitVec.add_assoc, BitVec.ofNat_add]
        have hJoin : (bytesMem workPtr pre ⋆ bytesMem pp (encodeCecProbOf p) ⋆
            bytesMem (pp + pl) post) =
            bytesMem workPtr (pre ++ encodeCecProbOf p ++ post) := by
          rw [bytesMem_join hPp, bytesMem_join hEnd]
        sym =>
          fsteps
          · ftactic =>
              refine hQ 0#64 (pre ++ encodeCecProbOf p ++ post) m1 (by simp; omega)
                (Or.inr rfl) (fun h => absurd h (by decide)) ?_
              rw [← hJoin] at *
              framecalc using hm1
          · ftactic =>
              have h8 : (8 : BitVec 64).toNat = 8 := rfl
              rw [h8, hppN, hPl] at hc
              have hPostGt : 8 < post.length := by omega
              have hEL : (pre ++ encodeCecProbOf p).length =
                  pre.length + (encodeCecProbOf p).length := List.length_append
              have hE64 : pp + pl = BitVec.ofNat 64
                  (workPtr.toNat + (pre ++ encodeCecProbOf p).length) := by
                rw [hEnd]; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
              have hENat : workPtr.toNat + (pre ++ encodeCecProbOf p).length + 7 < 2 ^ 64 := by
                omega
              have hCw : (pp + pl + 7 &&& 18446744073709551608) = BitVec.ofNat 64
                  (align8Nat (workPtr.toNat + (pre ++ encodeCecProbOf p).length)) := by
                rw [hE64]; exact align8_bv64 _ hENat
              have hA1 := align8Nat_le (workPtr.toNat + (pre ++ encodeCecProbOf p).length)
              have hA2 := align8Nat_le_add7 (workPtr.toNat + (pre ++ encodeCecProbOf p).length)
              let padN := align8Nat (workPtr.toNat + (pre ++ encodeCecProbOf p).length) -
                (workPtr.toNat + (pre ++ encodeCecProbOf p).length)
              have hPadLe : padN ≤ post.length := by omega
              have hSplit := bytesMem_split (pp + pl) post hPadLe
              have hCwEq : pp + pl + BitVec.ofNat 64 padN = BitVec.ofNat 64
                  (align8Nat (workPtr.toNat + (pre ++ encodeCecProbOf p).length)) := by
                rw [hE64, ← BitVec.ofNat_add]; congr 1; omega
              have hRestLen : (post.drop padN).length = (workPtr + workCap - BitVec.ofNat 64
                  (align8Nat (workPtr.toNat + (pre ++ encodeCecProbOf p).length))).toNat := by
                rw [List.length_drop, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : align8Nat (workPtr.toNat +
                    (pre ++ encodeCecProbOf p).length) < 2 ^ 64)]
                omega
              rw [hCw]
              rw [hSplit, hCwEq] at hm1
              apply wp_call_of_spec; apply hCheck
              dsimp only [vals, Arg.val]
              refine ⟨encodeCecProbOf p, [], post.drop padN,
                bytesMem workPtr pre ⋆ bytesMem (pp + pl) (post.take padN) ⋆
                  bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ R,
                hPl.symm, rfl, hRestLen,
                by rw [bytesMem_nil, Std.ExtHashMap.sep_emp]; framecalc using hm1, ?_⟩
              intro resC rest' m2 hRest' _ hAcc _ hm2
              rw [bytesMem_nil, Std.ExtHashMap.sep_emp] at hm2
              have hPadL : (post.take padN).length = padN := by
                simp only [List.length_take]; omega
              have hCw' : BitVec.ofNat 64 (align8Nat (workPtr.toNat +
                  (pre ++ encodeCecProbOf p).length)) =
                  pp + pl + BitVec.ofNat 64 (post.take padN).length := by
                rw [hPadL, hCwEq]
              have hm2' : (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆
                  bytesMem workPtr (pre ++ encodeCecProbOf p ++ (post.take padN ++ rest')) ⋆ R)
                  m2 := by
                rw [← bytesMem_join (a := workPtr) (xs := pre ++ encodeCecProbOf p) hEnd,
                  ← bytesMem_join (a := workPtr) (xs := pre) hPp,
                  ← bytesMem_join (a := pp + pl) (xs := post.take padN) hCw']
                framecalc using hm2
              have hTotL : (pre ++ encodeCecProbOf p ++ (post.take padN ++ rest')).length =
                  workCap.toNat := by
                rw [List.length_append, List.length_append, List.length_append, hPadL, hRest',
                  ← hRestLen, List.length_drop]
                omega
              sym =>
                fsteps
                · ftactic =>
                    refine hQ 20#64 (pre ++ encodeCecProbOf p ++ (post.take padN ++ rest')) m2
                      hTotL (Or.inl rfl) (fun _ => ?_) hm2'
                    obtain ⟨p', hP', hMeq⟩ := hAcc ‹resC = 20#64›
                    rw [hRound, Option.some.injEq] at hP'
                    subst hP'
                    exact ⟨g, ci, p, hP, hCi, hProb, hMeq⟩
                · ftactic =>
                    exact hQ 0#64 (pre ++ encodeCecProbOf p ++ (post.take padN ++ rest')) m2
                      hTotL (Or.inr rfl) (fun h => absurd h (by decide)) hm2'

/-! ## 2. Canonical `28`-Row Specification Table & `ModuleOk` -/

/-- Own `27`-row specification table matching `aigIndInvModule.fns` 1-to-1. -/
@[expose] public def aigIndInvOwnSpecs : List SpecEntry :=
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
  , ⟨"ii_rd32", [i64, i64], [i32], iiRd32Spec, true⟩
  , ⟨"ii_init", [i64, i64, i64, i64, i64, i64], [i64], iiInitSpec, true⟩
  , ⟨"ii_scan_clause", [i64, i64, i32], [.bool], iiScanClauseSpec, true⟩
  , ⟨"ii_scan_inv", [i64, i32], [.bool, i64], iiScanInvSpec, true⟩
  , ⟨"ii_setup", [i64], [i64], iiSetupSpec, true⟩
  , ⟨"ii_copy_ands", [i64, i64], [], iiCopyAndsSpec, true⟩
  , ⟨"ii_emit_cur_clause", [i64, i64, i64, i32, i32], [i32], iiEmitCurClauseSpec, true⟩
  , ⟨"ii_emit_cur_inv", [i64, i64, i32], [i32, i32], iiEmitCurInvSpec, true⟩
  , ⟨"ii_emit_cons_bad", [i64, i64, i32, i32], [i32, i32], iiEmitConsBadSpec, true⟩
  , ⟨"ii_emit_nxt_clause", [i64, i64, i64, i32, i32, i32], [i32], iiEmitNxtClauseSpec, true⟩
  , ⟨"ii_emit_nxt_inv", [i64, i64, i32, i32], [], iiEmitNxtInvSpec, true⟩
  , ⟨"ii_build", [i64, i64, i64, i64, i64, i64], [.bool, i64, i64], iiBuildSpec, true⟩
  , ⟨"aiger_indinv_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      aigerIndInvCheckBytesSpec, true⟩ ]

/-- Full `28`-row canonical table for `aigIndInvModule` (`27` own + extern `cec_check_bytes`). -/
@[expose] public def aigIndInvSpecs : List SpecEntry :=
  aigIndInvOwnSpecs ++
    [ ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩ ]

/-- Canonical `Env` for `aigIndInvModule`. -/
@[expose] public def aigIndInvEnv : Env := Env.ofTable aigIndInvSpecs

public theorem aigIndInvSpecs_nodup : (aigIndInvSpecs.map SpecEntry.name).Nodup := by
  decide

private theorem ii_has_at {Γ : Env} (hSat : Γ.Sat aigIndInvSpecs)
    (i : Nat) {n : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : aigIndInvSpecs[i]? = some ⟨n, as, rs, S, true⟩ := by rfl)
    (hX : Spec.XFree S := by xfree) :
    Γ.Has n S :=
  hSat.has (List.mem_of_getElem? hi) hX

private theorem tableImpl_append_trailing_ii {Γ : Env} :
    ∀ {fs : List Fn} {r₁ r₂ : List SpecEntry},
      fs.length = r₁.length → TableImpl Γ fs r₁ → TableImpl Γ fs (r₁ ++ r₂)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, ⟨h, t⟩ =>
    ⟨h, tableImpl_append_trailing_ii (Nat.succ.inj hl) t⟩

private theorem aigIndInv_ownImpl :
    TableImpl aigIndInvEnv aigIndInvModule.fns aigIndInvOwnSpecs := by
  have hSat : aigIndInvEnv.Sat aigIndInvSpecs := Env.Sat.ofTable_self aigIndInvSpecs_nodup
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, fd_pch_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pnum_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd_pvarint_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_hdr_tail_wp aigIndInvEnv
        (ii_has_at hSat 0) (ii_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_skip_lits_wp aigIndInvEnv
        (ii_has_at hSat 0) (ii_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, fd19_sum_sizes_wp aigIndInvEnv
        (ii_has_at hSat 0) (ii_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_init_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_parse_hdr_wp aigIndInvEnv
        (ii_has_at hSat 0) (ii_has_at hSat 1) (ii_has_at hSat 3)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_layout_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_latches_wp aigIndInvEnv
        (ii_has_at hSat 0) (ii_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_lits_wp aigIndInvEnv
        (ii_has_at hSat 0) (ii_has_at hSat 1)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_skip_jf_wp aigIndInvEnv
        (ii_has_at hSat 5) (ii_has_at hSat 4)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_ands_wp aigIndInvEnv (ii_has_at hSat 2)⟩
    , ⟨⟨rfl, rfl, rfl⟩, wc_load_aiger_wp aigIndInvEnv
        (ii_has_at hSat 9) (ii_has_at hSat 10) (ii_has_at hSat 4)
        (ii_has_at hSat 11) (ii_has_at hSat 12)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_rd32_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_init_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_scan_clause_wp aigIndInvEnv (ii_has_at hSat 14)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_scan_inv_wp aigIndInvEnv (ii_has_at hSat 14) (ii_has_at hSat 16)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_setup_wp aigIndInvEnv (ii_has_at hSat 14) (ii_has_at hSat 17)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_copy_ands_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_cur_clause_wp aigIndInvEnv (ii_has_at hSat 14)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_cur_inv_wp aigIndInvEnv (ii_has_at hSat 14) (ii_has_at hSat 20)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_cons_bad_wp aigIndInvEnv⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_nxt_clause_wp aigIndInvEnv (ii_has_at hSat 14)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_emit_nxt_inv_wp aigIndInvEnv (ii_has_at hSat 14) (ii_has_at hSat 23)⟩
    , ⟨⟨rfl, rfl, rfl⟩, ii_build_wp aigIndInvEnv
        (ii_has_at hSat 15) (ii_has_at hSat 7) (ii_has_at hSat 8) (ii_has_at hSat 13)
        (ii_has_at hSat 18) (ii_has_at hSat 19) (ii_has_at hSat 21) (ii_has_at hSat 22)
        (ii_has_at hSat 24)⟩
    , ⟨⟨rfl, rfl, rfl⟩, aiger_indinv_check_bytes_wp aigIndInvEnv
        (ii_has_at hSat 25) (ii_has_at hSat 27)⟩
    , trivial ⟩

/-- All `27` C0 functions of `aigIndInvModule` implement `aigIndInvSpecs`. -/
public theorem aigIndInv_tableImpl : TableImpl aigIndInvEnv aigIndInvModule.fns aigIndInvSpecs :=
  tableImpl_append_trailing_ii (show aigIndInvModule.fns.length = aigIndInvOwnSpecs.length from rfl)
    aigIndInv_ownImpl

private theorem aigIndInvModule_fns_nodup : (aigIndInvModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic aigIndInvModule_checkAcyclic

/-- Closed-to-extern `ModuleOk` certificate for `aigIndInvModule` (sole extern
`cec_check_bytes`). -/
public theorem aigIndInv_moduleOk : ModuleOk aigIndInvEnv aigIndInvModule :=
  Module.moduleOk_of_checkAcyclic aigIndInvModule_checkAcyclic aigIndInvFns_wf
    (Env.ofTable_sound aigIndInvModule_fns_nodup aigIndInv_tableImpl)

/-- Top-level `Fn` of `aiger_indinv_check_bytes` (last slot of `aigIndInvModule.fns`). -/
@[expose] public def aigIndInvFn : Fn :=
  ⟨"aiger_indinv_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    aiger_indinv_check_bytes_body⟩

public theorem aigIndInvModule_fns_split :
    aigIndInvModule.fns = aigIndInvBuildFns ++ [aigIndInvFn] := rfl

public theorem aigIndInvFn_mem : aigIndInvFn ∈ aigIndInvModule.fns := by
  rw [aigIndInvModule_fns_split]; exact List.mem_append_right _ List.mem_cons_self

end LeanQbe.T.Examples.Cec.IndInv.Proofs.Full

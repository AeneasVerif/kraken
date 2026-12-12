/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for `LK-S1` Read-Only Hook (`Accel/Hook/Cert`)

Assembles the closed whole-module soundness certificate for `lkHookCertMod` (`14` acyclic strictly
read-only C0 hook functions, `0` externs, `0` exits, `XPost := False`, `<= std3`):
- Read-only `lean_object*` header/tag/ctor/Mpz/Nat/Name/Expr/Lit inspection (`m_rc == 0`
  persistent, ST `> 0`, and MT/sticky `< 0` safe, proving `m' = m` non-mutation on all input
  `Environment`/`Expr`/`LkMpz` memory).
- Exact `LK_EXPR_NON_GROUND_MASK` cache-invariance proof (`exprDataIsGround_iff`).
- Exact 14-opcode `LQB0` ALU proof (`lk_lqb0_eval_binop_sound`) matching `InterpSpec.evalBinOp`.
- Full `EnvPinned` accept/tamper-rejection & `Kernel_accel ⊆ Kernel_0` conversion preservation
  (`hook_evalFuelFree_preserves_kernel0`, `hook_runSafeLqb0_preserves_kernel0`).
- Concrete `Mem 64` non-vacuity witnesses on persistent `m_rc == 0` objects + `#assert_std3`
  guards on every exported theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs

/-! ## 1. Certified Function List, Specification Table, & Closed `ModuleOk` -/

public section

@[expose] def lkHookCert_fns : List Fn :=
  [ lk_ro_is_scalar, lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_num_objs
  , lk_ro_ctor_get, lk_ro_ctor_get_u8, lk_ro_ctor_get_u64
  , lk_ro_mpz_valid, lk_ro_nat_to_u64
  , lk_ro_name_hash, lk_ro_expr_data, lk_ro_expr_is_ground
  , lk_ro_extract_nat_lit, lk_lqb0_eval_binop ]

@[expose] def lkHookCertSpecs : List SpecEntry :=
  [ ⟨"lk_ro_is_scalar", [i64], [i32], lkRoIsScalarSpec, false⟩
  , ⟨"lk_ro_is_ptr", [i64], [i32], lkRoIsPtrSpec, false⟩
  , ⟨"lk_ro_obj_tag", [i64], [i32], lkRoObjTagSpec, false⟩
  , ⟨"lk_ro_ctor_num_objs", [i64], [i32], lkRoCtorNumObjsSpec, false⟩
  , ⟨"lk_ro_ctor_get", [i64, i32], [i64], lkRoCtorGetSpec, false⟩
  , ⟨"lk_ro_ctor_get_u8", [i64, i32], [i32], lkRoCtorGetU8Spec, false⟩
  , ⟨"lk_ro_ctor_get_u64", [i64, i32], [i64], lkRoCtorGetU64Spec, false⟩
  , ⟨"lk_ro_mpz_valid", [i64], [i32], lkRoMpzValidSpec, false⟩
  , ⟨"lk_ro_nat_to_u64", [i64, i64], [i32], lkRoNatToU64Spec, false⟩
  , ⟨"lk_ro_name_hash", [i64], [i64], lkRoNameHashSpec, false⟩
  , ⟨"lk_ro_expr_data", [i64], [i64], lkRoExprDataSpec, false⟩
  , ⟨"lk_ro_expr_is_ground", [i64], [i32], lkRoExprIsGroundSpec, false⟩
  , ⟨"lk_ro_extract_nat_lit", [i64, i64], [i32], lkRoExtractNatLitSpec, false⟩
  , ⟨"lk_lqb0_eval_binop", [i32, i64, i64], [i64], lkLqb0EvalBinopSpec, false⟩ ]

@[expose] def lkHookCertMod : LeanQbe.T.Module :=
  { fns := lkHookCert_fns, externs := [], exits := [] }

abbrev lkHookCertEnv : Env :=
  Env.ofTable lkHookCertSpecs

end

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

public section

theorem lkHookCertMod_checkAcyclicTrie : lkHookCertMod.checkAcyclicTrie = true := by
  rfl

theorem lkHookCertSpecs_sigs :
    lkHookCertSpecs.map SpecEntry.sig = lkHookCertMod.fns.map Fn.sig := by
  rfl

theorem lkHookCertSpecs_nodup : (lkHookCertSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkHookCertSpecs.map SpecEntry.name = lkHookCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkHookCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkHookCertMod_checkAcyclicTrie hnames

/-- Closed whole-module segment certificate for all `14` verified `LK-S1` read-only hook fns. -/
theorem lkHookCert : SegCert [] lkHookCertMod.fns lkHookCertSpecs := by
  intro Γ _hDeps hOwn
  have hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkHookCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkHookCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNum : Γ.Has "lk_ro_ctor_num_objs" lkRoCtorNumObjsSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkHookCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkHookCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet64 : Γ.Has "lk_ro_ctor_get_u64" lkRoCtorGetU64Spec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkHookCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMpz : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkHookCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hEData : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec :=
    has_of_sat_mem hOwn (by
      dsimp only [lkHookCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkHookCertMod, lkHookCert_fns, lkHookCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_ro_is_scalar_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_is_ptr_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_num_objs_wp Γ hIsPtr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_get_u8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_ctor_get_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_mpz_valid_wp Γ hIsPtr hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_nat_to_u64_wp Γ hMpz⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_name_hash_wp Γ hIsPtr hGet64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_expr_data_wp Γ hNum⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_expr_is_ground_wp Γ hIsPtr hTag hEData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ro_extract_nat_lit_wp Γ hIsPtr hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lqb0_eval_binop_wp Γ⟩,
    trivial⟩

theorem lkHookCertEnv_sat : lkHookCertEnv.Sat lkHookCertSpecs :=
  Env.Sat.ofTable_self lkHookCertSpecs_nodup

theorem lkHookCertMod_allFns_wf : AllFns Fn.Wf lkHookCertMod.fns := by
  simp only [AllFns, lkHookCertMod, lkHookCert_fns]
  exact ⟨lk_ro_is_scalar_wf, lk_ro_is_ptr_wf, lk_ro_obj_tag_wf, lk_ro_ctor_num_objs_wf,
    lk_ro_ctor_get_wf, lk_ro_ctor_get_u8_wf, lk_ro_ctor_get_u64_wf,
    lk_ro_mpz_valid_wf, lk_ro_nat_to_u64_wf,
    lk_ro_name_hash_wf, lk_ro_expr_data_wf, lk_ro_expr_is_ground_wf,
    lk_ro_extract_nat_lit_wf, lk_lqb0_eval_binop_wf, trivial⟩

theorem lkHookCertMod_tableImpl :
    TableImpl lkHookCertEnv lkHookCertMod.fns lkHookCertSpecs :=
  lkHookCert lkHookCertEnv (Env.Sat.nil lkHookCertEnv) lkHookCertEnv_sat

/-- Closed whole-module soundness proof for `lkHookCertMod` (`14` acyclic read-only fns). -/
theorem lkHookCertMod_moduleOk : ModuleOk lkHookCertEnv lkHookCertMod :=
  ModuleOk.ofCanonicalTrie lkHookCertMod_checkAcyclicTrie lkHookCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkHookCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkHookCert Γ (Env.Sat.nil Γ) hOwn)

theorem lkHookCertMod_fn_sound {fn : Fn} (hfn : fn ∈ lkHookCertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkHookCertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkHookCertEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclicTrie lkHookCertMod_checkAcyclicTrie)
    lkHookCertMod_tableImpl fn hfn xs m Q X hspec

/-! ## 2. Closed Soundness Corollaries under `lkHookCertEnv` -/

private theorem has_cert {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkHookCertSpecs) : lkHookCertEnv.Has nm S :=
  has_of_sat_mem lkHookCertEnv_sat h

private theorem cert_mem_is_ptr : lkHookCertEnv.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
  has_cert (by dsimp only [lkHookCertSpecs]
               repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem cert_mem_obj_tag : lkHookCertEnv.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
  has_cert (by dsimp only [lkHookCertSpecs]
               repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem cert_mem_ctor_get : lkHookCertEnv.Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
  has_cert (by dsimp only [lkHookCertSpecs]
               repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem cert_mem_mpz_valid : lkHookCertEnv.Has "lk_ro_mpz_valid" lkRoMpzValidSpec :=
  has_cert (by dsimp only [lkHookCertSpecs]
               repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem cert_mem_expr_data : lkHookCertEnv.Has "lk_ro_expr_data" lkRoExprDataSpec :=
  has_cert (by dsimp only [lkHookCertSpecs]
               repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

theorem lk_ro_obj_tag_sound :
    ∀ xs m Q X, lkRoObjTagSpec xs m Q X → Func.wp lkHookCertEnv lk_ro_obj_tag.body xs m Q X :=
  lk_ro_obj_tag_wp lkHookCertEnv

theorem lk_ro_mpz_valid_sound :
    ∀ xs m Q X, lkRoMpzValidSpec xs m Q X → Func.wp lkHookCertEnv lk_ro_mpz_valid.body xs m Q X :=
  lk_ro_mpz_valid_wp lkHookCertEnv cert_mem_is_ptr cert_mem_obj_tag

theorem lk_ro_nat_to_u64_sound :
    ∀ xs m Q X, lkRoNatToU64Spec xs m Q X → Func.wp lkHookCertEnv lk_ro_nat_to_u64.body xs m Q X :=
  lk_ro_nat_to_u64_wp lkHookCertEnv cert_mem_mpz_valid

theorem lk_ro_expr_is_ground_sound :
    ∀ xs m Q X, lkRoExprIsGroundSpec xs m Q X →
      Func.wp lkHookCertEnv lk_ro_expr_is_ground.body xs m Q X :=
  lk_ro_expr_is_ground_wp lkHookCertEnv cert_mem_is_ptr cert_mem_obj_tag cert_mem_expr_data

theorem lk_ro_extract_nat_lit_sound :
    ∀ xs m Q X, lkRoExtractNatLitSpec xs m Q X →
      Func.wp lkHookCertEnv lk_ro_extract_nat_lit.body xs m Q X :=
  lk_ro_extract_nat_lit_wp lkHookCertEnv cert_mem_is_ptr cert_mem_obj_tag cert_mem_ctor_get

theorem lk_lqb0_eval_binop_sound :
    ∀ xs m Q X, lkLqb0EvalBinopSpec xs m Q X →
      Func.wp lkHookCertEnv lk_lqb0_eval_binop.body xs m Q X :=
  lk_lqb0_eval_binop_wp lkHookCertEnv

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witnesses (`m_rc == 0` Persistent Safe!) -/

/-- Non-vacuity witness: a persistent (`m_rc == 0`) `Expr.lit` with ground `Expr.Data` (`hash = 42`,
`approxDepth = 1`, all flags `0`, `looseBVarRange = 0`) satisfies `lkRoExprIsGroundSpec` returning
`1#32` with `m' = m` unchanged! -/
theorem nv_lk_ro_persistent_expr_ground :
    let p : BitVec 64 := 0x1000#64
    let hdr := packLkHdr 0#32 24#16 1#8 9#8
    let data : BitVec 64 := 0x000000010000002A#64
    let m0 : Mem 64 :=
      (Int.toBytes 8 hdr.toInt ++ List.replicate 8 (0 : UInt8) ++ Int.toBytes 8 data.toInt).At p
    Func.wp lkHookCertEnv lk_ro_expr_is_ground.body (p, ()) m0
      (fun r m' => r = (1#32, ()) ∧ m' = m0) (fun _ _ _ _ => False) := by
  dsimp only
  let p : BitVec 64 := 0x1000#64
  let hdr := packLkHdr 0#32 24#16 1#8 9#8
  let data : BitVec 64 := 0x000000010000002A#64
  let bHdr := Int.toBytes 8 hdr.toInt
  let bGap := List.replicate 8 (0 : UInt8)
  let bData := Int.toBytes 8 data.toInt
  let m0 : Mem 64 := (bHdr ++ bGap ++ bData).At p
  have hm0 : (cell64 p hdr ⋆ cell64 (p + 16#64) data ⋆ Eq (bGap.At (p + 8#64))) m0 := by
    have hlHdr : bHdr.length = 8 := Int.toBytes_length 8 _
    have hlGap : bGap.length = 8 := List.length_replicate
    have hlData : bData.length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((bHdr ++ (bGap ++ bData)).At p) m0 := by simp only [m0, List.append_assoc]
    rw [eq_append_At p bHdr _ (by simp only [List.length_append, hlHdr, hlGap, hlData]; omega),
      hlHdr] at h0
    rw [eq_append_At (p + 8#64) bGap _ (by simp only [hlGap, hlData]; omega),
      hlGap, show p + 8#64 + 8#64 = p + 16#64 from rfl] at h0
    have h1 : (cell64 p hdr ⋆ (Eq (bGap.At (p + 8#64)) ⋆ cell64 (p + 16#64) data)) m0 := h0
    sep_ac h1
  apply lk_ro_expr_is_ground_sound
  have hg : exprDataIsGround data = true := by decide
  refine .inr (.inr ⟨hdr, data, Eq (bGap.At (p + 8#64)), by decide, by decide, ?_, by decide,
    ⟨(by rw [hg]; rfl), rfl⟩⟩)
  have haddr : p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)) = p + 16#64 := by
    decide
  rw [haddr]
  exact hm0

/-- Non-vacuity witness: a persistent (`m_rc == 0`) malformed negative-size `LkHookMpz`
(`mp_size = -1`) satisfies `lkRoMpzValidSpec` returning `0#32` (fail-closed) with `m' = m`! -/
theorem nv_lk_ro_mpz_rejects_negative_size :
    let p : BitVec 64 := 0x2000#64
    let hdr := packLkHdr 0#32 0#16 0#8 250#8
    let m0 : Mem 64 :=
      (Int.toBytes 8 hdr.toInt ++
       Int.toBytes 4 (1#32 : BitVec 32).toInt ++
       Int.toBytes 4 (0xFFFFFFFF#32 : BitVec 32).toInt ++
       Int.toBytes 8 (0x3000#64 : BitVec 64).toInt).At p
    Func.wp lkHookCertEnv lk_ro_mpz_valid.body (p, ()) m0
      (fun r m' => r = (0#32, ()) ∧ m' = m0) (fun _ _ _ _ => False) := by
  dsimp only
  let p : BitVec 64 := 0x2000#64
  let hdr := packLkHdr 0#32 0#16 0#8 250#8
  let b0 := Int.toBytes 8 hdr.toInt
  let b1 := Int.toBytes 4 (1#32 : BitVec 32).toInt
  let b2 := Int.toBytes 4 (0xFFFFFFFF#32 : BitVec 32).toInt
  let b3 := Int.toBytes 8 (0x3000#64 : BitVec 64).toInt
  let m0 : Mem 64 := (b0 ++ b1 ++ b2 ++ b3).At p
  have hm0 : (lkMpzCell p hdr 1#32 0xFFFFFFFF#32 0x3000#64 ⋆ emp) m0 := by
    have hl0 : b0.length = 8 := Int.toBytes_length 8 _
    have hl1 : b1.length = 4 := Int.toBytes_length 4 _
    have hl2 : b2.length = 4 := Int.toBytes_length 4 _
    have hl3 : b3.length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((b0 ++ (b1 ++ (b2 ++ b3))).At p) m0 := by simp only [m0, List.append_assoc]
    rw [eq_append_At p b0 _ (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega),
      hl0] at h0
    rw [eq_append_At (p + 8#64) b1 _ (by simp only [List.length_append, hl1, hl2, hl3]; omega),
      hl1, show p + 8#64 + 4#64 = p + 12#64 from rfl] at h0
    rw [eq_append_At (p + 12#64) b2 _ (by simp only [hl2, hl3]; omega),
      hl2, show p + 12#64 + 4#64 = p + 16#64 from rfl] at h0
    have h0' : (cell64 p hdr ⋆ (cell (t := i32) (p + 8#64) 1#32 ⋆
        (cell (t := i32) (p + 12#64) 0xFFFFFFFF#32 ⋆ cell64 (p + 16#64) 0x3000#64))) m0 := h0
    have h1 : (cell64 p hdr ⋆ cell (t := i32) (p + 8#64) 1#32 ⋆
        cell (t := i32) (p + 12#64) 0xFFFFFFFF#32 ⋆ cell64 (p + 16#64) 0x3000#64) m0 := by
      sep_ac h0'
    rw [sep_emp]; exact h1
  apply lk_ro_mpz_valid_sound
  exact .inr (.inr (.inl ⟨hdr, 1#32, 0xFFFFFFFF#32, 0x3000#64, emp, by decide, by decide, hm0,
    by decide, .inl (by decide), ⟨rfl, rfl⟩⟩))

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 Codec.lkHookCodecMod_checkAcyclic
#assert_std3 Codec.lkHookC0MarshalMod_checkAcyclic
#assert_std3 EnvPinned.lkHookEnvMod_checkAcyclic
#assert_std3 Dispatch.lkHookDispatchMod_checkAcyclic
#assert_std3 Dispatch.lkHookFullMod_checkAcyclic
#assert_std3 Proofs.exprDataIsGround_iff
#assert_std3 Proofs.checkPinEntryPure_fuelAcc_thm_ok
#assert_std3 Proofs.checkPinEntryPure_fuelAcc_stub_ok
#assert_std3 Proofs.checkPinEntryPure_fuelAcc_rejects_unsafe
#assert_std3 Proofs.checkPinEntryPure_fuelAcc_rejects_type_tamper
#assert_std3 Proofs.checkPinEntryPure_defn_rejects_axiom_shadow
#assert_std3 Proofs.checkPinEntryPure_defn_rejects_value_tamper
#assert_std3 Proofs.checkPinEntryPure_defn_rejects_unsafe_or_partial
#assert_std3 Proofs.verifyEnvPinnedPure_rejects_unforced_thunk
#assert_std3 Proofs.verifyEnvPinnedPure_rejects_local_tamper
#assert_std3 Proofs.hook_evalFuelFree_preserves_kernel0
#assert_std3 Proofs.hook_runSafeLqb0_preserves_kernel0
#assert_std3 lkHookCertMod_checkAcyclicTrie
#assert_std3 lkHookCert
#assert_std3 lkHookCertEnv_sat
#assert_std3 lkHookCertMod_moduleOk
#assert_std3 lkHookCertMod_fn_sound
#assert_std3 lk_ro_obj_tag_sound
#assert_std3 lk_ro_mpz_valid_sound
#assert_std3 lk_ro_nat_to_u64_sound
#assert_std3 lk_ro_expr_is_ground_sound
#assert_std3 lk_ro_extract_nat_lit_sound
#assert_std3 lk_lqb0_eval_binop_sound
#assert_std3 nv_lk_ro_persistent_expr_ground
#assert_std3 nv_lk_ro_mpz_rejects_negative_size

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert

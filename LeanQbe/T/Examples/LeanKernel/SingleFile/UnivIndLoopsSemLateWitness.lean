/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Late Inductive Loop Semantics Concrete `0`-Hyp Real-`Mem 64` Witness
(`SingleFile/UnivIndLoopsSemLateWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
concrete real-`Mem 64` & concrete `LkEnv` non-vacuity witness shard for `UnivIndLoopsSemLate*`:

1. **Concrete Real-`Mem 64` Stage-8 0-Iteration Execution (`nvSL_stage8_concrete`)**:
   - Runs `sfIndStage8_declareTypes_stage_sem` on `lkAddIndDeclareTypesSpec (lkIndPreK 30
     nvSLBotEnv nvSLBotPsi nvSLRo)` with degenerate `nvSLDen` over concrete `nvSLMemSt8Eq`
     (`indSz = 0#64` / `tys = []`, 0-iteration outer loop; pins `Eq`'s stored flag cells
     `isU = 0, imp = 1, kt = 1, le = 1` to `76#32` and `rec = false`).
2. **Concrete Real-`Mem 64` Stage-9 0-Iteration Execution & Pi-Arity (`nvSL_stage9_concrete`)**:
   - Runs `sfIndStage9_declareCtors_stage_sem` on `lkAddIndDeclareCtorsSpec (lkIndPreK 33
     nvSLBotEnv nvSLBotPsi nvSLRo)` with degenerate `nvSLDen` over concrete `nvSLMemSt9`
     (`indSz = 0#64` / `tys = []`, 0-iteration outer loop), plus pure `lkExprPiArity` checks on
     `Nat.zero`, `Nat.succ`, and `Eq.refl`.
3. **Concrete Real-`Mem 64` Stage-10 Allocation-Frame Execution (`nvSL_stage10_concrete`)**:
   - Runs `sfIndStage10_mkRecInfos_alloc_frame` + `sfIndStage10_initLoop_sem` on
     `lkAddIndMkRecInfosSpec nvSLStage10Env` over concrete `nvSLMemSt10` using synthetic stub
     `nvSLStage10Env` (stubbing `c0_mheap_malloc`, ASCII name builders, and `lk_dec`) with
     `indSz = 0#64` (`M = 0`, 0-iteration `Init`/`P1`/`P2` loops), updating `self + 152 := raw ≠
     0#64` and `self + 160 := 0#64` while preserving the disjoint `pool = 0x2000#64` frame.
4. **Concrete Real-`Mem 64` Stage-11 `mk_rec_rules` Fast-Path (`nvSL_stage11_mkRecRules_zero`)**:
   - Runs `sfIndStage11_mkRecRules_sem` on `"lean__add_inductive_fn__mk_rec_rules"` (`lkIndPreK 38
     nvSLBotEnv nvSLBotPsi nvSLRo`) over concrete `nvSLMemSt11` (`hasLE = 0#32 → lk_list_nil →
     1#64`; no concrete `lkAddIndDeclRecsSpec` or `lkAddIndChkRecsSpec` executions in this shard).
5. **Concrete `LkEnv` Incremental-Extension & Domain-Closure Chains (`nvSL_envFalse_domain`,
   `nvSL_envEq_domain`)**:
   - Steps pure `LkEnv.addConst` from `nvSLEmptyEnv` through Stage 8/9/11 for `False` and `Eq`
     using placeholder `.sort .zero` types and `rules := []`, proving `AddInductDomainClosed`,
     `LkEnvExtends`, `LkIndStage8Entry`, `LkIndStage9Entry`, and canonical agreement
     (`canonFalseDecl`, `canonEqDecl`).
6. **`0`-Hyp Headline Witness (`nv_indLoopsSemLate_zero_hyp_witness`, compile-time `isForall =
   false` guard)** combining the above 0-iteration Stage 8/9/10 and `mk_rec_rules` fast-path
   executions, placeholder-type `False`/`Eq` `LkEnv` chains, and all 6 `bs_kissat` shape canonical
   agreements.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt89
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt10
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt1112
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemLateWitness leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty6" => ([i64, i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)

private theorem mem_At_bounds_sl {a k : BitVec 64} {bs : List UInt8}
    (hfit : a.toNat + bs.length < 2 ^ 64) (hk : k ∈ bs.At a) :
    a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + bs.length := by
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs a k).mp hk
  have h1 : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem inter_empty_of_disj_sl {m1 m2 : Mem 64} (hd : ∀ k, k ∈ m1 → k ∉ m2) :
    m1.inter m2 = ∅ := by
  change m1 ∩ m2 = ∅
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty]
  by_cases h1 : k ∈ m1
  · simp [hd k h1]
  · simp [Std.ExtHashMap.getElem?_eq_none h1]

private theorem sep_of_disj_sl {P Q : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hP : P m1) (hQ : Q m2) (hd : ∀ k, k ∈ m1 → k ∉ m2) :
    (P ⋆ Q) (m1 ∪ m2) :=
  sep_iff.mpr ⟨m1, m2, rfl, inter_empty_of_disj_sl hd, hP, hQ⟩

private theorem mem_union_iff_sl {m1 m2 : Mem 64} {k : BitVec 64} :
    k ∈ (m1 ∪ m2) ↔ k ∈ m1 ∨ k ∈ m2 :=
  Std.ExtHashMap.mem_union_iff

private theorem hni_dec_30_sl :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 30).any fun g => g.name == "lk_dec") = false := by
  t_kernel_rfl

private theorem hni_list_nil_37_sl :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 37).any
      fun g => g.name == "lk_list_nil") = false := by
  t_kernel_rfl

private theorem hni_own_list_nil_sl :
    (lkIndOwnNames.any fun n => n == "lk_list_nil") = false := by
  t_kernel_rfl

private theorem hInW4_list_nil_sl :
    (lkIndWp4CertMod.fns.any fun g => g.name == "lk_list_nil") = true := by
  t_kernel_rfl

private theorem mem_list_nil_w4_sl :
    ⟨"lk_list_nil", [], ty1, lkListNilSpec, false⟩ ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs, lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 6) rfl)))))))

private theorem hni_all_names_30_sl :
    (((lkIndDecl6_fns ++ lkIndRem37_fns).take 30).any
      fun g => g.name == "lk_ind_all_names_list") = false := by
  t_kernel_rfl

private theorem hni_own_all_names_sl :
    (lkIndOwnNames.any fun n => n == "lk_ind_all_names_list") = false := by
  t_kernel_rfl

private theorem hInW4_all_names_sl :
    (lkIndWp4CertMod.fns.any fun g => g.name == "lk_ind_all_names_list") = true := by
  t_kernel_rfl

private theorem mem_all_names_w4_sl :
    ⟨"lk_ind_all_names_list", ty1, ty1, lkIndAllNamesListSpec, false⟩ ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 19) rfl))

private theorem disj_cells_sl {a1 a2 : BitVec 64} {bs1 bs2 : List UInt8}
    {k : BitVec 64} (hk1 : k ∈ bs1.At a1) (hk2 : k ∈ bs2.At a2)
    (hf1 : a1.toNat + bs1.length < 2 ^ 64) (hf2 : a2.toNat + bs2.length < 2 ^ 64)
    (hsep : a1.toNat + bs1.length ≤ a2.toNat ∨ a2.toNat + bs2.length ≤ a1.toNat) : False := by
  have b1 := mem_At_bounds_sl hf1 hk1
  have b2 := mem_At_bounds_sl hf2 hk2
  omega

private theorem lkName_str2_ne_of_snd_sl (a b1 b2 : String) (hne : b1 ≠ b2) :
    LkName.str (.str .anonymous a.toUTF8.toList) b1.toUTF8.toList ≠
    LkName.str (.str .anonymous a.toUTF8.toList) b2.toUTF8.toList := by
  intro h; injection h with _ h2; exact hne (String.toUTF8_toList_inj h2)

public section

/-! ## 1. Concrete Addresses, Envs, & Real `Mem 64` Heaps -/

/-- Concrete read-only state for the late-loop witness. -/
@[expose] def nvSLRo : RoState := RoState.empty

/-- Concrete empty external `Env`. -/
@[expose] def nvSLBotEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Concrete bottom `CodeSpecEnv`. -/
@[expose] def nvSLBotPsi : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False

/-- Concrete runtime, pool, env, `LkIndState`, and buffer addresses. -/
@[expose] def nvSLRtAddr : BitVec 64 := 0x1000#64
@[expose] def nvSLPoolAddr : BitVec 64 := 0x2000#64
@[expose] def nvSLEnvAddr : BitVec 64 := 0x2800#64
@[expose] def nvSLStAddr : BitVec 64 := 0x3000#64
@[expose] def nvSLRawAddr : BitVec 64 := 0x4000#64

/-- Concrete `LkHeapDen` pinning `nvSLEnvAddr`. -/
@[expose] def nvSLDen : Env.InductiveCicBridge.LkHeapDen :=
  { denName := fun _ _ _ => True
    denLps := fun _ _ _ => True
    denExpr := fun _ _ _ => True
    denVExpr := fun _ _ _ => True
    denLctx := fun _ _ _ => True
    denEnv := fun _ ep _ => ep = nvSLEnvAddr }

/-- Concrete empty `LkEnv`. -/
@[expose] def nvSLEmptyEnv : LkEnv :=
  { constants := [], quotInit := false, trustLevel := 0 }

/-- Concrete `Env` for Stage-10 allocation-frame witness returning `nvSLRawAddr` from
`c0_mheap_malloc` and `1#64` from the 3 ASCII name builders without modifying memory. -/
@[expose] def nvSLStage10Env : Env :=
  fun f _ bs _ m Q _ =>
    match bs with
    | [.bits 64] =>
      if f = "c0_mheap_malloc" then Q (nvSLRawAddr, ()) m
      else if f = "lk_ind_mk_t_name" ∨ f = "lk_ind_mk_motive_name" ∨ f = "lk_ind_mk_ih_str" then
        Q (1#64, ()) m
      else False
    | [.bits 32] =>
      if f = "lk_dec" then Q (0#32, ()) m else False
    | _ => False

/-- Concrete `Mem 64` for Stage 8 (`Eq` flags `isU=0, imp=1, kt=1, le=1`, empty `ind_types` +
empty `added_names` objvec). -/
@[expose] def nvSLMemSt8Eq : Mem 64 :=
  (scalarToBytes i64 nvSLRtAddr).At nvSLStAddr ∪
  (scalarToBytes i32 0#32).At (nvSLStAddr + 88#64) ∪
  (scalarToBytes i32 1#32).At (nvSLStAddr + 124#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 168#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 176#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 184#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 240#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 248#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 256#64) ∪
  (scalarToBytes i32 1#32).At (nvSLStAddr + 264#64) ∪
  (scalarToBytes i32 1#32).At (nvSLStAddr + 268#64)

/-- Concrete `Mem 64` for Stage 9 (`indSz = 0#64`, empty `added_names` objvec). -/
@[expose] def nvSLMemSt9 : Mem 64 :=
  (scalarToBytes i64 0#64).At (nvSLStAddr + 176#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 240#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 248#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 256#64)

/-- Concrete `Mem 64` for Stage 10 (`pool = 0x2000#64`, `recPtr = 0#64`, `recLen = 0x99#64`,
`indSz = 0#64`). -/
@[expose] def nvSLMemSt10 : Mem 64 :=
  (scalarToBytes i64 nvSLPoolAddr).At (nvSLStAddr + 8#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 152#64) ∪
  (scalarToBytes i64 0x99#64).At (nvSLStAddr + 160#64) ∪
  (scalarToBytes i64 0#64).At (nvSLStAddr + 176#64)

/-- Concrete `Mem 64` for Stage 11 `mk_rec_rules` (`hasLE = 0#32` at `self + 268#64`). -/
@[expose] def nvSLMemSt11 : Mem 64 :=
  (scalarToBytes i32 0#32).At (nvSLStAddr + 268#64)

private theorem nvSLMemSt8Eq_sep :
    (cell64 nvSLStAddr nvSLRtAddr ⋆
     cell (t := i32) (nvSLStAddr + 88#64) 0#32 ⋆
     cell (t := i32) (nvSLStAddr + 124#64) 1#32 ⋆
     lkIndObjVecMem (nvSLStAddr + 168#64) 0#64 0#64 0#64 ⋆
     lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64 ⋆
     cell (t := i32) (nvSLStAddr + 264#64) 1#32 ⋆
     cell (t := i32) (nvSLStAddr + 268#64) 1#32) nvSLMemSt8Eq := by
  have hAt64 : ∀ (a v : BitVec 64), cell64 a v ((scalarToBytes i64 v).At a) := fun _ _ => rfl
  have hAt32 : ∀ (a : BitVec 64) (v : BitVec 32),
      cell (t := i32) a v ((scalarToBytes i32 v).At a) := fun _ _ => rfl
  have h1 := sep_of_disj_sl (hAt64 nvSLStAddr nvSLRtAddr) (hAt32 (nvSLStAddr + 88#64) 0#32)
    (fun _ hk1 hk2 => disj_cells_sl hk1 hk2 (by decide) (by decide) (by decide))
  have h2 := sep_of_disj_sl h1 (hAt32 (nvSLStAddr + 124#64) 1#32) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with ha | hb <;> exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h3 := sep_of_disj_sl h2 (hAt64 (nvSLStAddr + 168#64) 0#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with (ha | hb) | hc <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h4 := sep_of_disj_sl h3 (hAt64 (nvSLStAddr + 176#64) 0#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with ((ha | hb) | hc) | hd0 <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h5 := sep_of_disj_sl h4 (hAt64 (nvSLStAddr + 184#64) 0#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with (((ha | hb) | hc) | hd0) | he <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h6 := sep_of_disj_sl h5 (hAt64 (nvSLStAddr + 240#64) 0#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with ((((ha | hb) | hc) | hd0) | he) | hf <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h7 := sep_of_disj_sl h6 (hAt64 (nvSLStAddr + 248#64) 0#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with (((((ha | hb) | hc) | hd0) | he) | hf) | hg <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h8 := sep_of_disj_sl h7 (hAt64 (nvSLStAddr + 256#64) 0#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with ((((((ha | hb) | hc) | hd0) | he) | hf) | hg) | hh <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h9 := sep_of_disj_sl h8 (hAt32 (nvSLStAddr + 264#64) 1#32) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with (((((((ha | hb) | hc) | hd0) | he) | hf) | hg) | hh) | hi <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h10 := sep_of_disj_sl h9 (hAt32 (nvSLStAddr + 268#64) 1#32) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with ((((((((ha | hb) | hc) | hd0) | he) | hf) | hg) | hh) | hi) | hj <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  dsimp only [lkIndObjVecMem, nvSLMemSt8Eq]
  have ha1 : nvSLStAddr + 168#64 + 8#64 = nvSLStAddr + 176#64 := by decide
  have ha2 : nvSLStAddr + 168#64 + 16#64 = nvSLStAddr + 184#64 := by decide
  have ha3 : nvSLStAddr + 240#64 + 8#64 = nvSLStAddr + 248#64 := by decide
  have ha4 : nvSLStAddr + 240#64 + 16#64 = nvSLStAddr + 256#64 := by decide
  rw [ha1, ha2, ha3, ha4]
  fperm h10

private theorem nvSLMemSt9_sep :
    (cell64 (nvSLStAddr + 176#64) 0#64 ⋆
     lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64) nvSLMemSt9 := by
  have hAt : ∀ (a v : BitVec 64), cell64 a v ((scalarToBytes i64 v).At a) := fun _ _ => rfl
  have h1 := sep_of_disj_sl (hAt (nvSLStAddr + 176#64) 0#64) (hAt (nvSLStAddr + 240#64) 0#64)
    (fun _ hk1 hk2 => disj_cells_sl hk1 hk2 (by decide) (by decide) (by decide))
  have h2 := sep_of_disj_sl h1 (hAt (nvSLStAddr + 248#64) 0#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with ha | hb <;> exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h3 := sep_of_disj_sl h2 (hAt (nvSLStAddr + 256#64) 0#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with (ha | hb) | hc <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  dsimp only [lkIndObjVecMem, nvSLMemSt9]
  have ha3 : nvSLStAddr + 240#64 + 8#64 = nvSLStAddr + 248#64 := by decide
  have ha4 : nvSLStAddr + 240#64 + 16#64 = nvSLStAddr + 256#64 := by decide
  rw [ha3, ha4]; fperm h3

private theorem nvSLMemSt10_sep :
    (cell64 (nvSLStAddr + 8#64) nvSLPoolAddr ⋆
     cell64 (nvSLStAddr + 152#64) 0#64 ⋆
     cell64 (nvSLStAddr + 160#64) 0x99#64 ⋆
     cell64 (nvSLStAddr + 176#64) 0#64) nvSLMemSt10 := by
  have hAt : ∀ (a v : BitVec 64), cell64 a v ((scalarToBytes i64 v).At a) := fun _ _ => rfl
  have h1 := sep_of_disj_sl (hAt (nvSLStAddr + 8#64) nvSLPoolAddr) (hAt (nvSLStAddr + 152#64) 0#64)
    (fun _ hk1 hk2 => disj_cells_sl hk1 hk2 (by decide) (by decide) (by decide))
  have h2 := sep_of_disj_sl h1 (hAt (nvSLStAddr + 160#64) 0x99#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with ha | hb <;> exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  have h3 := sep_of_disj_sl h2 (hAt (nvSLStAddr + 176#64) 0#64) (fun _ hk1 hk2 => by
    simp only [mem_union_iff_sl] at hk1
    rcases hk1 with (ha | hb) | hc <;>
      exact disj_cells_sl ‹_› hk2 (by decide) (by decide) (by decide))
  dsimp only [nvSLMemSt10]; fperm h3

/-! ## 2. Concrete Real-`Mem 64` Executions of Stages 8, 9, 10, & 11 -/

/-- **Concrete Real-`Mem 64` Stage-8 0-Iteration Execution (`nvSL_stage8_concrete`)**:
runs `sfIndStage8_declareTypes_stage_sem` on `lkAddIndDeclareTypesSpec (lkIndPreK 30 nvSLBotEnv
nvSLBotPsi nvSLRo)` with degenerate `nvSLDen` over `nvSLMemSt8Eq` (`indSz = 0#64`, `tys = []`,
0-iteration outer loop; unwrapping `is_rec`, `lk_ind_all_names_list`, `baseFlags` pinning to
`76#32` for `Eq`, and `lk_dec`), proving `ok = true ∧ err = 0#32 ∧ m' = nvSLMemSt8Eq`. -/
theorem nvSL_stage8_concrete :
    lkAddIndDeclareTypesSpec (lkIndPreK 30 nvSLBotEnv nvSLBotPsi nvSLRo)
      (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt8Eq
      (fun (ok, err, ()) m' =>
        ok = true ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true → err = 0#32 ∧ m' = nvSLMemSt8Eq))
      (fun _ _ _ _ => False) := by
  have hSep := nvSLMemSt8Eq_sep
  have hSepFlat :
      (cell64 nvSLStAddr nvSLRtAddr ⋆
       cell (t := i32) (nvSLStAddr + 88#64) 0#32 ⋆
       cell (t := i32) (nvSLStAddr + 124#64) 1#32 ⋆
       cell64 (nvSLStAddr + 168#64) 0#64 ⋆
       cell64 (nvSLStAddr + 176#64) 0#64 ⋆
       cell64 (nvSLStAddr + 184#64) 0#64 ⋆
       lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64 ⋆
       cell (t := i32) (nvSLStAddr + 264#64) 1#32 ⋆
       cell (t := i32) (nvSLStAddr + 268#64) 1#32) nvSLMemSt8Eq := by
    dsimp only [lkIndObjVecMem] at hSep ⊢
    have ha1 : nvSLStAddr + 168#64 + 8#64 = nvSLStAddr + 176#64 := by decide
    have ha2 : nvSLStAddr + 168#64 + 16#64 = nvSLStAddr + 184#64 := by decide
    rw [ha1, ha2] at hSep; fperm hSep
  have h88 : (cell (t := i32) (nvSLStAddr + 88#64) 0#32 ⋆
      (cell64 nvSLStAddr nvSLRtAddr ⋆ cell (t := i32) (nvSLStAddr + 124#64) 1#32 ⋆
       lkIndObjVecMem (nvSLStAddr + 168#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64 ⋆
       cell (t := i32) (nvSLStAddr + 264#64) 1#32 ⋆
       cell (t := i32) (nvSLStAddr + 268#64) 1#32)) nvSLMemSt8Eq := by fperm hSep
  have h264 : (cell (t := i32) (nvSLStAddr + 264#64) 1#32 ⋆
      (cell64 nvSLStAddr nvSLRtAddr ⋆ cell (t := i32) (nvSLStAddr + 88#64) 0#32 ⋆
       cell (t := i32) (nvSLStAddr + 124#64) 1#32 ⋆
       lkIndObjVecMem (nvSLStAddr + 168#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64 ⋆
       cell (t := i32) (nvSLStAddr + 268#64) 1#32)) nvSLMemSt8Eq := by fperm hSep
  have h124 : (cell (t := i32) (nvSLStAddr + 124#64) 1#32 ⋆
      (cell64 nvSLStAddr nvSLRtAddr ⋆ cell (t := i32) (nvSLStAddr + 88#64) 0#32 ⋆
       lkIndObjVecMem (nvSLStAddr + 168#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64 ⋆
       cell (t := i32) (nvSLStAddr + 264#64) 1#32 ⋆
       cell (t := i32) (nvSLStAddr + 268#64) 1#32)) nvSLMemSt8Eq := by fperm hSep
  have h268 : (cell (t := i32) (nvSLStAddr + 268#64) 1#32 ⋆
      (cell64 nvSLStAddr nvSLRtAddr ⋆ cell (t := i32) (nvSLStAddr + 88#64) 0#32 ⋆
       cell (t := i32) (nvSLStAddr + 124#64) 1#32 ⋆
       lkIndObjVecMem (nvSLStAddr + 168#64) 0#64 0#64 0#64 ⋆
       lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64 ⋆
       cell (t := i32) (nvSLStAddr + 264#64) 1#32)) nvSLMemSt8Eq := by fperm hSep
  have h176 : (cell64 (nvSLStAddr + 176#64) 0#64 ⋆
      (cell64 nvSLStAddr nvSLRtAddr ⋆ cell (t := i32) (nvSLStAddr + 88#64) 0#32 ⋆
       cell (t := i32) (nvSLStAddr + 124#64) 1#32 ⋆ cell64 (nvSLStAddr + 168#64) 0#64 ⋆
       cell64 (nvSLStAddr + 184#64) 0#64 ⋆
       lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64 ⋆
       cell (t := i32) (nvSLStAddr + 264#64) 1#32 ⋆
       cell (t := i32) (nvSLStAddr + 268#64) 1#32)) nvSLMemSt8Eq := by fperm hSepFlat
  have h240 : (lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64 ⋆
      (cell64 nvSLStAddr nvSLRtAddr ⋆ cell (t := i32) (nvSLStAddr + 88#64) 0#32 ⋆
       cell (t := i32) (nvSLStAddr + 124#64) 1#32 ⋆
       lkIndObjVecMem (nvSLStAddr + 168#64) 0#64 0#64 0#64 ⋆
       cell (t := i32) (nvSLStAddr + 264#64) 1#32 ⋆
       cell (t := i32) (nvSLStAddr + 268#64) 1#32)) nvSLMemSt8Eq := by fperm hSep
  have h168_176 : (cell64 (nvSLStAddr + 168#64) 0#64 ⋆ cell64 (nvSLStAddr + 176#64) 0#64 ⋆
      emp ⋆ (cell64 nvSLStAddr nvSLRtAddr ⋆ cell (t := i32) (nvSLStAddr + 88#64) 0#32 ⋆
       cell (t := i32) (nvSLStAddr + 124#64) 1#32 ⋆ cell64 (nvSLStAddr + 184#64) 0#64 ⋆
       lkIndObjVecMem (nvSLStAddr + 240#64) 0#64 0#64 0#64 ⋆
       cell (t := i32) (nvSLStAddr + 264#64) 1#32 ⋆
       cell (t := i32) (nvSLStAddr + 268#64) 1#32)) nvSLMemSt8Eq := by fperm hSepFlat
  let vd0 : VInductDecl :=
    { uvars := 1, params := [], level := .zero, largeElim := true, isK := true, types := [] }
  have hCtx : SfIndStage8LoopCtx nvSLBotEnv nvSLBotPsi nvSLRo nvSLDen nvSLEmptyEnv
      nvSLRtAddr nvSLEnvAddr nvSLStAddr [] 0 0 [] vd0
      (fun m => m = nvSLMemSt8Eq) (fun _ => True) :=
    { isRec_step := fun {m K} hm hC => by
        subst hm
        rcases hC with ⟨K0, hRaw, hK0⟩
        obtain ⟨K1, hSpec, hK1⟩ := lkIndPre30_unwrap_is_rec hRaw
        refine ⟨_, lkIndPre30_enter_is_rec ?_, fun r m1 h => h⟩
        rcases hSpec with ⟨d, sz, its, hlen, hfit, hL⟩
        have hKeep : ∃ R,
            (cell64 (nvSLStAddr + 168#64) d ⋆ cell64 (nvSLStAddr + 176#64) sz ⋆
              lkU64Array d its ⋆ R) nvSLMemSt8Eq := by
          cases its with
          | nil => exact hL.1
          | cons _ _ => exact hL.1
        have hSz0 : sz = 0#64 := by
          rcases hKeep with ⟨R, h1⟩
          dsimp only [lkIndObjVecMem] at hSep
          have ha1 : nvSLStAddr + 168#64 + 8#64 = nvSLStAddr + 176#64 := by decide
          rw [ha1] at hSep
          exact sfLoopCell64_agree (by fperm h1) (by fperm hSep)
        subst hSz0
        have hNil : its = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst hNil
        exact ⟨d, 0#64, [], rfl, hfit, hL.1,
          ⟨hK0 _ _ (hK1 _ _ hL.2), fun _ => ⟨rfl, rfl⟩⟩⟩
    , allNames_step := fun {m K} hm hC => by
        subst hm
        rcases hC with ⟨K0, hRaw, hK0⟩
        obtain ⟨K1, hSpec, hK1⟩ := lkIndPreK_unwrap_all_names_list (Or.inl rfl) hRaw
        rcases hSpec with ⟨rt0, d0, sz0, cap0, its0, hlen0, hfit0, hCh0⟩
        have hSz0 : sz0 = 0#64 := by
          have hK2 : ∃ R, (cell64 nvSLStAddr rt0 ⋆
              lkIndObjVecMem (nvSLStAddr + 168#64) d0 sz0 cap0 ⋆ lkU64Array d0 its0 ⋆ R)
              nvSLMemSt8Eq := by
            cases hR : its0.reverse with
            | nil => rw [hR] at hCh0; exact hCh0.1
            | cons _ _ => rw [hR] at hCh0; exact hCh0.1
          rcases hK2 with ⟨R, h1⟩
          dsimp only [lkIndObjVecMem] at h1 hSep
          exact sfLoopCell64_agree (by fperm h1) (by fperm hSep)
        subst hSz0
        have hNil : its0 = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen0)
        subst hNil
        let Qall : Post ty1 := fun (all, ()) m2 =>
          K all m2 ∧
          (all ≠ 0#64 →
            ∃ (isU imp kt le : BitVec 32) (R1 R2 R3 R4 : Mem 64 → Prop),
              isU = 0#32 ∧ (kt ≠ 0#32 ↔ vd0.isK = true) ∧ (le ≠ 0#32 ↔ vd0.largeElim = true) ∧
              (cell (t := i32) (nvSLStAddr + 88#64) isU ⋆ R1) m2 ∧
              (cell (t := i32) (nvSLStAddr + 264#64) imp ⋆ R2) m2 ∧
              (cell (t := i32) (nvSLStAddr + 124#64) kt ⋆ R3) m2 ∧
              (cell (t := i32) (nvSLStAddr + 268#64) le ⋆ R4) m2 ∧
              LkIndStage8LoopInv nvSLDen nvSLEmptyEnv nvSLEnvAddr nvSLStAddr [] 0 0 [] vd0 0 m2)
        have hAllSpec : lkIndAllNamesListSpec (nvSLStAddr, ()) nvSLMemSt8Eq Qall
            (fun _ _ _ _ => False) :=
          ⟨rt0, d0, 0#64, cap0, [], rfl, hfit0, hCh0.1,
            ⟨hK0 _ _ (hK1 _ _ hCh0.2), fun _ =>
              ⟨0#32, 1#32, 1#32, 1#32, _, _, _, _, rfl, by decide, by decide,
              h88, h264, h124, h268,
              ⟨Nat.le_refl 0, by decide, ⟨_, h176⟩,
               ⟨0#64, 0#64, [], _, rfl, by decide,
                 by simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, sep_emp]
                    exact h240⟩,
               nvSLEmptyEnv, [], rfl, lkIndAddedDomain_refl _,
               fun _ _ _ hlt => by omega,
               fun _ hm => False.elim (List.not_mem_nil hm)⟩⟩⟩⟩
        exact ⟨Qall, lkIndPreK_enter_w4_loops (k := 30)
          (e := ⟨"lk_ind_all_names_list", ty1, ty1, lkIndAllNamesListSpec, false⟩)
          hni_all_names_30_sl hni_own_all_names_sl hInW4_all_names_sl mem_all_names_w4_sl hAllSpec,
          fun ⟨_, ⟨⟩⟩ _ h => h⟩
    , iter_step := fun hlt => by simp at hlt
    , decAll_exit := fun _ hD => wp5_cDec_mono hD fun _ hk => ⟨hk, trivial⟩ }
  have hIsRec : lkAddIndIsRecSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 29 nvSLBotEnv nvSLBotPsi nvSLRo)
        "lk_ind_has_ind_occ" ty2 [i32])
      (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt8Eq
      (fun r m1 => r = (true, false, 0#32, ()) ∧ m1 = nvSLMemSt8Eq)
      (fun _ _ _ _ => False) :=
    ⟨0#64, 0#64, [], rfl, by decide, ⟨_, h168_176⟩, rfl, rfl⟩
  have hAll : lkIndAllNamesListSpec (nvSLStAddr, ()) nvSLMemSt8Eq
      (fun r m2 => r = (1#64, ()) ∧ m2 = nvSLMemSt8Eq) (fun _ _ _ _ => False) :=
    ⟨nvSLRtAddr, 0#64, 0#64, 0#64, [], rfl, by decide,
      ⟨_, by simp only [lkU64Array, sep_emp]; fperm hSep⟩, rfl, rfl⟩
  have hDec1 : Env.InductiveWp5.cDec (lkIndPreK 30 nvSLBotEnv nvSLBotPsi nvSLRo) nvSLRtAddr 1#64
      (fun m' => m' = nvSLMemSt8Eq) nvSLMemSt8Eq :=
    ⟨fun _ m' => m' = nvSLMemSt8Eq,
      lkIndPreK_enter_dec_loops (k := 30) hni_dec_30_sl
        (Or.inr (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))])),
      fun _ _ hm => hm⟩
  have hBase : lkAddIndDeclareTypesSpec (lkIndPreK 30 nvSLBotEnv nvSLBotPsi nvSLRo)
      (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt8Eq
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvSLMemSt8Eq)
      (fun _ _ _ _ => False) := by
    dsimp only [lkAddIndDeclareTypesSpec]
    refine ⟨_, lkIndPre30_enter_is_rec hIsRec, fun ⟨okR, isRec, errR, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_⟩
    cases hr; cases hm1; simp only [Bool.true_eq_false, ↓reduceIte]
    refine ⟨_, lkIndPreK_enter_w4_loops (k := 30)
      (e := ⟨"lk_ind_all_names_list", ty1, ty1, lkIndAllNamesListSpec, false⟩)
      hni_all_names_30_sl hni_own_all_names_sl hInW4_all_names_sl mem_all_names_w4_sl hAll,
      fun ⟨all, ⟨⟩⟩ m2 ⟨ha, hm2⟩ => ?_⟩
    cases ha; cases hm2; rw [ite_eq_right (by decide)]
    dsimp only [lkDeclIndTypesAfterFlags]
    refine ⟨0#32, _, by fperm hSep, 1#32, _, by fperm hSep,
      1#32, _, by fperm hSep, 1#32, _, by fperm hSep, 0, ?_⟩
    exact ⟨0#64, _, by dsimp only [lkIndObjVecMem] at hSep; fperm hSep, by decide,
      wp5_cDec_mono hDec1 fun _ hm => ⟨rfl, rfl, hm⟩⟩
  have hStage := sfIndStage8_declareTypes_stage_sem hCtx rfl hBase
  exact sfIndStage8_declareTypes_mono hStage
    fun ⟨ok, err, ⟨⟩⟩ m' ⟨⟨h1, h2, h3⟩, herr, _⟩ => ⟨h1, herr, fun _ => ⟨h2, h3⟩⟩

/-- **Concrete Real-`Mem 64` Stage-9 0-Iteration Execution (`nvSL_stage9_concrete`)**:
runs `sfIndStage9_declareCtors_stage_sem` on `lkAddIndDeclareCtorsSpec (lkIndPreK 33 nvSLBotEnv
nvSLBotPsi nvSLRo)` with degenerate `nvSLDen` over `nvSLMemSt9` (`indSz = 0#64`, `tys = []`,
0-iteration outer loop) AND checks pure `lkExprPiArity` on `Nat.zero`, `Nat.succ`, and `Eq.refl`. -/
theorem nvSL_stage9_concrete :
    lkAddIndDeclareCtorsSpec (lkIndPreK 33 nvSLBotEnv nvSLBotPsi nvSLRo)
      (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt9
      (fun (ok, err, ()) m' =>
        ok = true ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true → err = 0#32 ∧ m' = nvSLMemSt9))
      (fun _ _ _ _ => False) ∧
    lkExprPiArity (.const (.str .anonymous "Nat".toUTF8.toList) []) = 0 ∧
    lkExprPiArity (.forallE .anonymous (.const (.str .anonymous "Nat".toUTF8.toList) [])
      (.const (.str .anonymous "Nat".toUTF8.toList) []) .default) = 1 ∧
    lkExprPiArity (.forallE .anonymous (.sort (.param (.str .anonymous "u".toUTF8.toList)))
      (.forallE .anonymous (.bvar 0) (.const (.str .anonymous "Eq".toUTF8.toList) []) .default)
      .implicit) = 2 := by
  have hSep := nvSLMemSt9_sep
  let vd0 : VInductDecl :=
    { uvars := 0, params := [], level := .zero, largeElim := true, isK := false, types := [] }
  have hCtx : SfIndStage9LoopCtx nvSLBotEnv nvSLBotPsi nvSLRo nvSLDen nvSLEmptyEnv
      nvSLRtAddr nvSLEnvAddr nvSLStAddr [] 0 0 [] vd0
      (fun m => m = nvSLMemSt9) (fun m => ∃ R, (cell64 (nvSLStAddr + 176#64) 0#64 ⋆ R) m) :=
    { entry := fun {m} hm => by
        subst hm
        refine ⟨Nat.le_refl 0, by decide, ⟨_, by fperm hSep⟩,
          ⟨0#64, 0#64, [], _, rfl, by decide,
            by simp only [List.take_nil, List.map_nil, List.sum_nil, Nat.add_zero, ne_eq,
                 not_true_eq_false, and_false, ↓reduceIte, sep_emp]
               fperm hSep⟩,
          nvSLEmptyEnv, [], rfl, lkIndAddedDomain_refl _,
          fun _ _ _ h => by simp at h, fun _ _ _ _ _ _ hlt => by omega,
          fun _ hm => False.elim (List.not_mem_nil hm)⟩
    , inner_step := fun hlt => by simp at hlt
    , exit := fun hInv => hInv.2.2.1 }
  have hBase : lkAddIndDeclareCtorsSpec (lkIndPreK 33 nvSLBotEnv nvSLBotPsi nvSLRo)
      (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt9
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvSLMemSt9)
      (fun _ _ _ _ => False) :=
    ⟨0, 0#64, _, by fperm hSep, by decide, rfl, rfl, rfl⟩
  have hStage := sfIndStage9_declareCtors_stage_sem hCtx rfl hBase
  refine ⟨sfIndStage9_declareCtors_mono hStage
    fun ⟨ok, err, ⟨⟩⟩ m' ⟨⟨h1, h2, h3⟩, herr, _⟩ => ⟨h1, herr, fun _ => ⟨h2, h3⟩⟩,
    rfl, rfl, rfl⟩

/-- **Concrete Real-`Mem 64` Stage-10 Allocation-Frame Execution (`nvSL_stage10_concrete`)**:
executes `sfIndStage10_mkRecInfos_alloc_frame` + `sfIndStage10_initLoop_sem` on
`lkAddIndMkRecInfosSpec nvSLStage10Env` over concrete `nvSLMemSt10` under synthetic stub
`nvSLStage10Env` (stubbing `c0_mheap_malloc`, ASCII name builders, and `lk_dec`) with
`indSz = 0#64` (`M = 0`, 0-iteration `Init`/`P1`/`P2` loops), overwriting `self + 152#64 :=
raw ≠ 0#64` and `self + 160#64 := 0#64` while preserving the disjoint `pool = 0x2000#64` cell. -/
theorem nvSL_stage10_concrete :
    lkAddIndMkRecInfosSpec nvSLStage10Env (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt10
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ ∃ raw, raw ≠ 0#64 ∧
        (cell64 (nvSLStAddr + 8#64) nvSLPoolAddr ⋆
         cell64 (nvSLStAddr + 152#64) raw ⋆
         cell64 (nvSLStAddr + 160#64) 0#64 ⋆
         cell64 (nvSLStAddr + 176#64) 0#64) m')
      (fun _ _ _ _ => False) := by
  have hSep := nvSLMemSt10_sep
  have hBase : lkAddIndMkRecInfosSpec nvSLStage10Env (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt10
      (fun (ok, err, ()) _ => ok = true ∧ err = 0#32) (fun _ _ _ _ => False) := by
    dsimp only [lkAddIndMkRecInfosSpec]
    refine ⟨0#64, _, by fperm hSep, ?_⟩
    refine ⟨fun (r, ()) m0 => r = nvSLRawAddr ∧ m0 = nvSLMemSt10,
      by simp [nvSLStage10Env, i64],
      fun ⟨raw, ⟨⟩⟩ m0 ⟨hr, hm0⟩ => ?_⟩
    cases hr; cases hm0; rw [ite_eq_right (by decide)]
    refine ⟨0#64, cell64 (nvSLStAddr + 8#64) nvSLPoolAddr ⋆
      cell64 (nvSLStAddr + 160#64) 0x99#64 ⋆ cell64 (nvSLStAddr + 176#64) 0#64,
      by fperm hSep, fun m1 hm1 =>
      ⟨0x99#64, cell64 (nvSLStAddr + 8#64) nvSLPoolAddr ⋆
        cell64 (nvSLStAddr + 152#64) nvSLRawAddr ⋆ cell64 (nvSLStAddr + 176#64) 0#64,
        by fperm hm1, fun m2 _ => ⟨1, ?_⟩⟩⟩
    dsimp only [lkAddIndMkRecInfosInit]; rw [ite_eq_left (by decide)]
    dsimp only [lkAddIndMkRecInfosAfterInit]
    refine ⟨fun (r, ()) _ => r = 1#64, by simp [nvSLStage10Env, i64],
      fun ⟨nmT, ⟨⟩⟩ _ hT => ?_⟩
    cases hT; rw [ite_eq_right (by decide)]
    refine ⟨fun (r, ()) _ => r = 1#64, by simp [nvSLStage10Env, i64],
      fun ⟨nmM, ⟨⟩⟩ _ hM => ?_⟩
    cases hM; rw [ite_eq_right (by decide)]
    refine ⟨fun (r, ()) _ => r = 1#64, by simp [nvSLStage10Env, i64],
      fun ⟨ihS, ⟨⟩⟩ _ hI => ?_⟩
    cases hI; rw [ite_eq_right (by decide)]
    refine ⟨1, ?_⟩
    dsimp only [lkAddIndMkRecInfosP1]; rw [ite_eq_left (by decide)]
    refine ⟨1, ?_⟩
    dsimp only [lkAddIndMkRecInfosP2]; rw [ite_eq_left (by decide)]
    dsimp only [Env.InductiveWp6.cDecs, Env.InductiveWp6.cDec, Env.InductiveWp6.cCall1,
      Env.InductiveWp6.cCall]
    refine ⟨fun _ _ => True, by simp [nvSLStage10Env, i32],
      fun _ _ _ => ⟨fun _ _ => True, by simp [nvSLStage10Env, i32],
        fun _ _ _ => ⟨fun _ _ => True, by simp [nvSLStage10Env, i32],
          fun _ _ _ => ⟨rfl, rfl⟩⟩⟩⟩
  refine sfIndStage10_mkRecInfos_alloc_frame
    (oldRecPtr := 0#64) (oldRecLen := 0x99#64)
    (P := cell64 (nvSLStAddr + 8#64) nvSLPoolAddr ⋆ cell64 (nvSLStAddr + 176#64) 0#64)
    ⟨_, by fperm hSep⟩ ?_ ?_ (fun _ ⟨hf, _⟩ => by cases hf) hBase
  · intro K hC
    rcases hC with ⟨K1, hG, hK1⟩
    simp only [nvSLStage10Env, i64, ↓reduceIte] at hG
    refine ⟨fun (r, ()) m0 => r = nvSLRawAddr ∧ m0 = nvSLMemSt10,
      by simp [nvSLStage10Env, i64],
      fun ⟨r, ⟨⟩⟩ m0 ⟨hr, hm0⟩ => ?_⟩
    cases hr; cases hm0
    exact ⟨hK1 (nvSLRawAddr, ()) nvSLMemSt10 hG, fun _ => by fperm hSep⟩
  · intro raw m1 nk hr0 hP hIn
    refine sfIndStage10_initLoop_sem (M := 0) (InitInv := fun _ mx => m1 = mx) (by decide)
      (fun hm1 hAf => ?_) (fun hlt => by omega) (Nat.le_refl 0) rfl hIn
    subst hm1
    dsimp only [lkAddIndMkRecInfosAfterInit] at hAf ⊢
    have hAdoptEq : ∀ (fn : Sym) (K : BitVec 64 → Mem 64 → Prop) (m0 : Mem 64),
        (fn = "lk_ind_mk_t_name" ∨ fn = "lk_ind_mk_motive_name" ∨ fn = "lk_ind_mk_ih_str") →
        cAdopt nvSLStage10Env fn ty1 (nvSLRtAddr, ()) (fun _ _ => False) K m0 →
        cAdopt nvSLStage10Env fn ty1 (nvSLRtAddr, ()) (fun _ _ => False)
          (fun v mx => K v mx ∧ m0 = mx) m0 := by
      intro fn K m0 hfn ⟨K1, hG, hK1⟩
      have hne : fn ≠ "c0_mheap_malloc" := by rcases hfn with rfl | rfl | rfl <;> decide
      simp only [nvSLStage10Env, i64, hne, hfn, ↓reduceIte] at hG
      refine ⟨fun (r, ()) mx => r = 1#64 ∧ m0 = mx,
        by simp [nvSLStage10Env, i64, hne, hfn],
        fun ⟨r, ⟨⟩⟩ mx ⟨hr, hmx⟩ => ?_⟩
      cases hr; cases hmx; rw [ite_eq_right (by decide)]
      have hk := hK1 (1#64, ()) m0 hG
      dsimp only at hk; rw [ite_eq_right (by decide)] at hk
      exact ⟨hk, rfl⟩
    have hDecEq : ∀ (o : BitVec 64) (K : Mem 64 → Prop) (m0 : Mem 64),
        Env.InductiveWp6.cDec nvSLStage10Env nvSLRtAddr o K m0 →
        Env.InductiveWp6.cDec nvSLStage10Env nvSLRtAddr o (fun mx => K mx ∧ m0 = mx) m0 := by
      intro o K m0 ⟨K1, hG, hK1⟩
      simp only [nvSLStage10Env, i32, ↓reduceIte] at hG
      refine ⟨fun (r, ()) mx => r = 0#32 ∧ m0 = mx,
        by simp [nvSLStage10Env, i32],
        fun ⟨r, ⟨⟩⟩ mx ⟨hr, hmx⟩ => ?_⟩
      cases hr; cases hmx; exact ⟨hK1 (0#32, ()) m0 hG, rfl⟩
    have hA1 := wp6_cAdopt_mono (e2 := fun _ _ => False) hAf
      (fun _ _ ⟨hf, _⟩ => by cases hf) fun _ _ h => h
    have hA1' := hAdoptEq "lk_ind_mk_t_name" _ m1 (Or.inl rfl) hA1
    refine wp6_cAdopt_mono hA1' (fun _ _ h => False.elim h) fun _ m2 ⟨h2, hm2⟩ => ?_
    subst hm2
    have hA2 := wp6_cAdopt_mono (e2 := fun _ _ => False) h2 (fun _ mx h => False.elim (by
      rcases h with ⟨K1, hG, hK1⟩; simp only [nvSLStage10Env, i32, ↓reduceIte] at hG
      exact (hK1 (0#32, ()) mx hG).1 |> fun h => by cases h)) fun _ _ h => h
    have hA2' := hAdoptEq "lk_ind_mk_motive_name" _ m1 (Or.inr (Or.inl rfl)) hA2
    refine wp6_cAdopt_mono hA2' (fun _ _ h => False.elim h) fun _ m3 ⟨h3, hm3⟩ => ?_
    subst hm3
    have hA3 := wp6_cAdopt_mono (e2 := fun _ _ => False) h3 (fun _ mx h => False.elim (by
      rcases h with ⟨K1, hG, hK1⟩; simp only [nvSLStage10Env, i32, ↓reduceIte] at hG
      rcases hK1 (0#32, ()) mx hG with ⟨K2, hG2, hK2⟩
      simp only [nvSLStage10Env, i32, ↓reduceIte] at hG2
      exact (hK2 (0#32, ()) mx hG2).1 |> fun h => by cases h)) fun _ _ h => h
    have hA3' := hAdoptEq "lk_ind_mk_ih_str" _ m1 (Or.inr (Or.inr rfl)) hA3
    refine wp6_cAdopt_mono hA3' (fun _ _ h => False.elim h) fun _ m4 ⟨⟨n1, hP1⟩, hm4⟩ => ?_
    subst hm4
    refine ⟨n1, ?_⟩
    cases n1 with
    | zero => exact False.elim hP1
    | succ _ =>
      dsimp only [lkAddIndMkRecInfosP1] at hP1 ⊢; rw [ite_eq_left (by decide)] at hP1 ⊢
      rcases hP1 with ⟨n2, hP2⟩
      refine ⟨n2, ?_⟩
      cases n2 with
      | zero => exact False.elim hP2
      | succ _ =>
        dsimp only [lkAddIndMkRecInfosP2] at hP2 ⊢; rw [ite_eq_left (by decide)] at hP2 ⊢
        dsimp only [Env.InductiveWp6.cDecs] at hP2 ⊢
        refine wp6_cDec_mono (hDecEq _ _ m1 hP2) fun _ ⟨d1, hm5⟩ => ?_
        subst hm5
        refine wp6_cDec_mono (hDecEq _ _ m1 d1) fun _ ⟨d2, hm6⟩ => ?_
        subst hm6
        refine wp6_cDec_mono (hDecEq _ _ m1 d2) fun _ ⟨⟨h1, h2⟩, hm7⟩ => ?_
        subst hm7; exact ⟨h1, h2, raw, hr0, by fperm hP⟩

/-- **Concrete Real-`Mem 64` Stage-11 `mk_rec_rules` Fast-Path (`nvSL_stage11_mkRecRules_zero`)**:
runs `sfIndStage11_mkRecRules_sem` on `"lean__add_inductive_fn__mk_rec_rules"` (`lkIndPreK 38
nvSLBotEnv nvSLBotPsi nvSLRo`) over `nvSLMemSt11` (`hasLE = 0#32 → lk_list_nil → 1#64`; no full
`lkAddIndDeclRecsSpec` or `lkAddIndChkRecsSpec` concrete execution is included in this shard). -/
theorem nvSL_stage11_mkRecRules_zero :
    lkIndPreK 38 nvSLBotEnv nvSLBotPsi nvSLRo "lean__add_inductive_fn__mk_rec_rules" ty6 tyExpE
      (nvSLRtAddr, nvSLStAddr, 0#64, 0#64, 0#64, 0#64, ()) nvSLMemSt11
      (fun (ok, raw, err, ()) m' =>
        ok = true ∧ raw = 1#64 ∧ err = 0#32 ∧ m' = nvSLMemSt11)
      (fun _ _ _ _ => False) := by
  have hPin : (cell (t := i32) (nvSLStAddr + 268#64) 0#32 ⋆ emp) nvSLMemSt11 := by
    rw [sep_emp]; rfl
  have hNil : Env.InductiveWp6.cCall1 (lkIndPreK 37 nvSLBotEnv nvSLBotPsi nvSLRo)
      "lk_list_nil" [] i64 () (fun nil m1 => nil = 1#64 ∧ m1 = nvSLMemSt11) nvSLMemSt11 := by
    refine ⟨fun (nil, ()) m1 => nil = 1#64 ∧ m1 = nvSLMemSt11,
      lkIndPreK_enter_w4_loops (k := 37)
        (e := ⟨"lk_list_nil", [], ty1, lkListNilSpec, false⟩)
        hni_list_nil_37_sl hni_own_list_nil_sl hInW4_list_nil_sl mem_list_nil_w4_sl ⟨rfl, rfl⟩,
      fun ⟨_, ⟨⟩⟩ _ h => h⟩
  have hBase : lkIndPreK 38 nvSLBotEnv nvSLBotPsi nvSLRo "lean__add_inductive_fn__mk_rec_rules"
      ty6 tyExpE (nvSLRtAddr, nvSLStAddr, 0#64, 0#64, 0#64, 0#64, ()) nvSLMemSt11
      (fun (ok, raw, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = nvSLMemSt11)
      (fun _ _ _ _ => False) := by
    refine lkIndPre38_enter_mk_rec_rules ?_
    dsimp only [lkAddIndMkRecRulesSpec]
    refine ⟨0#32, emp, hPin, ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    exact wp6_cCall1_mono (b := i64) hNil fun nil m1 ⟨_, hm1⟩ => ⟨rfl, rfl, hm1⟩
  have hRes := sfIndStage11_mkRecRules_sem
    (PostRules := fun raw m' => raw = 1#64 ∧ m' = nvSLMemSt11)
    hPin (fun _ K hC => by
      rcases hC with ⟨K1, hRaw, hK1⟩
      obtain ⟨K2, hNilS, hK2⟩ := lkIndPreK_unwrap_w4_loops (k := 37)
        (e := ⟨"lk_list_nil", [], ty1, lkListNilSpec, false⟩)
        hni_list_nil_37_sl hni_own_list_nil_sl hInW4_list_nil_sl mem_list_nil_w4_sl hRaw
      have hAt1 : K 1#64 nvSLMemSt11 :=
        hK1 (1#64, ()) nvSLMemSt11 (hK2 (1#64, ()) nvSLMemSt11 hNilS)
      exact wp6_cCall1_mono (b := i64) hNil fun nil m1 ⟨h1, hm1⟩ => by
        subst h1; subst hm1; exact ⟨hAt1, rfl, rfl⟩)
    (fun hne => absurd rfl hne) hBase
  exact lkIndPreK_post_mono 38 nvSLBotEnv nvSLBotPsi nvSLRo hRes
    fun ⟨ok, raw, err, ⟨⟩⟩ m' ⟨⟨h1, h2, h3⟩, hp⟩ =>
      let ⟨hr, _⟩ := hp h1; ⟨h1, hr, h2, h3⟩

/-! ## 3. Concrete `LkEnv` Incremental-Extension Chains (`False` & `Eq`) -/

/-- Concrete `LkInductiveType` for `False`. -/
@[expose] def nvSLFalseType : LkInductiveType :=
  { name := .str .anonymous "False".toUTF8.toList, type := .sort .zero, ctors := [] }

/-- Concrete `LkInductiveVal` for `False` (Stage 8). -/
@[expose] def nvSLFalseIndVal : LkInductiveVal :=
  { toConstantVal := ⟨.str .anonymous "False".toUTF8.toList, [], .sort .zero⟩
  , numParams := 0, numIndices := 0, all := [.str .anonymous "False".toUTF8.toList], ctors := []
  , numNested := 0, isRec := false, isUnsafe := false, isImpredicative := true
  , isK := false, hasProjections := false, hasEta := false, hasLargeElim := true
  , isReflexive := false }

/-- Concrete `LkRecursorVal` for `False.rec` (Stage 11). -/
@[expose] def nvSLFalseRecVal : LkRecursorVal :=
  { toConstantVal :=
      ⟨.str (.str .anonymous "False".toUTF8.toList) "rec".toUTF8.toList,
       [.str .anonymous "u".toUTF8.toList], .sort .zero⟩
  , all := [.str .anonymous "False".toUTF8.toList], numParams := 0, numIndices := 0
  , numMotives := 1, numMinors := 0, rules := [], k := false, isUnsafe := false }

/-- Concrete Stage 8 → Stage 11 `LkEnv` chain for `False` (using placeholder `.sort .zero` types
and `rules := []`): proves `LkIndAddedDomain`, `AddInductDomainClosed`, `LkIndStage8Entry`, and
exact `canonFalseDecl` agreement. -/
theorem nvSL_envFalse_domain :
    ∃ lkenv8 lkenv11 : LkEnv,
      nvSLEmptyEnv.addConst (.inductInfo nvSLFalseIndVal) = some lkenv8 ∧
      lkenv8.addConst (.recInfo nvSLFalseRecVal) = some lkenv11 ∧
      LkEnvExtends nvSLEmptyEnv lkenv11 ∧
      AddInductDomainClosed nvSLEmptyEnv lkenv11 [nvSLFalseType] ∧
      LkIndStage8Entry lkenv11 [] 0 [nvSLFalseType] canonFalseDecl nvSLFalseType
        { name := VName.mkStr1 "False", indices := [], ctors := [] } ∧
      bsKissatVInductDecl .indFalse = canonFalseDecl := by
  let nmF : LkName := .str .anonymous "False".toUTF8.toList
  let nmFR : LkName := .str nmF "rec".toUTF8.toList
  have hneFR : nmF ≠ nmFR := fun h => by
    dsimp only [nmF, nmFR] at h; injection h with h1 _; cases h1
  let e8 : LkEnv := { nvSLEmptyEnv with constants := [(nmF, .inductInfo nvSLFalseIndVal)] }
  let e11 : LkEnv := { e8 with
    constants := [(nmFR, .recInfo nvSLFalseRecVal), (nmF, .inductInfo nvSLFalseIndVal)] }
  have h8 : nvSLEmptyEnv.addConst (.inductInfo nvSLFalseIndVal) = some e8 := rfl
  have h11 : e8.addConst (.recInfo nvSLFalseRecVal) = some e11 := by
    have hbeq : (nmF == nmFR) = false := beq_false_of_ne hneFR
    change (if (Option.map Prod.snd (List.find? (fun p => p.1 == nmFR)
        [(nmF, LkConstInfo.inductInfo nvSLFalseIndVal)])).isSome
      then none else some e11) = some e11
    simp [List.find?, hbeq]
  have hd0 := lkIndAddedDomain_refl nvSLEmptyEnv
  have hd8 := lkIndAddedDomain_addConst hd0 h8
  have hd11 := lkIndAddedDomain_addConst hd8 h11
  have hCls : AddInductDomainClosed nvSLEmptyEnv e11 [nvSLFalseType] := by
    refine lkIndAddedDomain_to_domainClosed hd11 fun p hp => ?_
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, nvSLFalseType, rfl, Or.inl ⟨rfl, nvSLFalseIndVal, rfl⟩⟩
    · exact ⟨0, nvSLFalseType, rfl, Or.inr (Or.inr ⟨rfl, nvSLFalseRecVal, rfl⟩)⟩
  refine ⟨e8, e11, h8, h11, hd11.1, hCls, ?_, rfl⟩
  have hf8 : e8.find? nmF = some (.inductInfo nvSLFalseIndVal) :=
    (lkEnv_addConst_facts h8).2.2.1
  have hf11 : e11.find? nmF = some (.inductInfo nvSLFalseIndVal) :=
    (lkEnv_addConst_facts h11).2.1.2.2 _ _ hf8
  exact ⟨nvSLFalseIndVal, hf11, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete `LkInductiveType` for `Eq`. -/
@[expose] def nvSLEqType : LkInductiveType :=
  { name := .str .anonymous "Eq".toUTF8.toList, type := .sort .zero
  , ctors := [{ name := .str (.str .anonymous "Eq".toUTF8.toList) "refl".toUTF8.toList
              , type := .sort .zero }] }

/-- Concrete `LkInductiveVal` for `Eq` (Stage 8). -/
@[expose] def nvSLEqIndVal : LkInductiveVal :=
  { toConstantVal :=
      ⟨.str .anonymous "Eq".toUTF8.toList, [.str .anonymous "u".toUTF8.toList], .sort .zero⟩
  , numParams := 2, numIndices := 1, all := [.str .anonymous "Eq".toUTF8.toList]
  , ctors := [.str (.str .anonymous "Eq".toUTF8.toList) "refl".toUTF8.toList]
  , numNested := 0, isRec := false, isUnsafe := false, isImpredicative := true
  , isK := true, hasProjections := false, hasEta := false, hasLargeElim := true
  , isReflexive := false }

/-- Concrete `LkConstructorVal` for `Eq.refl` (Stage 9). -/
@[expose] def nvSLEqReflVal : LkConstructorVal :=
  { toConstantVal :=
      ⟨.str (.str .anonymous "Eq".toUTF8.toList) "refl".toUTF8.toList,
       [.str .anonymous "u".toUTF8.toList], .sort .zero⟩
  , induct := .str .anonymous "Eq".toUTF8.toList
  , cidx := 0, numParams := 2, numFields := 0, isUnsafe := false }

/-- Concrete `LkRecursorVal` for `Eq.rec` (Stage 11). -/
@[expose] def nvSLEqRecVal : LkRecursorVal :=
  { toConstantVal :=
      ⟨.str (.str .anonymous "Eq".toUTF8.toList) "rec".toUTF8.toList,
       [.str .anonymous "u_1".toUTF8.toList, .str .anonymous "u".toUTF8.toList], .sort .zero⟩
  , all := [.str .anonymous "Eq".toUTF8.toList], numParams := 2, numIndices := 1
  , numMotives := 1, numMinors := 1, rules := [], k := true, isUnsafe := false }

/-- Concrete Stage 8 → Stage 9 → Stage 11 `LkEnv` chain for `Eq` (using placeholder `.sort .zero`
types and `rules := []`): proves `LkIndAddedDomain`, `AddInductDomainClosed`, `LkIndStage9Entry`,
and `canonEqDecl` agreement. -/
theorem nvSL_envEq_domain :
    ∃ lkenv8 lkenv9 lkenv11 : LkEnv,
      nvSLEmptyEnv.addConst (.inductInfo nvSLEqIndVal) = some lkenv8 ∧
      lkenv8.addConst (.ctorInfo nvSLEqReflVal) = some lkenv9 ∧
      lkenv9.addConst (.recInfo nvSLEqRecVal) = some lkenv11 ∧
      LkEnvExtends nvSLEmptyEnv lkenv11 ∧
      AddInductDomainClosed nvSLEmptyEnv lkenv11 [nvSLEqType] ∧
      LkIndStage9Entry lkenv11 [.str .anonymous "u".toUTF8.toList] 2 nvSLEqType
        { name := .str (.str .anonymous "Eq".toUTF8.toList) "refl".toUTF8.toList
        , type := .sort .zero }
        { name := vNameEqRefl, fields := [], fieldSorts := [], indices := [.bvar 0] } 0 ∧
      bsKissatVInductDecl .indEq = canonEqDecl := by
  let nmE : LkName := .str .anonymous "Eq".toUTF8.toList
  let nmERf : LkName := .str nmE "refl".toUTF8.toList
  let nmERc : LkName := .str nmE "rec".toUTF8.toList
  have hne1 : nmE ≠ nmERf := fun h => by
    dsimp only [nmE, nmERf] at h; injection h with h1 _; cases h1
  have hne2 : nmE ≠ nmERc := fun h => by
    dsimp only [nmE, nmERc] at h; injection h with h1 _; cases h1
  have hne3 : nmERf ≠ nmERc := lkName_str2_ne_of_snd_sl "Eq" "refl" "rec" (by decide)
  let e8 : LkEnv := { nvSLEmptyEnv with constants := [(nmE, .inductInfo nvSLEqIndVal)] }
  let e9 : LkEnv := { e8 with
    constants := [(nmERf, .ctorInfo nvSLEqReflVal), (nmE, .inductInfo nvSLEqIndVal)] }
  let e11 : LkEnv := { e9 with
    constants := [(nmERc, .recInfo nvSLEqRecVal), (nmERf, .ctorInfo nvSLEqReflVal),
                  (nmE, .inductInfo nvSLEqIndVal)] }
  have h8 : nvSLEmptyEnv.addConst (.inductInfo nvSLEqIndVal) = some e8 := rfl
  have h9 : e8.addConst (.ctorInfo nvSLEqReflVal) = some e9 := by
    have hbeq1 : (nmE == nmERf) = false := beq_false_of_ne hne1
    change (if (Option.map Prod.snd (List.find? (fun p => p.1 == nmERf)
        [(nmE, LkConstInfo.inductInfo nvSLEqIndVal)])).isSome
      then none else some e9) = some e9
    simp [List.find?, hbeq1]
  have h11 : e9.addConst (.recInfo nvSLEqRecVal) = some e11 := by
    have hbeq2 : (nmE == nmERc) = false := beq_false_of_ne hne2
    have hbeq3 : (nmERf == nmERc) = false := beq_false_of_ne hne3
    change (if (Option.map Prod.snd (List.find? (fun p => p.1 == nmERc)
        [(nmERf, LkConstInfo.ctorInfo nvSLEqReflVal),
         (nmE, LkConstInfo.inductInfo nvSLEqIndVal)])).isSome
      then none else some e11) = some e11
    simp [List.find?, hbeq2, hbeq3]
  have hd11 := lkIndAddedDomain_addConst
    (lkIndAddedDomain_addConst (lkIndAddedDomain_addConst (lkIndAddedDomain_refl nvSLEmptyEnv) h8)
      h9) h11
  have hCls : AddInductDomainClosed nvSLEmptyEnv e11 [nvSLEqType] := by
    refine lkIndAddedDomain_to_domainClosed hd11 fun p hp => ?_
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, nvSLEqType, rfl, Or.inl ⟨rfl, nvSLEqIndVal, rfl⟩⟩
    · exact ⟨0, nvSLEqType, rfl, Or.inr (Or.inl ⟨0, _, rfl, rfl, nvSLEqReflVal, rfl⟩)⟩
    · exact ⟨0, nvSLEqType, rfl, Or.inr (Or.inr ⟨rfl, nvSLEqRecVal, rfl⟩)⟩
  refine ⟨e8, e9, e11, h8, h9, h11, hd11.1, hCls, ?_, rfl⟩
  have hf9 : e9.find? nmERf = some (.ctorInfo nvSLEqReflVal) :=
    (lkEnv_addConst_facts h9).2.2.1
  have hf11 : e11.find? nmERf = some (.ctorInfo nvSLEqReflVal) :=
    (lkEnv_addConst_facts h11).2.1.2.2 _ _ hf9
  exact ⟨nvSLEqReflVal, hf11, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Non-Vacuous `0`-Hyp Headline Witness (`isForall = false`) -/

/-- **Headline `0`-Hyp Real-`Mem 64` & `LkEnv` Witness (`nv_indLoopsSemLate_zero_hyp_witness`)**:
unconditionally combines the 0-iteration Stage-8/9 executions (`lkIndPreK 30/33`, `nvSLBotEnv`/
`nvSLBotPsi`, degenerate `nvSLDen`, `indSz = 0#64` / `tys = []`), Stage-10 `M = 0` allocation-frame
execution under synthetic stub `nvSLStage10Env`, Stage-11 `mk_rec_rules` `hasLE = 0#32` fast-path
under `nvSLBotEnv`/`nvSLBotPsi` (no full Stage-11/12 concrete loops), placeholder-type (`.sort
.zero`, `rules := []`) `False`/`Eq` `LkEnv` domain-closure chains, and canonical-hook exactness
across all 6 `bs_kissat` shapes. -/
theorem nv_indLoopsSemLate_zero_hyp_witness :
    lkAddIndDeclareTypesSpec (lkIndPreK 30 nvSLBotEnv nvSLBotPsi nvSLRo)
      (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt8Eq
      (fun (ok, err, ()) m' =>
        ok = true ∧ (ok = false → err ≠ 0#32) ∧ (ok = true → err = 0#32 ∧ m' = nvSLMemSt8Eq))
      (fun _ _ _ _ => False) ∧
    lkAddIndDeclareCtorsSpec (lkIndPreK 33 nvSLBotEnv nvSLBotPsi nvSLRo)
      (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt9
      (fun (ok, err, ()) m' =>
        ok = true ∧ (ok = false → err ≠ 0#32) ∧ (ok = true → err = 0#32 ∧ m' = nvSLMemSt9))
      (fun _ _ _ _ => False) ∧
    lkAddIndMkRecInfosSpec nvSLStage10Env (nvSLRtAddr, nvSLStAddr, ()) nvSLMemSt10
      (fun (ok, err, ()) m' =>
        ok = true ∧ err = 0#32 ∧ ∃ raw, raw ≠ 0#64 ∧
        (cell64 (nvSLStAddr + 8#64) nvSLPoolAddr ⋆
         cell64 (nvSLStAddr + 152#64) raw ⋆
         cell64 (nvSLStAddr + 160#64) 0#64 ⋆
         cell64 (nvSLStAddr + 176#64) 0#64) m')
      (fun _ _ _ _ => False) ∧
    lkIndPreK 38 nvSLBotEnv nvSLBotPsi nvSLRo "lean__add_inductive_fn__mk_rec_rules" ty6 tyExpE
      (nvSLRtAddr, nvSLStAddr, 0#64, 0#64, 0#64, 0#64, ()) nvSLMemSt11
      (fun (ok, raw, err, ()) m' =>
        ok = true ∧ raw = 1#64 ∧ err = 0#32 ∧ m' = nvSLMemSt11)
      (fun _ _ _ _ => False) ∧
    (∃ lkenv8 lkenv11 : LkEnv,
      nvSLEmptyEnv.addConst (.inductInfo nvSLFalseIndVal) = some lkenv8 ∧
      lkenv8.addConst (.recInfo nvSLFalseRecVal) = some lkenv11 ∧
      AddInductDomainClosed nvSLEmptyEnv lkenv11 [nvSLFalseType]) ∧
    (∃ lkenv8 lkenv9 lkenv11 : LkEnv,
      nvSLEmptyEnv.addConst (.inductInfo nvSLEqIndVal) = some lkenv8 ∧
      lkenv8.addConst (.ctorInfo nvSLEqReflVal) = some lkenv9 ∧
      lkenv9.addConst (.recInfo nvSLEqRecVal) = some lkenv11 ∧
      AddInductDomainClosed nvSLEmptyEnv lkenv11 [nvSLEqType]) ∧
    (∀ s ∈ bsKissatIndShape_all,
      (bsKissatVInductDecl s).types.length = 1 ∧
      (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
        vdC.allDeclaredNames = (bsKissatVInductDecl s).allDeclaredNames →
        bsKissatVInductDecl s = vdC)) :=
  ⟨nvSL_stage8_concrete, nvSL_stage9_concrete.1, nvSL_stage10_concrete,
    nvSL_stage11_mkRecRules_zero,
    let ⟨e8, e11, h8, h11, _, hcl, _, _⟩ := nvSL_envFalse_domain; ⟨e8, e11, h8, h11, hcl⟩,
    let ⟨e8, e9, e11, h8, h9, h11, _, hcl, _, _⟩ := nvSL_envEq_domain;
      ⟨e8, e9, e11, h8, h9, h11, hcl⟩,
    fun s _ => ⟨(bsKissatVInductDecl_meta_exact s).2.1, bsKissatVInductDecl_canon_agree s⟩⟩

end

-- Compile-time `0`-hyp (`isForall = false`) guard on headline witness!
#eval show Lean.CoreM Unit from do
  let ci ← Lean.getConstInfo ``nv_indLoopsSemLate_zero_hyp_witness
  if ci.type.isForall then
    throwError "nv_indLoopsSemLate_zero_hyp_witness MUST have 0 hypotheses (isForall = false)!"

/-! ## 5. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 nvSLRo
#assert_std3 nvSLBotEnv
#assert_std3 nvSLBotPsi
#assert_std3 nvSLRtAddr
#assert_std3 nvSLPoolAddr
#assert_std3 nvSLEnvAddr
#assert_std3 nvSLStAddr
#assert_std3 nvSLRawAddr
#assert_std3 nvSLDen
#assert_std3 nvSLEmptyEnv
#assert_std3 nvSLStage10Env
#assert_std3 nvSLMemSt8Eq
#assert_std3 nvSLMemSt9
#assert_std3 nvSLMemSt10
#assert_std3 nvSLMemSt11
#assert_std3 nvSL_stage8_concrete
#assert_std3 nvSL_stage9_concrete
#assert_std3 nvSL_stage10_concrete
#assert_std3 nvSL_stage11_mkRecRules_zero
#assert_std3 nvSLFalseType
#assert_std3 nvSLFalseIndVal
#assert_std3 nvSLFalseRecVal
#assert_std3 nvSL_envFalse_domain
#assert_std3 nvSLEqType
#assert_std3 nvSLEqIndVal
#assert_std3 nvSLEqReflVal
#assert_std3 nvSLEqRecVal
#assert_std3 nvSL_envEq_domain
#assert_std3 nv_indLoopsSemLate_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateWitness

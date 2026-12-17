/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Positive Concrete Non-Vacuity Witness (`SingleFile/UnivTcInferCoreWpWitness`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) unconditional (`0` hypotheses) positive non-vacuity witness
(`[P2-1]`) for the hardened Round-2 `TcInferLowerExt`, `TcInferCicMeta`, `TcEnvProjMeta`, and
`TcLowerDeepInferFramed` contracts on a concrete finite `Mem 64`, well-formed `VEnv` (`nvEnv.WF`),
and non-empty `LkHeapMap`:

- Concrete live heap objects `0x3000#64 ↦ .const (.str .anonymous "c") []`,
  `0x3100#64 ↦ .zero`, and `0x3200#64 ↦ .str .anonymous "c"`,
- Concrete 1-slot 16B-aligned slab allocator (`0x3ff0#64` bitmap + `0x4000#64` 16B `allocCap 8`
  buffer) with exact byte-conserving allocation, push/read (`u64VecMem_push_write`,
  `u64VecMem_getElem_cell`), and deallocation,
- Positive non-OOM witness calls to `lk_level_mk_imax` (`0x3100#64 ≠ 0#64`),
  `lk_expr_cheap_beta_reduce` (`0x3000#64 ≠ 0#64`), `lk_box` (`3#64 ↦ 7#64`) +
  `lk_tc_to_proj_idx` (`7#64 ↦ 3#64`), and `lk_tc_u64_vec_alloc` (`0x4000#64 ≠ 0#64`) +
  `lk_tc_u64_vec_free`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCoreWpWitness leaked arch imports: {arch.toList}"

private abbrev nvTc : BitVec 64 := 0x1000#64
private abbrev nvTcSt : BitVec 64 := 0x1100#64
private abbrev nvPool : BitVec 64 := 0x1200#64
private abbrev nvEnvP : BitVec 64 := 0x1300#64
private abbrev nvRt : BitVec 64 := 0x2000#64
private abbrev nvConstP : BitVec 64 := 0x3000#64
private abbrev nvLvl0 : BitVec 64 := 0x3100#64
private abbrev nvNameP : BitVec 64 := 0x3200#64
private abbrev nvVecMeta : BitVec 64 := 0x3ff0#64
private abbrev nvVec : BitVec 64 := 0x4000#64

private def nvConstNm : LkName := .str .anonymous [99]

private def nvEnv : Spec.VEnv :=
  VEnv.empty.addConstRaw (lkNameToVName nvConstNm) ⟨0, .sort .zero⟩

private theorem nvEnv_wf : nvEnv.WF :=
  .decl .empty (.ax (u := .succ .zero) rfl (.sortDF trivial trivial (fun _ => rfl))
    ⟨trivial, trivial⟩)

private def nvObjLvl0 : LkHeapObj :=
  { hdr := lkMkCtorHdr 0 0 0, cap := 16, pay := .ctor [] [] }

private def nvObjName : LkHeapObj :=
  { hdr := lkMkCtorHdr 1 2 8, cap := 32, pay := .ctor [1#64, 1#64] [] }

private def nvObjConst : LkHeapObj :=
  { hdr := lkMkCtorHdr 4 2 8, cap := 32,
    pay := .ctor [nvNameP, 1#64] (scalarToBytes i64 (LkExpr.const nvConstNm []).data) }

private def nvH0 : LkHeapMap :=
  ((LkHeapMap.empty.insert nvLvl0 nvObjLvl0).insert nvNameP nvObjName).insert nvConstP nvObjConst

private def nvDen : TcHeapDen where
  expr  := fun H p e  =>
    (∃ o, H nvConstP = some o ∧ o.pay = nvObjConst.pay ∧ o.hdr.tag = 4) ∧
    p = nvConstP ∧ e = .const nvConstNm []
  level := fun H p u  =>
    (∃ o, H nvLvl0 = some o ∧ o.pay = nvObjLvl0.pay ∧ o.hdr.tag = 0) ∧
    p = nvLvl0 ∧ LkLevelEquivIn [] .zero u
  lit   := fun _ _ _  => False
  lps   := fun _ p xs => p = 1#64 ∧ xs = []
  name  := fun H p nm =>
    (∃ o, H nvNameP = some o ∧ o.pay = nvObjName.pay ∧ o.hdr.tag = 1) ∧
    p = nvNameP ∧ nm = nvConstNm
  nat   := fun _ b n  => b = (BitVec.ofNat 64 n <<< 1#64) ||| 1#64 ∧ n < 2 ^ 63

private def nvMetaByte (b : UInt8) : Mem 64 := (∅ : Mem 64).insert nvVecMeta b

private def nvCellsMem (head : BitVec 64) : Mem 64 → Prop :=
  cell64 nvTc nvTcSt ⋆ (cell64 (nvTc + 8#64) head ⋆ (cell64 (nvTc + 16#64) 0#64 ⋆
  (cell (t := i32) (nvTc + 32#64) 0#32 ⋆ (cell (t := i32) (nvTc + 72#64) 0#32 ⋆
  (cell64 nvTcSt nvRt ⋆ (cell64 (nvTcSt + 8#64) nvPool ⋆ cell64 (nvTcSt + 16#64) nvEnvP))))))

private def nvInvH (H : LkHeapMap) (ext : AllocMap) (head : BitVec 64) (Δ : VLCtx)
    (lps : List LkName) (_k : Nat) (m : Mem 64) : Prop :=
  H = nvH0 ∧ head = 1#64 ∧ Δ = .empty ∧ lps = [] ∧
  (ext = AllocMap.empty ∨ ext = allocMapAdd AllocMap.empty nvVec 1#64) ∧
  (nvCellsMem head ⋆
    (if ext nvVec = none then Eq (nvMetaByte 0) ⋆ region nvVec (allocCap 8)
     else Eq (nvMetaByte 1))) m

private theorem nv_lvl0_equiv {u : LkLevel} (h : LkLevelEquivIn [] .zero u) :
    (∀ ρ, u.eval ρ = 0) ∧ ∃ u', lkLevelToVLevel [] u = some u' := by
  rcases h with rfl | ⟨hev, _, hu2⟩
  · exact ⟨fun _ => rfl, .zero, rfl⟩
  · exact ⟨fun ρ => (hev ρ).symm, hu2⟩

private theorem nv_meta_get_set {b0 b1 : UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq (nvMetaByte b0) ⋆ R) m) :
    m[nvVecMeta]? = some b0 ∧ (Eq (nvMetaByte b1) ⋆ R) (m.insert nvVecMeta b1) := by
  obtain ⟨m1, m2, hu, hd, rfl, hR⟩ := sep_iff.mp h
  have hmem1 : nvVecMeta ∈ nvMetaByte b0 := by simp [nvMetaByte]
  have hnm2 : nvVecMeta ∉ m2 := fun h2 =>
    (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd nvVecMeta)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem1, h2⟩)
  have hget : m[nvVecMeta]? = some b0 := by
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnm2]; simp [nvMetaByte]
  refine ⟨hget, sep_iff.mpr ⟨nvMetaByte b1, m2, ?_, ?_, rfl, hR⟩⟩
  · apply Std.ExtHashMap.ext_getElem?; intro k
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_insert]
    by_cases hk : nvVecMeta = k
    · subst hk
      rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_eq_none hnm2]
      simp [nvMetaByte]
    · simp [nvMetaByte, hk, Std.ExtHashMap.getElem?_union]
  · rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have hkEq : nvVecMeta = k := by simpa [nvMetaByte] using hk.1
    exact hnm2 (hkEq ▸ hk.2)

private theorem nv_box_and_one (x : BitVec 64) :
    (((x <<< 1#64) ||| 1#64) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases k with
  | zero => simp
  | succ k' => simp [BitVec.getLsbD_one]

private theorem nv_box_unbox (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    (((x <<< 1#64) ||| 1#64) >>> 1#64) = x := by
  apply BitVec.eq_of_toNat_eq
  have hsh : (x <<< 1#64).toNat = x.toNat * 2 := by
    change (x <<< 1).toNat = x.toNat * 2
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have hor : ((x <<< 1#64) ||| 1#64).toNat = x.toNat * 2 + 1 := by
    rw [BitVec.toNat_or, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i' =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1 : (x.toNat * 2) / 2 = x.toNat := by omega
      have h2 : (1 : Nat) / 2 = 0 := rfl
      have h3 : (x.toNat * 2 + 1) / 2 = x.toNat := by omega
      rw [h1, h2, h3, Nat.zero_testBit, Bool.or_false]
  change ((x <<< 1#64 ||| 1#64) >>> 1).toNat = x.toNat
  rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

private theorem nv_lkApps_ne_const : ∀ {hd : LkExpr} {args : List LkExpr} {nm us},
    args ≠ [] → lkApps hd args ≠ .const nm us
  | _, [], _, _, h => (h rfl).elim
  | _, [_], _, _, _ => by simp [lkApps]
  | hd, a :: _ :: _, _, _, _ => nv_lkApps_ne_const (hd := .app hd a) (by simp)

private theorem nv_u64VecMem_to_region {data sz cap : BitVec 64} {ptrs : List (BitVec 64)}
    {m : Mem 64} (hc : cap ≠ 0#64) (hv : u64VecMem data sz cap ptrs m) :
    region data (allocCap (cap.toNat * 8)) m := by
  simp only [u64VecMem, hc, ↓reduceIte] at hv
  obtain ⟨_, _, hlen, hszLe, hcapMax, hcapAc, _, hsep⟩ := hv
  have hsz8 : sz.toNat * 8 ≤ allocCap (cap.toNat * 8) := by omega
  have hreg1 : (region data (sz.toNat * 8) ⋆
      region (data + sz * 8#64) (allocCap (cap.toNat * 8) - sz.toNat * 8)) m :=
    sep_mono (fun _ h1 => by
      have h := array64_to_region (by omega) h1
      simpa [hlen, Nat.mul_comm] using h) hsep
  have hmul : sz * 8#64 = BitVec.ofNat 64 (sz.toNat * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmul, ← region_split (by omega), Nat.add_sub_of_le hsz8] at hreg1
  exact hreg1

private theorem nv_allocCap8 : allocCap 8 = 16 := by decide

private theorem nv_mem_disj_union {P Q : Mem 64 → Prop} {lo1 hi1 lo2 hi2 : Nat} {m1 m2 : Mem 64}
    (h1 : P m1) (h2 : Q m2)
    (hb1 : ∀ a ∈ m1, lo1 ≤ a.toNat ∧ a.toNat < hi1)
    (hb2 : ∀ a ∈ m2, lo2 ≤ a.toNat ∧ a.toNat < hi2)
    (hle1 : lo1 ≤ hi1) (hle2 : lo2 ≤ hi2) (hdisj : hi1 ≤ lo2) :
    (P ⋆ Q) (m1 ∪ m2) ∧ ∀ a ∈ (m1 ∪ m2), lo1 ≤ a.toNat ∧ a.toNat < hi2 := by
  have hd : m1 ∩ m2 = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [Std.ExtHashMap.mem_inter_iff] at ha
    have := hb1 a ha.1; have := hb2 a ha.2; omega
  refine ⟨sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩, fun a ha => ?_⟩
  have hsome : (m1 ∪ m2)[a]?.isSome := Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha
  rw [Std.ExtHashMap.getElem?_union] at hsome
  cases hm2 : m2[a]? with
  | some v2 =>
    have ha2 : a ∈ m2 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm2])
    have := hb2 a ha2; omega
  | none =>
    rw [hm2] at hsome
    have ha1 : a ∈ m1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa using hsome)
    have := hb1 a ha1; omega

private theorem nv_at_range {bs : List UInt8} {base : BitVec 64}
    (hfit : base.toNat + bs.length < 2 ^ 64) :
    ∀ a ∈ bs.At base, base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length := by
  intro a ha
  rw [mem_At_iff] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem nv_m0_exists : ∃ m0 : Mem 64, nvInvH nvH0 AllocMap.empty 1#64 .empty [] 0 m0 := by
  have c1 := nv_at_range (bs := scalarToBytes i64 nvTcSt) (base := nvTc)
    (by rw [scalarToBytes_length]; decide)
  have c2 := nv_at_range (bs := scalarToBytes i64 1#64) (base := nvTc + 8#64)
    (by rw [scalarToBytes_length]; decide)
  have c3 := nv_at_range (bs := scalarToBytes i64 0#64) (base := nvTc + 16#64)
    (by rw [scalarToBytes_length]; decide)
  have c4 := nv_at_range (bs := scalarToBytes i32 0#32) (base := nvTc + 32#64)
    (by rw [scalarToBytes_length]; decide)
  have c5 := nv_at_range (bs := scalarToBytes i32 0#32) (base := nvTc + 72#64)
    (by rw [scalarToBytes_length]; decide)
  have c6 := nv_at_range (bs := scalarToBytes i64 nvRt) (base := nvTcSt)
    (by rw [scalarToBytes_length]; decide)
  have c7 := nv_at_range (bs := scalarToBytes i64 nvPool) (base := nvTcSt + 8#64)
    (by rw [scalarToBytes_length]; decide)
  have c8 := nv_at_range (bs := scalarToBytes i64 nvEnvP) (base := nvTcSt + 16#64)
    (by rw [scalarToBytes_length]; decide)
  have cm : ∀ a ∈ nvMetaByte 0, nvVecMeta.toNat ≤ a.toNat ∧ a.toNat < nvVecMeta.toNat + 1 := by
    intro a ha; have heq : nvVecMeta = a := by simpa [nvMetaByte] using ha
    subst heq; omega
  have cv := nv_at_range (bs := List.replicate (allocCap 8) 0) (base := nvVec)
    (by simp [nv_allocCap8])
  simp only [scalarToBytes_length, Ty.bytes] at c1 c2 c3 c4 c5
  simp only [scalarToBytes_length, List.length_replicate, nv_allocCap8, Ty.bytes] at c6 c7 c8 cv
  have h12 := nv_mem_disj_union (P := cell64 nvTc nvTcSt) (Q := cell64 (nvTc + 8#64) 1#64)
    rfl rfl c1 c2 (by decide) (by decide) (by decide)
  have h13 := nv_mem_disj_union (Q := cell64 (nvTc + 16#64) 0#64) h12.1 rfl h12.2 c3
    (by decide) (by decide) (by decide)
  have h14 := nv_mem_disj_union (Q := cell (t := i32) (nvTc + 32#64) 0#32)
    h13.1 rfl h13.2 c4 (by decide) (by decide) (by decide)
  have h15 := nv_mem_disj_union (Q := cell (t := i32) (nvTc + 72#64) 0#32)
    h14.1 rfl h14.2 c5 (by decide) (by decide) (by decide)
  have h16 := nv_mem_disj_union (Q := cell64 nvTcSt nvRt) h15.1 rfl h15.2 c6
    (by decide) (by decide) (by decide)
  have h17 := nv_mem_disj_union (Q := cell64 (nvTcSt + 8#64) nvPool) h16.1 rfl h16.2 c7
    (by decide) (by decide) (by decide)
  have h18 := nv_mem_disj_union (Q := cell64 (nvTcSt + 16#64) nvEnvP) h17.1 rfl h17.2 c8
    (by decide) (by decide) (by decide)
  have hmv := nv_mem_disj_union (P := Eq (nvMetaByte 0)) (Q := region nvVec (allocCap 8))
    rfl ⟨List.replicate (allocCap 8) 0, List.length_replicate, rfl⟩ cm cv
    (by decide) (by decide) (by decide)
  have hall := nv_mem_disj_union h18.1 hmv.1 h18.2 hmv.2 (by decide) (by decide) (by decide)
  exact ⟨_, rfl, rfl, rfl, rfl, Or.inl rfl,
    by simpa [nvCellsMem, AllocMap.empty, sep_assoc] using hall.1⟩

private def nvGammaExt : Env := fun nm as bs xs m Q _ =>
  match nm with
  | "lk_inc" => if h : bs = [] then (h ▸ Q) () m else False
  | "lk_dec" => if h : bs = [i32] then (h ▸ Q) (0#32, ()) m else False
  | "lk_tc_set_err" => if h : bs = [] then (h ▸ Q) () m else False
  | "lk_obj_tag" => if h : bs = [i32] then (h ▸ Q) (4#32, ()) m else False
  | "lk_ctor_get" =>
    if h1 : as = [i64, i32] then if h2 : bs = [i64] then
      let (_, idx, ()) := h1 ▸ xs
      (h2 ▸ Q) (if idx = 0#32 then nvNameP else 1#64, ()) m
    else False else False
  | "lk_expr_binder_info" => if h : bs = [i32] then (h ▸ Q) (0#32, ()) m else False
  | "lk_expr_has_loose_bvars" => if h : bs = [i32] then (h ▸ Q) (0#32, ()) m else False
  | "lk_list_length" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_tc_check_level" => if h : bs = [i32] then (h ▸ Q) (1#32, ()) m else False
  | "lk_name_eq" => if h : bs = [i32] then (h ▸ Q) (1#32, ()) m else False
  | "lk_env_find_rt" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_tc_to_proj_idx" =>
    if h1 : as = [i64] then if h2 : bs = [i64] then
      let x := (h1 ▸ xs).1
      (h2 ▸ Q) (if (x &&& 1#64) = 0#64 then 0xFFFFFFFFFFFFFFFF#64 else x >>> 1#64, ()) m
    else False else False
  | "lk_box" =>
    if h1 : as = [i64] then if h2 : bs = [i64] then
      let i := (h1 ▸ xs).1
      (h2 ▸ Q) ((i <<< 1#64) ||| 1#64, ()) m
    else False else False
  | "lk_expr_mk_proj" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_mk_sort" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_level_mk_imax" => if h : bs = [i64] then (h ▸ Q) (nvLvl0, ()) m else False
  | "lk_expr_instantiate_lparams" => if h : bs = [i64] then (h ▸ Q) (nvConstP, ()) m else False
  | "lk_expr_cheap_beta_reduce" => if h : bs = [i64] then (h ▸ Q) (nvConstP, ()) m else False
  | "lk_expr_instantiate1" => if h : bs = [i64] then (h ▸ Q) (nvConstP, ()) m else False
  | "lk_expr_instantiate_rev" => if h : bs = [i64] then (h ▸ Q) (nvConstP, ()) m else False
  | "lk_lctx_mk_cdecl_fresh" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_lctx_mk_ldecl_fresh" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_lctx_mk_pi" => if h : bs = [i64] then (h ▸ Q) (nvConstP, ()) m else False
  | "lk_lctx_validate_fvars" => if h : bs = [i32] then (h ▸ Q) (1#32, ()) m else False
  | "lk_tc_vec_next_cap" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_get_app_num_args" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_tc_u64_vec_alloc" =>
    if h1 : as = [i64, i64, i64] then if h2 : bs = [i64] then
      let (_, d, n, ()) := h1 ▸ xs
      if d = 0#64 ∧ n = 1#64 ∧ m[nvVecMeta]? = some 0 then
        (h2 ▸ Q) (nvVec, ()) (m.insert nvVecMeta 1)
      else (h2 ▸ Q) (0#64, ()) m
    else False else False
  | "lk_tc_u64_vec_free" =>
    if h1 : as = [i64, i64] then if h2 : bs = [] then
      let (_, d, ()) := h1 ▸ xs
      if d = nvVec ∧ m[nvVecMeta]? = some 1 then (h2 ▸ Q) () (m.insert nvVecMeta 0)
      else (h2 ▸ Q) () m
    else False else False
  | "lk_tc_obj_vec_free" =>
    if h1 : as = [i64, i64, i64] then if h2 : bs = [] then
      let (_, d, _, ()) := h1 ▸ xs
      if d = nvVec ∧ m[nvVecMeta]? = some 1 then (h2 ▸ Q) () (m.insert nvVecMeta 0)
      else (h2 ▸ Q) () m
    else False else False
  | _ => False

private theorem nv_inv_ptrs {H ext head Δ lps k m} (h : nvInvH H ext head Δ lps k m) :
    (∃ R1, (cell64 nvTc nvTcSt ⋆ R1) m) ∧
    (∃ R2, (cell64 nvTcSt nvRt ⋆ R2) m) ∧
    (∃ R3, (cell64 (nvTcSt + 8#64) nvPool ⋆ R3) m) ∧
    (∃ R4, (cell64 (nvTcSt + 16#64) nvEnvP ⋆ R4) m) ∧
    (∃ ds R5, (cell (t := i32) (nvTc + 32#64) ds ⋆ R5) m) ∧
    (∃ err R6, (cell (t := i32) (nvTc + 72#64) err ⋆ R6) m) := by
  obtain ⟨_, _, _, _, _, hmem⟩ := h
  unfold nvCellsMem at hmem
  simp only [sep_assoc] at hmem
  have peel : ∀ {A B X : Mem 64 → Prop} {mx : Mem 64},
      (A ⋆ B) mx → (∀ m', B m' → ∃ R, (X ⋆ R) m') → ∃ R, (X ⋆ R) mx :=
    fun {A B X mx} hm hk => by
    obtain ⟨m1, m2, hu, hd, hA, hB⟩ := sep_iff.mp hm
    obtain ⟨R, hXR⟩ := hk m2 hB
    exact ⟨A ⋆ R, by
      have t : (A ⋆ (X ⋆ R)) _ := sep_iff.mpr ⟨m1, m2, hu, hd, hA, hXR⟩
      rwa [sep_comm_l] at t⟩
  have p1 : ∃ R, (cell64 nvTc nvTcSt ⋆ R) m := ⟨_, hmem⟩
  have p4 : ∃ R, (cell (t := i32) (nvTc + 32#64) 0#32 ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => ⟨_, h⟩
  have p5 : ∃ R, (cell (t := i32) (nvTc + 72#64) 0#32 ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h => ⟨_, h⟩
  have p6 : ∃ R, (cell64 nvTcSt nvRt ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h =>
      ⟨_, h⟩
  have p7 : ∃ R, (cell64 (nvTcSt + 8#64) nvPool ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h =>
      peel h fun _ h => ⟨_, h⟩
  have p8 : ∃ R, (cell64 (nvTcSt + 16#64) nvEnvP ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h =>
      peel h fun _ h => peel h fun _ h => ⟨_, h⟩
  exact ⟨p1, p6, p7, p8, ⟨0#32, p4⟩, ⟨0#32, p5⟩⟩

private theorem nv_inv_lctx_save {H ext head Δ lps k m} {F : Mem 64 → Prop}
    (hm : (nvInvH H ext head Δ lps k ⋆ F) m) :
    LiveAnyIn H head ∧
    ∃ sn R, (cell64 (nvTc + 8#64) head ⋆ cell64 (nvTc + 16#64) sn ⋆ R) m ∧
      ∀ H' ext' head' Δ' k' m' (S : BitVec 64 → Prop) (F' : Mem 64 → Prop),
        HeapClosed H S → S head → LkHeapLeOn S H H' →
        (nvInvH H' ext' head' Δ' lps k' ⋆ F') m' →
        LiveAnyIn H' head' ∧
        ∃ oldN R', (cell64 (nvTc + 8#64) head' ⋆ cell64 (nvTc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (nvTc + 8#64) head ⋆ cell64 (nvTc + 16#64) sn ⋆ R') m'' →
            (nvInvH H' ext' head Δ lps k' ⋆ F') m'' := by
  have hsplit : ∀ {Hx extx headx Δx lpsx kx mx} {Fx : Mem 64 → Prop},
      (nvInvH Hx extx headx Δx lpsx kx ⋆ Fx) mx →
      ∃ Rx, (cell64 (nvTc + 8#64) headx ⋆ cell64 (nvTc + 16#64) 0#64 ⋆ Rx) mx ∧
        ∀ m'', (cell64 (nvTc + 8#64) headx ⋆ cell64 (nvTc + 16#64) 0#64 ⋆ Rx) m'' →
          (nvInvH Hx extx headx Δx lpsx kx ⋆ Fx) m'' := by
    intro Hx extx headx Δx lpsx kx mx Fx hmx
    obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, rfl, rfl, hext, hmem⟩, hF⟩ := sep_iff.mp hmx
    let Tail : Mem 64 → Prop :=
      cell (t := i32) (nvTc + 32#64) 0#32 ⋆ (cell (t := i32) (nvTc + 72#64) 0#32 ⋆
      (cell64 nvTcSt nvRt ⋆ (cell64 (nvTcSt + 8#64) nvPool ⋆ (cell64 (nvTcSt + 16#64) nvEnvP ⋆
      ((if extx nvVec = none then Eq (nvMetaByte 0) ⋆ region nvVec (allocCap 8)
        else Eq (nvMetaByte 1)) ⋆ Fx)))))
    have h0 : (cell64 nvTc nvTcSt ⋆ (cell64 (nvTc + 8#64) 1#64 ⋆
        (cell64 (nvTc + 16#64) 0#64 ⋆ Tail))) mx := by
      have t : ((nvCellsMem 1#64 ⋆
          (if extx nvVec = none then Eq (nvMetaByte 0) ⋆ region nvVec (allocCap 8)
           else Eq (nvMetaByte 1))) ⋆ Fx) mx := sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
      simpa only [nvCellsMem, Tail, sep_assoc] using t
    have h1 : (cell64 (nvTc + 8#64) 1#64 ⋆ cell64 (nvTc + 16#64) 0#64 ⋆
        (cell64 nvTc nvTcSt ⋆ Tail)) mx := by
      rw [← sep_assoc (cell64 (nvTc + 8#64) 1#64) (cell64 (nvTc + 16#64) 0#64),
        sep_comm_l] at h0
      exact h0
    refine ⟨cell64 nvTc nvTcSt ⋆ Tail, h1, fun m'' hm'' => ?_⟩
    have h2 : (cell64 nvTc nvTcSt ⋆ (cell64 (nvTc + 8#64) 1#64 ⋆
        (cell64 (nvTc + 16#64) 0#64 ⋆ Tail))) m'' := by
      rw [sep_comm_l, sep_assoc] at hm''; exact hm''
    have h3 : ((nvCellsMem 1#64 ⋆
        (if extx nvVec = none then Eq (nvMetaByte 0) ⋆ region nvVec (allocCap 8)
         else Eq (nvMetaByte 1))) ⋆ Fx) m'' := by
      simpa only [nvCellsMem, Tail, sep_assoc] using h2
    exact sep_mono (fun _ h => ⟨rfl, rfl, rfl, rfl, hext, h⟩) h3
  obtain ⟨_, _, _, _, ⟨hH, hhead, hΔ, hlps, _, _⟩, _⟩ := sep_iff.mp hm
  subst hH; subst hhead; subst hΔ; subst hlps
  obtain ⟨R, hR, _⟩ := hsplit hm
  refine ⟨liveAnyIn_one nvH0, 0#64, R, hR, fun H' ext' head' Δ' k' m' _ F' _ _ _ hm' => ?_⟩
  obtain ⟨_, _, _, _, ⟨hH', hhead', hΔ', _, _, _⟩, _⟩ := sep_iff.mp hm'
  subst hH'; subst hhead'; subst hΔ'
  obtain ⟨R', hR', hback⟩ := hsplit hm'
  exact ⟨liveAnyIn_one nvH0, 0#64, R', hR', hback⟩

private theorem nv_alloc_fresh_step {ext k m} {F : Mem 64 → Prop}
    (hm : (nvInvH nvH0 ext 1#64 .empty [] k ⋆ F) m) (hemp : ext = AllocMap.empty) :
    m[nvVecMeta]? = some 0 ∧
    (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] k ⋆
      region nvVec (allocCap 8) ⋆ F) (m.insert nvVecMeta 1) := by
  subst hemp
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, _, _, hmem⟩, hF⟩ := sep_iff.mp hm
  have hnone : AllocMap.empty nvVec = none := rfl
  rw [ite_eq_left hnone] at hmem
  have hmS : (Eq (nvMetaByte 0) ⋆ (nvCellsMem 1#64 ⋆ (region nvVec (allocCap 8) ⋆ F))) m := by
    have h0 : ((nvCellsMem 1#64 ⋆ (Eq (nvMetaByte 0) ⋆ region nvVec (allocCap 8))) ⋆ F) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
    rw [sep_assoc, sep_assoc, sep_comm_l] at h0; exact h0
  obtain ⟨hget0, hmUpd⟩ := nv_meta_get_set (b1 := 1) hmS
  refine ⟨hget0, ?_⟩
  have hneNone : ¬ (allocMapAdd AllocMap.empty nvVec 1#64) nvVec = none := by
    rw [allocMapAdd_lookup_self (by decide)]; simp
  have hmFin : ((nvCellsMem 1#64 ⋆ Eq (nvMetaByte 1)) ⋆
      (region nvVec (allocCap 8) ⋆ F)) (m.insert nvVecMeta 1) := by
    rw [sep_comm_l, ← sep_assoc (nvCellsMem 1#64)] at hmUpd; exact hmUpd
  have h1 : (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] k ⋆
      (region nvVec (allocCap 8) ⋆ F)) (m.insert nvVecMeta 1) :=
    sep_mono (fun _ hmx => ⟨rfl, rfl, rfl, rfl, Or.inr rfl, by
      rw [ite_eq_right hneNone]; exact hmx⟩) hmFin
  exact sep_reassoc_l h1

private theorem nv_free_common {H extBase head Δ lps k data sz cap ptrs m} {F : Mem 64 → Prop}
    (hnone : cap ≠ 0#64 → extBase data = none)
    (hm : (nvInvH H (allocMapAdd extBase data cap) head Δ lps k ⋆
      u64VecMem data sz cap ptrs ⋆ F) m) :
    ∃ m', m' = (if data = nvVec ∧ m[nvVecMeta]? = some 1 then m.insert nvVecMeta 0 else m) ∧
      (nvInvH H extBase head Δ lps k ⋆ F) m' := by
  obtain ⟨m1, m2, hu, hd, hIV, hF⟩ := sep_iff.mp hm
  obtain ⟨mI, mV, huI, hdI, ⟨rfl, rfl, rfl, rfl, hext, hmemI⟩, hV⟩ := sep_iff.mp hIV
  by_cases hc0 : cap = 0#64
  · subst hc0
    rw [allocMapAdd_zero] at hext hmemI
    simp only [u64VecMem, ↓reduceIte] at hV
    rcases hV with ⟨rfl, _, _, hEmp⟩
    have hmV : mV = ∅ := emp_iff.mp hEmp; subst hmV
    have hmI : mI = m1 := by
      rw [← huI]; apply Std.ExtHashMap.ext_getElem?; intro a
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]; simp
    subst hmI
    refine ⟨m, by simp [show (0#64 : BitVec 64) ≠ nvVec by decide],
      sep_iff.mpr ⟨mI, m2, hu, hd, ⟨rfl, rfl, rfl, rfl, hext, hmemI⟩, hF⟩⟩
  · have hneEmp : allocMapAdd extBase data cap ≠ AllocMap.empty := fun heq => by
      have h1 := congrFun heq data; rw [allocMapAdd_lookup_self hc0] at h1; cases h1
    have heq1 : allocMapAdd extBase data cap = allocMapAdd AllocMap.empty nvVec 1#64 :=
      hext.resolve_left hneEmp
    have hdata : data = nvVec ∧ allocCap (cap.toNat * 8) = allocCap 8 := by
      have h1 := congrFun heq1 data; rw [allocMapAdd_lookup_self hc0] at h1
      simp only [allocMapAdd, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte,
        AllocMap.insert, AllocMap.empty] at h1
      by_cases hdV : data = nvVec
      · subst hdV; simp only [↓reduceIte, Option.some.injEq] at h1; exact ⟨rfl, h1⟩
      · simp at h1; exact h1
    rcases hdata with ⟨rfl, hacEq⟩
    have hextB : extBase = AllocMap.empty := by
      have h1 := congrArg (fun a => a.erase nvVec) heq1
      have ha1 := allocMapAdd_erase_self (ext := extBase) (data := nvVec) (cap := cap) hnone
      rw [ite_eq_right hc0] at ha1
      have ha2 := allocMapAdd_erase_self (ext := AllocMap.empty) (data := nvVec) (cap := 1#64)
        (fun _ => rfl)
      rw [ite_eq_right (by decide)] at ha2
      rw [ha1, ha2] at h1; exact h1
    subst hextB
    have hreg : region nvVec (allocCap 8) mV := hacEq ▸ nv_u64VecMem_to_region hc0 hV
    have hneNone : ¬ (allocMapAdd AllocMap.empty nvVec 1#64) nvVec = none := by
      rw [allocMapAdd_lookup_self (by decide)]; simp
    rw [heq1, ite_eq_right hneNone] at hmemI
    have hmS : (Eq (nvMetaByte 1) ⋆ (nvCellsMem 1#64 ⋆ (region nvVec (allocCap 8) ⋆ F))) m := by
      have h0 : ((nvCellsMem 1#64 ⋆ Eq (nvMetaByte 1)) ⋆ (region nvVec (allocCap 8) ⋆ F)) m :=
        sep_reassoc_r (sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mI, mV, huI, hdI, hmemI, hreg⟩,
          hF⟩)
      rw [sep_assoc, sep_comm_l] at h0; exact h0
    obtain ⟨hget1, hmUpd⟩ := nv_meta_get_set (b1 := 0) hmS
    refine ⟨m.insert nvVecMeta 0, by simp [hget1], ?_⟩
    have hmFin : ((nvCellsMem 1#64 ⋆ (Eq (nvMetaByte 0) ⋆ region nvVec (allocCap 8))) ⋆ F)
        (m.insert nvVecMeta 0) := by
      rw [sep_comm_l, ← sep_assoc (Eq (nvMetaByte 0)), ← sep_assoc (nvCellsMem 1#64)] at hmUpd
      exact hmUpd
    exact sep_mono (fun _ hmx => ⟨rfl, rfl, rfl, rfl, Or.inl rfl, by
      simpa [AllocMap.empty] using hmx⟩) hmFin

private def nv_lower_ext :
    TcInferLowerExt nvEnv {} nvTc nvRt nvInvH nvDen nvGammaExt :=
  have hH0Const : nvH0 nvConstP = some nvObjConst := by simp [nvH0, LkHeapMap.insert]
  have hH0Name : nvH0 nvNameP = some nvObjName := by
    simp [nvH0, LkHeapMap.insert, show nvNameP ≠ nvConstP by decide]
  have hH0Lvl0 : nvH0 nvLvl0 = some nvObjLvl0 := by
    simp [nvH0, LkHeapMap.insert, show nvLvl0 ≠ nvConstP by decide,
      show nvLvl0 ≠ nvNameP by decide]
  { tcSt := nvTcSt, pool := nvPool, envP := nvEnvP, lpsDecl := []
    invHeap := fun H => H = nvH0
    denLvls := fun _ p us => p = 1#64 ∧ us = []
    denCInfo := fun _ _ _ => False
    denIndVal := fun _ _ _ => False, denDefnVal := fun _ _ _ => False
    invH_heap := fun _ _ _ _ _ _ _ h => h.1
    invH_lps := fun _ _ _ _ _ _ _ h => h.2.2.2.1
    invH_ctx_wf := fun _ _ _ _ _ _ _ ⟨_, _, hΔ, _, _, _⟩ => hΔ ▸ .nil
    den_levelEquiv := fun _ _ _ _ _ ⟨hH, hp, he1⟩ heq => by
      subst he1; cases heq with | const _ hrel =>
      cases hrel; exact ⟨hH, hp, rfl⟩
    denExpr_mono_on := fun hle _ hS ⟨⟨o, hH, hpay, htag⟩, hp, he⟩ => by
      subst hp; obtain ⟨o', h', hp', ht', _, _⟩ := hle nvConstP o hS hH
      exact ⟨⟨o', h', hp'.trans hpay, ht'.trans htag⟩, rfl, he⟩
    denLevel_mono_on := fun hle _ hS ⟨⟨o, hH, hpay, htag⟩, hp, hlu⟩ => by
      subst hp; obtain ⟨o', h', hp', ht', _, _⟩ := hle nvLvl0 o hS hH
      exact ⟨⟨o', h', hp'.trans hpay, ht'.trans htag⟩, rfl, hlu⟩
    denName_mono_on := fun hle _ hS ⟨⟨o, hH, hpay, htag⟩, hp, hnm⟩ => by
      subst hp; obtain ⟨o', h', hp', ht', _, _⟩ := hle nvNameP o hS hH
      exact ⟨⟨o', h', hp'.trans hpay, ht'.trans htag⟩, rfl, hnm⟩
    denNat_mono_on := fun _ _ h => h
    denLps_mono_on := fun _ _ _ h => h
    denLvls_mono_on := fun _ _ _ h => h
    denCInfo_mono_on := fun _ _ _ h => False.elim h
    denExpr_liveAny := fun ⟨⟨o, hH, _, _⟩, hp, _⟩ => Or.inr ⟨o, hp ▸ hH⟩
    denLevel_liveAny := fun ⟨⟨o, hH, _, _⟩, hp, _⟩ => Or.inr ⟨o, hp ▸ hH⟩
    denName_liveAny := fun ⟨⟨o, hH, _, _⟩, hp, _⟩ => Or.inr ⟨o, hp ▸ hH⟩
    denExpr_app_children := fun ⟨_, _, h⟩ => by cases h
    denExpr_appNumArgs_lt := fun _ ⟨_, _, h⟩ => by subst h; simp [lkExprAppNumArgs]
    denCInfo_levels_wf := fun _ h => False.elim h
    denLvls_offset_lt := fun _ ⟨_, hus⟩ _ hv => by subst hus; cases hv
    inv_ptrs := fun _ _ _ _ _ _ _ h => nv_inv_ptrs h
    inv_lctx_save := fun _ _ _ _ _ _ _ _ hm => nv_inv_lctx_save hm
    inc_ok := fun _ _ _ _ _ _ _ m _ _ hm _ hQ => hQ _ m (LkHeapLe.refl _) hm
    dec_ok := fun _ _ _ _ _ _ _ m _ _ _ _ hm _ hQ => hQ (0#32, ()) _ m (LkHeapLeOn.refl _ _) hm
    setErr_ok := fun _ _ _ _ _ _ _ _ _ _ m _ _ _ _ hm _ _ _ hQ => hQ _ m (LkHeapLeOn.refl _ _) hm
    tag_ok := fun _ _ _ _ _ _ _ _ m _ _ hm ⟨_, _, he⟩ hQ => by
      subst he
      exact hQ 4#32 m hm (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun _ => ⟨nvConstNm, [], rfl⟩) (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
    ctorGet_ok := fun _ _ _ _ _ _ _ _ idx m _ _ hm ⟨_, _, he⟩ hQ => by
      subst he; dsimp only [nvGammaExt]
      obtain ⟨_, _, _, _, ⟨rfl, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
      exact hQ (if idx = 0#32 then nvNameP else 1#64) m hm
        (fun _ _ h => by cases h)
        (fun h0 nm ls heq => by
          subst h0; injection heq with h1 h2; subst h1
          exact ⟨⟨nvObjName, hH0Name, rfl, rfl⟩, rfl, rfl⟩)
        (fun h1 nm ls heq => by
          subst h1; injection heq with _ h2; subst h2
          exact ⟨by decide, rfl⟩)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h)
    binderInfo_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, he⟩ h => by
      subst he; rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    hasLooseBvars_ok := fun _ _ _ _ _ _ _ _ m _ _ hm ⟨_, _, he⟩ hQ => by
      subst he; exact hQ 0#32 m hm fun _ => rfl
    listLen_ok := fun _ _ _ _ _ _ _ m _ _ hm _ hQ =>
      hQ 0#64 m hm (fun _ h => by rw [h.2]; rfl) (fun _ h => by rw [h.2]; rfl)
    listHead_ok := fun _ _ _ _ _ _ _ _ _ _ _ h => by
      rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    listTail_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h.2
    denLvls_cons_iff := fun _ _ _ ⟨hp, hus⟩ => by
      subst hp; subst hus
      exact ⟨fun h => absurd h.2 (by decide), fun ⟨_, _, h⟩ => by cases h⟩
    denLps_cons_iff := fun _ _ _ ⟨hp, hxs⟩ => by
      subst hp; subst hxs
      exact ⟨fun h => absurd (Or.inr (by decide)) h, fun ⟨_, _, h⟩ => by cases h⟩
    checkLevel_ok := fun _ _ _ _ _ _ _ _ m _ _ hm ⟨_, _, hlu⟩ hQ => by
      obtain ⟨_, _, _, _, ⟨_, _, _, rfl, _, _⟩, _⟩ := sep_iff.mp hm
      exact hQ 1#32 m hm fun _ => (nv_lvl0_equiv hlu).2
    nameEq_ok := fun _ _ _ _ _ _ _ _ _ _ m _ _ hm ⟨_, _, h1⟩ ⟨_, _, h2⟩ hQ => by
      subst h1; subst h2; exact hQ 1#32 m hm fun _ => rfl
    denName_eq_of_ptr := fun _ _ _ _ _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ => h1.trans h2.symm
    envFind_ok := fun _ _ _ _ _ _ _ _ m _ _ hm _ _ hQ =>
      hQ 0#64 _ m (LkHeapLe.refl _) hm fun h => (h rfl).elim
    cinfoLparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoType_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoIsUnsafe_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoIsDefn_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoIsInduct_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoVal_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    defnValSafety_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    indHasProjs_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    indNparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    indCtors_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    toProjIdx_ok := fun _ _ _ _ _ _ _ n m _ _ hm ⟨hb, hn⟩ hQ => by
      subst hb; dsimp only [nvGammaExt]; rw [nv_box_and_one, ite_eq_right (by decide)]
      have hlt : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn
      exact hQ _ m hm fun _ => by
        rw [nv_box_unbox _ hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, hn⟩
    box_ok := fun _ _ _ _ _ _ i m _ _ hm hi hQ => by
      dsimp only [nvGammaExt]; exact hQ ((i <<< 1#64) ||| 1#64) m hm ⟨by simp, hi⟩
    mkProj_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ hQ =>
      hQ 0#64 _ m (LkHeapLe.refl _) hm fun h => (h rfl).elim
    mkSort_ok := fun _ _ _ _ _ _ _ _ m _ _ hm _ hQ =>
      hQ 0#64 _ m (LkHeapLe.refl _) hm fun h => (h rfl).elim
    levelMkIMax_ok := fun _ _ _ _ _ _ _ _ uE vE _ _ m _ _ hm ⟨_, _, hu⟩ ⟨_, _, hv⟩ _ _ hQ => by
      obtain ⟨_, _, _, _, ⟨rfl, _, _, rfl, _, _⟩, _⟩ := sep_iff.mp hm
      have heu := (nv_lvl0_equiv hu).1; have hev := (nv_lvl0_equiv hv).1
      exact hQ nvLvl0 nvH0 m (LkHeapLe.refl _) hm fun _ =>
        ⟨.zero, .zero, ⟨⟨nvObjLvl0, hH0Lvl0, rfl, rfl⟩, rfl, lkLevelEquivIn_refl [] .zero⟩,
          rfl, fun ρ => by simp [LkLevel.eval, lkNatIMax, hev ρ]⟩
    instLParams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm ⟨hH, _, he⟩ ⟨_, hps⟩ ⟨_, hls⟩ _ _ _ _
        hQ => by
      subst he; subst hps; subst hls
      exact hQ nvConstP _ m (LkHeapLe.refl _) hm fun _ =>
        ⟨hH, rfl, by simp [LkExpr.instantiateLParamsPure]⟩
    inst1_ok := fun _ _ _ _ _ _ _ _ _ _ m _ _ hm ⟨hH, _, he⟩ _ hQ => by
      subst he; exact hQ nvConstP _ m (LkHeapLe.refl _) hm fun _ =>
        ⟨hH, rfl, rfl⟩
    instRev_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ es j len m _ _ hm ⟨hH, _, he⟩ _ _ hQ => by
      subst he; exact hQ nvConstP _ m (LkHeapLe.refl _) hm fun _ =>
        ⟨hH, rfl, by cases ((es.drop j.toNat).take len.toNat) <;> rfl⟩
    cheapBeta_ok := fun _ _ _ _ _ _ _ _ _ _ m _ _ hm ⟨hH, _, he⟩ _ _ htr hrU hQ => by
      subst he; exact hQ nvConstP _ m (LkHeapLe.refl _) hm fun _ =>
        ⟨.const nvConstNm [], _, ⟨hH, rfl, rfl⟩, rfl, htr, hrU⟩
    mkCdeclFresh_ok := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ _ _ _ hQ
      exact hQ 0#64 _ m (LkHeapLe.refl _) (fun _ => hm) (fun h => (h rfl).elim)
    mkLdeclFresh_ok := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ _ _ _ _ _ hQ
      exact hQ 0#64 _ m (LkHeapLe.refl _) (fun _ => hm) (fun h => (h rfl).elim)
    mkPiLam_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ bs m _ _ hm hbind _ _ ⟨hH, _, he⟩ _ hQ => by
      subst he
      obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, _, _, ⟨rfl, rfl, _, _, _, _⟩, _⟩ := sep_iff.mp hIV
      have hbsNil : bs = [] := by
        cases hrev : bs.reverse with
        | nil => exact List.reverse_eq_nil_iff.mp hrev
        | cons _ _ =>
          rw [hrev] at hbind
          obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := hbind
          exact absurd hc.2.1 (by decide)
      subst hbsNil
      exact hQ nvConstP nvH0 m (LkHeapLe.refl _) hm fun _ =>
        ⟨hH, rfl, by simp [lkMkPiLamPure, LkExpr.abstractPure]⟩
    mkPiLet_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ bs m _ _ hm hbind _ _ ⟨hH, _, he⟩ _ hQ => by
      subst he
      obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, _, _, ⟨rfl, rfl, _, _, _, _⟩, _⟩ := sep_iff.mp hIV
      have hbsNil : bs = [] := by
        cases hrev : bs.reverse with
        | nil => exact List.reverse_eq_nil_iff.mp hrev
        | cons _ _ =>
          rw [hrev] at hbind
          obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ := hbind
          exact absurd hc.2.1 (by decide)
      subst hbsNil
      exact hQ nvConstP nvH0 m (LkHeapLe.refl _) hm fun _ =>
        ⟨hH, rfl, by simp [lkMkPiLetPure, LkExpr.abstractPure]⟩
    validateFvars_ok := fun _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ hQ => hQ 1#32 m hm
    vecNextCap_ok := fun _ _ _ _ _ _ _ _ m _ _ hm hQ => hQ 0#64 m hm fun h => (h rfl).elim
    u64VecAlloc_grow_ok := fun H extBase head Δ lps k data sz cap ptrs ncap m F Q _ hm _ _ hQ => by
      dsimp only [nvGammaExt]
      by_cases hcan : data = 0#64 ∧ ncap = 1#64 ∧ m[nvVecMeta]? = some 0
      · rcases hcan with ⟨rfl, rfl, hget0⟩
        rw [ite_eq_left ⟨rfl, rfl, hget0⟩]
        obtain ⟨m1, m2, hu, hd, hIV, hF⟩ := sep_iff.mp hm
        obtain ⟨mI, mV, huI, hdI, ⟨rfl, rfl, rfl, rfl, hext, hmemI⟩, hV⟩ := sep_iff.mp hIV
        have hc0 : cap = 0#64 := by
          by_cases hc : cap = 0#64
          · exact hc
          · simp only [u64VecMem, hc, ↓reduceIte] at hV; exact absurd rfl hV.1
        subst hc0
        rw [allocMapAdd_zero] at hext hmemI
        simp only [u64VecMem, ↓reduceIte] at hV
        rcases hV with ⟨_, rfl, rfl, hEmp⟩
        have hmV : mV = ∅ := emp_iff.mp hEmp; subst hmV
        have hmI : mI = m1 := by
          rw [← huI]; apply Std.ExtHashMap.ext_getElem?; intro a
          rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]; simp
        subst hmI
        have hemp : extBase = AllocMap.empty := by
          rcases hext with rfl | heq1
          · rfl
          · exfalso
            have hneNone : ¬ (allocMapAdd AllocMap.empty nvVec 1#64) nvVec = none := by
              rw [allocMapAdd_lookup_self (by decide)]; simp
            rw [heq1, ite_eq_right hneNone] at hmemI
            have hmS : (Eq (nvMetaByte 1) ⋆ (nvCellsMem 1#64 ⋆ F)) m := by
              have h0 : ((nvCellsMem 1#64 ⋆ Eq (nvMetaByte 1)) ⋆ F) m :=
                sep_iff.mpr ⟨mI, m2, hu, hd, hmemI, hF⟩
              rw [sep_assoc, sep_comm_l] at h0; exact h0
            have hget1 := (nv_meta_get_set (b1 := 1) hmS).1
            rw [hget1] at hget0; cases hget0
        subst hemp
        have hmInv : (nvInvH nvH0 AllocMap.empty 1#64 .empty [] k ⋆ F) m :=
          sep_iff.mpr ⟨mI, m2, hu, hd, ⟨rfl, rfl, rfl, rfl, Or.inl rfl, hmemI⟩, hF⟩
        obtain ⟨_, hmStep⟩ := nv_alloc_fresh_step hmInv rfl
        refine hQ nvVec (m.insert nvVecMeta 1) (fun h => by cases h) fun _ => ⟨rfl, ?_⟩
        refine sep_mono (fun _ hI => hI) (sep_reassoc_r hmStep) |> fun h => ?_
        have h' : (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] k ⋆
            (u64VecMem nvVec 0#64 1#64 [] ⋆ F)) (m.insert nvVecMeta 1) := by
          have h1 : ((region nvVec (allocCap 8) ⋆ F) ⋆
              nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] k)
              (m.insert nvVecMeta 1) := by rw [sep_comm]; exact sep_reassoc_r hmStep
          have h2 : ((u64VecMem nvVec 0#64 1#64 [] ⋆ F) ⋆
              nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] k)
              (m.insert nvVecMeta 1) := by
            refine sep_mono (fun _ hRF => sep_mono (fun _ hR => ?_) hRF) h1
            simp only [u64VecMem, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
            exact ⟨by decide, by decide, rfl, by decide, by decide,
              by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, nv_allocCap8]; decide,
              by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, nv_allocCap8]; decide,
              by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide]
                 simpa [array64_nil, emp_sep, nv_allocCap8] using hR⟩
          rw [sep_comm]; exact h2
        exact sep_reassoc_l h'
      · rw [ite_eq_right hcan]; exact hQ 0#64 m (fun _ => hm) (fun h => (h rfl).elim)
    u64VecAlloc_fresh_ok := fun H ext head Δ lps k n m F Q hm hn0 hQ => by
      dsimp only [nvGammaExt]
      obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, rfl, rfl, hext, hmem⟩, hF⟩ := sep_iff.mp hm
      by_cases hcan : n = 1#64 ∧ ext = AllocMap.empty
      · rcases hcan with ⟨rfl, rfl⟩
        obtain ⟨hget0, hmStep⟩ := nv_alloc_fresh_step hm rfl
        rw [ite_eq_left ⟨rfl, rfl, hget0⟩]
        exact hQ nvVec (m.insert nvVecMeta 1) (fun h => by cases h) fun _ =>
          ⟨by decide, by decide,
            by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, nv_allocCap8]; decide,
            by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, nv_allocCap8]; decide,
            rfl, by simpa [show (1#64 : BitVec 64).toNat * 8 = 8 by decide] using hmStep⟩
      · have hfalse : ¬ (0#64 = 0#64 ∧ n = 1#64 ∧ m[nvVecMeta]? = some 0) := by
          intro ⟨_, hn1, hget0⟩
          have heq1 : ext = allocMapAdd AllocMap.empty nvVec 1#64 :=
            hext.resolve_left fun hemp => hcan ⟨hn1, hemp⟩
          subst heq1
          have hneNone : ¬ (allocMapAdd AllocMap.empty nvVec 1#64) nvVec = none := by
            rw [allocMapAdd_lookup_self (by decide)]; simp
          rw [ite_eq_right hneNone] at hmem
          have hmS : (Eq (nvMetaByte 1) ⋆ (nvCellsMem 1#64 ⋆ F)) m := by
            have h0 : ((nvCellsMem 1#64 ⋆ Eq (nvMetaByte 1)) ⋆ F) m :=
              sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
            rw [sep_assoc, sep_comm_l] at h0; exact h0
          have hget1 := (nv_meta_get_set (b1 := 1) hmS).1
          rw [hget1] at hget0; cases hget0
        rw [ite_eq_right hfalse]
        exact hQ 0#64 m (fun _ => hm) (fun h => (h rfl).elim)
    u64VecFree_ok := fun _ _ _ _ _ _ data _ _ _ m _ _ hnone hm hQ => by
      dsimp only [nvGammaExt]
      obtain ⟨m', hmEq, hm'⟩ := nv_free_common hnone hm
      by_cases hcond : data = nvVec ∧ m[nvVecMeta]? = some 1
      · rw [ite_eq_left hcond] at hmEq ⊢; rw [← hmEq]; exact hQ m' hm'
      · rw [ite_eq_right hcond] at hmEq ⊢; rw [← hmEq]; exact hQ m' hm'
    objVecFree_ok := fun _ _ _ _ _ _ data _ _ _ m _ _ _ _ hnone _ hm hQ => by
      dsimp only [nvGammaExt]
      obtain ⟨m', hmEq, hm'⟩ := nv_free_common hnone hm
      by_cases hcond : data = nvVec ∧ m[nvVecMeta]? = some 1
      · rw [ite_eq_left hcond] at hmEq ⊢; rw [← hmEq]; exact hQ _ m' (LkHeapLeOn.refl _ _) hm'
      · rw [ite_eq_right hcond] at hmEq ⊢; rw [← hmEq]; exact hQ _ m' (LkHeapLeOn.refl _ _) hm'
    getAppNumArgs_ok := fun _ _ _ _ _ _ _ _ m _ _ hm ⟨_, _, he⟩ hQ => by
      subst he; exact hQ 0#64 m hm ⟨.const nvConstNm [], [], rfl, rfl, fun _ _ h => by cases h⟩
    fillFwd_ok := fun _ _ _ _ _ _ _ _ _ args _ _ _ _ _ _ ⟨_, _, he⟩ hsp hlen hn0 => by
      subst he
      have hne : args ≠ [] := fun hnil => hn0 (BitVec.eq_of_toNat_eq (by rw [hlen, hnil]; rfl))
      exact absurd hsp.symm (nv_lkApps_ne_const hne) }

private theorem nv_trExprS_const {lps Δ v'}
    (htr : TrExprS nvEnv {} lps Δ (.const nvConstNm []) v') :
    v' = .const (lkNameToVName nvConstNm) [] := by
  cases htr with | const hls => cases hls; rfl

private theorem nv_cic_meta :
    TcInferCicMeta nvEnv {} (nvDen.toUnion nv_lower_ext.invHeap).expr where
  closed := ⟨(fun c ci hc => by
      simp only [nvEnv, VEnv.addConstRaw, VEnv.empty] at hc
      split at hc
      · injection hc with heq; subst heq; exact ⟨trivial, trivial⟩
      · cases hc),
    (fun _ h => by cases h)⟩
  defeq_cast := fun _ ⟨_, ⟨_, _, _, _, he1⟩, htr1⟩ ⟨_, ⟨_, _, _, _, he2⟩, htr2⟩ _ ht => by
    subst he1; subst he2
    rw [nv_trExprS_const htr1] at ht ⊢; rw [nv_trExprS_const htr2]; exact ht
  pi_inv := fun _ ⟨_, ⟨_, _, _, _, he⟩, htr⟩ _ => by subst he; cases htr
  tr_defeq := fun _ ⟨_, _, _, _, he⟩ h1 h2 ht => by
    subst he; rw [nv_trExprS_const h1] at ht ⊢; rw [nv_trExprS_const h2]; exact ht
  pi_inv_cod := fun _ ⟨_, _, _, _, he⟩ _ => by cases he
  lam_inv := fun _ ⟨_, ⟨_, _, _, _, he⟩, htr⟩ _ => by subst he; cases htr
  app_inv := fun _ ⟨_, ⟨_, _, _, _, he⟩, htr⟩ _ => by subst he; cases htr
  pi_app_type_isType := fun _ ⟨_, _, _, _, he⟩ htrBody _ _ _ => by
    subst he; rw [nv_trExprS_const htrBody]
    refine ⟨.zero, ?_⟩
    simpa [VEnv.HasType, VExpr.inst, VExpr.instL, VLevel.inst] using
      VEnv.IsDefEq.constDF (env := nvEnv) (c := lkNameToVName nvConstNm)
        (ci := ⟨0, .sort .zero⟩) (ls1 := []) (ls2 := [])
        (by simp [nvEnv, VEnv.addConstRaw]) rfl rfl (by simp) (by simp) .nil
  pi_dom_eq := fun _ ⟨_, _, _, _, he⟩ _ _ => by cases he

private theorem nv_env_proj_meta : TcEnvProjMeta nvEnv {} where
  trEnv := ⟨nvEnv_wf, (fun _ _ h => by cases h), (fun h => by cases h), (fun _ _ h => by cases h)⟩
  const_proj_instL := fun _ _ => fun {_ _ _ _ _ _ _} htr => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hfind, _⟩ := htr; cases hfind
  hasProj_wf := fun hfind => by cases hfind
  hasProj_param_wellTyped := fun _ hfind => by cases hfind
  hasProj_field_rec := fun _ hfind => by cases hfind

public section

/-- **Unconditional (`0`-hypothesis) Positive Concrete Non-Vacuity Witness (`[P2-1]`)**:
Jointly inhabits `TcInferLowerExt`, `TcInferCicMeta`, `TcEnvProjMeta`, and all `8` fields of
`TcLowerDeepInferFramed` on a concrete well-formed `VEnv`, finite `Mem 64`, and non-empty
`LkHeapMap` (`0x3000#64 ↦ .const (.str .anonymous [99]) []`, `0x3100#64 ↦ .zero`,
`0x3200#64 ↦ .str .anonymous [99]`), and positively exercises non-OOM `lk_level_mk_imax`,
`lk_expr_cheap_beta_reduce`, `lk_box`/`lk_tc_to_proj_idx`, and `MultiHeapInv`-aligned
`lk_tc_u64_vec_alloc` (`0x4000#64 ≠ 0#64`, `allocCap 8 = 16`) + `u64VecMem_push_write` +
`u64VecMem_getElem_cell` + `lk_tc_u64_vec_free`! -/
theorem nv_tcLowerDeepInferFramed_concrete :
    ∃ (env : Spec.VEnv) (H0 : LkHeapMap) (m0 : Mem 64)
      (invH : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (den : TcHeapDen) (Γext : Env),
      ∃ (hl : TcInferLowerExt env {} 0x1000#64 0x2000#64 invH den Γext),
        env.WF ∧
        TcInferCicMeta env {} (den.toUnion hl.invHeap).expr ∧
        TcEnvProjMeta env {} ∧
        TcLowerDeepInferFramed env {} 0x1000#64 0x2000#64 invH den Γext ∧
        invH H0 AllocMap.empty 1#64 .empty [] 0 m0 ∧
        den.expr H0 0x3000#64 (.const (.str .anonymous [99]) []) ∧
        den.level H0 0x3100#64 .zero ∧
        Γext "lk_level_mk_imax" t4 t1 (0x2000#64, 0x1200#64, 0x3100#64, 0x3100#64, ()) m0
          (fun (r, ()) _ => r = 0x3100#64 ∧ r ≠ 0#64 ∧ den.level H0 r .zero)
          (fun _ _ _ _ => False) ∧
        Γext "lk_expr_cheap_beta_reduce" t2 t1 (0x2000#64, 0x3000#64, ()) m0
          (fun (r, ()) _ => r = 0x3000#64 ∧ r ≠ 0#64 ∧
            den.expr H0 r (.const (.str .anonymous [99]) []))
          (fun _ _ _ _ => False) ∧
        Γext "lk_box" t1 t1 (3#64, ()) m0
          (fun (b, ()) m1 => b = 7#64 ∧
            Γext "lk_tc_to_proj_idx" t1 t1 (b, ()) m1
              (fun (idx, ()) _ => idx = 3#64 ∧ idx.toNat < 2 ^ 63) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False) ∧
        Γext "lk_tc_u64_vec_alloc" t3 t1 (0x2000#64, 0#64, 1#64, ()) m0
          (fun (raw, ()) m1 => raw = 0x4000#64 ∧ raw ≠ 0#64 ∧
            (invH H0 (allocMapAdd AllocMap.empty raw 1#64) 1#64 .empty [] 0 ⋆
              u64VecMem raw 0#64 1#64 []) m1 ∧
            ∃ m2, (invH H0 (allocMapAdd AllocMap.empty raw 1#64) 1#64 .empty [] 0 ⋆
                u64VecMem raw 1#64 1#64 [0x3000#64]) m2 ∧
              (∃ R, (cell64 raw 0x3000#64 ⋆ R) m2) ∧
              Γext "lk_tc_u64_vec_free" t2 [] (0x2000#64, raw, ()) m2
                (fun () m3 => invH H0 AllocMap.empty 1#64 .empty [] 0 m3)
                (fun _ _ _ _ => False))
          (fun _ _ _ _ => False) := by
  obtain ⟨m0, hm0⟩ := nv_m0_exists
  have hH0Const : nvH0 nvConstP = some nvObjConst := by simp [nvH0, LkHeapMap.insert]
  have hH0Lvl0 : nvH0 nvLvl0 = some nvObjLvl0 := by
    simp [nvH0, LkHeapMap.insert, show nvLvl0 ≠ nvConstP by decide,
      show nvLvl0 ≠ nvNameP by decide]
  have hdConst : nvDen.expr nvH0 nvConstP (.const nvConstNm []) :=
    ⟨⟨nvObjConst, hH0Const, rfl, rfl⟩, rfl, rfl⟩
  have hdLvl0 : nvDen.level nvH0 nvLvl0 .zero :=
    ⟨⟨nvObjLvl0, hH0Lvl0, rfl, rfl⟩, rfl, lkLevelEquivIn_refl [] .zero⟩
  refine ⟨nvEnv, nvH0, m0, nvInvH, nvDen, nvGammaExt, nv_lower_ext, nvEnv_wf, nv_cic_meta,
    nv_env_proj_meta, tcLowerDeepInferFramed_of_lower nv_lower_ext nv_cic_meta nv_env_proj_meta,
    hm0, hdConst, hdLvl0, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, by decide, hdLvl0⟩
  · exact ⟨rfl, by decide, hdConst⟩
  · dsimp only [nvGammaExt]
    exact ⟨by decide, by
      have h7 : ((3#64 : BitVec 64) <<< 1#64 ||| 1#64) = 7#64 := by decide
      rw [h7]; exact ⟨by decide, by decide⟩⟩
  · dsimp only [nvGammaExt]
    have hm0E : (nvInvH nvH0 AllocMap.empty 1#64 .empty [] 0 ⋆ emp) m0 := by rwa [sep_emp]
    obtain ⟨hget0, hmStep⟩ := nv_alloc_fresh_step hm0E rfl
    rw [ite_eq_left ⟨rfl, rfl, hget0⟩]
    let m1 := m0.insert nvVecMeta 1
    have hm1 : (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] 0 ⋆
        u64VecMem nvVec 0#64 1#64 []) m1 := by
      rw [sep_emp] at hmStep
      have hmStepC : (region nvVec (allocCap 8) ⋆
          nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] 0) m1 := by
        rw [sep_comm]; exact hmStep
      have hm1C : (u64VecMem nvVec 0#64 1#64 [] ⋆
          nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] 0) m1 := by
        refine sep_mono (fun _ hR => ?_) hmStepC
        simp only [u64VecMem, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
        exact ⟨by decide, by decide, rfl, by decide, by decide,
          by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, nv_allocCap8]; decide,
          by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, nv_allocCap8]; decide,
          by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide]
             simpa [array64_nil, emp_sep, nv_allocCap8] using hR⟩
      rw [sep_comm]; exact hm1C
    obtain ⟨old, Rw, hcellW, hupdW⟩ := u64VecMem_push_write (o := nvConstP) (by decide) hm1
    obtain ⟨mOld, mR, _, hdW, h1W, hRW⟩ := sep_iff.mp hcellW
    let m2 := (scalarToBytes i64 nvConstP).At (nvVec + 0#64 * 8#64) ∪ mR
    have hm2Cell : (cell64 (nvVec + 0#64 * 8#64) nvConstP ⋆ Rw) m2 := by
      refine sep_iff.mpr ⟨_, mR, rfl, ?_, rfl, hRW⟩
      rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at ha
      have hmemOld : a ∈ mOld := by
        have h1' : mOld = (scalarToBytes i64 old).At (nvVec + 0#64 * 8#64) := h1W.symm
        rw [h1', mem_At_iff, scalarToBytes_length]
        have ha1 := ha.1; rw [mem_At_iff] at ha1
        obtain ⟨i, hi, rfl⟩ := ha1
        rw [scalarToBytes_length] at hi; exact ⟨i, hi, rfl⟩
      exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdW a)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmemOld, ha.2⟩)
    have hm2 : (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] 0 ⋆
        u64VecMem nvVec 1#64 1#64 [nvConstP]) m2 := hupdW m2 hm2Cell
    have hm2R : (u64VecMem nvVec 1#64 1#64 [nvConstP] ⋆
        nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] 0) m2 := by
      rw [sep_comm]; exact hm2
    obtain ⟨Rg, hRg⟩ := u64VecMem_getElem_cell (i := 0#64) hm2R (by decide)
    have hm2E : (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec 1#64) 1#64 .empty [] 0 ⋆
        u64VecMem nvVec 1#64 1#64 [nvConstP] ⋆ emp) m2 := by rwa [sep_emp]
    refine ⟨rfl, by decide, hm1, m2, hm2, ⟨Rg, by simpa using hRg⟩, ?_⟩
    exact nv_lower_ext.u64VecFree_ok nvH0 AllocMap.empty 1#64 .empty [] 0 nvVec 1#64 1#64
      [nvConstP] m2 emp (fun () m3 => nvInvH nvH0 AllocMap.empty 1#64 .empty [] 0 m3)
      (fun _ => rfl) hm2E fun m3 hm3 => by rwa [sep_emp] at hm3

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 nv_tcLowerDeepInferFramed_concrete

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpWitness

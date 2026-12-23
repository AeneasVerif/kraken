/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean

/-!
# Stage-4 V4 2-Type Mutual Inductive Compiled-WP 0-Hypothesis Witness (`<= std3`, `0` ISA Imports)

Exports the zero-hypothesis (`isForall = false`, MetaM-verified at compile time), arch-free
(`0` ISA imports), `<= std3` concrete execution witness **`nv_univV4Mutual2IndWp_zero_hyp`**
conjunctively packaging:

1. **Compiled `lk_v4_ind_has_any_occ`** under closed concrete callee environment `witV4OccEnv`
   (`XPost := False`, `0` leaks, allocating and freeing a `16384`-byte DFS stack):
   - exact hit on `st->ind_name[0]` (`I_0`, returns `1#32`),
   - exact hit on `st->ind_name[1]` (`I_1`, `ntypes = 2`, returns `1#32`),
   - exact miss on an unrelated constant (misses both `ind_name[0]` and `ind_name[1]`, `0#32`).
2. **Compiled `lk_v4_ind_is_valid_app_i` & `lk_v4_ind_check_positivity`** under closed concrete
   callee environments `witV4ValidAppEnv` and `witV4PosEnv` (`XPost := False`, `0` leaks):
   - `lk_v4_ind_is_valid_app_i` out-of-range `tidx = 2#64` (`0#32`) and valid `0`-param/`0`-index
     head match on `tidx = 1#64` (`I_1`, returns `1#32`),
   - `lk_v4_ind_check_positivity` negative mutual rejection for `(I_1 -> False) -> I_0` and
     `(I_0 -> Prop) -> I_1` (`13#32`, `lctx` restored, `w`/`old_h` released, paired with `MR 156`
     `v4Mut2HasOcc` & `¬ v4Mut2IsPosField`),
   - `lk_v4_ind_check_positivity` positive mutual acceptance of `I_1` (`0#32`, `ntypes = 2`).
3. **Compiled `lk_v4_ind_destroy`** under closed stateful callee environment `witV4DestroyEnv`
   (`XPost := False`, `0` leaks): genuinely mutates real heap cells encoding `(leaked, erased)`
   across `minors(2)`, `type 1(2 + 3)`, `type 0(1 + 3)`, `params(1)`, `levels(2)`, `lctx(2)`,
   `ngen(1)`, and `st(1)` (`18 → 0` live handles) on both commit (`do_rollback = 0#32`,
   `erased = []`) and atomic LIFO rollback (`do_rollback = 1#32`,
   `erased = [0x40200#64, 0x40100#64, 0x40000#64]`).
4. **Compiled `lk_v4_ind_run_core`, `lk_sf_v4_add_big_inductive_budget`,
   `lk_sf_v4_add_mut2_inductive_budget`, & `lk_sf_v4_add_inductive_budget`** under closed concrete
   callee environments `witV4CoreEnv` and `witV4TopEnv` (`XPost := False`, `0` leaks):
   - `lk_v4_ind_run_core` (`req_ntypes = 2#64`): `c0_mheap_malloc` OOM (`15#32`), commit (`0#32`)
     and rollback (`13#32`) verifying `max_rec_depth` clamp (`0 ↦ 128`) and `fuel` clamp
     (`2000000000 ↦ 1073741823`) in `st->tc_ctx`,
   - `lk_sf_v4_add_big_inductive_budget` & `lk_sf_v4_add_mut2_inductive_budget` (`0#32` +
     `*out_err = 0#32`),
   - `lk_sf_v4_add_inductive_budget`: fast-path `lk_sf_v3n_add_inductive_budget` delegation
     (`nt = 1, np = 1, nc = 2`), big-inductive dispatch (`nt = 1, np = 20`), `2`-type mutual
     dispatch (`nt = 2`), and unsupported-arity rejection (`nt = 3`, `*out_err = 13#32`).
5. **`78`-fn `lkSfV4IndMod` certification + clamped bounds + `MR 156` `nv_univV4Mutual2Ind_zero_hyp`
   coexistence** (explicitly documented as conjunctive packaging of closed concrete callee-`Env`
   compiled executions with `MR 156`'s zero-hypothesis semantic consistency witness).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWpWitness

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency Spec.TcEnvMetaCastCore
open SimpleInductV4Core SimpleInductV4 UnivTcFullCicBase
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV4Mutual2IndSem UnivV4Mutual2IndWitness
open UnivV4Mutual2IndWpPos UnivV4Mutual2IndWpTop
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.Riscv64"
  if !arch.isEmpty then
    throwError "UnivV4Mutual2IndWpWitness must be arch-free, found ISA imports: {arch}"

/-! ## 1. Reusable Concrete Disjoint-Cell Heap Engine -/

private theorem at_disj_of_lt {a1 a2 : BitVec 64} {bs1 bs2 : List UInt8}
    (h1 : a1.toNat + bs1.length ≤ a2.toNat) (h2 : a2.toNat + bs2.length < 2 ^ 64) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  by_cases hm : k ∈ (bs1.At a1).inter (bs2.At a2)
  · exfalso
    have hmem := Std.ExtHashMap.mem_inter_iff.mp hm
    obtain ⟨i1, hi1, he1⟩ := (mem_At_iff _ _ _).mp hmem.1
    obtain ⟨i2, hi2, he2⟩ := (mem_At_iff _ _ _).mp hmem.2
    have hk1 : k.toNat = a1.toNat + i1 := by
      rw [he1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hk2 : k.toNat = a2.toNat + i2 := by
      rw [he2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  · exact Std.ExtHashMap.getElem?_eq_none hm

private theorem sep_union_of_inter_empty {P Q : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hd : m1.inter m2 = ∅) (h1 : P m1) (h2 : Q m2) : (P ⋆ Q) (m1.union m2) :=
  sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩

private theorem inter_union_right_empty {m1 m2 m3 : Mem 64}
    (h12 : m1.inter m2 = ∅) (h13 : m1.inter m3 = ∅) :
    m1.inter (m2.union m3) = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  by_cases hm : k ∈ m1.inter (m2.union m3)
  · exfalso
    have h := Std.ExtHashMap.mem_inter_iff.mp hm
    rcases Std.ExtHashMap.mem_union_iff.mp h.2 with h2 | h3
    · have hc : k ∈ m1.inter m2 := Std.ExtHashMap.mem_inter_iff.mpr ⟨h.1, h2⟩
      rw [h12] at hc; exact Std.ExtHashMap.not_mem_empty hc
    · have hc : k ∈ m1.inter m3 := Std.ExtHashMap.mem_inter_iff.mpr ⟨h.1, h3⟩
      rw [h13] at hc; exact Std.ExtHashMap.not_mem_empty hc
  · exact Std.ExtHashMap.getElem?_eq_none hm

private theorem inter_comm_empty {m1 m2 : Mem 64} (h : m1.inter m2 = ∅) :
    m2.inter m1 = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  by_cases hm : k ∈ m2.inter m1
  · exfalso
    have h' := Std.ExtHashMap.mem_inter_iff.mp hm
    have hc : k ∈ m1.inter m2 := Std.ExtHashMap.mem_inter_iff.mpr ⟨h'.2, h'.1⟩
    rw [h] at hc; exact Std.ExtHashMap.not_mem_empty hc
  · exact Std.ExtHashMap.getElem?_eq_none hm

public section

/-- Concrete byte-cell heap built from a list of `(address, bytes)` entries. -/
@[expose] def witV4MemOf (xs : List (BitVec 64 × List UInt8)) : Mem 64 :=
  xs.foldr (fun kv acc => (kv.2.At kv.1).union acc) ∅

/-- Computable pairwise non-overlap check for two address ranges in `[0, 2^64)`. -/
@[expose] def witV4DisjPair (a1 : BitVec 64) (n1 : Nat) (a2 : BitVec 64) (n2 : Nat) : Bool :=
  decide (a1.toNat + n1 ≤ a2.toNat ∧ a2.toNat + n2 < 2 ^ 64) ||
  decide (a2.toNat + n2 ≤ a1.toNat ∧ a1.toNat + n1 < 2 ^ 64)

/-- Computable disjointness predicate for a concrete `(address, bytes)` heap list. -/
@[expose] def witV4MemDisj : List (BitVec 64 × List UInt8) → Bool
  | [] => true
  | (a, bs) :: rest =>
    decide (a.toNat + bs.length < 2 ^ 64) &&
    rest.all (fun kv => witV4DisjPair a bs.length kv.1 kv.2.length) &&
    witV4MemDisj rest

/-- Helper constructing a `64`-bit scalar cell entry at `addr`. -/
@[expose] def witV4U64 (a v : BitVec 64) : BitVec 64 × List UInt8 := (a, scalarToBytes i64 v)

/-- Helper constructing a `32`-bit scalar cell entry at `addr`. -/
@[expose] def witV4U32 (a : BitVec 64) (v : BitVec 32) : BitVec 64 × List UInt8 :=
  (a, scalarToBytes i32 v)

end

private theorem witV4DisjPair_inter {a1 a2 : BitVec 64} {bs1 bs2 : List UInt8}
    (h : witV4DisjPair a1 bs1.length a2 bs2.length = true) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  unfold witV4DisjPair at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · obtain ⟨hl, hh⟩ := of_decide_eq_true h1; exact at_disj_of_lt hl hh
  · obtain ⟨hl, hh⟩ := of_decide_eq_true h2; exact inter_comm_empty (at_disj_of_lt hl hh)

private theorem witV4MemDisj_head_inter {a : BitVec 64} {bs : List UInt8}
    {rest : List (BitVec 64 × List UInt8)}
    (hall : rest.all (fun kv => witV4DisjPair a bs.length kv.1 kv.2.length) = true) :
    (bs.At a).inter (witV4MemOf rest) = ∅ := by
  induction rest with
  | nil => apply Std.ExtHashMap.ext_getElem?; intro k; simp [witV4MemOf]
  | cons kv tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact inter_union_right_empty (witV4DisjPair_inter hall.1) (ih hall.2)

private theorem witV4MemOf_sep_update {xs : List (BitVec 64 × List UInt8)}
    (hd : witV4MemDisj xs = true) (j : Nat) (hj : j < xs.length) :
    ∃ F : Mem 64 → Prop,
      (Eq ((xs[j]).2.At (xs[j]).1) ⋆ F) (witV4MemOf xs) ∧
      ∀ bs' : List UInt8, bs'.length = (xs[j]).2.length →
        witV4MemDisj (xs.set j ((xs[j]).1, bs')) = true ∧
        ∀ m', (Eq (bs'.At (xs[j]).1) ⋆ F) m' → m' = witV4MemOf (xs.set j ((xs[j]).1, bs')) := by
  induction xs generalizing j with
  | nil => cases hj
  | cons kv rest ih =>
    rcases kv with ⟨a, bs⟩
    simp only [witV4MemDisj, Bool.and_eq_true] at hd
    rcases hd with ⟨⟨hhi, hall⟩, hrest⟩
    cases j with
    | zero =>
      refine ⟨Eq (witV4MemOf rest),
        sep_union_of_inter_empty (witV4MemDisj_head_inter hall) rfl rfl, fun bs' hlen => ?_⟩
      refine ⟨?_, fun m' hm' => ?_⟩
      · simp only [List.set_cons_zero, witV4MemDisj, Bool.and_eq_true, hlen]
        exact ⟨⟨hhi, hall⟩, hrest⟩
      · obtain ⟨m1, m2, rfl, _, rfl, rfl⟩ := sep_iff.mp hm'
        rfl
    | succ j' =>
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      obtain ⟨F, hF, hUpd⟩ := ih hrest j' hj'
      have hHeadD : (bs.At a).inter (witV4MemOf rest) = ∅ := witV4MemDisj_head_inter hall
      have hSep : (Eq (bs.At a) ⋆ (Eq ((rest[j']).2.At (rest[j']).1) ⋆ F))
          (witV4MemOf ((a, bs) :: rest)) :=
        sep_union_of_inter_empty hHeadD rfl hF
      refine ⟨Eq (bs.At a) ⋆ F, by fperm hSep, fun bs' hlen => ?_⟩
      obtain ⟨hDisj', hEq'⟩ := hUpd bs' hlen
      have hall' : (rest.set j' ((rest[j']).1, bs')).all
          (fun kv => witV4DisjPair a bs.length kv.1 kv.2.length) = true := by
        rw [List.all_eq_true] at hall ⊢
        intro kv hmem
        rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, rfl⟩
        have hkR : k < rest.length := by simpa [List.length_set] using hk
        by_cases hkj : k = j'
        · subst hkj; rw [List.getElem_set_self]
          simpa [hlen] using hall (rest[k]'hkR) (List.getElem_mem hkR)
        · rw [List.getElem_set_ne (Ne.symm hkj)]
          exact hall (rest[k]'hkR) (List.getElem_mem hkR)
      refine ⟨?_, fun m' hm' => ?_⟩
      · simp only [List.set_cons_succ, witV4MemDisj, Bool.and_eq_true]
        exact ⟨⟨hhi, hall'⟩, hDisj'⟩
      · have hm'' : (Eq (bs.At a) ⋆ (Eq (bs'.At (rest[j']).1) ⋆ F)) m' := by fperm hm'
        obtain ⟨m1, m2, rfl, _, rfl, hm2⟩ := sep_iff.mp hm''
        have h2 := hEq' m2 hm2
        subst h2; rfl

private theorem witV4MemOf_cell64 {xs : List (BitVec 64 × List UInt8)}
    (hd : witV4MemDisj xs = true) (j : Nat) (hj : j < xs.length) {a v : BitVec 64}
    (hE : xs[j] = witV4U64 a v) : ∃ F, (cell64 a v ⋆ F) (witV4MemOf xs) := by
  obtain ⟨F, hF, _⟩ := witV4MemOf_sep_update hd j hj
  rw [hE] at hF; exact ⟨F, hF⟩

private theorem witV4MemOf_set_cell64 {xs : List (BitVec 64 × List UInt8)}
    (hd : witV4MemDisj xs = true) (j : Nat) (hj : j < xs.length) {a v v' : BitVec 64}
    (hE : xs[j] = witV4U64 a v) :
    ∃ F, (cell64 a v ⋆ F) (witV4MemOf xs) ∧
      ∀ m', (cell64 a v' ⋆ F) m' → m' = witV4MemOf (xs.set j (witV4U64 a v')) := by
  obtain ⟨F, hF, hUpd⟩ := witV4MemOf_sep_update hd j hj
  have hLen : (scalarToBytes i64 v').length = (xs[j]).2.length := by
    rw [hE]; simp [witV4U64, scalarToBytes]
  obtain ⟨_, hEq'⟩ := hUpd (scalarToBytes i64 v') hLen
  have hSetEq : xs.set j ((xs[j]).1, scalarToBytes i64 v') = xs.set j (witV4U64 a v') := by
    rw [hE]; rfl
  refine ⟨F, by rw [hE] at hF; exact hF, fun m' hm' => ?_⟩
  rw [← hSetEq]; exact hEq' m' (by rw [hE]; exact hm')

private theorem witV4MemOf_set_cell32 {xs : List (BitVec 64 × List UInt8)}
    (hd : witV4MemDisj xs = true) (j : Nat) (hj : j < xs.length) {a : BitVec 64}
    {v v' : BitVec 32} (hE : xs[j] = witV4U32 a v) :
    ∃ F, (cell (t := i32) a v ⋆ F) (witV4MemOf xs) ∧
      ∀ m', (cell (t := i32) a v' ⋆ F) m' → m' = witV4MemOf (xs.set j (witV4U32 a v')) := by
  obtain ⟨F, hF, hUpd⟩ := witV4MemOf_sep_update hd j hj
  have hLen : (scalarToBytes i32 v').length = (xs[j]).2.length := by
    rw [hE]; simp [witV4U32, scalarToBytes]
  obtain ⟨_, hEq'⟩ := hUpd (scalarToBytes i32 v') hLen
  have hSetEq : xs.set j ((xs[j]).1, scalarToBytes i32 v') = xs.set j (witV4U32 a v') := by
    rw [hE]; rfl
  refine ⟨F, by rw [hE] at hF; exact hF, fun m' hm' => ?_⟩
  rw [← hSetEq]; exact hEq' m' (by rw [hE]; exact hm')

private theorem witV4MemOf_wr64 {xs : List (BitVec 64 × List UInt8)}
    (hd : witV4MemDisj xs = true) (j : Nat) (hj : j < xs.length) {a v0 v1 : BitVec 64}
    (hE : xs[j] = witV4U64 a v0) {K : Mem 64 → Prop}
    (hK : witV4MemDisj (xs.set j (witV4U64 a v1)) = true →
      K (witV4MemOf (xs.set j (witV4U64 a v1)))) :
    v2Wr64 a v1 K (witV4MemOf xs) := by
  obtain ⟨F, hF, hUpd⟩ := witV4MemOf_sep_update hd j hj
  have hLen : (scalarToBytes i64 v1).length = (xs[j]).2.length := by
    rw [hE]; simp [witV4U64, scalarToBytes]
  obtain ⟨hD', hEq'⟩ := hUpd (scalarToBytes i64 v1) hLen
  have hSetEq : xs.set j ((xs[j]).1, scalarToBytes i64 v1) = xs.set j (witV4U64 a v1) := by
    rw [hE]; rfl
  rw [hSetEq] at hD'
  refine ⟨v0, F, by rw [hE] at hF; exact hF, fun m' hm' => ?_⟩
  have hmEq : m' = witV4MemOf (xs.set j (witV4U64 a v1)) := by
    rw [← hSetEq]; exact hEq' m' (by rw [hE]; exact hm')
  exact hmEq ▸ hK hD'

private theorem witV4MemOf_wr32 {xs : List (BitVec 64 × List UInt8)}
    (hd : witV4MemDisj xs = true) (j : Nat) (hj : j < xs.length) {a : BitVec 64}
    {v0 v1 : BitVec 32} (hE : xs[j] = witV4U32 a v0) {K : Mem 64 → Prop}
    (hK : witV4MemDisj (xs.set j (witV4U32 a v1)) = true →
      K (witV4MemOf (xs.set j (witV4U32 a v1)))) :
    v2Wr32 a v1 K (witV4MemOf xs) := by
  obtain ⟨F, hF, hUpd⟩ := witV4MemOf_sep_update hd j hj
  have hLen : (scalarToBytes i32 v1).length = (xs[j]).2.length := by
    rw [hE]; simp [witV4U32, scalarToBytes]
  obtain ⟨hD', hEq'⟩ := hUpd (scalarToBytes i32 v1) hLen
  have hSetEq : xs.set j ((xs[j]).1, scalarToBytes i32 v1) = xs.set j (witV4U32 a v1) := by
    rw [hE]; rfl
  rw [hSetEq] at hD'
  refine ⟨v0, F, by rw [hE] at hF; exact hF, fun m' hm' => ?_⟩
  have hmEq : m' = witV4MemOf (xs.set j (witV4U32 a v1)) := by
    rw [← hSetEq]; exact hEq' m' (by rw [hE]; exact hm')
  exact hmEq ▸ hK hD'

private theorem union_empty_r (m : Mem 64) : m.union ∅ = m := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  simp [Std.ExtHashMap.getElem?_union]

private theorem v4EnvSub_refl (Γ : Env) : v2EnvSub Γ Γ := fun _ _ _ _ _ _ _ h => h

private theorem v4Call_of {Γ : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {Q : Post bs} {m : Mem 64} (h : Γ f as bs xs m Q (fun _ _ _ _ => False)) :
    v2Call Γ f as bs xs Q m := ⟨Q, h, fun _ _ hq => hq⟩

private theorem v4Call1_of {Γ : Env} {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as}
    {k : Val b → Mem 64 → Prop} {m : Mem 64}
    (h : Γ f as [b] xs m (fun r => k r.1) (fun _ _ _ _ => False)) :
    v2Call1 Γ f as b xs k m := ⟨_, h, fun _ _ hq => hq⟩

private theorem v4Call0_of {Γ : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k : Mem 64 → Prop} {m : Mem 64}
    (h : Γ f as [] xs m (fun _ => k) (fun _ _ _ _ => False)) :
    v2Call0 Γ f as xs k m := ⟨_, h, fun _ _ hq => hq⟩

public section

/-! ## 2. Closed Concrete Callee Environments & Heaps -/

/-- Concrete `LkV4IndSt` + DFS-stack cells for `lk_v4_ind_has_any_occ`:
`st = 0x20000#64`, `rt = 0x30000#64`, `pool = 0x30100#64`, `ntypes = 2#64`,
`ind_name[0] = 0x70010#64`, `ind_name[1] = 0x70020#64`, DFS stack `0x80000#64`. -/
@[expose] def witV4OccCells (slot0 : BitVec 64) : List (BitVec 64 × List UInt8) :=
  [ witV4U64 0x20000#64 0x30000#64
  , witV4U64 (0x20000#64 + 8#64) 0x30100#64
  , witV4U64 (0x20000#64 + 56#64) 2#64
  , witV4U64 (0x20000#64 + 136#64) 0x70010#64
  , witV4U64 (0x20000#64 + 144#64) 0x70020#64
  , witV4U64 0x80000#64 slot0 ]

/-- Closed concrete callee environment for compiled `lk_v4_ind_has_any_occ`:
checks exact pointer equality in `lk_name_eq` (`nm = target ↦ 1#32`, else `0#32`) and enforces
exact `16384`-byte `c0_mheap_malloc` and matching `c0_mheap_free(rt, 0x80000#64)`. -/
@[expose] def witV4OccEnv (nmRet : BitVec 64) : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_is_scalar" ∧ as = [i64] ∧ bs = [i32] then
    Q (cast (by rw [h1.2.2]) (0#32, ())) m
  else if h2 : f = "c0_mheap_malloc" ∧ as = [i64, i64] ∧ bs = [i64] then
    let a : Tup Val [i64, i64] := cast (by rw [h2.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 = 16384#64 ∧ Q (cast (by rw [h2.2.2]) (0x80000#64, ())) m
  else if h3 : f = "lk_obj_tag" ∧ as = [i64] ∧ bs = [i32] then
    Q (cast (by rw [h3.2.2]) (4#32, ())) m
  else if h4 : f = "lk_ctor_get" ∧ as = [i64, i32] ∧ bs = [i64] then
    Q (cast (by rw [h4.2.2]) (nmRet, ())) m
  else if h5 : f = "lk_name_eq" ∧ as = [i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64] := cast (by rw [h5.2.1]) xs
    a.1 = 0x30100#64 ∧
      Q (cast (by rw [h5.2.2]) (if a.2.1 = a.2.2.1 then 1#32 else 0#32, ())) m
  else if h6 : f = "c0_mheap_free" ∧ as = [i64, i64] ∧ bs = [] then
    let a : Tup Val [i64, i64] := cast (by rw [h6.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 = 0x80000#64 ∧ Q (cast (by rw [h6.2.2]) ()) m
  else False

/-- Concrete `LkV4IndSt` cells for `lk_v4_ind_is_valid_app_i` (`st = 0x20000#64`, `ntypes = 2#64`,
`nparams = 0#64`, `nindices[1] = 0#64`, `ind_const[1] = 0x71000#64`). -/
@[expose] def witV4ValidAppCells : List (BitVec 64 × List UInt8) :=
  [ witV4U64 0x20000#64 0x30000#64
  , witV4U64 (0x20000#64 + 8#64) 0x30100#64
  , witV4U64 (0x20000#64 + 48#64) 0#64
  , witV4U64 (0x20000#64 + 56#64) 2#64
  , witV4U64 (0x20000#64 + 216#64 + 8#64) 0x71000#64
  , witV4U64 (0x20000#64 + 248#64 + 8#64) 0#64 ]

/-- Closed concrete callee environment for compiled `lk_v4_ind_is_valid_app_i`. -/
@[expose] def witV4ValidAppEnv : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_is_scalar" ∧ as = [i64] ∧ bs = [i32] then
    Q (cast (by rw [h1.2.2]) (0#32, ())) m
  else if h2 : f = "lk_obj_tag" ∧ as = [i64] ∧ bs = [i32] then
    Q (cast (by rw [h2.2.2]) (4#32, ())) m
  else if h3 : f = "lk_expr_eqv" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64] := cast (by rw [h3.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 = 0x30100#64 ∧
      Q (cast (by rw [h3.2.2]) (if a.2.2.1 = a.2.2.2.1 then 1#32 else 0#32, ())) m
  else False

/-- Concrete `LkV4IndSt` cells for `lk_v4_ind_check_positivity` (`st = 0x20000#64`, `ntypes = 2#64`,
saved `lctx` `(sh, sn)` at `st + 328` / `st + 336`). -/
@[expose] def witV4PosCells (lh ln : BitVec 64) : List (BitVec 64 × List UInt8) :=
  [ witV4U64 0x20000#64 0x30000#64
  , witV4U64 (0x20000#64 + 56#64) 2#64
  , witV4U64 (0x20000#64 + 328#64) lh
  , witV4U64 (0x20000#64 + 336#64) ln ]

/-- Closed concrete callee environment for compiled `lk_v4_ind_check_positivity`:
`tagW = 7#32` (`forallE`) with `domOcc = 1#32` triggers negative mutual rejection (`13#32`);
`tagW = 5#32` (`app`) with `app1 = 1#32` triggers positive mutual `I_1` acceptance (`0#32`). -/
@[expose] def witV4PosEnv (tagW : BitVec 32) : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_inc" ∧ as = [i64] ∧ bs = [] then
    Q (cast (by rw [h1.2.2]) ()) m
  else if h2 : f = "lk_v4_ind_tc_whnf" ∧ as = [i64, i64] ∧ bs = [i64] then
    Q (cast (by rw [h2.2.2]) (0x72000#64, ())) m
  else if h3 : f = "lk_dec" ∧ as = [i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64] := cast (by rw [h3.2.1]) xs
    a.1 = 0x30000#64 ∧ Q (cast (by rw [h3.2.2]) (0#32, ())) m
  else if h4 : f = "lk_v4_ind_has_any_occ" ∧ as = [i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h4.2.2]) (1#32, ())) m
  else if h5 : f = "lk_obj_tag" ∧ as = [i64] ∧ bs = [i32] then
    Q (cast (by rw [h5.2.2]) (tagW, ())) m
  else if h6 : f = "lk_ctor_get" ∧ as = [i64, i32] ∧ bs = [i64] then
    Q (cast (by rw [h6.2.2]) (0x72100#64, ())) m
  else if h7 : f = "lk_v4_ind_is_valid_app_i" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64] := cast (by rw [h7.2.1]) xs
    Q (cast (by rw [h7.2.2]) (if a.2.2.1 = 1#64 then 1#32 else 0#32, ())) m
  else False

/-- Concrete stateful `LkV4IndSt` heap cells for `lk_v4_ind_destroy` parameterized by live
allocation count `leaked` and LIFO erase log `erased` (stored in real cells `0x90000..0x90027`):
- `ntypes = 2#64`, `added = [0x40000#64, 0x40100#64, 0x40200#64]` (`3` entries),
- `nminors = 2`, `type 0`: `n_indices_init = 1` + `3` non-null handles,
- `type 1`: `n_indices_init = 2` + `3` non-null handles,
- `n_params_init = 1`, `levels`: `2` non-null handles (`elim_level`, `levels`),
- `lctxLive = 2`, `ngenLive = 1`, `st` heap block = `1` (total initial live = `18`). -/
@[expose] def witV4DestroyCellsOf (leaked : Nat) (erased : List (BitVec 64)) :
    List (BitVec 64 × List UInt8) :=
  [ witV4U64 0x20000#64 0x30000#64
  , witV4U64 (0x20000#64 + 8#64) 0x30100#64
  , witV4U64 (0x20000#64 + 16#64) 0x30200#64
  , witV4U64 (0x20000#64 + 56#64) 2#64
  , witV4U64 (0x20000#64 + 72#64) 0x50220#64
  , witV4U64 (0x20000#64 + 80#64) 0#64
  , witV4U64 (0x20000#64 + 88#64) 0x50200#64
  , witV4U64 (0x20000#64 + 216#64) 0x50030#64
  , witV4U64 (0x20000#64 + 224#64) 0x50130#64
  , witV4U64 (0x20000#64 + 232#64) 0x50020#64
  , witV4U64 (0x20000#64 + 240#64) 0#64
  , witV4U64 (0x20000#64 + 264#64) 1#64
  , witV4U64 (0x20000#64 + 272#64) 2#64
  , witV4U64 (0x20000#64 + 280#64) 0#64
  , witV4U64 (0x20000#64 + 288#64) 0x50110#64
  , witV4U64 (0x20000#64 + 296#64) 0x50000#64
  , witV4U64 (0x20000#64 + 304#64) 0x50100#64
  , witV4U64 (0x20000#64 + 368#64) 1#64
  , witV4U64 (0x20000#64 + 376#64) 2#64
  , witV4U64 (0x20000#64 + 384#64) 3#64
  , witV4U64 (0x20000#64 + 1552#64) 0x40000#64
  , witV4U64 (0x20000#64 + 1560#64) 0x40100#64
  , witV4U64 (0x20000#64 + 1568#64) 0x40200#64
  , witV4U64 0x90000#64 (BitVec.ofNat 64 leaked)
  , witV4U64 0x90008#64 (BitVec.ofNat 64 erased.length)
  , witV4U64 0x90010#64 (erased.getD 0 0#64)
  , witV4U64 0x90018#64 (erased.getD 1 0#64)
  , witV4U64 0x90020#64 (erased.getD 2 0#64) ]

/-- Closed stateful callee environment for compiled `lk_v4_ind_destroy`:
every `lk_env_erase`, `lk_v2_ind_dec_arr`, `lk_dec`, `lk_lctx_destroy`, `lk_ngen_destroy`, and
`c0_mheap_free` step genuinely transitions `witV4MemOf (witV4DestroyCellsOf leaked erased)`. -/
@[expose] def witV4DestroyEnv : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_env_erase" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64] := cast (by rw [h1.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 = 0x30100#64 ∧ a.2.2.1 = 0x30200#64 ∧
      ∃ (leaked : Nat) (erased : List (BitVec 64)),
        erased.length < 3 ∧ m = witV4MemOf (witV4DestroyCellsOf leaked erased) ∧
        Q (cast (by rw [h1.2.2]) (1#32, ()))
          (witV4MemOf (witV4DestroyCellsOf leaked (erased ++ [a.2.2.2.1])))
  else if h2 : f = "lk_v2_ind_dec_arr" ∧ as = [i64, i64, i64] ∧ bs = [] then
    let a : Tup Val [i64, i64, i64] := cast (by rw [h2.2.1]) xs
    a.1 = 0x30000#64 ∧
      ∃ (leaked : Nat) (erased : List (BitVec 64)),
        m = witV4MemOf (witV4DestroyCellsOf (leaked + a.2.2.1.toNat) erased) ∧
        Q (cast (by rw [h2.2.2]) ()) (witV4MemOf (witV4DestroyCellsOf leaked erased))
  else if h3 : f = "lk_dec" ∧ as = [i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64] := cast (by rw [h3.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 ≠ 0#64 ∧
      ∃ (leaked : Nat) (erased : List (BitVec 64)),
        m = witV4MemOf (witV4DestroyCellsOf (leaked + 1) erased) ∧
        Q (cast (by rw [h3.2.2]) (0#32, ())) (witV4MemOf (witV4DestroyCellsOf leaked erased))
  else if h4 : f = "lk_lctx_destroy" ∧ as = [i64, i64] ∧ bs = [] then
    let a : Tup Val [i64, i64] := cast (by rw [h4.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 = 0x20000#64 + 328#64 ∧
      ∃ (leaked : Nat) (erased : List (BitVec 64)),
        m = witV4MemOf (witV4DestroyCellsOf (leaked + 2) erased) ∧
        Q (cast (by rw [h4.2.2]) ()) (witV4MemOf (witV4DestroyCellsOf leaked erased))
  else if h5 : f = "lk_ngen_destroy" ∧ as = [i64, i64] ∧ bs = [] then
    let a : Tup Val [i64, i64] := cast (by rw [h5.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 = 0x20000#64 + 352#64 ∧
      ∃ (leaked : Nat) (erased : List (BitVec 64)),
        m = witV4MemOf (witV4DestroyCellsOf (leaked + 1) erased) ∧
        Q (cast (by rw [h5.2.2]) ()) (witV4MemOf (witV4DestroyCellsOf leaked erased))
  else if h6 : f = "c0_mheap_free" ∧ as = [i64, i64] ∧ bs = [] then
    let a : Tup Val [i64, i64] := cast (by rw [h6.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 = 0x20000#64 ∧
      ∃ (erased : List (BitVec 64)),
        m = witV4MemOf (witV4DestroyCellsOf 1 erased) ∧
        Q (cast (by rw [h6.2.2]) ()) (witV4MemOf (witV4DestroyCellsOf 0 erased))
  else False

/-- Closed concrete callee environment for compiled `lk_v4_ind_run_core` (`req_ntypes = 2#64`):
`malPtr = 0#64` exercises OOM (`15#32`); `malPtr = 0x20000#64` exercises full init, clamping
(`mrd = 0 ↦ 128`, `fuel = 2000000000 ↦ 1073741823`), `6`-stage pipeline (`check_ctors` returns
`stageRc`), and commit (`lk_v4_ind_destroy(st, 0#32)`) vs rollback (`lk_v4_ind_destroy(st, 1#32)`).
-/
@[expose] def witV4CoreEnv (malPtr : BitVec 64) (stageRc : BitVec 32) : Env :=
  fun f as bs xs m Q _ =>
    if h1 : f = "lk_is_scalar" ∧ as = [i64] ∧ bs = [i32] then
      let a : Tup Val [i64] := cast (by rw [h1.2.1]) xs
      Q (cast (by rw [h1.2.2]) (if a.1 = 3#64 then 1#32 else 0#32, ())) m
    else if h2 : f = "lk_decl_kind" ∧ as = [i64] ∧ bs = [i32] then
      Q (cast (by rw [h2.2.2]) (6#32, ())) m
    else if h3 : f = "lk_decl_is_unsafe_induct" ∧ as = [i64] ∧ bs = [i32] then
      Q (cast (by rw [h3.2.2]) (0#32, ())) m
    else if h4 : f = "lk_decl_induct_nparams" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h4.2.2]) (3#64, ())) m
    else if h5 : f = "lk_decl_induct_types" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h5.2.2]) (0x60000#64, ())) m
    else if h6 : f = "lk_list_len" ∧ as = [i64] ∧ bs = [i64] then
      let a : Tup Val [i64] := cast (by rw [h6.2.1]) xs
      Q (cast (by rw [h6.2.2]) (if a.1 = 0x60000#64 then 2#64 else 2#64, ())) m
    else if h7 : f = "lk_decl_induct_lparams" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h7.2.2]) (1#64, ())) m
    else if h8 : f = "lk_v2_ind_check_dup_lparams" ∧ as = [i64, i64] ∧ bs = [i32] then
      Q (cast (by rw [h8.2.2]) (0#32, ())) m
    else if h9 : f = "lk_ctor_get" ∧ as = [i64, i32] ∧ bs = [i64] then
      let a : Tup Val [i64, i32] := cast (by rw [h9.2.1]) xs
      Q (cast (by rw [h9.2.2]) (if a.2.1 = 1#32 then 0x60050#64 else 0x60100#64, ())) m
    else if h10 : f = "lk_indtype_ctors" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h10.2.2]) (0x60200#64, ())) m
    else if h11 : f = "lk_list_nil" ∧ as = [] ∧ bs = [i64] then
      Q (cast (by rw [h11.2.2]) (1#64, ())) m
    else if h12 : f = "c0_mheap_malloc" ∧ as = [i64, i64] ∧ bs = [i64] then
      let a : Tup Val [i64, i64] := cast (by rw [h12.2.1]) xs
      a.2.1 = 10744#64 ∧ Q (cast (by rw [h12.2.2]) (malPtr, ())) m
    else if h13 : f = "lk_indtype_name" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h13.2.2]) (0x60300#64, ())) m
    else if h14 : f = "lk_indtype_type" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h14.2.2]) (0x60400#64, ())) m
    else if h15 : f = "lk_lctx_init" ∧ as = [i64, i64] ∧ bs = [] then
      Q (cast (by rw [h15.2.2]) ()) m
    else if h16 : f = "lk_ngen_init_kernel_fresh" ∧ as = [i64, i64] ∧ bs = [i32] then
      Q (cast (by rw [h16.2.2]) (1#32, ())) m
    else if h17 : (f = "lk_v4_ind_check_types" ∨ f = "lk_v4_ind_check_flags_and_elim" ∨
        f = "lk_v4_ind_declare_ind_ctors" ∨ f = "lk_v4_ind_declare_recs" ∨
        f = "lk_v4_ind_check_recs") ∧ as = [i64] ∧ bs = [i32] then
      Q (cast (by rw [h17.2.2]) (0#32, ())) m
    else if h18 : f = "lk_v4_ind_check_ctors" ∧ as = [i64] ∧ bs = [i32] then
      Q (cast (by rw [h18.2.2]) (stageRc, ())) m
    else if h19 : f = "lk_env_update_clean_induct_block" ∧
        as = [i64, i64, i64, i64, i64] ∧ bs = [i32] then
      stageRc = 0#32 ∧ Q (cast (by rw [h19.2.2]) (0#32, ())) m
    else if h20 : f = "lk_v4_ind_destroy" ∧ as = [i64, i32] ∧ bs = [] then
      let a : Tup Val [i64, i32] := cast (by rw [h20.2.1]) xs
      a.1 = 0x20000#64 ∧ a.2.1 = (if stageRc = 0#32 then 0#32 else 1#32) ∧
        Q (cast (by rw [h20.2.2]) ()) m
    else False

/-- Concrete cells for `lk_v4_ind_run_core`: `parent = 0x10000#64` (`mrd = 0#64`,
`fuel = 2000000000#64`) and all `62` written `LkV4IndSt` slots at `0x20000#64`. -/
@[expose] def witV4CoreCells : List (BitVec 64 × List UInt8) :=
  [ witV4U64 0x10000#64 0x35000#64, witV4U64 0x10008#64 0#64
  , witV4U64 0x10010#64 0#64, witV4U64 0x10018#64 2000000000#64
  , witV4U64 0x20000#64 0#64, witV4U64 (0x20000#64 + 8#64) 0#64
  , witV4U64 (0x20000#64 + 16#64) 0#64, witV4U64 (0x20000#64 + 24#64) 0#64
  , witV4U64 (0x20000#64 + 32#64) 0#64, witV4U64 (0x20000#64 + 40#64) 0#64
  , witV4U64 (0x20000#64 + 48#64) 0#64, witV4U64 (0x20000#64 + 56#64) 0#64
  , witV4U64 (0x20000#64 + 64#64) 0#64, witV4U64 (0x20000#64 + 72#64) 0#64
  , witV4U64 (0x20000#64 + 80#64) 0#64, witV4U64 (0x20000#64 + 88#64) 0#64
  , witV4U32 (0x20000#64 + 96#64) 0#32, witV4U32 (0x20000#64 + 100#64) 0#32
  , witV4U32 (0x20000#64 + 104#64) 0#32, witV4U32 (0x20000#64 + 108#64) 0#32
  , witV4U32 (0x20000#64 + 112#64) 0#32, witV4U32 (0x20000#64 + 116#64) 0#32
  , witV4U64 (0x20000#64 + 120#64) 0#64, witV4U64 (0x20000#64 + 128#64) 0#64
  , witV4U64 (0x20000#64 + 136#64) 0#64, witV4U64 (0x20000#64 + 144#64) 0#64
  , witV4U64 (0x20000#64 + 152#64) 0#64, witV4U64 (0x20000#64 + 160#64) 0#64
  , witV4U64 (0x20000#64 + 168#64) 0#64, witV4U64 (0x20000#64 + 176#64) 0#64
  , witV4U64 (0x20000#64 + 184#64) 0#64, witV4U64 (0x20000#64 + 192#64) 0#64
  , witV4U64 (0x20000#64 + 200#64) 0#64, witV4U64 (0x20000#64 + 208#64) 0#64
  , witV4U64 (0x20000#64 + 216#64) 0#64, witV4U64 (0x20000#64 + 224#64) 0#64
  , witV4U64 (0x20000#64 + 232#64) 0#64, witV4U64 (0x20000#64 + 240#64) 0#64
  , witV4U64 (0x20000#64 + 248#64) 0#64, witV4U64 (0x20000#64 + 256#64) 0#64
  , witV4U64 (0x20000#64 + 264#64) 0#64, witV4U64 (0x20000#64 + 272#64) 0#64
  , witV4U64 (0x20000#64 + 280#64) 0#64, witV4U64 (0x20000#64 + 288#64) 0#64
  , witV4U64 (0x20000#64 + 296#64) 0#64, witV4U64 (0x20000#64 + 304#64) 0#64
  , witV4U32 (0x20000#64 + 312#64) 0#32, witV4U32 (0x20000#64 + 316#64) 0#32
  , witV4U32 (0x20000#64 + 320#64) 0#32, witV4U32 (0x20000#64 + 324#64) 0#32
  , witV4U64 (0x20000#64 + 368#64) 0#64, witV4U64 (0x20000#64 + 376#64) 0#64
  , witV4U64 (0x20000#64 + 384#64) 0#64, witV4U64 (0x20000#64 + 392#64) 0#64
  , witV4U64 (0x20000#64 + 10704#64) 0#64, witV4U64 (0x20000#64 + 10712#64) 0#64
  , witV4U64 (0x20000#64 + 10720#64) 0#64, witV4U64 (0x20000#64 + 10728#64) 0#64
  , witV4U32 (0x20000#64 + 10736#64) 0#32, witV4U32 (0x20000#64 + 10740#64) 0#32 ]

/-- Closed concrete callee environment for compiled `lk_sf_v4_add_big_inductive_budget`,
`lk_sf_v4_add_mut2_inductive_budget`, and unified `lk_sf_v4_add_inductive_budget`. -/
@[expose] def witV4TopEnv (npBox ntVal : BitVec 64) : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_is_scalar" ∧ as = [i64] ∧ bs = [i32] then
    let a : Tup Val [i64] := cast (by rw [h1.2.1]) xs
    Q (cast (by rw [h1.2.2]) (if a.1 = npBox then 1#32 else 0#32, ())) m
  else if h2 : f = "lk_decl_kind" ∧ as = [i64] ∧ bs = [i32] then
    Q (cast (by rw [h2.2.2]) (6#32, ())) m
  else if h3 : f = "lk_decl_is_unsafe_induct" ∧ as = [i64] ∧ bs = [i32] then
    Q (cast (by rw [h3.2.2]) (0#32, ())) m
  else if h4 : f = "lk_decl_induct_nparams" ∧ as = [i64] ∧ bs = [i64] then
    Q (cast (by rw [h4.2.2]) (npBox, ())) m
  else if h5 : f = "lk_decl_induct_types" ∧ as = [i64] ∧ bs = [i64] then
    Q (cast (by rw [h5.2.2]) (0x60000#64, ())) m
  else if h6 : f = "lk_list_len" ∧ as = [i64] ∧ bs = [i64] then
    let a : Tup Val [i64] := cast (by rw [h6.2.1]) xs
    Q (cast (by rw [h6.2.2]) (if a.1 = 0x60000#64 then ntVal else 2#64, ())) m
  else if h7 : f = "lk_ctor_get" ∧ as = [i64, i32] ∧ bs = [i64] then
    Q (cast (by rw [h7.2.2]) (0x60100#64, ())) m
  else if h8 : f = "lk_indtype_ctors" ∧ as = [i64] ∧ bs = [i64] then
    Q (cast (by rw [h8.2.2]) (0x60200#64, ())) m
  else if h9 : f = "lk_sf_v3n_add_inductive_budget" ∧
      as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h9.2.2]) (0#32, ())) m
  else if h10 : f = "lk_sf_v4_add_big_inductive_budget" ∧
      as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h10.2.2]) (0#32, ())) m
  else if h11 : f = "lk_sf_v4_add_mut2_inductive_budget" ∧
      as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h11.2.2]) (0#32, ())) m
  else if h12 : f = "lk_v4_ind_run_core" ∧
      as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h12.2.2]) (0#32, ())) m
  else False

/-- Concrete `out_err` cell at `0x18000#64` for top-level dispatch witnesses. -/
@[expose] def witV4OutErrCells (v : BitVec 32) : List (BitVec 64 × List UInt8) :=
  [witV4U32 0x18000#64 v]

end

/-! ## 3. Private Concrete Execution Proofs -/

local macro "witV4Call" : tactic =>
  `(tactic| (
    first | apply v4Call1_of | apply v4Call0_of | apply v4Call_of
    dsimp only [witV4OccEnv, witV4ValidAppEnv, witV4PosEnv, witV4DestroyEnv, witV4CoreEnv,
      witV4TopEnv]
    repeat (rw [dite_eq_right (by decide)])
    rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
    try dsimp only [cast_eq]))

private theorem witV4OccCells_disj (s : BitVec 64) : witV4MemDisj (witV4OccCells s) = true := by
  unfold witV4OccCells witV4U64
  have hLen64 : ∀ v : BitVec 64, (scalarToBytes i64 v).length = 8 := fun _ => by
    simp [scalarToBytes]; rfl
  simp only [witV4MemDisj, witV4DisjPair, List.all_cons, List.all_nil, hLen64]
  decide

private theorem wit_v4_has_any_occ_const0 :
    Func.wp (witV4OccEnv 0x70010#64) lk_v4_ind_has_any_occ.body
      (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4OccCells 0#64))
      (fun r m' => r = (1#32, ()) ∧ m' = witV4MemOf (witV4OccCells 0x71000#64))
      (fun _ _ _ _ => False) := by
  have hd0 := witV4OccCells_disj 0#64
  have hd1 := witV4OccCells_disj 0x71000#64
  refine lk_v4_ind_has_any_occ_const0_hit (v4EnvSub_refl _)
    (rt := 0x30000#64) (pool := 0x30100#64) (in0 := 0x70010#64) (nm := 0x70010#64)
    (raw := 0x80000#64) (eq0 := 1#32)
    (m1 := witV4MemOf (witV4OccCells 0#64)) (m2 := witV4MemOf (witV4OccCells 0#64))
    (m3 := witV4MemOf (witV4OccCells 0x71000#64)) (m4 := witV4MemOf (witV4OccCells 0x71000#64))
    (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · exact witV4MemOf_cell64 hd0 0 (by decide) rfl
  · witV4Call; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨F, hF, hSet⟩ := witV4MemOf_set_cell64 hd0 5 (by decide) (v' := 0x71000#64) rfl
    refine ⟨0#64, F, hF, fun m' hm' => ?_⟩
    have hmEq : m' = witV4MemOf (witV4OccCells 0x71000#64) := by
      simpa [witV4OccCells] using hSet m' hm'
    subst hmEq
    refine ⟨witV4MemOf_cell64 hd1 1 (by decide) rfl, witV4MemOf_cell64 hd1 3 (by decide) rfl,
      ?_, ?_, ?_, ?_⟩
    · witV4Call; exact ⟨rfl, rfl⟩
    · witV4Call; exact ⟨rfl, rfl⟩
    · witV4Call; exact ⟨rfl, rfl⟩
    · witV4Call; exact ⟨rfl, rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl, rfl⟩

private theorem wit_v4_has_any_occ_const1 :
    Func.wp (witV4OccEnv 0x70020#64) lk_v4_ind_has_any_occ.body
      (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4OccCells 0#64))
      (fun r m' => r = (1#32, ()) ∧ m' = witV4MemOf (witV4OccCells 0x71000#64))
      (fun _ _ _ _ => False) := by
  have hd0 := witV4OccCells_disj 0#64
  have hd1 := witV4OccCells_disj 0x71000#64
  refine lk_v4_ind_has_any_occ_const1_hit (v4EnvSub_refl _)
    (rt := 0x30000#64) (pool := 0x30100#64) (in0 := 0x70010#64) (in1 := 0x70020#64)
    (nm := 0x70020#64) (raw := 0x80000#64) (eq1 := 1#32)
    (m1 := witV4MemOf (witV4OccCells 0#64)) (m2 := witV4MemOf (witV4OccCells 0#64))
    (m3 := witV4MemOf (witV4OccCells 0x71000#64)) (m4 := witV4MemOf (witV4OccCells 0x71000#64))
    (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · exact witV4MemOf_cell64 hd0 0 (by decide) rfl
  · witV4Call; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨F, hF, hSet⟩ := witV4MemOf_set_cell64 hd0 5 (by decide) (v' := 0x71000#64) rfl
    refine ⟨0#64, F, hF, fun m' hm' => ?_⟩
    have hmEq : m' = witV4MemOf (witV4OccCells 0x71000#64) := by
      simpa [witV4OccCells] using hSet m' hm'
    subst hmEq
    refine ⟨witV4MemOf_cell64 hd1 1 (by decide) rfl, witV4MemOf_cell64 hd1 3 (by decide) rfl,
      witV4MemOf_cell64 hd1 2 (by decide) rfl, witV4MemOf_cell64 hd1 4 (by decide) rfl,
      ?_, ?_, ?_, ?_, ?_⟩
    · witV4Call; exact ⟨rfl, rfl⟩
    · witV4Call; exact ⟨rfl, rfl⟩
    · witV4Call; exact ⟨rfl, rfl⟩
    · witV4Call; exact ⟨rfl, by decide, rfl⟩
    · witV4Call; exact ⟨rfl, rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl, rfl⟩

private theorem wit_v4_has_any_occ_const_miss :
    Func.wp (witV4OccEnv 0x70030#64) lk_v4_ind_has_any_occ.body
      (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4OccCells 0#64))
      (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OccCells 0x71000#64))
      (fun _ _ _ _ => False) := by
  have hd0 := witV4OccCells_disj 0#64
  have hd1 := witV4OccCells_disj 0x71000#64
  refine lk_v4_ind_has_any_occ_const_miss (v4EnvSub_refl _)
    (rt := 0x30000#64) (pool := 0x30100#64) (in0 := 0x70010#64) (in1 := 0x70020#64)
    (nm := 0x70030#64) (raw := 0x80000#64)
    (m1 := witV4MemOf (witV4OccCells 0#64)) (m2 := witV4MemOf (witV4OccCells 0#64))
    (m3 := witV4MemOf (witV4OccCells 0x71000#64)) (m4 := witV4MemOf (witV4OccCells 0x71000#64))
    (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · exact witV4MemOf_cell64 hd0 0 (by decide) rfl
  · witV4Call; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨F, hF, hSet⟩ := witV4MemOf_set_cell64 hd0 5 (by decide) (v' := 0x71000#64) rfl
    refine ⟨0#64, F, hF, fun m' hm' => ?_⟩
    have hmEq : m' = witV4MemOf (witV4OccCells 0x71000#64) := by
      simpa [witV4OccCells] using hSet m' hm'
    subst hmEq
    refine ⟨witV4MemOf_cell64 hd1 1 (by decide) rfl, witV4MemOf_cell64 hd1 3 (by decide) rfl,
      witV4MemOf_cell64 hd1 2 (by decide) rfl, witV4MemOf_cell64 hd1 4 (by decide) rfl,
      ?_, ?_, ?_, ?_, ?_⟩
    · witV4Call; exact ⟨rfl, rfl⟩
    · witV4Call; exact ⟨rfl, rfl⟩
    · witV4Call; exact ⟨rfl, rfl⟩
    · witV4Call; exact ⟨rfl, by decide, rfl⟩
    · witV4Call; exact ⟨rfl, by decide, rfl⟩
  · witV4Call; exact ⟨rfl, rfl, rfl⟩

private theorem wit_v4_valid_app_oob :
    Func.wp witV4ValidAppEnv lk_v4_ind_is_valid_app_i.body
      (0x20000#64, 0x71000#64, 2#64, 0#64, ()) (witV4MemOf witV4ValidAppCells)
      (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf witV4ValidAppCells)
      (fun _ _ _ _ => False) := by
  have hd : witV4MemDisj witV4ValidAppCells = true := by decide
  refine lk_v4_ind_is_valid_app_i_wp (v4EnvSub_refl _) _ _ _ _ ?_
  obtain ⟨F, hF⟩ := witV4MemOf_cell64 hd 3 (by decide) rfl
  exact ⟨2#64, F, hF, by dsimp only; rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩⟩

private theorem wit_v4_valid_app_mut_I1 :
    Func.wp witV4ValidAppEnv lk_v4_ind_is_valid_app_i.body
      (0x20000#64, 0x71000#64, 1#64, 0#64, ()) (witV4MemOf witV4ValidAppCells)
      (fun r m' => r = (1#32, ()) ∧ m' = witV4MemOf witV4ValidAppCells)
      (fun _ _ _ _ => False) := by
  have hd : witV4MemDisj witV4ValidAppCells = true := by decide
  refine lk_v4_ind_is_valid_app_i_wp (v4EnvSub_refl _) _ _ _ _ ?_
  obtain ⟨Fnt, hFnt⟩ := witV4MemOf_cell64 hd 3 (by decide) rfl
  obtain ⟨Fnp, hFnp⟩ := witV4MemOf_cell64 hd 2 (by decide) rfl
  obtain ⟨Fni, hFni⟩ := witV4MemOf_cell64 hd 5 (by decide) rfl
  obtain ⟨Frt, hFrt⟩ := witV4MemOf_cell64 hd 0 (by decide) rfl
  obtain ⟨Fpl, hFpl⟩ := witV4MemOf_cell64 hd 1 (by decide) rfl
  obtain ⟨Fic, hFic⟩ := witV4MemOf_cell64 hd 4 (by decide) rfl
  refine ⟨2#64, Fnt, hFnt, ?_⟩
  dsimp only; rw [ite_eq_right (by decide)]
  refine ⟨0#64, Fnp, hFnp, 0#64, Fni, by simpa using hFni, 1, ?_⟩
  dsimp only [v4IndValidAppUnwind]
  witV4Call; rw [ite_eq_left (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  refine ⟨0, by decide, 0x30000#64, Frt, hFrt, 0x30100#64, Fpl, hFpl, 0x71000#64, Fic,
    by simpa using hFic, ?_⟩
  witV4Call
  refine ⟨rfl, rfl, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨0, 0#64, Fnp, hFnp, by decide, 0, by decide, rfl, rfl⟩

private theorem witV4Pos_restore {tagW : BitVec 32} {rc : BitVec 32} :
    ∃ vSn F,
      (cell64 (0x20000#64 + 328#64) 0x73000#64 ⋆
        cell64 (0x20000#64 + 336#64) vSn ⋆ F) (witV4MemOf (witV4PosCells 0x73000#64 0#64)) ∧
      (∀ m10, (cell64 (0x20000#64 + 328#64) 0x73000#64 ⋆
        cell64 (0x20000#64 + 336#64) 0#64 ⋆ F) m10 →
        v2Call (witV4PosEnv tagW) "lk_dec" [i64, i64] [i32] (0x30000#64, 0x73000#64, ())
          (fun _ m' => (rc, ()) = (rc, ()) ∧ m' = witV4MemOf (witV4PosCells 0x73000#64 0#64))
          m10) := by
  let c0 := (scalarToBytes i64 0x30000#64).At 0x20000#64
  let c1 := (scalarToBytes i64 2#64).At (0x20000#64 + 56#64)
  let c2 := (scalarToBytes i64 0x73000#64).At (0x20000#64 + 328#64)
  let c3 := (scalarToBytes i64 0#64).At (0x20000#64 + 336#64)
  have h01 : c0.inter c1 = ∅ := witV4DisjPair_inter (by decide)
  have h02 : c0.inter c2 = ∅ := witV4DisjPair_inter (by decide)
  have h03 : c0.inter c3 = ∅ := witV4DisjPair_inter (by decide)
  have h12 : c1.inter c2 = ∅ := witV4DisjPair_inter (by decide)
  have h13 : c1.inter c3 = ∅ := witV4DisjPair_inter (by decide)
  have h23 : c2.inter c3 = ∅ := witV4DisjPair_inter (by decide)
  have h0123 : c0.inter (c1.union (c2.union c3)) = ∅ :=
    inter_union_right_empty h01 (inter_union_right_empty h02 h03)
  have h123 : c1.inter (c2.union c3) = ∅ := inter_union_right_empty h12 h13
  have hMem : witV4MemOf (witV4PosCells 0x73000#64 0#64) = c0.union (c1.union (c2.union c3)) := by
    simp only [witV4MemOf, witV4PosCells, witV4U64, List.foldr, union_empty_r, c0, c1, c2, c3]
  have hSep0 : (Eq c0 ⋆ (Eq c1 ⋆ (Eq c2 ⋆ Eq c3)))
      (witV4MemOf (witV4PosCells 0x73000#64 0#64)) := by
    rw [hMem]
    exact sep_union_of_inter_empty h0123 rfl
      (sep_union_of_inter_empty h123 rfl (sep_union_of_inter_empty h23 rfl rfl))
  refine ⟨0#64, Eq (c0.union c1), ?_, fun m10 hm10 => ?_⟩
  · have hS : ((Eq c2 ⋆ Eq c3) ⋆ (Eq c0 ⋆ Eq c1))
        (witV4MemOf (witV4PosCells 0x73000#64 0#64)) := by fperm hSep0
    obtain ⟨mAB, m01, hEq1, hD1, hAB, h01'⟩ := sep_iff.mp hS
    obtain ⟨m0, m1, hEq2, _, hm0, hm1⟩ := sep_iff.mp h01'
    have h01Eq : m01 = c0.union c1 := by rw [← hEq2, ← hm0, ← hm1]
    have hAB' : (cell64 (0x20000#64 + 328#64) 0x73000#64 ⋆
        cell64 (0x20000#64 + 336#64) 0#64) mAB := hAB
    have hRes : ((cell64 (0x20000#64 + 328#64) 0x73000#64 ⋆
        cell64 (0x20000#64 + 336#64) 0#64) ⋆ Eq (c0.union c1))
        (witV4MemOf (witV4PosCells 0x73000#64 0#64)) := by
      rw [← hEq1]; exact sep_union_of_inter_empty hD1 hAB' h01Eq.symm
    fperm hRes
  · have hmS : (Eq c0 ⋆ (Eq c1 ⋆ (Eq c2 ⋆ Eq c3))) m10 := by
      have hm10' : ((Eq c2 ⋆ Eq c3) ⋆ Eq (c0.union c1)) m10 := hm10
      obtain ⟨mAB, mC, hEq1, hD1, hAB, hmC⟩ := sep_iff.mp hm10'
      have hmC' : (Eq c0 ⋆ Eq c1) mC := by
        rw [← hmC]; exact sep_union_of_inter_empty h01 rfl rfl
      have hS1 : ((Eq c2 ⋆ Eq c3) ⋆ (Eq c0 ⋆ Eq c1)) m10 := by
        rw [← hEq1]; exact sep_union_of_inter_empty hD1 hAB hmC'
      fperm hS1
    obtain ⟨m0, m123, hEq1, _, hm0, h123'⟩ := sep_iff.mp hmS
    obtain ⟨m1, m23, hEq2, _, hm1, h23'⟩ := sep_iff.mp h123'
    obtain ⟨m2, m3, hEq3, _, hm2, hm3⟩ := sep_iff.mp h23'
    have hmEq : m10 = witV4MemOf (witV4PosCells 0x73000#64 0#64) := by
      rw [← hEq1, ← hEq2, ← hEq3, ← hm0, ← hm1, ← hm2, ← hm3, hMem]
    rw [hmEq]
    witV4Call; exact ⟨rfl, rfl, rfl⟩

private theorem wit_v4_pos_rejects_I1_in_I0 :
    Func.wp (witV4PosEnv 7#32) lk_v4_ind_check_positivity.body
      (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4PosCells 0x73000#64 0#64))
      (fun r m' => r = (13#32, ()) ∧ m' = witV4MemOf (witV4PosCells 0x73000#64 0#64))
      (fun _ _ _ _ => False) ∧
    v4Mut2HasOcc v4NegAType v4NegBType
      (.forallE (.const v4NameNegB []) (.const stdFalseName [])) = true ∧
    ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
      (.forallE (.const v4NameNegB []) (.const stdFalseName [])) ∧
    ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
      (.forallE (.const v4NameNegB []) (.sort .zero)) := by
  have hd : witV4MemDisj (witV4PosCells 0x73000#64 0#64) = true := by decide
  let m0 := witV4MemOf (witV4PosCells 0x73000#64 0#64)
  refine lk_v4_ind_check_positivity_rejects_neg_mutual_I1_in_I0 (v4EnvSub_refl _)
    (rt := 0x30000#64) (sh := 0x73000#64) (sn := 0#64) (w := 0x72000#64)
    (dom := 0x72100#64) (oldH := 0x73000#64) (ho := 1#32) (dho := 1#32)
    (m1 := m0) (m2 := m0) (m3 := m0) (m4 := m0) (m5 := m0) (m6 := m0) (m7 := m0)
    (m8 := m0) (m9 := m0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (witV4MemOf_cell64 hd 0 (by decide) rfl)
    (witV4MemOf_cell64 hd 2 (by decide) rfl)
    (witV4MemOf_cell64 hd 3 (by decide) rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (witV4Pos_restore (tagW := 7#32) (rc := 13#32))
  · witV4Call
  · witV4Call
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩

private theorem wit_v4_pos_rejects_I0_in_I1 :
    Func.wp (witV4PosEnv 7#32) lk_v4_ind_check_positivity.body
      (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4PosCells 0x73000#64 0#64))
      (fun r m' => r = (13#32, ()) ∧ m' = witV4MemOf (witV4PosCells 0x73000#64 0#64))
      (fun _ _ _ _ => False) ∧
    v4Mut2HasOcc v4NegAType v4NegBType
      (.forallE (.const v4NameNegA []) (.sort .zero)) = true ∧
    ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
      (.forallE (.const v4NameNegA []) (.sort .zero)) := by
  have hd : witV4MemDisj (witV4PosCells 0x73000#64 0#64) = true := by decide
  let m0 := witV4MemOf (witV4PosCells 0x73000#64 0#64)
  refine lk_v4_ind_check_positivity_rejects_neg_mutual_I0_in_I1 (v4EnvSub_refl _)
    (rt := 0x30000#64) (sh := 0x73000#64) (sn := 0#64) (w := 0x72000#64)
    (dom := 0x72100#64) (oldH := 0x73000#64) (ho := 1#32) (dho := 1#32)
    (m1 := m0) (m2 := m0) (m3 := m0) (m4 := m0) (m5 := m0) (m6 := m0) (m7 := m0)
    (m8 := m0) (m9 := m0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (witV4MemOf_cell64 hd 0 (by decide) rfl)
    (witV4MemOf_cell64 hd 2 (by decide) rfl)
    (witV4MemOf_cell64 hd 3 (by decide) rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (witV4Pos_restore (tagW := 7#32) (rc := 13#32))
  · witV4Call
  · witV4Call
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩

private theorem wit_v4_pos_accepts_I1 :
    Func.wp (witV4PosEnv 5#32) lk_v4_ind_check_positivity.body
      (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4PosCells 0x73000#64 0#64))
      (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4PosCells 0x73000#64 0#64))
      (fun _ _ _ _ => False) := by
  have hd : witV4MemDisj (witV4PosCells 0x73000#64 0#64) = true := by decide
  let m0 := witV4MemOf (witV4PosCells 0x73000#64 0#64)
  refine lk_v4_ind_check_positivity_accepts_mut_I1 (v4EnvSub_refl _)
    (rt := 0x30000#64) (sh := 0x73000#64) (sn := 0#64) (w := 0x72000#64)
    (oldH := 0x73000#64) (ho := 1#32) (tg := 5#32)
    (m1 := m0) (m2 := m0) (m3 := m0) (m4 := m0) (m5 := m0) (m6 := m0) (m7 := m0)
    (m8 := m0) (m9 := m0)
    (by decide) (by decide) (by decide) (by decide)
    (witV4MemOf_cell64 hd 0 (by decide) rfl)
    (witV4MemOf_cell64 hd 2 (by decide) rfl)
    (witV4MemOf_cell64 hd 3 (by decide) rfl)
    ?_ ?_ ?_ ?_ ?_ ?_
    (witV4MemOf_cell64 hd 1 (by decide) rfl) ?_
    (witV4MemOf_cell64 hd 1 (by decide) rfl) ?_ ?_
    (witV4Pos_restore (tagW := 5#32) (rc := 0#32))
  · witV4Call
  · witV4Call
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨by decide, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩
  · witV4Call; exact ⟨rfl, rfl⟩

private theorem witV4DestroyCellsOf_len (leaked : Nat) (erased : List (BitVec 64)) :
    (witV4DestroyCellsOf leaked erased).length = 28 := rfl

private theorem witV4DestroyCellsOf_disj (leaked : Nat) (erased : List (BitVec 64)) :
    witV4MemDisj (witV4DestroyCellsOf leaked erased) = true := by
  unfold witV4DestroyCellsOf witV4U64
  have hLen64 : ∀ v : BitVec 64, (scalarToBytes i64 v).length = 8 := fun _ => by
    simp [scalarToBytes]; rfl
  simp only [witV4MemDisj, witV4DisjPair, List.all_cons, List.all_nil, hLen64]
  decide

private theorem wit_v4_destroy_exec (doRb : BitVec 32) :
    Func.wp witV4DestroyEnv lk_v4_ind_destroy.body (0x20000#64, doRb, ())
      (witV4MemOf (witV4DestroyCellsOf 18 []))
      (fun _ m' => m' = witV4MemOf (witV4DestroyCellsOf 0
        (if doRb ≠ 0#32 then [0x40200#64, 0x40100#64, 0x40000#64] else [])))
      (fun _ _ _ _ => False) := by
  let Inv : Nat → List (BitVec 64) → Mem 64 → Prop :=
    fun leaked erased m => m = witV4MemOf (witV4DestroyCellsOf leaked erased)
  let added : List (BitVec 64) := [0x40000#64, 0x40100#64, 0x40200#64]
  let typeRecs : List (Nat × List (BitVec 64)) :=
    [ (1, [0x50000#64, 0#64, 0x50020#64, 0x50030#64])
    , (2, [0x50100#64, 0x50110#64, 0#64, 0x50130#64]) ]
  have hDCell : ∀ l e (j : Nat) (hj : j < 28) a v,
      (witV4DestroyCellsOf l e)[j]'(by rw [witV4DestroyCellsOf_len]; exact hj) = witV4U64 a v →
      ∃ F, (cell64 a v ⋆ F) (witV4MemOf (witV4DestroyCellsOf l e)) := fun l e j hj _ _ hE =>
    witV4MemOf_cell64 (witV4DestroyCellsOf_disj l e) j
      (by rw [witV4DestroyCellsOf_len]; exact hj) hE
  refine lk_v4_ind_destroy_atomic_rollback_zero_leak (v4EnvSub_refl _)
    (st := 0x20000#64) (rt := 0x30000#64) (pool := 0x30100#64) (env := 0x30200#64)
    (elimLvl := 0x50200#64) (resLvl := 0#64) (lvls := 0x50220#64)
    (doRb := doRb) (added := added) (typeRecs := typeRecs)
    (nMinors := 2) (nParams := 1) (lctxLive := 2) (ngenLive := 1) (Inv := Inv)
    (by decide) (by decide) (by decide) (by decide)
    (by intro t ht
        match t with
        | 0 => exact ⟨by dsimp [typeRecs]; omega, rfl⟩
        | 1 => exact ⟨by dsimp [typeRecs]; omega, rfl⟩)
    (by rintro l e _ rfl; exact hDCell l e 0 (by decide) _ _ rfl)
    (by rintro l e _ rfl; exact hDCell l e 1 (by decide) _ _ rfl)
    (by rintro l e _ rfl; exact hDCell l e 2 (by decide) _ _ rfl)
    (by rintro l e _ rfl; exact hDCell l e 3 (by decide) _ _ rfl)
    (by rintro l e _ rfl
        exact ⟨hDCell l e 6 (by decide) _ _ rfl, hDCell l e 5 (by decide) _ _ rfl,
          hDCell l e 4 (by decide) _ _ rfl⟩)
    (by rintro l e _ rfl; exact hDCell l e 17 (by decide) _ _ rfl)
    (by rintro l e _ rfl; exact hDCell l e 18 (by decide) _ _ rfl)
    (by rintro l e _ rfl; exact hDCell l e 19 (by decide) _ _ rfl)
    (by rintro l e _ rfl j hj
        match j with
        | 0 => exact hDCell l e 20 (by decide) _ _ (by rfl)
        | 1 => exact hDCell l e 21 (by decide) _ _ (by rfl)
        | 2 => exact hDCell l e 22 (by decide) _ _ (by rfl))
    (by rintro l e _ rfl t ht
        match t with
        | 0 =>
          exact ⟨hDCell l e 11 (by decide) _ _ (by rfl), hDCell l e 15 (by decide) _ _ (by rfl),
            hDCell l e 13 (by decide) _ _ (by rfl), hDCell l e 9 (by decide) _ _ (by rfl),
            hDCell l e 7 (by decide) _ _ (by rfl)⟩
        | 1 =>
          exact ⟨hDCell l e 12 (by decide) _ _ (by rfl), hDCell l e 16 (by decide) _ _ (by rfl),
            hDCell l e 14 (by decide) _ _ (by rfl), hDCell l e 10 (by decide) _ _ (by rfl),
            hDCell l e 8 (by decide) _ _ (by rfl)⟩)
    (by rintro l e nm _ k hlt rfl hk
        witV4Call; exact ⟨rfl, rfl, rfl, l, e, hlt, rfl, hk _ rfl⟩)
    (by rintro l e arr cnt _ k hlt rfl hk
        witV4Call
        have hCnt : (BitVec.ofNat 64 cnt).toNat = cnt := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact ⟨rfl, l, e, by simp [hCnt], hk _ rfl⟩)
    (by rintro l e p _ k hne rfl hk
        witV4Call; exact ⟨rfl, hne, l, e, rfl, hk _ rfl⟩)
    (by rintro l e _ k rfl hk
        witV4Call; exact ⟨rfl, rfl, l, e, rfl, hk _ rfl⟩)
    (by rintro l e _ k rfl hk
        witV4Call; exact ⟨rfl, rfl, l, e, rfl, hk _ rfl⟩)
    (by rintro e _ k rfl hk
        witV4Call; exact ⟨rfl, rfl, e, rfl, hk _ rfl⟩)
    rfl

private theorem wit_v4_core_oom :
    Func.wp (witV4CoreEnv 0#64 0#32) lk_v4_ind_run_core.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 2#64, ())
      (witV4MemOf witV4CoreCells)
      (fun r m' => r = (15#32, ()) ∧ m' = witV4MemOf witV4CoreCells)
      (fun _ _ _ _ => False) := by
  suffices hSpec : lkV4IndRunCoreSpec (witV4CoreEnv 0#64 0#32)
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 2#64, ())
      (witV4MemOf witV4CoreCells)
      (fun r m' => r = (15#32, ()) ∧ m' = witV4MemOf witV4CoreCells)
      (fun _ _ _ _ => False) from lk_v4_ind_run_core_wp (v4EnvSub_refl _) _ _ _ _ hSpec
  have hd : witV4MemDisj witV4CoreCells = true := by decide
  dsimp only [lkV4IndRunCoreSpec]
  rw [ite_eq_right (by decide)]
  obtain ⟨F0, hF0⟩ := witV4MemOf_cell64 hd 0 (by decide) rfl
  refine ⟨0x35000#64, F0, hF0, ?_⟩
  dsimp only; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; witV4Call; witV4Call
  rw [ite_eq_left rfl]
  witV4Call; witV4Call; witV4Call; witV4Call
  rw [ite_eq_right (by decide)]
  witV4Call; exact ⟨rfl, by rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩⟩

private theorem wit_v4_core_pipeline_exec (stageRc : BitVec 32) :
    Func.wp (witV4CoreEnv 0x20000#64 stageRc) lk_v4_ind_run_core.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 2#64, ())
      (witV4MemOf witV4CoreCells)
      (fun r m' => r = (stageRc, ()) ∧
        (∃ F, (cell64 (0x20000#64 + 10720#64) 128#64 ⋆ F) m') ∧
        (∃ F, (cell64 (0x20000#64 + 10728#64) 1073741823#64 ⋆ F) m'))
      (fun _ _ _ _ => False) := by
  suffices hSpec : lkV4IndRunCoreSpec (witV4CoreEnv 0x20000#64 stageRc)
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 2#64, ())
      (witV4MemOf witV4CoreCells)
      (fun r m' => r = (stageRc, ()) ∧
        (∃ F, (cell64 (0x20000#64 + 10720#64) 128#64 ⋆ F) m') ∧
        (∃ F, (cell64 (0x20000#64 + 10728#64) 1073741823#64 ⋆ F) m'))
      (fun _ _ _ _ => False) from lk_v4_ind_run_core_wp (v4EnvSub_refl _) _ _ _ _ hSpec
  have hd : witV4MemDisj witV4CoreCells = true := by decide
  dsimp only [lkV4IndRunCoreSpec]
  rw [ite_eq_right (by decide)]
  obtain ⟨F0, hF0⟩ := witV4MemOf_cell64 hd 0 (by decide) rfl
  refine ⟨0x35000#64, F0, hF0, ?_⟩
  dsimp only; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; witV4Call; witV4Call
  rw [ite_eq_left rfl]
  witV4Call; witV4Call; witV4Call; witV4Call
  rw [ite_eq_right (by decide)]
  witV4Call; refine ⟨rfl, ?_⟩
  rw [ite_eq_right (by decide)]
  dsimp only [v4RunCoreInitSt]
  refine witV4MemOf_wr64 hd 4 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 5 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 6 (by decide) rfl fun hd => ?_
  obtain ⟨Fp0, hFp0⟩ := witV4MemOf_cell64 hd 0 (by decide) rfl
  refine ⟨0x35000#64, Fp0, hFp0, witV4MemOf_wr64 hd 7 (by decide) rfl fun hd => ?_⟩
  obtain ⟨Fp1, hFp1⟩ := witV4MemOf_cell64 hd 1 (by decide) rfl
  refine ⟨0#64, Fp1, hFp1,
    witV4MemOf_wr64 hd 8 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 9 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 10 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 11 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 12 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 13 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 14 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 15 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 16 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 17 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 18 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 19 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 20 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 21 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 22 (by decide) rfl fun hd => ?_⟩
  witV4Call
  refine witV4MemOf_wr64 hd 24 (by decide) rfl fun hd => ?_
  witV4Call
  refine witV4MemOf_wr64 hd 26 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 28 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 30 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 32 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 34 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 36 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 38 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 40 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 42 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 44 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 46 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 48 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 23 (by decide) rfl fun hd => ?_
  rw [ite_eq_left rfl]; witV4Call
  refine witV4MemOf_wr64 hd 25 (by decide) rfl fun hd => ?_
  rw [ite_eq_left rfl]; witV4Call
  refine witV4MemOf_wr64 hd 27 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 29 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 31 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 33 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 35 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 37 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 39 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 41 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 43 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 45 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 47 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 49 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 50 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 51 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 52 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 53 (by decide) rfl fun hd => ?_
  obtain ⟨Fmrd, hFmrd⟩ := witV4MemOf_cell64 hd 2 (by decide) rfl
  obtain ⟨Ffl, hFfl⟩ := witV4MemOf_cell64 hd 3 (by decide) rfl
  obtain ⟨Fp2, hFp2⟩ := witV4MemOf_cell64 hd 0 (by decide) rfl
  refine ⟨0#64, Fmrd, hFmrd, 2000000000#64, Ffl, hFfl, 0x35000#64, Fp2, hFp2,
    witV4MemOf_wr64 hd 54 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 55 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 56 (by decide) rfl fun hd =>
    witV4MemOf_wr64 hd 57 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 58 (by decide) rfl fun hd =>
    witV4MemOf_wr32 hd 59 (by decide) rfl fun hd => ?_⟩
  witV4Call; witV4Call; rw [ite_eq_right (by decide)]
  dsimp only [v4RunCorePipeline]
  apply v4Call1_of; dsimp only [witV4CoreEnv]; repeat rw [dite_eq_right (by decide)]
  rw [dite_eq_left ⟨Or.inl rfl, rfl, rfl⟩]; dsimp only [cast_eq]
  dsimp only [v4RunCoreStage2]; rw [ite_eq_left rfl]
  apply v4Call1_of; dsimp only [witV4CoreEnv]; repeat rw [dite_eq_right (by decide)]
  rw [dite_eq_left ⟨Or.inr (Or.inl rfl), rfl, rfl⟩]; dsimp only [cast_eq]
  dsimp only [v4RunCoreStage3]; rw [ite_eq_left rfl]
  witV4Call
  have hMrd : lkSfV4IndClampMrd 0#64 = 128#64 := by decide
  have hFuel : lkSfV4IndClampFuel 2000000000#64 = 1073741823#64 := by decide
  have hPost1 := witV4MemOf_cell64 hd 56 (by decide) rfl
  have hPost2 := witV4MemOf_cell64 hd 57 (by decide) rfl
  rw [hMrd] at hPost1; rw [hFuel] at hPost2
  have hPost := And.intro hPost1 hPost2
  dsimp only [v4RunCoreStage4]
  by_cases h0 : stageRc = 0#32
  · subst h0; rw [ite_eq_left rfl]
    apply v4Call1_of; dsimp only [witV4CoreEnv]; repeat rw [dite_eq_right (by decide)]
    rw [dite_eq_left ⟨Or.inr (Or.inr (Or.inl rfl)), rfl, rfl⟩]; dsimp only [cast_eq]
    dsimp only [v4RunCoreStage5]; rw [ite_eq_left rfl]
    apply v4Call1_of; dsimp only [witV4CoreEnv]; repeat rw [dite_eq_right (by decide)]
    rw [dite_eq_left ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl⟩]; dsimp only [cast_eq]
    dsimp only [v4RunCoreStage6]; rw [ite_eq_left rfl]
    apply v4Call1_of; dsimp only [witV4CoreEnv]; repeat rw [dite_eq_right (by decide)]
    rw [dite_eq_left ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl, rfl⟩]; dsimp only [cast_eq]
    dsimp only [v4RunCoreFin]; rw [ite_eq_left rfl]
    obtain ⟨Fna, hFna⟩ := witV4MemOf_cell64 hd 52 (by decide) rfl
    refine ⟨0#64, Fna, hFna, ?_⟩
    witV4Call; refine ⟨rfl, ?_⟩
    witV4Call; exact ⟨rfl, rfl, rfl, hPost⟩
  · rw [ite_eq_right h0]
    dsimp only [v4RunCoreStage5]; rw [ite_eq_right h0]
    dsimp only [v4RunCoreStage6]; rw [ite_eq_right h0]
    dsimp only [v4RunCoreFin]; rw [ite_eq_right h0]
    witV4Call; exact ⟨rfl, by simp [h0], rfl, hPost⟩

private theorem wit_v4_add_big_exec :
    Func.wp (witV4TopEnv 3#64 1#64) lk_sf_v4_add_big_inductive_budget.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
      (witV4MemOf (witV4OutErrCells 99#32))
      (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 0#32))
      (fun _ _ _ _ => False) := by
  have hd : witV4MemDisj (witV4OutErrCells 99#32) = true := by decide
  refine lk_sf_v4_add_big_inductive_budget_wp (v4EnvSub_refl _) _ _ _ _ ?_
  dsimp only [lkSfV4AddBigSpec]; witV4Call
  dsimp only [v2AdRetErr]; rw [ite_eq_left (by decide)]
  obtain ⟨F, hF, hSet⟩ := witV4MemOf_set_cell32 hd 0 (by decide) (v' := 0#32) rfl
  exact ⟨99#32, F, hF, fun m' hm' => ⟨rfl, by simpa [witV4OutErrCells] using hSet m' hm'⟩⟩

private theorem wit_v4_add_mut2_exec :
    Func.wp (witV4TopEnv 3#64 2#64) lk_sf_v4_add_mut2_inductive_budget.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
      (witV4MemOf (witV4OutErrCells 99#32))
      (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 0#32))
      (fun _ _ _ _ => False) := by
  have hd : witV4MemDisj (witV4OutErrCells 99#32) = true := by decide
  refine lk_sf_v4_add_mut2_inductive_budget_wp (v4EnvSub_refl _) _ _ _ _ ?_
  dsimp only [lkSfV4AddMut2Spec]; witV4Call
  dsimp only [v2AdRetErr]; rw [ite_eq_left (by decide)]
  obtain ⟨F, hF, hSet⟩ := witV4MemOf_set_cell32 hd 0 (by decide) (v' := 0#32) rfl
  exact ⟨99#32, F, hF, fun m' hm' => ⟨rfl, by simpa [witV4OutErrCells] using hSet m' hm'⟩⟩

private theorem wit_v4_top_dispatch_exec (npBox ntVal : BitVec 64)
    (hNpNe : npBox ≠ 0x50000#64) (hNt : ntVal = 1#64 ∨ ntVal = 2#64) :
    Func.wp (witV4TopEnv npBox ntVal) lk_sf_v4_add_inductive_budget.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
      (witV4MemOf (witV4OutErrCells 99#32))
      (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 99#32))
      (fun _ _ _ _ => False) := by
  suffices hSpec : lkSfV4AddInductiveBudgetSpec (witV4TopEnv npBox ntVal)
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
      (witV4MemOf (witV4OutErrCells 99#32))
      (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 99#32))
      (fun _ _ _ _ => False) from lk_sf_v4_add_inductive_budget_wp (v4EnvSub_refl _) _ _ _ _ hSpec
  dsimp only [lkSfV4AddInductiveBudgetSpec]
  rw [ite_eq_right (by decide)]
  witV4Call
  have hNe : (0x50000#64 : BitVec 64) ≠ npBox := hNpNe.symm
  simp only [hNe, ite_false]
  rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; simp only [ite_true]; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; simp only [ite_true]
  rcases hNt with rfl | rfl
  · rw [ite_eq_left rfl]
    witV4Call; witV4Call; witV4Call
    simp only [show (0x60200#64 : BitVec 64) ≠ 0x60000#64 by decide, ite_false]
    by_cases hle : (npBox >>> 1).ule 16#64 = true ∧ (2#64 : BitVec 64).ule 64#64 = true
    · rw [ite_eq_left hle]; witV4Call; rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hle]; witV4Call; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by decide), ite_eq_left rfl]; witV4Call; exact ⟨rfl, rfl⟩

private theorem wit_v4_top_reject_nt3 :
    Func.wp (witV4TopEnv 3#64 3#64) lk_sf_v4_add_inductive_budget.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
      (witV4MemOf (witV4OutErrCells 99#32))
      (fun r m' => r = (13#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 13#32))
      (fun _ _ _ _ => False) := by
  have hd : witV4MemDisj (witV4OutErrCells 99#32) = true := by decide
  refine lk_sf_v4_add_inductive_budget_wp (v4EnvSub_refl _) _ _
    (fun (r : Tup Val [i32]) m' => r = (13#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 13#32))
    _ ?_
  dsimp only [lkSfV4AddInductiveBudgetSpec]
  rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; rw [ite_eq_right (by decide)]
  witV4Call; witV4Call; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [v2AdRetErr]; rw [ite_eq_left (by decide)]
  obtain ⟨F, hF, hSet⟩ := witV4MemOf_set_cell32 hd 0 (by decide) (v' := 13#32) rfl
  exact ⟨99#32, F, hF, fun m' hm' => ⟨rfl, by simpa [witV4OutErrCells] using hSet m' hm'⟩⟩

public section

/-! ## 4. Zero-Hypothesis Stage-4 V4 Compiled-WP Witness (`isForall = false`, `<= std3`) -/

/-- Zero-hypothesis (`isForall = false`), arch-free (`0` ISA imports), `<= std3` witness
conjunctively packaging concrete compiled C++0 executions under closed concrete callee `Env`s
(`witV4OccEnv`, `witV4ValidAppEnv`, `witV4PosEnv`, stateful `witV4DestroyEnv`, `witV4CoreEnv`,
`witV4TopEnv`) with `78`-fn `lkSfV4IndMod` certification, clamped budget bounds, and `MR 156`'s
`nv_univV4Mutual2Ind_zero_hyp` semantic consistency witness. -/
theorem nv_univV4Mutual2IndWp_zero_hyp :
    -- 1. Compiled `lk_v4_ind_has_any_occ`: hit on `I_0`, hit on `I_1`, miss on non-mutual const
    (Func.wp (witV4OccEnv 0x70010#64) lk_v4_ind_has_any_occ.body
        (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4OccCells 0#64))
        (fun r m' => r = (1#32, ()) ∧ m' = witV4MemOf (witV4OccCells 0x71000#64))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4OccEnv 0x70020#64) lk_v4_ind_has_any_occ.body
        (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4OccCells 0#64))
        (fun r m' => r = (1#32, ()) ∧ m' = witV4MemOf (witV4OccCells 0x71000#64))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4OccEnv 0x70030#64) lk_v4_ind_has_any_occ.body
        (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4OccCells 0#64))
        (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OccCells 0x71000#64))
        (fun _ _ _ _ => False)) ∧
    -- 2. Compiled `lk_v4_ind_is_valid_app_i` & `lk_v4_ind_check_positivity` (neg/pos mutual)
    (Func.wp witV4ValidAppEnv lk_v4_ind_is_valid_app_i.body
        (0x20000#64, 0x71000#64, 2#64, 0#64, ()) (witV4MemOf witV4ValidAppCells)
        (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf witV4ValidAppCells)
        (fun _ _ _ _ => False) ∧
     Func.wp witV4ValidAppEnv lk_v4_ind_is_valid_app_i.body
        (0x20000#64, 0x71000#64, 1#64, 0#64, ()) (witV4MemOf witV4ValidAppCells)
        (fun r m' => r = (1#32, ()) ∧ m' = witV4MemOf witV4ValidAppCells)
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4PosEnv 7#32) lk_v4_ind_check_positivity.body
        (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4PosCells 0x73000#64 0#64))
        (fun r m' => r = (13#32, ()) ∧ m' = witV4MemOf (witV4PosCells 0x73000#64 0#64))
        (fun _ _ _ _ => False) ∧
     v4Mut2HasOcc v4NegAType v4NegBType
        (.forallE (.const v4NameNegB []) (.const stdFalseName [])) = true ∧
     ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
        (.forallE (.const v4NameNegB []) (.const stdFalseName [])) ∧
     v4Mut2HasOcc v4NegAType v4NegBType
        (.forallE (.const v4NameNegA []) (.sort .zero)) = true ∧
     ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
        (.forallE (.const v4NameNegA []) (.sort .zero)) ∧
     Func.wp (witV4PosEnv 5#32) lk_v4_ind_check_positivity.body
        (0x20000#64, 0x71000#64, ()) (witV4MemOf (witV4PosCells 0x73000#64 0#64))
        (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4PosCells 0x73000#64 0#64))
        (fun _ _ _ _ => False)) ∧
    -- 3. Compiled `lk_v4_ind_destroy` (stateful `witV4DestroyEnv`): commit & LIFO rollback
    (Func.wp witV4DestroyEnv lk_v4_ind_destroy.body (0x20000#64, 0#32, ())
        (witV4MemOf (witV4DestroyCellsOf 18 []))
        (fun _ m' => m' = witV4MemOf (witV4DestroyCellsOf 0 []))
        (fun _ _ _ _ => False) ∧
     Func.wp witV4DestroyEnv lk_v4_ind_destroy.body (0x20000#64, 1#32, ())
        (witV4MemOf (witV4DestroyCellsOf 18 []))
        (fun _ m' => m' = witV4MemOf (witV4DestroyCellsOf 0
          [0x40200#64, 0x40100#64, 0x40000#64]))
        (fun _ _ _ _ => False)) ∧
    -- 4. Compiled `lk_v4_ind_run_core` (OOM, commit, rollback with clamped budgets)
    (Func.wp (witV4CoreEnv 0#64 0#32) lk_v4_ind_run_core.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 2#64, ())
        (witV4MemOf witV4CoreCells)
        (fun r m' => r = (15#32, ()) ∧ m' = witV4MemOf witV4CoreCells)
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4CoreEnv 0x20000#64 0#32) lk_v4_ind_run_core.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 2#64, ())
        (witV4MemOf witV4CoreCells)
        (fun r m' => r = (0#32, ()) ∧
          (∃ F, (cell64 (0x20000#64 + 10720#64) 128#64 ⋆ F) m') ∧
          (∃ F, (cell64 (0x20000#64 + 10728#64) 1073741823#64 ⋆ F) m'))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4CoreEnv 0x20000#64 13#32) lk_v4_ind_run_core.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 2#64, ())
        (witV4MemOf witV4CoreCells)
        (fun r m' => r = (13#32, ()) ∧
          (∃ F, (cell64 (0x20000#64 + 10720#64) 128#64 ⋆ F) m') ∧
          (∃ F, (cell64 (0x20000#64 + 10728#64) 1073741823#64 ⋆ F) m'))
        (fun _ _ _ _ => False)) ∧
    -- 5. Compiled wrappers & unified `lk_sf_v4_add_inductive_budget` (fast, big, mut2, reject)
    (Func.wp (witV4TopEnv 3#64 1#64) lk_sf_v4_add_big_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witV4MemOf (witV4OutErrCells 99#32))
        (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 0#32))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4TopEnv 3#64 2#64) lk_sf_v4_add_mut2_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witV4MemOf (witV4OutErrCells 99#32))
        (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 0#32))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4TopEnv 3#64 1#64) lk_sf_v4_add_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witV4MemOf (witV4OutErrCells 99#32))
        (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 99#32))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4TopEnv 41#64 1#64) lk_sf_v4_add_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witV4MemOf (witV4OutErrCells 99#32))
        (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 99#32))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4TopEnv 3#64 2#64) lk_sf_v4_add_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witV4MemOf (witV4OutErrCells 99#32))
        (fun r m' => r = (0#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 99#32))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV4TopEnv 3#64 3#64) lk_sf_v4_add_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witV4MemOf (witV4OutErrCells 99#32))
        (fun r m' => r = (13#32, ()) ∧ m' = witV4MemOf (witV4OutErrCells 13#32))
        (fun _ _ _ _ => False)) ∧
    -- 6. `78`-fn `lkSfV4IndMod` certification + Stage-4 clamp bounds
    (lkSfV4IndMod.fns.length = 78 ∧
     lkSfV4IndMod.checkAcyclicTrie = true ∧
     lkSfV4IndClampMrd 0#64 = 128#64 ∧
     lkSfV4IndClampMrd 999#64 = 512#64 ∧
     lkSfV4IndClampFuel 0#64 = 256#64 ∧
     lkSfV4IndClampFuel 2000000000#64 = 1073741823#64) ∧
    -- 7. `MR 156` zero-hypothesis 2-type mutual semantic soundness & consistency coexistence
    (∃ ocC,
      WFStd3CastB (fun k => k ≤ 8) v4CombinedMut2Bud v4CombinedMut2Bud v4CombinedMut2Env ocC ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ∧
        DefEqSubtermOk boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ∧
        HasAllStdHooks boundedHierarchy8 v4CombinedMut2Env M ∧
        DefEqSemHasType boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ∧
        OneCtorProjSem boundedHierarchy8 v4CombinedMut2Bud v4CombinedMut2Env M ocC) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) v4CombinedMut2Bud v4CombinedMut2Env ocC 0
        (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (¬ ∃ t, HasTypeB (fun k => k ≤ 8) v4CombinedMut2Bud v4CombinedMut2Env 0 (fun _ => 0) [] t
        (.const stdFalseName []))) := by
  have hMod := lkSfV4IndMod_verified_gates_mem
  have hPos1 := wit_v4_pos_rejects_I1_in_I0
  have hPos2 := wit_v4_pos_rejects_I0_in_I1
  have hSem := nv_univV4Mutual2Ind_zero_hyp
  obtain ⟨ocC, hWfC, hModC, hConsC, hConsB, _⟩ := hSem.2.2.2.2
  refine ⟨⟨wit_v4_has_any_occ_const0, wit_v4_has_any_occ_const1, wit_v4_has_any_occ_const_miss⟩,
    ⟨wit_v4_valid_app_oob, wit_v4_valid_app_mut_I1, hPos1.1, hPos1.2.1, hPos1.2.2.1,
      hPos2.2.1, hPos2.2.2, wit_v4_pos_accepts_I1⟩,
    ⟨by simpa using wit_v4_destroy_exec 0#32, by simpa using wit_v4_destroy_exec 1#32⟩,
    ⟨wit_v4_core_oom, wit_v4_core_pipeline_exec 0#32, wit_v4_core_pipeline_exec 13#32⟩,
    ⟨wit_v4_add_big_exec, wit_v4_add_mut2_exec,
      wit_v4_top_dispatch_exec 3#64 1#64 (by decide) (Or.inl rfl),
      wit_v4_top_dispatch_exec 41#64 1#64 (by decide) (Or.inl rfl),
      wit_v4_top_dispatch_exec 3#64 2#64 (by decide) (Or.inr rfl),
      wit_v4_top_reject_nt3⟩,
    ⟨hMod.1, hMod.2.2.1, by decide, by decide, by decide, by decide⟩,
    ⟨ocC, hWfC, hModC, hConsC, hConsB⟩⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univV4Mutual2IndWp_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 witV4MemOf
#assert_std3 witV4DisjPair
#assert_std3 witV4MemDisj
#assert_std3 witV4U64
#assert_std3 witV4U32
#assert_std3 witV4OccCells
#assert_std3 witV4OccEnv
#assert_std3 witV4ValidAppCells
#assert_std3 witV4ValidAppEnv
#assert_std3 witV4PosCells
#assert_std3 witV4PosEnv
#assert_std3 witV4DestroyCellsOf
#assert_std3 witV4DestroyEnv
#assert_std3 witV4CoreEnv
#assert_std3 witV4CoreCells
#assert_std3 witV4TopEnv
#assert_std3 witV4OutErrCells
#assert_std3 nv_univV4Mutual2IndWp_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWpWitness

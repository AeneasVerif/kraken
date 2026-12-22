/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeBudget
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Stage-4 V3 Nested-Inductive `0`-Hypothesis Compiled C0 + `MR 141`/`MR 154` Witness

Arch-free (`0` ISA imports), `<= std3`, **`0`-hypothesis (`isForall = false`)** MetaM-verified
witness **`nv_univV3NestedIndWp_zero_hyp`** executing ALL `7` compiled C++0 `.body` functions of
`SimpleInductV3Nested.lean` (`MR 151`) under `XPost := False` in their respective closed concrete
callee environments (`witV3nGateEnv`, `witV3nClsEnv`, `witV3nDestroyEnv`, `witV3nTopEnv`) on
concrete disjoint-cell heaps (`witMemOf`), conjunctively packaged alongside `MR 154` (`8 MiB`
stack decoupling), `53`-fn `lkSfV3NestedIndMod` certification, and `MR 141`'s
`nv_univV3NestedInd_zero_hyp` (`MiniSyntax`/`MiniLkSyntax`/`v3CombinedSyntaxEnv` `WFStd3CastB` +
`EnvModel boundedHierarchy8` + `Sort 0..8` consistency):

1. Compiled `lk_v3n_is_type_param.body` (in `witV3nGateEnv true`): accepts
   `Sort (.succ (.param u))` (`1#32`) and rejects `Sort .zero` (`0#32`) with `m' = m`.
2. Compiled `lk_v3n_is_c1_bvar.body` (in `witV3nGateEnv true`): accepts `List.{u} #0` (`1#32`)
   and rejects `List.{u} #1` (`0#32`) with `m' = m`.
3. Compiled `lk_v3n_env_has_canon_list.body` & `lk_v3n_env_has_canon_array.body` (in
   `witV3nGateEnv`): accept canonical `List.{u}` / `Array.{u}` (`1#32`, `m' = m`) and reject
   spoofed unsafe `List`/`Array` or missing `List` (`0#32`, `m' = m`).
4. Compiled `lk_v3n_classify_field.body` (in `witV3nClsEnv`): executes ALL `6` classification
   outcomes (`0`=non-rec, `1`=direct-rec, `2`=`Array I`, `3`=`List I`, `4`=negative/non-positive
   rejected, `5`=OOM) while enforcing `lk_dec(0x30000, 0x90000)` on every path (`0` leaks).
5. Compiled `lk_v3n_destroy.body` (in stateful `witV3nDestroyEnv` via
   `lk_v3n_destroy_atomic_rollback_zero_leak`): starting from `witV3nDestroyCellsOf 11 []`
   (`leaked = 11 = 6 + 5`, `erased = []`), commit (`do_rollback = 0`) derives
   `m' = witMemOf (witV3nDestroyCellsOf 0 [])` (`leaked = 0`, `0` erases) and atomic LIFO rollback
   (`do_rollback = 1`) derives `m' = witMemOf (witV3nDestroyCellsOf 0 [0x40100#64, 0x40000#64])`
   (`leaked = 0`, exact `[0x40000#64, 0x40100#64].reverse` erase trace).
6. Compiled `lk_sf_v3n_add_inductive_budget.body` (in `witV3nTopEnv`): executes Phase-1 fast-path
   (`rc = 0`), `c0_mheap_malloc` OOM (`rc = 15`, `*out_err = 15`), full nested-fallback commit
   (`rc = 0`, clamped `mrd = 128`, `fuel = 65536`, clean-block marked, `destroy(0)`), and full
   nested-fallback atomic rollback (`rc = 13`, `destroy(1)`, `*out_err = 13`).
7. Conjunctively packaged `MR 154` `8 MiB` budget decoupling + `53`-fn `lkSfV3NestedIndMod`
   packaging + `MR 141` `nv_univV3NestedInd_zero_hyp` (`MiniSyntax`/`MiniLkSyntax`/
   `v3CombinedSyntaxEnv` `WFStd3CastB` + `Sort 0..8` consistency).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpWitness

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Core.Abstract Core.Spec Env.Spec Env.ProofsEnv
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open SimpleInductV3Nested UnivTcFullCicBase UnivTcBudgetStepSoundBase UnivTcStackFuelSoundBase
open UnivV3OpaqueBridgeBudget UnivV3OpaqueBridgeTop UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV3NestedIndSem UnivV3NestedIndWitness
open UnivV3NestedIndWpGates UnivV3NestedIndWpCanon UnivV3NestedIndWpTop
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.Riscv64"
  if !arch.isEmpty then
    throwError "UnivV3NestedIndWpWitness must be arch-free, found ISA imports: {arch}"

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
@[expose] def witMemOf (xs : List (BitVec 64 × List UInt8)) : Mem 64 :=
  xs.foldr (fun kv acc => (kv.2.At kv.1).union acc) ∅

/-- Computable pairwise non-overlap check for two address ranges in `[0, 2^64)`. -/
@[expose] def witDisjPair (a1 : BitVec 64) (n1 : Nat) (a2 : BitVec 64) (n2 : Nat) : Bool :=
  decide (a1.toNat + n1 ≤ a2.toNat ∧ a2.toNat + n2 < 2 ^ 64) ||
  decide (a2.toNat + n2 ≤ a1.toNat ∧ a1.toNat + n1 < 2 ^ 64)

/-- Computable disjointness predicate for a concrete `(address, bytes)` heap list. -/
@[expose] def witMemDisj : List (BitVec 64 × List UInt8) → Bool
  | [] => true
  | (a, bs) :: rest =>
    decide (a.toNat + bs.length < 2 ^ 64) &&
    rest.all (fun kv => witDisjPair a bs.length kv.1 kv.2.length) &&
    witMemDisj rest

/-- Helper constructing a `64`-bit scalar cell entry at `addr`. -/
@[expose] def witU64 (a v : BitVec 64) : BitVec 64 × List UInt8 := (a, scalarToBytes i64 v)

/-- Helper constructing a `32`-bit scalar cell entry at `addr`. -/
@[expose] def witU32 (a : BitVec 64) (v : BitVec 32) : BitVec 64 × List UInt8 :=
  (a, scalarToBytes i32 v)

/-- Helper constructing an `8`-bit scalar cell entry at `addr`. -/
@[expose] def witU8 (a : BitVec 64) (v : BitVec 8) : BitVec 64 × List UInt8 :=
  (a, scalarToBytes i8 v)

/-- Helper constructing an `8`-byte `LeanObjHdr` cell entry at `addr`. -/
@[expose] def witHdr (a : BitVec 64) (tag numObjs scSz : Nat) : BitVec 64 × List UInt8 :=
  (a, LeanObjHdr.bytesRep.toBytes (lkMkCtorHdr tag numObjs scSz))

end
private theorem witDisjPair_inter {a1 a2 : BitVec 64} {bs1 bs2 : List UInt8}
    (h : witDisjPair a1 bs1.length a2 bs2.length = true) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  unfold witDisjPair at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · obtain ⟨hl, hh⟩ := of_decide_eq_true h1; exact at_disj_of_lt hl hh
  · obtain ⟨hl, hh⟩ := of_decide_eq_true h2; exact inter_comm_empty (at_disj_of_lt hl hh)
private theorem witMemDisj_head_inter {a : BitVec 64} {bs : List UInt8}
    {rest : List (BitVec 64 × List UInt8)}
    (hall : rest.all (fun kv => witDisjPair a bs.length kv.1 kv.2.length) = true) :
    (bs.At a).inter (witMemOf rest) = ∅ := by
  induction rest with
  | nil =>
    apply Std.ExtHashMap.ext_getElem?; intro k
    simp [witMemOf]
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact inter_union_right_empty (witDisjPair_inter hall.1) (ih hall.2)
private theorem witMemOf_sep_update {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) :
    ∃ F : Mem 64 → Prop,
      (Eq ((xs[j]).2.At (xs[j]).1) ⋆ F) (witMemOf xs) ∧
      ∀ bs' : List UInt8, bs'.length = (xs[j]).2.length →
        witMemDisj (xs.set j ((xs[j]).1, bs')) = true ∧
        ∀ m', (Eq (bs'.At (xs[j]).1) ⋆ F) m' → m' = witMemOf (xs.set j ((xs[j]).1, bs')) := by
  induction xs generalizing j with
  | nil => cases hj
  | cons kv rest ih =>
    rcases kv with ⟨a, bs⟩
    simp only [witMemDisj, Bool.and_eq_true] at hd
    rcases hd with ⟨⟨hhi, hall⟩, hrest⟩
    cases j with
    | zero =>
      refine ⟨Eq (witMemOf rest),
        sep_union_of_inter_empty (witMemDisj_head_inter hall) rfl rfl, fun bs' hlen => ?_⟩
      refine ⟨?_, fun m' hm' => ?_⟩
      · simp only [List.set_cons_zero, witMemDisj, Bool.and_eq_true, hlen]
        exact ⟨⟨hhi, hall⟩, hrest⟩
      · obtain ⟨m1, m2, rfl, _, rfl, rfl⟩ := sep_iff.mp hm'
        rfl
    | succ j' =>
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      obtain ⟨F, hF, hUpd⟩ := ih hrest j' hj'
      have hHeadD : (bs.At a).inter (witMemOf rest) = ∅ :=
        witMemDisj_head_inter hall
      have hSep : (Eq (bs.At a) ⋆ (Eq ((rest[j']).2.At (rest[j']).1) ⋆ F))
          (witMemOf ((a, bs) :: rest)) :=
        sep_union_of_inter_empty hHeadD rfl hF
      refine ⟨Eq (bs.At a) ⋆ F, by fperm hSep, fun bs' hlen => ?_⟩
      obtain ⟨hDisj', hEq'⟩ := hUpd bs' hlen
      have hall' : (rest.set j' ((rest[j']).1, bs')).all
          (fun kv => witDisjPair a bs.length kv.1 kv.2.length) = true := by
        rw [List.all_eq_true] at hall ⊢
        intro kv hmem
        rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, rfl⟩
        have hkR : k < rest.length := by simpa [List.length_set] using hk
        by_cases hkj : k = j'
        · subst hkj
          rw [List.getElem_set_self]
          simpa [hlen] using hall (rest[k]'hkR) (List.getElem_mem hkR)
        · rw [List.getElem_set_ne (Ne.symm hkj)]
          exact hall (rest[k]'hkR) (List.getElem_mem hkR)
      refine ⟨?_, fun m' hm' => ?_⟩
      · simp only [List.set_cons_succ, witMemDisj, Bool.and_eq_true]
        exact ⟨⟨hhi, hall'⟩, hDisj'⟩
      · have hm'' : (Eq (bs.At a) ⋆ (Eq (bs'.At (rest[j']).1) ⋆ F)) m' := by fperm hm'
        obtain ⟨m1, m2, rfl, _, rfl, hm2⟩ := sep_iff.mp hm''
        have h2 := hEq' m2 hm2
        subst h2; rfl
private theorem witMemOf_cell64 {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) {a v : BitVec 64}
    (hEntry : xs[j] = witU64 a v) :
    ∃ F, (cell64 a v ⋆ F) (witMemOf xs) := by
  obtain ⟨F, hF, _⟩ := witMemOf_sep_update hd j hj
  rw [hEntry] at hF; exact ⟨F, hF⟩
private theorem witMemOf_cell32 {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) {a : BitVec 64} {v : BitVec 32}
    (hEntry : xs[j] = witU32 a v) :
    ∃ F, (cell (t := i32) a v ⋆ F) (witMemOf xs) := by
  obtain ⟨F, hF, _⟩ := witMemOf_sep_update hd j hj
  rw [hEntry] at hF; exact ⟨F, hF⟩
private theorem witMemOf_cell8 {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) {a : BitVec 64} {v : BitVec 8}
    (hEntry : xs[j] = witU8 a v) :
    ∃ F, (cell (t := i8) a v ⋆ F) (witMemOf xs) := by
  obtain ⟨F, hF, _⟩ := witMemOf_sep_update hd j hj
  rw [hEntry] at hF; exact ⟨F, hF⟩
private theorem witMemOf_hdr {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) {a : BitVec 64}
    {tag numObjs scSz : Nat} (hEntry : xs[j] = witHdr a tag numObjs scSz) :
    ∃ F, (LeanObjHdr.bytesRep.atPtr a (lkMkCtorHdr tag numObjs scSz) ⋆ F) (witMemOf xs) := by
  obtain ⟨F, hF, _⟩ := witMemOf_sep_update hd j hj
  rw [hEntry] at hF; exact ⟨F, hF⟩
private theorem witMemOf_wr64 {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) {a v0 v1 : BitVec 64}
    (hEntry : xs[j] = witU64 a v0) {K : Mem 64 → Prop}
    (hK : witMemDisj (xs.set j (witU64 a v1)) = true → K (witMemOf (xs.set j (witU64 a v1)))) :
    v2Wr64 a v1 K (witMemOf xs) := by
  obtain ⟨F, hF, hUpd⟩ := witMemOf_sep_update hd j hj
  have hLen : (scalarToBytes i64 v1).length = (xs[j]).2.length := by
    rw [hEntry]; simp [witU64, scalarToBytes]
  obtain ⟨hD', hEq'⟩ := hUpd (scalarToBytes i64 v1) hLen
  have hSetEq : xs.set j ((xs[j]).1, scalarToBytes i64 v1) = xs.set j (witU64 a v1) := by
    rw [hEntry]; rfl
  rw [hSetEq] at hD'
  refine ⟨v0, F, by rw [hEntry] at hF; exact hF, fun m' hm' => ?_⟩
  have hmEq : m' = witMemOf (xs.set j (witU64 a v1)) := by
    rw [← hSetEq]; exact hEq' m' (by rw [hEntry]; exact hm')
  exact hmEq ▸ hK hD'
private theorem witMemOf_wr32 {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) {a : BitVec 64} {v0 v1 : BitVec 32}
    (hEntry : xs[j] = witU32 a v0) {K : Mem 64 → Prop}
    (hK : witMemDisj (xs.set j (witU32 a v1)) = true → K (witMemOf (xs.set j (witU32 a v1)))) :
    v2Wr32 a v1 K (witMemOf xs) := by
  obtain ⟨F, hF, hUpd⟩ := witMemOf_sep_update hd j hj
  have hLen : (scalarToBytes i32 v1).length = (xs[j]).2.length := by
    rw [hEntry]; simp [witU32, scalarToBytes]
  obtain ⟨hD', hEq'⟩ := hUpd (scalarToBytes i32 v1) hLen
  have hSetEq : xs.set j ((xs[j]).1, scalarToBytes i32 v1) = xs.set j (witU32 a v1) := by
    rw [hEntry]; rfl
  rw [hSetEq] at hD'
  refine ⟨v0, F, by rw [hEntry] at hF; exact hF, fun m' hm' => ?_⟩
  have hmEq : m' = witMemOf (xs.set j (witU32 a v1)) := by
    rw [← hSetEq]; exact hEq' m' (by rw [hEntry]; exact hm')
  exact hmEq ▸ hK hD'

public section

/-! ## 2. Concrete Envs & Heaps for Compiled V3-Nested Gates, `classify`, `destroy`, Entry -/

/-- Concrete closed environment for compiled `lk_v3n_is_type_param`, `lk_v3n_is_c1_bvar`,
`lk_v3n_env_has_canon_list`, and `lk_v3n_env_has_canon_array`:
`listOk = true` binds canonical `List` (`0x11000`), `List.nil` (`0x12000`), `List.cons`
(`0x13000`), plus `Array` (`0x14000`) & `Array.mk` (`0x15000`). -/
@[expose] def witV3nGateEnv (listOk : Bool) : Env := fun f as bs xs m Q X =>
  if h1 : f = "lk_is_scalar" ∧ as = [i64] ∧ bs = [i32] then
    lkIsScalarSpec (cast (by rw [h1.2.1]) xs) m (fun r => Q (cast (by rw [h1.2.2]) r)) X
  else if h2 : f = "lk_obj_tag" ∧ as = [i64] ∧ bs = [i32] then
    lkObjTagSpec (cast (by rw [h2.2.1]) xs) m (fun r => Q (cast (by rw [h2.2.2]) r)) X
  else if h3 : f = "lk_ctor_get" ∧ as = [i64, i32] ∧ bs = [i64] then
    lkCtorGetSpec (cast (by rw [h3.2.1]) xs) m (fun r => Q (cast (by rw [h3.2.2]) r)) X
  else if h4 : f = "lk_ctor_get_uint8" ∧ as = [i64, i32] ∧ bs = [i32] then
    lkCtorGetU8Spec (cast (by rw [h4.2.1]) xs) m (fun r => Q (cast (by rw [h4.2.2]) r)) X
  else if h5 : f = "lk_sc_lvl_is_param" ∧ as = [i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64] := cast (by rw [h5.2.1]) xs
    Q (cast (by rw [h5.2.2])
      (if a.2.1 = 0x10200#64 ∧ a.2.2.1 = 0x10900#64 then 1#32 else 0#32, ())) m
  else if h6 : f = "lk_sc_expr_is_bvar" ∧ as = [i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64] := cast (by rw [h6.2.1]) xs
    Q (cast (by rw [h6.2.2]) (if a.1 = 0x10500#64 ∧ a.2.1 = 0#64 then 1#32 else 0#32, ())) m
  else if h7 : f = "lk_sc_expr_is_const1_lvl" ∧ as = [i64, i64, i64, i64, i32, i64] ∧
      bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64, i32, i64] := cast (by rw [h7.2.1]) xs
    let ok := a.2.1 = 0x10600#64 ∧ a.2.2.1 = 5#64 ∧ a.2.2.2.1 = 0x000000007473694C#64 ∧
      a.2.2.2.2.1 = 1#32 ∧ a.2.2.2.2.2.1 = 0x10900#64
    Q (cast (by rw [h7.2.2]) (if ok then 1#32 else 0#32, ())) m
  else if h8 : f = "lk_sc_name_is_str1" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64] := cast (by rw [h8.2.1]) xs
    let ok :=
      (a.1 = 0x10910#64 ∧ a.2.1 = 5#64 ∧ a.2.2.1 = 0x000000007473694C#64 ∧ a.2.2.2.1 = 0#64) ∨
      (a.1 = 0x10940#64 ∧ a.2.1 = 6#64 ∧ a.2.2.1 = 0x0000007961727241#64 ∧ a.2.2.2.1 = 0#64)
    Q (cast (by rw [h8.2.2]) (if ok then 1#32 else 0#32, ())) m
  else if h9 : f = "lk_sc_name_is_str2" ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64, i64, i64] := cast (by rw [h9.2.1]) xs
    let ok :=
      (a.1 = 0x10920#64 ∧ a.2.1 = 5#64 ∧ a.2.2.1 = 0x000000007473694C#64 ∧ a.2.2.2.1 = 0#64 ∧
        a.2.2.2.2.1 = 4#64 ∧ a.2.2.2.2.2.1 = 0x00000000006C696E#64) ∨
      (a.1 = 0x10930#64 ∧ a.2.1 = 5#64 ∧ a.2.2.1 = 0x000000007473694C#64 ∧ a.2.2.2.1 = 0#64 ∧
        a.2.2.2.2.1 = 5#64 ∧ a.2.2.2.2.2.1 = 0x00000000736E6F63#64) ∨
      (a.1 = 0x10950#64 ∧ a.2.1 = 6#64 ∧ a.2.2.1 = 0x0000007961727241#64 ∧ a.2.2.2.1 = 0#64 ∧
        a.2.2.2.2.1 = 3#64 ∧ a.2.2.2.2.2.1 = 0x0000000000006B6D#64)
    Q (cast (by rw [h9.2.2]) (if ok then 1#32 else 0#32, ())) m
  else if h10 : f = "lk_sc_env_find_local" ∧ as = [i64, i64, i64] ∧ bs = [i64] then
    let a : Tup Val [i64, i64, i64] := cast (by rw [h10.2.1]) xs
    let res : BitVec 64 :=
      if a.2.2.1 = 0x10910#64 then 0x11000#64
      else if a.2.2.1 = 0x10920#64 then 0x12000#64
      else if a.2.2.1 = 0x10930#64 then 0x13000#64
      else if a.2.2.1 = 0x10940#64 then 0x14000#64
      else if a.2.2.1 = 0x10950#64 then 0x15000#64
      else 0#64
    Q (cast (by rw [h10.2.2]) (res, ())) m
  else if h11 : f = "lk_v3n_is_type_param" ∧ as = [i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64] := cast (by rw [h11.2.1]) xs
    Q (cast (by rw [h11.2.2])
      (if a.2.1 = 0x10000#64 ∧ a.2.2.1 = 0x10900#64 then 1#32 else 0#32, ())) m
  else if h12 : f = "lk_v3n_is_c1_bvar" ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64, i64, i64] := cast (by rw [h12.2.1]) xs
    let ok :=
      (a.2.1 = 0x10400#64 ∧ a.2.2.1 = 5#64 ∧ a.2.2.2.1 = 0x000000007473694C#64 ∧
        a.2.2.2.2.1 = 0x10900#64 ∧ a.2.2.2.2.2.1 = 0#64) ∨
      (a.2.1 = 0x10440#64 ∧ a.2.2.1 = 5#64 ∧ a.2.2.2.1 = 0x000000007473694C#64 ∧
        a.2.2.2.2.1 = 0x10900#64 ∧ a.2.2.2.2.2.1 = 1#64) ∨
      (a.2.1 = 0x10480#64 ∧ a.2.2.1 = 5#64 ∧ a.2.2.2.1 = 0x000000007473694C#64 ∧
        a.2.2.2.2.1 = 0x10900#64 ∧ a.2.2.2.2.2.1 = 2#64) ∨
      (a.2.1 = 0x104C0#64 ∧ a.2.2.1 = 6#64 ∧ a.2.2.2.1 = 0x0000007961727241#64 ∧
        a.2.2.2.2.1 = 0x10900#64 ∧ a.2.2.2.2.2.1 = 1#64)
    Q (cast (by rw [h12.2.2]) (if ok then 1#32 else 0#32, ())) m
  else if h13 : f = "lk_v3n_env_has_canon_list" ∧ as = [i64, i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h13.2.2]) (if listOk then 1#32 else 0#32, ())) m
  else False

/-- Concrete cell list for `lk_v3n_is_type_param` (`Sort (.succ (.param u))` at `0x10000`,
`Sort .zero` at `0x10040`) and `lk_v3n_is_c1_bvar` (`List.{u} #0` at `0x10400`). -/
@[expose] def witV3nSmallCells : List (BitVec 64 × List UInt8) :=
  [ witHdr 0x10000#64 3 1 8, witU64 0x10008#64 0x10100#64
  , witHdr 0x10040#64 3 1 8, witU64 0x10048#64 1#64
  , witHdr 0x10100#64 1 1 8, witU64 0x10108#64 0x10200#64
  , witHdr 0x10400#64 5 2 8, witU64 0x10408#64 0x10600#64, witU64 0x10410#64 0x10500#64 ]

/-- Concrete cell list for `lk_v3n_env_has_canon_list` (parameterized by `isUnsafe` byte `isu`:
`0#8` = canonical `List.{u}` + `List.nil` + `List.cons`; `1#8` = spoofed unsafe `List`). -/
@[expose] def witV3nCanonListCells (isu : BitVec 8) : List (BitVec 64 × List UInt8) :=
  [ -- List ConstInfo (`0x11000`, tag=5) & InductiveVal (`0x11100`, isUnsafe at `+57`)
    witHdr 0x11000#64 5 1 0, witU64 0x11008#64 0x11100#64
  , witU64 0x11108#64 0x11200#64, witU64 0x11110#64 3#64, witU64 0x11118#64 1#64
  , witU64 0x11120#64 0x11300#64, witU64 0x11128#64 0x11340#64, witU64 0x11130#64 1#64
  , witU8 0x11139#64 isu
  -- List ConstantVal (`0x11200`), all (`0x11300`), ctors (`0x11340`..`0x11380`), lps/ty
  , witU64 0x11210#64 0x113C0#64, witU64 0x11218#64 0x11400#64
  , witU64 0x11308#64 0x10910#64, witU64 0x11310#64 1#64
  , witU64 0x11348#64 0x10920#64, witU64 0x11350#64 0x11380#64
  , witU64 0x11388#64 0x10930#64, witU64 0x11390#64 1#64
  , witU64 0x113C8#64 0x10900#64, witU64 0x113D0#64 1#64
  , witHdr 0x11400#64 7 3 9, witU64 0x11410#64 0x10000#64, witU64 0x11418#64 0x10000#64
  -- List.nil ConstInfo (`0x12000`, tag=6) & CtorVal (`0x12100`, isUnsafe at `+48`)
  , witHdr 0x12000#64 6 1 0, witU64 0x12008#64 0x12100#64
  , witU64 0x12108#64 0x12200#64, witU64 0x12118#64 1#64, witU64 0x12120#64 3#64
  , witU64 0x12128#64 1#64, witU8 0x12130#64 0#8
  , witU64 0x12210#64 0x113C0#64, witU64 0x12218#64 0x12400#64
  , witHdr 0x12400#64 7 3 9, witU64 0x12410#64 0x10000#64, witU64 0x12418#64 0x10400#64
  -- List.cons ConstInfo (`0x13000`, tag=6) & CtorVal (`0x13100`, isUnsafe at `+48`)
  , witHdr 0x13000#64 6 1 0, witU64 0x13008#64 0x13100#64
  , witU64 0x13108#64 0x13200#64, witU64 0x13118#64 3#64, witU64 0x13120#64 3#64
  , witU64 0x13128#64 5#64, witU8 0x13130#64 0#8
  , witU64 0x13210#64 0x113C0#64, witU64 0x13218#64 0x13400#64
  , witHdr 0x13400#64 7 3 9, witU64 0x13410#64 0x10000#64, witU64 0x13418#64 0x13440#64
  , witHdr 0x13440#64 7 3 9, witU64 0x13450#64 0x10500#64, witU64 0x13458#64 0x13480#64
  , witHdr 0x13480#64 7 3 9, witU64 0x13490#64 0x10440#64, witU64 0x13498#64 0x10480#64 ]

/-- Concrete cell list for `lk_v3n_env_has_canon_array` (parameterized by `Array` `isUnsafe` byte
`isu`: `0#8` = canonical `Array.{u}` + `Array.mk`; `1#8` = spoofed unsafe `Array`). -/
@[expose] def witV3nCanonArrayCells (isu : BitVec 8) : List (BitVec 64 × List UInt8) :=
  [ -- Array ConstInfo (`0x14000`, tag=5) & InductiveVal (`0x14100`, isUnsafe at `+57`)
    witHdr 0x14000#64 5 1 0, witU64 0x14008#64 0x14100#64
  , witU64 0x14108#64 0x14200#64, witU64 0x14110#64 3#64, witU64 0x14118#64 1#64
  , witU64 0x14120#64 0x14300#64, witU64 0x14128#64 0x14340#64, witU64 0x14130#64 1#64
  , witU8 0x14139#64 isu
  , witU64 0x14210#64 0x14380#64, witU64 0x14218#64 0x14400#64
  , witU64 0x14308#64 0x10940#64, witU64 0x14310#64 1#64
  , witU64 0x14348#64 0x10950#64, witU64 0x14350#64 1#64
  , witU64 0x14388#64 0x10900#64, witU64 0x14390#64 1#64
  , witHdr 0x14400#64 7 3 9, witU64 0x14410#64 0x10000#64, witU64 0x14418#64 0x10000#64
  -- Array.mk ConstInfo (`0x15000`, tag=6) & CtorVal (`0x15100`, isUnsafe at `+48`)
  , witHdr 0x15000#64 6 1 0, witU64 0x15008#64 0x15100#64
  , witU64 0x15108#64 0x15200#64, witU64 0x15118#64 1#64, witU64 0x15120#64 3#64
  , witU64 0x15128#64 3#64, witU8 0x15130#64 0#8
  , witU64 0x15210#64 0x14380#64, witU64 0x15218#64 0x15400#64
  , witHdr 0x15400#64 7 3 9, witU64 0x15410#64 0x10000#64, witU64 0x15418#64 0x15440#64
  , witHdr 0x15440#64 7 3 9, witU64 0x15450#64 0x10400#64, witU64 0x15458#64 0x104C0#64 ]

/-- Concrete closed environment for compiled `lk_v3n_classify_field`: every `whnf` returns
`0x90000#64`, and `lk_dec` enforces exact `(0x30000#64, 0x90000#64)` release (`0` leaks). -/
@[expose] def witV3nClsEnv (ho ea el prc isr : BitVec 32) : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_v2_ind_tc_whnf" ∧ as = [i64, i64] ∧ bs = [i64] then
    Q (cast (by rw [h1.2.2]) (0x90000#64, ())) m
  else if h2 : f = "lk_v2_ind_has_occ" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h2.2.2]) (ho, ())) m
  else if h3 : f = "lk_expr_eqv" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64] := cast (by rw [h3.2.1]) xs
    Q (cast (by rw [h3.2.2]) (if a.2.2.2.1 = 0x81000#64 then ea else el, ())) m
  else if h4 : f = "lk_v2_ind_check_positivity" ∧ as = [i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h4.2.2]) (prc, ())) m
  else if h5 : f = "lk_v2_ind_is_rec_arg" ∧ as = [i64, i64] ∧ bs = [i32] then
    Q (cast (by rw [h5.2.2]) (isr, ())) m
  else if h6 : f = "lk_dec" ∧ as = [i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64] := cast (by rw [h6.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 = 0x90000#64 ∧ Q (cast (by rw [h6.2.2]) (0#32, ())) m
  else False

/-- Concrete `LkNestedIndSt` cells for `lk_v3n_classify_field` at `nst = 0x20000#64`. -/
@[expose] def witV3nClsCells : List (BitVec 64 × List UInt8) :=
  [ witU64 0x20000#64 0x30000#64, witU64 0x20008#64 0x30100#64
  , witU64 0x20040#64 0x80000#64, witU32 0x200A4#64 0#32
  , witU64 (0x20000#64 + 5016#64) 0x81000#64, witU64 (0x20000#64 + 5024#64) 0x82000#64 ]

/-- Concrete `18` extension handle values drained by `lk_v3n_destroy` (`6` non-null + `12` null). -/
@[expose] def witV3nExtVals : List (BitVec 64) :=
  [ 0x50000#64, 0x50010#64, 0#64, 0#64, 0#64, 0#64
  , 0x50020#64, 0#64, 0x50030#64, 0#64, 0#64, 0#64
  , 0#64, 0#64, 0#64, 0#64, 0x50040#64, 0x50050#64 ]

/-- Concrete `LkNestedIndSt` cells at `nst = 0x20000#64` (`n_added = 2`,
`added = [0x40000#64, 0x40100#64]`, `18` extension slots = `witV3nExtVals`) plus `4` stateful
resource-accounting cells at `0x38000#64..0x38018#64` storing
`(leaked, erased.length, erased[0], erased[1])`. -/
@[expose] def witV3nDestroyCellsOf (leaked : Nat) (erased : List (BitVec 64)) :
    List (BitVec 64 × List UInt8) :=
  [ witU64 0x20000#64 0x30000#64, witU64 0x20008#64 0x30100#64
  , witU64 0x20010#64 0x30200#64, witU64 (0x20000#64 + 256#64) 2#64
  , witU64 (0x20000#64 + 1040#64) 0x40000#64, witU64 (0x20000#64 + 1048#64) 0x40100#64 ] ++
  (v3nExtHandleOffsets.zip witV3nExtVals).map (fun kv => witU64 (0x20000#64 + kv.1) kv.2) ++
  [ witU64 0x38000#64 (BitVec.ofNat 64 leaked)
  , witU64 0x38008#64 (BitVec.ofNat 64 erased.length)
  , witU64 0x38010#64 (erased.getD 0 0#64)
  , witU64 0x38018#64 (erased.getD 1 0#64) ]

/-- Stateful concrete closed environment for compiled `lk_v3n_destroy`:
- `lk_env_erase(0x30000, 0x30100, 0x30200, nm)` appends `nm` into the concrete erase log at
  `0x38008#64..0x38018#64` (`erased ↦ erased ++ [nm]`, `erased.length < 2`);
- `lk_dec(0x30000, p)` (`p ≠ 0#64`) decrements the concrete live-allocation counter at `0x38000#64`
  (`leaked + 1 ↦ leaked`);
- `lk_v2_ind_destroy(0x20000, 0#32)` drains the remaining `5` base allocations at `0x38000#64`
  (`5 ↦ 0`). -/
@[expose] def witV3nDestroyEnv : Env := fun f as bs xs m Q _ =>
  if h1 : f = "lk_env_erase" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64, i64, i64] := cast (by rw [h1.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 = 0x30100#64 ∧ a.2.2.1 = 0x30200#64 ∧
      ∃ (leaked : Nat) (erased : List (BitVec 64)),
        erased.length < 2 ∧ m = witMemOf (witV3nDestroyCellsOf leaked erased) ∧
        Q (cast (by rw [h1.2.2]) (1#32, ()))
          (witMemOf (witV3nDestroyCellsOf leaked (erased ++ [a.2.2.2.1])))
  else if h2 : f = "lk_dec" ∧ as = [i64, i64] ∧ bs = [i32] then
    let a : Tup Val [i64, i64] := cast (by rw [h2.2.1]) xs
    a.1 = 0x30000#64 ∧ a.2.1 ≠ 0#64 ∧
      ∃ (leaked : Nat) (erased : List (BitVec 64)),
        m = witMemOf (witV3nDestroyCellsOf (leaked + 1) erased) ∧
        Q (cast (by rw [h2.2.2]) (0#32, ())) (witMemOf (witV3nDestroyCellsOf leaked erased))
  else if h3 : f = "lk_v2_ind_destroy" ∧ as = [i64, i32] ∧ bs = [] then
    let a : Tup Val [i64, i32] := cast (by rw [h3.2.1]) xs
    a.1 = 0x20000#64 ∧ a.2.1 = 0#32 ∧
      ∃ (erased : List (BitVec 64)),
        m = witMemOf (witV3nDestroyCellsOf 5 erased) ∧
        Q (cast (by rw [h3.2.2]) ()) (witMemOf (witV3nDestroyCellsOf 0 erased))
  else False

/-- Concrete closed environment for compiled `lk_sf_v3n_add_inductive_budget`:
- `rc0` controls Phase-1 `lk_sf_v3_add_inductive_budget` (`0#32` fast-path vs `13#32` fallback)
- `malPtr` controls `c0_mheap_malloc(rt, 5672#64)` (`0#64` OOM vs `0x20000#64` live `LkNestedIndSt`)
- `ctorRc` controls `lk_v3n_check_ctors` (`0#32` commit vs `13#32` atomic rollback)
- `lk_v3n_destroy` enforces exact `do_rollback = (if ctorRc = 0#32 then 0#32 else 1#32)`! -/
@[expose] def witV3nTopEnv (rc0 : BitVec 32) (malPtr : BitVec 64) (ctorRc : BitVec 32) : Env :=
  fun f as bs xs m Q _ =>
    if h1 : f = "lk_sf_v3_add_inductive_budget" ∧
        as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      Q (cast (by rw [h1.2.2]) (rc0, ())) m
    else if h2 : f = "lk_is_scalar" ∧ as = [i64] ∧ bs = [i32] then
      lkIsScalarSpec (cast (by rw [h2.2.1]) xs) m (fun r => Q (cast (by rw [h2.2.2]) r))
        (fun _ _ _ _ => False)
    else if h3 : f = "lk_decl_kind" ∧ as = [i64] ∧ bs = [i32] then
      Q (cast (by rw [h3.2.2]) (6#32, ())) m
    else if h4 : f = "lk_decl_is_unsafe_induct" ∧ as = [i64] ∧ bs = [i32] then
      Q (cast (by rw [h4.2.2]) (0#32, ())) m
    else if h5 : f = "lk_decl_induct_lparams" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h5.2.2]) (1#64, ())) m
    else if h6 : f = "lk_decl_induct_nparams" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h6.2.2]) (1#64, ())) m
    else if h7 : f = "lk_decl_induct_types" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h7.2.2]) (0x60000#64, ())) m
    else if h8 : f = "lk_ctor_get" ∧ as = [i64, i32] ∧ bs = [i64] then
      let a : Tup Val [i64, i32] := cast (by rw [h8.2.1]) xs
      Q (cast (by rw [h8.2.2]) (if a.2.1 = 1#32 then 1#64 else 0x60100#64, ())) m
    else if h9 : f = "lk_v2_ind_check_dup_lparams" ∧ as = [i64, i64] ∧ bs = [i32] then
      Q (cast (by rw [h9.2.2]) (0#32, ())) m
    else if h10 : f = "lk_indtype_ctors" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h10.2.2]) (0x60200#64, ())) m
    else if h11 : f = "lk_list_len" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h11.2.2]) (4#64, ())) m
    else if h12 : f = "c0_mheap_malloc" ∧ as = [i64, i64] ∧ bs = [i64] then
      let a : Tup Val [i64, i64] := cast (by rw [h12.2.1]) xs
      a.2.1 = 5672#64 ∧ Q (cast (by rw [h12.2.2]) (malPtr, ())) m
    else if h13 : f = "lk_indtype_name" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h13.2.2]) (0x60300#64, ())) m
    else if h14 : f = "lk_indtype_type" ∧ as = [i64] ∧ bs = [i64] then
      Q (cast (by rw [h14.2.2]) (0x60400#64, ())) m
    else if h15 : f = "lk_lctx_init" ∧ as = [i64, i64] ∧ bs = [] then
      Q (cast (by rw [h15.2.2]) ()) m
    else if h16 : f = "lk_ngen_init_kernel_fresh" ∧ as = [i64, i64] ∧ bs = [i32] then
      Q (cast (by rw [h16.2.2]) (1#32, ())) m
    else if h17 : (f = "lk_v2_ind_check_type" ∨ f = "lk_v2_ind_check_flags_and_elim" ∨
        f = "lk_v3n_init_containers" ∨ f = "lk_v3n_declare_ind_ctors" ∨
        f = "lk_v3n_declare_and_check_recs") ∧ as = [i64] ∧ bs = [i32] then
      Q (cast (by rw [h17.2.2]) (0#32, ())) m
    else if h18 : f = "lk_v3n_check_ctors" ∧ as = [i64] ∧ bs = [i32] then
      Q (cast (by rw [h18.2.2]) (ctorRc, ())) m
    else if h19 : f = "lk_env_update_clean_induct_block" ∧
        as = [i64, i64, i64, i64, i64] ∧ bs = [i32] then
      ctorRc = 0#32 ∧ Q (cast (by rw [h19.2.2]) (0#32, ())) m
    else if h20 : f = "lk_v3n_destroy" ∧ as = [i64, i32] ∧ bs = [] then
      let a : Tup Val [i64, i32] := cast (by rw [h20.2.1]) xs
      a.1 = 0x20000#64 ∧ a.2.1 = (if ctorRc = 0#32 then 0#32 else 1#32) ∧
        Q (cast (by rw [h20.2.2]) ()) m
    else False

/-- Concrete cells for `lk_sf_v3n_add_inductive_budget` (`tc_ctx = 0x10000#64` with `mrd = 0#64`,
`fuel = 262144#64`, `out_err = 0x18000#64`, and all `61` `LkNestedIndSt` slots at `0x20000#64`). -/
@[expose] def witV3nTopCells : List (BitVec 64 × List UInt8) :=
  [ witU64 0x10000#64 0x35000#64, witU64 0x10008#64 0#64
  , witU64 0x10010#64 0#64, witU64 0x10018#64 262144#64
  , witU32 0x18000#64 99#32
  , witU64 0x20000#64 0#64, witU64 (0x20000#64 + 8#64) 0#64, witU64 (0x20000#64 + 16#64) 0#64
  , witU64 (0x20000#64 + 24#64) 0#64, witU64 (0x20000#64 + 32#64) 0#64
  , witU64 (0x20000#64 + 40#64) 0#64, witU64 (0x20000#64 + 48#64) 0#64
  , witU64 (0x20000#64 + 56#64) 0#64, witU64 (0x20000#64 + 64#64) 0#64
  , witU64 (0x20000#64 + 72#64) 0#64, witU64 (0x20000#64 + 80#64) 0#64
  , witU64 (0x20000#64 + 88#64) 0#64, witU64 (0x20000#64 + 96#64) 0#64
  , witU64 (0x20000#64 + 104#64) 0#64, witU64 (0x20000#64 + 112#64) 0#64
  , witU64 (0x20000#64 + 120#64) 0#64, witU64 (0x20000#64 + 128#64) 0#64
  , witU32 (0x20000#64 + 136#64) 0#32, witU32 (0x20000#64 + 140#64) 0#32
  , witU32 (0x20000#64 + 144#64) 0#32, witU32 (0x20000#64 + 148#64) 0#32
  , witU32 (0x20000#64 + 152#64) 0#32, witU32 (0x20000#64 + 156#64) 0#32
  , witU32 (0x20000#64 + 160#64) 0#32, witU32 (0x20000#64 + 164#64) 0#32
  , witU64 (0x20000#64 + 208#64) 0#64, witU64 (0x20000#64 + 216#64) 0#64
  , witU64 (0x20000#64 + 224#64) 0#64, witU64 (0x20000#64 + 232#64) 0#64
  , witU64 (0x20000#64 + 240#64) 0#64, witU64 (0x20000#64 + 248#64) 0#64
  , witU64 (0x20000#64 + 256#64) 0#64, witU64 (0x20000#64 + 264#64) 0#64
  , witU64 (0x20000#64 + 4912#64) 0#64, witU64 (0x20000#64 + 4920#64) 0#64
  , witU64 (0x20000#64 + 4928#64) 0#64, witU64 (0x20000#64 + 4936#64) 0#64
  , witU32 (0x20000#64 + 4944#64) 0#32, witU32 (0x20000#64 + 4948#64) 0#32
  , witU64 (0x20000#64 + 4952#64) 0#64, witU64 (0x20000#64 + 4960#64) 0#64
  , witU64 (0x20000#64 + 4968#64) 0#64, witU64 (0x20000#64 + 4976#64) 0#64
  , witU64 (0x20000#64 + 4984#64) 0#64, witU64 (0x20000#64 + 4992#64) 0#64
  , witU64 (0x20000#64 + 5000#64) 0#64, witU64 (0x20000#64 + 5008#64) 0#64
  , witU64 (0x20000#64 + 5016#64) 0#64, witU64 (0x20000#64 + 5024#64) 0#64
  , witU64 (0x20000#64 + 5032#64) 0#64, witU64 (0x20000#64 + 5040#64) 0#64
  , witU64 (0x20000#64 + 5048#64) 0#64, witU64 (0x20000#64 + 5056#64) 0#64
  , witU64 (0x20000#64 + 5064#64) 0#64, witU64 (0x20000#64 + 5072#64) 0#64
  , witU64 (0x20000#64 + 5080#64) 0#64, witU64 (0x20000#64 + 5088#64) 0#64
  , witU64 (0x20000#64 + 5096#64) 0#64, witU64 (0x20000#64 + 5648#64) 0#64
  , witU64 (0x20000#64 + 5656#64) 0#64, witU32 (0x20000#64 + 5664#64) 0#32
  , witU32 (0x20000#64 + 5668#64) 0#32 ]

end

/-! ## 3. Private Concrete Execution Proofs for All `7` Compiled C++0 Functions -/
private theorem wit_is_scalar_step {listOk : Bool} {p : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hk : wp (witV3nGateEnv listOk) Q X
      (k (if isTaggedScalar p = true then 1#32 else 0#32, ())) m) :
    wp (witV3nGateEnv listOk) Q X
      (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (.var p, ()) k) m := by
  apply wp_call_of_spec
  dsimp only [witV3nGateEnv, vals, Arg.val]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact hk
private theorem wit_obj_tag_step {listOk : Bool} {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) {p : BitVec 64}
    {tag numObjs scSz : Nat} (hE : xs[j] = witHdr p tag numObjs scSz)
    (hns : isTaggedScalar p = false) {Q : Post [i32]} {X : XPost}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hk : wp (witV3nGateEnv listOk) Q X (k ((BitVec.ofNat 8 tag).setWidth 32, ())) (witMemOf xs)) :
    wp (witV3nGateEnv listOk) Q X
      (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (.var p, ()) k) (witMemOf xs) := by
  apply wp_call_of_spec
  dsimp only [witV3nGateEnv, vals, Arg.val]
  rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
  dsimp only [cast_eq, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
  obtain ⟨F, hF⟩ := witMemOf_hdr hd j hj hE
  exact ⟨lkMkCtorHdr tag numObjs scSz, F, hF, by simpa [lkMkCtorHdr] using hk⟩
private theorem wit_ctor_get_step {listOk : Bool} {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) {p a v : BitVec 64}
    {idx : BitVec 32} (hAddr : p + 8#64 + (idx.setWidth 64 <<< 3) = a)
    (hE : xs[j] = witU64 a v) {Q : Post [i32]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hk : wp (witV3nGateEnv listOk) Q X (k (v, ())) (witMemOf xs)) :
    wp (witV3nGateEnv listOk) Q X
      (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (.var p, .imm idx, ()) k)
      (witMemOf xs) := by
  apply wp_call_of_spec
  dsimp only [witV3nGateEnv, vals, Arg.val]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
  dsimp only [cast_eq, lkCtorGetSpec]
  obtain ⟨F, hF⟩ := witMemOf_cell64 hd j hj hE
  exact ⟨v, F, hAddr ▸ hF, hk⟩
private theorem wit_ctor_u8_step {listOk : Bool} {xs : List (BitVec 64 × List UInt8)}
    (hd : witMemDisj xs = true) (j : Nat) (hj : j < xs.length) {p a : BitVec 64}
    {off : BitVec 32} {v : BitVec 8} (hAddr : p + 8#64 + off.setWidth 64 = a)
    (hE : xs[j] = witU8 a v) {Q : Post [i32]} {X : XPost}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hk : wp (witV3nGateEnv listOk) Q X (k (v.setWidth 32, ())) (witMemOf xs)) :
    wp (witV3nGateEnv listOk) Q X
      (.call (as := [i64, i32]) (bs := [i32]) "lk_ctor_get_uint8" (.var p, .imm off, ()) k)
      (witMemOf xs) := by
  apply wp_call_of_spec
  dsimp only [witV3nGateEnv, vals, Arg.val]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    dite_eq_left ⟨rfl, rfl, rfl⟩]
  dsimp only [cast_eq, lkCtorGetU8Spec]
  obtain ⟨F, hF⟩ := witMemOf_cell8 hd j hj hE
  exact ⟨v, F, hAddr ▸ hF, hk⟩

local macro "witGateCall" : tactic =>
  `(tactic| (
    apply wp_call_of_spec
    dsimp only [witV3nGateEnv, vals, Arg.val]
    repeat (rw [dite_eq_right (by decide)])
    rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
    dsimp only [cast_eq]))
private theorem wit_v3n_is_type_param_accept :
    Func.wp (witV3nGateEnv true) lk_v3n_is_type_param.body
      (0x1000#64, 0x10000#64, 0x10900#64, ()) (witMemOf witV3nSmallCells)
      (fun r m' => r = (1#32, ()) ∧ m' = witMemOf witV3nSmallCells) (fun _ _ _ _ => False) := by
  have hd : witMemDisj witV3nSmallCells = true := by decide
  dsimp [lk_v3n_is_type_param]; unfold Func.wp lk_v3n_is_type_param_body; c0_hsteps
  refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
  refine wit_obj_tag_step hd 0 (by decide) rfl (by decide) ?_; c0_hsteps
  refine wit_ctor_get_step hd 1 (by decide) (by decide) rfl ?_; c0_hsteps
  refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
  refine wit_obj_tag_step hd 4 (by decide) rfl (by decide) ?_; c0_hsteps
  refine wit_ctor_get_step hd 5 (by decide) (by decide) rfl ?_; c0_hsteps
  witGateCall; rw [ite_eq_left ⟨rfl, rfl⟩]; c0_hsteps; exact ⟨rfl, rfl⟩
private theorem wit_v3n_is_type_param_reject :
    Func.wp (witV3nGateEnv true) lk_v3n_is_type_param.body
      (0x1000#64, 0x10040#64, 0x10900#64, ()) (witMemOf witV3nSmallCells)
      (fun r m' => r = (0#32, ()) ∧ m' = witMemOf witV3nSmallCells) (fun _ _ _ _ => False) := by
  have hd : witMemDisj witV3nSmallCells = true := by decide
  dsimp [lk_v3n_is_type_param]; unfold Func.wp lk_v3n_is_type_param_body; c0_hsteps
  refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
  refine wit_obj_tag_step hd 2 (by decide) rfl (by decide) ?_; c0_hsteps
  refine wit_ctor_get_step hd 3 (by decide) (by decide) rfl ?_; c0_hsteps
  refine wit_is_scalar_step ?_; rw [ite_eq_left (by decide)]; c0_hsteps; exact ⟨rfl, rfl⟩
private theorem wit_v3n_is_c1_bvar_exec (bv : BitVec 64) (rc : BitVec 32)
    (hrc : (if bv = 0#64 then 1#32 else 0#32) = rc) :
    Func.wp (witV3nGateEnv true) lk_v3n_is_c1_bvar.body
      (0x1000#64, 0x10400#64, 5#64, 0x000000007473694C#64, 0x10900#64, bv, ())
      (witMemOf witV3nSmallCells)
      (fun r m' => r = (rc, ()) ∧ m' = witMemOf witV3nSmallCells) (fun _ _ _ _ => False) := by
  have hd : witMemDisj witV3nSmallCells = true := by decide
  dsimp [lk_v3n_is_c1_bvar]; unfold Func.wp lk_v3n_is_c1_bvar_body; dsimp only; c0_hsteps
  refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
  refine wit_obj_tag_step hd 6 (by decide) rfl (by decide) ?_; c0_hsteps
  refine wit_ctor_get_step hd 8 (by decide) (by decide) rfl ?_; c0_hsteps
  witGateCall
  by_cases h0 : bv = 0#64
  · subst h0; rw [ite_eq_left ⟨rfl, rfl⟩]; rw [ite_eq_left rfl] at hrc; subst hrc
    c0_hsteps; refine wit_ctor_get_step hd 7 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩]; c0_hsteps; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (fun h => h0 h.2)]; rw [ite_eq_right h0] at hrc; subst hrc
    c0_hsteps; exact ⟨rfl, rfl⟩
private theorem wit_v3n_canon_list_exec (isu : BitVec 8)
    (hIsu : isu = 0#8 ∨ isu = 1#8) :
    Func.wp (witV3nGateEnv true) lk_v3n_env_has_canon_list.body
      (0x1000#64, 0x2000#64, 0x10910#64, ()) (witMemOf (witV3nCanonListCells isu))
      (fun r m' => r = (if isu = 0#8 then 1#32 else 0#32, ()) ∧
        m' = witMemOf (witV3nCanonListCells isu))
      (fun _ _ _ _ => False) := by
  rcases hIsu with rfl | rfl
  · have hd : witMemDisj (witV3nCanonListCells 0#8) = true := by decide
    dsimp [lk_v3n_env_has_canon_list]; unfold Func.wp lk_v3n_env_has_canon_list_body; c0_hsteps
    witGateCall; rw [ite_eq_left rfl]; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_obj_tag_step hd 0 (by decide) rfl (by decide) ?_; c0_hsteps
    refine wit_ctor_get_step hd 1 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_u8_step hd 8 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 3 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 4 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 7 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 5 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_get_step hd 12 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 11 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left (Or.inl ⟨rfl, rfl, rfl, rfl⟩)]; c0_hsteps
    refine wit_ctor_get_step hd 6 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_get_step hd 13 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 14 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_get_step hd 16 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 15 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)]; c0_hsteps
    witGateCall; rw [ite_eq_left (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))]
    c0_hsteps
    refine wit_ctor_get_step hd 2 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_get_step hd 9 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_get_step hd 18 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 17 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 10 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_obj_tag_step hd 19 (by decide) rfl (by decide) ?_; c0_hsteps
    refine wit_ctor_get_step hd 20 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left ⟨rfl, rfl⟩]; c0_hsteps
    refine wit_ctor_get_step hd 21 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left ⟨rfl, rfl⟩]; c0_hsteps
    -- List.nil
    witGateCall; rw [ite_eq_right (by decide), ite_eq_left rfl]; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_obj_tag_step hd 22 (by decide) rfl (by decide) ?_; c0_hsteps
    refine wit_ctor_get_step hd 23 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_u8_step hd 28 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 25 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 26 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 27 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 24 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 29 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_get_step hd 18 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 17 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 30 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_obj_tag_step hd 31 (by decide) rfl (by decide) ?_; c0_hsteps
    refine wit_ctor_get_step hd 32 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left ⟨rfl, rfl⟩]; c0_hsteps
    refine wit_ctor_get_step hd 33 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)]; c0_hsteps
    -- List.cons
    witGateCall; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_obj_tag_step hd 34 (by decide) rfl (by decide) ?_; c0_hsteps
    refine wit_ctor_get_step hd 35 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_u8_step hd 40 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 37 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 38 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 39 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 36 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 41 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_get_step hd 18 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 17 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_ctor_get_step hd 42 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_obj_tag_step hd 43 (by decide) rfl (by decide) ?_; c0_hsteps
    refine wit_ctor_get_step hd 44 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left ⟨rfl, rfl⟩]; c0_hsteps
    refine wit_ctor_get_step hd 45 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_obj_tag_step hd 46 (by decide) rfl (by decide) ?_; c0_hsteps
    refine wit_ctor_get_step hd 47 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left ⟨rfl, rfl⟩]; c0_hsteps
    refine wit_ctor_get_step hd 48 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_obj_tag_step hd 49 (by decide) rfl (by decide) ?_; c0_hsteps
    refine wit_ctor_get_step hd 50 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall; rw [ite_eq_left (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))]; c0_hsteps
    refine wit_ctor_get_step hd 51 (by decide) (by decide) rfl ?_; c0_hsteps
    witGateCall
    rw [ite_eq_left (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))]
    c0_hsteps; exact ⟨rfl, rfl⟩
  · have hd : witMemDisj (witV3nCanonListCells 1#8) = true := by decide
    dsimp [lk_v3n_env_has_canon_list]; unfold Func.wp lk_v3n_env_has_canon_list_body; c0_hsteps
    witGateCall; rw [ite_eq_left rfl]; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_obj_tag_step hd 0 (by decide) rfl (by decide) ?_; c0_hsteps
    refine wit_ctor_get_step hd 1 (by decide) (by decide) rfl ?_; c0_hsteps
    refine wit_is_scalar_step ?_; rw [ite_eq_right (by decide)]; c0_hsteps
    refine wit_ctor_u8_step hd 8 (by decide) (by decide) rfl ?_; c0_hsteps; simp
private theorem wit_v3n_canon_array_exec (listOk : Bool) (isu : BitVec 8)
    (hIsu : isu = 0#8 ∨ isu = 1#8) :
    Func.wp (witV3nGateEnv listOk) lk_v3n_env_has_canon_array.body
      (0x1000#64, 0x2000#64, 0x10940#64, 0x10910#64, ()) (witMemOf (witV3nCanonArrayCells isu))
      (fun r m' => r = (if listOk && decide (isu = 0#8) then 1#32 else 0#32, ()) ∧
        m' = witMemOf (witV3nCanonArrayCells isu))
      (fun _ _ _ _ => False) := by
  dsimp [lk_v3n_env_has_canon_array]; unfold Func.wp lk_v3n_env_has_canon_array_body; c0_hsteps
  witGateCall
  cases listOk with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true)]; c0_hsteps; exact ⟨rfl, rfl⟩
  | true =>
    rw [ite_eq_left rfl]; c0_hsteps
    rcases hIsu with rfl | rfl
    · have hd : witMemDisj (witV3nCanonArrayCells 0#8) = true := by decide
      rw [show (if (true && decide ((0#8 : BitVec 8) = 0#8)) = true then 1#32 else 0#32) =
        1#32 by decide]
      witGateCall
      rw [ite_eq_right (by decide : (0x10940#64 : BitVec 64) ≠ 0x10910#64),
        ite_eq_right (by decide : (0x10940#64 : BitVec 64) ≠ 0x10920#64),
        ite_eq_right (by decide : (0x10940#64 : BitVec 64) ≠ 0x10930#64),
        ite_eq_left (rfl : (0x10940#64 : BitVec 64) = 0x10940#64)]
      c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14000#64 ≠ true)]; c0_hsteps
      refine wit_obj_tag_step hd 0 (by decide) rfl (by decide) ?_; c0_hsteps
      refine wit_ctor_get_step hd 1 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14100#64 ≠ true)]; c0_hsteps
      refine wit_ctor_u8_step hd 8 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 3 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 4 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 7 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 5 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14300#64 ≠ true)]; c0_hsteps
      refine wit_ctor_get_step hd 12 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 11 (by decide) (by decide) rfl ?_; c0_hsteps
      witGateCall; rw [ite_eq_left (Or.inr ⟨rfl, rfl, rfl, rfl⟩)]; c0_hsteps
      refine wit_ctor_get_step hd 6 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14340#64 ≠ true)]; c0_hsteps
      refine wit_ctor_get_step hd 14 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 13 (by decide) (by decide) rfl ?_; c0_hsteps
      witGateCall; rw [ite_eq_left (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))]
      c0_hsteps
      refine wit_ctor_get_step hd 2 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14200#64 ≠ true)]; c0_hsteps
      refine wit_ctor_get_step hd 9 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14380#64 ≠ true)]; c0_hsteps
      refine wit_ctor_get_step hd 16 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 15 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 10 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14400#64 ≠ true)]; c0_hsteps
      refine wit_obj_tag_step hd 17 (by decide) rfl (by decide) ?_; c0_hsteps
      refine wit_ctor_get_step hd 18 (by decide) (by decide) rfl ?_; c0_hsteps
      witGateCall; rw [ite_eq_left ⟨rfl, rfl⟩]; c0_hsteps
      refine wit_ctor_get_step hd 19 (by decide) (by decide) rfl ?_; c0_hsteps
      witGateCall; rw [ite_eq_left ⟨rfl, rfl⟩]; c0_hsteps
      -- Array.mk
      witGateCall
      rw [ite_eq_right (by decide : (0x10950#64 : BitVec 64) ≠ 0x10910#64),
        ite_eq_right (by decide : (0x10950#64 : BitVec 64) ≠ 0x10920#64),
        ite_eq_right (by decide : (0x10950#64 : BitVec 64) ≠ 0x10930#64),
        ite_eq_right (by decide : (0x10950#64 : BitVec 64) ≠ 0x10940#64),
        ite_eq_left (rfl : (0x10950#64 : BitVec 64) = 0x10950#64)]
      c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x15000#64 ≠ true)]; c0_hsteps
      refine wit_obj_tag_step hd 20 (by decide) rfl (by decide) ?_; c0_hsteps
      refine wit_ctor_get_step hd 21 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x15100#64 ≠ true)]; c0_hsteps
      refine wit_ctor_u8_step hd 26 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 23 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 24 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 25 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 22 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 27 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14380#64 ≠ true)]; c0_hsteps
      refine wit_ctor_get_step hd 16 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 15 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_ctor_get_step hd 28 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x15400#64 ≠ true)]; c0_hsteps
      refine wit_obj_tag_step hd 29 (by decide) rfl (by decide) ?_; c0_hsteps
      refine wit_ctor_get_step hd 30 (by decide) (by decide) rfl ?_; c0_hsteps
      witGateCall; rw [ite_eq_left ⟨rfl, rfl⟩]; c0_hsteps
      refine wit_ctor_get_step hd 31 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x15440#64 ≠ true)]; c0_hsteps
      refine wit_obj_tag_step hd 32 (by decide) rfl (by decide) ?_; c0_hsteps
      refine wit_ctor_get_step hd 33 (by decide) (by decide) rfl ?_; c0_hsteps
      witGateCall; rw [ite_eq_left (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)]; c0_hsteps
      refine wit_ctor_get_step hd 34 (by decide) (by decide) rfl ?_; c0_hsteps
      witGateCall; rw [ite_eq_left (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))]
      c0_hsteps; simp
    · have hd : witMemDisj (witV3nCanonArrayCells 1#8) = true := by decide
      witGateCall
      rw [ite_eq_right (by decide : (0x10940#64 : BitVec 64) ≠ 0x10910#64),
        ite_eq_right (by decide : (0x10940#64 : BitVec 64) ≠ 0x10920#64),
        ite_eq_right (by decide : (0x10940#64 : BitVec 64) ≠ 0x10930#64),
        ite_eq_left (rfl : (0x10940#64 : BitVec 64) = 0x10940#64)]
      c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14000#64 ≠ true)]; c0_hsteps
      refine wit_obj_tag_step hd 0 (by decide) rfl (by decide) ?_; c0_hsteps
      refine wit_ctor_get_step hd 1 (by decide) (by decide) rfl ?_; c0_hsteps
      refine wit_is_scalar_step ?_
      rw [ite_eq_right (by decide : isTaggedScalar 0x14100#64 ≠ true)]; c0_hsteps
      refine wit_ctor_u8_step hd 8 (by decide) (by decide) rfl ?_; c0_hsteps; simp
private theorem wit_v3n_classify_exec (ho ea el prc isr want : BitVec 32)
    (hWant : (if ho = 2#32 then 5#32
      else if ho = 0#32 then 0#32
      else if ea = 2#32 then 5#32
      else if ea ≠ 0#32 then 2#32
      else if el = 2#32 then 5#32
      else if el ≠ 0#32 then 3#32
      else if prc = 15#32 then 5#32
      else if prc ≠ 0#32 then 4#32
      else if isr ≠ 0#32 then 1#32 else 4#32) = want) :
    Func.wp (witV3nClsEnv ho ea el prc isr) lk_v3n_classify_field.body
      (0x20000#64, 0x88000#64, ()) (witMemOf witV3nClsCells)
      (fun r m' => r = (want, ()) ∧ m' = witMemOf witV3nClsCells) (fun _ _ _ _ => False) := by
  have hd : witMemDisj witV3nClsCells = true := by decide
  have hDec : ∀ K, K (witMemOf witV3nClsCells) →
      v2Call (witV3nClsEnv ho ea el prc isr) "lk_dec" [i64, i64] [i32]
        (0x30000#64, 0x90000#64, ()) (fun _ => K) (witMemOf witV3nClsCells) := fun K hK =>
    v2Call_intro (by
      dsimp only [witV3nClsEnv]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨rfl, rfl, hK⟩)
  refine lk_v3n_classify_field_wp (v2EnvSub_refl _) _ _
    (fun r m' => r = (want, ()) ∧ m' = witMemOf witV3nClsCells) _ ?_
  dsimp only [lkV3nClassifyFieldSpec]
  obtain ⟨F0, hF0⟩ := witMemOf_cell64 hd 0 (by decide) rfl
  refine ⟨0x30000#64, F0, hF0, v2Call_intro ?_⟩
  dsimp only [witV3nClsEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; dsimp only [cast_eq]
  rw [ite_eq_right (by decide)]
  obtain ⟨F1, hF1⟩ := witMemOf_cell64 hd 1 (by decide) rfl
  obtain ⟨F2, hF2⟩ := witMemOf_cell64 hd 2 (by decide) rfl
  refine ⟨0x30100#64, F1, hF1, 0x80000#64, F2, hF2, v2Call_intro ?_⟩
  dsimp only [witV3nClsEnv]
  rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]; dsimp only [cast_eq]
  by_cases hho2 : ho = 2#32
  · rw [ite_eq_left hho2] at hWant ⊢; subst hWant; exact hDec _ ⟨rfl, rfl⟩
  rw [ite_eq_right hho2] at hWant ⊢
  by_cases hho0 : ho = 0#32
  · rw [ite_eq_left hho0] at hWant ⊢; subst hWant; exact hDec _ ⟨rfl, rfl⟩
  rw [ite_eq_right hho0] at hWant ⊢
  obtain ⟨F4, hF4⟩ := witMemOf_cell64 hd 4 (by decide) rfl
  refine ⟨0x30100#64, F1, hF1, 0x81000#64, F4, hF4, v2Call_intro ?_⟩
  dsimp only [witV3nClsEnv]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
  simp only [cast_eq, ↓reduceIte]
  by_cases hea2 : ea = 2#32
  · rw [ite_eq_left hea2] at hWant ⊢; subst hWant; exact hDec _ ⟨rfl, rfl⟩
  rw [ite_eq_right hea2] at hWant ⊢
  by_cases hea0 : ea ≠ 0#32
  · rw [ite_eq_left hea0] at hWant ⊢; subst hWant; exact hDec _ ⟨rfl, rfl⟩
  rw [ite_eq_right hea0] at hWant ⊢
  obtain ⟨F5, hF5⟩ := witMemOf_cell64 hd 5 (by decide) rfl
  refine ⟨0x30100#64, F1, hF1, 0x82000#64, F5, hF5, v2Call_intro ?_⟩
  dsimp only [witV3nClsEnv]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
  simp only [cast_eq, show (0x82000#64 : BitVec 64) ≠ 0x81000#64 by decide, ↓reduceIte]
  by_cases hel2 : el = 2#32
  · rw [ite_eq_left hel2] at hWant ⊢; subst hWant; exact hDec _ ⟨rfl, rfl⟩
  rw [ite_eq_right hel2] at hWant ⊢
  by_cases hel0 : el ≠ 0#32
  · rw [ite_eq_left hel0] at hWant ⊢; subst hWant; exact hDec _ ⟨rfl, rfl⟩
  rw [ite_eq_right hel0] at hWant ⊢
  refine v2Call_intro ?_
  dsimp only [witV3nClsEnv]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    dite_eq_left ⟨rfl, rfl, rfl⟩]; dsimp only [cast_eq]
  refine hDec _ ?_
  by_cases hp15 : prc = 15#32
  · rw [ite_eq_left hp15] at hWant ⊢; subst hWant; exact ⟨rfl, rfl⟩
  rw [ite_eq_right hp15] at hWant ⊢
  by_cases hp0 : prc ≠ 0#32
  · rw [ite_eq_left hp0] at hWant ⊢; subst hWant; exact ⟨rfl, rfl⟩
  rw [ite_eq_right hp0] at hWant ⊢
  refine v2Call_intro ?_
  dsimp only [witV3nClsEnv]
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]; dsimp only [cast_eq]
  obtain ⟨F3, hF3⟩ := witMemOf_cell32 hd 3 (by decide) rfl
  refine ⟨0#32, F3, hF3, ?_⟩
  dsimp only; rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
  subst hWant; exact ⟨rfl, rfl⟩
private theorem witV3nDestroyCellsOf_disj (leaked : Nat) (erased : List (BitVec 64)) :
    witMemDisj (witV3nDestroyCellsOf leaked erased) = true := by
  have hLen : ∀ v : BitVec 64, (scalarToBytes i64 v).length = 8 := fun v => by
    simp [scalarToBytes]; rfl
  simp only [witV3nDestroyCellsOf, v3nExtHandleOffsets, witV3nExtVals, List.zip, List.zipWith,
    List.map, List.cons_append, List.nil_append, witU64, witMemDisj, List.all_cons, List.all_nil,
    hLen]
  decide
private theorem wit_v3n_destroy_exec (doRb : BitVec 32) :
    Func.wp witV3nDestroyEnv lk_v3n_destroy.body (0x20000#64, doRb, ())
      (witMemOf (witV3nDestroyCellsOf 11 []))
      (fun _ m' => m' = witMemOf (witV3nDestroyCellsOf 0
        (if doRb ≠ 0#32 then [0x40100#64, 0x40000#64] else [])))
      (fun _ _ _ _ => False) := by
  have hLen28 : ∀ l e, (witV3nDestroyCellsOf l e).length = 28 := fun l e => by
    simp [witV3nDestroyCellsOf, v3nExtHandleOffsets, witV3nExtVals]
  have hInvEq :
      (if doRb ≠ 0#32 then [0x40000#64, 0x40100#64].reverse else []) =
      (if doRb ≠ 0#32 then [0x40100#64, 0x40000#64] else []) := by
    by_cases h : doRb ≠ 0#32 <;> simp [h]
  rw [← hInvEq]
  refine lk_v3n_destroy_atomic_rollback_zero_leak (v2EnvSub_refl _)
    (added := [0x40000#64, 0x40100#64]) (extVals := witV3nExtVals) (baseLive := 5)
    (Inv := fun leaked erased m' => m' = witMemOf (witV3nDestroyCellsOf leaked erased))
    (by decide) rfl
    (fun l e _ hm => by
      subst hm
      exact witMemOf_cell64 (witV3nDestroyCellsOf_disj l e) 0 (by rw [hLen28]; decide) rfl)
    (fun l e _ hm => by
      subst hm
      exact witMemOf_cell64 (witV3nDestroyCellsOf_disj l e) 1 (by rw [hLen28]; decide) rfl)
    (fun l e _ hm => by
      subst hm
      exact witMemOf_cell64 (witV3nDestroyCellsOf_disj l e) 2 (by rw [hLen28]; decide) rfl)
    (fun l e _ hm => by
      subst hm
      exact witMemOf_cell64 (witV3nDestroyCellsOf_disj l e) 3 (by rw [hLen28]; decide) rfl)
    (fun l e _ hm j hj => by
      subst hm
      match j, hj with
      | 0, _ =>
        exact witMemOf_cell64 (witV3nDestroyCellsOf_disj l e) 4 (by rw [hLen28]; decide) rfl
      | 1, _ =>
        exact witMemOf_cell64 (witV3nDestroyCellsOf_disj l e) 5 (by rw [hLen28]; decide) rfl)
    (fun l e _ hm j hj => by
      subst hm
      have hidx : 6 + j < (witV3nDestroyCellsOf l e).length := by rw [hLen28]; omega
      have hEq : (witV3nDestroyCellsOf l e)[6 + j]'hidx =
          witU64 (0x20000#64 + v3nExtHandleOffsets[j]'(by change j < 18; exact hj))
            (witV3nExtVals[j]'(by change j < 18; exact hj)) := by
        match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
        | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => rfl
        | _ + 18, h => omega
      exact witMemOf_cell64 (witV3nDestroyCellsOf_disj l e) (6 + j) hidx hEq)
    (fun l e nm _ k hlt hm hk => v2Call_intro (by
      dsimp only [witV3nDestroyEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨rfl, rfl, rfl, l, e, hlt, hm, hk _ rfl⟩))
    (fun l e p _ k hp hm hk => v2Call_intro (by
      dsimp only [witV3nDestroyEnv]
      rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨rfl, hp, l, e, hm, hk _ rfl⟩))
    (fun e _ k hm hk => v2Call_intro (by
      dsimp only [witV3nDestroyEnv]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨rfl, rfl, e, hm, hk _ rfl⟩))
    rfl

private theorem wit_v3n_top_fast_ok :
    Func.wp (witV3nTopEnv 0#32 0x20000#64 0#32) lk_sf_v3n_add_inductive_budget.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
      (witMemOf witV3nTopCells)
      (fun r m' => r = (0#32, ()) ∧ m' = witMemOf witV3nTopCells) (fun _ _ _ _ => False) := by
  refine lk_sf_v3n_add_inductive_budget_wp (v2EnvSub_refl _) _ _ _ _ ?_
  dsimp only [lkSfV3nAddInductiveBudgetSpec]
  refine v2Call_intro ?_
  dsimp only [witV3nTopEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; dsimp only [cast_eq]
  rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩

local macro "witTopDispatch" : tactic =>
  `(tactic| (
    dsimp only [witV3nTopEnv]
    repeat (rw [dite_eq_right (by decide)])
    rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
    try dsimp only [cast_eq]))

private theorem wit_v3n_top_precheck (malPtr : BitVec 64) (ctorRc : BitVec 32) {Q : Post [i32]}
    (hAfterMalloc :
      (if malPtr = 0#64 then v2AdRetErr 0x18000#64 15#32 Q (witMemOf witV3nTopCells)
       else v3nAdInitFields (witV3nTopEnv 13#32 malPtr ctorRc) malPtr
         0x10000#64 0x30000#64 0x30100#64 0x30200#64 1#64 (1#64 >>> 1) 0x60100#64
         0x60200#64 4#64 0x18000#64 Q (witMemOf witV3nTopCells))) :
    Func.wp (witV3nTopEnv 13#32 malPtr ctorRc) lk_sf_v3n_add_inductive_budget.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
      (witMemOf witV3nTopCells) Q (fun _ _ _ _ => False) := by
  have hd : witMemDisj witV3nTopCells = true := by decide
  refine lk_sf_v3n_add_inductive_budget_wp (v2EnvSub_refl _) _ _ _ _ ?_
  dsimp only [lkSfV3nAddInductiveBudgetSpec]
  refine v2Call_intro ?_; witTopDispatch
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch; dsimp only [lkIsScalarSpec]
  rw [ite_eq_right (by decide : isTaggedScalar 0x50000#64 ≠ true), ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch; rw [ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch; rw [ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch
  refine v2Call_intro ?_; witTopDispatch
  refine v2Call_intro ?_; witTopDispatch
  refine v2Call_intro ?_; witTopDispatch; dsimp only [lkIsScalarSpec]
  rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true), ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch; dsimp only [lkIsScalarSpec]
  rw [ite_eq_right (by decide : isTaggedScalar 0x60000#64 ≠ true), ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch; rw [ite_eq_left rfl]
  refine v2Call_intro ?_; witTopDispatch; dsimp only [lkIsScalarSpec]
  rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true), ite_eq_right (by decide),
    ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch; rw [ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch; rw [ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch
  refine v2Call_intro ?_; witTopDispatch; rw [ite_eq_right (by decide)]
  obtain ⟨F0, hF0⟩ := witMemOf_cell64 hd 0 (by decide) rfl
  refine ⟨0x35000#64, F0, hF0, ?_⟩; dsimp only; rw [ite_eq_right (by decide)]
  refine v2Call_intro ?_; witTopDispatch; exact ⟨rfl, hAfterMalloc⟩

private theorem wit_v3n_top_oom :
    Func.wp (witV3nTopEnv 13#32 0#64 0#32) lk_sf_v3n_add_inductive_budget.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
      (witMemOf witV3nTopCells)
      (fun r m' => r = (15#32, ()) ∧ ∃ F, (cell (t := i32) 0x18000#64 15#32 ⋆ F) m')
      (fun _ _ _ _ => False) := by
  have hd : witMemDisj witV3nTopCells = true := by decide
  refine wit_v3n_top_precheck 0#64 0#32 ?_
  rw [ite_eq_left rfl]; dsimp only [v2AdRetErr]; rw [ite_eq_left (by decide)]
  obtain ⟨Fe, hFe⟩ := witMemOf_cell32 hd 4 (by decide) rfl
  exact ⟨99#32, Fe, hFe, fun m' hm' => ⟨rfl, Fe, hm'⟩⟩

private theorem wit_v3n_top_pipeline_exec (ctorRc : BitVec 32) :
    Func.wp (witV3nTopEnv 13#32 0x20000#64 ctorRc) lk_sf_v3n_add_inductive_budget.body
      (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
      (witMemOf witV3nTopCells)
      (fun r m' => r = (ctorRc, ()) ∧
        (∃ F, (cell (t := i32) 0x18000#64 ctorRc ⋆ F) m') ∧
        (∃ F, (cell64 (0x20000#64 + 4928#64) 128#64 ⋆ F) m') ∧
        (∃ F, (cell64 (0x20000#64 + 4936#64) 65536#64 ⋆ F) m'))
      (fun _ _ _ _ => False) := by
  have hd : witMemDisj witV3nTopCells = true := by decide
  refine wit_v3n_top_precheck 0x20000#64 ctorRc
    (Q := fun r m' => r = (ctorRc, ()) ∧
      (∃ F, (cell (t := i32) 0x18000#64 ctorRc ⋆ F) m') ∧
      (∃ F, (cell64 (0x20000#64 + 4928#64) 128#64 ⋆ F) m') ∧
      (∃ F, (cell64 (0x20000#64 + 4936#64) 65536#64 ⋆ F) m')) ?_
  rw [ite_eq_right (by decide)]; dsimp only [v3nAdInitFields]
  refine witMemOf_wr64 hd 5 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 6 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 7 (by decide) rfl fun hd => ?_
  obtain ⟨Fp0, hFp0⟩ := witMemOf_cell64 hd 0 (by decide) rfl
  refine ⟨0x35000#64, Fp0, hFp0, witMemOf_wr64 hd 8 (by decide) rfl fun hd => ?_⟩
  obtain ⟨Fh0, hFh0⟩ := witMemOf_cell64 hd 1 (by decide) rfl
  refine ⟨0#64, Fh0, hFh0, witMemOf_wr64 hd 9 (by decide) rfl fun hd => ?_⟩
  refine witMemOf_wr64 hd 10 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 11 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 12 (by decide) rfl fun hd => ?_
  refine v2Call_intro ?_; witTopDispatch
  refine witMemOf_wr64 hd 13 (by decide) rfl fun hd => v2Call_intro ?_; witTopDispatch
  refine witMemOf_wr64 hd 14 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 15 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 16 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 17 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 18 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 19 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 20 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 21 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 22 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 23 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 24 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 25 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 26 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 27 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 28 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 29 (by decide) rfl fun hd => ?_
  dsimp only [v3nAdInitBudget]
  refine witMemOf_wr64 hd 30 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 31 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 32 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 33 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 34 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 35 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 36 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 37 (by decide) rfl fun hd => ?_
  obtain ⟨Fmrd, hFmrd⟩ := witMemOf_cell64 hd 2 (by decide) rfl
  refine ⟨0#64, Fmrd, hFmrd, ?_⟩
  obtain ⟨Ffl, hFfl⟩ := witMemOf_cell64 hd 3 (by decide) rfl
  refine ⟨262144#64, Ffl, hFfl, ?_⟩
  obtain ⟨Fp2, hFp2⟩ := witMemOf_cell64 hd 0 (by decide) rfl
  refine ⟨0x35000#64, Fp2, hFp2, ?_⟩
  refine witMemOf_wr64 hd 38 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 39 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 40 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 41 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 42 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 43 (by decide) rfl fun hd => ?_
  dsimp only [v3nAdInitExt]
  refine witMemOf_wr64 hd 44 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 45 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 46 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 47 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 48 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 49 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 50 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 51 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 52 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 53 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 54 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 55 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 56 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 57 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 58 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 59 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 60 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 61 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 62 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 63 (by decide) rfl fun hd => ?_
  refine witMemOf_wr64 hd 64 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 65 (by decide) rfl fun hd => ?_
  refine witMemOf_wr32 hd 66 (by decide) rfl fun hd => ?_
  have hStage0 : ∀ {fn : String} {xs : List (BitVec 64 × List UInt8)}
      {K : BitVec 32 → Mem 64 → Prop},
      (fn = "lk_v2_ind_check_type" ∨ fn = "lk_v2_ind_check_flags_and_elim" ∨
       fn = "lk_v3n_init_containers" ∨ fn = "lk_v3n_declare_ind_ctors" ∨
       fn = "lk_v3n_declare_and_check_recs") →
      K 0#32 (witMemOf xs) →
      v2Call1 (witV3nTopEnv 13#32 0x20000#64 ctorRc) fn [i64] i32 (0x20000#64, ()) K
        (witMemOf xs) := by
    intro fn xs K hfn hK
    refine v2Call_intro ?_
    dsimp only [witV3nTopEnv]
    have hBad : ∀ s, (s = "lk_is_scalar" ∨ s = "lk_decl_kind" ∨ s = "lk_decl_is_unsafe_induct") →
        fn ≠ s := by
      intro s hs hEq; subst hEq
      rcases hs with rfl | rfl | rfl <;> rcases hfn with h | h | h | h | h <;> cases h
    rw [dite_eq_right (by rintro ⟨_, h, _⟩; cases h),
      dite_eq_right (by rintro ⟨h, _, _⟩; exact hBad _ (Or.inl rfl) h),
      dite_eq_right (by rintro ⟨h, _, _⟩; exact hBad _ (Or.inr (Or.inl rfl)) h),
      dite_eq_right (by rintro ⟨h, _, _⟩; exact hBad _ (Or.inr (Or.inr rfl)) h),
      dite_eq_right (by rintro ⟨_, _, h⟩; cases h),
      dite_eq_right (by rintro ⟨_, _, h⟩; cases h),
      dite_eq_right (by rintro ⟨_, _, h⟩; cases h),
      dite_eq_right (by rintro ⟨_, h, _⟩; cases h),
      dite_eq_right (by rintro ⟨_, h, _⟩; cases h),
      dite_eq_right (by rintro ⟨_, _, h⟩; cases h),
      dite_eq_right (by rintro ⟨_, _, h⟩; cases h),
      dite_eq_right (by rintro ⟨_, h, _⟩; cases h),
      dite_eq_right (by rintro ⟨_, _, h⟩; cases h),
      dite_eq_right (by rintro ⟨_, _, h⟩; cases h),
      dite_eq_right (by rintro ⟨_, h, _⟩; cases h),
      dite_eq_right (by rintro ⟨_, h, _⟩; cases h),
      dite_eq_left ⟨hfn, rfl, rfl⟩]
    exact hK
  refine v2Call_intro ?_; witTopDispatch
  refine v2Call_intro ?_; witTopDispatch; rw [ite_eq_right (by decide)]
  dsimp only [v3nAdPipeline]
  refine hStage0 (Or.inl rfl) ?_; dsimp only [v3nAdStage2]; rw [ite_eq_left rfl]
  refine hStage0 (Or.inr (Or.inl rfl)) ?_; dsimp only [v3nAdStage3]; rw [ite_eq_left rfl]
  refine hStage0 (Or.inr (Or.inr (Or.inl rfl))) ?_; dsimp only [v3nAdStage4]; rw [ite_eq_left rfl]
  refine v2Call_intro ?_; witTopDispatch
  by_cases hOk : ctorRc = 0#32
  · subst hOk
    dsimp only [v3nAdStage5]; rw [ite_eq_left rfl]
    refine hStage0 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ?_
    dsimp only [v3nAdStage6]; rw [ite_eq_left rfl]
    refine hStage0 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) ?_
    dsimp only [v3nAdFin]; rw [ite_eq_left rfl]
    obtain ⟨Fp1, hFp1⟩ := witMemOf_cell64 hd 6 (by decide) rfl
    obtain ⟨Fna, hFna⟩ := witMemOf_cell64 hd 36 (by decide) rfl
    refine ⟨0x30100#64, Fp1, hFp1, 0#64, Fna, hFna, v2Call_intro ?_⟩
    witTopDispatch; refine ⟨rfl, v2Call_intro ?_⟩; witTopDispatch; refine ⟨rfl, rfl, ?_⟩
    dsimp only [v2AdRetErr]; rw [ite_eq_left (by decide)]
    refine witMemOf_wr32 hd 4 (by decide) rfl fun hd' => ?_
    exact ⟨rfl, witMemOf_cell32 hd' 4 (by simp only [List.length_set]; decide) rfl,
      witMemOf_cell64 hd' 40 (by simp only [List.length_set]; decide) rfl,
      witMemOf_cell64 hd' 41 (by simp only [List.length_set]; decide) rfl⟩
  · dsimp only [v3nAdStage5]; rw [ite_eq_right hOk]
    dsimp only [v3nAdStage6]; rw [ite_eq_right hOk]
    dsimp only [v3nAdFin]; rw [ite_eq_right hOk]
    refine v2Call_intro ?_; witTopDispatch; refine ⟨rfl, by simp [hOk], ?_⟩
    dsimp only [v2AdRetErr]; rw [ite_eq_left (by decide)]
    refine witMemOf_wr32 hd 4 (by decide) rfl fun hd' => ?_
    exact ⟨rfl, witMemOf_cell32 hd' 4 (by simp only [List.length_set]; decide) rfl,
      witMemOf_cell64 hd' 40 (by simp only [List.length_set]; decide) rfl,
      witMemOf_cell64 hd' 41 (by simp only [List.length_set]; decide) rfl⟩

public section

/-! ## 4. Master `0`-Hypothesis (`isForall = false`) Stage-4 V3 Nested-Inductive WP Witness -/

/-- **Master `0`-Hypothesis (`isForall = false`), Arch-Free (`0` ISA Imports), `<= std3`
Stage-4 V3 Nested-Inductive WP Witness**:
executes ALL `7` compiled C++0 `.body` functions (`lk_v3n_is_type_param`, `lk_v3n_is_c1_bvar`,
`lk_v3n_env_has_canon_list`, `lk_v3n_env_has_canon_array`, `lk_v3n_classify_field`,
`lk_v3n_destroy`, `lk_sf_v3n_add_inductive_budget`) with `XPost := False` under their respective
closed concrete callee environments (`witV3nGateEnv`, `witV3nClsEnv`, `witV3nDestroyEnv`,
`witV3nTopEnv`) on concrete disjoint-cell heaps (`witMemOf`), conjunctively packaged alongside
`MR 154` `8 MiB` stack decoupling, `53`-function `lkSfV3NestedIndMod` packaging, and `MR 141`'s
`nv_univV3NestedInd_zero_hyp` (`MiniSyntax`/`MiniLkSyntax`/`v3CombinedSyntaxEnv` `WFStd3CastB` +
`EnvModel boundedHierarchy8` + `Sort 0..8` consistency). -/
theorem nv_univV3NestedIndWp_zero_hyp :
    -- 1. Compiled `lk_v3n_is_type_param` & `lk_v3n_is_c1_bvar` (`X := False`, `m' = m`)
    (Func.wp (witV3nGateEnv true) lk_v3n_is_type_param.body
        (0x1000#64, 0x10000#64, 0x10900#64, ()) (witMemOf witV3nSmallCells)
        (fun r m' => r = (1#32, ()) ∧ m' = witMemOf witV3nSmallCells) (fun _ _ _ _ => False) ∧
     Func.wp (witV3nGateEnv true) lk_v3n_is_type_param.body
        (0x1000#64, 0x10040#64, 0x10900#64, ()) (witMemOf witV3nSmallCells)
        (fun r m' => r = (0#32, ()) ∧ m' = witMemOf witV3nSmallCells) (fun _ _ _ _ => False) ∧
     Func.wp (witV3nGateEnv true) lk_v3n_is_c1_bvar.body
        (0x1000#64, 0x10400#64, 5#64, 0x000000007473694C#64, 0x10900#64, 0#64, ())
        (witMemOf witV3nSmallCells)
        (fun r m' => r = (1#32, ()) ∧ m' = witMemOf witV3nSmallCells) (fun _ _ _ _ => False) ∧
     Func.wp (witV3nGateEnv true) lk_v3n_is_c1_bvar.body
        (0x1000#64, 0x10400#64, 5#64, 0x000000007473694C#64, 0x10900#64, 1#64, ())
        (witMemOf witV3nSmallCells)
        (fun r m' => r = (0#32, ()) ∧ m' = witMemOf witV3nSmallCells) (fun _ _ _ _ => False)) ∧
    -- 2. Compiled `lk_v3n_env_has_canon_list` & `lk_v3n_env_has_canon_array` (canon vs spoofed)
    (Func.wp (witV3nGateEnv true) lk_v3n_env_has_canon_list.body
        (0x1000#64, 0x2000#64, 0x10910#64, ()) (witMemOf (witV3nCanonListCells 0#8))
        (fun r m' => r = (1#32, ()) ∧ m' = witMemOf (witV3nCanonListCells 0#8))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV3nGateEnv true) lk_v3n_env_has_canon_list.body
        (0x1000#64, 0x2000#64, 0x10910#64, ()) (witMemOf (witV3nCanonListCells 1#8))
        (fun r m' => r = (0#32, ()) ∧ m' = witMemOf (witV3nCanonListCells 1#8))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV3nGateEnv true) lk_v3n_env_has_canon_array.body
        (0x1000#64, 0x2000#64, 0x10940#64, 0x10910#64, ()) (witMemOf (witV3nCanonArrayCells 0#8))
        (fun r m' => r = (1#32, ()) ∧ m' = witMemOf (witV3nCanonArrayCells 0#8))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV3nGateEnv true) lk_v3n_env_has_canon_array.body
        (0x1000#64, 0x2000#64, 0x10940#64, 0x10910#64, ()) (witMemOf (witV3nCanonArrayCells 1#8))
        (fun r m' => r = (0#32, ()) ∧ m' = witMemOf (witV3nCanonArrayCells 1#8))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV3nGateEnv false) lk_v3n_env_has_canon_array.body
        (0x1000#64, 0x2000#64, 0x10940#64, 0x10910#64, ()) (witMemOf (witV3nCanonArrayCells 0#8))
        (fun r m' => r = (0#32, ()) ∧ m' = witMemOf (witV3nCanonArrayCells 0#8))
        (fun _ _ _ _ => False)) ∧
    -- 3. Compiled `lk_v3n_classify_field`: all `6` outcomes (`0..5`, `0` leaks, rejects neg-pos)
    (Func.wp (witV3nClsEnv 0#32 0#32 0#32 0#32 0#32) lk_v3n_classify_field.body
        (0x20000#64, 0x88000#64, ()) (witMemOf witV3nClsCells)
        (fun r m' => r = (0#32, ()) ∧ m' = witMemOf witV3nClsCells) (fun _ _ _ _ => False) ∧
     Func.wp (witV3nClsEnv 1#32 0#32 0#32 0#32 1#32) lk_v3n_classify_field.body
        (0x20000#64, 0x88000#64, ()) (witMemOf witV3nClsCells)
        (fun r m' => r = (1#32, ()) ∧ m' = witMemOf witV3nClsCells) (fun _ _ _ _ => False) ∧
     Func.wp (witV3nClsEnv 1#32 1#32 0#32 0#32 0#32) lk_v3n_classify_field.body
        (0x20000#64, 0x88000#64, ()) (witMemOf witV3nClsCells)
        (fun r m' => r = (2#32, ()) ∧ m' = witMemOf witV3nClsCells) (fun _ _ _ _ => False) ∧
     Func.wp (witV3nClsEnv 1#32 0#32 1#32 0#32 0#32) lk_v3n_classify_field.body
        (0x20000#64, 0x88000#64, ()) (witMemOf witV3nClsCells)
        (fun r m' => r = (3#32, ()) ∧ m' = witMemOf witV3nClsCells) (fun _ _ _ _ => False) ∧
     Func.wp (witV3nClsEnv 1#32 0#32 0#32 13#32 0#32) lk_v3n_classify_field.body
        (0x20000#64, 0x88000#64, ()) (witMemOf witV3nClsCells)
        (fun r m' => r = (4#32, ()) ∧ m' = witMemOf witV3nClsCells) (fun _ _ _ _ => False) ∧
     Func.wp (witV3nClsEnv 2#32 0#32 0#32 0#32 0#32) lk_v3n_classify_field.body
        (0x20000#64, 0x88000#64, ()) (witMemOf witV3nClsCells)
        (fun r m' => r = (5#32, ()) ∧ m' = witMemOf witV3nClsCells) (fun _ _ _ _ => False)) ∧
    -- 4. Compiled `lk_v3n_destroy` (stateful `witV3nDestroyEnv`): commit (`leaked=0, erased=[]`)
    --    & atomic LIFO rollback (`leaked=0, erased=[0x40100#64, 0x40000#64]`)
    (Func.wp witV3nDestroyEnv lk_v3n_destroy.body (0x20000#64, 0#32, ())
        (witMemOf (witV3nDestroyCellsOf 11 []))
        (fun _ m' => m' = witMemOf (witV3nDestroyCellsOf 0 []))
        (fun _ _ _ _ => False) ∧
     Func.wp witV3nDestroyEnv lk_v3n_destroy.body (0x20000#64, 1#32, ())
        (witMemOf (witV3nDestroyCellsOf 11 []))
        (fun _ m' => m' = witMemOf (witV3nDestroyCellsOf 0 [0x40100#64, 0x40000#64]))
        (fun _ _ _ _ => False)) ∧
    -- 5. Compiled `lk_sf_v3n_add_inductive_budget`: fast-path, OOM, commit & rollback (`0` leaks)
    (Func.wp (witV3nTopEnv 0#32 0x20000#64 0#32) lk_sf_v3n_add_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witMemOf witV3nTopCells)
        (fun r m' => r = (0#32, ()) ∧ m' = witMemOf witV3nTopCells) (fun _ _ _ _ => False) ∧
     Func.wp (witV3nTopEnv 13#32 0#64 0#32) lk_sf_v3n_add_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witMemOf witV3nTopCells)
        (fun r m' => r = (15#32, ()) ∧ ∃ F, (cell (t := i32) 0x18000#64 15#32 ⋆ F) m')
        (fun _ _ _ _ => False) ∧
     Func.wp (witV3nTopEnv 13#32 0x20000#64 0#32) lk_sf_v3n_add_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witMemOf witV3nTopCells)
        (fun r m' => r = (0#32, ()) ∧
          (∃ F, (cell (t := i32) 0x18000#64 0#32 ⋆ F) m') ∧
          (∃ F, (cell64 (0x20000#64 + 4928#64) 128#64 ⋆ F) m') ∧
          (∃ F, (cell64 (0x20000#64 + 4936#64) 65536#64 ⋆ F) m'))
        (fun _ _ _ _ => False) ∧
     Func.wp (witV3nTopEnv 13#32 0x20000#64 13#32) lk_sf_v3n_add_inductive_budget.body
        (0x10000#64, 0x30000#64, 0x30100#64, 0x30200#64, 0x50000#64, 0x18000#64, ())
        (witMemOf witV3nTopCells)
        (fun r m' => r = (13#32, ()) ∧
          (∃ F, (cell (t := i32) 0x18000#64 13#32 ⋆ F) m') ∧
          (∃ F, (cell64 (0x20000#64 + 4928#64) 128#64 ⋆ F) m') ∧
          (∃ F, (cell64 (0x20000#64 + 4936#64) 65536#64 ⋆ F) m'))
        (fun _ _ _ _ => False)) ∧
    -- 6. `MR 154` `8 MiB` budget decoupling + `53`-fn `lkSfV3NestedIndMod` packaging
    (lkSfV3NestedIndMod.fns.length = 53 ∧
     lkSfV3NestedIndMod.checkAcyclicTrie = true ∧
     (sfTcNonRecDepth + kStackBudget 0 128 64 6 0) * 2048 ≤ 8388608 ∧
     lkSfV3IndClampMrd 0#64 = 128#64 ∧
     lkSfV3IndClampFuel 262144#64 = 65536#64) ∧
    -- 7. `MR 141` `MiniSyntax`, `MiniLkSyntax`, and `v3CombinedSyntaxEnv` `WFStd3CastB`
    ((∃ ocS,
        let budS := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v3MiniSyntaxAuxDecl
          (fun _ => True)
        let envS := v3MiniSyntaxAuxDecl.addInduct v3BaseEnv
        WFStd3CastB (fun k => k ≤ 8) budS budS envS ocS ∧
        (∃ M : ConstInterp boundedHierarchy8,
          EnvModel boundedHierarchy8 budS envS M ∧ DefEqSubtermOk boundedHierarchy8 budS envS M ∧
          HasAllStdHooks boundedHierarchy8 envS M ∧ DefEqSemHasType boundedHierarchy8 budS envS M ∧
          OneCtorProjSem boundedHierarchy8 budS envS M ocS) ∧
        ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budS envS ocS 0 (fun _ => 0) [] t
          (.const stdFalseName [])) ∧
     (∃ ocL,
        let budL := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v3MiniLkSyntaxAuxDecl
          (fun _ => True)
        let envL := v3MiniLkSyntaxAuxDecl.addInduct v3BaseEnv
        WFStd3CastB (fun k => k ≤ 8) budL budL envL ocL ∧
        (∃ M : ConstInterp boundedHierarchy8,
          EnvModel boundedHierarchy8 budL envL M ∧ DefEqSubtermOk boundedHierarchy8 budL envL M ∧
          HasAllStdHooks boundedHierarchy8 envL M ∧ DefEqSemHasType boundedHierarchy8 budL envL M ∧
          OneCtorProjSem boundedHierarchy8 budL envL M ocL) ∧
        ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budL envL ocL 0 (fun _ => 0) [] t
          (.const stdFalseName [])) ∧
     (∃ ocC,
        WFStd3CastB (fun k => k ≤ 8) v3CombinedSyntaxBud v3CombinedSyntaxBud
          v3CombinedSyntaxEnv ocC ∧
        (∃ M : ConstInterp boundedHierarchy8,
          EnvModel boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ∧
          DefEqSubtermOk boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ∧
          HasAllStdHooks boundedHierarchy8 v3CombinedSyntaxEnv M ∧
          DefEqSemHasType boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ∧
          OneCtorProjSem boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ocC) ∧
        ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) v3CombinedSyntaxBud v3CombinedSyntaxEnv ocC
          0 (fun _ => 0) [] t (.const stdFalseName []))) := by
  have hMod := lkSfV3NestedIndMod_verified_gates_mem
  have hBnd := lk_sf_v3n_add_inductive_budget_clamped_8MiB_bounds 0#64 262144#64
  have hSem := nv_univV3NestedInd_zero_hyp
  refine ⟨⟨wit_v3n_is_type_param_accept, wit_v3n_is_type_param_reject,
      wit_v3n_is_c1_bvar_exec 0#64 1#32 (by decide),
      wit_v3n_is_c1_bvar_exec 1#64 0#32 (by decide)⟩,
    ⟨by simpa using wit_v3n_canon_list_exec 0#8 (Or.inl rfl),
      by simpa using wit_v3n_canon_list_exec 1#8 (Or.inr rfl),
      by simpa using wit_v3n_canon_array_exec true 0#8 (Or.inl rfl),
      by simpa using wit_v3n_canon_array_exec true 1#8 (Or.inr rfl),
      by simpa using wit_v3n_canon_array_exec false 0#8 (Or.inl rfl)⟩,
    ⟨wit_v3n_classify_exec 0#32 0#32 0#32 0#32 0#32 0#32 (by decide),
      wit_v3n_classify_exec 1#32 0#32 0#32 0#32 1#32 1#32 (by decide),
      wit_v3n_classify_exec 1#32 1#32 0#32 0#32 0#32 2#32 (by decide),
      wit_v3n_classify_exec 1#32 0#32 1#32 0#32 0#32 3#32 (by decide),
      wit_v3n_classify_exec 1#32 0#32 0#32 13#32 0#32 4#32 (by decide),
      wit_v3n_classify_exec 2#32 0#32 0#32 0#32 0#32 5#32 (by decide)⟩,
    ⟨by simpa using wit_v3n_destroy_exec 0#32, by simpa using wit_v3n_destroy_exec 1#32⟩,
    ⟨wit_v3n_top_fast_ok, wit_v3n_top_oom,
      wit_v3n_top_pipeline_exec 0#32, wit_v3n_top_pipeline_exec 13#32⟩,
    ⟨hMod.1, hMod.2.2.1, hBnd.2.2.2.2.2.1, by decide, by decide⟩,
    ⟨hSem.2.2.1, hSem.2.2.2.1, hSem.2.2.2.2⟩⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univV3NestedIndWp_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 witMemOf
#assert_std3 witDisjPair
#assert_std3 witMemDisj
#assert_std3 witU64
#assert_std3 witU32
#assert_std3 witU8
#assert_std3 witHdr
#assert_std3 witV3nGateEnv
#assert_std3 witV3nSmallCells
#assert_std3 witV3nCanonListCells
#assert_std3 witV3nCanonArrayCells
#assert_std3 witV3nClsEnv
#assert_std3 witV3nClsCells
#assert_std3 witV3nExtVals
#assert_std3 witV3nDestroyCellsOf
#assert_std3 witV3nDestroyEnv
#assert_std3 witV3nTopEnv
#assert_std3 witV3nTopCells
#assert_std3 nv_univV3NestedIndWp_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpWitness

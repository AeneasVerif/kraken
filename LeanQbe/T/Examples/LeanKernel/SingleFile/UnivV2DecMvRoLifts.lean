/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoGlue
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoAbs
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoPin
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 SingleFile `.rodata` `lk_sf_decode_mode_v_blob` Discharge (`SingleFile/UnivV2DecMvRoLifts`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`) RO-disjoint helper lifts for **Gap 1 (`hDecMvRo`)**:
- Lifts the `12` cursor-reading decoder helpers (`lk_sf_cur_{u8,u32,u64}`,
  `lk_sf_dec_{string,idx_list,hints,nat_limbs_expr,names,expr_one,pin_one,levels,exprs}`) into
  `drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)` and proves the generalized
  `dr_wp_and_noBadGen_to_wpRoInd` plus sublist witnesses `dr_sublist_{dec_mode_v_spec,
  decode_mode_v_blob}` (with `dr_roLifted_dec_mode_v_spec` and
  `sfCanonΓL1_has_decode_mode_v_blob_ro` completed in `UnivV2DecMvRoTop.lean`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoLifts

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open Runtime.Spec Core.Spec Core.Expr Env.Spec Env.Decl
open SingleFile.Decode SingleFile.Kernel SingleFile.FullWpCanon SingleFile.FullWpEmbed
open SingleFile.FullWpDecode
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp2 SingleFile.UnivDecodeHelpersWp3
open SingleFile.UnivDecodeHelpersWp4 SingleFile.UnivDecodeHelpersWp7 SingleFile.UnivDecodeHelpersWp8
open SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivArenaDriverWpBase
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpTopBase
open SingleFile.UnivV2CapstoneWireGates
open SingleFile.UnivV2DecMvRoGlue
open SingleFile.UnivV2DecMvRoAbs
open SingleFile.UnivV2DecMvRoPin
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DecMvRoLifts leaked arch imports: {arch.toList}"

/-! ## 1. O(1) `List.Sublist` Builder & RO-Disjoint Heap Splitting Helpers -/

private theorem dr_sublist_nil_any (ys : List Fn) : List.Sublist [] ys := List.nil_sublist ys
private theorem dr_sublist_cons {xs ys : List Fn} (y : Fn) (h : List.Sublist xs ys) :
    List.Sublist xs (y :: ys) := .cons y h
private theorem dr_sublist_cons_cons {xs ys : List Fn} (a : Fn) (h : List.Sublist xs ys) :
    List.Sublist (a :: xs) (a :: ys) := .cons_cons a h
private theorem dr_sublist_append_left {xs l : List Fn} (r : List Fn) (h : List.Sublist xs l) :
    List.Sublist xs (l ++ r) := h.trans (List.sublist_append_left l r)
private theorem dr_sublist_append_right {xs r : List Fn} (l : List Fn) (h : List.Sublist xs r) :
    List.Sublist xs (l ++ r) := h.trans (List.sublist_append_right l r)
private theorem dr_sublist_append {x1 x2 l r : List Fn}
    (h1 : List.Sublist x1 l) (h2 : List.Sublist x2 r) :
    List.Sublist (x1 ++ x2) (l ++ r) := h1.append h2

meta def drMkListExpr (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun h t => Lean.mkApp3 (.const ``List.cons
      [Lean.Level.succ .zero]) (.const ``Fn []) h t)
    (Lean.mkApp (.const ``List.nil [Lean.Level.succ .zero]) (.const ``Fn []))

meta partial def drFlattenFnList (e : Lean.Expr) : Lean.MetaM (List (Lean.Name × Lean.Expr)) := do
  let e := e.consumeMData
  if let .letE _ _ v b _ := e then return ← drFlattenFnList (b.instantiate1 v)
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, hd, tl]) =>
    let hd := hd.consumeMData
    let some nm := hd.constName? | throwError "drFlattenFnList: non-const {hd}"
    return (nm, hd) :: (← drFlattenFnList tl)
  | (``HAppend.hAppend, #[_, _, _, _, l, r]) =>
    return (← drFlattenFnList l) ++ (← drFlattenFnList r)
  | (``List.append, #[_, l, r]) =>
    return (← drFlattenFnList l) ++ (← drFlattenFnList r)
  | _ => throwError "drFlattenFnList: unsupported {e}"

meta partial def drBuildSublistInPool (need : List (Lean.Name × Lean.Expr)) (pool : Lean.Expr) :
    Lean.MetaM (Lean.Expr × List (Lean.Name × Lean.Expr)) := do
  if need.isEmpty then
    return (Lean.mkApp (.const ``dr_sublist_nil_any []) pool, [])
  let e := pool.consumeMData
  if let .letE _ _ v b _ := e then return ← drBuildSublistInPool need (b.instantiate1 v)
  match e.getAppFnArgs with
  | (``List.nil, _) => return (Lean.mkApp (.const ``dr_sublist_nil_any []) e, need)
  | (``List.cons, #[_, hd, tl]) =>
    let hd := hd.consumeMData
    match need with
    | (nm, _) :: rest =>
      if hd.isConstOf nm then
        let (pf, rem) ← drBuildSublistInPool rest tl
        let taken := rest.take (rest.length - rem.length)
        return (Lean.mkApp4 (.const ``dr_sublist_cons_cons [])
          (drMkListExpr (taken.map Prod.snd)) tl hd pf, rem)
      else
        let (pf, rem) ← drBuildSublistInPool need tl
        let taken := need.take (need.length - rem.length)
        return (Lean.mkApp4 (.const ``dr_sublist_cons [])
          (drMkListExpr (taken.map Prod.snd)) tl hd pf, rem)
    | [] => return (Lean.mkApp (.const ``dr_sublist_nil_any []) e, [])
  | (``HAppend.hAppend, #[_, _, _, _, l, r]) | (``List.append, #[_, l, r]) =>
    let (pfL, remL) ← drBuildSublistInPool need l
    let takenL := need.take (need.length - remL.length)
    if remL.isEmpty then
      return (Lean.mkApp4 (.const ``dr_sublist_append_left [])
        (drMkListExpr (takenL.map Prod.snd)) l r pfL, [])
    else if takenL.isEmpty then
      let (pfR, remR) ← drBuildSublistInPool need r
      let takenR := need.take (need.length - remR.length)
      return (Lean.mkApp4 (.const ``dr_sublist_append_right [])
        (drMkListExpr (takenR.map Prod.snd)) r l pfR, remR)
    else
      let (pfR, remR) ← drBuildSublistInPool remL r
      let takenR := remL.take (remL.length - remR.length)
      return (Lean.mkApp6 (.const ``dr_sublist_append [])
        (drMkListExpr (takenL.map Prod.snd)) (drMkListExpr (takenR.map Prod.snd)) l r pfL pfR, remR)
  | (``LeanQbe.T.Module.fns, #[m]) =>
    let m := m.consumeMData
    if let .const nm _ := m then
      let some ci := (← Lean.getEnv).find? nm | throwError "drBuildSublist: unknown mod {nm}"
      let some val := ci.value? | throwError "drBuildSublist: opaque mod {nm}"
      let val := val.consumeMData
      if let (``LeanQbe.T.Module.mk, args) := val.getAppFnArgs then
        if h : 0 < args.size then
          return ← drBuildSublistInPool need args[0]
    let val ← Lean.Meta.whnf e
    if val == e then return (Lean.mkApp (.const ``dr_sublist_nil_any []) e, need)
    drBuildSublistInPool need val
  | (nm, #[]) =>
    if nm == Lean.Name.anonymous then
      if e.isProj then
        let val ← Lean.Meta.whnf e
        if val == e then return (Lean.mkApp (.const ``dr_sublist_nil_any []) e, need)
        drBuildSublistInPool need val
      else
        return (Lean.mkApp (.const ``dr_sublist_nil_any []) e, need)
    else
      let some ci := (← Lean.getEnv).find? nm | throwError "drBuildSublist: unknown {nm}"
      let some val := ci.value? | throwError "drBuildSublist: opaque {nm}"
      drBuildSublistInPool need val
  | _ => return (Lean.mkApp (.const ``dr_sublist_nil_any []) e, need)

local elab "dr_sublist_rtCore" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let goalTy ← Lean.Meta.whnfR (← goal.getType)
  let args := goalTy.getAppArgs
  if !goalTy.isAppOf ``List.Sublist || args.size < 3 then
    throwError "dr_sublist_rtCore: expected List.Sublist, got {goalTy}"
  let need ← drFlattenFnList args[1]!
  let (pf, rem) ← drBuildSublistInPool need (.const ``lkSfRtCoreEnv_fns [])
  if !rem.isEmpty then
    throwError "dr_sublist_rtCore: missing {rem.map Prod.fst}"
  goal.assign pf

/-- Map intersection is empty iff no address belongs to both maps. -/
public theorem dr_mem_inter_empty_iff {m1 m2 : Mem 64} :
    m1.inter m2 = ∅ ↔ ∀ a, a ∈ m1 → a ∉ m2 := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  constructor
  · intro h a ha1 ha2
    have := h a; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at this
    exact this ⟨ha1, ha2⟩
  · intro h a ha
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
    exact h a ha.1 ha.2

private theorem dr_ro_sub_union {roMem m_mut : Mem 64} :
    ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → (m_mut.union roMem)[k]? = some b := by
  intro k b hkb
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hkb]; rfl

/-- Disjointness from `roMem` distributes over separating conjunction. -/
public theorem dr_disj_of_sep {roMem m : Mem 64} {P Q : Mem 64 → Prop}
    (hP : ∀ m1, P m1 → m1.inter roMem = ∅) (hQ : ∀ m2, Q m2 → m2.inter roMem = ∅)
    (hm : (P ⋆ Q) m) : m.inter roMem = ∅ := by
  obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp hm
  rw [dr_mem_inter_empty_iff]; intro a ha
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha
  rcases ha with ha1 | ha2
  · exact dr_mem_inter_empty_iff.mp (hP m1 h1) a ha1
  · exact dr_mem_inter_empty_iff.mp (hQ m2 h2) a ha2

private theorem dr_disj_of_emp {roMem m : Mem 64} (hm : emp m) : m.inter roMem = ∅ := by
  have h0 : m = ∅ := emp_iff.mp hm; subst h0
  rw [dr_mem_inter_empty_iff]; intro a ha; exact False.elim (by simp at ha)

private theorem dr_disj_of_region_notInRo {roMem m : Mem 64} {a : BitVec 64} {n : Nat}
    (h : drNotInRo roMem a n) (hm : region a n m) : m.inter roMem = ∅ := by
  rcases hm with ⟨bs, hlen, rfl⟩
  rw [dr_mem_inter_empty_iff]; intro k hk
  rw [mem_At_iff] at hk; rcases hk with ⟨i, hi, rfl⟩
  exact h i (hlen ▸ hi)

private theorem dr_disj_of_cell_notInRo {roMem m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : drNotInRo roMem a t.bytes) (hm : cell (t := t) a v m) : m.inter roMem = ∅ := by
  have hlen : (scalarToBytes t v).length = t.bytes := by
    cases t <;> simp [scalarToBytes, Ty.bytes, Int.toBytes_length]
  exact dr_disj_of_region_notInRo h ⟨scalarToBytes t v, hlen, hm.symm⟩

/-- Cursor memory at `c` with `drNotInRo roMem c 32` is disjoint from `roMem`. -/
public theorem dr_disj_of_cursor_notInRo {roMem m : Mem 64} {c buf len pos : BitVec 64}
    {err pad : BitVec 32} (h : drNotInRo roMem c 32)
    (hm : sfCursorMem c buf len pos err pad m) : m.inter roMem = ∅ := by
  unfold sfCursorMem at hm
  have hc : ∀ (off : Nat) (t : Ty) (v : Val t), off + t.bytes ≤ 32 →
      ∀ m0, cell (t := t) (c + BitVec.ofNat 64 off) v m0 → m0.inter roMem = ∅ :=
    fun off t v hle m0 hm0 => dr_disj_of_cell_notInRo (dr_notInRo_shift h hle) hm0
  exact dr_disj_of_sep
    (fun _ => dr_disj_of_sep
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep
          (fun _ hm0 => dr_disj_of_cell_notInRo (t := i64) (v := buf)
            (fun i hi => h i (by change i < 8 at hi; omega)) hm0)
          (hc 8 i64 _ (by decide)))
        (hc 16 i64 _ (by decide)))
      (hc 24 i32 _ (by decide)))
    (hc 28 i32 _ (by decide)) hm

private theorem dr_disj_of_decTables_notInRo {roMem m : Mem 64}
    {tbl np nn lp nl ep ne : BitVec 64} (h : drNotInRo roMem tbl 48)
    (hm : lkSfDecTablesMem tbl np nn lp nl ep ne m) : m.inter roMem = ∅ := by
  unfold lkSfDecTablesMem at hm
  have hc : ∀ (off : Nat) (t : Ty) (v : Val t), off + t.bytes ≤ 48 →
      ∀ m0, cell (t := t) (tbl + BitVec.ofNat 64 off) v m0 → m0.inter roMem = ∅ :=
    fun off t v hle m0 hm0 => dr_disj_of_cell_notInRo (dr_notInRo_shift h hle) hm0
  exact dr_disj_of_sep
    (fun _ => dr_disj_of_sep
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep
          (fun _ => dr_disj_of_sep
            (fun _ hm0 => dr_disj_of_cell_notInRo (t := i64) (v := np)
              (fun i hi => h i (by change i < 8 at hi; omega)) hm0)
            (hc 8 i64 _ (by decide)))
          (hc 16 i64 _ (by decide)))
        (hc 24 i64 _ (by decide)))
      (hc 32 i64 _ (by decide)))
    (hc 40 i64 _ (by decide)) hm

private theorem dr_disj_of_array64_notInRo {roMem : Mem 64} :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64},
      drNotInRo roMem a (xs.length * 8) → array64 a xs m → m.inter roMem = ∅
  | _, [], _, _, hm => dr_disj_of_emp hm
  | a, x :: xs, m, h, hm => by
    simp only [array64] at hm
    refine dr_disj_of_sep (fun m1 hm1 => dr_disj_of_cell_notInRo (t := i64) (v := x)
      (fun i hi => h i (by change i < 8 at hi; simp only [List.length_cons]; omega)) hm1)
      (fun m2 hm2 => dr_disj_of_array64_notInRo
        (dr_notInRo_shift (off := 8) (n := xs.length * 8) h
          (by simp only [List.length_cons]; omega)) hm2) hm

private theorem dr_disj_of_pinEntry_notInRo {roMem m : Mem 64} {a nm ci resv : BitVec 64}
    {pk pad : BitVec 32} (h : drNotInRo roMem a 32)
    (hm : univPinEntryMem a nm ci pk pad resv m) : m.inter roMem = ∅ := by
  unfold univPinEntryMem at hm
  have hc : ∀ (off : Nat) (t : Ty) (v : Val t), off + t.bytes ≤ 32 →
      ∀ m0, cell (t := t) (a + BitVec.ofNat 64 off) v m0 → m0.inter roMem = ∅ :=
    fun off t v hle m0 hm0 => dr_disj_of_cell_notInRo (dr_notInRo_shift h hle) hm0
  exact dr_disj_of_sep
    (fun _ => dr_disj_of_sep
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep
          (fun _ hm0 => dr_disj_of_cell_notInRo (t := i64) (v := nm)
            (fun i hi => h i (by change i < 8 at hi; omega)) hm0)
          (hc 8 i64 _ (by decide)))
        (hc 16 i32 _ (by decide)))
      (hc 20 i32 _ (by decide)))
    (hc 24 i64 _ (by decide)) hm

/-- Mode-V spec memory at `mv` with `drNotInRo roMem mv 72` is disjoint from `roMem`. -/
public theorem dr_disj_of_modeVSpec_notInRo {roMem m : Mem 64}
    {p rsl ev roH pm cw cs pins np : BitVec 64} {en pad : BitVec 32}
    (h : drNotInRo roMem p 72)
    (hm : sfModeVSpecMem p rsl ev roH pm cw cs pins np en pad m) : m.inter roMem = ∅ := by
  unfold sfModeVSpecMem at hm
  have hc : ∀ (off : Nat) (t : Ty) (v : Val t), off + t.bytes ≤ 72 →
      ∀ m0, cell (t := t) (p + BitVec.ofNat 64 off) v m0 → m0.inter roMem = ∅ :=
    fun off t v hle m0 hm0 => dr_disj_of_cell_notInRo (dr_notInRo_shift h hle) hm0
  exact dr_disj_of_sep
    (fun _ => dr_disj_of_sep
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep
          (fun _ => dr_disj_of_sep
            (fun _ => dr_disj_of_sep
              (fun _ => dr_disj_of_sep
                (fun _ => dr_disj_of_sep
                  (fun _ => dr_disj_of_sep
                    (fun _ hm0 => dr_disj_of_cell_notInRo (t := i64) (v := rsl)
                      (fun i hi => h i (by change i < 8 at hi; omega)) hm0)
                    (hc 8 i64 _ (by decide)))
                  (hc 16 i64 _ (by decide)))
                (hc 24 i64 _ (by decide)))
              (hc 32 i64 _ (by decide)))
            (hc 40 i64 _ (by decide)))
          (hc 48 i64 _ (by decide)))
        (hc 56 i64 _ (by decide)))
      (hc 64 i32 _ (by decide)))
    (hc 68 i32 _ (by decide)) hm

private theorem dr_cell_notInRo_of_disj {roMem m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    {R : Mem 64 → Prop} (hd : m.inter roMem = ∅) (hm : (cell (t := t) a v ⋆ R) m) :
    drNotInRo roMem a t.bytes := by
  have hlen : (scalarToBytes t v).length = t.bytes := by
    cases t <;> simp [scalarToBytes, Ty.bytes, Int.toBytes_length]
  exact dr_region_not_mem_ro hd (sep_mono (fun _ h => ⟨scalarToBytes t v, hlen, h.symm⟩) hm)

private theorem dr_cell64_notInRo_of_disj {roMem m : Mem 64} {a v : BitVec 64}
    {R : Mem 64 → Prop} (hd : m.inter roMem = ∅) (hm : (cell64 a v ⋆ R) m) :
    drNotInRo roMem a 8 :=
  dr_cell_notInRo_of_disj (t := i64) hd hm

private theorem dr_notInRo_cat {roMem : Mem 64} {a : BitVec 64} {n1 n2 : Nat}
    (h1 : drNotInRo roMem a n1) (h2 : drNotInRo roMem (a + BitVec.ofNat 64 n1) n2) :
    drNotInRo roMem a (n1 + n2) := by
  intro i hi
  by_cases hlt : i < n1
  · exact h1 i hlt
  · have hEq : a + BitVec.ofNat 64 i =
        (a + BitVec.ofNat 64 n1) + BitVec.ofNat 64 (i - n1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
    rw [hEq]; exact h2 (i - n1) (by omega)

private theorem dr_cursor_notInRo_of_disj {roMem m : Mem 64} {c buf len pos : BitVec 64}
    {err pad : BitVec 32} {R : Mem 64 → Prop} (hd : m.inter roMem = ∅)
    (hm : (sfCursorMem c buf len pos err pad ⋆ R) m) : drNotInRo roMem c 32 := by
  unfold sfCursorMem at hm
  have h0 := dr_cell64_notInRo_of_disj hd (by framecalc using hm : (cell64 c buf ⋆ _) m)
  have h1 := dr_cell64_notInRo_of_disj hd (by framecalc using hm : (cell64 (c + 8#64) len ⋆ _) m)
  have h2 := dr_cell64_notInRo_of_disj hd (by framecalc using hm : (cell64 (c + 16#64) pos ⋆ _) m)
  have h3 := dr_cell_notInRo_of_disj hd
    (by framecalc using hm : (cell (t := i32) (c + 24#64) err ⋆ _) m)
  have h4 := dr_cell_notInRo_of_disj hd
    (by framecalc using hm : (cell (t := i32) (c + 28#64) pad ⋆ _) m)
  exact dr_notInRo_cat (n1 := 28) (n2 := 4)
    (dr_notInRo_cat (n1 := 24) (n2 := 4)
      (dr_notInRo_cat (n1 := 16) (n2 := 8) (dr_notInRo_cat (n1 := 8) (n2 := 8) h0 h1) h2) h3) h4

private theorem dr_array64_notInRo_of_disj {roMem : Mem 64} :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64},
      m.inter roMem = ∅ → (array64 a xs ⋆ R) m → drNotInRo roMem a (xs.length * 8)
  | _, [], _, _, _, _ => fun _ hi => absurd hi (Nat.not_lt_zero _)
  | a, x :: xs, R, m, hd, hm => by
    simp only [array64, List.length_cons] at hm ⊢
    have h0 := dr_cell64_notInRo_of_disj hd (by framecalc using hm : (cell64 a x ⋆ _) m)
    have h1 := dr_array64_notInRo_of_disj (a := a + 8#64) (xs := xs) hd
      (by framecalc using hm : (array64 (a + 8#64) xs ⋆ _) m)
    have hEq : (xs.length + 1) * 8 = 8 + xs.length * 8 := by omega
    rw [hEq]; exact dr_notInRo_cat h0 h1

/-- Mode-V spec memory in a `roMem`-disjoint heap satisfies `drNotInRo roMem mv 72`. -/
public theorem dr_modeVSpec_notInRo_of_disj {roMem m : Mem 64}
    {p rsl ev roH pm cw cs pins np : BitVec 64} {en pad : BitVec 32} {R : Mem 64 → Prop}
    (hd : m.inter roMem = ∅)
    (hm : (sfModeVSpecMem p rsl ev roH pm cw cs pins np en pad ⋆ R) m) :
    drNotInRo roMem p 72 := by
  unfold sfModeVSpecMem at hm
  have h0 := dr_cell64_notInRo_of_disj hd (by framecalc using hm : (cell64 p rsl ⋆ _) m)
  have h1 := dr_cell64_notInRo_of_disj hd (by framecalc using hm : (cell64 (p + 8#64) ev ⋆ _) m)
  have h2 := dr_cell64_notInRo_of_disj hd
    (by framecalc using hm : (cell64 (p + 16#64) roH ⋆ _) m)
  have h3 := dr_cell64_notInRo_of_disj hd
    (by framecalc using hm : (cell64 (p + 24#64) pm ⋆ _) m)
  have h4 := dr_cell64_notInRo_of_disj hd
    (by framecalc using hm : (cell64 (p + 32#64) cw ⋆ _) m)
  have h5 := dr_cell64_notInRo_of_disj hd
    (by framecalc using hm : (cell64 (p + 40#64) cs ⋆ _) m)
  have h6 := dr_cell64_notInRo_of_disj hd
    (by framecalc using hm : (cell64 (p + 48#64) pins ⋆ _) m)
  have h7 := dr_cell64_notInRo_of_disj hd
    (by framecalc using hm : (cell64 (p + 56#64) np ⋆ _) m)
  have h8 := dr_cell_notInRo_of_disj hd
    (by framecalc using hm : (cell (t := i32) (p + 64#64) en ⋆ _) m)
  have h9 := dr_cell_notInRo_of_disj hd
    (by framecalc using hm : (cell (t := i32) (p + 68#64) pad ⋆ _) m)
  exact dr_notInRo_cat (n1 := 68) (n2 := 4)
    (dr_notInRo_cat (n1 := 64) (n2 := 4)
      (dr_notInRo_cat (n1 := 56) (n2 := 8)
        (dr_notInRo_cat (n1 := 48) (n2 := 8)
          (dr_notInRo_cat (n1 := 40) (n2 := 8)
            (dr_notInRo_cat (n1 := 32) (n2 := 8)
              (dr_notInRo_cat (n1 := 24) (n2 := 8)
                (dr_notInRo_cat (n1 := 16) (n2 := 8)
                  (dr_notInRo_cat (n1 := 8) (n2 := 8) h0 h1) h2) h3) h4) h5) h6) h7) h8) h9

/-- Split `((P ⋆ B) ⋆ R) (m_mut.union roMem)` isolating `P` on `m_mut` and framing `B ⋆ R`. -/
private theorem dr_sep_mono_left {P P' R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ R) m) (imp : ∀ m1, P m1 → P' m1) : (P' ⋆ R) m :=
  sep_mono imp h

public theorem dr_sep_split_ro_frame {roMem m_mut : Mem 64} {P B R : Mem 64 → Prop}
    (hd : m_mut.inter roMem = ∅) (hm : (P ⋆ B ⋆ R) (m_mut.union roMem))
    (hPdisj : ∀ mP, P mP → mP.inter roMem = ∅) :
    ∃ mB mRest mRmut : Mem 64,
      B mB ∧ mRmut.inter roMem = ∅ ∧ mB.inter mRest = ∅ ∧ mB.union mRest = mRmut.union roMem ∧
      (P ⋆ B ⋆ Eq mRest) (m_mut.union roMem) ∧
      (∀ (P' : Mem 64 → Prop) (m' : Mem 64),
        (P' ⋆ B ⋆ Eq mRest) m' →
        (∀ m1 m2, B m1 → B m2 → m1 = m2) →
        ((fun m1 => (P' ⋆ Eq mRmut) m1 ∧ m1.inter roMem = ∅) ⋆ Eq roMem) m') ∧
      (∀ (P' : Mem 64 → Prop) (m1 : Mem 64),
        (P' ⋆ Eq mRmut) m1 → m1.inter roMem = ∅ →
        (P' ⋆ B ⋆ R) (m1.union roMem)) := by
  have hm' : (P ⋆ (B ⋆ R)) (m_mut.union roMem) := by fperm hm
  obtain ⟨mP, mR, hu, hdPR, hPm, hBR⟩ := sep_iff.mp hm'
  obtain ⟨mB, mRest, huBR, hdBR, hBm, hRm⟩ := sep_iff.mp hBR
  have hP0 := hPdisj mP hPm
  let mRmut : Mem 64 := mR.filter fun k _ => decide (k ∉ roMem)
  have hRmutDisj : mRmut.inter roMem = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
    have hf := (ExtHashMap.mem_filter (m := mR) (f := fun k _ => decide (k ∉ roMem))).mp ha1
    simp [ha2] at hf
  have hRmutUnion : mRmut.union roMem = mR := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hk : k ∈ roMem
    · have hkRm : mRmut[k]? = none :=
        ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hRmutDisj k h hk)
      rw [hkRm, Option.or_none]
      have hEqK := congrArg (·[k]?) hu
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hP0 k h hk),
          ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hd k h hk),
          Option.or_none, Option.or_none] at hEqK
      exact hEqK.symm
    · rw [ExtHashMap.getElem?_eq_none hk, Option.none_or, ExtHashMap.getElem?_filter]
      by_cases hkm : k ∈ mR
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hkm)
        simp [hv, hk, ExtHashMap.getKey_eq]
      · simp [ExtHashMap.getElem?_eq_none hkm]
  refine ⟨mB, mRest, mRmut, hBm, hRmutDisj, hdBR, huBR.trans hRmutUnion.symm, ?_, ?_, ?_⟩
  · have h1 : (P ⋆ (B ⋆ Eq mRest)) (m_mut.union roMem) :=
      sep_iff.mpr ⟨mP, mR, hu, hdPR, hPm, sep_iff.mpr ⟨mB, mRest, huBR, hdBR, hBm, rfl⟩⟩
    fperm h1
  · intro P' m' hm' hBdet
    have h1 : (P' ⋆ (B ⋆ Eq mRest)) m' := by fperm hm'
    obtain ⟨mP', mR', hu', hd', hP'm, hBR'⟩ := sep_iff.mp h1
    obtain ⟨mB', mRest', huBR', _, hB'm, rfl⟩ := sep_iff.mp hBR'
    have hBeq : mB' = mB := hBdet mB' mB hB'm hBm; subst hBeq
    have hR'eq : mR' = mR := huBR'.symm.trans huBR; subst hR'eq
    have hdPRm : mP'.inter mRmut = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      exact dr_mem_inter_empty_iff.mp hd' a ha1 (by
        rw [← hRmutUnion, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha2)
    have hdPRo : (mP'.union mRmut).inter roMem = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha1
      rcases ha1 with h1 | h2
      · exact dr_mem_inter_empty_iff.mp hd' a h1 (by
          rw [← hRmutUnion, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr ha2)
      · exact dr_mem_inter_empty_iff.mp hRmutDisj a h2 ha2
    have huAll : (mP'.union mRmut).union roMem = m' := by
      rw [← hu', ← hRmutUnion]
      apply ExtHashMap.ext_getElem?; intro k
      simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union, Option.or_assoc]
    exact sep_iff.mpr ⟨mP'.union mRmut, roMem, huAll, hdPRo,
      ⟨sep_iff.mpr ⟨mP', mRmut, rfl, hdPRm, hP'm, rfl⟩, hdPRo⟩, rfl⟩
  · intro P' m1 hm1 hd1
    obtain ⟨mP', m2, hu1, hd12, hP'm, rfl⟩ := sep_iff.mp hm1
    have hdPR1 : mP'.inter mR = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      rw [← hRmutUnion, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha2
      rcases ha2 with h1 | h2
      · exact dr_mem_inter_empty_iff.mp hd12 a ha1 h1
      · exact dr_mem_inter_empty_iff.mp hd1 a (by
          rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha1) h2
    have huAll : mP'.union mR = m1.union roMem := by
      rw [← hRmutUnion, ← hu1]
      apply ExtHashMap.ext_getElem?; intro k
      simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union, Option.or_assoc]
    have h0 : (P' ⋆ (B ⋆ R)) (m1.union roMem) :=
      sep_iff.mpr ⟨mP', mR, huAll, hdPR1, hP'm, hBR⟩
    fperm h0

/-- `bytes a bs` uniquely determines its heap fragment. -/
public theorem dr_bytes_det {a : BitVec 64} {bs : List UInt8} {m1 m2 : Mem 64}
    (h1 : bytes a bs m1) (h2 : bytes a bs m2) : m1 = m2 := h1.symm.trans h2

private theorem dr_cell64_det {a v : BitVec 64} {m1 m2 : Mem 64}
    (h1 : cell64 a v m1) (h2 : cell64 a v m2) : m1 = m2 := h1.symm.trans h2

/-- Separating conjunction of deterministic predicates is deterministic. -/
public theorem dr_sep_det {P Q : Mem 64 → Prop}
    (hP : ∀ m1 m2, P m1 → P m2 → m1 = m2) (hQ : ∀ m1 m2, Q m1 → Q m2 → m1 = m2)
    {m1 m2 : Mem 64} (hm1 : (P ⋆ Q) m1) (hm2 : (P ⋆ Q) m2) : m1 = m2 := by
  obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp hm1
  obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp hm2
  rw [hP a1 a2 ha1 ha2, hQ b1 b2 hb1 hb2]

/-- `array64 a xs` uniquely determines its heap fragment. -/
public theorem dr_array64_det :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64},
      array64 a xs m1 → array64 a xs m2 → m1 = m2
  | _, [], _, _, h1, h2 => (emp_iff.mp h1).trans (emp_iff.mp h2).symm
  | _, _ :: _, _, _, h1, h2 => by
    simp only [array64] at h1 h2
    exact dr_sep_det (fun _ _ => dr_cell64_det) (fun _ _ => dr_array64_det) h1 h2

/-- `lkSfDecTablesMem` uniquely determines its heap fragment. -/
public theorem dr_decTables_det {tbl np nn lp nl ep ne : BitVec 64} {m1 m2 : Mem 64}
    (h1 : lkSfDecTablesMem tbl np nn lp nl ep ne m1)
    (h2 : lkSfDecTablesMem tbl np nn lp nl ep ne m2) : m1 = m2 := by
  unfold lkSfDecTablesMem at h1 h2
  exact dr_sep_det (fun _ _ => dr_sep_det (fun _ _ => dr_sep_det (fun _ _ =>
    dr_sep_det (fun _ _ => dr_sep_det (fun _ _ => dr_cell64_det) (fun _ _ => dr_cell64_det))
      (fun _ _ => dr_cell64_det)) (fun _ _ => dr_cell64_det)) (fun _ _ => dr_cell64_det))
    (fun _ _ => dr_cell64_det) h1 h2

private theorem dr_ro_disj_union_mem {r1 r2 m : Mem 64}
    (h1 : m.inter r1 = ∅) (h2 : m.inter r2 = ∅) : m.inter (r1.union r2) = ∅ := by
  rw [dr_mem_inter_empty_iff]; intro a hm ha
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha
  rcases ha with ha1 | ha2
  · exact dr_mem_inter_empty_iff.mp h1 a hm ha1
  · exact dr_mem_inter_empty_iff.mp h2 a hm ha2

private theorem dr_inter_left_of_union {m r1 r2 : Mem 64}
    (h : m.inter (r1.union r2) = ∅) : m.inter r1 = ∅ := by
  rw [dr_mem_inter_empty_iff]; intro a hm ha1
  exact dr_mem_inter_empty_iff.mp h a hm
    (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha1)

private theorem dr_notInRo_left_of_union {r1 r2 : Mem 64} {a : BitVec 64} {n : Nat}
    (h : drNotInRo (r1.union r2) a n) : drNotInRo r1 a n :=
  fun i hi hm => h i hi (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hm)

/-! ## 2. `wpRoInd_roFrame` & `dr_sfCanonΓL1_roFrame` -/

private def drFrameConts (r : Mem 64) : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => (fun xs m => m.inter r = ∅ → J xs (m.union r), drFrameConts r Js)

private def drFrameD (r : Mem 64) (D : Ctx Cont Cont) : Prop :=
  ∀ p ∈ D, p.2.1 = fun xs m => m.inter r = ∅ → p.2.2 xs (m.union r)

private theorem drFrameD_zip (r : Mem 64) :
    ∀ {sig : List (List Ty)} (Js : Tup Cont sig) {D : Ctx Cont Cont},
      drFrameD r D → drFrameD r (Tup.zip (drFrameConts r Js) Js ++ D)
  | [], (), _, hD => hD
  | _ :: _, (_, Js), _, hD => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · exact drFrameD_zip r Js hD p hp'

private theorem drFrameConts_get (r : Mem 64) :
    ∀ {sig : List (List Ty)} (Js : Tup Cont sig) {as : List Ty} (i : Member as sig),
      (drFrameConts r Js).get i = fun xs m => m.inter r = ∅ → Js.get i xs (m.union r)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, Js), _, .there j => drFrameConts_get r Js j

private theorem drDiagV_eq {G : Ctx Val Val} (hG : ∀ p ∈ G, p.2.1 = p.2.2) :
    ∀ {t : Ty} {a1 a2 : Arg Val t}, ArgRel G t a1 a2 → a1.val = a2.val
  | _, _, _, .var hm => hG _ hm
  | _, _, _, .imm _ => rfl

private theorem drDiagV_trel {G : Ctx Val Val} (hG : ∀ p ∈ G, p.2.1 = p.2.2) :
    ∀ {as : List Ty} {a1 a2 : Tup (Arg Val) as}, TRel (ArgRel G) a1 a2 → vals a1 = vals a2
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hr => Prod.ext (drDiagV_eq hG h) (drDiagV_trel hG hr)

private theorem drDiagV_op {G : Ctx Val Val} (hG : ∀ p ∈ G, p.2.1 = p.2.2)
    {rs : List Ty} {o1 o2 : Op Val rs} (ho : OpRel G o1 o2) :
    ∀ post, o1.wp post ↔ o2.wp post := by
  cases ho with
  | mk code hargs => intro post; dsimp only [Op.wp]; rw [drDiagV_trel hG hargs]

private theorem drDiagV_zip {as : List Ty} (xs : Tup Val as) {G : Ctx Val Val}
    (hG : ∀ p ∈ G, p.2.1 = p.2.2) : ∀ p ∈ Tup.zip xs xs ++ G, p.2.1 = p.2.2 := by
  induction as with
  | nil => exact hG
  | cons a as ih =>
    rcases xs with ⟨x, xs⟩; intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · exact ih xs p hp'

private theorem dr_storeOk_union_left {m r : Mem 64} {t : Ty} {a : BitVec 64}
    (hd : m.inter r = ∅) (hok : storeOk m t a) : storeOk (m.union r) t a := by
  rcases hok with ⟨v, hv⟩
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hv
  rcases hv with ⟨bs, hbs, rfl⟩
  rw [mem_loadBytes_def] at hbs
  refine ⟨Int.ofBytes bs, ?_⟩
  rw [mem_loadInt_def, Option.map_eq_some_iff]
  refine ⟨bs, ?_, rfl⟩
  rw [mem_loadBytes_def]
  have hmap : List.map (fun i => (m.union r)[a + BitVec.ofNat 64 i]?) (List.range t.bytes) =
      List.map (fun i => m[a + BitVec.ofNat 64 i]?) (List.range t.bytes) := by
    apply List.map_congr_left; intro i hi
    by_cases hm : a + BitVec.ofNat 64 i ∈ m
    · have hnr : r[a + BitVec.ofNat 64 i]? = none :=
        ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hd _ hm h)
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hnr, Option.none_or]
    · have hnm : m[a + BitVec.ofNat 64 i]? = none := ExtHashMap.getElem?_eq_none hm
      have hM : (List.map (fun i => m[a + BitVec.ofNat 64 i]?) (List.range t.bytes)).mapM id =
          some bs := by simpa [ExtHashMap.get?_eq_getElem?] using hbs
      have hNone : none ∈ List.map (fun i => m[a + BitVec.ofNat 64 i]?) (List.range t.bytes) :=
        List.mem_map.mpr ⟨i, hi, hnm⟩
      have hC : ∀ (l : List (Option UInt8)), none ∈ l → l.mapM id = none := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; rcases List.mem_cons.mp h with rfl | hx
          · simp [List.mapM_cons]
          · cases x with
            | none => simp [List.mapM_cons]
            | some _ => simp [List.mapM_cons, ih hx]
      rw [hC _ hNone] at hM; cases hM
  simp only [ExtHashMap.get?_eq_getElem?] at hbs ⊢
  rw [hmap]; exact hbs

mutual
private theorem dr_wpRoInd_roFrame_aux {ro : RoState} {r : Mem 64} {Γ₁ Γ₂ : Env} {rs : List Ty}
    (hΓ : ∀ f as' bs' args m₁ P E, m₁.inter r = ∅ →
      Γ₁ f as' bs' args m₁ P E →
      Γ₂ f as' bs' args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m')
        (fun g cs xs m' => (E g cs xs ⋆ Eq r) m')) :
    ∀ {G : Ctx Val Val} {D : Ctx Cont Cont} {e₁ e₂ : Expr Val Cont rs},
      Wf G D e₁ e₂ → (∀ p ∈ G, p.2.1 = p.2.2) → drFrameD r D →
      ∀ {Q : Post rs} {X : XPost} {m : Mem 64}, m.inter r = ∅ →
        wpRoInd { ro with mem := ro.mem.union r } Γ₁ sfBotCodeSpec Q X e₁ m →
        wpRoInd ro Γ₂ sfBotCodeSpec (fun vs m' => (Q vs ⋆ Eq r) m')
          (fun g cs xs m' => (X g cs xs ⋆ Eq r) m') e₂ (m.union r)
  | _, _, _, _, .let_ hop hk, hG, hD, _, _, _, hd, h => by
    dsimp only [wpRoInd] at h ⊢
    exact Op.wp_mono (fun v => dr_wpRoInd_roFrame_aux hΓ (hk v v) (drDiagV_zip v hG) hD hd)
      ((drDiagV_op hG hop _).mp h)
  | _, _, _, _, .roAddr _ hk, hG, hD, _, _, _, hd, ⟨p, hp, h⟩ =>
    ⟨p, hp, dr_wpRoInd_roFrame_aux hΓ (hk p p)
      (fun q hq => (List.mem_cons.mp hq).elim (by rintro rfl; rfl) (hG q)) hD hd h⟩
  | _, _, _, _, .fnAddr _ hk, hG, hD, _, _, _, hd, ⟨p, hp, h⟩ =>
    ⟨p, hp, dr_wpRoInd_roFrame_aux hΓ (hk p p)
      (fun q hq => (List.mem_cons.mp hq).elim (by rintro rfl; rfl) (hG q)) hD hd h⟩
  | _, _, _, _, .load _ ha hk, hG, hD, _, _, _, hd, ⟨v, hv, h⟩ => by
    have hae := drDiagV_eq hG ha
    refine ⟨v, ?_, dr_wpRoInd_roFrame_aux hΓ (hk v v)
      (fun q hq => (List.mem_cons.mp hq).elim (by rintro rfl; rfl) (hG q)) hD hd h⟩
    rw [← hae, ← roLoadMem_roFrame_eq hd]; exact hv
  | _, _, _, _, .store (v₁ := v₁) hv ha hk, hG, hD, _, _, m, hd, ⟨hok, h⟩ => by
    have hae := drDiagV_eq hG ha; have hve := drDiagV_eq hG hv
    have hokU : storeOk (m.union r) _ _ := dr_storeOk_union_left hd hok
    have hd' : (storeMem m _ _ v₁.val).inter r = ∅ :=
      storeMem_inter_eq_empty_of_disjoint hd (v := v₁.val) hok
    have hu' : (storeMem m _ _ v₁.val).union r = storeMem (m.union r) _ _ v₁.val :=
      storeMem_union_of_disjoint hd (v := v₁.val) hok
    refine ⟨hae ▸ hokU, ?_⟩
    rw [← hae, ← hve, ← hu']; exact dr_wpRoInd_roFrame_aux hΓ hk hG hD hd' h
  | _, _, _, _, .call f hargs hk, hG, hD, _, _, m, hd, ⟨P, E, hG1, hP, hE⟩ => by
    have hae := drDiagV_trel hG hargs
    refine ⟨fun v m' => (P v ⋆ Eq r) m', fun g cs ys m' => (E g cs ys ⋆ Eq r) m',
      hae ▸ hΓ f _ _ _ m P E hd hG1, ?_, ?_⟩
    · intro v m' hm'
      obtain ⟨m1, m2, rfl, hd1, hPv, rfl⟩ := sep_iff.mp hm'
      exact dr_wpRoInd_roFrame_aux hΓ (hk v v) (drDiagV_zip v hG) hD hd1 (hP v m1 hPv)
    · intro g cs ys m' hm'
      obtain ⟨m1, m2, rfl, hd1, hEv, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨m1, r, rfl, hd1, hE g cs ys m1 hEv, rfl⟩
  | _, _, _, _, .callTable _ hidx hargs hk, hG, hD, _, _, m, hd,
      ⟨f, hf, P, E, hG1, hP, hE⟩ => by
    have hie := drDiagV_eq hG hidx; have hae := drDiagV_trel hG hargs
    refine ⟨f, hie ▸ hf, fun v m' => (P v ⋆ Eq r) m', fun g cs ys m' => (E g cs ys ⋆ Eq r) m',
      hae ▸ hΓ f _ _ _ m P E hd hG1, ?_, ?_⟩
    · intro v m' hm'
      obtain ⟨m1, m2, rfl, hd1, hPv, rfl⟩ := sep_iff.mp hm'
      exact dr_wpRoInd_roFrame_aux hΓ (hk v v) (drDiagV_zip v hG) hD hd1 (hP v m1 hPv)
    · intro g cs ys m' hm'
      obtain ⟨m1, m2, rfl, hd1, hEv, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨m1, r, rfl, hd1, hE g cs ys m1 hEv, rfl⟩
  | _, _, _, _, .callInd _ _ _, _, _, _, _, _, _, ⟨_, _, hf, _, _⟩ => False.elim hf
  | _, _, _, _, .stackalloc _ _ hbody hk, hG, hD, _, X, m, hd, ⟨hok, h⟩ => by
    refine ⟨hok, fun p bs hal hlen hdRo m_all hmAll done hdone => ?_⟩
    obtain ⟨m1, m2, rfl, hd1, hEq1, hR1⟩ := sep_iff.mp hmAll
    subst hEq1; have hM2 : m2 = bs.At p := hR1.symm; subst hM2
    have hd_pr : (bs.At p).inter r = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      exact dr_mem_inter_empty_iff.mp hd1 a
        (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr ha2) ha1
    have hd_pm : m.inter (bs.At p) = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      exact dr_mem_inter_empty_iff.mp hd1 a
        (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha1) ha2
    have hd_mr : (m.union (bs.At p)).inter r = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha1
      rcases ha1 with h1 | h2
      · exact dr_mem_inter_empty_iff.mp hd a h1 ha2
      · exact dr_mem_inter_empty_iff.mp hd_pr a h2 ha2
    have hdRoR : (bs.At p).inter (ro.mem.union r) = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha2
      rcases ha2 with h1 | h2
      · exact dr_mem_inter_empty_iff.mp hdRo a ha1 h1
      · exact dr_mem_inter_empty_iff.mp hd_pr a ha1 h2
    have hu_eq : (m.union r).union (bs.At p) = (m.union (bs.At p)).union r := by
      apply ExtHashMap.ext_getElem?; intro k
      simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      by_cases hk2 : k ∈ bs.At p
      · have hkr : r[k]? = none :=
          ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hd_pr k hk2 h)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hk2)
        simp [hv, hkr]
      · rw [ExtHashMap.getElem?_eq_none hk2, Option.none_or, Option.none_or]
    have hD1 : drFrameD r [⟨_, fun res m' => m'.inter r = ∅ → done res (m'.union r), done⟩] :=
      fun q hq => by rcases List.mem_singleton.mp hq; rfl
    rw [hu_eq]
    refine wpRoInd_mono
      (fun vs m_out hm' => by
        obtain ⟨m1, m2, hu', hd1', ⟨m', hm1', hQ⟩, h2r⟩ := sep_iff.mp hm'
        subst h2r
        obtain ⟨mA, mB, huA, hdAB, hEqA, hReg⟩ := sep_iff.mp hm1'
        have hdAr : mA.inter r = ∅ := by
          rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
          exact dr_mem_inter_empty_iff.mp hd1' a
            (by rw [← huA, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha1) ha2
        have hdBr : mB.inter r = ∅ := by
          rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
          exact dr_mem_inter_empty_iff.mp hd1' a
            (by rw [← huA, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr ha1) ha2
        have hdABr : (mA.union r).inter mB = ∅ := by
          rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
          rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha1
          rcases ha1 with h1 | h2
          · exact dr_mem_inter_empty_iff.mp hdAB a h1 ha2
          · exact dr_mem_inter_empty_iff.mp hdBr a ha2 h2
        have huOut : (mA.union r).union mB = m_out := by
          rw [← hu', ← huA]; apply ExtHashMap.ext_getElem?; intro k
          simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
          by_cases hkB : k ∈ mB
          · have hkr : r[k]? = none :=
              ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hdBr k hkB h)
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
              (ExtHashMap.mem_iff_isSome_getElem?.mp hkB)
            simp [hv, hkr]
          · rw [ExtHashMap.getElem?_eq_none hkB, Option.none_or, Option.none_or]
        exact ⟨mA.union r, sep_iff.mpr ⟨mA.union r, mB, huOut, hdABr, rfl, hReg⟩,
          sep_iff.mpr ⟨mA, r, rfl, hdAr, hEqA ▸ hQ, rfl⟩⟩)
      (fun g cs xs m_out hx => by
        have hx' : ((X g cs xs ⋆ region p _) ⋆ Eq r) m_out := hx
        exact (by fperm hx' : ((X g cs xs ⋆ Eq r) ⋆ region p _) m_out)) _ _
      (dr_wpRoInd_roFrame_aux hΓ
        (hbody p p (fun res m' => m'.inter r = ∅ → done res (m'.union r)) done)
        (fun q hq => (List.mem_cons.mp hq).elim (by rintro rfl; rfl) (hG q)) hD1 hd_mr
        (h p bs hal hlen hdRoR (m.union (bs.At p)) (sep_iff.mpr ⟨m, bs.At p, rfl, hd_pm, rfl, rfl⟩)
          (fun res m' => m'.inter r = ∅ → done res (m'.union r)) ?_))
    intro res m_out ⟨m', hm', hkr⟩ hdOut
    obtain ⟨mA, mB, rfl, hdAB, hEqA, hReg⟩ := sep_iff.mp hm'
    have hdAr : mA.inter r = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      exact dr_mem_inter_empty_iff.mp hdOut a
        (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha1) ha2
    have hdBr : mB.inter r = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      exact dr_mem_inter_empty_iff.mp hdOut a
        (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr ha1) ha2
    have hdABr : (mA.union r).inter mB = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha1
      rcases ha1 with h1 | h2
      · exact dr_mem_inter_empty_iff.mp hdAB a h1 ha2
      · exact dr_mem_inter_empty_iff.mp hdBr a ha2 h2
    have huOut : (mA.union mB).union r = (mA.union r).union mB := by
      apply ExtHashMap.ext_getElem?; intro k
      simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      by_cases hkB : k ∈ mB
      · have hkr : r[k]? = none :=
          ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hdBr k hkB h)
        rw [hkr, Option.none_or]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hkB)
        simp [hv]
      · rw [ExtHashMap.getElem?_eq_none hkB, Option.none_or, Option.none_or]
    rw [huOut]
    exact hdone res ((mA.union r).union mB) ⟨mA.union r,
      sep_iff.mpr ⟨mA.union r, mB, rfl, hdABr, rfl, hReg⟩,
      dr_wpRoInd_roFrame_aux hΓ (hk res res) (drDiagV_zip res hG) hD hdAr (hEqA ▸ hkr)⟩
  | _, _, _, _, .jnz hc ht he, hG, hD, _, _, _, hd, ⟨htw, hew⟩ => by
    have hce := drDiagV_eq hG hc
    exact ⟨fun c => dr_wpRoInd_roFrame_aux hΓ ht hG hD hd (htw (hce ▸ c)),
      fun c => dr_wpRoInd_roFrame_aux hΓ he hG hD hd (hew (hce ▸ c))⟩
  | _, _, _, _, .jump hj hargs, hG, hD, _, _, _, hd, h => by
    have hJe := hD _ hj; dsimp only at hJe
    have hae := drDiagV_trel hG hargs
    dsimp only [wpRoInd] at h ⊢; rw [hJe, hae] at h; exact h hd
  | _, _, _, _, .ret hvs, hG, _, _, _, m, hd, h => by
    have hve := drDiagV_trel hG hvs
    dsimp only [wpRoInd] at h ⊢; rw [← hve]
    exact sep_iff.mpr ⟨m, r, rfl, hd, h, rfl⟩
  | _, _, _, _, .exit _ hargs, hG, _, _, _, m, hd, h => by
    have hae := drDiagV_trel hG hargs
    dsimp only [wpRoInd] at h ⊢; rw [← hae]
    exact sep_iff.mpr ⟨m, r, rfl, hd, h, rfl⟩
  | _, _, _, _, .hlt, _, _, _, _, _, _, h => False.elim h
  | _, _, _, _, .group hbs hk, hG, hD, Q, X, m, hd, h => by
    intro Js hc
    have hD' := drFrameD_zip r Js hD
    have hcl := dr_closedRoInd_roFrame_aux hΓ (hbs (drFrameConts r Js) Js) hG hD' hc
    exact dr_wpRoInd_roFrame_aux hΓ (hk (drFrameConts r Js) Js) hG hD' hd
      (h (drFrameConts r Js) hcl)

private theorem dr_closedRoInd_roFrame_aux {ro : RoState} {r : Mem 64} {Γ₁ Γ₂ : Env} {rs : List Ty}
    (hΓ : ∀ f as' bs' args m₁ P E, m₁.inter r = ∅ →
      Γ₁ f as' bs' args m₁ P E →
      Γ₂ f as' bs' args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m')
        (fun g cs xs m' => (E g cs xs ⋆ Eq r) m')) :
    ∀ {G : Ctx Val Val} {D : Ctx Cont Cont} {sig : List (List Ty)}
      {bs₁ bs₂ : Blocks Val Cont rs sig} {Q : Post rs} {X : XPost} {Js : Tup Cont sig},
      WfB G D bs₁ bs₂ → (∀ p ∈ G, p.2.1 = p.2.2) → drFrameD r D →
      ClosedRoInd ro Γ₂ sfBotCodeSpec (fun vs m' => (Q vs ⋆ Eq r) m')
        (fun g cs xs m' => (X g cs xs ⋆ Eq r) m') bs₂ Js →
      ClosedRoInd { ro with mem := ro.mem.union r } Γ₁ sfBotCodeSpec Q X bs₁ (drFrameConts r Js)
  | _, _, [], .nil, .nil, _, _, (), .nil, _, _, _ => trivial
  | _, _, _ :: _, .cons _ _, .cons _ _, _, _, (_, _), .cons hb hbs, hG, hD, hc => by
    unfold ClosedRoInd at hc ⊢
    exact ⟨fun xs m₁ hwp hd1 => hc.1 xs (m₁.union r)
        (dr_wpRoInd_roFrame_aux hΓ (hb xs xs) (drDiagV_zip xs hG) hD hd1 hwp),
     dr_closedRoInd_roFrame_aux hΓ hbs hG hD hc.2⟩
end

private theorem dr_wpRoInd_roFrame_bot {ro : RoState} {r : Mem 64} {Γ₁ Γ₂ : Env}
    {as rs : List Ty}
    (hΓ : ∀ f as' bs' args m₁ P E, m₁.inter r = ∅ →
      Γ₁ f as' bs' args m₁ P E →
      Γ₂ f as' bs' args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m')
        (fun g cs xs m' => (E g cs xs ⋆ Eq r) m'))
    {fn : Func as rs} (hwf : fn.Wf) {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (hd : m.inter r = ∅)
    (hwp : Func.wpRoInd { ro with mem := ro.mem.union r } Γ₁ sfBotCodeSpec fn xs m Q X) :
    Func.wpRoInd ro Γ₂ sfBotCodeSpec fn xs (m.union r)
      (fun vs m' => (Q vs ⋆ Eq r) m')
      (fun g cs xs m' => (X g cs xs ⋆ Eq r) m') :=
  dr_wpRoInd_roFrame_aux hΓ (hwf Val Val Cont Cont xs xs)
    (by simpa using drDiagV_zip (G := []) xs (fun _ h => nomatch h))
    (fun _ h => nomatch h) hd hwp

private theorem dr_sfCanonΓL1_roFrame (ro : RoState) (r : Mem 64) :
    ∀ g a b xs m₁ P E, m₁.inter r = ∅ →
      sfCanonΓL1 lkSfRtLiveMod { ro with mem := ro.mem.union r } g a b xs m₁ P E →
      sfCanonΓL1 lkSfRtLiveMod ro g a b xs (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m')
        (fun h cs ys m' => (E h cs ys ⋆ Eq r) m') := by
  unfold sfCanonΓL1
  have hwf : ∀ f ∈ lkSfRtLiveMod.fns, f.Wf := lkSfRtLive_fns_wf
  generalize lkSfRtLiveMod.fns = fns at hwf ⊢
  have aux : ∀ (fs : List Fn) (Γ₁ Γ₂ : Env), (∀ f ∈ fs, f.Wf) →
      (∀ g a b xs m₁ P E E', m₁.inter r = ∅ → Γ₁ g a b xs m₁ P E →
        Γ₂ g a b xs (m₁.union r) (fun vs m' => (P vs ⋆ Eq r) m') E') →
      ∀ g a b xs m₁ P E E', m₁.inter r = ∅ →
        foldFnEnv { ro with mem := ro.mem.union r } sfBotCodeSpec Γ₁ fs g a b xs m₁ P E →
        foldFnEnv ro sfBotCodeSpec Γ₂ fs g a b xs (m₁.union r)
          (fun vs m' => (P vs ⋆ Eq r) m') E' := by
    intro fs; induction fs with
    | nil =>
      intro Γ₁ Γ₂ _ hΓ g a b xs m₁ P E E' hd h
      dsimp only [foldFnEnv] at h ⊢; exact hΓ g a b xs m₁ P _ _ hd h
    | cons fn rest ih =>
      intro Γ₁ Γ₂ hwf' hΓ
      apply ih _ _ (fun f hf => hwf' f (List.mem_cons_of_mem _ hf))
      intro g a b xs m₁ P E E' hd h
      dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = fn.name
      · rw [ite_eq_left hnm] at h ⊢
        rcases h with ⟨ha, hr, hwp⟩
        refine ⟨ha, hr, wpRoInd_mono (fun v m' hm' => by subst hr; exact hm')
          (fun _ _ _ _ hm' => by obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp hm'; exact hf.elim)
          _ _ (dr_wpRoInd_roFrame_bot (fun f a' b' ys m' P' E1 hd' h1 =>
            hΓ f a' b' ys m' P' E1 _ hd' h1) (hwf' fn List.mem_cons_self) hd hwp)⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hΓ g a b xs m₁ P _ _ hd h
  intro g a b xs m₁ P E hd h
  exact aux fns _ _ hwf (fun _ _ _ _ _ _ _ _ _ h0 => h0.elim) g a b xs m₁ P E _ hd h

/-! ## 3. Topological `drRoLiftedEnv` Lifts for All `13` Cursor Decoder Helpers -/

/-- Lift a closed sub-module function into `drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)`. -/
public theorem dr_roLifted_of_sub_xf {ro : RoState}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn}
    (hSub : List.Sublist (callees ++ [f]) lkSfRtLiveMod.fns)
    (hwf : f.Wf) (hcalls : f.callsOk (callees.map Fn.sig) [])
    (hnotM : f.name ≠ "c0_mheap_malloc") (hnotS : f.name ≠ "lk_alloc_string")
    (hnotA : f.name ≠ "lk_sf_alloc_zero_u64s")
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hstep : ∀ xs m_mut Q, m_mut.inter ro.mem = ∅ →
      drCallPreGuard ro.mem f.name f.as xs (m_mut.union ro.mem) →
      S xs (m_mut.union ro.mem) Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (sfCanonΓL1 lkSfRtLiveMod ro) sfBotCodeSpec f.body xs m_mut
        (fun r m' => m'.inter ro.mem = ∅ ∧ Q r (m'.union ro.mem))
        (fun _ _ _ _ => False)) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has f.name S := by
  let S_L1 : Spec f.as f.rs := fun xs m_mut Q' _ =>
    m_mut.inter ro.mem = ∅ ∧
    ∃ Q, drCallPreGuard ro.mem f.name f.as xs (m_mut.union ro.mem) ∧
      S xs (m_mut.union ro.mem) Q (fun _ _ _ _ => False) ∧
      ∀ r m', m'.inter ro.mem = ∅ → Q r (m'.union ro.mem) → Q' r m'
  have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S_L1 :=
    dr_sfCanonΓL1_has_of_sub_wpRoInd ro hnd hSub hwf hcalls
      (fun _ _ _ _ _ h => h)
      fun xs m_mut Q' ⟨hd, Q, hpre, hs, himp⟩ =>
        wpRoInd_mono (fun r m' ⟨hd', hq⟩ => himp r m' hd' hq)
          (fun _ _ _ _ hf => hf.elim) _ m_mut (hstep xs m_mut Q hd hpre hs)
  intro xs m_full Q X hs hpre m_mut hmEq hd
  subst hmEq
  have hG : ∀ r, drCallAllocGuard ro.mem f.name f.as f.rs xs r := fun _ =>
    ⟨fun h => absurd h hnotM, fun h => absurd h hnotS, fun h => absurd h hnotA⟩
  exact hL1 xs m_mut _ (fun _ _ _ _ => False)
    ⟨hd, Q, hpre, hxf xs _ Q X _ hs, fun r m' hd' hq => ⟨hd', hG r, hq⟩⟩

private theorem dr_roLifted_cur_u8 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_cur_u8" univCurU8Spec := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_cur_u8) (callees := []) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_cur_u8_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨c, ⟨⟩⟩ m_mut Q hd hpre ⟨buf, bs, pos, err, pad, R, hpos, hfit, hm, hk⟩
  have hcRo : drNotInRo ro.mem c 32 := hpre.1 (Or.inl rfl) rfl
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm (fun _ => dr_disj_of_cursor_notInRo hcRo)
  have hwp := univ_cur_u8_wp (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)) (c, ())
    (m_mut.union ro.mem) (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m')
    (fun _ _ _ _ => False)
    ⟨buf, bs, pos, err, pad, Eq mRest, hpos, hfit, hmSplit,
      fun b pos' err' m' h1 hm' h2 h3 =>
        sep_mono (fun m1 ⟨hm1, hd1⟩ =>
          hk b pos' err' (m1.union ro.mem) h1 (hRej _ m1 hm1 hd1) h2 h3)
          (hToRo _ m' hm' (fun _ _ => dr_bytes_det))⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_cur_u8_wf hd hwp (dr_nb_cur_u8 hcRo dr_ro_sub_union))

/-- `drRoLiftedEnv` lift of `lk_sf_cur_u32`. -/
public theorem dr_roLifted_cur_u32 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_cur_u32" univCurU32Spec := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_cur_u32) (callees := []) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_cur_u32_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨c, ⟨⟩⟩ m_mut Q hd hpre ⟨buf, bs, pos, err, pad, R, hpos, hfit, hm, hk⟩
  have hcRo : drNotInRo ro.mem c 32 := hpre.1 (Or.inr (Or.inl rfl)) rfl
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm (fun _ => dr_disj_of_cursor_notInRo hcRo)
  have hwp := univ_cur_u32_wp (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)) (c, ())
    (m_mut.union ro.mem) (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m')
    (fun _ _ _ _ => False)
    ⟨buf, bs, pos, err, pad, Eq mRest, hpos, hfit, hmSplit,
      fun b pos' err' m' h1 hm' h2 h3 =>
        sep_mono (fun m1 ⟨hm1, hd1⟩ =>
          hk b pos' err' (m1.union ro.mem) h1 (hRej _ m1 hm1 hd1) h2 h3)
          (hToRo _ m' hm' (fun _ _ => dr_bytes_det))⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_cur_u32_wf hd hwp (dr_nb_cur_u32 hcRo dr_ro_sub_union))

/-- `drRoLiftedEnv` lift of `lk_sf_cur_u64`. -/
public theorem dr_roLifted_cur_u64 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_cur_u64" univCurU64Spec := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_cur_u64) (callees := []) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_cur_u64_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨c, ⟨⟩⟩ m_mut Q hd hpre ⟨buf, bs, pos, err, pad, R, hpos, hfit, hm, hk⟩
  have hcRo : drNotInRo ro.mem c 32 := hpre.1 (Or.inr (Or.inr rfl)) rfl
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm (fun _ => dr_disj_of_cursor_notInRo hcRo)
  have hwp := univ_cur_u64_wp (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)) (c, ())
    (m_mut.union ro.mem) (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m')
    (fun _ _ _ _ => False)
    ⟨buf, bs, pos, err, pad, Eq mRest, hpos, hfit, hmSplit,
      fun b pos' err' m' h1 hm' h2 h3 =>
        sep_mono (fun m1 ⟨hm1, hd1⟩ =>
          hk b pos' err' (m1.union ro.mem) h1 (hRej _ m1 hm1 hd1) h2 h3)
          (hToRo _ m' hm' (fun _ _ => dr_bytes_det))⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_cur_u64_wf hd hwp (dr_nb_cur_u64 hcRo dr_ro_sub_union))

private theorem dr_roLifted_dec_string (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_string"
      (univDecStringSpec (lkDecodeModelRo ro.mem)) := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_string)
    (callees := [lk_alloc_string, lk_sf_cur_u32]) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_dec_string_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, ⟨⟩⟩ m_mut Q hd hpre ⟨buf, bs, pos, err, pad, st, roots, R, hpos, hfit, hm, hk⟩
  have hcRo : drNotInRo ro.mem c 32 := hpre.2.1 (Or.inl rfl) rfl
  have hm0 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err pad) ⋆
      bytes buf bs ⋆ R) (m_mut.union ro.mem) := by fperm hm
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm0 (fun _ => dr_disj_of_sep (fun _ h => h.2)
      (fun _ => dr_disj_of_cursor_notInRo hcRo))
  have hB := dr_roLiftedEnv_decodeBaseSpecs ro hnd
  have hwp := lk_sf_dec_string_univ_wp (lkDecodeModelRo ro.mem)
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)) (dr_roLifted_cur_u32 ro hnd) hB.hAllocStr
    (rt, c, ()) (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
    ⟨buf, bs, pos, err, pad, st, roots, Eq mRest, hpos, hfit, by fperm hmSplit,
      fun s pos' err' st' ex m' h1 h2 hm' h3 =>
        dr_sep_mono_left
          (hToRo ((lkDecodeModelRo ro.mem).inv rt st' (bagAdd ex roots) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad)
            m' (by fperm hm') (fun _ _ => dr_bytes_det))
          (fun m1 ⟨hm1, hd1⟩ => hk s pos' err' st' ex (m1.union ro.mem) h1 h2
            (by have h := hRej _ m1 hm1 hd1; fperm h) h3)⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_dec_string_wf hd hwp
      (dr_nb_dec_string hcRo dr_ro_sub_union))

private theorem dr_roLifted_dec_idx_list (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_idx_list"
      (univDecIdxListSpec (lkDecodeModelRo ro.mem)) := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_idx_list)
    (callees := [lk_inc, lk_dec, lk_list_nil, lk_list_cons, lk_sf_cur_u32]) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_dec_idx_list_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, tbl, tlen, ⟨⟩⟩ m_mut Q hd hpre
    ⟨α, tE, tL, buf, bs, pos, err, pad, st, ptrs, tVals, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, hm, hk⟩
  have hcRo : drNotInRo ro.mem c 32 := hpre.2.2.1 rfl rfl
  have hm0 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err pad) ⋆
      (bytes buf bs ⋆ array64 tbl ptrs) ⋆ R) (m_mut.union ro.mem) := by fperm hm
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm0 (fun _ => dr_disj_of_sep (fun _ h => h.2)
      (fun _ => dr_disj_of_cursor_notInRo hcRo))
  have hB := dr_roLiftedEnv_decodeBaseSpecs ro hnd
  have hwp := lk_sf_dec_idx_list_univ_wp (lkDecodeModelRo ro.mem)
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro))
    (dr_roLifted_cur_u32 ro hnd) hB.hListNil hB.hInc hB.hDec hB.hListCons
    (rt, c, tbl, tlen, ()) (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
    ⟨α, tE, tL, buf, bs, pos, err, pad, st, ptrs, tVals, roots, Eq mRest,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, by fperm hmSplit,
      fun res pos' err' st' ex m' a b hm' d =>
        dr_sep_mono_left
          (hToRo ((lkDecodeModelRo ro.mem).inv rt st' (bagAdd ex roots) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad)
            m' (by fperm hm')
            (fun _ _ => dr_sep_det (fun _ _ => dr_bytes_det) (fun _ _ => dr_array64_det)))
          (fun m1 ⟨hm1, hd1⟩ => hk res pos' err' st' ex (m1.union ro.mem) a b
            (by have h := hRej _ m1 hm1 hd1; fperm h) d)⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_dec_idx_list_wf hd hwp
      (dr_nb_dec_idx_list hcRo dr_ro_sub_union))

private theorem dr_roLifted_dec_hints (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_hints"
      (univDecHintsSpec (lkDecodeModelRo ro.mem)) := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_hints)
    (callees := [lk_rh_opaque, lk_rh_abbrev, lk_rh_mk_regular, lk_sf_cur_u8, lk_sf_cur_u32]) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_dec_hints_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, ⟨⟩⟩ m_mut Q hd hpre ⟨buf, bs, pos, pad, st, roots, R, hpos, hfit, hm, hk⟩
  have hcRo : drNotInRo ro.mem c 32 := hpre.2.1 (Or.inr (Or.inr rfl)) rfl
  have hm0 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad) ⋆
      bytes buf bs ⋆ R) (m_mut.union ro.mem) := by fperm hm
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm0 (fun _ => dr_disj_of_sep (fun _ h => h.2)
      (fun _ => dr_disj_of_cursor_notInRo hcRo))
  have hB := dr_roLiftedEnv_decodeBaseSpecs ro hnd
  have hwp := lk_sf_dec_hints_univ_wp (lkDecodeModelRo ro.mem)
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro))
    (dr_roLifted_cur_u8 ro hnd) (dr_roLifted_cur_u32 ro hnd) hB
    (rt, c, ()) (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
    ⟨buf, bs, pos, pad, st, roots, Eq mRest, hpos, hfit, by fperm hmSplit,
      fun h pos' err' st' ex m' a b hm' d =>
        dr_sep_mono_left
          (hToRo ((lkDecodeModelRo ro.mem).inv rt st' (bagAdd ex roots) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad)
            m' (by fperm hm') (fun _ _ => dr_bytes_det))
          (fun m1 ⟨hm1, hd1⟩ => hk h pos' err' st' ex (m1.union ro.mem) a b
            (by have hr := hRej _ m1 hm1 hd1; fperm hr) d)⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_dec_hints_wf hd hwp
      (dr_nb_dec_hints hcRo dr_ro_sub_union))

private theorem dr_roLifted_dec_nat_limbs_expr (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_nat_limbs_expr"
      (univDecNatLimbsExprSpec (lkDecodeModelRo ro.mem)) := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_nat_limbs_expr)
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_alloc_mpz_limbs, lk_lit_mk_nat,
      lk_expr_mk_lit, lk_sf_cur_u32, lk_sf_cur_u64]) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_dec_nat_limbs_expr_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, ⟨⟩⟩ m_mut Q hd hpre ⟨buf, bs, pos, pad, st, roots, R, hpos, hfit, hm, hk⟩
  have hcRo : drNotInRo ro.mem c 32 := hpre.2.1 (Or.inr (Or.inl rfl)) rfl
  have hm0 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad) ⋆
      bytes buf bs ⋆ R) (m_mut.union ro.mem) := by fperm hm
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm0 (fun _ => dr_disj_of_sep (fun _ h => h.2)
      (fun _ => dr_disj_of_cursor_notInRo hcRo))
  have hB := dr_roLiftedEnv_decodeBaseSpecs ro hnd
  have hwp := lk_sf_dec_nat_limbs_expr_univ_wp (lkDecodeModelRo ro.mem)
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro))
    (dr_roLifted_cur_u32 ro hnd) (dr_roLifted_cur_u64 ro hnd) hB
    (rt, c, ()) (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
    ⟨buf, bs, pos, pad, st, roots, Eq mRest, hpos, hfit, by fperm hmSplit,
      fun ex pos' err' st' extra m' a b hm' d =>
        dr_sep_mono_left
          (hToRo ((lkDecodeModelRo ro.mem).inv rt st' (bagAdd extra roots) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad)
            m' (by fperm hm') (fun _ _ => dr_bytes_det))
          (fun m1 ⟨hm1, hd1⟩ => hk ex pos' err' st' extra (m1.union ro.mem) a b
            (by have hr := hRej _ m1 hm1 hd1; fperm hr) d)⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_dec_nat_limbs_expr_wf hd hwp
      (dr_nb_dec_nat_limbs_expr hcRo dr_ro_sub_union))

/-- `drRoLiftedEnv` lift of `lk_sf_dec_names`. -/
public theorem dr_roLifted_dec_names (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_names"
      (univDecNamesSpec (lkDecodeModelRo ro.mem)) := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_names)
    (callees := [lk_inc, lk_nat_from_u64, lk_name_anon, lk_name_mk_str, lk_name_mk_num,
      lk_sf_cur_u8, lk_sf_cur_u32, lk_sf_cur_u64, lk_sf_dec_string]) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_dec_names_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, namesPtr, numNames, ⟨⟩⟩ m_mut Q hd hpre
    ⟨buf, bs, pos, pad, st, rest, R, hpos, hfit, hfit8, hm, hk⟩
  have ⟨hcRo, hnRo⟩ := hpre.2.2.2.1 rfl rfl
  have hm0 : (((lkDecodeModelRo ro.mem).inv rt st rest ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
      array64 namesPtr (List.replicate numNames.toNat 0#64)) ⋆
      bytes buf bs ⋆ R) (m_mut.union ro.mem) := by fperm hm
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm0
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep (fun _ h => h.2) (fun _ => dr_disj_of_cursor_notInRo hcRo))
        (fun _ => dr_disj_of_array64_notInRo (by rw [List.length_replicate]; exact hnRo)))
  have hB := dr_roLiftedEnv_decodeBaseSpecs ro hnd
  have hwp := lk_sf_dec_names_univ_wp (lkDecodeModelRo ro.mem)
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro))
    (dr_roLifted_cur_u8 ro hnd) (dr_roLifted_cur_u32 ro hnd) (dr_roLifted_cur_u64 ro hnd)
    (dr_roLifted_dec_string ro hnd) hB
    (rt, c, namesPtr, numNames, ()) (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
    ⟨buf, bs, pos, pad, st, rest, Eq mRest, hpos, hfit, hfit8, by fperm hmSplit,
      fun ok pos' err' st' ptrs' ex m' a b c' hm' d =>
        dr_sep_mono_left
          (hToRo ((lkDecodeModelRo ro.mem).inv rt st'
              (bagAdd ex (bagAdd (bagOfNzList ptrs') rest)) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
            array64 namesPtr ptrs') m' (by fperm hm') (fun _ _ => dr_bytes_det))
          (fun m1 ⟨hm1, hd1⟩ => hk ok pos' err' st' ptrs' ex (m1.union ro.mem) a b c'
            (by have hr := hRej _ m1 hm1 hd1; fperm hr) d)⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_dec_names_wf hd hwp
      (dr_nb_dec_names hcRo hnRo dr_ro_sub_union))

private theorem dr_roLifted_dec_expr_one (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_expr_one"
      (univDecExprOneSpec (lkDecodeModelRo ro.mem)) := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_expr_one)
    (callees := [lk_inc, lk_nat_from_u64, lk_list_nil, lk_lit_mk_nat, lk_lit_mk_str,
      lk_expr_mk_bvar, lk_expr_mk_sort, lk_expr_mk_const, lk_expr_mk_app, lk_expr_mk_lam,
      lk_expr_mk_forall, lk_expr_mk_let, lk_expr_mk_lit, lk_expr_mk_mdata, lk_expr_mk_proj,
      lk_sf_cur_u8, lk_sf_cur_u32, lk_sf_cur_u64, lk_sf_dec_string, lk_sf_dec_idx_list,
      lk_sf_dec_nat_limbs_expr]) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_dec_expr_one_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, tbl, curI, ⟨⟩⟩ m_mut Q hd hpre
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hm, hk⟩
  have hcRo : drNotInRo ro.mem c 32 := hpre.2.2.2.2.2.1 rfl rfl
  let B := bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
    array64 np nps ⋆ array64 lp lps ⋆ array64 ep eps
  have hBdet : ∀ m1 m2, B m1 → B m2 → m1 = m2 := fun _ _ =>
    dr_sep_det (fun _ _ => dr_sep_det (fun _ _ => dr_sep_det
      (fun _ _ => dr_sep_det (fun _ _ => dr_bytes_det) (fun _ _ => dr_decTables_det))
      (fun _ _ => dr_array64_det)) (fun _ _ => dr_array64_det)) (fun _ _ => dr_array64_det)
  have hm0 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad) ⋆ B ⋆ R)
      (m_mut.union ro.mem) := by dsimp only [B]; fperm hm
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm0 (fun _ => dr_disj_of_sep (fun _ h => h.2)
      (fun _ => dr_disj_of_cursor_notInRo hcRo))
  have hB := dr_roLiftedEnv_decodeBaseSpecs ro hnd
  have hwp := lk_sf_dec_expr_one_univ_wp (lkDecodeModelRo ro.mem)
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro))
    (dr_roLifted_cur_u8 ro hnd) (dr_roLifted_cur_u32 ro hnd) (dr_roLifted_cur_u64 ro hnd)
    (dr_roLifted_dec_string ro hnd) (dr_roLifted_dec_idx_list ro hnd)
    (dr_roLifted_dec_nat_limbs_expr ro hnd) hB
    (rt, c, tbl, curI, ()) (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, Eq mRest,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      by dsimp only [B] at hmSplit; fperm hmSplit,
      fun ex pos' err' st' extra m' a b hm' d =>
        dr_sep_mono_left
          (hToRo ((lkDecodeModelRo ro.mem).inv rt st' (bagAdd extra roots) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad)
            m' (by dsimp only [B]; fperm hm') hBdet)
          (fun m1 ⟨hm1, hd1⟩ => hk ex pos' err' st' extra (m1.union ro.mem) a b
            (by have hr := hRej _ m1 hm1 hd1; dsimp only [B] at hr; fperm hr) d)⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_dec_expr_one_wf hd hwp
      (dr_nb_dec_expr_one hcRo dr_ro_sub_union))

/-- `drRoLiftedEnv` lift of `lk_sf_dec_pin_one`. -/
public theorem dr_roLifted_dec_pin_one (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_pin_one"
      (univDecPinOneSpec (lkDecodeModelRo ro.mem)) := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_pin_one)
    (callees := [lk_inc, lk_dec, lk_nat_from_u64, lk_list_nil, lk_cval_mk, lk_defn_val_mk,
      lk_thm_val_mk,
      lk_quot_val_mk, lk_induct_val_mk, lk_induct_val_finish, lk_ctor_val_mk,
      lk_ctor_val_set_unsafe, lk_cinfo_mk_defn, lk_cinfo_mk_thm, lk_cinfo_mk_quot,
      lk_cinfo_mk_induct, lk_cinfo_mk_ctor, lk_sf_cur_u8, lk_sf_cur_u32, lk_sf_cur_u64,
      lk_sf_dec_idx_list, lk_sf_dec_hints]) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_dec_pin_one_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, tbl, out, ⟨⟩⟩ m_mut Q hd hpre
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, oNm, oCi, oResv, oPk, oPad,
     roots, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩
  have ⟨hcRo, hoRo⟩ := hpre.2.2.2.2.2.2.2.1 rfl rfl
  let B := bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 ep eps
  have hBdet : ∀ m1 m2, B m1 → B m2 → m1 = m2 := fun _ _ =>
    dr_sep_det (fun _ _ => dr_sep_det
      (fun _ _ => dr_sep_det (fun _ _ => dr_bytes_det) (fun _ _ => dr_decTables_det))
      (fun _ _ => dr_array64_det)) (fun _ _ => dr_array64_det)
  have hm0 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
      univPinEntryMem out oNm oCi oPk oPad oResv) ⋆ B ⋆ R) (m_mut.union ro.mem) := by
    dsimp only [B]; fperm hm
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm0
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep (fun _ h => h.2) (fun _ => dr_disj_of_cursor_notInRo hcRo))
        (fun _ => dr_disj_of_pinEntry_notInRo hoRo))
  have hB := dr_roLiftedEnv_decodeBaseSpecs ro hnd
  have hMV := dr_roLiftedEnv_decodeHelpers_and_modeV ro hnd
  have hwp := lk_sf_dec_pin_one_liveRo_wp ro.mem
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro))
    (dr_roLifted_cur_u8 ro hnd) (dr_roLifted_cur_u32 ro hnd) (dr_roLifted_cur_u64 ro hnd)
    (dr_roLifted_dec_idx_list ro hnd) (dr_roLifted_dec_hints ro hnd) hB
    hMV.2.2.2.2.1 hMV.2.2.2.2.2.2.2.2.2.2.1 hMV.2.2.2.2.2.2.2.2.2.2.2.1
    hMV.2.2.2.2.2.2.2.2.2.2.2.2.1 hMV.2.2.2.2.2.2.2.2.2.2.2.2.2
    hMV.2.2.2.2.2.1 hMV.2.2.2.2.2.2.1 hMV.2.2.2.2.2.2.2.1
    hMV.2.2.2.2.2.2.2.2.1 hMV.2.2.2.2.2.2.2.2.2.1
    (rt, c, tbl, out, ()) (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, oNm, oCi, oResv, oPk, oPad,
      roots, Eq mRest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      by dsimp only [B] at hmSplit; fperm hmSplit,
      fun ok pos' err' st' nm' ci' resv' pk' pad' ex m' a b hm' d1 d2 =>
        dr_sep_mono_left
          (hToRo ((lkDecodeModelRo ro.mem).inv rt st' (bagAdd ex roots) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
            univPinEntryMem out nm' ci' pk' pad' resv')
            m' (by dsimp only [B]; fperm hm') hBdet)
          (fun m1 ⟨hm1, hd1⟩ =>
            hk ok pos' err' st' nm' ci' resv' pk' pad' ex (m1.union ro.mem) a b
            (by have hr := hRej _ m1 hm1 hd1; dsimp only [B] at hr; fperm hr) d1 d2)⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBad_to_wpRoInd lk_sf_dec_pin_one_wf hd hwp
      (dr_nb_dec_pin_one hcRo hoRo dr_ro_sub_union))

private theorem dr_split_tbl_from_mut {roMem m_mut : Mem 64} {tbl np nn lp nl ep ne : BitVec 64}
    {P : Mem 64 → Prop} (hd : m_mut.inter roMem = ∅) (htblRo : drNotInRo roMem tbl 48)
    (hm : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ P) (m_mut.union roMem)) :
    ∃ m_tbl m_mut1 : Mem 64,
      lkSfDecTablesMem tbl np nn lp nl ep ne m_tbl ∧
      m_tbl.inter roMem = ∅ ∧ m_mut1.inter m_tbl = ∅ ∧ m_mut1.inter roMem = ∅ ∧
      m_mut1.union m_tbl = m_mut ∧
      m_mut1.union (roMem.union m_tbl) = m_mut.union roMem ∧
      P (m_mut1.union roMem) := by
  obtain ⟨m_tbl, mRest, hu, hdTR, hTbl, hP⟩ := sep_iff.mp hm
  have hTblRo : m_tbl.inter roMem = ∅ := dr_disj_of_decTables_notInRo htblRo hTbl
  let m_mut1 : Mem 64 := m_mut.filter fun k _ => decide (k ∉ m_tbl)
  have hd1T : m_mut1.inter m_tbl = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
    have hf := (ExtHashMap.mem_filter (m := m_mut) (f := fun k _ => decide (k ∉ m_tbl))).mp ha1
    simp [ha2] at hf
  have hd1Ro : m_mut1.inter roMem = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
    have hf := (ExtHashMap.mem_filter (m := m_mut) (f := fun k _ => decide (k ∉ m_tbl))).mp ha1
    exact dr_mem_inter_empty_iff.mp hd a hf.1 ha2
  have huMut : m_mut1.union m_tbl = m_mut := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hkt : k ∈ m_tbl
    · have hk1 : m_mut1[k]? = none :=
        ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hd1T k h hkt)
      rw [hk1, Option.or_none]
      have hkRo : roMem[k]? = none :=
        ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hTblRo k hkt h)
      have hEq := congrArg (·[k]?) hu
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.union_eq, ExtHashMap.getElem?_union, hkRo, Option.none_or] at hEq
      have hkR : mRest[k]? = none :=
        ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hdTR k hkt h)
      rw [hkR, Option.none_or] at hEq; exact hEq
    · rw [ExtHashMap.getElem?_eq_none hkt, Option.none_or, ExtHashMap.getElem?_filter]
      by_cases hkm : k ∈ m_mut
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hkm)
        simp [hv, hkt, ExtHashMap.getKey_eq]
      · simp [ExtHashMap.getElem?_eq_none hkm]
  have hRestEq : mRest = m_mut1.union roMem := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hkt : k ∈ m_tbl
    · rw [ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hdTR k hkt h),
          ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hd1T k h hkt),
          ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hTblRo k hkt h)]
      rfl
    · have hEq := congrArg (·[k]?) hu
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none hkt, Option.or_none,
          ← huMut, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none hkt, Option.none_or] at hEq
      exact hEq
  have huFull : m_mut1.union (roMem.union m_tbl) = m_mut.union roMem := by
    rw [← huMut]; apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hkt : k ∈ m_tbl
    · have hkRo : roMem[k]? = none :=
        ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hTblRo k hkt h)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hkt)
      simp [hv, hkRo]
    · rw [ExtHashMap.getElem?_eq_none hkt, Option.none_or, Option.none_or]
  exact ⟨m_tbl, m_mut1, hTbl, hTblRo, hd1T, hd1Ro, huMut, huFull, hRestEq ▸ hP⟩


/-! ## 4. Generalized `wpNoBadGen` Product Theorem & Remaining `3` Table-Framed Lifts -/

/-- Parametric call precondition guard predicate for `wpNoBadGen`. -/
public abbrev DrCallPreFn := Sym → (as : List Ty) → Tup Val as → Mem 64 → Prop
/-- Parametric call postcondition guard predicate for `wpNoBadGen`. -/
public abbrev DrCallPostFn :=
  Sym → (as bs : List Ty) → Tup Val as → Mem 64 → Tup Val bs → Mem 64 → Prop

/-- Parametric RO-lifted environment pairing `callPre`/`callPost` with `sfCanonΓL1`. -/
@[expose] public def drRoLiftedEnvGen (ro : RoState) (callPre : DrCallPreFn)
    (callPost : DrCallPostFn)
    (Γ_L1 : Env) : Env :=
  fun g a b xs m_full Q _ =>
    callPre g a xs m_full →
    ∀ m_mut, m_full = m_mut.union ro.mem → m_mut.inter ro.mem = ∅ →
      Γ_L1 g a b xs m_mut
        (fun r m' => m'.inter ro.mem = ∅ ∧ callPost g a b xs m_full r (m'.union ro.mem) ∧
          Q r (m'.union ro.mem))
        (fun _ _ _ _ => False)

mutual
/-- Parametric no-RO-store WP invariant parameterized by `callPre`/`callPost`. -/
@[expose] public def wpNoBadGen (roMem : Mem 64) (callPre : DrCallPreFn) (callPost : DrCallPostFn)
    {rs : List Ty} : Expr Val Cont rs → Mem 64 → Prop
  | .let_ op k, m => op.wp fun r => wpNoBadGen roMem callPre callPost (k r) m
  | .roAddr _ _, _ => True
  | .fnAddr _ _, _ => True
  | .load t a k, m => ∀ v, loadVal m t a.val = some v → wpNoBadGen roMem callPre callPost (k v) m
  | .store (t := t) v a k, m =>
      (∀ i < t.bytes, a.val + BitVec.ofNat 64 i ∉ roMem) ∧
      wpNoBadGen roMem callPre callPost k (storeMem m t a.val v.val)
  | .call f (as := as) (bs := bs) args k _, m =>
      callPre f as (vals args) m ∧
      ∀ (r : Tup Val bs) (m' : Mem 64),
        (∀ (a : BitVec 64) (b : UInt8), roMem[a]? = some b → m'[a]? = some b) →
        callPost f as bs (vals args) m r m' →
        wpNoBadGen roMem callPre callPost (k r) m'
  | .callTable _ _ _ _, _ => False
  | .callInd _ _ _, _ => True
  | .stackalloc _ _ _ _, _ => False
  | .jnz c t e, m =>
      (c.val = true → wpNoBadGen roMem callPre callPost t m) ∧
      (c.val = false → wpNoBadGen roMem callPre callPost e m)
  | .jump j args, m => j (vals args) m
  | .ret _, _ => True
  | .exit _ _, _ => True
  | .hlt, _ => True
  | .group bodies k, m =>
      ∃ Js, HoareNoBadGen roMem callPre callPost (bodies Js) Js ∧
        wpNoBadGen roMem callPre callPost (k Js) m

/-- Block-level Hoare lift of `wpNoBadGen`. -/
@[expose] public def HoareNoBadGen (roMem : Mem 64) (callPre : DrCallPreFn)
    (callPost : DrCallPostFn)
    {rs : List Ty} : {sig : List (List Ty)} → Blocks Val Cont rs sig → Tup Cont sig → Prop
  | [], .nil, () => True
  | _ :: _, .cons b bs, Js =>
      (∀ xs m, Js.1 xs m → wpNoBadGen roMem callPre callPost (b xs) m) ∧
      HoareNoBadGen roMem callPre callPost bs Js.2
end

private inductive DrGenCont3 : List Ty → Type
  | mk {ts : List Ty} (j1 j2 j3 : Cont ts) : DrGenCont3 ts

private def drGenWrapJs (roMem : Mem 64) :
    {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Tup Cont sig
  | [], (), () => ()
  | _ :: _, (j2, r2), (j3, r3) =>
    (fun xs m_full => ∀ m_mut, m_full = m_mut.union roMem → m_mut.inter roMem = ∅ →
        j2 xs m_full → j3 xs m_mut,
     drGenWrapJs roMem r2 r3)

private def drGenZipKey :
    {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Tup Cont sig → Tup DrGenCont3 sig
  | [], (), (), () => ()
  | _ :: _, (j1, r1), (j2, r2), (j3, r3) => (.mk j1 j2 j3, drGenZipKey r1 r2 r3)

private def DrGenD1 (D : Ctx DrGenCont3 Cont) : Prop :=
  ∀ p ∈ D, match p.2.1 with | .mk j1 _ _ => p.2.2 = j1

private def DrGenD2 (D : Ctx DrGenCont3 Cont) : Prop :=
  ∀ p ∈ D, match p.2.1 with | .mk _ j2 _ => p.2.2 = j2

private def DrGenD3 (roMem : Mem 64) (D : Ctx DrGenCont3 Cont) : Prop :=
  ∀ p ∈ D, match p.2.1 with
    | .mk j1 j2 j3 => p.2.2 = j3 ∧
        ∀ xs m_mut, m_mut.inter roMem = ∅ → j1 xs (m_mut.union roMem) →
          j2 xs (m_mut.union roMem) → j3 xs m_mut

private theorem drGenD1_zip {D : Ctx DrGenCont3 Cont} (hD : DrGenD1 D) :
    ∀ {sig : List (List Ty)} (j1 j2 j3 : Tup Cont sig),
      DrGenD1 (Tup.zip (drGenZipKey j1 j2 j3) j1 ++ D)
  | [], (), (), () => hD
  | _ :: _, (_, r1), (_, r2), (_, r3) => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'; · rfl
    · exact drGenD1_zip hD r1 r2 r3 p hp'

private theorem drGenD2_zip {D : Ctx DrGenCont3 Cont} (hD : DrGenD2 D) :
    ∀ {sig : List (List Ty)} (j1 j2 j3 : Tup Cont sig),
      DrGenD2 (Tup.zip (drGenZipKey j1 j2 j3) j2 ++ D)
  | [], (), (), () => hD
  | _ :: _, (_, r1), (_, r2), (_, r3) => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'; · rfl
    · exact drGenD2_zip hD r1 r2 r3 p hp'

private theorem drGenD3_zip {roMem : Mem 64} {D : Ctx DrGenCont3 Cont} (hD : DrGenD3 roMem D) :
    ∀ {sig : List (List Ty)} (j2 j3 : Tup Cont sig),
      DrGenD3 roMem (Tup.zip (drGenZipKey (drGenWrapJs roMem j2 j3) j2 j3) j3 ++ D)
  | [], (), () => hD
  | _ :: _, (_, r2), (_, r3) => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨rfl, fun xs m_mut hd h1 h2 => h1 m_mut rfl hd h2⟩
    · exact drGenD3_zip hD r2 r3 p hp'

private theorem dr_op_wp_conj {rs : List Ty} (op : Op Val rs) {p q : Tup Val rs → Prop}
    (hp : op.wp p) (hq : op.wp q) : op.wp (fun r => p r ∧ q r) := by
  cases op with
  | mk code args => exact OpCode.wp_conj code (vals args) hp hq

private theorem dr_storeOk_of_union {roMem m_mut : Mem 64} {t : Ty} {a : BitVec 64}
    (hok : storeOk (m_mut.union roMem) t a)
    (hnot : ∀ i < t.bytes, a + BitVec.ofNat 64 i ∉ roMem) : storeOk m_mut t a := by
  rcases hok with ⟨v, hv⟩
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hv
  rcases hv with ⟨bs, hbs, rfl⟩
  rw [mem_loadBytes_def] at hbs
  refine ⟨Int.ofBytes bs, ?_⟩
  rw [mem_loadInt_def, Option.map_eq_some_iff]
  refine ⟨bs, ?_, rfl⟩
  rw [mem_loadBytes_def]
  have hmap : List.map (fun i => (m_mut.union roMem)[a + BitVec.ofNat 64 i]?) (List.range t.bytes) =
      List.map (fun i => m_mut[a + BitVec.ofNat 64 i]?) (List.range t.bytes) := by
    apply List.map_congr_left; intro i hi
    have hnr := hnot i (List.mem_range.mp hi)
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hnr, Option.none_or]
  simp only [ExtHashMap.get?_eq_getElem?] at hbs ⊢
  rw [← hmap]; exact hbs

private theorem dr_eq_cancel_right {m1 m2 r : Mem 64}
    (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅) (hu : m1.union r = m2.union r) : m1 = m2 := by
  apply ExtHashMap.ext_getElem?; intro k
  by_cases hk : k ∈ r
  · rw [ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp h1 k h hk),
        ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp h2 k h hk)]
  · have hEqK : (m1.union r)[k]? = (m2.union r)[k]? := congrArg (·[k]?) hu
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hk, Option.none_or, Option.none_or] at hEqK
    exact hEqK

mutual
private theorem dr_wp_and_noBadGen_to_wpRo_aux {ro : RoState} {callPre : DrCallPreFn}
    {callPost : DrCallPostFn} {Γ_L1 : Env} {rs : List Ty} {Q : Post rs} :
    ∀ {G : Ctx Val Val} {D₁ D₂ D₃ : Ctx DrGenCont3 Cont}
      {eK : Expr Val DrGenCont3 rs} {e₁ e₂ e₃ : Expr Val Cont rs} {m_mut : Mem 64},
      Wf G D₁ eK e₁ → Wf G D₂ eK e₂ → Wf G D₃ eK e₃ →
      (∀ p ∈ G, p.2.1 = p.2.2) → DrGenD1 D₁ → DrGenD2 D₂ → DrGenD3 ro.mem D₃ →
      m_mut.inter ro.mem = ∅ →
      wp (drRoLiftedEnvGen ro callPre callPost Γ_L1) (fun v m' => (Q v ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) e₁ (m_mut.union ro.mem) →
      wpNoBadGen ro.mem callPre callPost e₂ (m_mut.union ro.mem) →
      wpRo ro Γ_L1 (fun v m' => Q v m' ∧ m'.inter ro.mem = ∅) (fun _ _ _ _ => False) e₃ m_mut := by
  intro G D₁ D₂ D₃ eK e₁ e₂ e₃ m_mut h1 h2 h3 hG hD1 hD2 hD3 hd hwp1 hnb2
  cases h1 with
  | let_ hop1 hk1 =>
    cases h2 with | let_ hop2 hk2 =>
    cases h3 with | let_ hop3 hk3 =>
    dsimp only [wp] at hwp1; dsimp only [wpNoBadGen] at hnb2; dsimp only [wpRo]
    have hw' := (drDiagV_op hG hop1 _).mpr hwp1
    have hn' := (drDiagV_op hG hop2 _).mpr hnb2
    exact (drDiagV_op hG hop3 _).mp (Op.wp_mono
      (fun r ⟨hw, hn⟩ => dr_wp_and_noBadGen_to_wpRo_aux (hk1 r r) (hk2 r r) (hk3 r r)
        (drDiagV_zip r hG) hD1 hD2 hD3 hd hw hn) (dr_op_wp_conj _ hw' hn'))
  | roAddr _ _ => exact False.elim hwp1
  | fnAddr _ _ => exact False.elim hwp1
  | load _ ha1 hk1 =>
    cases h2 with | load _ ha2 hk2 =>
    cases h3 with | load _ ha3 hk3 =>
    rcases hwp1 with ⟨v, hv, hkw1⟩
    rw [← drDiagV_eq hG ha1] at hv
    have hnb' := hnb2 v (by rw [← drDiagV_eq hG ha2]; exact hv)
    refine ⟨v, ?_, dr_wp_and_noBadGen_to_wpRo_aux (hk1 v v) (hk2 v v) (hk3 v v)
      (fun q hq => (List.mem_cons.mp hq).elim (by rintro rfl; rfl) (hG q))
      hD1 hD2 hD3 hd hkw1 hnb'⟩
    rw [roLoadMem_comm_of_disjoint hd, ← drDiagV_eq hG ha3]; exact hv
  | @store _ _ _ vK _ _ _ _ _ hv1 ha1 hk1 =>
    cases h2 with | store hv2 ha2 hk2 =>
    cases h3 with | store hv3 ha3 hk3 =>
    rcases hwp1 with ⟨hok1, hkw1⟩; rcases hnb2 with ⟨hnot2, hnb'⟩
    have haEq1 := drDiagV_eq hG ha1; have haEq2 := drDiagV_eq hG ha2
    have haEq3 := drDiagV_eq hG ha3
    have hvEq1 := drDiagV_eq hG hv1; have hvEq2 := drDiagV_eq hG hv2
    have hvEq3 := drDiagV_eq hG hv3
    rw [← haEq1] at hok1; rw [← haEq2] at hnot2
    have hokM : storeOk m_mut _ _ := dr_storeOk_of_union hok1 hnot2
    have hd' := storeMem_inter_eq_empty_of_disjoint hd (v := vK.val) hokM
    have hu' := storeMem_union_of_disjoint hd (v := vK.val) hokM
    rw [← haEq1, ← hvEq1, ← hu'] at hkw1; rw [← haEq2, ← hvEq2, ← hu'] at hnb'
    refine ⟨haEq3 ▸ hokM, ?_⟩
    rw [← haEq3, ← hvEq3]
    exact dr_wp_and_noBadGen_to_wpRo_aux hk1 hk2 hk3 hG hD1 hD2 hD3 hd' hkw1 hnb'
  | call f hargs1 hk1 =>
    cases h2 with | call _ hargs2 hk2 =>
    cases h3 with | call _ hargs3 hk3 =>
    rcases hwp1 with ⟨P₁, E₁, hG1, hP1, _⟩
    dsimp only [wpNoBadGen] at hnb2; rcases hnb2 with ⟨hpre2, hnbk2⟩
    have hA1 := drDiagV_trel hG hargs1
    have hA2 := drDiagV_trel hG hargs2
    have hA3 := drDiagV_trel hG hargs3
    have hL1 := hG1 (hA1 ▸ hA2.symm ▸ hpre2) m_mut rfl hd
    rw [← hA1] at hL1
    refine ⟨fun r m' => m'.inter ro.mem = ∅ ∧
        callPost f _ _ (vals _) (m_mut.union ro.mem) r (m'.union ro.mem) ∧
        P₁ r (m'.union ro.mem), fun _ _ _ _ => False, hA3 ▸ hL1, ?_, fun _ _ _ _ hf => hf.elim⟩
    intro r m' ⟨hd', hpost, hp1⟩
    exact dr_wp_and_noBadGen_to_wpRo_aux (hk1 r r) (hk2 r r) (hk3 r r)
      (drDiagV_zip r hG) hD1 hD2 hD3 hd' (hP1 r (m'.union ro.mem) hp1)
      (hnbk2 r (m'.union ro.mem) dr_ro_sub_union (hA2 ▸ hA3.symm ▸ hpost))
  | callTable _ _ _ _ => cases h2 with | callTable _ _ _ _ => exact False.elim hnb2
  | callInd _ _ _ => exact False.elim hwp1
  | stackalloc _ _ _ => cases h2 with | stackalloc _ _ _ => exact False.elim hnb2
  | jnz hc1 ht1 he1 =>
    cases h2 with | jnz hc2 ht2 he2 =>
    cases h3 with | jnz hc3 ht3 he3 =>
    have hcEq1 := drDiagV_eq hG hc1; have hcEq2 := drDiagV_eq hG hc2
    have hcEq3 := drDiagV_eq hG hc3
    exact ⟨fun c => dr_wp_and_noBadGen_to_wpRo_aux ht1 ht2 ht3 hG hD1 hD2 hD3 hd
        (hwp1.1 (hcEq1 ▸ hcEq3.symm ▸ c)) (hnb2.1 (hcEq2 ▸ hcEq3.symm ▸ c)),
      fun c => dr_wp_and_noBadGen_to_wpRo_aux he1 he2 he3 hG hD1 hD2 hD3 hd
        (hwp1.2 (hcEq1 ▸ hcEq3.symm ▸ c)) (hnb2.2 (hcEq2 ▸ hcEq3.symm ▸ c))⟩
  | jump hj1 hargs1 =>
    cases h2 with | jump hj2 hargs2 =>
    cases h3 with | jump hj3 hargs3 =>
    have h1eq := hD1 _ hj1; have h2eq := hD2 _ hj2; have ⟨h3eq, hrel⟩ := hD3 _ hj3
    dsimp only at h1eq h2eq h3eq hrel
    dsimp only [wp] at hwp1; dsimp only [wpNoBadGen] at hnb2; dsimp only [wpRo]
    rw [h1eq, ← drDiagV_trel hG hargs1] at hwp1
    rw [h2eq, ← drDiagV_trel hG hargs2] at hnb2
    rw [h3eq, ← drDiagV_trel hG hargs3]
    exact hrel _ m_mut hd hwp1 hnb2
  | ret hvs1 =>
    cases h2 with | ret _ =>
    cases h3 with | ret hvs3 =>
    dsimp only [wp] at hwp1; dsimp only [wpRo]
    rw [← drDiagV_trel hG hvs1] at hwp1; rw [← drDiagV_trel hG hvs3]
    obtain ⟨m1, m2, hu, hd12, hq1, rfl⟩ := sep_iff.mp hwp1
    have hmEq : m1 = m_mut := dr_eq_cancel_right hd12 hd hu
    exact ⟨hmEq ▸ hq1, hd⟩
  | exit _ _ => exact False.elim hwp1
  | hlt => exact False.elim hwp1
  | group hbs1 hk1 =>
    cases h2 with | group hbs2 hk2 =>
    cases h3 with | group hbs3 hk3 =>
    intro Js₃ hCl₃
    rcases hnb2 with ⟨Js₂, hHoare₂, hkNb₂⟩
    let Js₁ := drGenWrapJs ro.mem Js₂ Js₃
    let JsK := drGenZipKey Js₁ Js₂ Js₃
    have hD1' := drGenD1_zip hD1 Js₁ Js₂ Js₃
    have hD2' := drGenD2_zip hD2 Js₁ Js₂ Js₃
    have hD3' := drGenD3_zip hD3 Js₂ Js₃
    have hCl₁ : Closed (drRoLiftedEnvGen ro callPre callPost Γ_L1)
        (fun v m' => (Q v ⋆ Eq ro.mem) m') (fun _ _ _ _ => False) _ Js₁ :=
      dr_closed_wrapGen_aux (hbs1 JsK Js₁) (hbs2 JsK Js₂) (hbs3 JsK Js₃) hG hD1' hD2' hD3'
        hHoare₂ hCl₃
    exact dr_wp_and_noBadGen_to_wpRo_aux (hk1 JsK Js₁) (hk2 JsK Js₂) (hk3 JsK Js₃)
      hG hD1' hD2' hD3' hd (hwp1 Js₁ hCl₁) hkNb₂

private theorem dr_closed_wrapGen_aux {ro : RoState} {callPre : DrCallPreFn}
    {callPost : DrCallPostFn} {Γ_L1 : Env} {rs : List Ty} {Q : Post rs} :
    ∀ {G : Ctx Val Val} {D₁ D₂ D₃ : Ctx DrGenCont3 Cont} {sig : List (List Ty)}
      {bsK : Blocks Val DrGenCont3 rs sig} {bs₁ bs₂ bs₃ : Blocks Val Cont rs sig}
      {Js₂ Js₃ : Tup Cont sig},
      WfB G D₁ bsK bs₁ → WfB G D₂ bsK bs₂ → WfB G D₃ bsK bs₃ →
      (∀ p ∈ G, p.2.1 = p.2.2) → DrGenD1 D₁ → DrGenD2 D₂ → DrGenD3 ro.mem D₃ →
      HoareNoBadGen ro.mem callPre callPost bs₂ Js₂ →
      ClosedRo ro Γ_L1 (fun v m' => Q v m' ∧ m'.inter ro.mem = ∅)
        (fun _ _ _ _ => False) bs₃ Js₃ →
      Closed (drRoLiftedEnvGen ro callPre callPost Γ_L1) (fun v m' => (Q v ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) bs₁ (drGenWrapJs ro.mem Js₂ Js₃) := by
  intro G D₁ D₂ D₃ sig bsK bs₁ bs₂ bs₃ Js₂ Js₃ hb1 hb2 hb3 hG hD1 hD2 hD3 hHoare hCl3
  cases hb1 with
  | nil => trivial
  | cons h1' hbs1' =>
    cases hb2 with | cons h2' hbs2' =>
    cases hb3 with | cons h3' hbs3' =>
    refine ⟨fun xs m_full hwp m_mut hmEq hd hj2 => ?_,
      dr_closed_wrapGen_aux hbs1' hbs2' hbs3' hG hD1 hD2 hD3 hHoare.2 hCl3.2⟩
    subst hmEq
    exact hCl3.1 xs m_mut (dr_wp_and_noBadGen_to_wpRo_aux (h1' xs xs) (h2' xs xs) (h3' xs xs)
      (drDiagV_zip xs hG) hD1 hD2 hD3 hd hwp (hHoare.1 xs (m_mut.union ro.mem) hj2))
end

/-- Product theorem combining `Func.wp` on `drRoLiftedEnvGen` and `wpNoBadGen` into
`Func.wpRoInd`. -/
public theorem dr_wp_and_noBadGen_to_wpRoInd {ro : RoState} {callPre : DrCallPreFn}
    {callPost : DrCallPostFn} {Γ_L1 : Env} {as rs : List Ty}
    {f : Func as rs} (hwf : f.Wf) {xs : Tup Val as} {m_mut : Mem 64} {Q : Post rs}
    (hd : m_mut.inter ro.mem = ∅)
    (hwp : Func.wp (drRoLiftedEnvGen ro callPre callPost Γ_L1) f xs (m_mut.union ro.mem)
      (fun v m' => (Q v ⋆ Eq ro.mem) m') (fun _ _ _ _ => False))
    (hnb : wpNoBadGen ro.mem callPre callPost (f Val Cont xs) (m_mut.union ro.mem)) :
    Func.wpRoInd ro Γ_L1 sfBotCodeSpec f xs m_mut (fun v m' => Q v m' ∧ m'.inter ro.mem = ∅)
      (fun _ _ _ _ => False) :=
  wpRo_to_wpRoInd _ m_mut (dr_wp_and_noBadGen_to_wpRo_aux
    (hwf Val Val DrGenCont3 Cont xs xs) (hwf Val Val DrGenCont3 Cont xs xs)
    (hwf Val Val DrGenCont3 Cont xs xs)
      (by simpa using drDiagV_zip (G := []) xs (fun _ h => nomatch h))
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hd hwp hnb)

/-- `drRoLiftedEnv` lift of `lk_sf_dec_levels`. -/
public theorem dr_roLifted_dec_levels (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_levels"
      (univDecLevelsSpec (lkDecodeModelRo ro.mem)) := by
  have hCalls : lk_sf_dec_levels.callsOk
      ([lk_inc, Core.Level.lk_level_zero, Core.Level.lk_level_mk_succ,
        Core.Level.lk_level_mk_max_raw, Core.Level.lk_level_mk_imax_raw,
        Core.Level.lk_level_mk_param, lk_sf_cur_u8, lk_sf_cur_u32].map Fn.sig) [] :=
    Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_levels)
    (callees := [lk_inc, Core.Level.lk_level_zero, Core.Level.lk_level_mk_succ,
      Core.Level.lk_level_mk_max_raw, Core.Level.lk_level_mk_imax_raw,
      Core.Level.lk_level_mk_param, lk_sf_cur_u8, lk_sf_cur_u32]) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_dec_levels_wf hCalls (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m_mut Q hd hpre
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, nvs, rest, R,
     hpos, hfit, hfitN, hfitL, hlenN, hszN, htdN, hsubN, hm, hk⟩
  have ⟨hcRo, htblRo, hlvPre⟩ := hpre.2.2.2.2.1 rfl rfl
  have hLvL0 : loadVal (m_mut.union ro.mem) i64 (tbl + 16#64) = some lp := by
    obtain ⟨Rf, hRf⟩ : ∃ Rf, (cell64 (tbl + 16#64) lp ⋆ Rf) (m_mut.union ro.mem) :=
      ⟨_, by unfold lkSfDecTablesMem at hm; framecalc using hm⟩
    exact loadVal_cell64 hRf
  have hNlL0 : loadVal (m_mut.union ro.mem) i64 (tbl + 24#64) = some nl := by
    obtain ⟨Rf, hRf⟩ : ∃ Rf, (cell64 (tbl + 24#64) nl ⋆ Rf) (m_mut.union ro.mem) :=
      ⟨_, by unfold lkSfDecTablesMem at hm; framecalc using hm⟩
    exact loadVal_cell64 hRf
  have hlvRo : drNotInRo ro.mem lp (nl.toNat * 8) := hlvPre lp nl hLvL0 hNlL0
  have hmTblSep : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      ((lkDecodeModelRo ro.mem).inv rt st rest ⋆
       sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
       bytes buf bs ⋆ array64 np nps ⋆ array64 lp (List.replicate nl.toNat 0#64) ⋆ R))
      (m_mut.union ro.mem) := by fperm hm
  obtain ⟨m_tbl, m_mut1, hTbl, hTblRo, hd1T, hd1Ro, huMut, huFull, hm1Rest⟩ :=
    dr_split_tbl_from_mut hd htblRo hmTblSep
  let ro' : RoState := { ro with mem := ro.mem.union m_tbl }
  have hd1Ro' : m_mut1.inter ro'.mem = ∅ := dr_ro_disj_union_mem hd1Ro hd1T
  have hFullDisjTbl : (m_mut1.union ro.mem).inter m_tbl = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha hkt
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha
    rcases ha with h1 | h2
    · exact dr_mem_inter_empty_iff.mp hd1T a h1 hkt
    · exact dr_mem_inter_empty_iff.mp hTblRo a hkt h2
  have hcRo' : drNotInRo ro'.mem c 32 := fun i hi hm' => by
    dsimp only [ro'] at hm'; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hm'
    rcases hm' with h1 | h2
    · exact hcRo i hi h1
    · exact dr_cursor_notInRo_of_disj hFullDisjTbl (by framecalc using hm1Rest) i hi h2
  have hlvRo' : drNotInRo ro'.mem lp (nl.toNat * 8) := fun i hi hm' => by
    dsimp only [ro'] at hm'; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hm'
    rcases hm' with h1 | h2
    · exact hlvRo i hi h1
    · have hA := dr_array64_notInRo_of_disj hFullDisjTbl (by framecalc using hm1Rest :
          (array64 lp (List.replicate nl.toNat 0#64) ⋆ _) (m_mut1.union ro.mem))
      rw [List.length_replicate] at hA; exact hA i hi h2
  have hTblSubRo' : ∀ (k : BitVec 64) (b : UInt8), m_tbl[k]? = some b → ro'.mem[k]? = some b := by
    intro k b hkb
    have hkT : k ∈ m_tbl := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hkb]; rfl)
    have hkR : ro.mem[k]? = none :=
      ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hTblRo k hkT h)
    dsimp only [ro']; rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hkb]; rfl
  have hLvL' : loadVal ro'.mem i64 (tbl + 16#64) = some lp :=
    loadVal_mono_submap hTblSubRo' (by
      unfold lkSfDecTablesMem at hTbl
      exact loadVal_cell64 (by framecalc using hTbl : (cell64 (tbl + 16#64) lp ⋆ _) m_tbl))
  have hNlL' : loadVal ro'.mem i64 (tbl + 24#64) = some nl :=
    loadVal_mono_submap hTblSubRo' (by
      unfold lkSfDecTablesMem at hTbl
      exact loadVal_cell64 (by framecalc using hTbl : (cell64 (tbl + 24#64) nl ⋆ _) m_tbl))
  let M' := lkDecodeModelRo ro'.mem
  let B := bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps
  have hBdet : ∀ m1 m2, B m1 → B m2 → m1 = m2 := fun _ _ =>
    dr_sep_det (fun _ _ => dr_sep_det (fun _ _ => dr_bytes_det) (fun _ _ => dr_decTables_det))
      (fun _ _ => dr_array64_det)
  have hmInvSub : ((M'.inv rt st rest ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
      array64 lp (List.replicate nl.toNat 0#64)) ⋆ B ⋆ R) (m_mut1.union ro'.mem) := by
    have hmInvSub0 : (M'.inv rt st rest ⋆
        (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
         bytes buf bs ⋆ array64 np nps ⋆ array64 lp (List.replicate nl.toNat 0#64) ⋆ R))
        (m_mut1.union ro.mem) := by
      have hm1L : ((lkDecodeModelRo ro.mem).inv rt st rest ⋆
          (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
           bytes buf bs ⋆ array64 np nps ⋆ array64 lp (List.replicate nl.toNat 0#64) ⋆ R))
          (m_mut1.union ro.mem) := by fperm hm1Rest
      obtain ⟨mI, mRest0, huI, hdI, ⟨hInv, hdiRo⟩, hRest0⟩ := sep_iff.mp hm1L
      have hdiTbl : mI.inter m_tbl = ∅ := by
        rw [dr_mem_inter_empty_iff]; intro a ha hkt
        exact dr_mem_inter_empty_iff.mp hFullDisjTbl a
          (by rw [← huI, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha) hkt
      exact sep_iff.mpr ⟨mI, mRest0, huI, hdI, ⟨hInv, dr_ro_disj_union_mem hdiRo hdiTbl⟩, hRest0⟩
    have hTblDisjFull : m_tbl.inter (m_mut1.union ro.mem) = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha1 ha2
      exact dr_mem_inter_empty_iff.mp hFullDisjTbl a ha2 ha1
    have hu2 : m_tbl.union (m_mut1.union ro.mem) = m_mut1.union ro'.mem := by
      apply ExtHashMap.ext_getElem?; intro k
      simp only [ro', ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      by_cases hkt : k ∈ m_tbl
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hkt)
        have hk1 : m_mut1[k]? = none :=
          ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hd1T k h hkt)
        have hkRo : ro.mem[k]? = none :=
          ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hTblRo k hkt h)
        simp [hv, hk1, hkRo]
      · rw [ExtHashMap.getElem?_eq_none hkt, Option.or_none, Option.none_or]
    have hJoin : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        (M'.inv rt st rest ⋆
         (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
          bytes buf bs ⋆ array64 np nps ⋆ array64 lp (List.replicate nl.toNat 0#64) ⋆ R)))
        (m_mut1.union ro'.mem) :=
      sep_iff.mpr ⟨m_tbl, m_mut1.union ro.mem, hu2, hTblDisjFull, hTbl, hmInvSub0⟩
    dsimp only [B]; fperm hJoin
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd1Ro' hmInvSub
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep (fun _ h => h.2) (fun _ => dr_disj_of_cursor_notInRo hcRo'))
        (fun _ => dr_disj_of_array64_notInRo (by rw [List.length_replicate]; exact hlvRo')))
  let Γro' := drRoLiftedEnv ro' (sfCanonΓL1 lkSfRtLiveMod ro')
  let Q1 : Post [i32] := fun r m1 => m1.inter ro'.mem = ∅ → Q r ((m1.union m_tbl).union ro.mem)
  have hwpRo' := lk_sf_dec_levels_univ_wp M' Γro'
    (dr_roLifted_cur_u8 ro' hnd) (dr_roLifted_cur_u32 ro' hnd)
    (dr_roLiftedEnv_decodeBaseSpecs ro' hnd) (rt, c, tbl, ()) (m_mut1.union ro'.mem)
    (fun r m' => (Q1 r ⋆ Eq ro'.mem) m') (fun _ _ _ _ => False)
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, nvs, rest, Eq mRest,
      hpos, hfit, hfitN, hfitL, hlenN, hszN, htdN, hsubN,
      by dsimp only [B] at hmSplit; fperm hmSplit,
      fun ok pos' err' st' ptrs' ex m' a b c' hm' d =>
        dr_sep_mono_left
          (hToRo (M'.inv rt st' (bagAdd ex (bagAdd (bagOfNzList ptrs') rest)) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
            array64 lp ptrs') m' (by dsimp only [B]; fperm hm') hBdet)
          fun m1 ⟨hm1, hd1⟩ _ => by
          have hr := hRej _ m1 hm1 hd1
          have hDrop : ((lkDecodeModelRo ro.mem).inv rt st'
                (bagAdd ex (bagAdd (bagOfNzList ptrs') rest)) ⋆
              sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
              bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆
              array64 lp ptrs' ⋆ R) ((m1.union m_tbl).union ro.mem) := by
            have hu1 : m1.union ro'.mem = (m1.union m_tbl).union ro.mem := by
              apply ExtHashMap.ext_getElem?; intro k
              simp only [ro', ExtHashMap.union_eq, ExtHashMap.getElem?_union]
              by_cases hkt : k ∈ m_tbl
              · have hkRo : ro.mem[k]? = none :=
                  ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hTblRo k hkt h)
                obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
                  (ExtHashMap.mem_iff_isSome_getElem?.mp hkt)
                simp [hv, hkRo]
              · rw [ExtHashMap.getElem?_eq_none hkt, Option.none_or, Option.none_or]
            rw [← hu1]; dsimp only [B] at hr
            have h0 : (M'.inv rt st' (bagAdd ex (bagAdd (bagOfNzList ptrs') rest)) ⋆
                (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
                 bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆
                 array64 lp ptrs' ⋆ R)) (m1.union ro'.mem) := by fperm hr
            have h1 := sep_mono
              (P' := (lkDecodeModelRo ro.mem).inv rt st'
                (bagAdd ex (bagAdd (bagOfNzList ptrs') rest)))
              (fun _ h => ⟨h.1, dr_inter_left_of_union h.2⟩) h0
            fperm h1
          exact hk ok pos' err' st' ptrs' ex ((m1.union m_tbl).union ro.mem) a b c' hDrop d⟩
  have hInd' := dr_wp_and_noBad_to_wpRoInd lk_sf_dec_levels_wf hd1Ro' hwpRo'
    (dr_nb_dec_levels hcRo' (fun _ hi => absurd hi (Nat.not_lt_zero _)) hlvRo' hLvL' hNlL'
      dr_ro_sub_union)
  have hFramed := dr_wpRoInd_roFrame_bot (dr_sfCanonΓL1_roFrame ro m_tbl) lk_sf_dec_levels_wf hd1T
    hInd'
  rw [huMut] at hFramed
  refine wpRoInd_mono (fun r m' hm' => ?_)
    (fun _ _ _ _ hf => by obtain ⟨_, _, _, _, h0, _⟩ := sep_iff.mp hf; exact h0.elim)
    _ m_mut hFramed
  obtain ⟨m1, m2, rfl, _, ⟨hq1, hd1'⟩, rfl⟩ := sep_iff.mp hm'
  have hdRo' : (m1.union m_tbl).inter ro.mem = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha haRo
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha
    rcases ha with h1 | h2
    · exact dr_mem_inter_empty_iff.mp (dr_inter_left_of_union hd1') a h1 haRo
    · exact dr_mem_inter_empty_iff.mp hTblRo a h2 haRo
  exact ⟨hdRo', hq1 hd1'⟩

private theorem dr_submap_of_sep_eq {m0 m : Mem 64} {R : Mem 64 → Prop}
    (hm : (Eq m0 ⋆ R) m) : ∀ (k : BitVec 64) (v : UInt8), m0[k]? = some v → m[k]? = some v := by
  obtain ⟨m1, m2, rfl, hd12, rfl, _⟩ := sep_iff.mp hm
  intro k v hkv
  have hk1 : k ∈ m0 := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hkv]; rfl)
  have hk2 : m2[k]? = none :=
    ExtHashMap.getElem?_eq_none (fun h => dr_mem_inter_empty_iff.mp hd12 k hk1 h)
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk2, Option.none_or]; exact hkv

private theorem dr_decTables_eq_of_submap
    {tbl np nn lp nl ep ne np1 nn1 lp1 nl1 ep1 ne1 : BitVec 64}
    {m_tbl m : Mem 64} {R : Mem 64 → Prop}
    (hTbl : lkSfDecTablesMem tbl np nn lp nl ep ne m_tbl)
    (hSub : ∀ (k : BitVec 64) (v : UInt8), m_tbl[k]? = some v → m[k]? = some v)
    (hm : (lkSfDecTablesMem tbl np1 nn1 lp1 nl1 ep1 ne1 ⋆ R) m) :
    np1 = np ∧ nn1 = nn ∧ lp1 = lp ∧ nl1 = nl ∧ ep1 = ep ∧ ne1 = ne := by
  unfold lkSfDecTablesMem at hTbl hm
  have hL : ∀ off v0 v1,
      (cell64 (tbl + BitVec.ofNat 64 off) v0 ⋆ fun _ => True) m_tbl →
      (cell64 (tbl + BitVec.ofNat 64 off) v1 ⋆ fun _ => True) m → v1 = v0 := by
    intro off v0 v1 h0 h1
    have hv0 := loadVal_mono_submap hSub (loadVal_cell64 h0)
    have hv1 := loadVal_cell64 h1
    exact Option.some.inj (hv1.symm.trans hv0)
  have h1 : np1 = np := by
    have hv0 := loadVal_mono_submap hSub (loadVal_cell64 (by framecalc using hTbl :
      (cell64 tbl np ⋆ _) m_tbl))
    exact Option.some.inj
      ((loadVal_cell64 (by framecalc using hm : (cell64 tbl np1 ⋆ _) m)).symm.trans hv0)
  have h2 : nn1 = nn := hL 8 nn nn1 (sep_mono_r (fun _ _ => trivial) (by framecalc using hTbl))
    (sep_mono_r (fun _ _ => trivial) (by framecalc using hm))
  have h3 : lp1 = lp := hL 16 lp lp1 (sep_mono_r (fun _ _ => trivial) (by framecalc using hTbl))
    (sep_mono_r (fun _ _ => trivial) (by framecalc using hm))
  have h4 : nl1 = nl := hL 24 nl nl1 (sep_mono_r (fun _ _ => trivial) (by framecalc using hTbl))
    (sep_mono_r (fun _ _ => trivial) (by framecalc using hm))
  have h5 : ep1 = ep := hL 32 ep ep1 (sep_mono_r (fun _ _ => trivial) (by framecalc using hTbl))
    (sep_mono_r (fun _ _ => trivial) (by framecalc using hm))
  have h6 : ne1 = ne := hL 40 ne ne1 (sep_mono_r (fun _ _ => trivial) (by framecalc using hTbl))
    (sep_mono_r (fun _ _ => trivial) (by framecalc using hm))
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem dr_L1_mono_post {ro : RoState} {f : Sym} {a b : List Ty} {xs : Tup Val a}
    {m : Mem 64} {P Q : Post b} {X : XPost}
    (h : sfCanonΓL1 lkSfRtLiveMod ro f a b xs m P X) (imp : ∀ r m', P r m' → Q r m') :
    sfCanonΓL1 lkSfRtLiveMod ro f a b xs m Q X := by
  unfold sfCanonΓL1 at h ⊢
  generalize lkSfRtLiveMod.fns = fns at h ⊢
  have aux : ∀ (fs : List Fn) (Γ : Env),
      (∀ g a b y m P1 P2 E, Γ g a b y m P1 E → (∀ r m', P1 r m' → P2 r m') → Γ g a b y m P2 E) →
      ∀ g a b y m P1 P2 E, foldFnEnv ro sfBotCodeSpec Γ fs g a b y m P1 E →
        (∀ r m', P1 r m' → P2 r m') → foldFnEnv ro sfBotCodeSpec Γ fs g a b y m P2 E := by
    intro fs; induction fs with
    | nil =>
      intro Γ hΓ g a b y m P1 P2 E h0 himp
      dsimp only [foldFnEnv] at h0 ⊢; exact hΓ g a b y m P1 P2 _ h0 himp
    | cons fn rest ih =>
      intro Γ hΓ; apply ih
      intro g a b y m P1 P2 E h0 himp
      dsimp only [extendFnEnv] at h0 ⊢
      by_cases hnm : g = fn.name
      · rw [ite_eq_left hnm] at h0 ⊢
        rcases h0 with ⟨rfl, rfl, hwp⟩
        exact ⟨rfl, rfl, wpRoInd_mono himp (fun _ _ _ _ hx => hx) _ m hwp⟩
      · rw [ite_eq_right hnm] at h0 ⊢; exact hΓ g a b y m P1 P2 _ h0 himp
  exact aux fns _ (fun _ _ _ _ _ _ _ _ hf _ => hf.elim) f a b xs m P Q X h imp

/-- `drRoLiftedEnv` lift of `lk_sf_dec_exprs`. -/
public theorem dr_roLifted_dec_exprs (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_exprs"
      (univDecExprsSpec (lkDecodeModelRo ro.mem)) := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_exprs) (callees := [lk_sf_dec_expr_one]) hnd
    (dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide))
    lk_sf_dec_exprs_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m_mut Q hd hpre
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, nvs, lvs, rest, R,
     hpos, hfit, hfitN, hfitL, hfitE, hlenN, hszN, hlenL, hszL, htdN, htdL, hsubN, hsubL, hm, hk⟩
  have ⟨hcRo, htblRo, hexPre⟩ := hpre.2.2.2.2.2.2.1 rfl rfl
  have hEpL0 : loadVal (m_mut.union ro.mem) i64 (tbl + 32#64) = some ep := by
    obtain ⟨Rf, hRf⟩ : ∃ Rf, (cell64 (tbl + 32#64) ep ⋆ Rf) (m_mut.union ro.mem) :=
      ⟨_, by unfold lkSfDecTablesMem at hm; framecalc using hm⟩
    exact loadVal_cell64 hRf
  have hNeL0 : loadVal (m_mut.union ro.mem) i64 (tbl + 40#64) = some ne := by
    obtain ⟨Rf, hRf⟩ : ∃ Rf, (cell64 (tbl + 40#64) ne ⋆ Rf) (m_mut.union ro.mem) :=
      ⟨_, by unfold lkSfDecTablesMem at hm; framecalc using hm⟩
    exact loadVal_cell64 hRf
  have hexRo : drNotInRo ro.mem ep (ne.toNat * 8) := hexPre ep ne hEpL0 hNeL0
  have hmTblSep : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      ((lkDecodeModelRo ro.mem).inv rt st rest ⋆
       sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
       bytes buf bs ⋆ array64 np nps ⋆ array64 lp lps ⋆
       array64 ep (List.replicate ne.toNat 0#64) ⋆ R))
      (m_mut.union ro.mem) := by fperm hm
  obtain ⟨m_tbl, m_mut1, hTbl, hTblRo, hd1T, hd1Ro, huMut, huFull, hm1Rest⟩ :=
    dr_split_tbl_from_mut hd htblRo hmTblSep
  have hFullDisjTbl : (m_mut1.union ro.mem).inter m_tbl = ∅ := by
    rw [dr_mem_inter_empty_iff]; intro a ha hkt
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at ha
    rcases ha with h1 | h2
    · exact dr_mem_inter_empty_iff.mp hd1T a h1 hkt
    · exact dr_mem_inter_empty_iff.mp hTblRo a hkt h2
  have hcRo' : drNotInRo (ro.mem.union m_tbl) c 32 := fun i hi hm' => by
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hm'
    rcases hm' with h1 | h2
    · exact hcRo i hi h1
    · exact dr_cursor_notInRo_of_disj hFullDisjTbl (by framecalc using hm1Rest) i hi h2
  have hexRo' : drNotInRo (ro.mem.union m_tbl) ep (ne.toNat * 8) := fun i hi hm' => by
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hm'
    rcases hm' with h1 | h2
    · exact hexRo i hi h1
    · have hA := dr_array64_notInRo_of_disj hFullDisjTbl (by framecalc using hm1Rest :
          (array64 ep (List.replicate ne.toNat 0#64) ⋆ _) (m_mut1.union ro.mem))
      rw [List.length_replicate] at hA; exact hA i hi h2
  let callPre : DrCallPreFn := fun g a xs m =>
    g = "lk_sf_dec_expr_one" ∧
    ∀ h : a = [i64, i64, i64, i64],
      drNotInRo ro.mem (h ▸ xs).2.1 32 ∧ (h ▸ xs).2.2.1 = tbl ∧
      ∀ (k : BitVec 64) (v : UInt8), m_tbl[k]? = some v → m[k]? = some v
  let callPost : DrCallPostFn := fun _ _ _ _ _ _ m' =>
    ∀ (k : BitVec 64) (v : UInt8), m_tbl[k]? = some v → m'[k]? = some v
  let B := bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 lp lps
  have hBdet : ∀ m1 m2, B m1 → B m2 → m1 = m2 := fun _ _ =>
    dr_sep_det (fun _ _ => dr_sep_det
      (fun _ _ => dr_sep_det (fun _ _ => dr_bytes_det) (fun _ _ => dr_decTables_det))
      (fun _ _ => dr_array64_det)) (fun _ _ => dr_array64_det)
  have hm0 : (((lkDecodeModelRo ro.mem).inv rt st rest ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
      array64 ep (List.replicate ne.toNat 0#64)) ⋆ B ⋆ R) (m_mut.union ro.mem) := by
    dsimp only [B]; fperm hm
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm0
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep (fun _ h => h.2) (fun _ => dr_disj_of_cursor_notInRo hcRo))
        (fun _ => dr_disj_of_array64_notInRo (by rw [List.length_replicate]; exact hexRo)))
  have hOneGen : (drRoLiftedEnvGen ro callPre callPost (sfCanonΓL1 lkSfRtLiveMod ro)).Has
      "lk_sf_dec_expr_one" (univDecExprOneSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt1, c1, tbl1, curI, ⟨⟩⟩ m_f P _
      ⟨buf1, bs1, pos1, pad1, st1, np1, nn1, lp1, nl1, ep1, ne1, nps1, lps1, eps1, nvs1, lvs1,
       evs1, roots1, R1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
       a17, a18, hm1, hk1⟩ hpre1 m_m rfl hdM
    obtain ⟨hc1, htblEq, hTblSub⟩ := hpre1.2 rfl
    dsimp only at hc1 htblEq
    rw [htblEq] at hm1 ⊢
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ :=
      dr_decTables_eq_of_submap hTbl hTblSub (by framecalc using hm1)
    rw [e1, e2, e3, e4, e5, e6] at hm1
    have hpre0 : drCallPreGuard ro.mem "lk_sf_dec_expr_one" [i64, i64, i64, i64]
        (rt1, c1, tbl, curI, ()) (m_m.union ro.mem) :=
      ⟨fun h => (by rcases h with h | h | h <;> cases h),
       fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun _ h => by cases h; exact hc1,
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    have hL := dr_roLifted_dec_expr_one ro hnd (rt1, c1, tbl, curI, ()) (m_m.union ro.mem)
      (fun r mf' => (∀ (k : BitVec 64) (v : UInt8), m_tbl[k]? = some v → mf'[k]? = some v) ∧
        P r mf') (fun _ _ _ _ => False)
      ⟨buf1, bs1, pos1, pad1, st1, np, nn, lp, nl, ep, ne, nps1, lps1, eps1, nvs1, lvs1, evs1,
        roots1, R1, a1, a2, e2 ▸ a3, e4 ▸ a4, e6 ▸ a5, e2 ▸ a6, e2 ▸ a7, e4 ▸ a8, e4 ▸ a9,
        e6 ▸ a10, a11, e6 ▸ a12, a13, a14, a15, a16, a17, a18, hm1,
        fun ex pos' err' st' extra m' p1 p2 hm' p3 =>
          ⟨by
            obtain ⟨Rf, hRf⟩ : ∃ Rf, (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ Rf) m' :=
              ⟨_, by framecalc using hm'⟩
            exact dr_submap_of_sep_eq (m0 := m_tbl)
              (sep_mono (fun _ h => (dr_decTables_det h hTbl).symm) hRf),
           hk1 ex pos' err' st' extra m' p1 p2
             (by rw [htblEq, e1, e2, e3, e4, e5, e6]; exact hm') p3⟩⟩ hpre0 m_m rfl hdM
    exact dr_L1_mono_post hL fun r m' ⟨hd', _, hSub', hP⟩ => ⟨hd', hSub', hP⟩
  have hwp := lk_sf_dec_exprs_univ_wp (lkDecodeModelRo ro.mem)
    (drRoLiftedEnvGen ro callPre callPost (sfCanonΓL1 lkSfRtLiveMod ro)) hOneGen
    (rt, c, tbl, ()) (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, nvs, lvs, rest, Eq mRest,
      hpos, hfit, hfitN, hfitL, hfitE, hlenN, hszN, hlenL, hszL, htdN, htdL, hsubN, hsubL,
      by dsimp only [B] at hmSplit; fperm hmSplit,
      fun ok pos' err' st' eps' ex m' a b c' hm' d =>
        dr_sep_mono_left
          (hToRo ((lkDecodeModelRo ro.mem).inv rt st'
              (bagAdd ex (bagAdd (bagOfNzList eps') rest)) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
            array64 ep eps') m' (by dsimp only [B]; fperm hm') hBdet)
          (fun m1 ⟨hm1, hd1⟩ => hk ok pos' err' st' eps' ex (m1.union ro.mem) a b c'
            (by have hr := hRej _ m1 hm1 hd1; dsimp only [B] at hr; fperm hr) d)⟩
  have hTblSub0 : ∀ (k : BitVec 64) (v : UInt8),
      m_tbl[k]? = some v → (m_mut.union ro.mem)[k]? = some v := by
    intro k v hkv
    have h1 := dr_submap_of_sep_eq (m0 := m_tbl)
      (sep_mono (fun _ h => (dr_decTables_det h hTbl).symm) hmTblSep)
    exact h1 k v hkv
  have hnb : wpNoBadGen ro.mem callPre callPost
      (lk_sf_dec_exprs.body Val Cont (rt, c, tbl, ())) (m_mut.union ro.mem) := by
    -- Direct 10-line Hoare loop invariant on `lk_sf_dec_exprs` (only 1 loop + 1 store + 1 call)!
    dsimp only [lk_sf_dec_exprs, lk_sf_dec_exprs_body, wpNoBadGen]
    refine ⟨(fun _ mL => ∀ (k : BitVec 64) (v : UInt8), m_tbl[k]? = some v → mL[k]? = some v, ()),
      ⟨fun ⟨i, ⟨⟩⟩ mL hSubL => ?_, trivial⟩, hTblSub0⟩
    have hNeL : loadVal mL i64 (tbl + 40#64) = some ne :=
      loadVal_mono_submap hSubL (by
        unfold lkSfDecTablesMem at hTbl
        exact loadVal_cell64 (by framecalc using hTbl : (cell64 (tbl + 40#64) ne ⋆ _) m_tbl))
    have hEpL : loadVal mL i64 (tbl + 32#64) = some ep :=
      loadVal_mono_submap hSubL (by
        unfold lkSfDecTablesMem at hTbl
        exact loadVal_cell64 (by framecalc using hTbl : (cell64 (tbl + 32#64) ep ⋆ _) m_tbl))
    dsimp only [wpNoBadGen, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits]
    intro vNe hvNe
    have hEqNe : vNe = ne := Option.some.inj (hvNe.symm.trans hNeL); subst vNe
    refine ⟨fun hlt => ?_, fun _ => trivial⟩
    have hilt : i.toNat < ne.toNat := by unfold BitVec.ult at hlt; exact of_decide_eq_true hlt
    refine ⟨⟨rfl, fun h => by cases h; exact ⟨hcRo, rfl, hSubL⟩⟩, fun ⟨ex, ⟨⟩⟩ m1 _ hSub1 => ?_⟩
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hEpL1 : loadVal m1 i64 (tbl + 32#64) = some ep :=
      loadVal_mono_submap hSub1 (by
        unfold lkSfDecTablesMem at hTbl
        exact loadVal_cell64 (by framecalc using hTbl : (cell64 (tbl + 32#64) ep ⋆ _) m_tbl))
    intro vEp hvEp
    have hEqEp : vEp = ep := Option.some.inj (hvEp.symm.trans hEpL1); subst vEp
    have hnot : ∀ j < i64.bytes, (ep + i * 8#64) + BitVec.ofNat 64 j ∉ ro.mem.union m_tbl := by
      intro j hj; change j < 8 at hj
      have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by apply BitVec.eq_of_toNat_eq; simp
      rw [hm8, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hexRo' (i.toNat * 8 + j) (by omega)
    refine ⟨fun j hj hm => hnot j hj
      (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hm), ?_⟩
    intro k v hkv
    have hkT : k ∈ m_tbl := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hkv]; rfl)
    dsimp only [storeMem]
    rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    have hnotAt : ∀ z : Int, k ∉ (Int.toBytes i64.bytes z).At (ep + i * 8) := by
      intro z hm; rw [mem_At_iff] at hm; rcases hm with ⟨j, hj, rfl⟩
      rw [Int.toBytes_length] at hj
      exact hnot j hj (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hkT)
    rw [ExtHashMap.getElem?_eq_none (hnotAt _), Option.none_or]; exact hSub1 k v hkv
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBadGen_to_wpRoInd lk_sf_dec_exprs_wf hd hwp hnb)


/-- Sublist membership of `lk_sf_dec_mode_v_spec` and its `5` callees in `lkSfRtLiveMod.fns`. -/
public theorem dr_sublist_dec_mode_v_spec :
    List.Sublist [c0_mheap_malloc, lk_sf_cur_u32, lk_sf_dec_pin_one,
      lk_sf_free_mode_v_spec, lk_sf_opt_table_get, lk_sf_dec_mode_v_spec] lkSfRtLiveMod.fns :=
  dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide)

/-- Sublist membership of `lk_sf_decode_mode_v_blob` and its `11` callees in `lkSfRtLiveMod.fns`. -/
public theorem dr_sublist_decode_mode_v_blob :
    List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_sf_cur_u32, lk_sf_cur_u64,
      lk_sf_free_obj_array, lk_sf_alloc_zero_u64s, lk_sf_dec_names, lk_sf_dec_levels,
      lk_sf_dec_exprs, lk_sf_free_mode_v_spec, lk_sf_dec_mode_v_spec,
      lk_sf_decode_mode_v_blob] lkSfRtLiveMod.fns :=
  dr_sublist_rtLive_of_rtCore (by dr_sublist_rtCore) (by decide)

#assert_std3 DrCallPreFn
#assert_std3 DrCallPostFn
#assert_std3 drRoLiftedEnvGen
#assert_std3 wpNoBadGen
#assert_std3 HoareNoBadGen
#assert_std3 dr_mem_inter_empty_iff
#assert_std3 dr_disj_of_sep
#assert_std3 dr_disj_of_cursor_notInRo
#assert_std3 dr_disj_of_modeVSpec_notInRo
#assert_std3 dr_modeVSpec_notInRo_of_disj
#assert_std3 dr_sep_split_ro_frame
#assert_std3 dr_bytes_det
#assert_std3 dr_sep_det
#assert_std3 dr_array64_det
#assert_std3 dr_decTables_det
#assert_std3 dr_roLifted_of_sub_xf
#assert_std3 dr_roLifted_cur_u32
#assert_std3 dr_roLifted_cur_u64
#assert_std3 dr_roLifted_dec_names
#assert_std3 dr_roLifted_dec_pin_one
#assert_std3 dr_wp_and_noBadGen_to_wpRoInd
#assert_std3 dr_roLifted_dec_levels
#assert_std3 dr_roLifted_dec_exprs
#assert_std3 dr_sublist_dec_mode_v_spec
#assert_std3 dr_sublist_decode_mode_v_blob

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoLifts

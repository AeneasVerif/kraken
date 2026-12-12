/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# SLRO Read-Only Data Lemmas, Read-Only Frame Rule, and Packing Soundness (`RodataLemmas`)

Proves the Charguéraud & Pottier SLRO properties for `LeanQbe.T.wpRo`:
* Byte-length and alignment facts (`RodataDef.evalBytes_length`, `RodataDef.alignOk_pos`).
* SLRO read memory `roLoadMem ro.mem m` (`ro.mem.union m`) monotonicity, disjointness, and
  write-to-rodata rejection (`storeOk_rodata_false`, `wpRo_store_rodata_false`).
* Zero-rodata equivalence (`wp_iff_wpRo_empty`, `Func.wp_iff_wpRo_empty`).
* Monotonicity in `(ro, Γ, Q, X)` (`wpRo_conseq`, `wpRo_mono_ro`, `Func.wpRo_mono_ro`).
* **SLRO Read-Only Frame Rule** (`Func.wpRo_roFrame`, `Func.wpRo_roFrame_pure`) and
  mutable frame rule (`Func.wpRo_frame`).
* Separation-logic `.rodata` layout splitting (`rodataMem_append`, `rodataMem_lookup`) and
  deterministic linear packing soundness (`packRodata_rodataMem`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open Std Std.ExtHashMap

/-! ## 1. `RodataItem` / `RodataDef` Length & Alignment Lemmas -/

theorem RodataItem.evalBytes_length (it : RodataItem) : it.evalBytes.length = it.byteSize := by
  cases it with
  | bytes d => exact Array.length_toList
  | zero n => simp [RodataItem.evalBytes, RodataItem.byteSize]
  | fnPtr _ => rfl
  | roPtr _ _ => rfl

theorem u64ToLeBytes_length (v : BitVec 64) : (u64ToLeBytes v).length = 8 := rfl

theorem RodataItem.evalBytesAt_length {roAddr : RoEnv} {codeAddr : CodeAddrEnv}
    {it : RodataItem} {bs : List UInt8}
    (h : it.evalBytesAt roAddr codeAddr = some bs) : bs.length = it.byteSize := by
  cases it with
  | bytes d => cases h; exact Array.length_toList
  | zero n => cases h; simp [RodataItem.byteSize]
  | fnPtr sym =>
    simp only [RodataItem.evalBytesAt, Option.map_eq_some_iff] at h
    rcases h with ⟨p, _, rfl⟩; rfl
  | roPtr sym add =>
    simp only [RodataItem.evalBytesAt, Option.map_eq_some_iff] at h
    rcases h with ⟨p, _, rfl⟩; rfl

theorem RodataItem.listEvalBytesAt_length {roAddr : RoEnv} {codeAddr : CodeAddrEnv} :
    ∀ {its : List RodataItem} {bs : List UInt8},
      RodataItem.listEvalBytesAt roAddr codeAddr its = some bs →
      bs.length = RodataItem.listByteSize its
  | [], _, h => by cases h; rfl
  | it :: rest, bs, h => by
    simp only [RodataItem.listEvalBytesAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨b1, hb1, b2, hb2, rfl⟩
    simp [List.length_append, RodataItem.listByteSize,
      RodataItem.evalBytesAt_length hb1, RodataItem.listEvalBytesAt_length hb2]

theorem RodataDef.evalBytesAt_length {roAddr : RoEnv} {codeAddr : CodeAddrEnv}
    {d : RodataDef} {bs : List UInt8}
    (h : d.evalBytesAt roAddr codeAddr = some bs) : bs.length = d.byteSize :=
  RodataItem.listEvalBytesAt_length h

theorem RodataItem.evalBytesAt_of_noReloc {roAddr : RoEnv} {codeAddr : CodeAddrEnv}
    {it : RodataItem} (h : it.hasReloc = false) :
    it.evalBytesAt roAddr codeAddr = some it.evalBytes := by
  cases it with
  | bytes _ | zero _ => rfl
  | fnPtr _ | roPtr _ _ => cases h

theorem RodataDef.evalBytesAt_of_noRelocs {roAddr : RoEnv} {codeAddr : CodeAddrEnv}
    {d : RodataDef} (h : d.hasRelocs = false) :
    d.evalBytesAt roAddr codeAddr = some d.evalBytes := by
  unfold RodataDef.hasRelocs at h
  unfold RodataDef.evalBytesAt RodataDef.evalBytes
  suffices ∀ its : List RodataItem, its.any RodataItem.hasReloc = false →
      RodataItem.listEvalBytesAt roAddr codeAddr its = some (RodataItem.listEvalBytes its) from
    this d.items h
  intro its hno
  induction its with
  | nil => rfl
  | cons it rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hno
    simp only [RodataItem.listEvalBytesAt, RodataItem.listEvalBytes,
      RodataItem.evalBytesAt_of_noReloc hno.1, ih hno.2, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

theorem RodataDef.relocs_empty_of_noRelocs {d : RodataDef} (h : d.hasRelocs = false) :
    d.relocs = [] := by
  unfold RodataDef.hasRelocs at h
  unfold RodataDef.relocs
  suffices ∀ off (its : List RodataItem), its.any RodataItem.hasReloc = false →
      RodataItem.listRelocs off its = [] from this 0 d.items h
  intro off its hno
  induction its generalizing off with
  | nil => rfl
  | cons it rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hno
    cases it with
    | bytes _ | zero _ =>
      simp only [RodataItem.listRelocs, List.nil_append]
      exact ih _ hno.2
    | fnPtr _ | roPtr _ _ => cases hno.1

theorem RodataItem.listEvalBytes_length :
    ∀ (its : List RodataItem),
      (RodataItem.listEvalBytes its).length = RodataItem.listByteSize its
  | [] => rfl
  | it :: rest => by
    simp [RodataItem.listEvalBytes, RodataItem.listByteSize, RodataItem.evalBytes_length,
      RodataItem.listEvalBytes_length rest]

theorem RodataDef.evalBytes_length (d : RodataDef) : d.evalBytes.length = d.byteSize :=
  RodataItem.listEvalBytes_length d.items

theorem RodataDef.alignOk_pos {d : RodataDef} (h : d.alignOk = true) : 0 < d.align := by
  simp only [RodataDef.alignOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem RodataDef.alignOk_le {d : RodataDef} (h : d.alignOk = true) : d.align ≤ 4096 := by
  simp only [RodataDef.alignOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-! ## 2. `RoState.Extends` & SLRO Memory (`roLoadMem`) Lemmas -/

theorem RoState.Extends.refl (ro : RoState) : ro.Extends ro :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem RoState.Extends.trans {ro₁ ro₂ ro₃ : RoState}
    (h12 : ro₁.Extends ro₂) (h23 : ro₂.Extends ro₃) : ro₁.Extends ro₃ :=
  ⟨fun sym p h => h23.addr_mono sym p (h12.addr_mono sym p h),
   fun k b h => h23.mem_mono k b (h12.mem_mono k b h)⟩

theorem RoState.CodeExtends.refl (ro : RoState) : ro.CodeExtends ro :=
  ⟨RoState.Extends.refl ro, fun _ _ h => h⟩

theorem RoState.CodeExtends.trans {ro₁ ro₂ ro₃ : RoState}
    (h12 : ro₁.CodeExtends ro₂) (h23 : ro₂.CodeExtends ro₃) : ro₁.CodeExtends ro₃ :=
  ⟨h12.toExtends.trans h23.toExtends,
   fun sym p h => h23.codeAddr_mono sym p (h12.codeAddr_mono sym p h)⟩

theorem roLoadMem_empty (m : Mem 64) : roLoadMem (∅ : Mem 64) m = m := by
  apply ExtHashMap.ext_getElem?
  intro k
  simp [roLoadMem, ExtHashMap.union_eq, ExtHashMap.getElem?_union]

theorem roLoadMem_comm_of_disjoint {ro m : Mem 64} (h : m.inter ro = ∅) :
    roLoadMem ro m = m.union ro :=
  union_comm_of_disjoint ro m (disjoint_symm h)

private theorem mem_union_assoc (a b c : Mem 64) :
    (a.union b).union c = a.union (b.union c) := by
  apply ExtHashMap.ext_getElem?
  intro k
  simpa only [ExtHashMap.union_eq, ExtHashMap.getElem?_union] using (Option.or_assoc).symm

theorem roLoadMem_roFrame_eq {ro m r : Mem 64} (hdisj : m.inter r = ∅) :
    roLoadMem (ro.union r) m = roLoadMem ro (m.union r) := by
  dsimp only [roLoadMem]
  rw [mem_union_assoc, union_comm_of_disjoint r m (disjoint_symm hdisj)]

private theorem mapM_id_eq_some_mono {α : Type} :
    ∀ {xs ys : List (Option α)} {vs : List α} (hlen : xs.length = ys.length),
      (∀ i (hi : i < xs.length) v, xs[i] = some v → ys[i]'(hlen ▸ hi) = some v) →
      xs.mapM id = some vs → ys.mapM id = some vs
  | [], [], _, _, _, h => h
  | x :: xs, y :: ys, vs, hlen, hsub, h => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    cases hx : x with
    | none => simp [List.mapM_cons, hx] at h
    | some v =>
      have hy : y = some v := hsub 0 (by simp) v (by simpa using hx)
      rw [hx] at h
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, hy] at h ⊢
      cases hxs : List.mapM id xs with
      | none => simp [hxs] at h
      | some rs =>
        rw [hxs] at h
        have hys : List.mapM id ys = some rs :=
          mapM_id_eq_some_mono hlen'
            (fun i hi w hw => hsub (i + 1) (Nat.succ_lt_succ hi) w hw) hxs
        simpa [hys] using h
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen

theorem loadBytes_mono_submap {m₁ m₂ : Mem 64}
    (hsub : ∀ (k : BitVec 64) (b : UInt8), m₁[k]? = some b → m₂[k]? = some b)
    {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m₁.loadBytes a n = some bs) : m₂.loadBytes a n = some bs := by
  rw [mem_loadBytes_def] at h ⊢
  refine mapM_id_eq_some_mono (by simp) (fun i hi v hv => ?_) h
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range] at hv ⊢
  rw [ExtHashMap.get?_eq_getElem?] at hv ⊢
  exact hsub _ v hv

theorem loadInt_mono_submap {m₁ m₂ : Mem 64}
    (hsub : ∀ (k : BitVec 64) (b : UInt8), m₁[k]? = some b → m₂[k]? = some b)
    {a : BitVec 64} {n : Nat} {i : Int}
    (h : m₁.loadInt a n = some i) : m₂.loadInt a n = some i := by
  rw [mem_loadInt_def] at h ⊢
  simp only [Option.map_eq_some_iff] at h ⊢
  rcases h with ⟨bs, hbs, rfl⟩
  exact ⟨bs, loadBytes_mono_submap hsub hbs, rfl⟩

theorem loadVal_mono_submap {m₁ m₂ : Mem 64}
    (hsub : ∀ (k : BitVec 64) (b : UInt8), m₁[k]? = some b → m₂[k]? = some b)
    {t : Ty} {a : BitVec 64} {v : Val t}
    (h : loadVal m₁ t a = some v) : loadVal m₂ t a = some v := by
  unfold loadVal at h ⊢
  simp only [Option.bind_eq_some_iff] at h ⊢
  rcases h with ⟨i, hi, hv⟩
  exact ⟨i, loadInt_mono_submap hsub hi, hv⟩

theorem loadVal_roLoadMem_of_mem {ro m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : loadVal m t a = some v) : loadVal (roLoadMem ro m) t a = some v := by
  refine loadVal_mono_submap (fun k b hk => ?_) h
  simp [roLoadMem, ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk]

theorem loadVal_roLoadMem_of_ro {ro m : Mem 64} (hdisj : m.inter ro = ∅)
    {t : Ty} {a : BitVec 64} {v : Val t}
    (h : loadVal ro t a = some v) : loadVal (roLoadMem ro m) t a = some v := by
  rw [roLoadMem_comm_of_disjoint hdisj]
  refine loadVal_mono_submap (fun k b hk => ?_) h
  simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk]

theorem loadVal_roLoadMem_mono {ro₁ ro₂ m : Mem 64}
    (hsub : ∀ (k : BitVec 64) (b : UInt8), ro₁[k]? = some b → ro₂[k]? = some b)
    {t : Ty} {a : BitVec 64} {v : Val t}
    (h : loadVal (roLoadMem ro₁ m) t a = some v) : loadVal (roLoadMem ro₂ m) t a = some v := by
  refine loadVal_mono_submap (fun k b hk => ?_) h
  simp only [roLoadMem, ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hk ⊢
  cases hm : m[k]? with
  | some b' => simp [hm] at hk ⊢; exact hk
  | none =>
    simp only [hm, Option.none_or] at hk ⊢
    exact hsub k b hk

theorem loadVal_of_sep_eq_at {bs : List UInt8} {p a : BitVec 64} {R : Mem 64 → Prop}
    {rm : Mem 64} (hsep : (Eq (bs.At p) ⋆ R) rm) {t : Ty} {v : Val t}
    (h : loadVal (bs.At p) t a = some v) : loadVal rm t a = some v := by
  rw [sep_iff] at hsep
  rcases hsep with ⟨m₁, m₂, hunion, hdisj, rfl, _⟩
  rw [← hunion, union_comm_of_disjoint _ _ hdisj]
  refine loadVal_mono_submap (fun k b hk => ?_) h
  simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk]

theorem loadVal_roLoadMem_of_sep_ro {bs : List UInt8} {p a : BitVec 64} {R : Mem 64 → Prop}
    {ro m : Mem 64} (hdisj : m.inter ro = ∅) (hsep : (Eq (bs.At p) ⋆ R) ro)
    {t : Ty} {v : Val t} (h : loadVal (bs.At p) t a = some v) :
    loadVal (roLoadMem ro m) t a = some v :=
  loadVal_roLoadMem_of_ro hdisj (loadVal_of_sep_eq_at hsep h)

/-! ## 3. Write-to-Rodata Rejection & Disjoint Store Lemmas -/

private theorem mem_of_mapM_id_some {α : Type} :
    ∀ {xs : List (Option α)} {vs : List α},
      xs.mapM id = some vs → ∀ x ∈ xs, x.isSome
  | [], _, _, _, hx => nomatch hx
  | o :: xs, vs, h, x, hx => by
    cases ho : o with
    | none => simp [List.mapM_cons, ho] at h
    | some v =>
      rw [ho] at h
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def] at h
      cases hxs : List.mapM id xs with
      | none => simp [hxs] at h
      | some rs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [ho]
        · exact mem_of_mapM_id_some hxs x hx'

private theorem mem_of_loadBytes_some {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) {i : Nat} (hi : i < n) :
    (a + BitVec.ofNat 64 i) ∈ m := by
  rw [mem_loadBytes_def] at h
  have hmem_elem : m.get? (a + BitVec.ofNat 64 i) ∈
      (List.range n).map (fun j => m.get? (a + BitVec.ofNat 64 j)) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have his := mem_of_mapM_id_some h _ hmem_elem
  rw [ExtHashMap.get?_eq_getElem?] at his
  exact ExtHashMap.mem_iff_isSome_getElem?.mpr his

theorem storeOk_rodata_false {ro m : Mem 64} (hdisj : m.inter ro = ∅)
    {a : BitVec 64} (hro : a ∈ ro) {t : Ty} (ht : 0 < t.bytes) :
    ¬ storeOk m t a := by
  rintro ⟨i, hi⟩
  rw [mem_loadInt_def] at hi
  simp only [Option.map_eq_some_iff] at hi
  rcases hi with ⟨bs, hbs, _⟩
  have hm0 := mem_of_loadBytes_some hbs ht
  have ha : a + BitVec.ofNat 64 0 = a := by simp
  rw [ha] at hm0
  have hinter := eq_empty_iff_forall_not_mem.mp hdisj a
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hinter
  exact hinter ⟨hm0, hro⟩

theorem wpRo_store_rodata_false {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hro : a.val ∈ ro.mem) (ht : 0 < t.bytes) :
    ¬ wpRo ro Γ Q X (.store (t := t) v a k) m := by
  intro h
  exact storeOk_rodata_false hdisj hro ht h.1

theorem storeOk_union_of_disjoint {m r : Mem 64} (hdisj : m.inter r = ∅)
    {t : Ty} {a : BitVec 64} (hok : storeOk m t a) : storeOk (m.union r) t a := by
  rcases hok with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [union_comm_of_disjoint m r hdisj]
  refine loadInt_mono_submap (fun k b hk => ?_) hi
  simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk]

theorem storeMem_inter_eq_empty_of_disjoint {m r : Mem 64} (hdisj : m.inter r = ∅)
    {t : Ty} {a : BitVec 64} {v : Val t} (hok : storeOk m t a) :
    (storeMem m t a v).inter r = ∅ := by
  rcases hok with ⟨i, hi⟩
  rw [mem_loadInt_def] at hi
  simp only [Option.map_eq_some_iff] at hi
  rcases hi with ⟨bs, hbs, _⟩
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  rcases hk with ⟨hsm, hr⟩
  dsimp only [storeMem] at hsm
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hsm
  have hdm := eq_empty_iff_forall_not_mem.mp hdisj k
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hdm
  rcases hsm with hm | hat
  · exact hdm ⟨hm, hr⟩
  · rw [mem_At_iff] at hat
    rcases hat with ⟨idx, hidx, rfl⟩
    rw [Int.toBytes_length] at hidx
    exact hdm ⟨mem_of_loadBytes_some hbs hidx, hr⟩

theorem storeMem_union_of_disjoint {m r : Mem 64} (hdisj : m.inter r = ∅)
    {t : Ty} {a : BitVec 64} {v : Val t} (hok : storeOk m t a) :
    (storeMem m t a v).union r = storeMem (m.union r) t a v := by
  have hdisj' := storeMem_inter_eq_empty_of_disjoint hdisj (v := v) hok
  apply ExtHashMap.ext_getElem?
  intro k
  dsimp only [storeMem] at hdisj' ⊢
  rw [mem_storeInt_def, mem_storeBytes_def] at hdisj'
  rw [mem_storeInt_def, mem_storeBytes_def, mem_storeInt_def, mem_storeBytes_def]
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  cases hr : r[k]? with
  | none =>
    simp only [Option.none_or]
  | some br =>
    have hnot : k ∉
        (m.union ((Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt).At a)) := by
      intro hmem
      have h0 := eq_empty_iff_forall_not_mem.mp hdisj' k
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
      exact h0 ⟨hmem, ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hr])⟩
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, not_or] at hnot
    have hatNone :
        ((Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt).At a)[k]? = none :=
      ExtHashMap.getElem?_eq_none hnot.2
    rw [hatNone, Option.none_or, Option.none_or]

theorem inter_ro_empty_of_sep_bytes {m m_all ro : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (hm : m.inter ro = ∅) (hsep : (Eq m ⋆ bytes p bs) m_all)
    (hdisj : (bs.At p).inter ro = ∅) :
    m_all.inter ro = ∅ := by
  rw [sep_iff] at hsep
  rcases hsep with ⟨m₁, m₂, rfl, _, rfl, rfl⟩
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff] at hk
  rcases hk.1 with h1 | h2
  · have h0 := eq_empty_iff_forall_not_mem.mp hm k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
    exact h0 ⟨h1, hk.2⟩
  · have h0 := eq_empty_iff_forall_not_mem.mp hdisj k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
    exact h0 ⟨h2, hk.2⟩

theorem inter_ro_empty_of_sep_region {m' m_out ro : Mem 64} {p : BitVec 64} {size : Nat}
    (hout : m_out.inter ro = ∅) (hsep : (Eq m' ⋆ region p size) m_out) :
    m'.inter ro = ∅ := by
  rw [sep_iff] at hsep
  rcases hsep with ⟨m₁, m₂, rfl, _, rfl, _⟩
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  have h0 := eq_empty_iff_forall_not_mem.mp hout k
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff] at h0
  exact h0 ⟨Or.inl hk.1, hk.2⟩

/-! ## 4. `wpRo` Structural, Equivalence, Monotonicity & Loop Rules -/

/-- Exact equivalence between legacy `wp` and `wpRo RoState.empty`. -/
private theorem wp_iff_wpRo_empty_aux {Γ : Env} {rs : List Ty}
    (e : Expr Val Cont rs) :
    ∀ {Q : Post rs} {X : XPost} (m : Mem 64), wp Γ Q X e m ↔ wpRo RoState.empty Γ Q X e m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q X m
    dsimp only [wp, wpRo]
    exact ⟨Op.wp_mono (fun r => (ih r m).mp), Op.wp_mono (fun r => (ih r m).mpr)⟩
  | roAddr sym k _ =>
    intro Q X m
    simp [wp, wpRo, RoState.empty]
  | fnAddr _ _ _ =>
    intro _ _ _; exact Iff.rfl
  | load t a k ih =>
    intro Q X m
    dsimp only [wp, wpRo, RoState.empty]
    rw [roLoadMem_empty]
    exact exists_congr fun v => and_congr_right fun _ => ih v m
  | store v a k ih =>
    intro Q X m
    dsimp only [wp, wpRo]
    exact and_congr_right fun _ => ih _
  | call f args k ih =>
    intro Q X m
    dsimp only [wp, wpRo]
    exact exists_congr fun P => exists_congr fun E =>
      and_congr_right fun _ => and_congr_left fun _ =>
        forall₂_congr fun r m' => imp_congr_right fun _ => ih r m'
  | callTable tbl idx args k ih =>
    intro Q X m
    dsimp only [wp, wpRo]
    exact exists_congr fun f => and_congr_right fun _ =>
      exists_congr fun P => exists_congr fun E =>
        and_congr_right fun _ => and_congr_left fun _ =>
          forall₂_congr fun r m' => imp_congr_right fun _ => ih r m'
  | callInd _ _ _ _ =>
    intro _ _ _; exact Iff.rfl
  | stackalloc size align body k ihb ihk =>
    intro Q X m
    dsimp only [wp, wpRo, RoState.empty]
    have hempty : ∀ (p : BitVec 64) (bs : List UInt8), (bs.At p).inter (∅ : Mem 64) = ∅ :=
      fun _ _ => ExtHashMap.eq_empty_iff_forall_not_mem.mpr fun k hk => by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
        exact ExtHashMap.not_mem_empty hk.2
    refine and_congr_right fun _ =>
      forall_congr' fun p => forall_congr' fun bs =>
        imp_congr_right fun _ => imp_congr_right fun _ =>
          Iff.trans (imp_iff_right (hempty p bs)).symm (imp_congr_right fun _ =>
            forall_congr' fun m_all => imp_congr_right fun _ =>
              forall_congr' fun done => imp_congr ?_ (ihb p done m_all))
    exact forall₂_congr fun res m_out => imp_congr_left
      (exists_congr fun m' => and_congr_right fun _ => ihk res m')
  | jnz c t e iht ihe =>
    intro Q X m
    dsimp only [wp, wpRo]
    exact and_congr (imp_congr_right fun _ => iht m) (imp_congr_right fun _ => ihe m)
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _; rfl
  | group bodies k ihb ihk =>
    intro Q X m
    dsimp only [wp, wpRo]
    refine forall_congr' fun Js => ?_
    have hcl : Closed Γ Q X (bodies Js) Js ↔ ClosedRo RoState.empty Γ Q X (bodies Js) Js := by
      rw [closed_iff, closedRo_iff]
      exact forall₃_congr fun _ i xs => forall_congr' fun m' => imp_congr_left (ihb Js i xs m')
    exact imp_congr hcl (ihk Js m)

theorem wp_iff_wpRo_empty {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (e : Expr Val Cont rs) : ∀ m, wp Γ Q X e m ↔ wpRo RoState.empty Γ Q X e m :=
  wp_iff_wpRo_empty_aux e

theorem Func.wp_iff_wpRo_empty {as rs : List Ty} (Γ : Env) (f : Func as rs)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.wp Γ f xs m Q X ↔ Func.wpRo RoState.empty Γ f xs m Q X :=
  _root_.LeanQbe.T.wp_iff_wpRo_empty (f Val Cont xs) m

private theorem wpRo_conseq_aux {ro₁ ro₂ : RoState} {Γ Γ' : Env} {rs : List Ty}
    (hro : ro₁.Extends ro₂)
    (hΓ : ∀ g as bs xs m P E, Γ g as bs xs m P E → Γ' g as bs xs m P E)
    (e : Expr Val Cont rs) :
    ∀ {Q Q' : Post rs} {X X' : XPost},
      (∀ vs m, Q vs m → Q' vs m) → (∀ f cs xs m, X f cs xs m → X' f cs xs m) →
      ∀ m, wpRo ro₁ Γ Q X e m → wpRo ro₂ Γ' Q' X' e m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q Q' X X' hQ hX m h
    dsimp only [wpRo] at h ⊢
    exact Op.wp_mono (fun r => ih r hQ hX m) h
  | roAddr sym k ih =>
    intro Q Q' X X' hQ hX m ⟨p, hp, h⟩
    exact ⟨p, hro.addr_mono sym p hp, ih p hQ hX m h⟩
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ h; exact False.elim h
  | load t a k ih =>
    intro Q Q' X X' hQ hX m ⟨v, hv, h⟩
    exact ⟨v, loadVal_roLoadMem_mono hro.mem_mono hv, ih v hQ hX m h⟩
  | store v a k ih =>
    intro Q Q' X X' hQ hX m ⟨hok, h⟩
    exact ⟨hok, ih hQ hX _ h⟩
  | call f args k ih =>
    intro Q Q' X X' hQ hX m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hΓ f _ _ _ m P E hG, fun r m' hr => ih r hQ hX m' (hP r m' hr),
      fun g cs xs m' he => hX g cs xs m' (hE g cs xs m' he)⟩
  | callTable tbl idx args k ih =>
    intro Q Q' X X' hQ hX m ⟨f, hf, P, E, hG, hP, hE⟩
    exact ⟨f, hf, P, E, hΓ f _ _ _ m P E hG, fun r m' hr => ih r hQ hX m' (hP r m' hr),
      fun g cs xs m' he => hX g cs xs m' (hE g cs xs m' he)⟩
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ h; exact False.elim h
  | stackalloc size align body k ihb ihk =>
    intro Q Q' X X' hQ hX m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj₂ m_all hm done hdone => ?_⟩
    have hdisj₁ : (bs.At p).inter ro₁.mem = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hk.2)
      have hk₂ : k ∈ ro₂.mem :=
        ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hro.mem_mono k b hb]; rfl)
      have h0 := eq_empty_iff_forall_not_mem.mp hdisj₂ k
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
      exact h0 ⟨hk.1, hk₂⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRo ro₁ Γ Q X (k res) m') → done res m_out :=
      fun res m_out ⟨m', hm', hk⟩ => hdone res m_out ⟨m', hm', ihk res hQ hX m' hk⟩
    exact ihb p done
      (fun r _ ⟨m', hm', hqr⟩ => ⟨m', hm', hQ r m' hqr⟩)
      (fun g cs xs _ hxm =>
        Std.ExtHashMap.sep_mono (fun _ hx => hX g cs xs _ hx) (fun _ hr => hr) hxm)
      m_all (h p bs hal hlen hdisj₁ m_all hm done hdone0)
  | jnz c t e iht ihe =>
    intro Q Q' X X' hQ hX m h
    exact ⟨fun hc => iht hQ hX m (h.1 hc), fun hc => ihe hQ hX m (h.2 hc)⟩
  | jump _ _ => intro _ _ _ _ _ _ _ h; exact h
  | ret _ => intro _ _ _ _ hQ _ m h; exact hQ _ m h
  | exit f _ => intro _ _ _ _ _ hX m h; exact hX f _ _ m h
  | hlt => intro _ _ _ _ _ _ _ h; exact h
  | group bodies k ihb ihk =>
    intro Q Q' X X' hQ hX m h Js hc
    refine ihk Js hQ hX m (h Js ?_)
    rw [closedRo_iff] at hc ⊢
    exact fun i xs m' hb => hc i xs m' (ihb Js i xs hQ hX m' hb)

/-- Full consequence and monotonicity rule for `wpRo` in `(ro, Γ, Q, X)`. -/
theorem wpRo_conseq {ro₁ ro₂ : RoState} {Γ Γ' : Env} {rs : List Ty}
    {Q Q' : Post rs} {X X' : XPost}
    (hro : ro₁.Extends ro₂)
    (hΓ : ∀ g as bs xs m P E, Γ g as bs xs m P E → Γ' g as bs xs m P E)
    (hQ : ∀ vs m, Q vs m → Q' vs m)
    (hX : ∀ f cs xs m, X f cs xs m → X' f cs xs m)
    (e : Expr Val Cont rs) : ∀ m, wpRo ro₁ Γ Q X e m → wpRo ro₂ Γ' Q' X' e m :=
  wpRo_conseq_aux hro hΓ e hQ hX

theorem wpRo_mono {ro : RoState} {Γ : Env} {rs : List Ty} {Q Q' : Post rs} {X X' : XPost}
    (hQ : ∀ vs m, Q vs m → Q' vs m) (hX : ∀ f cs xs m, X f cs xs m → X' f cs xs m)
    (e : Expr Val Cont rs) : ∀ m, wpRo ro Γ Q X e m → wpRo ro Γ Q' X' e m :=
  wpRo_conseq (RoState.Extends.refl ro) (fun _ _ _ _ _ _ _ h => h) hQ hX e

theorem wpRo_mono_ro {ro₁ ro₂ : RoState} {Γ₁ Γ₂ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hro : ro₁.Extends ro₂)
    (hΓ : ∀ g as bs xs m P E, Γ₁ g as bs xs m P E → Γ₂ g as bs xs m P E)
    (e : Expr Val Cont rs) : ∀ m, wpRo ro₁ Γ₁ Q X e m → wpRo ro₂ Γ₂ Q X e m :=
  wpRo_conseq hro hΓ (fun _ _ h => h) (fun _ _ _ _ h => h) e

theorem Func.wpRo_mono_ro {ro₁ ro₂ : RoState} {Γ₁ Γ₂ : Env} {as rs : List Ty}
    (hro : ro₁.Extends ro₂)
    (hΓ : ∀ g cs ds xs m P E, Γ₁ g cs ds xs m P E → Γ₂ g cs ds xs m P E)
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wpRo ro₁ Γ₁ f xs m Q X) : Func.wpRo ro₂ Γ₂ f xs m Q X :=
  _root_.LeanQbe.T.wpRo_mono_ro hro hΓ (f Val Cont xs) m h

theorem wpRo_loop1 {ro : RoState} {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    (body : Cont ts → Tup Val ts → Expr Val Cont rs)
    (entry : Cont ts → Expr Val Cont rs)
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) n xs m,
      (∀ n' ys m', n' < n → Inv n' ys m' → J ys m') →
      Inv n xs m → wpRo ro Γ Q X (body J xs) m)
    (hentry : ∀ J : Cont ts, (∀ n xs m, Inv n xs m → J xs m) → wpRo ro Γ Q X (entry J) m) :
    wpRo ro Γ Q X (loop1 body entry) m := by
  dsimp only [loop1, wpRo]
  intro ⟨J, ⟨⟩⟩ hc
  have hc : ∀ xs m, wpRo ro Γ Q X (body J xs) m → J xs m := hc.1
  apply hentry
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    exact fun xs m hinv => hc xs m (hbody J n xs m (fun n' ys m' h => ih n' h ys m') hinv)

/-! ## 5. SLRO Read-Only Frame Rule (Charguéraud & Pottier) & Mutable Frame Rule -/

private def RoDiagV (G : Ctx Val Val) : Prop :=
  ∀ p ∈ G, p.2.1 = p.2.2

private theorem roDiagV_cons {G : Ctx Val Val} {t : Ty} {v : Val t} (hG : RoDiagV G) :
    RoDiagV (⟨t, v, v⟩ :: G) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · rfl
  · exact hG p hp'

private theorem roDiagV_zip_self : {ts : List Ty} → (xs : Tup Val ts) →
    RoDiagV (Tup.zip xs xs)
  | [], () => fun _ h => nomatch h
  | _ :: _, (x, xs) => fun p hp => by
    cases hp with
    | head => rfl
    | tail _ hp => exact roDiagV_zip_self xs p hp

private theorem roDiagV_zip_append {G : Ctx Val Val} {ts : List Ty} {xs : Tup Val ts}
    (hG : RoDiagV G) : RoDiagV (Tup.zip xs xs ++ G) := by
  intro p hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact roDiagV_zip_self xs p h1
  · exact hG p h2

private theorem argRel_eq_val {G : Ctx Val Val} (hG : RoDiagV G) {t : Ty}
    {a₁ a₂ : Arg Val t} (h : ArgRel G t a₁ a₂) : a₁.val = a₂.val := by
  cases h with
  | var hm => exact hG _ hm
  | imm _ => rfl

private theorem trel_argRel_eq_vals {G : Ctx Val Val} (hG : RoDiagV G) :
    {ts : List Ty} → {as₁ as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → vals as₁ = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs =>
    Prod.ext (argRel_eq_val hG h) (trel_argRel_eq_vals hG hs)

/-- Lift a join-point continuation `J` across framing an immutable fragment `r`. -/
private def frameCont {ts : List Ty} (r : Mem 64) (J : Cont ts) : Cont ts :=
  fun xs m => m.inter r = ∅ → J xs (m.union r)

private def frameConts (r : Mem 64) : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => (frameCont r J, frameConts r Js)

private theorem frameConts_get (r : Mem 64) :
    {sig : List (List Ty)} → (Js : Tup Cont sig) → {ts : List Ty} → (i : Member ts sig) →
    (frameConts r Js).get i = frameCont r (Js.get i)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, Js), _, .there i => frameConts_get r Js i

private def FrameD (r : Mem 64) (D : Ctx Cont Cont) : Prop :=
  ∀ p ∈ D, ∀ xs m, m.inter r = ∅ → p.2.1 xs m → p.2.2 xs (m.union r)

private theorem frameD_zip (r : Mem 64) :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    FrameD r (Tup.zip (frameConts r Js) Js)
  | [], () => fun _ h => nomatch h
  | _ :: _, (J, Js) => fun p hp => by
    cases hp with
    | head => intro xs m hdisj h; exact h hdisj
    | tail _ hp => exact frameD_zip r Js p hp

private theorem wpRo_roFrame_aux {ro : RoState} {r : Mem 64} {Γ₁ Γ₂ : Env} {rs : List Ty}
    (hΓ : ∀ f as bs args m₁ P E, m₁.inter r = ∅ →
      Γ₁ f as bs args m₁ P E →
      Γ₂ f as bs args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m')
        (fun g cs xs m' => (E g cs xs ⋆ Eq r) m'))
    {G : Ctx Val Val} {D : Ctx Cont Cont}
    {e₁ e₂ : Expr Val Cont rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost},
    RoDiagV G → FrameD r D → ∀ {m : Mem 64}, m.inter r = ∅ →
    wpRo { ro with mem := ro.mem.union r } Γ₁ Q X e₁ m →
    wpRo ro Γ₂ (fun vs m' => (Q vs ⋆ Eq r) m') (fun g cs xs m' => (X g cs xs ⋆ Eq r) m')
      e₂ (m.union r) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m hdisj h
    cases hop with
    | mk code hargs =>
      dsimp only [wpRo, Op.wp] at h ⊢
      rw [← trel_argRel_eq_vals hG hargs]
      exact OpCode.wp_mono code _ (fun res => ih res res (roDiagV_zip_append hG) hD hdisj) h
  | roAddr sym _ ih =>
    intro Q X hG hD m hdisj ⟨p, hp, hk⟩
    exact ⟨p, hp, ih p p (roDiagV_cons hG) hD hdisj hk⟩
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ h; exact False.elim h
  | load t ha _ ih =>
    intro Q X hG hD m hdisj ⟨v, hv, hk⟩
    rw [argRel_eq_val hG ha] at hv
    rw [roLoadMem_roFrame_eq hdisj] at hv
    exact ⟨v, hv, ih v v (roDiagV_cons hG) hD hdisj hk⟩
  | @store _ _ _ v₁ v₂ _ _ _ _ hv ha _ ih =>
    intro Q X hG hD m hdisj ⟨hok, hk⟩
    rw [argRel_eq_val hG ha] at hok
    rw [argRel_eq_val hG hv, argRel_eq_val hG ha] at hk
    have hdisj' := storeMem_inter_eq_empty_of_disjoint hdisj (v := v₂.val) hok
    have hunion := storeMem_union_of_disjoint hdisj (v := v₂.val) hok
    refine ⟨storeOk_union_of_disjoint hdisj hok, ?_⟩
    rw [← hunion]
    exact ih hG hD hdisj' hk
  | call f hargs _ ih =>
    intro Q X hG hD m hdisj ⟨P, E, hcall, hP, hE⟩
    rw [trel_argRel_eq_vals hG hargs] at hcall
    refine ⟨fun vs m' => (P vs ⋆ Eq r) m', fun g cs xs m' => (E g cs xs ⋆ Eq r) m',
      hΓ f _ _ _ m P E hdisj hcall, ?_, ?_⟩
    · intro res m' hsep
      rw [sep_iff] at hsep
      rcases hsep with ⟨m₁, r', hu, hd, hp, rfl⟩
      rw [← hu]
      exact ih res res (roDiagV_zip_append hG) hD hd (hP res m₁ hp)
    · intro g cs xs m' hsep
      rw [sep_iff] at hsep ⊢
      rcases hsep with ⟨m₁, r', hu, hd, he, hre⟩
      exact ⟨m₁, r', hu, hd, hE g cs xs m₁ he, hre⟩
  | callTable tbl hidx hargs _ ih =>
    intro Q X hG hD m hdisj ⟨f, hf, P, E, hcall, hP, hE⟩
    rw [argRel_eq_val hG hidx] at hf
    rw [trel_argRel_eq_vals hG hargs] at hcall
    refine ⟨f, hf, fun vs m' => (P vs ⋆ Eq r) m', fun g cs xs m' => (E g cs xs ⋆ Eq r) m',
      hΓ f _ _ _ m P E hdisj hcall, ?_, ?_⟩
    · intro res m' hsep
      rw [sep_iff] at hsep
      rcases hsep with ⟨m₁, r', hu, hd, hp, rfl⟩
      rw [← hu]
      exact ih res res (roDiagV_zip_append hG) hD hd (hP res m₁ hp)
    · intro g cs xs m' hsep
      rw [sep_iff] at hsep ⊢
      rcases hsep with ⟨m₁, r', hu, hd, he, hre⟩
      exact ⟨m₁, r', hu, hd, hE g cs xs m₁ he, hre⟩
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ h; exact False.elim h
  | @stackalloc _ _ size align _ _ _ k₁ _ _ _ ihb ihk =>
    intro Q X hG hD m hdisj ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisjRo m_all hm done₂ hdone₂ => ?_⟩
    rw [sep_iff] at hm
    rcases hm with ⟨mr, seg, hu, hd_mr_seg, rfl, rfl⟩
    have hd_m_seg : m.inter (bs.At p) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      have h0 := eq_empty_iff_forall_not_mem.mp hd_mr_seg k
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at h0
      exact h0 ⟨Or.inl hk.1, hk.2⟩
    have hd_r_seg : r.inter (bs.At p) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      have h0 := eq_empty_iff_forall_not_mem.mp hd_mr_seg k
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at h0
      exact h0 ⟨Or.inr hk.1, hk.2⟩
    have hd_mseg_r : (m.union (bs.At p)).inter r = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at hk
      rcases hk.1 with hm_k | hs_k
      · have h0 := eq_empty_iff_forall_not_mem.mp hdisj k
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
        exact h0 ⟨hm_k, hk.2⟩
      · have h0 := eq_empty_iff_forall_not_mem.mp hd_r_seg k
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
        exact h0 ⟨hk.2, hs_k⟩
    have hm_all_eq : (m.union (bs.At p)).union r = m_all := by
      rw [← hu, mem_union_assoc, union_comm_of_disjoint (bs.At p) r (disjoint_symm hd_r_seg),
        ← mem_union_assoc]
    have hm₁ : (Eq m ⋆ bytes p bs) (m.union (bs.At p)) := by
      rw [sep_iff]
      exact ⟨m, bs.At p, rfl, hd_m_seg, rfl, rfl⟩
    let done₁ : Cont _ := frameCont r done₂
    have hD1 : FrameD r [⟨_, done₁, done₂⟩] := by
      intro q hq
      cases hq with
      | head => intro xs m₁ hd₁ h1; exact h1 hd₁
      | tail _ hq => exact nomatch hq
    have hdone₁ : ∀ res m_out₁,
        (∃ m₁', (Eq m₁' ⋆ region p size) m_out₁ ∧
          wpRo { ro with mem := ro.mem.union r } Γ₁ Q X (k₁ res) m₁') →
        done₁ res m_out₁ := by
      rintro res m_out₁ ⟨m₁', hsep', hk₁⟩ hd_out_r
      rw [sep_iff] at hsep'
      rcases hsep' with ⟨m₁'', seg', hu', hd', rfl, hreg'⟩
      have hd_m1_r : m₁'.inter r = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
        have h0 := eq_empty_iff_forall_not_mem.mp hd_out_r k
        rw [← hu', ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at h0
        exact h0 ⟨Or.inl hk.1, hk.2⟩
      have hd_seg_r : seg'.inter r = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
        have h0 := eq_empty_iff_forall_not_mem.mp hd_out_r k
        rw [← hu', ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at h0
        exact h0 ⟨Or.inr hk.1, hk.2⟩
      have hd_m1r_seg : (m₁'.union r).inter seg' = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at hk
        rcases hk.1 with h1 | h2
        · have h0 := eq_empty_iff_forall_not_mem.mp hd' k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨h1, hk.2⟩
        · have h0 := eq_empty_iff_forall_not_mem.mp hd_seg_r k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨hk.2, h2⟩
      have hu_out : (m₁'.union r).union seg' = m_out₁.union r := by
        rw [← hu', mem_union_assoc, union_comm_of_disjoint r seg' (disjoint_symm hd_seg_r),
          ← mem_union_assoc]
      exact hdone₂ res (m_out₁.union r)
        ⟨m₁'.union r, sep_iff.mpr ⟨m₁'.union r, seg', hu_out, hd_m1r_seg, rfl, hreg'⟩,
          ihk res res (roDiagV_zip_append hG) hD hd_m1_r hk₁⟩
    have hdisjRoR : (bs.At p).inter (ro.mem.union r) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff] at hk
      rcases hk.2 with hro_k | hr_k
      · have h0 := eq_empty_iff_forall_not_mem.mp hdisjRo k
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
        exact h0 ⟨hk.1, hro_k⟩
      · have h0 := eq_empty_iff_forall_not_mem.mp hd_r_seg k
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
        exact h0 ⟨hr_k, hk.1⟩
    have hbody := ihb p p done₁ done₂ (roDiagV_cons hG) hD1 hd_mseg_r
      (h p bs hal hlen hdisjRoR (m.union (bs.At p)) hm₁ done₁ hdone₁)
    rw [hm_all_eq] at hbody
    refine wpRo_mono ?_ ?_ _ m_all hbody
    · intro vs m_out hsep
      rw [sep_iff] at hsep
      rcases hsep with ⟨m_a, r', hu_a, hd_a, ⟨m₁', hsep₁, hq₁⟩, rfl⟩
      rw [sep_iff] at hsep₁
      rcases hsep₁ with ⟨_, seg', hu₁, hd₁, rfl, hreg'⟩
      have hd_m1_r : m₁'.inter r = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
        have h0 := eq_empty_iff_forall_not_mem.mp hd_a k
        rw [← hu₁, ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at h0
        exact h0 ⟨Or.inl hk.1, hk.2⟩
      have hd_seg_r : seg'.inter r = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
        have h0 := eq_empty_iff_forall_not_mem.mp hd_a k
        rw [← hu₁, ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at h0
        exact h0 ⟨Or.inr hk.1, hk.2⟩
      have hd_m1r_seg : (m₁'.union r).inter seg' = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at hk
        rcases hk.1 with h1 | h2
        · have h0 := eq_empty_iff_forall_not_mem.mp hd₁ k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨h1, hk.2⟩
        · have h0 := eq_empty_iff_forall_not_mem.mp hd_seg_r k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨hk.2, h2⟩
      refine ⟨m₁'.union r, sep_iff.mpr ⟨m₁'.union r, seg', ?_, hd_m1r_seg, rfl, hreg'⟩,
        sep_iff.mpr ⟨m₁', r, rfl, hd_m1_r, hq₁, rfl⟩⟩
      rw [← hu_a, ← hu₁, mem_union_assoc,
        union_comm_of_disjoint r seg' (disjoint_symm hd_seg_r), ← mem_union_assoc]
    · intro g cs xs m_out hsep
      rw [sep_assoc, sep_comm (region p size) (Eq r), ← sep_assoc] at hsep
      exact hsep
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m hdisj h
    dsimp only [wpRo] at h ⊢
    rw [argRel_eq_val hG hc] at h
    exact ⟨fun ht => iht hG hD hdisj (h.1 ht), fun hf => ihe hG hD hdisj (h.2 hf)⟩
  | jump hj hargs =>
    intro Q X hG hD m hdisj h
    dsimp only [wpRo] at h ⊢
    rw [← trel_argRel_eq_vals hG hargs]
    exact hD _ hj _ m hdisj h
  | ret hvs =>
    intro Q X hG _ m hdisj h
    dsimp only [wpRo] at h ⊢
    rw [← trel_argRel_eq_vals hG hvs]
    rw [sep_iff]
    exact ⟨m, r, rfl, hdisj, h, rfl⟩
  | exit f hargs =>
    intro Q X hG _ m hdisj h
    dsimp only [wpRo] at h ⊢
    rw [← trel_argRel_eq_vals hG hargs]
    rw [sep_iff]
    exact ⟨m, r, rfl, hdisj, h, rfl⟩
  | hlt => intro _ _ _ _ _ _ h; exact False.elim h
  | @group _ D' _ b₁ _ _ _ _ _ ihb ihk =>
    intro Q X hG hD m hdisj h Js hc
    have hD' : FrameD r (Tup.zip (frameConts r Js) Js ++ D') := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact frameD_zip r Js p hp
      · exact hD p hp
    have hcl : ClosedRo { ro with mem := ro.mem.union r } Γ₁ Q X
        (b₁ (frameConts r Js)) (frameConts r Js) := by
      rw [closedRo_iff] at hc ⊢
      intro ts i xs m₁ hwp
      rw [frameConts_get]
      intro hdisj₁
      exact hc i xs (m₁.union r)
        (ihb (frameConts r Js) Js i xs xs (roDiagV_zip_append hG) hD' hdisj₁ hwp)
    exact ihk (frameConts r Js) Js hG hD' hdisj (h (frameConts r Js) hcl)

/-- **SLRO Read-Only Frame Rule** (Charguéraud & Pottier): a disjoint mutable heap fragment `r`
may be temporarily moved into `ro.mem`, enforcing that `f` only reads from `r` and guaranteeing
that `r` is returned unmodified (`⋆ Eq r`). -/
theorem Func.wpRo_roFrame {ro : RoState} {r : Mem 64} {Γ₁ Γ₂ : Env} {as rs : List Ty}
    (hΓ : ∀ f as' bs' args m₁ P E, m₁.inter r = ∅ →
      Γ₁ f as' bs' args m₁ P E →
      Γ₂ f as' bs' args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m')
        (fun g cs xs m' => (E g cs xs ⋆ Eq r) m'))
    {fn : Func as rs} (hwf : fn.Wf) {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (hdisj : m.inter r = ∅)
    (hwp : Func.wpRo { ro with mem := ro.mem.union r } Γ₁ fn xs m Q X) :
    Func.wpRo ro Γ₂ fn xs (m.union r)
      (fun vs m' => (Q vs ⋆ Eq r) m')
      (fun g cs xs m' => (X g cs xs ⋆ Eq r) m') :=
  wpRo_roFrame_aux hΓ (hwf Val Val Cont Cont xs xs) (roDiagV_zip_self xs)
    (fun _ h => nomatch h) hdisj hwp

/-- Leaf/no-call specialization of the SLRO Read-Only Frame Rule (`Func.wpRo_roFrame`). -/
theorem Func.wpRo_roFrame_pure {ro : RoState} {r : Mem 64} {Γ : Env} {as rs : List Ty}
    {fn : Func as rs} (hwf : fn.Wf) {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (hdisj : m.inter r = ∅)
    (hwp : Func.wpRo { ro with mem := ro.mem.union r }
      (fun _ _ _ _ _ _ _ => False) fn xs m Q X) :
    Func.wpRo ro Γ fn xs (m.union r)
      (fun vs m' => (Q vs ⋆ Eq r) m')
      (fun g cs xs m' => (X g cs xs ⋆ Eq r) m') :=
  Func.wpRo_roFrame (fun _ _ _ _ _ _ _ _ h => False.elim h) hwf hdisj hwp

/-- Standard mutable frame rule for `Func.wpRo`, derived from `wpRo_mono_ro` + `wpRo_roFrame`
when `r` is disjoint from both `m` and `ro.mem`. -/
theorem Func.wpRo_frame {ro : RoState} {r : Mem 64} {Γ₁ Γ₂ : Env} {as rs : List Ty}
    (hΓ : ∀ f as' bs' args m₁ P E, m₁.inter r = ∅ →
      Γ₁ f as' bs' args m₁ P E →
      Γ₂ f as' bs' args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m')
        (fun g cs xs m' => (E g cs xs ⋆ Eq r) m'))
    {fn : Func as rs} (hwf : fn.Wf) {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (hdisj : m.inter r = ∅) (hdisjRo : ro.mem.inter r = ∅)
    (hwp : Func.wpRo ro Γ₁ fn xs m Q X) :
    Func.wpRo ro Γ₂ fn xs (m.union r)
      (fun vs m' => (Q vs ⋆ Eq r) m')
      (fun g cs xs m' => (X g cs xs ⋆ Eq r) m') := by
  have hext : ro.Extends { ro with mem := ro.mem.union r } := by
    refine ⟨fun _ _ h => h, fun k b hk => ?_⟩
    rw [union_comm_of_disjoint ro.mem r hdisjRo]
    simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk]
  exact Func.wpRo_roFrame hΓ hwf hdisj
    (Func.wpRo_mono_ro hext (fun _ _ _ _ _ _ _ h => h) hwp)

/-! ## 6. Separation-Logic `rodataMem` Splitting & Packing Soundness -/

theorem rodataMem_mono_addr {addr₁ addr₂ : RoEnv}
    (haddr : ∀ s p, addr₁ s = some p → addr₂ s = some p) :
    ∀ {ds : List RodataDef} {m : Mem 64}, rodataMem addr₁ ds m → rodataMem addr₂ ds m
  | [], _, h => h
  | d :: ds, _, ⟨p, hp, hal, hdvd, hlt, hsep⟩ => by
    rw [sep_iff] at hsep
    rcases hsep with ⟨a, b, hu, hd, ha, hb⟩
    refine ⟨p, haddr d.name p hp, hal, hdvd, hlt, ?_⟩
    rw [sep_iff]
    exact ⟨a, b, hu, hd, ha, rodataMem_mono_addr haddr hb⟩

theorem rodataMem_append (addr : RoEnv) :
    ∀ (ds₁ ds₂ : List RodataDef),
      rodataMem addr (ds₁ ++ ds₂) = (rodataMem addr ds₁ ⋆ rodataMem addr ds₂)
  | [], ds₂ => by
    simp only [List.nil_append, rodataMem, emp_sep]
  | d :: ds₁, ds₂ => by
    funext m
    apply propext
    constructor
    · rintro ⟨p, hp, hal, hdvd, hlt, hsep⟩
      change (Eq (d.evalBytes.At p) ⋆ rodataMem addr (ds₁ ++ ds₂)) m at hsep
      rw [rodataMem_append addr ds₁ ds₂, ← sep_assoc, sep_iff] at hsep
      rcases hsep with ⟨m₁, m₂, hu, hd, hm₁, hm₂⟩
      rw [sep_iff]
      exact ⟨m₁, m₂, hu, hd, ⟨p, hp, hal, hdvd, hlt, hm₁⟩, hm₂⟩
    · intro hsep
      rw [sep_iff] at hsep
      rcases hsep with ⟨m₁, m₂, hu, hd, ⟨p, hp, hal, hdvd, hlt, hm₁⟩, hm₂⟩
      refine ⟨p, hp, hal, hdvd, hlt, ?_⟩
      change (Eq (d.evalBytes.At p) ⋆ rodataMem addr (ds₁ ++ ds₂)) m
      rw [rodataMem_append addr ds₁ ds₂, ← sep_assoc, sep_iff]
      exact ⟨m₁, m₂, hu, hd, hm₁, hm₂⟩

theorem rodataMem_lookup {addr : RoEnv} :
    ∀ {ds : List RodataDef} {d : RodataDef} {m : Mem 64},
      d ∈ ds → rodataMem addr ds m →
      ∃ p R, addr d.name = some p ∧ 0 < d.align ∧ d.align ∣ p.toNat ∧
        p.toNat + d.byteSize < 2 ^ 64 ∧ (Eq ((d.evalBytes).At p) ⋆ R) m
  | [], _, _, hmem, _ => nomatch hmem
  | d' :: ds, d, m, hmem, ⟨p, hp, hal, hdvd, hlt, hsep⟩ => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨p, rodataMem addr ds, hp, hal, hdvd, hlt, hsep⟩
    · rw [sep_iff] at hsep
      rcases hsep with ⟨m₁, m₂, hu, hd, rfl, hm₂⟩
      rcases rodataMem_lookup hmem' hm₂ with ⟨q, R, hq, hal', hdvd', hlt', hsep'⟩
      refine ⟨q, Eq ((d'.evalBytes).At p) ⋆ R, hq, hal', hdvd', hlt', ?_⟩
      rw [sep_comm_l, sep_iff]
      exact ⟨(d'.evalBytes).At p, m₂, hu, hd, rfl, hsep'⟩

private theorem alignUp_ge (n align : Nat) : n ≤ alignUp n align := by
  unfold alignUp
  dsimp only
  split
  · omega
  · split <;> omega

private theorem alignUp_dvd {n align : Nat} (hpos : 0 < align) : align ∣ alignUp n align := by
  unfold alignUp
  dsimp only
  have hne : (align == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · next hrem =>
    simp only [beq_iff_eq] at hrem
    exact Nat.dvd_of_mod_eq_zero hrem
  · next hrem =>
    simp only [beq_iff_eq] at hrem
    have hlt : n % align < align := Nat.mod_lt n hpos
    refine ⟨n / align + 1, ?_⟩
    have hdiv := Nat.div_add_mod n align
    rw [Nat.mul_add, Nat.mul_one]
    omega

private theorem packRodataAux_sound :
    ∀ (ds : List RodataDef) (cur : Nat) (ro : RoState) (endCur : Nat),
      cur < 2 ^ 64 →
      (ds.map RodataDef.name).Nodup →
      packRodataAux cur ds = .ok (ro, endCur) →
      cur ≤ endCur ∧ endCur < 2 ^ 64 ∧
      (∀ s p, ro.addr s = some p → s ∈ ds.map RodataDef.name) ∧
      (∀ k ∈ ro.mem, cur ≤ k.toNat ∧ k.toNat < endCur) ∧
      rodataMem ro.addr ds ro.mem
  | [], cur, ro, endCur, hcur, _, h => by
    simp only [packRodataAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Nat.le_refl _, hcur, ?_, ?_, by simp only [rodataMem, RoState.empty, emp_iff]⟩
    · intro s p hp; simp [RoState.empty] at hp
    · intro k hk; exact absurd hk ExtHashMap.not_mem_empty
  | d :: ds, cur, ro, endCur, hcur, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold packRodataAux at h
    dsimp only at h
    split at h
    · cases h
    · next halign =>
      have halign' : d.alignOk = true := by
        cases hc : d.alignOk <;> simp [hc] at halign ⊢
      split at h
      · cases h
      · next hlt =>
        have hlt' : alignUp cur d.align + d.byteSize < 2 ^ 64 := by
          by_cases hc : alignUp cur d.align + d.byteSize < 2 ^ 64
          · exact hc
          · exact False.elim (hlt (by simp [hc]))
        cases hrest : packRodataAux (alignUp cur d.align + d.byteSize) ds with
        | error e => rw [hrest] at h; cases h
        | ok res =>
          rcases res with ⟨rest, endCur'⟩
          rw [hrest] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hpos : 0 < d.align := RodataDef.alignOk_pos halign'
          have hge : cur ≤ alignUp cur d.align := alignUp_ge cur d.align
          have hdvd : d.align ∣ alignUp cur d.align := alignUp_dvd hpos
          have ih := packRodataAux_sound ds (alignUp cur d.align + d.byteSize) rest endCur'
            hlt' hnd.2 hrest
          rcases ih with ⟨hleEnd, hendLt, hdomRest, hmemRest, hroRest⟩
          have hpToNat : (BitVec.ofNat 64 (alignUp cur d.align)).toNat = alignUp cur d.align := by
            simp only [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (by omega)
          have hAtRange : ∀ k ∈ (d.evalBytes).At (BitVec.ofNat 64 (alignUp cur d.align)),
              alignUp cur d.align ≤ k.toNat ∧ k.toNat < alignUp cur d.align + d.byteSize := by
            intro k hk
            rw [mem_At_iff] at hk
            rcases hk with ⟨i, hi, rfl⟩
            rw [RodataDef.evalBytes_length] at hi
            have hsum : (BitVec.ofNat 64 (alignUp cur d.align) + BitVec.ofNat 64 i).toNat =
                alignUp cur d.align + i := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            omega
          have hdisj : ((d.evalBytes).At (BitVec.ofNat 64 (alignUp cur d.align))).inter
              rest.mem = ∅ := by
            rw [ExtHashMap.eq_empty_iff_forall_not_mem]
            intro k hk
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
            have h1 := hAtRange k hk.1
            have h2 := hmemRest k hk.2
            omega
          refine ⟨by omega, hendLt, ?_, ?_, ?_⟩
          · intro s p hp
            dsimp only at hp
            by_cases hsd : s = d.name
            · subst hsd; exact List.mem_cons_self
            · have hbeq : (s == d.name) = false := beq_false_of_ne hsd
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hp
              exact List.mem_cons_of_mem _ (hdomRest s p hp)
          · intro k hk
            rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
            rcases hk with h1 | h2
            · have := hAtRange k h1; omega
            · have := hmemRest k h2; omega
          · refine ⟨BitVec.ofNat 64 (alignUp cur d.align), ?_, hpos, ?_, ?_, ?_⟩
            · simp
            · rw [hpToNat]; exact hdvd
            · rw [hpToNat]; exact hlt'
            · rw [sep_iff]
              refine ⟨(d.evalBytes).At (BitVec.ofNat 64 (alignUp cur d.align)), rest.mem,
                rfl, hdisj, rfl, ?_⟩
              refine rodataMem_mono_addr (fun s q hq => ?_) hroRest
              have hmemS : s ∈ ds.map RodataDef.name := hdomRest s q hq
              have hne : s ≠ d.name := fun heq => hnd.1 (heq ▸ hmemS)
              have hbeq : (s == d.name) = false := beq_false_of_ne hne
              simp [hbeq, hq]

/-- Soundness of `packRodata`: produces distinct symbol names, certifies all entries are
relocation-free, and establishes a valid `rodataMem` layout. -/
theorem packRodata_rodataMem_noRelocs {base : BitVec 64} {ds : List RodataDef} {ro : RoState}
    (h : packRodata base ds = .ok ro) :
    (ds.map RodataDef.name).Nodup ∧ (∀ d ∈ ds, d.hasRelocs = false) ∧
      rodataMem ro.addr ds ro.mem := by
  unfold packRodata at h
  split at h
  · cases h
  · next hnd =>
    split at h
    · cases h
    · next hrel =>
      have hnd' : listNodup (ds.map RodataDef.name) = true := by
        cases hc : listNodup (ds.map RodataDef.name) <;> simp [hc] at hnd ⊢
      have hnodup : (ds.map RodataDef.name).Nodup := listNodup_nodup hnd'
      have hnoRel : ∀ d ∈ ds, d.hasRelocs = false := by
        have hfalse : ds.any RodataDef.hasRelocs = false := by
          cases hc : ds.any RodataDef.hasRelocs <;> simp [hc] at hrel ⊢
        intro d hd
        cases ht : d.hasRelocs with
        | false => rfl
        | true =>
          have hany : ds.any RodataDef.hasRelocs = true := List.any_eq_true.mpr ⟨d, hd, ht⟩
          rw [hany] at hfalse; cases hfalse
      cases haux : packRodataAux base.toNat ds with
      | error e => rw [haux] at h; cases h
      | ok res =>
        rcases res with ⟨ro', endCur⟩
        rw [haux] at h
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨hnodup, hnoRel, (packRodataAux_sound ds base.toNat ro' endCur (BitVec.isLt base)
          hnodup haux).2.2.2.2⟩

/-- Soundness of `packRodata`: produces distinct symbol names and a valid `rodataMem` layout. -/
theorem packRodata_rodataMem {base : BitVec 64} {ds : List RodataDef} {ro : RoState}
    (h : packRodata base ds = .ok ro) :
    (ds.map RodataDef.name).Nodup ∧ rodataMem ro.addr ds ro.mem :=
  let ⟨hnd, _, hmem⟩ := packRodata_rodataMem_noRelocs h
  ⟨hnd, hmem⟩

/-- Every `.rodata` entry accepted by `packRodata` is relocation-free (`hasRelocs = false`). -/
theorem packRodata_noRelocs {base : BitVec 64} {ds : List RodataDef} {ro : RoState}
    (h : packRodata base ds = .ok ro) : ∀ d ∈ ds, d.hasRelocs = false :=
  (packRodata_rodataMem_noRelocs h).2.1

/-! ## 7. `Module` / `ModuleOkRo` Conformance & Zero-Rodata Compatibility -/

theorem RoState.ofModule_conforms {base : BitVec 64} {M : Module} {ro : RoState}
    (h : RoState.ofModule base M = .ok ro) : RoState.Conforms M ro := by
  have ⟨hnd, hnoRel, hmem⟩ := packRodata_rodataMem_noRelocs h
  exact ⟨hnd, hnoRel, Std.ExtHashMap.emp, by rwa [Std.ExtHashMap.sep_emp]⟩

theorem RoState.Conforms.noRelocs {M : Module} {ro : RoState} (hconf : RoState.Conforms M ro) :
    ∀ d ∈ M.rodata, d.hasRelocs = false :=
  hconf.2.1

/-- Project a single `.rodata` symbol's address, alignment, bounds, and byte slice from
`RoState.Conforms M ro`. -/
theorem RoState.Conforms.lookup {M : Module} {ro : RoState} (hconf : RoState.Conforms M ro)
    {d : RodataDef} (hd : d ∈ M.rodata) :
    ∃ p R, ro.addr d.name = some p ∧ 0 < d.align ∧ d.align ∣ p.toNat ∧
      p.toNat + d.byteSize < 2 ^ 64 ∧ (Eq ((d.evalBytes).At p) ⋆ R) ro.mem := by
  rcases hconf.2.2 with ⟨R₀, hsep⟩
  rw [sep_iff] at hsep
  rcases hsep with ⟨m₁, m₂, hu, hd', hm₁, hm₂⟩
  rcases rodataMem_lookup hd hm₁ with ⟨p, R₁, hp, hal, hdvd, hlt, hsep₁⟩
  refine ⟨p, R₁ ⋆ R₀, hp, hal, hdvd, hlt, ?_⟩
  rw [← Std.ExtHashMap.sep_assoc, sep_iff]
  exact ⟨m₁, m₂, hu, hd', hsep₁, hm₂⟩

/-- Zero-rodata compatibility: lift any legacy `ModuleOk Γ M` (`M.rodata = []`, no `.roAddr`)
into `ModuleOkRo (fun _ => Γ) M`. -/
theorem ModuleOkRo.of_moduleOk_empty {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hroEmpty : M.rodata = [])
    (hroOk : ∀ fn ∈ M.fns, fn.roOk []) :
    ModuleOkRo (fun _ => Γ) M := by
  refine ⟨?_, ?_, fun _ _ _ _ _ _ _ _ _ _ h => h, fun ro _ pre fn post hsplit => ?_⟩
  · simpa [Module.allNamesNodup, Module.namesNodup, Module.allNames, Module.roNames, hroEmpty]
      using hM.nodup
  · intro d hd; rw [hroEmpty] at hd; exact nomatch hd
  · have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre fn post hsplit
    have hmem : fn ∈ M.fns := hsplit ▸ by simp
    refine ⟨hwf, hcalls, ?_, fun xs m Q X hs => ?_⟩
    · simpa [Module.roNames, hroEmpty] using hroOk fn hmem
    · have hwp0 : Func.wpRo RoState.empty Γ fn.body xs m Q X :=
        (Func.wp_iff_wpRo_empty Γ fn.body xs m Q X).mp (hwp xs m Q X hs)
      have hext : RoState.empty.Extends ro :=
        { addr_mono := fun _ _ hp => nomatch hp
          mem_mono := fun _ _ hm => by
            simp only [RoState.empty, Std.ExtHashMap.getElem?_empty] at hm
            exact nomatch hm }
      exact Func.wpRo_mono_ro hext (fun _ _ _ _ _ _ _ h => h) hwp0

/-- Zero-rodata compatibility: project `ModuleOkRo Γ M` back to `ModuleOk (Γ RoState.empty) M`
whenever `M.rodata = []`. -/
theorem ModuleOkRo.to_moduleOk_empty {Γ : RoState → Env} {M : Module}
    (hM : ModuleOkRo Γ M) (hroEmpty : M.rodata = []) :
    ModuleOk (Γ RoState.empty) M := by
  have hconf : RoState.Conforms M RoState.empty := by
    refine ⟨by simp [Module.roNames, hroEmpty],
      (fun d hd => by rw [hroEmpty] at hd; exact nomatch hd), Std.ExtHashMap.emp, ?_⟩
    simp [hroEmpty, rodataMem, Std.ExtHashMap.sep_emp, emp_iff, RoState.empty]
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · simpa [Module.allNamesNodup, Module.namesNodup, Module.allNames, Module.roNames, hroEmpty]
      using hM.allNodup
  · have ⟨hwf, hcalls, _, hwp⟩ := hM.fnsOk RoState.empty hconf pre fn post hsplit
    exact ⟨hwf, hcalls, fun xs m Q X hs =>
      (Func.wp_iff_wpRo_empty (Γ RoState.empty) fn.body xs m Q X).mpr (hwp xs m Q X hs)⟩

/-! ## 8. Unified `wpRoInd` Consequence, Equivalence & Frame Lemmas -/

private theorem wpRoInd_conseq_aux {ro₁ ro₂ : RoState} {Γ Γ' : Env} {Ψ Ψ' : CodeSpecEnv}
    {rs : List Ty} (hro : ro₁.CodeExtends ro₂)
    (hΓ : ∀ g as bs xs m P E, Γ g as bs xs m P E → Γ' g as bs xs m P E)
    (hΨ : ∀ p as bs xs m P E, Ψ p as bs xs m P E → Ψ' p as bs xs m P E)
    (e : Expr Val Cont rs) :
    ∀ {Q Q' : Post rs} {X X' : XPost},
      (∀ vs m, Q vs m → Q' vs m) → (∀ f cs xs m, X f cs xs m → X' f cs xs m) →
      ∀ m, wpRoInd ro₁ Γ Ψ Q X e m → wpRoInd ro₂ Γ' Ψ' Q' X' e m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q Q' X X' hQ hX m h
    dsimp only [wpRoInd] at h ⊢
    exact Op.wp_mono (fun r => ih r hQ hX m) h
  | roAddr sym k ih =>
    intro Q Q' X X' hQ hX m ⟨p, hp, h⟩
    exact ⟨p, hro.addr_mono sym p hp, ih p hQ hX m h⟩
  | fnAddr sym k ih =>
    intro Q Q' X X' hQ hX m ⟨p, hp, h⟩
    exact ⟨p, hro.codeAddr_mono sym p hp, ih p hQ hX m h⟩
  | load t a k ih =>
    intro Q Q' X X' hQ hX m ⟨v, hv, h⟩
    exact ⟨v, loadVal_roLoadMem_mono hro.mem_mono hv, ih v hQ hX m h⟩
  | store v a k ih =>
    intro Q Q' X X' hQ hX m ⟨hok, h⟩
    exact ⟨hok, ih hQ hX _ h⟩
  | call f args k ih =>
    intro Q Q' X X' hQ hX m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hΓ f _ _ _ m P E hG, fun r m' hr => ih r hQ hX m' (hP r m' hr),
      fun g cs xs m' he => hX g cs xs m' (hE g cs xs m' he)⟩
  | callTable tbl idx args k ih =>
    intro Q Q' X X' hQ hX m ⟨f, hf, P, E, hG, hP, hE⟩
    exact ⟨f, hf, P, E, hΓ f _ _ _ m P E hG, fun r m' hr => ih r hQ hX m' (hP r m' hr),
      fun g cs xs m' he => hX g cs xs m' (hE g cs xs m' he)⟩
  | callInd fn args k ih =>
    intro Q Q' X X' hQ hX m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hΨ fn.val _ _ _ m P E hG, fun r m' hr => ih r hQ hX m' (hP r m' hr),
      fun g cs xs m' he => hX g cs xs m' (hE g cs xs m' he)⟩
  | stackalloc size align body k ihb ihk =>
    intro Q Q' X X' hQ hX m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj₂ m_all hm done hdone => ?_⟩
    have hdisj₁ : (bs.At p).inter ro₁.mem = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hk.2)
      have hk₂ : k ∈ ro₂.mem :=
        ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hro.mem_mono k b hb]; rfl)
      have h0 := eq_empty_iff_forall_not_mem.mp hdisj₂ k
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
      exact h0 ⟨hk.1, hk₂⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRoInd ro₁ Γ Ψ Q X (k res) m') → done res m_out :=
      fun res m_out ⟨m', hm', hk⟩ => hdone res m_out ⟨m', hm', ihk res hQ hX m' hk⟩
    exact ihb p done
      (fun r _ ⟨m', hm', hqr⟩ => ⟨m', hm', hQ r m' hqr⟩)
      (fun g cs xs _ hxm =>
        Std.ExtHashMap.sep_mono (fun _ hx => hX g cs xs _ hx) (fun _ hr => hr) hxm)
      m_all (h p bs hal hlen hdisj₁ m_all hm done hdone0)
  | jnz c t e iht ihe =>
    intro Q Q' X X' hQ hX m h
    exact ⟨fun hc => iht hQ hX m (h.1 hc), fun hc => ihe hQ hX m (h.2 hc)⟩
  | jump _ _ => intro _ _ _ _ _ _ _ h; exact h
  | ret _ => intro _ _ _ _ hQ _ m h; exact hQ _ m h
  | exit f _ => intro _ _ _ _ _ hX m h; exact hX f _ _ m h
  | hlt => intro _ _ _ _ _ _ _ h; exact h
  | group bodies k ihb ihk =>
    intro Q Q' X X' hQ hX m h Js hc
    refine ihk Js hQ hX m (h Js ?_)
    rw [closedRoInd_iff] at hc ⊢
    exact fun i xs m' hb => hc i xs m' (ihb Js i xs hQ hX m' hb)

/-- Full consequence and monotonicity rule for `wpRoInd` in `(ro, Γ, Ψ, Q, X)`. -/
theorem wpRoInd_conseq {ro₁ ro₂ : RoState} {Γ Γ' : Env} {Ψ Ψ' : CodeSpecEnv} {rs : List Ty}
    {Q Q' : Post rs} {X X' : XPost}
    (hro : ro₁.CodeExtends ro₂)
    (hΓ : ∀ g as bs xs m P E, Γ g as bs xs m P E → Γ' g as bs xs m P E)
    (hΨ : ∀ p as bs xs m P E, Ψ p as bs xs m P E → Ψ' p as bs xs m P E)
    (hQ : ∀ vs m, Q vs m → Q' vs m)
    (hX : ∀ f cs xs m, X f cs xs m → X' f cs xs m)
    (e : Expr Val Cont rs) : ∀ m, wpRoInd ro₁ Γ Ψ Q X e m → wpRoInd ro₂ Γ' Ψ' Q' X' e m :=
  wpRoInd_conseq_aux hro hΓ hΨ e hQ hX

theorem wpRoInd_mono {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q Q' : Post rs} {X X' : XPost}
    (hQ : ∀ vs m, Q vs m → Q' vs m) (hX : ∀ f cs xs m, X f cs xs m → X' f cs xs m)
    (e : Expr Val Cont rs) : ∀ m, wpRoInd ro Γ Ψ Q X e m → wpRoInd ro Γ Ψ Q' X' e m :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) hQ hX e

/-- Lift any legacy `wpRo` derivation unconditionally into `wpRoInd` for any `Ψ`. -/
theorem wpRo_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    (e : Expr Val Cont rs) :
    ∀ {Q : Post rs} {X : XPost} (m : Mem 64), wpRo ro Γ Q X e m → wpRoInd ro Γ Ψ Q X e m := by
  induction e using Expr.induct with
  | let_ op k ih => intro Q X m h; exact Op.wp_mono (fun r => ih r m) h
  | roAddr sym k ih => intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, ih p m h⟩
  | fnAddr _ _ _ => intro _ _ _ h; exact False.elim h
  | load t a k ih => intro Q X m ⟨v, hv, h⟩; exact ⟨v, hv, ih v m h⟩
  | store v a k ih => intro Q X m ⟨hok, h⟩; exact ⟨hok, ih _ h⟩
  | call f args k ih =>
    intro Q X m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hG, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | callTable tbl idx args k ih =>
    intro Q X m ⟨f, hf, P, E, hG, hP, hE⟩
    exact ⟨f, hf, P, E, hG, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | callInd _ _ _ _ => intro _ _ _ h; exact False.elim h
  | stackalloc size align body k ihb ihk =>
    intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    exact ihb p done m_all (h p bs hal hlen hdisj m_all hm done fun res m_out ⟨m', hm', hk⟩ =>
      hdone res m_out ⟨m', hm', ihk res m' hk⟩)
  | jnz c t e iht ihe => intro Q X m h; exact ⟨fun hc => iht m (h.1 hc), fun hc => ihe m (h.2 hc)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | group bodies k ihb ihk =>
    intro Q X m h Js hc
    refine ihk Js m (h Js ?_)
    rw [closedRo_iff]; rw [closedRoInd_iff] at hc
    exact fun i xs m' hb => hc i xs m' (ihb Js i xs m' hb)

/-- At `ro = RoState.empty` and empty `Ψ`, `wp` and `wpRoInd` are logically equivalent. -/
theorem wp_iff_wpRoInd_empty {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (e : Expr Val Cont rs) :
    ∀ m, wp Γ Q X e m ↔ wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) Q X e m := by
  have aux : ∀ (e : Expr Val Cont rs) {Q : Post rs} {X : XPost} (m : Mem 64),
      wpRo RoState.empty Γ Q X e m ↔
        wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) Q X e m := by
    intro e
    induction e using Expr.induct with
    | let_ op k ih =>
      intro Q X m; dsimp only [wpRo, wpRoInd]
      exact ⟨Op.wp_mono (fun r => (ih r m).mp), Op.wp_mono (fun r => (ih r m).mpr)⟩
    | roAddr sym k ih =>
      intro Q X m; simp [wpRo, wpRoInd, RoState.empty]
    | fnAddr _ _ _ =>
      intro Q X m; simp [wpRo, wpRoInd, RoState.empty]
    | load t a k ih =>
      intro Q X m; dsimp only [wpRo, wpRoInd]
      exact exists_congr fun v => and_congr_right fun _ => ih v m
    | store v a k ih =>
      intro Q X m; dsimp only [wpRo, wpRoInd]
      exact and_congr_right fun _ => ih _
    | call f args k ih =>
      intro Q X m; dsimp only [wpRo, wpRoInd]
      exact exists_congr fun P => exists_congr fun E =>
        and_congr_right fun _ => and_congr_left fun _ =>
          forall₂_congr fun r m' => imp_congr_right fun _ => ih r m'
    | callTable tbl idx args k ih =>
      intro Q X m; dsimp only [wpRo, wpRoInd]
      exact exists_congr fun f => and_congr_right fun _ =>
        exists_congr fun P => exists_congr fun E =>
          and_congr_right fun _ => and_congr_left fun _ =>
            forall₂_congr fun r m' => imp_congr_right fun _ => ih r m'
    | callInd _ _ _ _ =>
      intro Q X m; simp [wpRo, wpRoInd]
    | stackalloc size align body k ihb ihk =>
      intro Q X m; dsimp only [wpRo, wpRoInd]
      refine and_congr_right fun _ => forall₂_congr fun p bs =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          forall₂_congr fun m_all _ => forall_congr' fun done => imp_congr ?_ (ihb p done m_all)
      exact forall₂_congr fun res m_out => imp_congr_left
        (exists_congr fun m' => and_congr_right fun _ => ihk res m')
    | jnz c t e iht ihe =>
      intro Q X m; dsimp only [wpRo, wpRoInd]
      exact and_congr (imp_congr_right fun _ => iht m) (imp_congr_right fun _ => ihe m)
    | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _; rfl
    | group bodies k ihb ihk =>
      intro Q X m; dsimp only [wpRo, wpRoInd]
      refine forall_congr' fun Js => ?_
      have hcl : ClosedRo RoState.empty Γ Q X (bodies Js) Js ↔
          ClosedRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) Q X (bodies Js) Js := by
        rw [closedRo_iff, closedRoInd_iff]
        exact forall₃_congr fun _ i xs => forall_congr' fun m' => imp_congr_left (ihb Js i xs m')
      exact imp_congr hcl (ihk Js m)
  intro m
  exact (wp_iff_wpRo_empty e m).trans (aux e m)

end LeanQbe.T

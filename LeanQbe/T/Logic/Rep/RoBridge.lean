/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Array
public import LeanQbe.T.Logic.Rep.Slice
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# SLRO Read-Only Data Bridge for Representation Polymorphism (`Logic.Rep.RoBridge`)

Zero-meta bridge connecting `Logic.Rep` (`Rep`, `BytesRep`, `arrayBy`, `FuncSatisfies`, `EnvHas`)
to Charguéraud & Pottier SLRO `wpRo` (`Rodata.lean` + `RodataLemmas.lean`):
* `FuncSatisfiesRo` and `EnvHasRo`: SLRO counterparts of `FuncSatisfies` and `EnvHas`.
* `SpanRoAt` and `RepAtRo`: immutable `.rodata` span and single-value predicates in `ro.mem`.
* `FuncSatisfiesRo.of_funcSatisfies`: zero-rodata lifting from pure-mutable `FuncSatisfies`.
* `wpRo_roFrame_rep` and `wpRo_roFrame_arrayBy`: SLRO read-only framing of `R.atPtr` and
  `arrayBy R` into `ro.mem` and recovery untouched after execution.
* `rodataMem_arrayBy_of_bytesRep`: lifting conforming module `.rodata` byte tables into
  `SpanRoAt R.toRep p xs ro`.
* `loadVal_roLoadMem_of_arrayBy_scalar` (and `u8`/`u16`/`u32`/`u64`/`bool` specializations):
  direct `loadVal (roLoadMem ro.mem m)` reads from immutable `SpanRoAt` tables.
* `wpRo_roAddr_spanRo`: direct `wpRo` stepping of `.roAddr d.name k` with `SpanRoAt` in context.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T

/-! ## 1. Exposed SLRO Contract Abbreviations & Read-Only Spatial Predicates -/

@[expose] public section

/-- Function body `f` satisfies contract `spec` under SLRO state `ro` and environment `Γ`. -/
abbrev FuncSatisfiesRo {as rs : List Ty} (ro : RoState) (Γ : Env) (f : Func as rs)
    (spec : Spec as rs) : Prop :=
  ∀ xs m Q X, spec xs m Q X → Func.wpRo ro Γ f xs m Q X

/-- SLRO environment family `Γ` assigns `spec ro` to symbol `f` for every `ro : RoState`. -/
abbrev EnvHasRo {as bs : List Ty} (Γ : RoState → Env) (f : Sym)
    (spec : RoState → Spec as bs) : Prop :=
  ∀ ro xs m Q X, spec ro xs m Q X → Γ ro f as bs xs m Q X

/-- Immutable contiguous array `arrayBy R base xs` residing inside read-only memory `ro.mem`. -/
def SpanRoAt {α : Type} (R : Rep α) (base : BitVec 64) (xs : List α) (ro : RoState) : Prop :=
  ∃ R_ro : Mem 64 → Prop, (arrayBy R base xs ⋆ R_ro) ro.mem

/-- Immutable single representation `R.atPtr p a` residing inside read-only memory `ro.mem`. -/
def RepAtRo {α : Type} (R : Rep α) (p : BitVec 64) (a : α) (ro : RoState) : Prop :=
  ∃ R_ro : Mem 64 → Prop, (R.atPtr p a ⋆ R_ro) ro.mem

end

/-! ## 2. SLRO Lifting, Read-Only Framing, `.rodata` Materialization & Load Rules -/

public section

/-- Lift any pure-mutable `FuncSatisfies Γ f spec` (no `.roAddr`) into `FuncSatisfiesRo`. -/
theorem FuncSatisfiesRo.of_funcSatisfies {as rs : List Ty} {ro : RoState} {Γ : Env}
    {f : Func as rs} {spec : Spec as rs}
    (h : FuncSatisfies Γ f spec) :
    FuncSatisfiesRo ro Γ f spec := by
  intro xs m Q X hspec
  have hwp0 : Func.wpRo RoState.empty Γ f xs m Q X :=
    (Func.wp_iff_wpRo_empty Γ f xs m Q X).mp (h xs m Q X hspec)
  have hext : RoState.empty.Extends ro :=
    { addr_mono := fun _ _ hp => nomatch hp
      mem_mono := fun _ _ hm => by
        simp only [RoState.empty, Std.ExtHashMap.getElem?_empty] at hm
        exact nomatch hm }
  exact Func.wpRo_mono_ro hext (fun _ _ _ _ _ _ _ hg => hg) hwp0

theorem SpanRoAt_singleton {α : Type} (R : Rep α) (p : BitVec 64) (a : α) (ro : RoState) :
    SpanRoAt R p [a] ro ↔ RepAtRo R p a ro := by
  simp only [SpanRoAt, RepAtRo, arrayBy_singleton]

theorem SpanRoAt.focus {α : Type} {R : Rep α} {base : BitVec 64} {xs : List α} {ro : RoState}
    {k : Nat} (hk : k < xs.length) (hspan : SpanRoAt R base xs ro) :
    RepAtRo R (base + BitVec.ofNat 64 (R.size * k)) xs[k] ro := by
  obtain ⟨R_ro, hsep⟩ := hspan
  rw [arrayBy_focus R base xs hk, sep_assoc] at hsep
  exact ⟨_, hsep⟩

theorem SpanRoAt.slice {α : Type} {R : Rep α} {base : BitVec 64} {xs : List α} {ro : RoState}
    {k len : Nat} (hk : k + len ≤ xs.length) (hspan : SpanRoAt R base xs ro) :
    SpanRoAt R (base + BitVec.ofNat 64 (R.size * k)) ((xs.drop k).take len) ro := by
  obtain ⟨R_ro, hsep⟩ := hspan
  rw [arrayBy_slice R base xs k len hk, sep_assoc] at hsep
  exact ⟨_, hsep⟩

private theorem inter_subheap_empty {r m₁ m ro : Mem 64}
    (hu : r.union m₁ = m) (hdisj : m.inter ro = ∅) : ro.inter r = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  have hm : k ∈ m := by
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl hk.2
  have h0 := ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisj k
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
  exact h0 ⟨hm, hk.1⟩

/-- Generic SLRO read-only framing for an arbitrary spatial predicate `P_ro`: temporarily moves a
mutable fragment satisfying `P_ro` into `ro.mem` and recovers `P_ro` untouched on return/exit. -/
theorem wpRo_roFrame_pred {as rs : List Ty} (P_ro : Mem 64 → Prop)
    {ro : RoState} {Γ₁ Γ₂ : Env} {fn : Func as rs} (hwf : fn.Wf)
    {args : Tup Val as} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost}
    (hdisjRo : m.inter ro.mem = ∅)
    (hm : (P_ro ⋆ F) m)
    (hΓ : ∀ r, P_ro r →
      ∀ f as' bs' callArgs m₁ P E, m₁.inter r = ∅ →
        Γ₁ f as' bs' callArgs m₁ P E →
        Γ₂ f as' bs' callArgs (m₁.union r)
          (fun vs m' => (P vs ⋆ Eq r) m')
          (fun g cs xs m' => (E g cs xs ⋆ Eq r) m'))
    (hwp : ∀ r m₁, P_ro r → F m₁ → m₁.inter r = ∅ →
      ro.mem.inter r = ∅ →
      (P_ro ⋆ Eq ro.mem) (ro.mem.union r) →
      Func.wpRo { ro with mem := ro.mem.union r } Γ₁ fn args m₁ Q X) :
    Func.wpRo ro Γ₂ fn args m
      (fun vs m' => (Q vs ⋆ P_ro) m')
      (fun g cs xs m' => (X g cs xs ⋆ P_ro) m') := by
  obtain ⟨r, m₁, hu, hdrm, hPro, hF⟩ := sep_iff.mp hm
  have hdisj : m₁.inter r = ∅ := disjoint_symm hdrm
  have hroDisj : ro.mem.inter r = ∅ := inter_subheap_empty hu hdisjRo
  have hmEq : m₁.union r = m := by
    rw [union_comm_of_disjoint m₁ r hdisj]
    exact hu
  have hroSep : (P_ro ⋆ Eq ro.mem) (ro.mem.union r) :=
    sep_iff.mpr ⟨r, ro.mem, union_comm_of_disjoint r ro.mem (disjoint_symm hroDisj),
      disjoint_symm hroDisj, hPro, rfl⟩
  have hframed :=
    Func.wpRo_roFrame (hΓ r hPro) hwf hdisj (hwp r m₁ hPro hF hdisj hroDisj hroSep)
  rw [hmEq] at hframed
  exact wpRo_mono
    (fun vs _ h => sep_mono_r (fun _ hr => hr ▸ hPro) h)
    (fun g cs xs _ h => sep_mono_r (fun _ hr => hr ▸ hPro) h)
    (fn Val Cont args) m hframed

/-- SLRO read-only framing for a single `R.atPtr p a`: moves `R.atPtr p a` into `ro.mem`
(`RepAtRo R p a`) and recovers it untouched after execution. -/
theorem wpRo_roFrame_rep {α : Type} {as rs : List Ty}
    (R : Rep α) (p : BitVec 64) (a : α)
    {ro : RoState} {Γ₁ Γ₂ : Env} {fn : Func as rs} (hwf : fn.Wf)
    {args : Tup Val as} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost}
    (hdisjRo : m.inter ro.mem = ∅)
    (hm : (R.atPtr p a ⋆ F) m)
    (hΓ : ∀ r, R.atPtr p a r →
      ∀ f as' bs' callArgs m₁ P E, m₁.inter r = ∅ →
        Γ₁ f as' bs' callArgs m₁ P E →
        Γ₂ f as' bs' callArgs (m₁.union r)
          (fun vs m' => (P vs ⋆ Eq r) m')
          (fun g cs xs m' => (E g cs xs ⋆ Eq r) m'))
    (hwp : ∀ r m₁, R.atPtr p a r → F m₁ → m₁.inter r = ∅ →
      ro.mem.inter r = ∅ →
      RepAtRo R p a { ro with mem := ro.mem.union r } →
      Func.wpRo { ro with mem := ro.mem.union r } Γ₁ fn args m₁ Q X) :
    Func.wpRo ro Γ₂ fn args m
      (fun vs m' => (Q vs ⋆ R.atPtr p a) m')
      (fun g cs xs m' => (X g cs xs ⋆ R.atPtr p a) m') :=
  wpRo_roFrame_pred (R.atPtr p a) hwf hdisjRo hm hΓ
    (fun r m₁ hr hF hd hro hsep => hwp r m₁ hr hF hd hro ⟨Eq ro.mem, hsep⟩)

/-- SLRO read-only framing for a contiguous `arrayBy R base xs`: moves `arrayBy R base xs` into
`ro.mem` (`SpanRoAt R base xs`) and recovers it untouched after execution. -/
theorem wpRo_roFrame_arrayBy {α : Type} {as rs : List Ty}
    (R : Rep α) (base : BitVec 64) (xs : List α)
    {ro : RoState} {Γ₁ Γ₂ : Env} {fn : Func as rs} (hwf : fn.Wf)
    {args : Tup Val as} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost}
    (hdisjRo : m.inter ro.mem = ∅)
    (hm : (arrayBy R base xs ⋆ F) m)
    (hΓ : ∀ r, arrayBy R base xs r →
      ∀ f as' bs' callArgs m₁ P E, m₁.inter r = ∅ →
        Γ₁ f as' bs' callArgs m₁ P E →
        Γ₂ f as' bs' callArgs (m₁.union r)
          (fun vs m' => (P vs ⋆ Eq r) m')
          (fun g cs xs m' => (E g cs xs ⋆ Eq r) m'))
    (hwp : ∀ r m₁, arrayBy R base xs r → F m₁ → m₁.inter r = ∅ →
      ro.mem.inter r = ∅ →
      SpanRoAt R base xs { ro with mem := ro.mem.union r } →
      Func.wpRo { ro with mem := ro.mem.union r } Γ₁ fn args m₁ Q X) :
    Func.wpRo ro Γ₂ fn args m
      (fun vs m' => (Q vs ⋆ arrayBy R base xs) m')
      (fun g cs exs m' => (X g cs exs ⋆ arrayBy R base xs) m') :=
  wpRo_roFrame_pred (arrayBy R base xs) hwf hdisjRo hm hΓ
    (fun r m₁ hr hF hd hro hsep => hwp r m₁ hr hF hd hro ⟨Eq ro.mem, hsep⟩)

/-- Leaf/no-call specialization of `wpRo_roFrame_arrayBy`. -/
theorem wpRo_roFrame_arrayBy_pure {α : Type} {as rs : List Ty}
    (R : Rep α) (base : BitVec 64) (xs : List α)
    {ro : RoState} {Γ : Env} {fn : Func as rs} (hwf : fn.Wf)
    {args : Tup Val as} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost}
    (hdisjRo : m.inter ro.mem = ∅)
    (hm : (arrayBy R base xs ⋆ F) m)
    (hwp : ∀ r m₁, arrayBy R base xs r → F m₁ → m₁.inter r = ∅ →
      ro.mem.inter r = ∅ →
      SpanRoAt R base xs { ro with mem := ro.mem.union r } →
      Func.wpRo { ro with mem := ro.mem.union r }
        (fun _ _ _ _ _ _ _ => False) fn args m₁ Q X) :
    Func.wpRo ro Γ fn args m
      (fun vs m' => (Q vs ⋆ arrayBy R base xs) m')
      (fun g cs exs m' => (X g cs exs ⋆ arrayBy R base xs) m') :=
  wpRo_roFrame_arrayBy R base xs hwf hdisjRo hm
    (fun _ _ _ _ _ _ _ _ _ _ h => False.elim h) hwp

/-- Detailed materialization of a conforming `.rodata` symbol into `SpanRoAt R.toRep`, including
symbol alignment, address bounds, and `R.toRep.Fits p xs.length`. -/
theorem rodataMem_arrayBy_of_bytesRep_full {α : Type} (R : BytesRep α)
    {M : Module} {ro : RoState} {d : RodataDef} {xs : List α}
    (hconf : RoState.Conforms M ro) (hd : d ∈ M.rodata)
    (hbytes : d.evalBytes = xs.flatMap R.toBytes)
    (hfit : R.size * xs.length ≤ 2 ^ 64) :
    ∃ p, ro.addr d.name = some p ∧ 0 < d.align ∧ d.align ∣ p.toNat ∧
      p.toNat + d.byteSize < 2 ^ 64 ∧ R.toRep.Fits p xs.length ∧
      SpanRoAt R.toRep p xs ro := by
  obtain ⟨p, R_ro, hp, hal, hdvd, hlt, hsep⟩ := hconf.lookup hd
  have hsz : d.byteSize = R.size * xs.length := by
    rw [← RodataDef.evalBytes_length d, hbytes, R.listToBytes_length xs]
  have hfits : R.toRep.Fits p xs.length := by
    dsimp only [Rep.Fits]
    rw [hsz] at hlt
    omega
  rw [hbytes] at hsep
  have harr : (arrayBy R.toRep p xs ⋆ R_ro) ro.mem := by
    rw [arrayBy_eq_bytes R p xs hfit]
    exact hsep
  exact ⟨p, hp, hal, hdvd, hlt, hfits, R_ro, harr⟩

/-- Materialize a conforming module `.rodata` symbol whose bytes match `xs.flatMap R.toBytes`
into `SpanRoAt R.toRep p xs ro`. -/
theorem rodataMem_arrayBy_of_bytesRep {α : Type} (R : BytesRep α)
    {M : Module} {ro : RoState} {d : RodataDef} {xs : List α}
    (hconf : RoState.Conforms M ro) (hd : d ∈ M.rodata)
    (hbytes : d.evalBytes = xs.flatMap R.toBytes)
    (hfit : R.size * xs.length ≤ 2 ^ 64) :
    ∃ p, ro.addr d.name = some p ∧ SpanRoAt R.toRep p xs ro := by
  obtain ⟨p, hp, _, _, _, _, hspan⟩ := rodataMem_arrayBy_of_bytesRep_full R hconf hd hbytes hfit
  exact ⟨p, hp, hspan⟩

/-- Direct SLRO `loadVal (roLoadMem ro.mem m)` read from an immutable `SpanRoAt` over any
byte-aligned scalar `BytesRep.scalar t ht hpos`. -/
theorem loadVal_roLoadMem_of_arrayBy_scalar {t : Ty} (ht : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (hb : t.bytes ≤ 2 ^ 64)
    {ro : RoState} {m : Mem 64} {base : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hdisj : m.inter ro.mem = ∅)
    (hspan : SpanRoAt (BytesRep.scalar t ht hpos).toRep base xs ro)
    (hi : i < xs.length) :
    loadVal (roLoadMem ro.mem m) t (base + BitVec.ofNat 64 (t.bytes * i)) = some xs[i] := by
  obtain ⟨R_ro, hsep⟩ := hspan
  rw [arrayBy_scalar_eq t ht hpos] at hsep
  exact loadVal_roLoadMem_of_ro hdisj (loadVal_array hb hi hsep)

theorem loadVal_roLoadMem_of_arrayBy_u8 {ro : RoState} {m : Mem 64} {base : BitVec 64}
    {xs : List (BitVec 8)} {i : Nat} (hdisj : m.inter ro.mem = ∅)
    (hspan : SpanRoAt Rep.u8 base xs ro) (hi : i < xs.length) :
    loadVal (roLoadMem ro.mem m) i8 (base + BitVec.ofNat 64 (1 * i)) = some xs[i] :=
  loadVal_roLoadMem_of_arrayBy_scalar (t := i8) rfl (by decide) (by decide) hdisj hspan hi

theorem loadVal_roLoadMem_of_arrayBy_u16 {ro : RoState} {m : Mem 64} {base : BitVec 64}
    {xs : List (BitVec 16)} {i : Nat} (hdisj : m.inter ro.mem = ∅)
    (hspan : SpanRoAt Rep.u16 base xs ro) (hi : i < xs.length) :
    loadVal (roLoadMem ro.mem m) i16 (base + BitVec.ofNat 64 (2 * i)) = some xs[i] :=
  loadVal_roLoadMem_of_arrayBy_scalar (t := i16) rfl (by decide) (by decide) hdisj hspan hi

theorem loadVal_roLoadMem_of_arrayBy_u32 {ro : RoState} {m : Mem 64} {base : BitVec 64}
    {xs : List (BitVec 32)} {i : Nat} (hdisj : m.inter ro.mem = ∅)
    (hspan : SpanRoAt Rep.u32 base xs ro) (hi : i < xs.length) :
    loadVal (roLoadMem ro.mem m) i32 (base + BitVec.ofNat 64 (4 * i)) = some xs[i] :=
  loadVal_roLoadMem_of_arrayBy_scalar (t := i32) rfl (by decide) (by decide) hdisj hspan hi

theorem loadVal_roLoadMem_of_arrayBy_u64 {ro : RoState} {m : Mem 64} {base : BitVec 64}
    {xs : List (BitVec 64)} {i : Nat} (hdisj : m.inter ro.mem = ∅)
    (hspan : SpanRoAt Rep.u64 base xs ro) (hi : i < xs.length) :
    loadVal (roLoadMem ro.mem m) i64 (base + BitVec.ofNat 64 (8 * i)) = some xs[i] :=
  loadVal_roLoadMem_of_arrayBy_scalar (t := i64) rfl (by decide) (by decide) hdisj hspan hi

theorem loadVal_roLoadMem_of_arrayBy_bool {ro : RoState} {m : Mem 64} {base : BitVec 64}
    {xs : List Bool} {i : Nat} (hdisj : m.inter ro.mem = ∅)
    (hspan : SpanRoAt Rep.bool base xs ro) (hi : i < xs.length) :
    loadVal (roLoadMem ro.mem m) .bool (base + BitVec.ofNat 64 (1 * i)) = some xs[i] := by
  obtain ⟨R_ro, hsep⟩ := hspan
  rw [arrayBy_bool_eq] at hsep
  exact loadVal_roLoadMem_of_ro hdisj (loadVal_array (t := .bool) (by decide) hi hsep)

/-- Step `wpRo` on `.load` directly from an immutable `SpanRoAt (BytesRep.scalar ...)` table. -/
theorem wpRo_load_spanRo_scalar {t : Ty} (ht : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (hb : t.bytes ≤ 2 ^ 64)
    {ro : RoState} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a : Arg Val i64} {k : Val t → Expr Val Cont rs} {m : Mem 64}
    {base : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hdisj : m.inter ro.mem = ∅)
    (hspan : SpanRoAt (BytesRep.scalar t ht hpos).toRep base xs ro)
    (hi : i < xs.length)
    (heq : a.val = base + BitVec.ofNat 64 (t.bytes * i) := by rfl)
    (hk : wpRo ro Γ Q X (k xs[i]) m) :
    wpRo ro Γ Q X (.load t a k) m :=
  ⟨xs[i], heq ▸ loadVal_roLoadMem_of_arrayBy_scalar ht hpos hb hdisj hspan hi, hk⟩

/-- Step `wpRo` on `.roAddr d.name k` directly with `SpanRoAt R.toRep p xs ro` in context. -/
theorem wpRo_roAddr_spanRo {α : Type} (R : BytesRep α)
    {M : Module} {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {d : RodataDef} {xs : List α}
    {k : BitVec 64 → Expr Val Cont rs} {m : Mem 64}
    (hconf : RoState.Conforms M ro) (hd : d ∈ M.rodata)
    (hbytes : d.evalBytes = xs.flatMap R.toBytes)
    (hfit : R.size * xs.length ≤ 2 ^ 64)
    (hk : ∀ p, ro.addr d.name = some p → SpanRoAt R.toRep p xs ro →
      wpRo ro Γ Q X (k p) m) :
    wpRo ro Γ Q X (.roAddr d.name k) m := by
  obtain ⟨p, hp, hspan⟩ := rodataMem_arrayBy_of_bytesRep R hconf hd hbytes hfit
  exact ⟨p, hp, hk p hp hspan⟩

/-- Full `.roAddr d.name k` step rule also supplying symbol alignment, bounds, and `R.Fits`. -/
theorem wpRo_roAddr_spanRo_full {α : Type} (R : BytesRep α)
    {M : Module} {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {d : RodataDef} {xs : List α}
    {k : BitVec 64 → Expr Val Cont rs} {m : Mem 64}
    (hconf : RoState.Conforms M ro) (hd : d ∈ M.rodata)
    (hbytes : d.evalBytes = xs.flatMap R.toBytes)
    (hfit : R.size * xs.length ≤ 2 ^ 64)
    (hk : ∀ p, ro.addr d.name = some p → 0 < d.align → d.align ∣ p.toNat →
      p.toNat + d.byteSize < 2 ^ 64 → R.toRep.Fits p xs.length →
      SpanRoAt R.toRep p xs ro → wpRo ro Γ Q X (k p) m) :
    wpRo ro Γ Q X (.roAddr d.name k) m := by
  obtain ⟨p, hp, hal, hdvd, hlt, hfits, hspan⟩ :=
    rodataMem_arrayBy_of_bytesRep_full R hconf hd hbytes hfit
  exact ⟨p, hp, hk p hp hal hdvd hlt hfits hspan⟩

end

end LeanQbe.T.Rep

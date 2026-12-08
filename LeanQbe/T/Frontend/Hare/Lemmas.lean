/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Sem
public import LeanQbe.T.Frontend.Hare.Wf
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Foundational Metatheory for Hare Core PHOAS (`Hare.Lemmas`)

Proves the core verification and compiler-correctness metatheorems (`<= std3`, 0 `sorry`):

1. **LP64 Partial Memory Framing (`loadHare_frame`, `storeOkHare_frame`, `storeMemHare_frame`):**
   Lifts `LeanQbe.T`'s `Mem 64` separation-logic framing across all Hare types (integers,
   `bool`, `rune`, pointers, 24-byte slices, tuples, structs, and tagged unions).
2. **Monotonicity (`Expr.Sim.wp_mono`, `Expr.Wp.mono`, `Func.wp_mono`):**
   Monotonicity of `Expr.Wp` in normal postcondition `Q`, return postcondition `R`,
   abort postcondition `A`, defer stack `ds`, label continuations, and function contracts.
3. **Separation-Logic Frame Rule (`Expr.Sim.wp_frame`, `Expr.Wp.frame`, `Func.wp_frame`):**
   Preserves an arbitrary disjoint memory frame `F : Mem 64 → Prop` across every Hare
   expression including pointer deref/store, bounds-checked slice ops, `block`/`yield`,
   `loop`/`break`/`continue`, lexical LIFO `defer_`, `ret`, `abort`, and framed calls.
4. **Loop Rules (`Expr.Wp.loop_elim`, `Expr.Wp.loop_measure`, `Expr.Wp.not_diverge`):**
   - `loop_elim`: compiler-ready induction/elimination principle matching
     `WordLoop.Body.Wp.loop_induction`.
   - `loop_measure`: strong-induction `Nat`-measure invariant rule for verifying `for` loops.
   - `not_diverge`: total-correctness sanity check that an infinite loop has no `Wp`.
5. **Derived Combinator WP Rules:**
   Exact 1-step rules for `tryProp` (`?`), `tryAssert` (`!`), `assert_`, `seq`, `and_`, `or_`,
   and separation-logic cell/array helpers (`loadHare_cell_int`, `store_cell_int`,
   `loadHare_array64`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare

open LeanQbe.T (Member Tup TRel cell cell64 array64 loadVal storeOk storeMem i32 i64)
open Std.ExtHashMap

@[expose] public section

/-! ## 1. Monotonicity & Frame Relations -/

/-- Exact value-equality relation on `Val` (used by `wp_mono` and `wp_frame`). -/
def ValEq : ∀ t : HareTy, Val t → Val t → Prop :=
  fun _ x y => x = y

/-- Pointwise relation between two defer stacks of equal depth. -/
inductive DeferRel (R : DeferWp → DeferWp → Prop) : List DeferWp → List DeferWp → Prop where
  | nil : DeferRel R [] []
  | cons {d₁ d₂ : DeferWp} {ds₁ ds₂ : List DeferWp} :
      R d₁ d₂ → DeferRel R ds₁ ds₂ → DeferRel R (d₁ :: ds₁) (d₂ :: ds₂)

/-- Pointwise monotonicity between two `DeferWp` transformers. -/
def DeferMono (d₁ d₂ : DeferWp) : Prop :=
  ∀ (K₁ K₂ : Mem 64 → Prop), (∀ m, K₁ m → K₂ m) → ∀ m, d₁ K₁ m → d₂ K₂ m

/-- Pointwise monotonicity between two `Label` continuations at the same scope depth. -/
def LabelMono : ∀ t : HareTy, Label t → Label t → Prop :=
  fun _ l₁ l₂ => l₁.1 = l₂.1 ∧ ∀ v m, l₁.2 v m → l₂.2 v m

/-- Pointwise monotonicity between two `FnSpec` contracts. -/
def FnMono : ∀ (as : List HareTy) (r : HareTy), FnSpec as r → FnSpec as r → Prop :=
  fun _ _ f₁ f₂ => ∀ args m Q A, f₁ args m Q A → f₂ args m Q A

/-- Frame-preserving relation between two `DeferWp` transformers over disjoint frame `F`. -/
def DeferFrame (F : Mem 64 → Prop) (d₁ d₂ : DeferWp) : Prop :=
  ∀ (K₁ K₂ : Mem 64 → Prop),
    (∀ m M, K₁ m → (Eq m ⋆ F) M → K₂ M) →
    ∀ m M, d₁ K₁ m → (Eq m ⋆ F) M → d₂ K₂ M

/-- Frame-preserving relation between two `Label` continuations at the same scope depth. -/
def LabelFrame (F : Mem 64 → Prop) : ∀ t : HareTy, Label t → Label t → Prop :=
  fun _ l₁ l₂ => l₁.1 = l₂.1 ∧ ∀ v m M, l₁.2 v m → (Eq m ⋆ F) M → l₂.2 v M

/-- Frame-preserving relation between two `FnSpec` contracts over disjoint frame `F`. -/
def FnFrame (F : Mem 64 → Prop) :
    ∀ (as : List HareTy) (r : HareTy), FnSpec as r → FnSpec as r → Prop :=
  fun _ _ f₁ f₂ =>
    ∀ args m M Q A, f₁ args m Q A → (Eq m ⋆ F) M →
      f₂ args M (fun v M' => (Q v ⋆ F) M') (fun a M' => (A a ⋆ F) M')

/-- Pointwise monotonicity between two fuel-indexed `RecFnSpec` contracts. -/
def RecFnMono :
    ∀ (as : List HareTy) (r : HareTy), RecFnSpec as r → RecFnSpec as r → Prop :=
  fun _ _ f₁ f₂ => ∀ k args m Q A, f₁ k args m Q A → f₂ k args m Q A

/-- Frame-preserving relation between two fuel-indexed `RecFnSpec` contracts over frame `F`. -/
def RecFnFrame (F : Mem 64 → Prop) :
    ∀ (as : List HareTy) (r : HareTy), RecFnSpec as r → RecFnSpec as r → Prop :=
  fun _ _ f₁ f₂ =>
    ∀ k args m M Q A, f₁ k args m Q A → (Eq m ⋆ F) M →
      f₂ k args M (fun v M' => (Q v ⋆ F) M') (fun a M' => (A a ⋆ F) M')

/-- Lift an acyclic `FnTup FnSpec` tuple into `FnTup RecFnSpec` gated at minimum fuel `d`. -/
def FnTup.liftAt (d : Nat) : {sigs : List FnSig} → FnTup FnSpec sigs → FnTup RecFnSpec sigs
  | [], () => ()
  | _ :: _, (S, Ss) => (fun k args m Q A => d ≤ k ∧ S args m Q A, FnTup.liftAt d Ss)

end

/-! ## 2. Separation-Logic Memory Framing for `loadHare` / `storeOkHare` / `storeMemHare` -/

public section

private theorem trel_valEq_refl : ∀ {ts : List HareTy} (xs : Tup Val ts), TRel ValEq xs xs
  | [], () => .nil
  | _ :: _, (_, vs) => .cons rfl (trel_valEq_refl vs)

private theorem sep_eq_of_sep {P F : Mem 64 → Prop} {M : Mem 64} (h : (P ⋆ F) M) :
    ∃ m, P m ∧ (Eq m ⋆ F) M := by
  rw [LeanQbe.T.sep_iff] at h
  obtain ⟨a, b, hu, hd, ha, hb⟩ := h
  exact ⟨a, ha, LeanQbe.T.sep_iff.mpr ⟨a, b, hu, hd, rfl, hb⟩⟩

private theorem sep_of_eq {P F : Mem 64 → Prop} {m M : Mem 64}
    (hp : P m) (h : (Eq m ⋆ F) M) : (P ⋆ F) M := by
  rw [LeanQbe.T.sep_iff] at h ⊢
  obtain ⟨a, b, hu, hd, ha, hb⟩ := h
  exact ⟨a, b, hu, hd, ha ▸ hp, hb⟩

private theorem mapM_id_isSome {α : Type} :
    ∀ {xs : List (Option α)}, (∀ x ∈ xs, x.isSome = true) → ∃ bs, xs.mapM id = some bs
  | [], _ => ⟨[], rfl⟩
  | none :: _, h => by
      have := h none (.head _)
      cases this
  | some a :: xs, h => by
      obtain ⟨bs, hbs⟩ := mapM_id_isSome (fun x hx => h x (.tail _ hx))
      exact ⟨a :: bs, by simp [hbs]⟩

private theorem storeOk_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂)
    {t : LeanQbe.T.Ty} {a : BitVec 64} (h : storeOk m₁ t a) : storeOk m₂ t a := by
  obtain ⟨i, hi⟩ := h
  rw [LeanQbe.T.mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, _⟩ := hi
  have hmem : ∀ j < t.bytes, a + BitVec.ofNat 64 j ∈ m₂ := fun j hj =>
    hsub _ (LeanQbe.T.Mem.mem_of_loadBytes hbs hj)
  have hsome : ∀ x ∈ (List.range t.bytes).map (fun j => m₂.get? (a + BitVec.ofNat 64 j)),
      x.isSome = true := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.isSome_getElem?_iff_mem]
    exact hmem j (List.mem_range.mp hj)
  obtain ⟨bs', hbs'⟩ := mapM_id_isSome hsome
  refine ⟨Int.ofBytes bs', ?_⟩
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, hbs']
  rfl

private theorem storeMem_subset {m : Mem 64} {t : LeanQbe.T.Ty} {a : BitVec 64}
    {v : LeanQbe.T.Val t} : ∀ k, k ∈ m → k ∈ storeMem m t a v := by
  intro k hk
  simp only [storeMem, LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact Or.inl hk

mutual
  theorem storeMemHare_subset : ∀ (t : HareTy) (m : Mem 64) (a : BitVec 64) (v : Val t)
      (k : BitVec 64), k ∈ m → k ∈ storeMemHare m t a v
    | .int _, _, _, _, _, hk => storeMem_subset _ hk
    | .bool, _, _, _, _, hk => storeMem_subset _ hk
    | .rune, _, _, _, _, hk => storeMem_subset _ hk
    | .void, _, _, _, _, hk => hk
    | .done, _, _, _, _, hk => hk
    | .never, _, _, v, _, _ => nomatch v
    | .null, _, _, _, _, hk => storeMem_subset _ hk
    | .ptr _, _, _, _, _, hk => storeMem_subset _ hk
    | .nullablePtr _, _, _, _, _, hk => storeMem_subset _ hk
    | .slice _, _, _, _, _, hk =>
        storeMem_subset _ (storeMem_subset _ (storeMem_subset _ hk))
    | .err t, m, a, v, k, hk => storeMemHare_subset t m a v k hk
    | .alias _ t, m, a, v, k, hk => storeMemHare_subset t m a v k hk
    | .tuple ts, m, a, v, k, hk => storeMemTuple_subset ts m a 0 v k hk
    | .struct _ packed fs, m, a, v, k, hk => storeMemStruct_subset packed fs m a 0 v k hk
    | .tagged ms, _, a, v, k, hk =>
        storeMemTagged_subset ms _ a v k (storeMem_subset _ hk)

  theorem storeMemTuple_subset : ∀ (ts : List HareTy) (m : Mem 64) (base : BitVec 64)
      (cursor : Nat) (v : ValTuple ts) (k : BitVec 64),
      k ∈ m → k ∈ storeMemTuple m base cursor ts v
    | [], _, _, _, (), _, hk => hk
    | t :: ts, m, base, cursor, (v, vs), k, hk =>
        let off := alignUp cursor t.align
        storeMemTuple_subset ts _ base (off + t.byteSize) vs k
          (storeMemHare_subset t m (base + BitVec.ofNat 64 off) v k hk)

  theorem storeMemStruct_subset : ∀ (packed : Bool) (fs : StructFields) (m : Mem 64)
      (base : BitVec 64) (cursor : Nat) (v : ValStruct fs) (k : BitVec 64),
      k ∈ m → k ∈ storeMemStruct m packed base cursor fs v
    | _, [], _, _, _, (), _, hk => hk
    | packed, (_, t) :: fs, m, base, cursor, (v, vs), k, hk =>
        let off := if packed then cursor else alignUp cursor t.align
        storeMemStruct_subset packed fs _ base (off + t.byteSize) vs k
          (storeMemHare_subset t m (base + BitVec.ofNat 64 off) v k hk)

  theorem storeMemTagged_subset : ∀ (ms : List HareTy) (m : Mem 64) (base : BitVec 64)
      (v : ValTagged ms) (k : BitVec 64), k ∈ m → k ∈ storeMemTagged m base ms v
    | [], _, _, v, _, _ => nomatch v
    | t :: _, m, base, .inl v, k, hk =>
        storeMemHare_subset t m (base + BitVec.ofNat 64 (alignUp 4 t.align)) v k hk
    | _ :: ms, m, base, .inr r, k, hk => storeMemTagged_subset ms m base r k hk
end

mutual
  theorem storeOkHare_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂) :
      ∀ (t : HareTy) (a : BitVec 64) (v : Val t),
        storeOkHare m₁ t a v → storeOkHare m₂ t a v
    | .int _, _, _, h => storeOk_of_subset hsub h
    | .bool, _, _, h => storeOk_of_subset hsub h
    | .rune, _, _, h => storeOk_of_subset hsub h
    | .void, _, _, _ => trivial
    | .done, _, _, _ => trivial
    | .never, _, v, _ => nomatch v
    | .null, _, _, h => storeOk_of_subset hsub h
    | .ptr _, _, _, h => storeOk_of_subset hsub h
    | .nullablePtr _, _, _, h => storeOk_of_subset hsub h
    | .slice _, _, _, ⟨h1, h2, h3⟩ =>
        ⟨storeOk_of_subset hsub h1, storeOk_of_subset hsub h2, storeOk_of_subset hsub h3⟩
    | .err t, a, v, h => storeOkHare_of_subset hsub t a v h
    | .alias _ t, a, v, h => storeOkHare_of_subset hsub t a v h
    | .tuple ts, a, v, h => storeOkTuple_of_subset hsub a 0 ts v h
    | .struct _ packed fs, a, v, h => storeOkStruct_of_subset hsub packed a 0 fs v h
    | .tagged ms, a, v, ⟨htag, hpay⟩ =>
        ⟨storeOk_of_subset hsub htag, storeOkTagged_of_subset hsub a ms v hpay⟩

  theorem storeOkTuple_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂)
      (base : BitVec 64) : ∀ (cursor : Nat) (ts : List HareTy) (v : ValTuple ts),
        storeOkTuple m₁ base cursor ts v → storeOkTuple m₂ base cursor ts v
    | _, [], (), _ => trivial
    | _, t :: ts, (v, vs), ⟨h1, h2⟩ =>
        ⟨storeOkHare_of_subset hsub t _ v h1,
          storeOkTuple_of_subset hsub base _ ts vs h2⟩

  theorem storeOkStruct_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂)
      (packed : Bool) (base : BitVec 64) : ∀ (cursor : Nat) (fs : StructFields) (v : ValStruct fs),
        storeOkStruct m₁ packed base cursor fs v → storeOkStruct m₂ packed base cursor fs v
    | _, [], (), _ => trivial
    | _, (_, t) :: fs, (v, vs), ⟨h1, h2⟩ =>
        ⟨storeOkHare_of_subset hsub t _ v h1,
          storeOkStruct_of_subset hsub packed base _ fs vs h2⟩

  theorem storeOkTagged_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂)
      (base : BitVec 64) : ∀ (ms : List HareTy) (v : ValTagged ms),
        storeOkTagged m₁ base ms v → storeOkTagged m₂ base ms v
    | [], v, _ => nomatch v
    | t :: _, .inl v, h => storeOkHare_of_subset hsub t _ v h
    | _ :: ms, .inr r, h => storeOkTagged_of_subset hsub base ms r h
end

mutual
  /-- Separation-logic framing for `loadHare`: extending memory with disjoint `F`
  preserves loads. -/
  theorem loadHare_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M) :
      ∀ (t : HareTy) (a : BitVec 64) (v : Val t),
        loadHare m t a = some v → loadHare M t a = some v
    | .int _, _, _, h => LeanQbe.T.loadVal_frame hM h
    | .bool, _, _, h => LeanQbe.T.loadVal_frame hM h
    | .rune, _, _, h => LeanQbe.T.loadVal_frame hM h
    | .void, _, _, h => h
    | .done, _, _, h => h
    | .never, _, _, h => by cases h
    | .null, a, v, h => by
        simp only [loadHare, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨bits, hl, hv⟩ := h
        exact ⟨bits, LeanQbe.T.loadVal_frame hM hl, hv⟩
    | .ptr _, a, v, h => by
        simp only [loadHare, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨bits, hl, hv⟩ := h
        exact ⟨bits, LeanQbe.T.loadVal_frame hM hl, hv⟩
    | .nullablePtr _, a, v, h => by
        simp only [loadHare, Option.map_eq_some_iff] at h ⊢
        obtain ⟨bits, hl, hv⟩ := h
        exact ⟨bits, LeanQbe.T.loadVal_frame hM hl, hv⟩
    | .slice _, a, v, h => by
        simp only [loadHare, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨d, hd, l, hl, c, hc, rfl⟩ := h
        exact ⟨d, LeanQbe.T.loadVal_frame hM hd, l, LeanQbe.T.loadVal_frame hM hl,
          c, LeanQbe.T.loadVal_frame hM hc, rfl⟩
    | .err t, a, v, h => loadHare_frame hM t a v h
    | .alias _ t, a, v, h => loadHare_frame hM t a v h
    | .tuple ts, a, v, h => loadTuple_frame hM a 0 ts v h
    | .struct _ packed fs, a, v, h => loadStruct_frame hM packed a 0 fs v h
    | .tagged ms, a, v, h => by
        simp only [loadHare, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨tag, htag, hpay⟩ := h
        exact ⟨tag, LeanQbe.T.loadVal_frame hM htag, loadTagged_frame hM a tag ms v hpay⟩

  theorem loadTuple_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M)
      (base : BitVec 64) : ∀ (cursor : Nat) (ts : List HareTy) (v : ValTuple ts),
        loadTuple m base cursor ts = some v → loadTuple M base cursor ts = some v
    | _, [], _, h => h
    | cursor, t :: ts, v, h => by
        simp only [loadTuple, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨x, hx, xs, hxs, rfl⟩ := h
        exact ⟨x, loadHare_frame hM t _ x hx, xs, loadTuple_frame hM base _ ts xs hxs, rfl⟩

  theorem loadStruct_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M)
      (packed : Bool) (base : BitVec 64) : ∀ (cursor : Nat) (fs : StructFields) (v : ValStruct fs),
        loadStruct m packed base cursor fs = some v → loadStruct M packed base cursor fs = some v
    | _, [], _, h => h
    | cursor, (_, t) :: fs, v, h => by
        simp only [loadStruct, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨x, hx, xs, hxs, rfl⟩ := h
        exact ⟨x, loadHare_frame hM t _ x hx, xs,
          loadStruct_frame hM packed base _ fs xs hxs, rfl⟩

  theorem loadTagged_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M)
      (base : BitVec 64) (tag : BitVec 32) : ∀ (ms : List HareTy) (v : ValTagged ms),
        loadTagged m base tag ms = some v → loadTagged M base tag ms = some v
    | [], _, h => by cases h
    | t :: ms, v, h => by
        simp only [loadTagged] at h ⊢
        cases heq : (t.typeId == tag)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
          obtain ⟨r, hr, hEq⟩ := h
          exact ⟨r, loadTagged_frame hM base tag ms r hr, hEq⟩
        · simp only [heq, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
          obtain ⟨x, hx, hEq⟩ := h
          exact ⟨x, loadHare_frame hM t _ x hx, hEq⟩
end

/-- Separation-logic framing for `storeOkHare`. -/
theorem storeOkHare_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M)
    {t : HareTy} {a : BitVec 64} {v : Val t} (h : storeOkHare m t a v) :
    storeOkHare M t a v := by
  rw [LeanQbe.T.sep_iff] at hM
  obtain ⟨m1, b, rfl, _, rfl, _⟩ := hM
  refine storeOkHare_of_subset (fun k hk => ?_) t a v h
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact Or.inl hk

mutual
  /-- Separation-logic framing for `storeMemHare`: storing into `m` preserves disjoint frame `F`. -/
  theorem storeMemHare_frame {F : Mem 64 → Prop} :
      ∀ (t : HareTy) {m M : Mem 64} (_ : (Eq m ⋆ F) M) (a : BitVec 64) (v : Val t),
        storeOkHare m t a v → (Eq (storeMemHare m t a v) ⋆ F) (storeMemHare M t a v)
    | .int _, _, _, hM, _, v, hok => LeanQbe.T.storeMem_frame hM hok v
    | .bool, _, _, hM, _, v, hok => LeanQbe.T.storeMem_frame hM hok v
    | .rune, _, _, hM, _, v, hok => LeanQbe.T.storeMem_frame hM hok v
    | .void, _, _, hM, _, _, _ => hM
    | .done, _, _, hM, _, _, _ => hM
    | .never, _, _, _, _, v, _ => nomatch v
    | .null, _, _, hM, _, _, hok => LeanQbe.T.storeMem_frame hM hok 0#64
    | .ptr _, _, _, hM, _, p, hok => LeanQbe.T.storeMem_frame hM hok p.addr
    | .nullablePtr _, _, _, hM, _, p, hok => LeanQbe.T.storeMem_frame hM hok (nullablePtrAddr p)
    | .slice _, _, _, hM, _, s, ⟨h1, h2, h3⟩ =>
        let hm1 := LeanQbe.T.storeMem_frame hM h1 s.dataAddr
        let h2' := LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ h2
        let hm2 := LeanQbe.T.storeMem_frame hm1 h2' s.len
        let h3' := LeanQbe.T.storeOk_storeMem _ _ _ _ _ _
          (LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ h3)
        LeanQbe.T.storeMem_frame hm2 h3' s.cap
    | .err t, _, _, hM, a, v, hok => storeMemHare_frame t hM a v hok
    | .alias _ t, _, _, hM, a, v, hok => storeMemHare_frame t hM a v hok
    | .tuple ts, _, _, hM, a, v, hok => storeMemTuple_frame ts hM a 0 v hok
    | .struct _ packed fs, _, _, hM, a, v, hok => storeMemStruct_frame packed fs hM a 0 v hok
    | .tagged ms, _, _, hM, a, v, ⟨htag, hpay⟩ =>
        let hm1 := LeanQbe.T.storeMem_frame hM htag (ValTagged.activeTypeId v)
        let hpay' := storeOkTagged_of_subset storeMem_subset a ms v hpay
        storeMemTagged_frame ms hm1 a v hpay'

  theorem storeMemTuple_frame {F : Mem 64 → Prop} :
      ∀ (ts : List HareTy) {m M : Mem 64} (_ : (Eq m ⋆ F) M)
        (base : BitVec 64) (cursor : Nat) (v : ValTuple ts),
        storeOkTuple m base cursor ts v →
        (Eq (storeMemTuple m base cursor ts v) ⋆ F) (storeMemTuple M base cursor ts v)
    | [], _, _, hM, _, _, (), _ => hM
    | t :: ts, m, _, hM, base, cursor, (v, vs), ⟨h1, h2⟩ =>
        let off := alignUp cursor t.align
        let hm1 := storeMemHare_frame t hM (base + BitVec.ofNat 64 off) v h1
        let h2' := storeOkTuple_of_subset (storeMemHare_subset t m _ v) base _ ts vs h2
        storeMemTuple_frame ts hm1 base (off + t.byteSize) vs h2'

  theorem storeMemStruct_frame {F : Mem 64 → Prop} (packed : Bool) :
      ∀ (fs : StructFields) {m M : Mem 64} (_ : (Eq m ⋆ F) M)
        (base : BitVec 64) (cursor : Nat) (v : ValStruct fs),
        storeOkStruct m packed base cursor fs v →
        (Eq (storeMemStruct m packed base cursor fs v) ⋆ F)
          (storeMemStruct M packed base cursor fs v)
    | [], _, _, hM, _, _, (), _ => hM
    | (_, t) :: fs, m, _, hM, base, cursor, (v, vs), ⟨h1, h2⟩ =>
        let off := if packed then cursor else alignUp cursor t.align
        let hm1 := storeMemHare_frame t hM (base + BitVec.ofNat 64 off) v h1
        let h2' := storeOkStruct_of_subset (storeMemHare_subset t m _ v) packed base _ fs vs h2
        storeMemStruct_frame packed fs hm1 base (off + t.byteSize) vs h2'

  theorem storeMemTagged_frame {F : Mem 64 → Prop} :
      ∀ (ms : List HareTy) {m M : Mem 64} (_ : (Eq m ⋆ F) M)
        (base : BitVec 64) (v : ValTagged ms),
        storeOkTagged m base ms v →
        (Eq (storeMemTagged m base ms v) ⋆ F) (storeMemTagged M base ms v)
    | [], _, _, _, _, v, _ => nomatch v
    | t :: _, _, _, hM, base, .inl v, hok =>
        storeMemHare_frame t hM (base + BitVec.ofNat 64 (alignUp 4 t.align)) v hok
    | _ :: ms, _, _, hM, base, .inr r, hok => storeMemTagged_frame ms hM base r hok
end

/-! ## 3. Defer-Stack `unwind` Lemmas -/

theorem DeferRel.length_eq {R : DeferWp → DeferWp → Prop} :
    ∀ {xs ys : List DeferWp}, DeferRel R xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => congrArg Nat.succ h.length_eq

theorem unwind_mono :
    ∀ {n : Nat} {ds₁ ds₂ : List DeferWp},
      DeferRel DeferMono ds₁ ds₂ →
      ∀ {K₁ K₂ : Mem 64 → Prop}, (∀ m, K₁ m → K₂ m) →
      ∀ {m : Mem 64}, unwind n ds₁ K₁ m → unwind n ds₂ K₂ m
  | 0, _, _, _, _, _, hK, _, hw => hK _ hw
  | _ + 1, [], [], .nil, _, _, hK, _, hw => hK _ hw
  | _ + 1, _ :: _, _ :: _, .cons hd hds, _, _, hK, _, hw =>
      hd _ _ (fun _ hw' => unwind_mono hds hK hw') _ hw

theorem unwind_frame {F : Mem 64 → Prop} :
    ∀ {n : Nat} {ds₁ ds₂ : List DeferWp},
      DeferRel (DeferFrame F) ds₁ ds₂ →
      ∀ {K₁ K₂ : Mem 64 → Prop}, (∀ m M, K₁ m → (Eq m ⋆ F) M → K₂ M) →
      ∀ {m M : Mem 64}, unwind n ds₁ K₁ m → (Eq m ⋆ F) M → unwind n ds₂ K₂ M
  | 0, _, _, _, _, _, hK, _, _, hw, hm => hK _ _ hw hm
  | _ + 1, [], [], .nil, _, _, hK, _, _, hw, hm => hK _ _ hw hm
  | _ + 1, _ :: _, _ :: _, .cons hd hds, _, _, hK, _, _, hw, hm =>
      hd _ _ (fun _ _ hw' hm' => unwind_frame hds hK hw' hm') _ _ hw hm

theorem unwindIfNever_mono (r : HareTy) {ds₁ ds₂ : List DeferWp}
    (hds : DeferRel DeferMono ds₁ ds₂)
    {K₁ K₂ : Mem 64 → Prop} (hK : ∀ m, K₁ m → K₂ m)
    {m : Mem 64} (hw : unwindIfNever r ds₁ K₁ m) :
    unwindIfNever r ds₂ K₂ m := by
  cases r with
  | never =>
      dsimp only [unwindIfNever] at hw ⊢
      rw [← hds.length_eq]
      exact unwind_mono hds hK hw
  | _ => exact hK m hw

theorem unwindIfNever_frame {F : Mem 64 → Prop} (r : HareTy) {ds₁ ds₂ : List DeferWp}
    (hds : DeferRel (DeferFrame F) ds₁ ds₂)
    {K₁ K₂ : Mem 64 → Prop} (hK : ∀ m M, K₁ m → (Eq m ⋆ F) M → K₂ M)
    {m M : Mem 64} (hw : unwindIfNever r ds₁ K₁ m) (hm : (Eq m ⋆ F) M) :
    unwindIfNever r ds₂ K₂ M := by
  cases r with
  | never =>
      dsimp only [unwindIfNever] at hw ⊢
      rw [← hds.length_eq]
      exact unwind_frame hds hK hw hm
  | _ => exact hK m M hw hm

/-! ## 4. Monotonicity of `Expr.Wp` (`Expr.Sim.wp_mono`, `Expr.Wp.mono`, `Func.wp_mono`) -/

mutual
  /-- Relational monotonicity of `Expr.Wp` over `Expr.Sim ValEq LabelMono FnMono`. -/
  theorem Expr.Sim.wp_mono : {retTy t : HareTy} →
      {e₁ e₂ : Expr Val Label FnSpec retTy t} →
      Expr.Sim ValEq LabelMono FnMono e₁ e₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel DeferMono ds₁ ds₂ →
        (∀ v m, Q₁ v m → Q₂ v m) →
        (∀ rv m, R₁ rv m → R₂ rv m) →
        (∀ a m, A₁ a m → A₂ a m) →
        ∀ {m : Mem 64}, Expr.Wp ds₁ Q₁ R₁ A₁ e₁ m → Expr.Wp ds₂ Q₂ R₂ A₂ e₂ m
    | _, _, _, _, .var h, _, _, _, _, _, _, _, _, _, hQ, _, _, _, hw => h ▸ hQ _ _ hw
    | _, _, _, _, .const _, _, _, _, _, _, _, _, _, _, hQ, _, _, _, hw => hQ _ _ hw
    | _, _, _, _, .unop _ he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun _ _ h => UnOp.wp_mono (fun _ => hQ _ _) h) hR hA hw
    | _, _, _, _, .binop _ h1 h2, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        h1.wp_mono hds (fun _ _ h =>
          h2.wp_mono hds (fun _ _ h' => BinOp.wp_mono (fun _ => hQ _ _) h') hR hA h) hR hA hw
    | _, _, _, _, .cast _ he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun _ _ h => CastOp.wp_mono (fun _ => hQ _ _) (fun _ => hA _ _) h)
          hR hA hw
    | _, _, _, _, .isType _ he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun _ _ h => hQ _ _ h) hR hA hw
    | _, _, _, _, .isNull he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun _ _ h => hQ _ _ h) hR hA hw
    | _, _, _, _, .mkTuple hes, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hes.wp_mono hds (fun _ _ h => hQ _ _ h) hR hA hw
    | _, _, _, _, .projTuple _ he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun _ _ h => hQ _ _ h) hR hA hw
    | _, _, _, _, .mkStruct _ _ hes, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hes.wp_mono hds hQ hR hA hw
    | _, _, _, _, .projStruct _ he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun _ _ h => hQ _ _ h) hR hA hw
    | _, _, _, _, .mkSlice hd hl hc, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hd.wp_mono hds (fun _ _ h1 =>
          hl.wp_mono hds (fun _ _ h2 =>
            hc.wp_mono hds (fun _ _ h3 => hQ _ _ h3) hR hA h2) hR hA h1) hR hA hw
    | _, _, _, _, .sliceLen he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun _ _ h => hQ _ _ h) hR hA hw
    | _, _, _, _, .sliceCap he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun _ _ h => hQ _ _ h) hR hA hw
    | _, _, _, _, .sliceData he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun _ _ h => hQ _ _ h) hR hA hw
    | _, _, _, _, .deref hp, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hp.wp_mono hds (fun _ _ ⟨v, hv, hq⟩ => ⟨v, hv, hQ v _ hq⟩) hR hA hw
    | _, _, _, _, .store hp hv, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hp.wp_mono hds (fun _ _ h1 =>
          hv.wp_mono hds (fun _ _ ⟨hok, hq⟩ => ⟨hok, hQ () _ hq⟩) hR hA h1) hR hA hw
    | _, _, _, _, .sliceIndex hs hi, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hs.wp_mono hds (fun s _ h1 =>
          hi.wp_mono hds (fun idx m₂ h2 => by
            by_cases hlt : idx.toNat < s.len.toNat
            · simp only [hlt, ↓reduceIte] at h2 ⊢
              obtain ⟨p, v, hp, hl, hq⟩ := h2
              exact ⟨p, v, hp, hl, hQ v m₂ hq⟩
            · simp only [hlt, ↓reduceIte] at h2 ⊢
              exact hA .indexOob m₂ h2) hR hA h1) hR hA hw
    | _, _, _, _, .sliceStore hs hi hv, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hs.wp_mono hds (fun s _ h1 =>
          hi.wp_mono hds (fun idx m₂ h2 => by
            by_cases hlt : idx.toNat < s.len.toNat
            · simp only [hlt, ↓reduceIte] at h2 ⊢
              exact hv.wp_mono hds (fun _ _ ⟨p, hp, hok, hq⟩ =>
                ⟨p, hp, hok, hQ () _ hq⟩) hR hA h2
            · simp only [hlt, ↓reduceIte] at h2 ⊢
              exact hA .indexOob m₂ h2) hR hA h1) hR hA hw
    | _, _, _, _, .subslice hs hlo hhi, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hs.wp_mono hds (fun s _ h1 =>
          hlo.wp_mono hds (fun lo _ h2 =>
            hhi.wp_mono hds (fun hi m₃ h3 => by
              by_cases hbd : lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat
              · simp only [hbd] at h3 ⊢
                cases hdata : s.data with
                | none =>
                    rw [hdata] at h3
                    exact ⟨h3.1, h3.2.1, hQ _ m₃ h3.2.2⟩
                | some p =>
                    rw [hdata] at h3
                    exact hQ _ m₃ h3
              · simp only [hbd, ↓reduceIte] at h3 ⊢
                exact hA .sliceOob m₃ h3) hR hA h2) hR hA h1) hR hA hw
    | _, _, _, _, .let_ he hk, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        he.wp_mono hds (fun x _ hx => (hk x x rfl).wp_mono hds hQ hR hA hx) hR hA hw
    | _, _, _, _, .if_ hc ht he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hc.wp_mono hds (fun _ _ ⟨h1, h2⟩ =>
          ⟨fun hb => ht.wp_mono hds hQ hR hA (h1 hb),
            fun hb => he.wp_mono hds hQ hR hA (h2 hb)⟩) hR hA hw
    | _, _, _, _, .switch_ hs hcs, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hs.wp_mono hds (fun _ _ hv => hcs.wp_mono hds hQ hR hA hv) hR hA hw
    | _, _, _, _, .match_ hs has, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hs.wp_mono hds (fun _ _ hv => has.wp_mono hds hQ hR hA hv) hR hA hw
    | _, _, _, _, .matchNull hs hn hp, ds₁, ds₂, Q₁, Q₂, R₁, R₂, A₁, A₂, hds, hQ, hR, hA,
        _, hw => by
        simp only [Expr.Wp] at hw ⊢
        refine hs.wp_mono hds (fun (p : Option NonNullPtr) m' hv => ?_) hR hA hw
        cases p with
        | none => exact hn.wp_mono hds hQ hR hA hv
        | some nn => exact (hp nn nn rfl).wp_mono hds hQ hR hA hv
    | _, _, _, _, .block hb, ds₁, ds₂, Q₁, Q₂, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        (hb (ds₁.length, Q₁) (ds₂.length, Q₂) ⟨hds.length_eq, hQ⟩).wp_mono hds hQ hR hA hw
    | _, _, _, _, .loop hi hb, ds₁, ds₂, Q₁, Q₂, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hi.wp_mono hds (fun s0 m0 hinv Inv hclosed =>
          hinv Inv fun s m' hbody =>
            hclosed s m'
              ((hb (ds₁.length, Inv) (ds₂.length, Inv) (ds₁.length, Q₁) (ds₂.length, Q₂) s s
                  ⟨hds.length_eq, fun _ _ h => h⟩
                  ⟨hds.length_eq, hQ⟩ rfl).wp_mono
                hds (fun _ _ h => h) hR hA hbody)) hR hA hw
    | _, _, _, _, .jump hl he, ds₁, ds₂, _, _, _, _, _, _, hds, _, hR, hA, _, hw =>
        he.wp_mono hds (fun v _ hv => by
          rw [← hds.length_eq, ← hl.1]
          exact unwind_mono hds (fun _ hm => hl.2 v _ hm) hv) hR hA hw
    | _, _, _, _, .ret he, ds₁, ds₂, _, _, _, _, _, _, hds, _, hR, hA, _, hw =>
        he.wp_mono hds (fun rv _ hv => by
          rw [← hds.length_eq]
          exact unwind_mono hds (fun _ hm => hR rv _ hm) hv) hR hA hw
    | _, _, _, _, .abort r, _, _, _, _, _, _, _, _, _, _, _, hA, _, hw => hA r _ hw
    | _, _, _, _, .absurd he, _, _, _, _, _, _, _, _, hds, _, hR, hA, _, hw =>
        he.wp_mono hds (fun v _ => nomatch v) hR hA hw
    | _, _, _, _, .defer_ (c₁ := c₁) (c₂ := c₂) hc hb, _, _, Q₁, Q₂, _, _, A₁, A₂,
        hds, hQ, hR, hA, _, hw =>
        let hdm : DeferMono
            (fun K m' => Expr.Wp [] (fun _ m'' => K m'') neverPost A₁ c₁ m')
            (fun K m' => Expr.Wp [] (fun _ m'' => K m'') neverPost A₂ c₂ m') :=
          fun _ _ hK _ hw' =>
            hc.wp_mono .nil (fun _ _ h => hK _ h) (fun v => nomatch v) hA hw'
        hb.wp_mono (.cons hdm hds)
          (fun v _ hd => hdm (fun m'' => Q₁ v m'') (fun m'' => Q₂ v m'')
            (fun _ h => hQ v _ h) _ hd) hR hA hw
    | _, r, _, _, .call hf hes, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hes.wp_mono hds (fun _ _ h =>
          unwindIfNever_mono r hds (fun _ ⟨P, E, hcall, hP, hE⟩ =>
            ⟨P, E, hf _ _ P E hcall,
              fun v m'' hp => hQ v m'' (hP v m'' hp),
              fun a m'' he => hA a m'' (hE a m'' he)⟩) h) hR hA hw

  theorem ExprList.Sim.wp_mono : {retTy : HareTy} → {ts : List HareTy} →
      {es₁ es₂ : ExprList Val Label FnSpec retTy ts} →
      ExprList.Sim ValEq LabelMono FnMono es₁ es₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Tup Val ts → Mem 64 → Prop}
        {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel DeferMono ds₁ ds₂ →
        (∀ vs m, Q₁ vs m → Q₂ vs m) →
        (∀ rv m, R₁ rv m → R₂ rv m) →
        (∀ a m, A₁ a m → A₂ a m) →
        ∀ {m : Mem 64}, ExprList.Wp ds₁ Q₁ R₁ A₁ es₁ m → ExprList.Wp ds₂ Q₂ R₂ A₂ es₂ m
    | _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, hQ, _, _, _, hw => hQ () _ hw
    | _, _, _, _, .cons hh ht, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hh.wp_mono hds (fun v _ h =>
          ht.wp_mono hds (fun vs _ h' => hQ (v, vs) _ h') hR hA h) hR hA hw

  theorem ExprFields.Sim.wp_mono : {retTy : HareTy} → {fs : StructFields} →
      {es₁ es₂ : ExprFields Val Label FnSpec retTy fs} →
      ExprFields.Sim ValEq LabelMono FnMono es₁ es₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : ValStruct fs → Mem 64 → Prop}
        {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel DeferMono ds₁ ds₂ →
        (∀ vs m, Q₁ vs m → Q₂ vs m) →
        (∀ rv m, R₁ rv m → R₂ rv m) →
        (∀ a m, A₁ a m → A₂ a m) →
        ∀ {m : Mem 64}, ExprFields.Wp ds₁ Q₁ R₁ A₁ es₁ m → ExprFields.Wp ds₂ Q₂ R₂ A₂ es₂ m
    | _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, hQ, _, _, _, hw => hQ () _ hw
    | _, _, _, _, .cons hh ht, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, hw =>
        hh.wp_mono hds (fun v _ h =>
          ht.wp_mono hds (fun vs _ h' => hQ (v, vs) _ h') hR hA h) hR hA hw

  theorem MatchArms.Sim.wp_mono : {retTy resTy : HareTy} → {ts : List HareTy} →
      {as₁ as₂ : MatchArms Val Label FnSpec retTy resTy ts} →
      MatchArms.Sim ValEq LabelMono FnMono as₁ as₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post resTy} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel DeferMono ds₁ ds₂ →
        (∀ v m, Q₁ v m → Q₂ v m) →
        (∀ rv m, R₁ rv m → R₂ rv m) →
        (∀ a m, A₁ a m → A₂ a m) →
        ∀ {v : ValTagged ts} {m : Mem 64},
          MatchArms.Wp ds₁ Q₁ R₁ A₁ v as₁ m → MatchArms.Wp ds₂ Q₂ R₂ A₂ v as₂ m
    | _, _, [], _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _ => nomatch v
    | _, _, _ :: _, _, _, .cons ha _, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, .inl x, _, hw =>
        (ha x x rfl).wp_mono hds hQ hR hA hw
    | _, _, _ :: _, _, _, .cons _ hr, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, .inr _, _, hw =>
        hr.wp_mono hds hQ hR hA hw

  theorem SwitchCases.Sim.wp_mono : {retTy scrutTy t : HareTy} →
      {cs₁ cs₂ : SwitchCases Val Label FnSpec retTy scrutTy t} →
      SwitchCases.Sim ValEq LabelMono FnMono cs₁ cs₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel DeferMono ds₁ ds₂ →
        (∀ v m, Q₁ v m → Q₂ v m) →
        (∀ rv m, R₁ rv m → R₂ rv m) →
        (∀ a m, A₁ a m → A₂ a m) →
        ∀ {v : Val scrutTy} {m : Mem 64},
          SwitchCases.Wp ds₁ Q₁ R₁ A₁ v cs₁ m → SwitchCases.Wp ds₂ Q₂ R₂ A₂ v cs₂ m
    | _, _, _, _, _, .default hb, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw =>
        hb.wp_mono hds hQ hR hA hw
    | _, scrutTy, _, _, _, .case pat hb hr, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, v, m, hw => by
        letI : DecidableEq (Val scrutTy) := Val.decEq scrutTy
        dsimp only [SwitchCases.Wp] at hw ⊢
        by_cases heq : v = pat
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hb.wp_mono hds hQ hR hA hw
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hr.wp_mono hds hQ hR hA hw
end

/-- Closed-expression monotonicity specialization (`ds = []`). -/
theorem Expr.Wp.mono {retTy t : HareTy} {e : Expr Val Label FnSpec retTy t}
    (hsim : Expr.Sim ValEq LabelMono FnMono e e)
    {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    (hQ : ∀ v m, Q₁ v m → Q₂ v m)
    (hR : ∀ rv m, R₁ rv m → R₂ rv m)
    (hA : ∀ a m, A₁ a m → A₂ a m)
    {m : Mem 64} (hw : Expr.Wp [] Q₁ R₁ A₁ e m) :
    Expr.Wp [] Q₂ R₂ A₂ e m :=
  hsim.wp_mono .nil hQ hR hA hw

/-- Function-level monotonicity for any well-formed `Func`. -/
theorem Func.wp_mono {as : List HareTy} {r : HareTy} {f : Func as r} (hwf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {Q₁ Q₂ : Post r} {A₁ A₂ : AbortPost}
    (hQ : ∀ v m', Q₁ v m' → Q₂ v m')
    (hA : ∀ a m', A₁ a m' → A₂ a m')
    (hw : f.wp args m Q₁ A₁) : f.wp args m Q₂ A₂ :=
  (hwf.toSim ValEq LabelMono FnMono (trel_valEq_refl args)).wp_mono .nil hQ hQ hA hw

/-! ## 5. Separation-Logic Frame Rule (`Expr.Sim.wp_frame`, `Expr.Wp.frame`, `Func.wp_frame`) -/

mutual
  /-- Relational separation-logic frame rule over disjoint `Mem 64` predicate `F`. -/
  theorem Expr.Sim.wp_frame {F : Mem 64 → Prop} : {retTy t : HareTy} →
      {e₁ e₂ : Expr Val Label FnSpec retTy t} →
      Expr.Sim ValEq (LabelFrame F) (FnFrame F) e₁ e₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel (DeferFrame F) ds₁ ds₂ →
        (∀ v m M, Q₁ v m → (Eq m ⋆ F) M → Q₂ v M) →
        (∀ rv m M, R₁ rv m → (Eq m ⋆ F) M → R₂ rv M) →
        (∀ a m M, A₁ a m → (Eq m ⋆ F) M → A₂ a M) →
        ∀ {m M : Mem 64}, Expr.Wp ds₁ Q₁ R₁ A₁ e₁ m → (Eq m ⋆ F) M → Expr.Wp ds₂ Q₂ R₂ A₂ e₂ M
    | _, _, _, _, .var h, _, _, _, _, _, _, _, _, _, hQ, _, _, _, _, hw, hm =>
        h ▸ hQ _ _ _ hw hm
    | _, _, _, _, .const _, _, _, _, _, _, _, _, _, _, hQ, _, _, _, _, hw, hm =>
        hQ _ _ _ hw hm
    | _, _, _, _, .unop _ he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun _ _ _ h hm' => UnOp.wp_mono (fun _ h' => hQ _ _ _ h' hm') h)
          hR hA hw hm
    | _, _, _, _, .binop _ h1 h2, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        h1.wp_frame hds (fun _ _ _ h hm₁ =>
          h2.wp_frame hds (fun _ _ _ h' hm₂ =>
            BinOp.wp_mono (fun _ hr => hQ _ _ _ hr hm₂) h') hR hA h hm₁) hR hA hw hm
    | _, _, _, _, .cast _ he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun _ _ _ h hm' =>
          CastOp.wp_mono (fun _ hr => hQ _ _ _ hr hm') (fun _ ha => hA _ _ _ ha hm') h)
          hR hA hw hm
    | _, _, _, _, .isType idx he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun x _ _ h hm' => hQ (ValTagged.isMember idx x) _ _ h hm') hR hA hw hm
    | _, _, _, _, .isNull he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun (x : Option NonNullPtr) _ _ h hm' => hQ x.isNone _ _ h hm') hR hA hw hm
    | _, _, _, _, .mkTuple hes, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hes.wp_frame hds (fun vs _ _ h hm' => hQ (ValTuple.ofTup vs) _ _ h hm') hR hA hw hm
    | _, _, _, _, .projTuple idx he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun x _ _ h hm' => hQ (ValTuple.get x idx) _ _ h hm') hR hA hw hm
    | _, _, _, _, .mkStruct _ _ hes, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hes.wp_frame hds hQ hR hA hw hm
    | _, _, _, _, .projStruct idx he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun x _ _ h hm' => hQ (ValStruct.get x idx) _ _ h hm') hR hA hw hm
    | _, _, _, _, .mkSlice hd hl hc, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hd.wp_frame hds (fun d _ _ h1 hm₁ =>
          hl.wp_frame hds (fun l _ _ h2 hm₂ =>
            hc.wp_frame hds (fun c _ _ h3 hm₃ => hQ ⟨d, l, c⟩ _ _ h3 hm₃) hR hA h2 hm₂)
            hR hA h1 hm₁) hR hA hw hm
    | _, _, _, _, .sliceLen he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun (s : SliceVal) _ _ h hm' => hQ s.len _ _ h hm') hR hA hw hm
    | _, _, _, _, .sliceCap he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun (s : SliceVal) _ _ h hm' => hQ s.cap _ _ h hm') hR hA hw hm
    | _, _, _, _, .sliceData he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun (s : SliceVal) _ _ h hm' => hQ s.data _ _ h hm') hR hA hw hm
    | _, t, _, _, .deref hp, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hp.wp_frame hds (fun (ptr : NonNullPtr) m' M' ⟨v, hv, hq⟩ hm' =>
          ⟨v, loadHare_frame hm' t ptr.addr v hv, hQ v m' M' hq hm'⟩) hR hA hw hm
    | _, _, _, _, .store (t := t) hp hv, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hp.wp_frame hds (fun (ptr : NonNullPtr) _ _ h1 hm₁ =>
          hv.wp_frame hds (fun v m₂ M₂ ⟨hok, hq⟩ hm₂ =>
            ⟨storeOkHare_frame hm₂ hok,
              hQ () _ _ hq (storeMemHare_frame t hm₂ ptr.addr v hok)⟩)
            hR hA h1 hm₁) hR hA hw hm
    | _, t, _, _, .sliceIndex hs hi, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hs.wp_frame hds (fun (s : SliceVal) _ _ h1 hm₁ =>
          hi.wp_frame hds (fun (idx : BitVec 64) m₂ M₂ h2 hm₂ => by
            by_cases hlt : idx.toNat < s.len.toNat
            · simp only [hlt, ↓reduceIte] at h2 ⊢
              obtain ⟨p, v, hp, hl, hq⟩ := h2
              exact ⟨p, v, hp, loadHare_frame hm₂ t _ v hl, hQ v m₂ M₂ hq hm₂⟩
            · simp only [hlt, ↓reduceIte] at h2 ⊢
              exact hA .indexOob m₂ M₂ h2 hm₂) hR hA h1 hm₁) hR hA hw hm
    | _, _, _, _, .sliceStore (t := t) hs hi hv, _, _, _, _, _, _, _, _, hds, hQ, hR, hA,
        _, _, hw, hm =>
        hs.wp_frame hds (fun (s : SliceVal) _ _ h1 hm₁ =>
          hi.wp_frame hds (fun (idx : BitVec 64) m₂ M₂ h2 hm₂ => by
            by_cases hlt : idx.toNat < s.len.toNat
            · simp only [hlt, ↓reduceIte] at h2 ⊢
              exact hv.wp_frame hds (fun v _ _ ⟨p, hp, hok, hq⟩ hm₃ =>
                ⟨p, hp, storeOkHare_frame hm₃ hok,
                  hQ () _ _ hq (storeMemHare_frame t hm₃ _ v hok)⟩) hR hA h2 hm₂
            · simp only [hlt, ↓reduceIte] at h2 ⊢
              exact hA .indexOob m₂ M₂ h2 hm₂) hR hA h1 hm₁) hR hA hw hm
    | _, .slice _, _, _, .subslice hs hlo hhi, _, _, _, _, _, _, _, _, hds, hQ, hR, hA,
        _, _, hw, hm =>
        hs.wp_frame hds (fun (s : SliceVal) _ _ h1 hm₁ =>
          hlo.wp_frame hds (fun (lo : BitVec 64) _ _ h2 hm₂ =>
            hhi.wp_frame hds (fun (hi : BitVec 64) m₃ M₃ h3 hm₃ => by
              by_cases hbd : lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat
              · simp only [hbd] at h3 ⊢
                cases hdata : s.data with
                | none =>
                    rw [hdata] at h3
                    exact ⟨h3.1, h3.2.1, hQ _ m₃ M₃ h3.2.2 hm₃⟩
                | some p =>
                    rw [hdata] at h3
                    exact hQ _ m₃ M₃ h3 hm₃
              · simp only [hbd, ↓reduceIte] at h3 ⊢
                exact hA .sliceOob m₃ M₃ h3 hm₃) hR hA h2 hm₂) hR hA h1 hm₁) hR hA hw hm
    | _, _, _, _, .let_ he hk, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun x _ _ hx hm' =>
          (hk x x rfl).wp_frame hds hQ hR hA hx hm') hR hA hw hm
    | _, _, _, _, .if_ hc ht he, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hc.wp_frame hds (fun _ _ _ ⟨h1, h2⟩ hm' =>
          ⟨fun hb => ht.wp_frame hds hQ hR hA (h1 hb) hm',
            fun hb => he.wp_frame hds hQ hR hA (h2 hb) hm'⟩) hR hA hw hm
    | _, _, _, _, .switch_ hs hcs, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hs.wp_frame hds (fun v _ _ hv hm' => hcs.wp_frame hds hQ hR hA (v := v) hv hm') hR hA hw hm
    | _, _, _, _, .match_ hs has, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hs.wp_frame hds (fun v _ _ hv hm' => has.wp_frame hds hQ hR hA (v := v) hv hm') hR hA hw hm
    | _, _, _, _, .matchNull hs hn hp, ds₁, ds₂, Q₁, Q₂, R₁, R₂, A₁, A₂, hds, hQ, hR, hA,
        _, _, hw, hm => by
        simp only [Expr.Wp] at hw ⊢
        refine hs.wp_frame hds (fun (p : Option NonNullPtr) m' M' hv hm' => ?_) hR hA hw hm
        cases p with
        | none => exact hn.wp_frame hds hQ hR hA hv hm'
        | some nn => exact (hp nn nn rfl).wp_frame hds hQ hR hA hv hm'
    | _, _, _, _, .block hb, ds₁, ds₂, Q₁, Q₂, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        (hb (ds₁.length, Q₁) (ds₂.length, Q₂) ⟨hds.length_eq, hQ⟩).wp_frame
          hds hQ hR hA hw hm
    | _, _, _, _, .loop (st := st) hi hb, ds₁, ds₂, Q₁, Q₂, _, _, _, _, hds, hQ, hR, hA,
        _, _, hw, hm =>
        hi.wp_frame hds
          (Q₁ := fun s0 m0 => ∀ (Inv : Post st),
            (∀ s m', Expr.Wp ds₁ Inv _ _ _ m' → Inv s m') → Inv s0 m0)
          (Q₂ := fun s0 M0 => ∀ (Inv : Post st),
            (∀ s M', Expr.Wp ds₂ Inv _ _ _ M' → Inv s M') → Inv s0 M0)
          (fun s0 m0 M0 hinv hm0 Inv₂ hclosed =>
            let Inv₁ : Post st := fun s m' => ∀ M', (Eq m' ⋆ F) M' → Inv₂ s M'
            hinv Inv₁ (fun s m' hbody M' hm' =>
              hclosed s M'
                ((hb (ds₁.length, Inv₁) (ds₂.length, Inv₂) (ds₁.length, Q₁) (ds₂.length, Q₂) s s
                    ⟨hds.length_eq, fun _ _ _ hi' hm'' => hi' _ hm''⟩
                    ⟨hds.length_eq, hQ⟩ rfl).wp_frame
                  hds (fun _ _ _ hi' hm'' => hi' _ hm'') hR hA hbody hm'))
              M0 hm0) hR hA hw hm
    | _, _, _, _, .jump hl he, ds₁, ds₂, _, _, _, _, _, _, hds, _, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun v _ _ hv hm' => by
          rw [← hds.length_eq, ← hl.1]
          exact unwind_frame hds (fun _ _ hm₁ hm₂ => hl.2 v _ _ hm₁ hm₂) hv hm') hR hA hw hm
    | _, _, _, _, .ret he, ds₁, ds₂, _, _, _, _, _, _, hds, _, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun rv _ _ hv hm' => by
          rw [← hds.length_eq]
          exact unwind_frame hds (fun _ _ hm₁ hm₂ => hR rv _ _ hm₁ hm₂) hv hm') hR hA hw hm
    | _, _, _, _, .abort r, _, _, _, _, _, _, _, _, _, _, _, hA, _, _, hw, hm =>
        hA r _ _ hw hm
    | _, _, _, _, .absurd he, _, _, _, _, _, _, _, _, hds, _, hR, hA, _, _, hw, hm =>
        he.wp_frame hds (fun v _ _ => nomatch v) hR hA hw hm
    | _, _, _, _, .defer_ (c₁ := c₁) (c₂ := c₂) hc hb, _, _, Q₁, Q₂, _, _, A₁, A₂,
        hds, hQ, hR, hA, _, _, hw, hm =>
        let hdf : DeferFrame F
            (fun K m' => Expr.Wp [] (fun _ m'' => K m'') neverPost A₁ c₁ m')
            (fun K M' => Expr.Wp [] (fun _ M'' => K M'') neverPost A₂ c₂ M') :=
          fun _ _ hK _ _ hw' hm' =>
            hc.wp_frame .nil (fun _ _ _ h hm'' => hK _ _ h hm'')
              (fun v => nomatch v) hA hw' hm'
        hb.wp_frame (.cons hdf hds)
          (fun v _ _ hd hm' => hdf (fun m'' => Q₁ v m'') (fun M'' => Q₂ v M'')
            (fun _ _ h hm'' => hQ v _ _ h hm'') _ _ hd hm')
          hR hA hw hm
    | _, r, _, _, .call hf hes, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hes.wp_frame hds (fun _ _ _ h hm' =>
          unwindIfNever_frame r hds (fun _ _ ⟨P, E, hcall, hP, hE⟩ hm₁ =>
            ⟨fun v M'' => (P v ⋆ F) M'', fun a M'' => (E a ⋆ F) M'',
              hf _ _ _ P E hcall hm₁,
              fun v M'' hpf =>
                let ⟨m'', hp, hmf⟩ := sep_eq_of_sep hpf
                hQ v m'' M'' (hP v m'' hp) hmf,
              fun a M'' hef =>
                let ⟨m'', he, hmf⟩ := sep_eq_of_sep hef
                hA a m'' M'' (hE a m'' he) hmf⟩) h hm') hR hA hw hm

  theorem ExprList.Sim.wp_frame {F : Mem 64 → Prop} : {retTy : HareTy} → {ts : List HareTy} →
      {es₁ es₂ : ExprList Val Label FnSpec retTy ts} →
      ExprList.Sim ValEq (LabelFrame F) (FnFrame F) es₁ es₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Tup Val ts → Mem 64 → Prop}
        {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel (DeferFrame F) ds₁ ds₂ →
        (∀ vs m M, Q₁ vs m → (Eq m ⋆ F) M → Q₂ vs M) →
        (∀ rv m M, R₁ rv m → (Eq m ⋆ F) M → R₂ rv M) →
        (∀ a m M, A₁ a m → (Eq m ⋆ F) M → A₂ a M) →
        ∀ {m M : Mem 64}, ExprList.Wp ds₁ Q₁ R₁ A₁ es₁ m → (Eq m ⋆ F) M →
          ExprList.Wp ds₂ Q₂ R₂ A₂ es₂ M
    | _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, hQ, _, _, _, _, hw, hm => hQ () _ _ hw hm
    | _, _, _, _, .cons hh ht, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hh.wp_frame hds (fun v _ _ h hm₁ =>
          ht.wp_frame hds (fun vs _ _ h' hm₂ => hQ (v, vs) _ _ h' hm₂) hR hA h hm₁)
          hR hA hw hm

  theorem ExprFields.Sim.wp_frame {F : Mem 64 → Prop} : {retTy : HareTy} → {fs : StructFields} →
      {es₁ es₂ : ExprFields Val Label FnSpec retTy fs} →
      ExprFields.Sim ValEq (LabelFrame F) (FnFrame F) es₁ es₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : ValStruct fs → Mem 64 → Prop}
        {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel (DeferFrame F) ds₁ ds₂ →
        (∀ vs m M, Q₁ vs m → (Eq m ⋆ F) M → Q₂ vs M) →
        (∀ rv m M, R₁ rv m → (Eq m ⋆ F) M → R₂ rv M) →
        (∀ a m M, A₁ a m → (Eq m ⋆ F) M → A₂ a M) →
        ∀ {m M : Mem 64}, ExprFields.Wp ds₁ Q₁ R₁ A₁ es₁ m → (Eq m ⋆ F) M →
          ExprFields.Wp ds₂ Q₂ R₂ A₂ es₂ M
    | _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, hQ, _, _, _, _, hw, hm => hQ () _ _ hw hm
    | _, _, _, _, .cons hh ht, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, hw, hm =>
        hh.wp_frame hds (fun v _ _ h hm₁ =>
          ht.wp_frame hds (fun vs _ _ h' hm₂ => hQ (v, vs) _ _ h' hm₂) hR hA h hm₁)
          hR hA hw hm

  theorem MatchArms.Sim.wp_frame {F : Mem 64 → Prop} : {retTy resTy : HareTy} →
      {ts : List HareTy} → {as₁ as₂ : MatchArms Val Label FnSpec retTy resTy ts} →
      MatchArms.Sim ValEq (LabelFrame F) (FnFrame F) as₁ as₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post resTy} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel (DeferFrame F) ds₁ ds₂ →
        (∀ v m M, Q₁ v m → (Eq m ⋆ F) M → Q₂ v M) →
        (∀ rv m M, R₁ rv m → (Eq m ⋆ F) M → R₂ rv M) →
        (∀ a m M, A₁ a m → (Eq m ⋆ F) M → A₂ a M) →
        ∀ {v : ValTagged ts} {m M : Mem 64},
          MatchArms.Wp ds₁ Q₁ R₁ A₁ v as₁ m → (Eq m ⋆ F) M →
          MatchArms.Wp ds₂ Q₂ R₂ A₂ v as₂ M
    | _, _, [], _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, v, _, _, _, _ => nomatch v
    | _, _, _ :: _, _, _, .cons ha _, _, _, _, _, _, _, _, _, hds, hQ, hR, hA,
        .inl x, _, _, hw, hm =>
        (ha x x rfl).wp_frame hds hQ hR hA hw hm
    | _, _, _ :: _, _, _, .cons _ hr, _, _, _, _, _, _, _, _, hds, hQ, hR, hA,
        .inr _, _, _, hw, hm =>
        hr.wp_frame hds hQ hR hA hw hm

  theorem SwitchCases.Sim.wp_frame {F : Mem 64 → Prop} : {retTy scrutTy t : HareTy} →
      {cs₁ cs₂ : SwitchCases Val Label FnSpec retTy scrutTy t} →
      SwitchCases.Sim ValEq (LabelFrame F) (FnFrame F) cs₁ cs₂ →
      ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
        DeferRel (DeferFrame F) ds₁ ds₂ →
        (∀ v m M, Q₁ v m → (Eq m ⋆ F) M → Q₂ v M) →
        (∀ rv m M, R₁ rv m → (Eq m ⋆ F) M → R₂ rv M) →
        (∀ a m M, A₁ a m → (Eq m ⋆ F) M → A₂ a M) →
        ∀ {v : Val scrutTy} {m M : Mem 64},
          SwitchCases.Wp ds₁ Q₁ R₁ A₁ v cs₁ m → (Eq m ⋆ F) M →
          SwitchCases.Wp ds₂ Q₂ R₂ A₂ v cs₂ M
    | _, _, _, _, _, .default hb, _, _, _, _, _, _, _, _, hds, hQ, hR, hA, _, _, _, hw, hm =>
        hb.wp_frame hds hQ hR hA hw hm
    | _, scrutTy, _, _, _, .case pat hb hr, _, _, _, _, _, _, _, _, hds, hQ, hR, hA,
        v, m, M, hw, hm => by
        letI : DecidableEq (Val scrutTy) := Val.decEq scrutTy
        dsimp only [SwitchCases.Wp] at hw ⊢
        by_cases heq : v = pat
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hb.wp_frame hds hQ hR hA hw hm
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hr.wp_frame hds hQ hR hA hw hm
end

/-- Closed-expression separation-logic frame rule (`ds = []`). -/
theorem Expr.Wp.frame {F : Mem 64 → Prop} {retTy t : HareTy}
    {e : Expr Val Label FnSpec retTy t}
    (hsim : Expr.Sim ValEq (LabelFrame F) (FnFrame F) e e)
    {Q : Post t} {R : Post retTy} {A : AbortPost} {m M : Mem 64}
    (hw : Expr.Wp [] Q R A e m) (hm : (Eq m ⋆ F) M) :
    Expr.Wp [] (fun v M' => (Q v ⋆ F) M') (fun rv M' => (R rv ⋆ F) M')
      (fun a M' => (A a ⋆ F) M') e M :=
  hsim.wp_frame .nil
    (fun _ _ _ hq h => sep_of_eq hq h)
    (fun _ _ _ hr h => sep_of_eq hr h)
    (fun _ _ _ ha h => sep_of_eq ha h) hw hm

/-- Function-level separation-logic frame rule for any well-formed `Func`. -/
theorem Func.wp_frame {as : List HareTy} {r : HareTy} {f : Func as r} (hwf : f.Wf)
    {F : Mem 64 → Prop} {args : Tup Val as} {m M : Mem 64} {Q : Post r} {A : AbortPost}
    (hw : f.wp args m Q A) (hm : (Eq m ⋆ F) M) :
    f.wp args M (fun v M' => (Q v ⋆ F) M') (fun a M' => (A a ⋆ F) M') :=
  Expr.Wp.frame (hwf.toSim ValEq (LabelFrame F) (FnFrame F) (trel_valEq_refl args)) hw hm

/-! ## 6. Loop Induction, Measure Rule, and Total-Correctness Divergence Check -/

/-- Compiler-ready loop elimination / induction principle (analogous to
`WordLoop.Body.Wp.loop_induction`): instantiates the Knaster-Tarski fixed point at `motive`. -/
theorem Expr.Wp.loop_elim {retTy st t : HareTy} {ds : List DeferWp}
    {Q : Post t} {R : Post retTy} {A : AbortPost}
    {init : Expr Val Label FnSpec retTy st}
    {body : Label st → Label t → Val st → Expr Val Label FnSpec retTy st}
    (hinit_sim : Expr.Sim ValEq LabelMono FnMono init init)
    (hds : DeferRel DeferMono ds ds)
    {motive : Post st}
    (hstep : ∀ s m',
      Expr.Wp ds motive R A (body (ds.length, motive) (ds.length, Q) s) m' → motive s m')
    {m : Mem 64} (h : Expr.Wp ds Q R A (.loop init body) m) :
    Expr.Wp ds motive R A init m :=
  hinit_sim.wp_mono hds (fun _ _ hinv => hinv motive hstep)
    (fun _ _ hr => hr) (fun _ _ ha => ha) h

/-- Strong-induction measure rule for verifying Hare `for` / `loop` expressions. -/
theorem Expr.Wp.loop_measure {retTy st t : HareTy} {ds : List DeferWp}
    {Q : Post t} {R : Post retTy} {A : AbortPost}
    {init : Expr Val Label FnSpec retTy st}
    {body : Label st → Label t → Val st → Expr Val Label FnSpec retTy st}
    (hinit_sim : Expr.Sim ValEq LabelMono FnMono init init)
    (hbody_sim : ∀ c₁ c₂ k₁ k₂ s, LabelMono st c₁ c₂ → LabelMono t k₁ k₂ →
      Expr.Sim ValEq LabelMono FnMono (body c₁ k₁ s) (body c₂ k₂ s))
    (hds : DeferRel DeferMono ds ds)
    (I : Nat → Post st) {m : Mem 64}
    (hinit : Expr.Wp ds (fun s0 m0 => ∃ n, I n s0 m0) R A init m)
    (hstep : ∀ n s m', I n s m' →
      Expr.Wp ds (fun s' m'' => ∃ n', n' < n ∧ I n' s' m'') R A
        (body (ds.length, fun s' m'' => ∃ n', n' < n ∧ I n' s' m'') (ds.length, Q) s) m') :
    Expr.Wp ds Q R A (.loop init body) m := by
  refine hinit_sim.wp_mono hds ?_ (fun _ _ hr => hr) (fun _ _ ha => ha) hinit
  intro s0 m0 ⟨n, hI⟩ Inv hclosed
  induction n using Nat.strongRecOn generalizing s0 m0 with
  | _ n ih =>
      refine hclosed s0 m0 ?_
      let Next : Post st := fun s' m'' => ∃ n', n' < n ∧ I n' s' m''
      have hsub : ∀ s' m'', Next s' m'' → Inv s' m'' :=
        fun s' m'' ⟨n', hlt, hI'⟩ => ih n' hlt s' m'' hI'
      have hsim : Expr.Sim ValEq LabelMono FnMono
          (body (ds.length, Next) (ds.length, Q) s0)
          (body (ds.length, Inv) (ds.length, Q) s0) :=
        hbody_sim (ds.length, Next) (ds.length, Inv) (ds.length, Q) (ds.length, Q) s0
          ⟨rfl, hsub⟩ ⟨rfl, fun _ _ h => h⟩
      exact hsim.wp_mono hds hsub (fun _ _ hr => hr) (fun _ _ ha => ha) (hstep n s0 m0 hI)

/-- Convenient `ds = []` specialization of `Expr.Wp.loop_measure` when the initial state
is already concrete (e.g. `.const` or `.mkTuple` of values). -/
theorem Expr.Wp.loop_measure_val {retTy st t : HareTy}
    {Q : Post t} {R : Post retTy} {A : AbortPost}
    {body : Label st → Label t → Val st → Expr Val Label FnSpec retTy st}
    (hbody_sim : ∀ c₁ c₂ k₁ k₂ s, LabelMono st c₁ c₂ → LabelMono t k₁ k₂ →
      Expr.Sim ValEq LabelMono FnMono (body c₁ k₁ s) (body c₂ k₂ s))
    (I : Nat → Post st) {n : Nat} {s0 : Val st} {m0 : Mem 64}
    (hinit : I n s0 m0)
    (hstep : ∀ n s m', I n s m' →
      Expr.Wp [] (fun s' m'' => ∃ n', n' < n ∧ I n' s' m'') R A
        (body (0, fun s' m'' => ∃ n', n' < n ∧ I n' s' m'') (0, Q) s) m') :
    ∀ (Inv : Post st),
      (∀ s m', Expr.Wp [] Inv R A (body (0, Inv) (0, Q) s) m' → Inv s m') →
      Inv s0 m0 :=
  Expr.Wp.loop_measure (init := .const s0) (body := body)
    (.const s0) hbody_sim .nil I (m := m0) ⟨n, hinit⟩ hstep

/-- Total-correctness sanity check: an infinite loop with no exit has no `Wp` derivation. -/
theorem Expr.Wp.not_diverge {retTy t : HareTy} {Q : Post t} {R : Post retTy} {A : AbortPost}
    {m : Mem 64} :
    ¬ Expr.Wp [] Q R A
        (.loop (.const (t := .void) ()) (fun lCont _ _ => .jump lCont (.const ()))) m := by
  intro h
  exact h (fun _ _ => False) (fun _ _ hbody => hbody)

/-! ## 7. Derived Combinator WP Laws (`?`, `!`, `assert`, `&&`, `||`, `seq`) -/

theorem wp_seq {retTy t : HareTy} {ds : List DeferWp} {Q : Post t} {R : Post retTy}
    {A : AbortPost} {e₁ : Expr Val Label FnSpec retTy .void}
    {e₂ : Expr Val Label FnSpec retTy t} {m : Mem 64} :
    Expr.Wp ds Q R A (.seq e₁ e₂) m ↔
      Expr.Wp ds (fun _ m' => Expr.Wp ds Q R A e₂ m') R A e₁ m :=
  Iff.rfl

theorem wp_and {retTy : HareTy} {ds : List DeferWp} {Q : Post .bool} {R : Post retTy}
    {A : AbortPost} {e₁ e₂ : Expr Val Label FnSpec retTy .bool} {m : Mem 64} :
    Expr.Wp ds Q R A (.and_ e₁ e₂) m ↔
      Expr.Wp ds (fun b m' => (b = true → Expr.Wp ds Q R A e₂ m') ∧
        (b = false → Q false m')) R A e₁ m :=
  Iff.rfl

theorem wp_or {retTy : HareTy} {ds : List DeferWp} {Q : Post .bool} {R : Post retTy}
    {A : AbortPost} {e₁ e₂ : Expr Val Label FnSpec retTy .bool} {m : Mem 64} :
    Expr.Wp ds Q R A (.or_ e₁ e₂) m ↔
      Expr.Wp ds (fun b m' => (b = true → Q true m') ∧
        (b = false → Expr.Wp ds Q R A e₂ m')) R A e₁ m :=
  Iff.rfl

theorem wp_assert {retTy : HareTy} {ds : List DeferWp} {Q : Post .void} {R : Post retTy}
    {A : AbortPost} {cond : Expr Val Label FnSpec retTy .bool} {m : Mem 64} :
    Expr.Wp ds Q R A (.assert_ cond) m ↔
      Expr.Wp ds (fun b m' => (b = true → Q () m') ∧ (b = false → A .assertFail m'))
        R A cond m :=
  Iff.rfl

private theorem wp_injectUnwrap {retTy : HareTy} {ds : List DeferWp} {R : Post retTy}
    {A : AbortPost} :
    ∀ {okTs : List HareTy} {t : HareTy} {Q : Post (HareTy.unwrapTy okTs)}
      (m : Member t okTs) (x : Val t) (mem : Mem 64),
      Expr.Wp ds Q R A (Expr.injectUnwrap m x) mem ↔
        Q (ValTagged.unwrap (ValTagged.inj m x)) mem
  | [_], _, _, .here, _, _ => Iff.rfl
  | [_], _, _, .there m, _, _ => nomatch m
  | _ :: _ :: _, _, _, _, _, _ => Iff.rfl

private theorem wp_errInjectExpr {ds : List DeferWp} {A : AbortPost} :
    ∀ {t retTy : HareTy} {Q R : Post retTy} (inj : ErrInject t retTy) (x : Val t) (mem : Mem 64),
      Expr.Wp ds Q R A (Expr.errInjectExpr inj (.var x)) mem ↔ Q (inj.apply x) mem
  | _, _, _, _, .refl, _, _ => Iff.rfl
  | _, _, _, _, .union _, _, _ => Iff.rfl

private def mapTaggedLift {okTs fullOkTs : List HareTy}
    (lift : ∀ {u}, Member u okTs → Member u fullOkTs) :
    ValTagged okTs → ValTagged fullOkTs :=
  match okTs with
  | [] => fun v => nomatch v
  | _ :: _ => fun
      | .inl x => ValTagged.inj (lift .here) x
      | .inr r => mapTaggedLift (fun m => lift (.there m)) r

private theorem mapTaggedLift_cons_fn :
    ∀ {a : HareTy} {ts fullOkTs : List HareTy}
      (f : ∀ {u}, Member u ts → Member u fullOkTs) (r : ValTagged ts),
      mapTaggedLift (fullOkTs := a :: fullOkTs) (fun m => .there (f m)) r =
        .inr (mapTaggedLift f r)
  | _, [], _, _, r => nomatch r
  | _, _ :: _, _, _, .inl _ => rfl
  | _, _ :: _, _, f, .inr r' => mapTaggedLift_cons_fn (fun m => f (.there m)) r'

private theorem mapTaggedLift_id :
    ∀ {okTs : List HareTy} (v : ValTagged okTs), mapTaggedLift id v = v
  | [], v => nomatch v
  | _ :: _, .inl _ => rfl
  | _ :: _, .inr r => by
      change mapTaggedLift (fun m => .there (id m)) r = .inr r
      rw [mapTaggedLift_cons_fn id r, mapTaggedLift_id r]

private theorem wp_tryPropArms {retTy : HareTy} {fullOkTs : List HareTy} {ds : List DeferWp}
    {Q : Post (HareTy.unwrapTy fullOkTs)} {R : Post retTy} {A : AbortPost} :
    ∀ {ts okTs : List HareTy}
      (lift : ∀ {u}, Member u okTs → Member u fullOkTs)
      (part : ErrPartition ts okTs retTy) (v : ValTagged ts) (m : Mem 64),
      MatchArms.Wp ds Q R A v (Expr.tryPropArms lift part) m ↔
        match part.split v with
        | .inl errV => unwind ds.length ds (fun m' => R errV m') m
        | .inr okV => Q (ValTagged.unwrap (mapTaggedLift lift okV)) m
  | _, _, _, .nil, v, _ => nomatch v
  | _, _, lift, .ok _ _, .inl x, m => by
      dsimp only [MatchArms.Wp, Expr.tryPropArms, ErrPartition.split, mapTaggedLift]
      exact wp_injectUnwrap (lift .here) x m
  | _, _, lift, .ok _ rest, .inr r, m => by
      change MatchArms.Wp ds Q R A r (Expr.tryPropArms (fun m => lift (.there m)) rest) m ↔ _
      rw [wp_tryPropArms (fun m => lift (.there m)) rest r m]
      dsimp only [ErrPartition.split]
      cases rest.split r <;> rfl
  | _, _, _, .err _ inj _, .inl x, m => by
      dsimp only [MatchArms.Wp, Expr.tryPropArms, ErrPartition.split, Expr.Wp]
      exact wp_errInjectExpr inj x m
  | _, _, lift, .err _ _ rest, .inr r, m =>
      wp_tryPropArms lift rest r m

/-- Exact 1-step WP characterization of Hare `?` error propagation (§6.7.31.1–3):
propagates errors by unwinding `ds` and calling `R`, or yields the unwrapped non-error value. -/
theorem wp_tryProp {retTy : HareTy} {ts okTs : List HareTy} {ds : List DeferWp}
    {Q : Post (HareTy.unwrapTy okTs)} {R : Post retTy} {A : AbortPost}
    (part : ErrPartition ts okTs retTy) (e : Expr Val Label FnSpec retTy (.tagged ts))
    (m : Mem 64) :
    Expr.Wp ds Q R A (.tryProp part e) m ↔
      Expr.Wp ds (fun v m' =>
        match part.split v with
        | .inl errV => unwind ds.length ds (fun m'' => R errV m'') m'
        | .inr okV => Q okV.unwrap m') R A e m := by
  have hpost :
      (fun v m' => MatchArms.Wp ds Q R A v (Expr.tryPropArms id part) m') =
      (fun v m' => match part.split v with
        | .inl errV => unwind ds.length ds (fun m'' => R errV m'') m'
        | .inr okV => Q okV.unwrap m') := by
    funext v m'
    apply propext
    rw [wp_tryPropArms id part v m']
    cases hsp : part.split v with
    | inl errV => exact Iff.rfl
    | inr okV =>
        dsimp only
        rw [mapTaggedLift_id okV]
  show Expr.Wp ds (fun v m' => MatchArms.Wp ds Q R A v (Expr.tryPropArms id part) m') R A e m ↔ _
  rw [hpost]
  exact Iff.rfl

private theorem wp_tryAssertArms {retTy : HareTy} {fullOkTs : List HareTy} {ds : List DeferWp}
    {Q : Post (HareTy.unwrapTy fullOkTs)} {R : Post retTy} {A : AbortPost} :
    ∀ {ts okTs : List HareTy}
      (lift : ∀ {u}, Member u okTs → Member u fullOkTs)
      (part : AssertPartition ts okTs) (v : ValTagged ts) (m : Mem 64),
      MatchArms.Wp ds Q R A v (Expr.tryAssertArms (retTy := retTy) lift part) m ↔
        match part.split v with
        | none => A .errorAssertFail m
        | some okV => Q (ValTagged.unwrap (mapTaggedLift lift okV)) m
  | _, _, _, .nil, v, _ => nomatch v
  | _, _, lift, .ok _ _, .inl x, m => by
      dsimp only [MatchArms.Wp, Expr.tryAssertArms, AssertPartition.split, mapTaggedLift]
      exact wp_injectUnwrap (lift .here) x m
  | _, _, lift, .ok _ rest, .inr r, m => by
      change MatchArms.Wp ds Q R A r
        (Expr.tryAssertArms (retTy := retTy) (fun m => lift (.there m)) rest) m ↔ _
      rw [wp_tryAssertArms (fun m => lift (.there m)) rest r m]
      dsimp only [AssertPartition.split]
      cases rest.split r <;> rfl
  | _, _, _, .err _ _, .inl _, _ => Iff.rfl
  | _, _, lift, .err _ rest, .inr r, m =>
      wp_tryAssertArms lift rest r m

/-- Exact 1-step WP characterization of Hare `!` error assertion (§6.7.31.4):
aborts immediately with `.errorAssertFail` (skipping `ds`!) on error, or yields the remainder. -/
theorem wp_tryAssert {retTy : HareTy} {ts okTs : List HareTy} {ds : List DeferWp}
    {Q : Post (HareTy.unwrapTy okTs)} {R : Post retTy} {A : AbortPost}
    (part : AssertPartition ts okTs) (e : Expr Val Label FnSpec retTy (.tagged ts))
    (m : Mem 64) :
    Expr.Wp ds Q R A (.tryAssert part e) m ↔
      Expr.Wp ds (fun v m' =>
        match part.split v with
        | none => A .errorAssertFail m'
        | some okV => Q okV.unwrap m') R A e m := by
  have hpost :
      (fun v m' => MatchArms.Wp ds Q R A v (Expr.tryAssertArms (retTy := retTy) id part) m') =
      (fun v m' => match part.split v with
        | none => A .errorAssertFail m'
        | some okV => Q okV.unwrap m') := by
    funext v m'
    apply propext
    rw [wp_tryAssertArms id part v m']
    cases hsp : part.split v with
    | none => exact Iff.rfl
    | some okV =>
        dsimp only
        rw [mapTaggedLift_id okV]
  show Expr.Wp ds (fun v m' =>
      MatchArms.Wp ds Q R A v (Expr.tryAssertArms (retTy := retTy) id part) m') R A e m ↔ _
  rw [hpost]
  exact Iff.rfl

/-! ## 8. Separation-Logic Cell & Slice Array Helpers -/

theorem loadHare_cell_int {it : IntTy} {a : BitVec 64} {v : BitVec it.width}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell (t := it.toQbeTy) a v ⋆ R) m) :
    loadHare m (.int it) a = some v := by
  have hb : it.toQbeTy.bytes ≤ 2 ^ 64 := by cases it <;> decide
  exact LeanQbe.T.loadVal_cell hb hm

theorem store_cell_int {it : IntTy} {a : BitVec 64} {v0 : BitVec it.width} (v : BitVec it.width)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell (t := it.toQbeTy) a v0 ⋆ R) m) :
    storeOkHare m (.int it) a v ∧
      (cell (t := it.toQbeTy) a v ⋆ R) (storeMemHare m (.int it) a v) := by
  have hb : it.toQbeTy.bytes ≤ 2 ^ 64 := by cases it <;> decide
  exact LeanQbe.T.store_cell v hb hm

theorem loadHare_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) : loadHare m .u64 a = some v :=
  LeanQbe.T.loadVal_cell64 hm

theorem store_cell64 {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v0 ⋆ R) m) :
    storeOkHare m .u64 a v ∧ (cell64 a v ⋆ R) (storeMemHare m .u64 a v) :=
  LeanQbe.T.store_cell64 v hm

theorem loadHare_cell_rune {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) a v ⋆ R) m) : loadHare m .rune a = some v :=
  loadHare_cell_int (it := .u32) hm

theorem store_cell_rune {a : BitVec 64} {v0 : BitVec 32} (v : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell (t := i32) a v0 ⋆ R) m) :
    storeOkHare m .rune a v ∧ (cell (t := i32) a v ⋆ R) (storeMemHare m .rune a v) :=
  store_cell_int (it := .u32) v hm

theorem loadHare_array64 {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) :
    loadHare m .u64 (base + BitVec.ofNat 64 (i * HareTy.u64.stride)) = some xs[i] := by
  have hmul : i * HareTy.u64.stride = 8 * i := by
    change i * 8 = 8 * i
    exact Nat.mul_comm i 8
  rw [hmul]
  exact LeanQbe.T.loadVal_array64 hi hm

theorem store_array64 {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) :
    storeOkHare m .u64 (base + BitVec.ofNat 64 (i * HareTy.u64.stride)) v ∧
      (array64 base (xs.set i v) ⋆ R)
        (storeMemHare m .u64 (base + BitVec.ofNat 64 (i * HareTy.u64.stride)) v) := by
  have hmul : i * HareTy.u64.stride = 8 * i := by
    change i * 8 = 8 * i
    exact Nat.mul_comm i 8
  rw [hmul]
  exact LeanQbe.T.store_array64 v hi hm

/-! ## 9. Fuel-Indexed Recursive Metatheory (`Expr.WpAt`, `mapFn`, `Module.WpRec`) -/

section MapFnLemmas
variable {V : HareTy → Type} {L : HareTy → Type}
  {F₁ F₂ : List HareTy → HareTy → Type}

mutual
  theorem Expr.mapFn_id : {retTy t : HareTy} → (e : Expr V L F₁ retTy t) →
      e.mapFn (fun _ _ f => f) = e
    | _, _, .var _ => rfl
    | _, _, .const _ => rfl
    | _, _, .unop _ e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .binop _ e₁ e₂ => by simp [Expr.mapFn, Expr.mapFn_id e₁, Expr.mapFn_id e₂]
    | _, _, .cast _ e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .isType _ e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .isNull e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .mkTuple es => by simp [Expr.mapFn, ExprList.mapFn_id es]
    | _, _, .projTuple _ e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .mkStruct _ _ es => by simp [Expr.mapFn, ExprFields.mapFn_id es]
    | _, _, .projStruct _ e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .mkSlice d l c => by
        simp [Expr.mapFn, Expr.mapFn_id d, Expr.mapFn_id l, Expr.mapFn_id c]
    | _, _, .sliceLen e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .sliceCap e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .sliceData e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .deref p => by simp [Expr.mapFn, Expr.mapFn_id p]
    | _, _, .store p v => by simp [Expr.mapFn, Expr.mapFn_id p, Expr.mapFn_id v]
    | _, _, .sliceIndex s i => by simp [Expr.mapFn, Expr.mapFn_id s, Expr.mapFn_id i]
    | _, _, .sliceStore s i v => by
        simp [Expr.mapFn, Expr.mapFn_id s, Expr.mapFn_id i, Expr.mapFn_id v]
    | _, _, .subslice s l h => by
        simp [Expr.mapFn, Expr.mapFn_id s, Expr.mapFn_id l, Expr.mapFn_id h]
    | _, _, .let_ e k => by
        dsimp only [Expr.mapFn]
        rw [Expr.mapFn_id e]
        congr 1; funext x; exact Expr.mapFn_id (k x)
    | _, _, .if_ c t e => by simp [Expr.mapFn, Expr.mapFn_id c, Expr.mapFn_id t, Expr.mapFn_id e]
    | _, _, .switch_ s cs => by simp [Expr.mapFn, Expr.mapFn_id s, SwitchCases.mapFn_id cs]
    | _, _, .match_ s as => by simp [Expr.mapFn, Expr.mapFn_id s, MatchArms.mapFn_id as]
    | _, _, .matchNull s n p => by
        dsimp only [Expr.mapFn]
        rw [Expr.mapFn_id s, Expr.mapFn_id n]
        congr 1; funext x; exact Expr.mapFn_id (p x)
    | _, _, .block b => by
        dsimp only [Expr.mapFn]
        congr 1; funext l; exact Expr.mapFn_id (b l)
    | _, _, .loop i b => by
        dsimp only [Expr.mapFn]
        rw [Expr.mapFn_id i]
        congr 1; funext c k s; exact Expr.mapFn_id (b c k s)
    | _, _, .jump _ e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .ret e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .abort _ => rfl
    | _, _, .absurd e => by simp [Expr.mapFn, Expr.mapFn_id e]
    | _, _, .defer_ c b => by simp [Expr.mapFn, Expr.mapFn_id c, Expr.mapFn_id b]
    | _, _, .call _ es => by simp [Expr.mapFn, ExprList.mapFn_id es]

  theorem ExprList.mapFn_id : {retTy : HareTy} → {ts : List HareTy} →
      (es : ExprList V L F₁ retTy ts) → es.mapFn (fun _ _ f => f) = es
    | _, _, .nil => rfl
    | _, _, .cons h t => by simp [ExprList.mapFn, Expr.mapFn_id h, ExprList.mapFn_id t]

  theorem ExprFields.mapFn_id : {retTy : HareTy} → {fs : StructFields} →
      (es : ExprFields V L F₁ retTy fs) → es.mapFn (fun _ _ f => f) = es
    | _, _, .nil => rfl
    | _, _, .cons h t => by simp [ExprFields.mapFn, Expr.mapFn_id h, ExprFields.mapFn_id t]

  theorem MatchArms.mapFn_id : {retTy resTy : HareTy} → {ts : List HareTy} →
      (as : MatchArms V L F₁ retTy resTy ts) → as.mapFn (fun _ _ f => f) = as
    | _, _, _, .nil => rfl
    | _, _, _, .cons a r => by
        dsimp only [MatchArms.mapFn]
        rw [MatchArms.mapFn_id r]
        congr 1; funext x; exact Expr.mapFn_id (a x)

  theorem SwitchCases.mapFn_id : {retTy scrutTy resTy : HareTy} →
      (cs : SwitchCases V L F₁ retTy scrutTy resTy) → cs.mapFn (fun _ _ f => f) = cs
    | _, _, _, .default b => by simp [SwitchCases.mapFn, Expr.mapFn_id b]
    | _, _, _, .case pat b r => by
        simp [SwitchCases.mapFn, Expr.mapFn_id b, SwitchCases.mapFn_id r]
end

/-- Transfer `Expr.Sim` across `Expr.mapFn φ` on the right operand. -/
theorem Expr.Sim.mapFn_right {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ F₂' : List HareTy → HareTy → Type}
    {RV : ∀ t, V₁ t → V₂ t → Prop} {RL : ∀ t, L₁ t → L₂ t → Prop}
    {RF : ∀ as r, F₁ as r → F₂ as r → Prop}
    {RF' : ∀ as r, F₁ as r → F₂' as r → Prop}
    (φ : ∀ as r, F₂ as r → F₂' as r)
    (hφ : ∀ as r f₁ f₂, RF as r f₁ f₂ → RF' as r f₁ (φ as r f₂))
    {retTy t : HareTy} {e₁ : Expr V₁ L₁ F₁ retTy t} {e₂ : Expr V₂ L₂ F₂ retTy t}
    (h : Expr.Sim RV RL RF e₁ e₂) :
    Expr.Sim RV RL RF' e₁ (e₂.mapFn φ) :=
  Expr.mapFn_id e₁ ▸ h.mapFn_both (fun _ _ f => f) φ hφ

/-! ### Derived-Combinator `mapFn` Rewrite Laws -/

variable (φ : ∀ as r, F₁ as r → F₂ as r)

theorem Expr.mapFn_seq {retTy t : HareTy} (e₁ : Expr V L F₁ retTy .void)
    (e₂ : Expr V L F₁ retTy t) :
    (Expr.seq e₁ e₂).mapFn φ = Expr.seq (e₁.mapFn φ) (e₂.mapFn φ) := rfl

theorem Expr.mapFn_and {retTy : HareTy} (e₁ e₂ : Expr V L F₁ retTy .bool) :
    (Expr.and_ e₁ e₂).mapFn φ = Expr.and_ (e₁.mapFn φ) (e₂.mapFn φ) := rfl

theorem Expr.mapFn_or {retTy : HareTy} (e₁ e₂ : Expr V L F₁ retTy .bool) :
    (Expr.or_ e₁ e₂).mapFn φ = Expr.or_ (e₁.mapFn φ) (e₂.mapFn φ) := rfl

theorem Expr.mapFn_assert {retTy : HareTy} (c : Expr V L F₁ retTy .bool) :
    (Expr.assert_ c).mapFn φ = Expr.assert_ (c.mapFn φ) := rfl

theorem Expr.mapFn_mkTagged {retTy t : HareTy} {ts : List HareTy} (m : Member t ts)
    (e : Expr V L F₁ retTy t) :
    (Expr.mkTagged m e).mapFn φ = Expr.mkTagged m (e.mapFn φ) := rfl

theorem Expr.mapFn_injectUnwrap {retTy t : HareTy} (x : V t) :
    ∀ {okTs : List HareTy} (m : Member t okTs),
      (Expr.injectUnwrap (L := L) (F := F₁) (retTy := retTy) m x).mapFn φ =
        Expr.injectUnwrap m x
  | [_], .here => rfl
  | [_], .there m => nomatch m
  | _ :: _ :: _, _ => rfl

theorem Expr.mapFn_errInjectExpr {t retTy : HareTy} :
    ∀ (inj : ErrInject t retTy) (e : Expr V L F₁ retTy t),
      (Expr.errInjectExpr inj e).mapFn φ = Expr.errInjectExpr inj (e.mapFn φ)
  | .refl, _ => rfl
  | .union _, _ => rfl

theorem Expr.mapFn_tryPropArms {retTy : HareTy} {fullOkTs : List HareTy} :
    ∀ {ts okTs : List HareTy}
      (lift : ∀ {u}, Member u okTs → Member u fullOkTs)
      (part : ErrPartition ts okTs retTy),
      (Expr.tryPropArms (V := V) (L := L) (F := F₁) lift part).mapFn φ =
        Expr.tryPropArms lift part
  | _, _, _, .nil => rfl
  | _, _, lift, .ok _ rest => by
      dsimp only [Expr.tryPropArms, MatchArms.mapFn]
      rw [Expr.mapFn_tryPropArms (fun m => lift (.there m)) rest]
      congr 1; funext x; exact Expr.mapFn_injectUnwrap φ x (lift .here)
  | _, _, lift, .err _ inj rest => by
      dsimp only [Expr.tryPropArms, MatchArms.mapFn]
      rw [Expr.mapFn_tryPropArms lift rest]
      congr 1; funext x
      exact congrArg Expr.ret (Expr.mapFn_errInjectExpr φ inj (.var x))

theorem Expr.mapFn_tryProp {retTy : HareTy} {ts okTs : List HareTy}
    (part : ErrPartition ts okTs retTy) (e : Expr V L F₁ retTy (.tagged ts)) :
    (Expr.tryProp part e).mapFn φ = Expr.tryProp part (e.mapFn φ) :=
  congrArg (Expr.match_ (e.mapFn φ)) (Expr.mapFn_tryPropArms φ id part)

theorem Expr.mapFn_tryAssertArms {retTy : HareTy} {fullOkTs : List HareTy} :
    ∀ {ts okTs : List HareTy}
      (lift : ∀ {u}, Member u okTs → Member u fullOkTs)
      (part : AssertPartition ts okTs),
      (Expr.tryAssertArms (V := V) (L := L) (F := F₁) (retTy := retTy) lift part).mapFn φ =
        Expr.tryAssertArms lift part
  | _, _, _, .nil => rfl
  | _, _, lift, .ok _ rest => by
      dsimp only [Expr.tryAssertArms, MatchArms.mapFn]
      rw [Expr.mapFn_tryAssertArms (fun m => lift (.there m)) rest]
      congr 1; funext x; exact Expr.mapFn_injectUnwrap φ x (lift .here)
  | _, _, lift, .err _ rest => by
      dsimp only [Expr.tryAssertArms, MatchArms.mapFn]
      rw [Expr.mapFn_tryAssertArms lift rest]
      rfl

theorem Expr.mapFn_tryAssert {retTy : HareTy} {ts okTs : List HareTy}
    (part : AssertPartition ts okTs) (e : Expr V L F₁ retTy (.tagged ts)) :
    (Expr.tryAssert part e).mapFn φ = Expr.tryAssert part (e.mapFn φ) :=
  congrArg (Expr.match_ (e.mapFn φ)) (Expr.mapFn_tryAssertArms φ id part)

theorem Expr.mapFn_forWhile {retTy st resTy : HareTy}
    (init : Expr V L F₁ retTy st)
    (cond : V st → Expr V L F₁ retTy .bool)
    (body : L st → L resTy → V st → Expr V L F₁ retTy st)
    (elseExpr : V st → Expr V L F₁ retTy resTy) :
    (Expr.forWhile init cond body elseExpr).mapFn φ =
      Expr.forWhile (init.mapFn φ) (fun s => (cond s).mapFn φ)
        (fun lc lb s => (body lc lb s).mapFn φ) (fun s => (elseExpr s).mapFn φ) := rfl

theorem Expr.mapFn_forIter {retTy st elemTy resTy : HareTy}
    (init : Expr V L F₁ retTy st)
    (iter : V st → Expr V L F₁ retTy (.tagged [elemTy, .done]))
    (body : L st → L resTy → V st → V elemTy → Expr V L F₁ retTy st)
    (elseExpr : V st → Expr V L F₁ retTy resTy) :
    (Expr.forIter init iter body elseExpr).mapFn φ =
      Expr.forIter (init.mapFn φ) (fun s => (iter s).mapFn φ)
        (fun lc lb s x => (body lc lb s x).mapFn φ) (fun s => (elseExpr s).mapFn φ) := rfl

theorem Expr.mapFn_forSlice {retTy elemTy accTy resTy : HareTy}
    (sliceExpr : Expr V L F₁ retTy (.slice elemTy))
    (accInit : Expr V L F₁ retTy accTy)
    (body : L (.tuple [.size, accTy]) → L resTy → V .size → V elemTy → V accTy →
      Expr V L F₁ retTy accTy)
    (elseExpr : V accTy → Expr V L F₁ retTy resTy) :
    (Expr.forSlice sliceExpr accInit body elseExpr).mapFn φ =
      Expr.forSlice (sliceExpr.mapFn φ) (accInit.mapFn φ)
        (fun lc lb i e a => (body lc lb i e a).mapFn φ) (fun a => (elseExpr a).mapFn φ) := rfl

end MapFnLemmas

/-! ### `RecFnSpec.below` & `Expr.WpAt` Monotonicity / Framing -/

theorem RecFnSpec.below_mono {as : List HareTy} {r : HareTy} {S₁ S₂ : RecFnSpec as r}
    (hS : RecFnMono as r S₁ S₂) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    FnMono as r (S₁.below k₁) (S₂.below k₂) :=
  fun args m Q A ⟨k', hlt, hs⟩ => ⟨k', Nat.lt_of_lt_of_le hlt hk, hS k' args m Q A hs⟩

theorem RecFnSpec.below_mono_fuel {as : List HareTy} {r : HareTy} (S : RecFnSpec as r)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    FnMono as r (S.below k₁) (S.below k₂) :=
  RecFnSpec.below_mono (fun _ _ _ _ _ h => h) hk

theorem RecFnSpec.below_frame {F : Mem 64 → Prop} {as : List HareTy} {r : HareTy}
    {S₁ S₂ : RecFnSpec as r} (hS : RecFnFrame F as r S₁ S₂) (k : Nat) :
    FnFrame F as r (S₁.below k) (S₂.below k) :=
  fun args m M Q A ⟨k', hlt, hs⟩ hm => ⟨k', hlt, hS k' args m M Q A hs hm⟩

/-- Relational monotonicity of `Expr.WpAt` in fuel, postconditions, defers, and contracts. -/
theorem Expr.Sim.wpAt_mono {retTy t : HareTy}
    {e₁ e₂ : Expr Val Label RecFnSpec retTy t}
    (hsim : Expr.Sim ValEq LabelMono RecFnMono e₁ e₂)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    (hds : DeferRel DeferMono ds₁ ds₂)
    (hQ : ∀ v m, Q₁ v m → Q₂ v m)
    (hR : ∀ rv m, R₁ rv m → R₂ rv m)
    (hA : ∀ a m, A₁ a m → A₂ a m)
    {m : Mem 64} (hw : Expr.WpAt k₁ ds₁ Q₁ R₁ A₁ e₁ m) :
    Expr.WpAt k₂ ds₂ Q₂ R₂ A₂ e₂ m :=
  (hsim.mapFn_both (fun _ _ (S : RecFnSpec _ _) => S.below k₁)
    (fun _ _ (S : RecFnSpec _ _) => S.below k₂)
    (fun _ _ _ _ h => RecFnSpec.below_mono h hk)).wp_mono hds hQ hR hA hw

/-- Closed-expression monotonicity for `Expr.WpAt` (`ds = []`). -/
theorem Expr.WpAt.mono {retTy t : HareTy} {e : Expr Val Label RecFnSpec retTy t}
    (hsim : Expr.Sim ValEq LabelMono RecFnMono e e)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    (hQ : ∀ v m, Q₁ v m → Q₂ v m)
    (hR : ∀ rv m, R₁ rv m → R₂ rv m)
    (hA : ∀ a m, A₁ a m → A₂ a m)
    {m : Mem 64} (hw : Expr.WpAt k₁ [] Q₁ R₁ A₁ e m) :
    Expr.WpAt k₂ [] Q₂ R₂ A₂ e m :=
  hsim.wpAt_mono hk .nil hQ hR hA hw

/-- Fuel monotonicity for `Expr.WpAt`: increasing fuel `k₁ ≤ k₂` preserves `Expr.WpAt`. -/
theorem Expr.WpAt.mono_fuel {retTy t : HareTy} {e : Expr Val Label RecFnSpec retTy t}
    (hsim : Expr.Sim ValEq LabelMono RecFnMono e e)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {ds : List DeferWp} (hds : DeferRel DeferMono ds ds)
    {Q : Post t} {R : Post retTy} {A : AbortPost} {m : Mem 64}
    (hw : Expr.WpAt k₁ ds Q R A e m) :
    Expr.WpAt k₂ ds Q R A e m :=
  hsim.wpAt_mono hk hds (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) hw

/-- Relational separation-logic frame rule for `Expr.WpAt`. -/
theorem Expr.Sim.wpAt_frame {F : Mem 64 → Prop} {retTy t : HareTy}
    {e₁ e₂ : Expr Val Label RecFnSpec retTy t}
    (hsim : Expr.Sim ValEq (LabelFrame F) (RecFnFrame F) e₁ e₂) (k : Nat)
    {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    (hds : DeferRel (DeferFrame F) ds₁ ds₂)
    (hQ : ∀ v m M, Q₁ v m → (Eq m ⋆ F) M → Q₂ v M)
    (hR : ∀ rv m M, R₁ rv m → (Eq m ⋆ F) M → R₂ rv M)
    (hA : ∀ a m M, A₁ a m → (Eq m ⋆ F) M → A₂ a M)
    {m M : Mem 64} (hw : Expr.WpAt k ds₁ Q₁ R₁ A₁ e₁ m) (hm : (Eq m ⋆ F) M) :
    Expr.WpAt k ds₂ Q₂ R₂ A₂ e₂ M :=
  (hsim.mapFn_both (fun _ _ (S : RecFnSpec _ _) => S.below k)
    (fun _ _ (S : RecFnSpec _ _) => S.below k)
    (fun _ _ _ _ h => RecFnSpec.below_frame h k)).wp_frame hds hQ hR hA hw hm

/-- Closed-expression separation-logic frame rule for `Expr.WpAt` (`ds = []`). -/
theorem Expr.WpAt.frame {F : Mem 64 → Prop} {retTy t : HareTy}
    {e : Expr Val Label RecFnSpec retTy t}
    (hsim : Expr.Sim ValEq (LabelFrame F) (RecFnFrame F) e e) (k : Nat)
    {Q : Post t} {R : Post retTy} {A : AbortPost} {m M : Mem 64}
    (hw : Expr.WpAt k [] Q R A e m) (hm : (Eq m ⋆ F) M) :
    Expr.WpAt k [] (fun v M' => (Q v ⋆ F) M') (fun rv M' => (R rv ⋆ F) M')
      (fun a M' => (A a ⋆ F) M') e M :=
  hsim.wpAt_frame k .nil
    (fun _ _ _ hq h => sep_of_eq hq h)
    (fun _ _ _ hr h => sep_of_eq hr h)
    (fun _ _ _ ha h => sep_of_eq ha h) hw hm

/-! ### `Module.WpRec` Intro Rules, Acyclic Embedding, & Divergence Check -/

/-- Reflexive export witness for `Module.Wp`. -/
theorem Module.Wp.export_refl {exports : List FnSig} (fns : FnTup FnSpec exports) :
    Module.Wp (.export_ fns) fns := by
  induction exports with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fun _ _ _ _ h => h) (ih fns.2)

/-- Reflexive export witness for `Module.WpRec`. -/
theorem Module.WpRec.export_refl {exports : List FnSig} (fns : FnTup RecFnSpec exports) :
    Module.WpRec (.export_ fns) fns := by
  induction exports with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fun _ _ _ _ _ h => h) (ih fns.2)

/-- Ergonomic introduction rule for a single self-recursive `Module.letRec`. -/
theorem Module.WpRec.letRec_intro {exports : List FnSig} {as : List HareTy} {r : HareTy}
    {name : String}
    {body : RecFnSpec as r → Tup Val as → Expr Val Label RecFnSpec r r}
    {rest : RecFnSpec as r → Module Val Label RecFnSpec exports}
    {specs : FnTup RecFnSpec exports} (S : RecFnSpec as r)
    (hbody : ∀ k args m Q A, S k args m Q A → Func.wpBodyAt k (body S) args m Q A)
    (hrest : Module.WpRec (rest S) specs) :
    Module.WpRec (Module.letRec name body rest) specs :=
  ⟨(S, ()), ⟨hbody, trivial⟩, hrest⟩

/-- Ergonomic introduction rule for a 2-function mutually recursive `Module.letRec2`. -/
theorem Module.WpRec.letRec2_intro {exports : List FnSig}
    {as₁ as₂ : List HareTy} {r₁ r₂ : HareTy} {name₁ name₂ : String}
    {body₁ : RecFnSpec as₁ r₁ → RecFnSpec as₂ r₂ → Tup Val as₁ → Expr Val Label RecFnSpec r₁ r₁}
    {body₂ : RecFnSpec as₁ r₁ → RecFnSpec as₂ r₂ → Tup Val as₂ → Expr Val Label RecFnSpec r₂ r₂}
    {rest : RecFnSpec as₁ r₁ → RecFnSpec as₂ r₂ → Module Val Label RecFnSpec exports}
    {specs : FnTup RecFnSpec exports} (S₁ : RecFnSpec as₁ r₁) (S₂ : RecFnSpec as₂ r₂)
    (hbody₁ : ∀ k args m Q A, S₁ k args m Q A → Func.wpBodyAt k (body₁ S₁ S₂) args m Q A)
    (hbody₂ : ∀ k args m Q A, S₂ k args m Q A → Func.wpBodyAt k (body₂ S₁ S₂) args m Q A)
    (hrest : Module.WpRec (rest S₁ S₂) specs) :
    Module.WpRec (Module.letRec2 name₁ name₂ body₁ body₂ rest) specs :=
  ⟨(S₁, S₂, ()), ⟨hbody₁, hbody₂, trivial⟩, hrest⟩

private theorem trel_liftAt_export {d : Nat} {Gf : FnCtx FnSpec RecFnSpec}
    (hat : ∀ p ∈ Gf, ∀ k, d ≤ k → FnMono p.1.1 p.1.2 p.2.1 (p.2.2 k)) :
    ∀ {exports : List FnSig} {specs fns₁ : FnTup FnSpec exports} {fns₂ : FnTup RecFnSpec exports},
      TRel (fun _ spec f => ∀ args m Q A, spec args m Q A → f args m Q A) specs fns₁ →
      TRel (fun sig f₁ f₂ => ⟨sig, f₁, f₂⟩ ∈ Gf) fns₁ fns₂ →
      TRel (fun _ spec f => ∀ k args m Q A, spec k args m Q A → f k args m Q A)
        (FnTup.liftAt d specs) fns₂
  | [], (), (), (), .nil, .nil => .nil
  | _ :: _, _, _, _, .cons h1 hr1, .cons h2 hr2 =>
      .cons (fun k args m Q A ⟨hd, hs⟩ => hat _ h2 k hd args m Q A (h1 args m Q A hs))
        (trel_liftAt_export hat hr1 hr2)

/-- Every well-formed acyclic `Module.Wp` derivation embeds into `Module.WpRec` gated by
module depth `d`. -/
theorem Module.Wp.toWpRec {exports : List FnSig} :
    ∀ {Gf : FnCtx FnSpec RecFnSpec}
      {m₁ : Module Val Label FnSpec exports}
      {m₂ : Module Val Label RecFnSpec exports},
      Module.Wf Gf m₁ m₂ →
      ∀ (d : Nat) {specs : FnTup FnSpec exports},
        (∀ p ∈ Gf, ∀ k, d ≤ k → FnMono p.1.1 p.1.2 p.2.1 (p.2.2.below k)) →
        (∀ p ∈ Gf, ∀ k, d ≤ k → FnMono p.1.1 p.1.2 p.2.1 (p.2.2 k)) →
        Module.Wp m₁ specs →
        ∃ d' : Nat, Module.WpRec m₂ (FnTup.liftAt d' specs)
  | Gf, _, _, .letFn (b₁ := b₁) (b₂ := b₂) _ hb hk, d, _, hbelow, hat, ⟨S, hS, hrest⟩ => by
      let Srec : RecFnSpec _ _ := fun k args m Q A => d ≤ k ∧ S args m Q A
      have hbody : ∀ k args m Q A, Srec k args m Q A → Func.wpBodyAt k b₂ args m Q A := by
        intro k args m Q A ⟨hd, hs⟩
        have hsim : Expr.Sim ValEq LabelMono (fun as r f₁ f₂ => FnMono as r f₁ (f₂.below k))
            (b₁ args) (b₂ args) :=
          (hb args args).toSim (trel_zip_all (trel_valEq_refl args))
            (fun _ hp => nomatch hp) (fun p hp => hbelow p hp k hd)
        have hsim' := hsim.mapFn_right (fun _ _ (f : RecFnSpec _ _) => f.below k)
          (fun _ _ _ _ h => h)
        exact hsim'.wp_mono .nil (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
          (hS args m Q A hs)
      have hbelow' : ∀ p ∈ (⟨(_, _), S, Srec⟩ :: Gf), ∀ k, d + 1 ≤ k →
          FnMono p.1.1 p.1.2 p.2.1 (p.2.2.below k) := by
        intro p hp k hk
        cases hp with
        | head => exact fun args m Q A hs => ⟨d, by omega, Nat.le_refl d, hs⟩
        | tail _ hp' => exact hbelow p hp' k (by omega)
      have hat' : ∀ p ∈ (⟨(_, _), S, Srec⟩ :: Gf), ∀ k, d + 1 ≤ k →
          FnMono p.1.1 p.1.2 p.2.1 (p.2.2 k) := by
        intro p hp k hk
        cases hp with
        | head => exact fun args m Q A hs => ⟨by omega, hs⟩
        | tail _ hp' => exact hat p hp' k (by omega)
      obtain ⟨d', hd'⟩ := Module.Wp.toWpRec (hk S Srec) (d + 1) hbelow' hat' hrest
      exact ⟨d', Srec, hbody, hd'⟩
  | _, _, _, .letMutRec _ _ _, _, _, _, _, hw => False.elim hw
  | _, _, _, .export_ hfs, d, _, _, hat, hw =>
      ⟨d, trel_liftAt_export hat hw hfs⟩

/-- Every well-formed acyclic `ClosedModule` satisfying `M.Wp specs` embeds into `M.WpRec`. -/
theorem ClosedModule.Wp.toWpRec {exports : List FnSig} {M : ClosedModule exports}
    {specs : FnTup FnSpec exports} (hwf : M.Wf) (hwp : M.Wp specs) :
    ∃ d : Nat, M.WpRec (FnTup.liftAt d specs) :=
  Module.Wp.toWpRec (hwf Val Val Label Label FnSpec RecFnSpec) 0
    (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) hwp

private theorem trel_fst {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {a : α} {as : List α} {xs : Tup f (a :: as)} {ys : Tup g (a :: as)} :
    TRel R xs ys → R a xs.1 ys.1
  | .cons h _ => h

/-- Total-correctness sanity check: an unguarded self-recursive loop `f() = f()` satisfies no
satisfiable `RecFnSpec` at any fuel `k`. -/
theorem Module.WpRec.not_diverge {r : HareTy} (name : String)
    {S : RecFnSpec [] r}
    (hwp : Module.WpRec
      (Module.letRec (V := Val) (L := Label) (F := RecFnSpec) (exports := [([], r)])
        name (fun f _ => .call f .nil) (fun f => .export_ (f, ()))) (S, ())) :
    ∀ k args m Q A, ¬ S k args m Q A := by
  dsimp only [Module.letRec, Module.WpRec] at hwp
  obtain ⟨⟨F, _⟩, ⟨hbody, _⟩, hexp⟩ := hwp
  have hF : ∀ k args m Q A, ¬ F k args m Q A := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro args m Q A hFk
        have hstep := hbody k args m Q A hFk
        dsimp only [Func.wpBodyAt, Expr.WpAt, Expr.mapFn, ExprList.mapFn, Expr.Wp, ExprList.Wp,
          unwindIfNever, RecFnSpec.below] at hstep
        cases r with
        | never =>
            dsimp only [unwind] at hstep
            obtain ⟨P, E, ⟨k', hlt, hFk'⟩, _, _⟩ := hstep
            exact ih k' hlt () m P E hFk'
        | _ =>
            obtain ⟨P, E, ⟨k', hlt, hFk'⟩, _, _⟩ := hstep
            exact ih k' hlt () m P E hFk'
  have hSF : ∀ k args m Q A, S k args m Q A → F k args m Q A :=
    @trel_fst FnSig (fun sig => RecFnSpec sig.1 sig.2) (fun sig => RecFnSpec sig.1 sig.2)
      (fun _ spec f => ∀ k args m Q A, spec k args m Q A → f k args m Q A)
      ([], r) [] (S, ()) (F, ()) hexp
  intro k args m Q A hSk
  exact hF k args m Q A (hSF k args m Q A hSk)

end

end LeanQbe.T.Frontend.Hare

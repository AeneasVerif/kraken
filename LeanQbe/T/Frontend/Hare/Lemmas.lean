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

Proves the core verification and compiler-correctness metatheorems (`<= std3`, `0` sorry):

1. **LP64 Partial Memory Framing (`loadHare_frame`, `storeOkHare_frame`, `storeMemHare_frame`):**
   Lifts `LeanQbe.T`'s `Mem 64` separation-logic framing across all Hare types.
2. **Unified Relational Monotonicity & Separation-Logic Frame Rule
   (`Expr.Sim.wp_mono`, `Expr.Wp.mono`, `Func.wp_mono`, `Expr.Sim.wp_frame`, `Expr.Wp.frame`,
   `Func.wp_frame`):**
   Derives both monotonicity and separation-logic framing from a single parametric relational
   `Expr.Wp` simulation theorem `wp_rel_all` over `RM : Mem 64 → Mem 64 → Prop`.
3. **Loop Rules (`Expr.Wp.loop_elim`, `Expr.Wp.loop_measure`, `Expr.Wp.not_diverge`):**
   Compiler-ready fixed-point elimination, strong-induction `Nat`-measure invariant rule, and
   total-correctness divergence sanity check.
4. **Derived Combinator WP Rules & Fuel-Indexed Recursive Metatheory (`wp_tryProp`,
   `wp_tryAssert`, `Expr.WpAt`, `Module.Wp.toWpRec`, `Module.WpRec.not_diverge`).**
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.Hare

open LeanQbe.T (Member Tup TRel cell cell64 array64 loadVal storeOk storeMem i32 i64)
open Std.ExtHashMap

@[expose] public section

/-! ## 1. Monotonicity & Frame Relations -/

/-- Exact value-equality relation on `Val` (used by `wp_mono` and `wp_frame`). -/
def ValEq : ∀ t : HareTy, Val t → Val t → Prop := fun _ x y => x = y

/-- Pointwise relation between two defer stacks of equal depth (alias of `ListRel`). -/
abbrev DeferRel (R : DeferWp → DeferWp → Prop) : List DeferWp → List DeferWp → Prop := ListRel R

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
def RecFnMono : ∀ (as : List HareTy) (r : HareTy), RecFnSpec as r → RecFnSpec as r → Prop :=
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
  | none :: _, h => nomatch h none (.head _)
  | some a :: _, h =>
      let ⟨bs, hbs⟩ := mapM_id_isSome (fun x hx => h x (.tail _ hx))
      ⟨a :: bs, by simp [hbs]⟩

private theorem storeOk_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂)
    {t : LeanQbe.T.Ty} {a : BitVec 64} (h : storeOk m₁ t a) : storeOk m₂ t a := by
  obtain ⟨i, hi⟩ := h
  rw [LeanQbe.T.mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, _⟩ := hi
  have hsome : ∀ x ∈ (List.range t.bytes).map (fun j => m₂.get? (a + BitVec.ofNat 64 j)),
      x.isSome = true := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.isSome_getElem?_iff_mem]
    exact hsub _ (LeanQbe.T.Mem.mem_of_loadBytes hbs (List.mem_range.mp hj))
  obtain ⟨bs', hbs'⟩ := mapM_id_isSome hsome
  refine ⟨Int.ofBytes bs', ?_⟩
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, hbs']
  rfl

public theorem storeMem_subset {m : Mem 64} {t : LeanQbe.T.Ty} {a : BitVec 64}
    {v : LeanQbe.T.Val t} : ∀ k, k ∈ m → k ∈ storeMem m t a v := by
  intro k hk
  simp only [storeMem, LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact Or.inl hk

mutual
  public theorem storeMemHare_subset : ∀ (t : HareTy) (m : Mem 64) (a : BitVec 64) (v : Val t)
      (k : BitVec 64), k ∈ m → k ∈ storeMemHare m t a v
    | .int _, _, _, _, _, hk | .bool, _, _, _, _, hk | .rune, _, _, _, _, hk
    | .null, _, _, _, _, hk | .ptr _, _, _, _, _, hk | .nullablePtr _, _, _, _, _, hk =>
        storeMem_subset _ hk
    | .void, _, _, _, _, hk | .done, _, _, _, _, hk => hk
    | .never, _, _, v, _, _ => nomatch v
    | .slice _, _, _, _, _, hk => storeMem_subset _ (storeMem_subset _ (storeMem_subset _ hk))
    | .err t, m, a, v, k, hk | .alias _ t, m, a, v, k, hk => storeMemHare_subset t m a v k hk
    | .tuple ts, m, a, v, k, hk => storeMemTuple_subset ts m a 0 v k hk
    | .struct _ packed fs, m, a, v, k, hk => storeMemStruct_subset packed fs m a 0 v k hk
    | .tagged ms, _, a, v, k, hk => storeMemTagged_subset ms _ a v k (storeMem_subset _ hk)

  private theorem storeMemTuple_subset : ∀ (ts : List HareTy) (m : Mem 64) (base : BitVec 64)
      (cursor : Nat) (v : ValTuple ts) (k : BitVec 64),
      k ∈ m → k ∈ storeMemTuple m base cursor ts v
    | [], _, _, _, (), _, hk => hk
    | t :: ts, m, base, cursor, (v, vs), k, hk =>
        let off := alignUp cursor t.align
        storeMemTuple_subset ts _ base (off + t.byteSize) vs k
          (storeMemHare_subset t m (base + BitVec.ofNat 64 off) v k hk)

  private theorem storeMemStruct_subset : ∀ (packed : Bool) (fs : StructFields) (m : Mem 64)
      (base : BitVec 64) (cursor : Nat) (v : ValStruct fs) (k : BitVec 64),
      k ∈ m → k ∈ storeMemStruct m packed base cursor fs v
    | _, [], _, _, _, (), _, hk => hk
    | packed, (_, t) :: fs, m, base, cursor, (v, vs), k, hk =>
        let off := if packed then cursor else alignUp cursor t.align
        storeMemStruct_subset packed fs _ base (off + t.byteSize) vs k
          (storeMemHare_subset t m (base + BitVec.ofNat 64 off) v k hk)

  private theorem storeMemTagged_subset : ∀ (ms : List HareTy) (m : Mem 64) (base : BitVec 64)
      (v : ValTagged ms) (k : BitVec 64), k ∈ m → k ∈ storeMemTagged m base ms v
    | [], _, _, v, _, _ => nomatch v
    | t :: _, m, base, .inl v, k, hk =>
        storeMemHare_subset t m (base + BitVec.ofNat 64 (alignUp 4 t.align)) v k hk
    | _ :: ms, m, base, .inr r, k, hk => storeMemTagged_subset ms m base r k hk
end

mutual
  public theorem storeOkHare_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂) :
      ∀ (t : HareTy) (a : BitVec 64) (v : Val t),
        storeOkHare m₁ t a v → storeOkHare m₂ t a v
    | .int _, _, _, h | .bool, _, _, h | .rune, _, _, h
    | .null, _, _, h | .ptr _, _, _, h | .nullablePtr _, _, _, h => storeOk_of_subset hsub h
    | .void, _, _, _ | .done, _, _, _ => trivial
    | .never, _, v, _ => nomatch v
    | .slice _, _, _, ⟨h1, h2, h3⟩ =>
        ⟨storeOk_of_subset hsub h1, storeOk_of_subset hsub h2, storeOk_of_subset hsub h3⟩
    | .err t, a, v, h | .alias _ t, a, v, h => storeOkHare_of_subset hsub t a v h
    | .tuple ts, a, v, h => storeOkTuple_of_subset hsub a 0 ts v h
    | .struct _ packed fs, a, v, h => storeOkStruct_of_subset hsub packed a 0 fs v h
    | .tagged ms, a, v, ⟨htag, hpay⟩ =>
        ⟨storeOk_of_subset hsub htag, storeOkTagged_of_subset hsub a ms v hpay⟩

  public theorem storeOkTuple_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂)
      (base : BitVec 64) : ∀ (cursor : Nat) (ts : List HareTy) (v : ValTuple ts),
        storeOkTuple m₁ base cursor ts v → storeOkTuple m₂ base cursor ts v
    | _, [], (), _ => trivial
    | _, t :: ts, (v, vs), ⟨h1, h2⟩ =>
        ⟨storeOkHare_of_subset hsub t _ v h1, storeOkTuple_of_subset hsub base _ ts vs h2⟩

  public theorem storeOkStruct_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂)
      (packed : Bool) (base : BitVec 64) : ∀ (cursor : Nat) (fs : StructFields) (v : ValStruct fs),
        storeOkStruct m₁ packed base cursor fs v → storeOkStruct m₂ packed base cursor fs v
    | _, [], (), _ => trivial
    | _, (_, t) :: fs, (v, vs), ⟨h1, h2⟩ =>
        ⟨storeOkHare_of_subset hsub t _ v h1,
          storeOkStruct_of_subset hsub packed base _ fs vs h2⟩

  private theorem storeOkTagged_of_subset {m₁ m₂ : Mem 64} (hsub : ∀ k, k ∈ m₁ → k ∈ m₂)
      (base : BitVec 64) : ∀ (ms : List HareTy) (v : ValTagged ms),
        storeOkTagged m₁ base ms v → storeOkTagged m₂ base ms v
    | [], v, _ => nomatch v
    | t :: _, .inl v, h => storeOkHare_of_subset hsub t _ v h
    | _ :: ms, .inr r, h => storeOkTagged_of_subset hsub base ms r h
end

mutual
  /-- Separation-logic framing for `loadHare`: extending memory with disjoint `F`
  preserves loads. -/
  public theorem loadHare_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M) :
      ∀ (t : HareTy) (a : BitVec 64) (v : Val t),
        loadHare m t a = some v → loadHare M t a = some v
    | .int _, _, _, h | .bool, _, _, h | .rune, _, _, h => LeanQbe.T.loadVal_frame hM h
    | .void, _, _, h | .done, _, _, h => h
    | .never, _, _, h => by cases h
    | .null, _, _, h | .ptr _, _, _, h => by
        dsimp only [loadHare] at h ⊢
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨bits, hl, hv⟩ := h
        exact ⟨bits, LeanQbe.T.loadVal_frame hM hl, hv⟩
    | .nullablePtr _, _, _, h => by
        dsimp only [loadHare] at h ⊢
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨bits, hl, hv⟩ := h
        exact ⟨bits, LeanQbe.T.loadVal_frame hM hl, hv⟩
    | .slice _, _, _, h => by
        dsimp only [loadHare] at h ⊢
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨d, hd, l, hl, c, hc, rfl⟩ := h
        exact ⟨d, LeanQbe.T.loadVal_frame hM hd, l, LeanQbe.T.loadVal_frame hM hl,
          c, LeanQbe.T.loadVal_frame hM hc, rfl⟩
    | .err t, a, v, h | .alias _ t, a, v, h => loadHare_frame hM t a v h
    | .tuple ts, a, v, h => loadTuple_frame hM a 0 ts v h
    | .struct _ packed fs, a, v, h => loadStruct_frame hM packed a 0 fs v h
    | .tagged ms, a, v, h => by
        dsimp only [loadHare] at h ⊢
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨tag, htag, hpay⟩ := h
        exact ⟨tag, LeanQbe.T.loadVal_frame hM htag, loadTagged_frame hM a tag ms v hpay⟩

  private theorem loadTuple_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M)
      (base : BitVec 64) : ∀ (cursor : Nat) (ts : List HareTy) (v : ValTuple ts),
        loadTuple m base cursor ts = some v → loadTuple M base cursor ts = some v
    | _, [], _, h => h
    | _, t :: ts, _, h => by
        dsimp only [loadTuple] at h ⊢
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨x, hx, xs, hxs, rfl⟩ := h
        exact ⟨x, loadHare_frame hM t _ x hx, xs, loadTuple_frame hM base _ ts xs hxs, rfl⟩

  private theorem loadStruct_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M)
      (packed : Bool) (base : BitVec 64) : ∀ (cursor : Nat) (fs : StructFields) (v : ValStruct fs),
        loadStruct m packed base cursor fs = some v → loadStruct M packed base cursor fs = some v
    | _, [], _, h => h
    | _, (_, t) :: fs, _, h => by
        dsimp only [loadStruct] at h ⊢
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨x, hx, xs, hxs, rfl⟩ := h
        exact ⟨x, loadHare_frame hM t _ x hx, xs,
          loadStruct_frame hM packed base _ fs xs hxs, rfl⟩

  private theorem loadTagged_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M)
      (base : BitVec 64) (tag : BitVec 32) : ∀ (ms : List HareTy) (v : ValTagged ms),
        loadTagged m base tag ms = some v → loadTagged M base tag ms = some v
    | [], _, h => by cases h
    | t :: ms, _, h => by
        dsimp only [loadTagged] at h ⊢
        cases heq : (t.typeId == tag)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
          obtain ⟨r, hr, hEq⟩ := h
          exact ⟨r, loadTagged_frame hM base tag ms r hr, hEq⟩
        · simp only [heq, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
          obtain ⟨x, hx, hEq⟩ := h
          exact ⟨x, loadHare_frame hM t _ x hx, hEq⟩
end

/-- Separation-logic framing for `storeOkHare`. -/
public theorem storeOkHare_frame {m M : Mem 64} {F : Mem 64 → Prop} (hM : (Eq m ⋆ F) M)
    {t : HareTy} {a : BitVec 64} {v : Val t} (h : storeOkHare m t a v) :
    storeOkHare M t a v := by
  rw [LeanQbe.T.sep_iff] at hM
  obtain ⟨m1, b, rfl, _, rfl, _⟩ := hM
  refine storeOkHare_of_subset (fun k hk => ?_) t a v h
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact Or.inl hk

mutual
  /-- Separation-logic framing for `storeMemHare`: storing into `m` preserves disjoint frame `F`. -/
  public theorem storeMemHare_frame {F : Mem 64 → Prop} :
      ∀ (t : HareTy) {m M : Mem 64} (_ : (Eq m ⋆ F) M) (a : BitVec 64) (v : Val t),
        storeOkHare m t a v → (Eq (storeMemHare m t a v) ⋆ F) (storeMemHare M t a v)
    | .int _, _, _, hM, _, v, hok | .bool, _, _, hM, _, v, hok | .rune, _, _, hM, _, v, hok =>
        LeanQbe.T.storeMem_frame hM hok v
    | .void, _, _, hM, _, _, _ | .done, _, _, hM, _, _, _ => hM
    | .never, _, _, _, _, v, _ => nomatch v
    | .null, _, _, hM, _, _, hok => LeanQbe.T.storeMem_frame hM hok 0#64
    | .ptr _, _, _, hM, _, p, hok => LeanQbe.T.storeMem_frame hM hok p.addr
    | .nullablePtr _, _, _, hM, _, p, hok => LeanQbe.T.storeMem_frame hM hok (nullablePtrAddr p)
    | .slice _, _, _, hM, _, s, ⟨h1, h2, h3⟩ =>
        let hm1 := LeanQbe.T.storeMem_frame hM h1 s.dataAddr
        let hm2 := LeanQbe.T.storeMem_frame hm1 (LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ h2) s.len
        LeanQbe.T.storeMem_frame hm2
          (LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ (LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ h3))
          s.cap
    | .err t, _, _, hM, a, v, hok | .alias _ t, _, _, hM, a, v, hok =>
        storeMemHare_frame t hM a v hok
    | .tuple ts, _, _, hM, a, v, hok => storeMemTuple_frame ts hM a 0 v hok
    | .struct _ packed fs, _, _, hM, a, v, hok => storeMemStruct_frame packed fs hM a 0 v hok
    | .tagged ms, _, _, hM, a, v, ⟨htag, hpay⟩ =>
        storeMemTagged_frame ms (LeanQbe.T.storeMem_frame hM htag (ValTagged.activeTypeId v)) a v
          (storeOkTagged_of_subset storeMem_subset a ms v hpay)

  private theorem storeMemTuple_frame {F : Mem 64 → Prop} :
      ∀ (ts : List HareTy) {m M : Mem 64} (_ : (Eq m ⋆ F) M)
        (base : BitVec 64) (cursor : Nat) (v : ValTuple ts),
        storeOkTuple m base cursor ts v →
        (Eq (storeMemTuple m base cursor ts v) ⋆ F) (storeMemTuple M base cursor ts v)
    | [], _, _, hM, _, _, (), _ => hM
    | t :: ts, m, _, hM, base, cursor, (v, vs), ⟨h1, h2⟩ =>
        let off := alignUp cursor t.align
        storeMemTuple_frame ts (storeMemHare_frame t hM (base + BitVec.ofNat 64 off) v h1)
          base (off + t.byteSize) vs
          (storeOkTuple_of_subset (storeMemHare_subset t m _ v) base _ ts vs h2)

  private theorem storeMemStruct_frame {F : Mem 64 → Prop} (packed : Bool) :
      ∀ (fs : StructFields) {m M : Mem 64} (_ : (Eq m ⋆ F) M)
        (base : BitVec 64) (cursor : Nat) (v : ValStruct fs),
        storeOkStruct m packed base cursor fs v →
        (Eq (storeMemStruct m packed base cursor fs v) ⋆ F)
          (storeMemStruct M packed base cursor fs v)
    | [], _, _, hM, _, _, (), _ => hM
    | (_, t) :: fs, m, _, hM, base, cursor, (v, vs), ⟨h1, h2⟩ =>
        let off := if packed then cursor else alignUp cursor t.align
        storeMemStruct_frame packed fs (storeMemHare_frame t hM (base + BitVec.ofNat 64 off) v h1)
          base (off + t.byteSize) vs
          (storeOkStruct_of_subset (storeMemHare_subset t m _ v) packed base _ fs vs h2)

  private theorem storeMemTagged_frame {F : Mem 64 → Prop} :
      ∀ (ms : List HareTy) {m M : Mem 64} (_ : (Eq m ⋆ F) M)
        (base : BitVec 64) (v : ValTagged ms),
        storeOkTagged m base ms v →
        (Eq (storeMemTagged m base ms v) ⋆ F) (storeMemTagged M base ms v)
    | [], _, _, _, _, v, _ => nomatch v
    | t :: _, _, _, hM, base, .inl v, hok =>
        storeMemHare_frame t hM (base + BitVec.ofNat 64 (alignUp 4 t.align)) v hok
    | _ :: ms, _, _, hM, base, .inr r, hok => storeMemTagged_frame ms hM base r hok
end

/-! ## 3. Unified Relational `Expr.Wp` Simulation (`wp_mono` & `wp_frame` from One Proof) -/

public theorem wp_matchNull_eq {retTy u t : HareTy} {ds : List DeferWp}
    {Q : Post t} {R : Post retTy} {A : AbortPost}
    (s : Expr Val Label FnSpec retTy (.nullablePtr u))
    (n : Expr Val Label FnSpec retTy t)
    (p : Val (.ptr u) → Expr Val Label FnSpec retTy t) (m : Mem 64) :
    Expr.Wp ds Q R A (.matchNull s n p) m =
      Expr.Wp ds (fun (x : Option NonNullPtr) m' =>
        match x with
        | none => Expr.Wp ds Q R A n m'
        | some nn => Expr.Wp ds Q R A (p nn) m') R A s m := by
  delta Expr.Wp; congr 4

section UnifiedWpRel
variable {RM : Mem 64 → Mem 64 → Prop}

private def DeferRelM (RM : Mem 64 → Mem 64 → Prop) (d₁ d₂ : DeferWp) : Prop :=
  ∀ (K₁ K₂ : Mem 64 → Prop),
    (∀ m M, K₁ m → RM m M → K₂ M) → ∀ m M, d₁ K₁ m → RM m M → d₂ K₂ M

private def LabelRelM (RM : Mem 64 → Mem 64 → Prop) (t : HareTy) (l₁ l₂ : Label t) : Prop :=
  l₁.1 = l₂.1 ∧ ∀ v m M, l₁.2 v m → RM m M → l₂.2 v M

private def FnRelM (RM : Mem 64 → Mem 64 → Prop) (as : List HareTy) (r : HareTy)
    (f₁ f₂ : FnSpec as r) : Prop :=
  ∀ args m M P E, f₁ args m P E → RM m M →
    ∃ P' E', f₂ args M P' E' ∧
      (∀ v M'', P' v M'' → ∃ m'', P v m'' ∧ RM m'' M'') ∧
      (∀ a M'', E' a M'' → ∃ m'', E a m'' ∧ RM m'' M'')

private theorem unwind_relM {ds₁ ds₂ : List DeferWp}
    (hds : ListRel (DeferRelM RM) ds₁ ds₂) :
    ∀ {n : Nat} {K₁ K₂ : Mem 64 → Prop},
      (∀ m M, K₁ m → RM m M → K₂ M) →
      ∀ {m M : Mem 64}, unwind n ds₁ K₁ m → RM m M → unwind n ds₂ K₂ M := by
  induction hds with
  | nil => intro n _ _ hK _ _ hw hm; cases n <;> exact hK _ _ hw hm
  | cons hd _ ih =>
      intro n _ _ hK _ _ hw hm
      cases n with
      | zero => exact hK _ _ hw hm
      | succ _ => exact hd _ _ (fun _ _ hw' hm' => ih hK hw' hm') _ _ hw hm

private theorem unwindIfNever_relM (r : HareTy) {ds₁ ds₂ : List DeferWp}
    (hds : ListRel (DeferRelM RM) ds₁ ds₂)
    {K₁ K₂ : Mem 64 → Prop} (hK : ∀ m M, K₁ m → RM m M → K₂ M)
    {m M : Mem 64} (hw : unwindIfNever r ds₁ K₁ m) (hm : RM m M) :
    unwindIfNever r ds₂ K₂ M := by
  cases r with
  | never =>
      dsimp only [unwindIfNever] at hw ⊢
      rw [← hds.length_eq]
      exact unwind_relM hds hK hw hm
  | _ => exact hK m M hw hm

private abbrev ExprWpRelProp (RM : Mem 64 → Mem 64 → Prop) {retTy t : HareTy}
    (e₁ e₂ : Expr Val Label FnSpec retTy t) : Prop :=
  ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    {m M : Mem 64},
    ListRel (DeferRelM RM) ds₁ ds₂ →
    (∀ v m M, Q₁ v m → RM m M → Q₂ v M) →
    (∀ rv m M, R₁ rv m → RM m M → R₂ rv M) →
    (∀ a m M, A₁ a m → RM m M → A₂ a M) →
    Expr.Wp ds₁ Q₁ R₁ A₁ e₁ m → RM m M → Expr.Wp ds₂ Q₂ R₂ A₂ e₂ M

private abbrev ExprListWpRelProp (RM : Mem 64 → Mem 64 → Prop) {retTy : HareTy} {ts : List HareTy}
    (es₁ es₂ : ExprList Val Label FnSpec retTy ts) : Prop :=
  ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Tup Val ts → Mem 64 → Prop}
    {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost} {m M : Mem 64},
    ListRel (DeferRelM RM) ds₁ ds₂ →
    (∀ vs m M, Q₁ vs m → RM m M → Q₂ vs M) →
    (∀ rv m M, R₁ rv m → RM m M → R₂ rv M) →
    (∀ a m M, A₁ a m → RM m M → A₂ a M) →
    ExprList.Wp ds₁ Q₁ R₁ A₁ es₁ m → RM m M → ExprList.Wp ds₂ Q₂ R₂ A₂ es₂ M

private abbrev ExprFieldsWpRelProp (RM : Mem 64 → Mem 64 → Prop) {retTy : HareTy}
    {fs : StructFields} (es₁ es₂ : ExprFields Val Label FnSpec retTy fs) : Prop :=
  ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : ValStruct fs → Mem 64 → Prop}
    {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost} {m M : Mem 64},
    ListRel (DeferRelM RM) ds₁ ds₂ →
    (∀ vs m M, Q₁ vs m → RM m M → Q₂ vs M) →
    (∀ rv m M, R₁ rv m → RM m M → R₂ rv M) →
    (∀ a m M, A₁ a m → RM m M → A₂ a M) →
    ExprFields.Wp ds₁ Q₁ R₁ A₁ es₁ m → RM m M → ExprFields.Wp ds₂ Q₂ R₂ A₂ es₂ M

private abbrev MatchArmsWpRelProp (RM : Mem 64 → Mem 64 → Prop) {retTy resTy : HareTy}
    {ts : List HareTy} (as₁ as₂ : MatchArms Val Label FnSpec retTy resTy ts) : Prop :=
  ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post resTy} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    {v : ValTagged ts} {m M : Mem 64},
    ListRel (DeferRelM RM) ds₁ ds₂ →
    (∀ v m M, Q₁ v m → RM m M → Q₂ v M) →
    (∀ rv m M, R₁ rv m → RM m M → R₂ rv M) →
    (∀ a m M, A₁ a m → RM m M → A₂ a M) →
    MatchArms.Wp ds₁ Q₁ R₁ A₁ v as₁ m → RM m M → MatchArms.Wp ds₂ Q₂ R₂ A₂ v as₂ M

private abbrev SwitchCasesWpRelProp (RM : Mem 64 → Mem 64 → Prop) {retTy scrutTy t : HareTy}
    (cs₁ cs₂ : SwitchCases Val Label FnSpec retTy scrutTy t) : Prop :=
  ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    {v : Val scrutTy} {m M : Mem 64},
    ListRel (DeferRelM RM) ds₁ ds₂ →
    (∀ v m M, Q₁ v m → RM m M → Q₂ v M) →
    (∀ rv m M, R₁ rv m → RM m M → R₂ rv M) →
    (∀ a m M, A₁ a m → RM m M → A₂ a M) →
    SwitchCases.Wp ds₁ Q₁ R₁ A₁ v cs₁ m → RM m M → SwitchCases.Wp ds₂ Q₂ R₂ A₂ v cs₂ M

private theorem wp_rel_all
    {RL : ∀ t, Label t → Label t → Prop}
    {RF : ∀ as r, FnSpec as r → FnSpec as r → Prop}
    (hload : ∀ {m M : Mem 64} {t : HareTy} {a : BitVec 64} {v : Val t},
      RM m M → loadHare m t a = some v → loadHare M t a = some v)
    (hstore : ∀ {m M : Mem 64} {t : HareTy} {a : BitVec 64} {v : Val t},
      RM m M → storeOkHare m t a v →
      storeOkHare M t a v ∧ RM (storeMemHare m t a v) (storeMemHare M t a v))
    (hRL_to : ∀ {t l₁ l₂}, RL t l₁ l₂ → LabelRelM RM t l₁ l₂)
    (hRL_of : ∀ {t l₁ l₂}, LabelRelM RM t l₁ l₂ → RL t l₁ l₂)
    (hRF_to : ∀ {as r f₁ f₂}, RF as r f₁ f₂ → FnRelM RM as r f₁ f₂)
    {retTy t : HareTy} {e₁ e₂ : Expr Val Label FnSpec retTy t}
    (hsim : Expr.Sim ValEq RL RF e₁ e₂) :
    ExprWpRelProp RM e₁ e₂ :=
  (sim_rec_bundle (RV := ValEq) (RL := RL) (RF := RF)
    (m1 := @ExprWpRelProp RM) (m2 := @ExprListWpRelProp RM) (m3 := @ExprFieldsWpRelProp RM)
    (m4 := @MatchArmsWpRelProp RM) (m5 := @SwitchCasesWpRelProp RM)
    (fun h => fun _ hQ _ _ hw hm => h ▸ hQ _ _ _ hw hm)
    (fun _ => fun _ hQ _ _ hw hm => hQ _ _ _ hw hm)
    (fun _ ih => fun hds hQ hR hA hw hm =>
      ih hds (fun _ _ _ h hm' => UnOp.wp_mono (fun _ h' => hQ _ _ _ h' hm') h) hR hA hw hm)
    (fun _ ih₁ ih₂ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun _ _ _ h hm₁ =>
        ih₂ hds (fun _ _ _ h' hm₂ =>
          BinOp.wp_mono (fun _ hr => hQ _ _ _ hr hm₂) h') hR hA h hm₁) hR hA hw hm)
    (fun _ ih => fun hds hQ hR hA hw hm =>
      ih hds (fun _ _ _ h hm' =>
        CastOp.wp_mono (fun _ hr => hQ _ _ _ hr hm') (fun _ ha => hA _ _ _ ha hm') h) hR hA hw hm)
    (fun idx ih => fun hds hQ hR hA hw hm =>
      ih hds (fun x _ _ h hm' => hQ (ValTagged.isMember idx x) _ _ h hm') hR hA hw hm)
    (fun ih => fun hds hQ hR hA hw hm =>
      ih hds (fun (x : Option NonNullPtr) _ _ h hm' => hQ x.isNone _ _ h hm') hR hA hw hm)
    (fun ih => fun hds hQ hR hA hw hm =>
      ih hds (fun vs _ _ h hm' => hQ (ValTuple.ofTup vs) _ _ h hm') hR hA hw hm)
    (fun idx ih => fun hds hQ hR hA hw hm =>
      ih hds (fun x _ _ h hm' => hQ (ValTuple.get x idx) _ _ h hm') hR hA hw hm)
    (fun _ _ ih => fun hds hQ hR hA hw hm => ih hds hQ hR hA hw hm)
    (fun idx ih => fun hds hQ hR hA hw hm =>
      ih hds (fun x _ _ h hm' => hQ (ValStruct.get x idx) _ _ h hm') hR hA hw hm)
    (fun ih₁ ih₂ ih₃ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun d _ _ h1 hm₁ =>
        ih₂ hds (fun l _ _ h2 hm₂ =>
          ih₃ hds (fun c _ _ h3 hm₃ => hQ ⟨d, l, c⟩ _ _ h3 hm₃) hR hA h2 hm₂)
          hR hA h1 hm₁) hR hA hw hm)
    (fun ih => fun hds hQ hR hA hw hm =>
      ih hds (fun (s : SliceVal) _ _ h hm' => hQ s.len _ _ h hm') hR hA hw hm)
    (fun ih => fun hds hQ hR hA hw hm =>
      ih hds (fun (s : SliceVal) _ _ h hm' => hQ s.cap _ _ h hm') hR hA hw hm)
    (fun ih => fun hds hQ hR hA hw hm =>
      ih hds (fun (s : SliceVal) _ _ h hm' => hQ s.data _ _ h hm') hR hA hw hm)
    (fun ih => fun hds hQ hR hA hw hm =>
      ih hds (fun _ m' M' ⟨v, hv, hq⟩ hm' => ⟨v, hload hm' hv, hQ v m' M' hq hm'⟩) hR hA hw hm)
    (fun ih₁ ih₂ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun _ _ _ h1 hm₁ =>
        ih₂ hds (fun _ _ _ ⟨hok, hq⟩ hm₂ =>
          let ⟨hok', hm₃⟩ := hstore hm₂ hok
          ⟨hok', hQ () _ _ hq hm₃⟩) hR hA h1 hm₁) hR hA hw hm)
    (fun ih₁ ih₂ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun (s : SliceVal) _ _ h1 hm₁ =>
        ih₂ hds (fun (idx : BitVec 64) m₂ M₂ h2 hm₂ => by
          by_cases hlt : idx.toNat < s.len.toNat
          · rw [ite_eq_left hlt] at h2 ⊢
            obtain ⟨p, v, hp, hl, hq⟩ := h2
            exact ⟨p, v, hp, hload hm₂ hl, hQ v m₂ M₂ hq hm₂⟩
          · rw [ite_eq_right hlt] at h2 ⊢
            exact hA .indexOob m₂ M₂ h2 hm₂) hR hA h1 hm₁) hR hA hw hm)
    (fun ih₁ ih₂ ih₃ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun (s : SliceVal) _ _ h1 hm₁ =>
        ih₂ hds (fun (idx : BitVec 64) m₂ M₂ h2 hm₂ => by
          by_cases hlt : idx.toNat < s.len.toNat
          · rw [ite_eq_left hlt] at h2 ⊢
            exact ih₃ hds (fun _ _ _ ⟨p, hp, hok, hq⟩ hm₃ =>
              let ⟨hok', hm₄⟩ := hstore hm₃ hok
              ⟨p, hp, hok', hQ () _ _ hq hm₄⟩) hR hA h2 hm₂
          · rw [ite_eq_right hlt] at h2 ⊢
            exact hA .indexOob m₂ M₂ h2 hm₂) hR hA h1 hm₁) hR hA hw hm)
    (fun ih₁ ih₂ ih₃ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun (s : SliceVal) _ _ h1 hm₁ =>
        ih₂ hds (fun (lo : BitVec 64) _ _ h2 hm₂ =>
          ih₃ hds (fun (hi : BitVec 64) m₃ M₃ h3 hm₃ => by
            by_cases hbd : lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat
            · rw [ite_eq_left hbd] at h3 ⊢
              cases hdata : s.data with
              | none => rw [hdata] at h3; exact ⟨h3.1, h3.2.1, hQ _ m₃ M₃ h3.2.2 hm₃⟩
              | some _ => rw [hdata] at h3; exact hQ _ m₃ M₃ h3 hm₃
            · rw [ite_eq_right hbd] at h3 ⊢
              exact hA .sliceOob m₃ M₃ h3 hm₃) hR hA h2 hm₂) hR hA h1 hm₁) hR hA hw hm)
    (fun ih₁ ih₂ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun x _ _ hx hm' => ih₂ x x rfl hds hQ hR hA hx hm') hR hA hw hm)
    (fun ih₁ ih₂ ih₃ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun _ _ _ ⟨h1, h2⟩ hm' =>
        ⟨fun hb => ih₂ hds hQ hR hA (h1 hb) hm',
         fun hb => ih₃ hds hQ hR hA (h2 hb) hm'⟩) hR hA hw hm)
    (fun ih₁ ih₂ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun v _ _ hv hm' => ih₂ hds hQ hR hA (v := v) hv hm') hR hA hw hm)
    (fun ih₁ ih₂ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun v _ _ hv hm' => ih₂ hds hQ hR hA (v := v) hv hm') hR hA hw hm)
    (fun ih₁ ih₂ ih₃ => fun hds hQ hR hA hw hm => by
      rw [wp_matchNull_eq] at hw ⊢
      refine ih₁ hds (fun p _ _ hv hm' => ?_) hR hA hw hm
      cases p with
      | none => exact ih₂ hds hQ hR hA hv hm'
      | some nn => exact ih₃ nn nn rfl hds hQ hR hA hv hm')
    (fun ih => fun {ds₁ ds₂ Q₁ Q₂ _ _ _ _ _ _} hds hQ hR hA hw hm =>
      ih (ds₁.length, Q₁) (ds₂.length, Q₂) (hRL_of ⟨hds.length_eq, hQ⟩) hds hQ hR hA hw hm)
    (fun {retTy st t} _ _ b₁ b₂ ih₁ ih₂ =>
      fun {ds₁ ds₂ Q₁ Q₂ R₁ R₂ A₁ A₂ _ _} hds hQ hR hA hw hm =>
        ih₁ hds
          (Q₁ := fun s0 m0 => ∀ (Inv : Post st),
            (∀ s m', Expr.Wp ds₁ Inv R₁ A₁ (b₁ (ds₁.length, Inv) (ds₁.length, Q₁) s) m' →
              Inv s m') → Inv s0 m0)
          (Q₂ := fun s0 M0 => ∀ (Inv : Post st),
            (∀ s M', Expr.Wp ds₂ Inv R₂ A₂ (b₂ (ds₂.length, Inv) (ds₂.length, Q₂) s) M' →
              Inv s M') → Inv s0 M0)
          (fun s0 _ M0 hinv hm0 Inv₂ hclosed =>
            let Inv₁ : Post st := fun s m' => ∀ M', RM m' M' → Inv₂ s M'
            hinv Inv₁ (fun s m' hbody M' hm' =>
              hclosed s M'
                (ih₂ (ds₁.length, Inv₁) (ds₂.length, Inv₂) (ds₁.length, Q₁) (ds₂.length, Q₂) s s
                    (hRL_of ⟨hds.length_eq, fun _ _ _ hi' hm'' => hi' _ hm''⟩)
                    (hRL_of ⟨hds.length_eq, hQ⟩) rfl
                  hds (fun _ _ _ hi' hm'' => hi' _ hm'') hR hA hbody hm'))
              M0 hm0) hR hA hw hm)
    (fun hl ih => fun hds _ hR hA hw hm =>
      let hl' := hRL_to hl
      ih hds (fun v _ _ hv hm' => by
        rw [← hds.length_eq, ← hl'.1]
        exact unwind_relM hds (fun _ _ hm₁ hm₂ => hl'.2 v _ _ hm₁ hm₂) hv hm') hR hA hw hm)
    (fun ih => fun hds _ hR hA hw hm =>
      ih hds (fun rv _ _ hv hm' => by
        rw [← hds.length_eq]
        exact unwind_relM hds (fun _ _ hm₁ hm₂ => hR rv _ _ hm₁ hm₂) hv hm') hR hA hw hm)
    (fun r => fun _ _ _ hA hw hm => hA r _ _ hw hm)
    (fun ih => fun hds _ hR hA hw hm => ih hds (fun v _ _ => nomatch v) hR hA hw hm)
    (fun {retTy t} c₁ c₂ _ _ ih₁ ih₂ =>
      fun {_ _ Q₁ Q₂ _ _ A₁ A₂ _ _} hds hQ hR hA hw hm =>
        let hdf : DeferRelM RM
            (fun K m' => Expr.Wp [] (fun _ m'' => K m'') neverPost A₁ c₁ m')
            (fun K M' => Expr.Wp [] (fun _ M'' => K M'') neverPost A₂ c₂ M') :=
          fun _ _ hK _ _ hw' hm' =>
            ih₁ .nil (fun _ _ _ h hm'' => hK _ _ h hm'') (fun v => nomatch v) hA hw' hm'
        ih₂ (.cons hdf hds)
          (fun v _ _ hd hm' => hdf (fun m'' => Q₁ v m'') (fun M'' => Q₂ v M'')
            (fun _ _ h hm'' => hQ v _ _ h hm'') _ _ hd hm')
          hR hA hw hm)
    (fun {retTy as r} _ _ _ _ hf ih => fun hds hQ hR hA hw hm =>
      let hf' := hRF_to hf
      ih hds (fun _ _ _ h hm' =>
        unwindIfNever_relM r hds (fun _ _ ⟨P, E, hcall, hP, hE⟩ hm₁ =>
          let ⟨P', E', hcall', hP', hE'⟩ := hf' _ _ _ P E hcall hm₁
          ⟨P', E', hcall',
            fun v M'' hp' =>
              let ⟨m'', hp, hrm⟩ := hP' v M'' hp'
              hQ v m'' M'' (hP v m'' hp) hrm,
            fun a M'' he' =>
              let ⟨m'', he, hrm⟩ := hE' a M'' he'
              hA a m'' M'' (hE a m'' he) hrm⟩) h hm') hR hA hw hm)
    (fun _ hQ _ _ hw hm => hQ () _ _ hw hm)
    (fun ih₁ ih₂ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun v _ _ h hm₁ =>
        ih₂ hds (fun vs _ _ h' hm₂ => hQ (v, vs) _ _ h' hm₂) hR hA h hm₁) hR hA hw hm)
    (fun _ hQ _ _ hw hm => hQ () _ _ hw hm)
    (fun ih₁ ih₂ => fun hds hQ hR hA hw hm =>
      ih₁ hds (fun v _ _ h hm₁ =>
        ih₂ hds (fun vs _ _ h' hm₂ => hQ (v, vs) _ _ h' hm₂) hR hA h hm₁) hR hA hw hm)
    (fun {_ _ _ _ _ _ _ _ _ v _ _} _ _ _ _ _ _ => nomatch v)
    (fun ih₁ ih₂ => fun {_ _ _ _ _ _ _ _ v _ _} hds hQ hR hA hw hm => by
      cases v with
      | inl x => exact ih₁ x x rfl hds hQ hR hA hw hm
      | inr _ => exact ih₂ hds hQ hR hA hw hm)
    (fun ih => fun hds hQ hR hA hw hm => ih hds hQ hR hA hw hm)
    (fun {retTy scrutTy t} _ _ _ _ pat ih₁ ih₂ =>
      fun {_ _ _ _ _ _ _ _ v _ _} hds hQ hR hA hw hm => by
        letI : DecidableEq (Val scrutTy) := Val.decEq scrutTy
        dsimp only [SwitchCases.Wp] at hw ⊢
        by_cases heq : v = pat
        · rw [ite_eq_left heq] at hw ⊢; exact ih₁ hds hQ hR hA hw hm
        · rw [ite_eq_right heq] at hw ⊢; exact ih₂ hds hQ hR hA hw hm)).1 hsim

end UnifiedWpRel

/-- Relational monotonicity of `Expr.Wp` over `Expr.Sim ValEq LabelMono FnMono`. -/
public theorem Expr.Sim.wp_mono {retTy t : HareTy}
    {e₁ e₂ : Expr Val Label FnSpec retTy t}
    (hsim : Expr.Sim ValEq LabelMono FnMono e₁ e₂) :
    ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
      DeferRel DeferMono ds₁ ds₂ →
      (∀ v m, Q₁ v m → Q₂ v m) →
      (∀ rv m, R₁ rv m → R₂ rv m) →
      (∀ a m, A₁ a m → A₂ a m) →
      ∀ {m : Mem 64}, Expr.Wp ds₁ Q₁ R₁ A₁ e₁ m → Expr.Wp ds₂ Q₂ R₂ A₂ e₂ m := by
  intro _ _ _ _ _ _ _ _ hds hQ hR hA _ hw
  exact wp_rel_all (RM := Eq)
    (fun h hl => h ▸ hl)
    (fun h hok => h ▸ ⟨hok, rfl⟩)
    (fun hl => ⟨hl.1, fun v _ _ h hm => hm ▸ hl.2 v _ h⟩)
    (fun hl => ⟨hl.1, fun v m h => hl.2 v m m h rfl⟩)
    (fun hf args _ _ P E hcall hm =>
      hm ▸ ⟨P, E, hf args _ P E hcall, fun _ m'' hp => ⟨m'', hp, rfl⟩,
        fun _ m'' he => ⟨m'', he, rfl⟩⟩)
    hsim
    (hds.imp fun _ _ hd _ _ hK _ _ hw' hm => hm ▸ hd _ _ (fun m h => hK m m h rfl) _ hw')
    (fun v _ _ h hm => hm ▸ hQ v _ h)
    (fun rv _ _ h hm => hm ▸ hR rv _ h)
    (fun a _ _ h hm => hm ▸ hA a _ h)
    hw rfl

/-- Closed-expression monotonicity specialization (`ds = []`). -/
public theorem Expr.Wp.mono {retTy t : HareTy} {e : Expr Val Label FnSpec retTy t}
    (hsim : Expr.Sim ValEq LabelMono FnMono e e)
    {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    (hQ : ∀ v m, Q₁ v m → Q₂ v m) (hR : ∀ rv m, R₁ rv m → R₂ rv m)
    (hA : ∀ a m, A₁ a m → A₂ a m) {m : Mem 64} (hw : Expr.Wp [] Q₁ R₁ A₁ e m) :
    Expr.Wp [] Q₂ R₂ A₂ e m :=
  hsim.wp_mono .nil hQ hR hA hw

/-- Function-level monotonicity for any well-formed `Func`. -/
public theorem Func.wp_mono {as : List HareTy} {r : HareTy} {f : Func as r} (hwf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {Q₁ Q₂ : Post r} {A₁ A₂ : AbortPost}
    (hQ : ∀ v m', Q₁ v m' → Q₂ v m') (hA : ∀ a m', A₁ a m' → A₂ a m')
    (hw : f.wp args m Q₁ A₁) : f.wp args m Q₂ A₂ :=
  (hwf.toSim ValEq LabelMono FnMono (trel_valEq_refl args)).wp_mono .nil hQ hQ hA hw

/-- Relational separation-logic frame rule over disjoint `Mem 64` predicate `F`. -/
public theorem Expr.Sim.wp_frame {F : Mem 64 → Prop} {retTy t : HareTy}
    {e₁ e₂ : Expr Val Label FnSpec retTy t}
    (hsim : Expr.Sim ValEq (LabelFrame F) (FnFrame F) e₁ e₂) :
    ∀ {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost},
      DeferRel (DeferFrame F) ds₁ ds₂ →
      (∀ v m M, Q₁ v m → (Eq m ⋆ F) M → Q₂ v M) →
      (∀ rv m M, R₁ rv m → (Eq m ⋆ F) M → R₂ rv M) →
      (∀ a m M, A₁ a m → (Eq m ⋆ F) M → A₂ a M) →
      ∀ {m M : Mem 64}, Expr.Wp ds₁ Q₁ R₁ A₁ e₁ m → (Eq m ⋆ F) M → Expr.Wp ds₂ Q₂ R₂ A₂ e₂ M := by
  intro _ _ _ _ _ _ _ _ hds hQ hR hA _ _ hw hm
  exact wp_rel_all (RM := fun m M => (Eq m ⋆ F) M)
    (fun hm' hl => loadHare_frame hm' _ _ _ hl)
    (fun hm' hok => ⟨storeOkHare_frame hm' hok, storeMemHare_frame _ hm' _ _ hok⟩)
    id id
    (fun hf args _ _ P E hcall hm' =>
      ⟨_, _, hf args _ _ P E hcall hm',
        fun _ _ hpf => sep_eq_of_sep hpf,
        fun _ _ hef => sep_eq_of_sep hef⟩)
    hsim hds hQ hR hA hw hm

/-- Closed-expression separation-logic frame rule (`ds = []`). -/
public theorem Expr.Wp.frame {F : Mem 64 → Prop} {retTy t : HareTy}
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
public theorem Func.wp_frame {as : List HareTy} {r : HareTy} {f : Func as r} (hwf : f.Wf)
    {F : Mem 64 → Prop} {args : Tup Val as} {m M : Mem 64} {Q : Post r} {A : AbortPost}
    (hw : f.wp args m Q A) (hm : (Eq m ⋆ F) M) :
    f.wp args M (fun v M' => (Q v ⋆ F) M') (fun a M' => (A a ⋆ F) M') :=
  Expr.Wp.frame (hwf.toSim ValEq (LabelFrame F) (FnFrame F) (trel_valEq_refl args)) hw hm

/-! ## 4. Loop Induction, Measure Rule, and Total-Correctness Divergence Check -/

/-- Compiler-ready loop elimination / induction principle. -/
public theorem Expr.Wp.loop_elim {retTy st t : HareTy} {ds : List DeferWp}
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
public theorem Expr.Wp.loop_measure {retTy st t : HareTy} {ds : List DeferWp}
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
      exact (hbody_sim (ds.length, Next) (ds.length, Inv) (ds.length, Q) (ds.length, Q) s0
          ⟨rfl, hsub⟩ ⟨rfl, fun _ _ h => h⟩).wp_mono
        hds hsub (fun _ _ hr => hr) (fun _ _ ha => ha) (hstep n s0 m0 hI)

/-- Total-correctness sanity check: an infinite loop with no exit has no `Wp` derivation. -/
public theorem Expr.Wp.not_diverge {retTy t : HareTy} {Q : Post t} {R : Post retTy}
    {A : AbortPost} {m : Mem 64} :
    ¬ Expr.Wp [] Q R A
        (.loop (.const (t := .void) ()) (fun lCont _ _ => .jump lCont (.const ()))) m :=
  fun h => h (fun _ _ => False) (fun _ _ hbody => hbody)

/-! ## 5. Derived Combinator WP Laws (`?`, `!`, `seq`) -/

public theorem wp_seq {retTy t : HareTy} {ds : List DeferWp} {Q : Post t} {R : Post retTy}
    {A : AbortPost} {e₁ : Expr Val Label FnSpec retTy .void}
    {e₂ : Expr Val Label FnSpec retTy t} {m : Mem 64} :
    Expr.Wp ds Q R A (.seq e₁ e₂) m ↔
      Expr.Wp ds (fun _ m' => Expr.Wp ds Q R A e₂ m') R A e₁ m := Iff.rfl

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
  | _, _, lift, .err _ _ rest, .inr r, m => wp_tryPropArms lift rest r m

/-- Exact 1-step WP characterization of Hare `?` error propagation (§6.7.31.1–3). -/
public theorem wp_tryProp {retTy : HareTy} {ts okTs : List HareTy} {ds : List DeferWp}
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
    cases part.split v with
    | inl _ => exact Iff.rfl
    | inr okV => dsimp only; rw [mapTaggedLift_id okV]
  show Expr.Wp ds (fun v m' => MatchArms.Wp ds Q R A v (Expr.tryPropArms id part) m') R A e m ↔ _
  rw [hpost]; exact Iff.rfl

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
  | _, _, lift, .err _ rest, .inr r, m => wp_tryAssertArms lift rest r m

/-- Exact 1-step WP characterization of Hare `!` error assertion (§6.7.31.4). -/
public theorem wp_tryAssert {retTy : HareTy} {ts okTs : List HareTy} {ds : List DeferWp}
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
    cases part.split v with
    | none => exact Iff.rfl
    | some okV => dsimp only; rw [mapTaggedLift_id okV]
  show Expr.Wp ds (fun v m' =>
      MatchArms.Wp ds Q R A v (Expr.tryAssertArms (retTy := retTy) id part) m') R A e m ↔ _
  rw [hpost]; exact Iff.rfl

/-! ## 6. Separation-Logic Cell & Slice Array Helpers -/

public theorem loadHare_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) : loadHare m .u64 a = some v :=
  LeanQbe.T.loadVal_cell64 hm

public theorem store_cell64 {a v0 : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v0 ⋆ R) m) :
    storeOkHare m .u64 a v ∧ (cell64 a v ⋆ R) (storeMemHare m .u64 a v) :=
  LeanQbe.T.store_cell64 v hm

private theorem loadHare_cell_int {it : IntTy} {a : BitVec 64} {v : BitVec it.width}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell (t := it.toQbeTy) a v ⋆ R) m) :
    loadHare m (.int it) a = some v := by
  have hb : it.toQbeTy.bytes ≤ 2 ^ 64 := by cases it <;> decide
  exact LeanQbe.T.loadVal_cell hb hm

private theorem store_cell_int {it : IntTy} {a : BitVec 64} {v0 : BitVec it.width}
    (v : BitVec it.width) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := it.toQbeTy) a v0 ⋆ R) m) :
    storeOkHare m (.int it) a v ∧
      (cell (t := it.toQbeTy) a v ⋆ R) (storeMemHare m (.int it) a v) := by
  have hb : it.toQbeTy.bytes ≤ 2 ^ 64 := by cases it <;> decide
  exact LeanQbe.T.store_cell v hb hm

public theorem loadHare_cell_rune {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) a v ⋆ R) m) : loadHare m .rune a = some v :=
  loadHare_cell_int (it := .u32) hm

public theorem store_cell_rune {a : BitVec 64} {v0 : BitVec 32} (v : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell (t := i32) a v0 ⋆ R) m) :
    storeOkHare m .rune a v ∧ (cell (t := i32) a v ⋆ R) (storeMemHare m .rune a v) :=
  store_cell_int (it := .u32) v hm

public theorem loadHare_array64 {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m) :
    loadHare m .u64 (base + BitVec.ofNat 64 (i * HareTy.u64.stride)) = some xs[i] := by
  change loadHare m .u64 (base + BitVec.ofNat 64 (i * 8)) = some xs[i]
  rw [Nat.mul_comm i 8]
  exact LeanQbe.T.loadVal_array64 hi hm

public theorem store_array64 {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) :
    storeOkHare m .u64 (base + BitVec.ofNat 64 (i * HareTy.u64.stride)) v ∧
      (array64 base (xs.set i v) ⋆ R)
        (storeMemHare m .u64 (base + BitVec.ofNat 64 (i * HareTy.u64.stride)) v) := by
  change storeOkHare m .u64 (base + BitVec.ofNat 64 (i * 8)) v ∧
    (array64 base (xs.set i v) ⋆ R) (storeMemHare m .u64 (base + BitVec.ofNat 64 (i * 8)) v)
  rw [Nat.mul_comm i 8]
  exact LeanQbe.T.store_array64 v hi hm

/-! ## 7. Fuel-Indexed Recursive Metatheory (`Expr.WpAt`, `Module.WpRec`) -/

private theorem RecFnSpec.below_mono {as : List HareTy} {r : HareTy} {S₁ S₂ : RecFnSpec as r}
    (hS : RecFnMono as r S₁ S₂) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    FnMono as r (S₁.below k₁) (S₂.below k₂) :=
  fun args m Q A ⟨k', hlt, hs⟩ => ⟨k', Nat.lt_of_lt_of_le hlt hk, hS k' args m Q A hs⟩

private theorem RecFnSpec.below_frame {F : Mem 64 → Prop} {as : List HareTy} {r : HareTy}
    {S₁ S₂ : RecFnSpec as r} (hS : RecFnFrame F as r S₁ S₂) (k : Nat) :
    FnFrame F as r (S₁.below k) (S₂.below k) :=
  fun args m M Q A ⟨k', hlt, hs⟩ hm => ⟨k', hlt, hS k' args m M Q A hs hm⟩

/-- Relational monotonicity of `Expr.WpAt` in fuel, postconditions, defers, and contracts. -/
private theorem Expr.Sim.wpAt_mono {retTy t : HareTy}
    {e₁ e₂ : Expr Val Label RecFnSpec retTy t}
    (hsim : Expr.Sim ValEq LabelMono RecFnMono e₁ e₂)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {ds₁ ds₂ : List DeferWp} {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    (hds : DeferRel DeferMono ds₁ ds₂)
    (hQ : ∀ v m, Q₁ v m → Q₂ v m) (hR : ∀ rv m, R₁ rv m → R₂ rv m)
    (hA : ∀ a m, A₁ a m → A₂ a m) {m : Mem 64} (hw : Expr.WpAt k₁ ds₁ Q₁ R₁ A₁ e₁ m) :
    Expr.WpAt k₂ ds₂ Q₂ R₂ A₂ e₂ m :=
  (hsim.mapFn_both (fun _ _ (S : RecFnSpec _ _) => S.below k₁)
    (fun _ _ (S : RecFnSpec _ _) => S.below k₂)
    (fun _ _ _ _ h => RecFnSpec.below_mono h hk)).wp_mono hds hQ hR hA hw

/-- Closed-expression monotonicity for `Expr.WpAt` (`ds = []`). -/
public theorem Expr.WpAt.mono {retTy t : HareTy} {e : Expr Val Label RecFnSpec retTy t}
    (hsim : Expr.Sim ValEq LabelMono RecFnMono e e)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {Q₁ Q₂ : Post t} {R₁ R₂ : Post retTy} {A₁ A₂ : AbortPost}
    (hQ : ∀ v m, Q₁ v m → Q₂ v m) (hR : ∀ rv m, R₁ rv m → R₂ rv m)
    (hA : ∀ a m, A₁ a m → A₂ a m) {m : Mem 64} (hw : Expr.WpAt k₁ [] Q₁ R₁ A₁ e m) :
    Expr.WpAt k₂ [] Q₂ R₂ A₂ e m :=
  hsim.wpAt_mono hk .nil hQ hR hA hw

/-- Fuel monotonicity for `Expr.WpAt`: increasing fuel `k₁ ≤ k₂` preserves `Expr.WpAt`. -/
public theorem Expr.WpAt.mono_fuel {retTy t : HareTy} {e : Expr Val Label RecFnSpec retTy t}
    (hsim : Expr.Sim ValEq LabelMono RecFnMono e e)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {ds : List DeferWp} (hds : DeferRel DeferMono ds ds)
    {Q : Post t} {R : Post retTy} {A : AbortPost} {m : Mem 64}
    (hw : Expr.WpAt k₁ ds Q R A e m) :
    Expr.WpAt k₂ ds Q R A e m :=
  hsim.wpAt_mono hk hds (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) hw

/-- Closed-expression separation-logic frame rule for `Expr.WpAt` (`ds = []`). -/
public theorem Expr.WpAt.frame {F : Mem 64 → Prop} {retTy t : HareTy}
    {e : Expr Val Label RecFnSpec retTy t}
    (hsim : Expr.Sim ValEq (LabelFrame F) (RecFnFrame F) e e) (k : Nat)
    {Q : Post t} {R : Post retTy} {A : AbortPost} {m M : Mem 64}
    (hw : Expr.WpAt k [] Q R A e m) (hm : (Eq m ⋆ F) M) :
    Expr.WpAt k [] (fun v M' => (Q v ⋆ F) M') (fun rv M' => (R rv ⋆ F) M')
      (fun a M' => (A a ⋆ F) M') e M :=
  (hsim.mapFn_both (fun _ _ (S : RecFnSpec _ _) => S.below k)
    (fun _ _ (S : RecFnSpec _ _) => S.below k)
    (fun _ _ _ _ h => RecFnSpec.below_frame h k)).wp_frame .nil
    (fun _ _ _ hq h => sep_of_eq hq h)
    (fun _ _ _ hr h => sep_of_eq hr h)
    (fun _ _ _ ha h => sep_of_eq ha h) hw hm

/-! ### `Module.WpRec` Intro Rules, Acyclic Embedding, & Divergence Check -/

/-- Reflexive export witness for `Module.Wp`. -/
public theorem Module.Wp.export_refl {exports : List FnSig} (fns : FnTup FnSpec exports) :
    Module.Wp (.export_ fns) fns := by
  induction exports with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fun _ _ _ _ h => h) (ih fns.2)

/-- Reflexive export witness for `Module.WpRec`. -/
public theorem Module.WpRec.export_refl {exports : List FnSig} (fns : FnTup RecFnSpec exports) :
    Module.WpRec (.export_ fns) fns := by
  induction exports with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fun _ _ _ _ _ h => h) (ih fns.2)

/-- Ergonomic introduction rule for a single self-recursive `Module.letRec`. -/
public theorem Module.WpRec.letRec_intro {exports : List FnSig} {as : List HareTy} {r : HareTy}
    {name : String}
    {body : RecFnSpec as r → Tup Val as → Expr Val Label RecFnSpec r r}
    {rest : RecFnSpec as r → Module Val Label RecFnSpec exports}
    {specs : FnTup RecFnSpec exports} (S : RecFnSpec as r)
    (hbody : ∀ k args m Q A, S k args m Q A → Func.wpBodyAt k (body S) args m Q A)
    (hrest : Module.WpRec (rest S) specs) :
    Module.WpRec (Module.letRec name body rest) specs :=
  ⟨(S, ()), ⟨hbody, trivial⟩, hrest⟩

/-- Ergonomic introduction rule for a 2-function mutually recursive `Module.letRec2`. -/
public theorem Module.WpRec.letRec2_intro {exports : List FnSig}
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
        (FnTup.liftAt d specs) fns₂ := by
  intro exports
  induction exports with
  | nil => intro () () () _ _; exact .nil
  | cons _ _ ih =>
      intro _ _ _ (.cons h1 hr1) (.cons h2 hr2)
      exact .cons (fun k args m Q A ⟨hd, hs⟩ => hat _ h2 k hd args m Q A (h1 args m Q A hs))
        (ih hr1 hr2)

/-- Every well-formed acyclic `Module.Wp` derivation embeds into `Module.WpRec` gated by
module depth `d`. -/
public theorem Module.Wp.toWpRec {exports : List FnSig} {Gf : FnCtx FnSpec RecFnSpec}
    {m₁ : Module Val Label FnSpec exports} {m₂ : Module Val Label RecFnSpec exports}
    (hwf : Module.Wf Gf m₁ m₂) :
    ∀ (d : Nat) {specs : FnTup FnSpec exports},
      (∀ p ∈ Gf, ∀ k, d ≤ k → FnMono p.1.1 p.1.2 p.2.1 (p.2.2.below k)) →
      (∀ p ∈ Gf, ∀ k, d ≤ k → FnMono p.1.1 p.1.2 p.2.1 (p.2.2 k)) →
      Module.Wp m₁ specs →
      ∃ d' : Nat, Module.WpRec m₂ (FnTup.liftAt d' specs) := by
  induction hwf with
  | letFn _ hb _ ih =>
      intro d _ hbelow hat ⟨S, hS, hrest⟩
      let Srec : RecFnSpec _ _ := fun k args m Q A => d ≤ k ∧ S args m Q A
      have hbody : ∀ k args m Q A, Srec k args m Q A → Func.wpBodyAt k _ args m Q A :=
        fun k args m Q A ⟨hd, hs⟩ =>
          (((hb args args).toSim (trel_zip_all (trel_valEq_refl args))
              (fun _ hp => nomatch hp) (fun p hp => hbelow p hp k hd)).mapFn_right
            (fun _ _ (f : RecFnSpec _ _) => f.below k) (fun _ _ _ _ h => h)).wp_mono
            .nil (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (hS args m Q A hs)
      obtain ⟨d', hd'⟩ := ih S Srec (d + 1)
        (fun p hp k hk => by
          cases hp with
          | head => exact fun _ _ _ _ hs => ⟨d, Nat.lt_of_lt_of_le (Nat.lt_succ_self d) hk,
              Nat.le_refl d, hs⟩
          | tail _ hp' => exact hbelow p hp' k (Nat.le_of_succ_le hk))
        (fun p hp k hk => by
          cases hp with
          | head => exact fun _ _ _ _ hs => ⟨Nat.le_of_succ_le hk, hs⟩
          | tail _ hp' => exact hat p hp' k (Nat.le_of_succ_le hk))
        hrest
      exact ⟨d', Srec, hbody, hd'⟩
  | letMutRec _ _ _ => intro _ _ _ _ hw; exact hw.elim
  | export_ hfs => intro d _ _ hat hw; exact ⟨d, trel_liftAt_export hat hw hfs⟩

/-- Every well-formed acyclic `ClosedModule` satisfying `M.Wp specs` embeds into `M.WpRec`. -/
public theorem ClosedModule.Wp.toWpRec {exports : List FnSig} {M : ClosedModule exports}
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
public theorem Module.WpRec.not_diverge {r : HareTy} (name : String) {S : RecFnSpec [] r}
    (hwp : Module.WpRec
      (Module.letRec (V := Val) (L := Label) (F := RecFnSpec) (exports := [([], r)])
        name (fun f _ => .call f .nil) (fun f => .export_ (f, ()))) (S, ())) :
    ∀ k args m Q A, ¬ S k args m Q A := by
  obtain ⟨⟨F, _⟩, ⟨hbody, _⟩, hexp⟩ := hwp
  have hF : ∀ k args m Q A, ¬ F k args m Q A := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro args m Q A hFk
        have hstep := hbody k args m Q A hFk
        cases r <;>
          (obtain ⟨P, E, ⟨k', hlt, hFk'⟩, _, _⟩ := hstep; exact ih k' hlt () m P E hFk')
  have hSF : ∀ k args m Q A, S k args m Q A → F k args m Q A :=
    @trel_fst FnSig (fun sig => RecFnSpec sig.1 sig.2) (fun sig => RecFnSpec sig.1 sig.2)
      (fun _ spec f => ∀ k args m Q A, spec k args m Q A → f k args m Q A)
      ([], r) [] (S, ()) (F, ()) hexp
  exact fun k args m Q A hSk => hF k args m Q A (hSF k args m Q A hSk)

end LeanQbe.T.Frontend.Hare

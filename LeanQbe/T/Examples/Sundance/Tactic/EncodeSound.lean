/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.Encode
public import LeanQbe.T.Examples.Sundance.Spec.SmtExt
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import Init.Data.BitVec.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Soundness of the goal encoder (`Sundance/Tactic/EncodeSound.lean`)

`encode_sound`: if `encode g = some p` and the reified goal `g` holds in a context `c`, then `p`
is satisfiable, so `SundanceUnsat p` refutes the hypotheses.

The model `encModel c F dts` interprets the problem of the final encoder state `F` over `Rat`,
with the uninterpreted sorts of `c`, function symbols by `c.funVal` and atom symbols by `c.get`.
The core lemma `encNodes_spec` shows, by induction along `g.nodes` (`NodesHold`), that Sundance
node `Goal.nid L k` evaluates to the value `c.get k (g.srts.get k)` of goal node `k` (`GEv`) in
every final state extending the state after node `k` was encoded (`EncState.Le`). The facts about
the states that do not depend on the final state are `StInv`; one encoder step is `Step`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Sundance.Ref LeanQbe.T.Examples.Sundance.Spec
  LeanQbe.T.Examples.Cpc.SmtLib2

@[expose] public section

/-! ## Sorts and values -/

/-- The SMT sort of a goal sort. -/
def Srt.toSmt : Srt → SmtSort
  | .bool => .bool
  | .int => .int
  | .usort j => .usort j
  | .bv w => .bv w
  | .dt j => .dt j

/-- The SMT signature of a goal signature. -/
def FnSig.toFunSig (sig : FnSig) : FunSig :=
  { args := sig.args.map Srt.toSmt, ret := sig.ret.toSmt }

/-- A goal value as an SMT value (the identity). -/
def Srt.up {R : Type} {U : Nat → Type} : (s : Srt) → s.carrier U → Value R U U s.toSmt
  | .bool, x => x
  | .int, x => x
  | .usort _, x => x
  | .bv _, x => x
  | .dt _, x => x

/-- An SMT value as a goal value (the identity). -/
def Srt.down {R : Type} {U : Nat → Type} : (s : Srt) → Value R U U s.toSmt → s.carrier U
  | .bool, x => x
  | .int, x => x
  | .usort _, x => x
  | .bv _, x => x
  | .dt _, x => x

/-- A goal function as an SMT function value. -/
def FnSig.up {R : Type} {U : Nat → Type} :
    (args : List Srt) → (r : Srt) → FnSig.funCarrier U args r →
      FunVal R U U (args.map Srt.toSmt) r.toSmt
  | [], r, v => r.up v
  | a :: as, r, f => fun x => FnSig.up as r (f (a.down x))

theorem Srt.down_up {R : Type} {U : Nat → Type} (s : Srt) (x : s.carrier U) :
    Srt.down s (Srt.up (R := R) s x) = x := by
  cases s <;> rfl

theorem Srt.up_eq_up {R : Type} {U : Nat → Type} (s : Srt) (x y : s.carrier U) :
    ((s.up x : Value R U U s.toSmt) = s.up y) = (x = y) := by
  cases s <;> rfl

/-- The SMT values of the nodes `args` at sorts `ss` (as in `Ctx.applyArgs`). -/
def Ctx.upArgs {R : Type} (c : Ctx) :
    (ss : List Srt) → List Nat → ArgsVal R c.sorts.U c.sorts.U (ss.map Srt.toSmt)
  | [], _ => .nil
  | s :: ss, a :: as => .cons (s.up (c.get a s)) (c.upArgs ss as)
  | s :: ss, [] => .cons (s.up (s.dflt c.sorts)) (c.upArgs ss [])

theorem FnSig.apply_up {R : Type} (c : Ctx) {r : Srt} :
    (ss : List Srt) → (args : List Nat) → (f : FnSig.funCarrier c.sorts.U ss r) →
      FunVal.apply (FnSig.up (R := R) ss r f) (c.upArgs ss args) =
        r.up (c.applyArgs ss args f)
  | [], _, _ => rfl
  | s :: ss, a :: as, f => by
    simp only [FnSig.up, Ctx.upArgs, FunVal.apply, Ctx.applyArgs]
    rw [Srt.down_up]
    exact FnSig.apply_up c ss as _
  | s :: ss, [], f => by
    simp only [FnSig.up, Ctx.upArgs, FunVal.apply, Ctx.applyArgs]
    rw [Srt.down_up]
    exact FnSig.apply_up c ss [] _

/-! ## Sort table -/

theorem toNat_ofNat32 {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n :=
  UInt32.toNat_ofNat_of_lt' h

theorem bvIdx?_some {w : Nat} :
    ∀ {bvs : List Nat} {i : Nat}, bvIdx? w bvs = some i → bvs[i]? = some w
  | [], _, h => by cases h
  | _ :: _, _, h => by
    unfold bvIdx? at h
    split at h
    · rename_i heq; cases h; simp [heq]
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using bvIdx?_some hj

theorem mkBvSorts_length :
    ∀ (base : Nat) (bvs : List Nat), (mkBvSorts base bvs).length = bvs.length
  | _, [] => rfl
  | base, _ :: ws => by simp [mkBvSorts, mkBvSorts_length (base + 1) ws]

theorem mkBvSorts_getElem? :
    ∀ (base : Nat) (bvs : List Nat) (i : Nat),
      (mkBvSorts base bvs)[i]? =
        (bvs[i]?).map fun w => (⟨UInt32.ofNat (base + i), .bv, UInt32.ofNat w, 0⟩ : SortRec)
  | _, [], _ => by simp [mkBvSorts]
  | base, _ :: _, 0 => by simp [mkBvSorts]
  | base, _ :: ws, i + 1 => by
    simp only [mkBvSorts, List.getElem?_cons_succ, mkBvSorts_getElem? (base + 1) ws i]
    rw [show base + 1 + i = base + (i + 1) by omega]

/-- `s` is declared in `(nU, bvs)`. -/
def Srt.DeclOk (nU : Nat) (bvs : List Nat) (s : Srt) : Prop :=
  s.need ≤ nU ∧ s.bvOk bvs = true

/-- All sorts of `sig` are declared in `(nU, bvs)`. -/
def FnSig.DeclOk (nU : Nat) (bvs : List Nat) (sig : FnSig) : Prop :=
  sig.need ≤ nU ∧ sig.bvOk bvs = true

/-- `(nU, bvs)` forms a bounded, valid `BitVec`-width sort table. -/
def BvTabOk (nU : Nat) (bvs : List Nat) : Prop :=
  nU + 3 + bvs.length < sizeBound ∧ ∀ w ∈ bvs, 0 < w ∧ w < maxBvWidth

/-- `s` resolves once `nU` uninterpreted sorts and `bvs` bitvector widths are declared. -/
theorem resolveSort_mkSorts {nU : Nat} {bvs ds : List Nat} {s : Srt}
    (hs : Srt.DeclOk nU bvs s) (ht : BvTabOk nU bvs) (hd : s.dtOk ds = true) :
    resolveSort (mkSorts nU bvs ds) (s.sid nU bvs) = some s.toSmt := by
  cases s with
  | bool =>
    unfold resolveSort
    rw [mkSorts, Array.getElem?_append_left (by simp [Srt.sid]),
      Array.getElem?_append_left (by simp [Srt.sid])]
    simp [Srt.sid, Srt.toSmt]
  | int =>
    unfold resolveSort
    rw [mkSorts, Array.getElem?_append_left (by simp [Srt.sid]),
      Array.getElem?_append_left (by simp [Srt.sid])]
    simp [Srt.sid, Srt.toSmt]
  | usort j =>
    have hneed := hs.1
    have hdt := hd
    simp only [Srt.need] at hneed
    replace hdt : ¬ j ∈ ds := by simpa [Srt.dtOk] using hdt
    have hj : (mkSorts nU bvs ds)[j + 3]? =
        some ⟨UInt32.ofNat (j + 3), .usort, UInt32.ofNat j, 0⟩ := by
      rw [mkSorts, Array.getElem?_append_left (by simp; omega),
        Array.getElem?_append_right (by simp)]
      simp [List.getElem?_range (show j < nU by omega), slotKind, hdt]
    unfold resolveSort
    simp only [Srt.sid, hj, Srt.toSmt]
    rw [toNat_ofNat32 (by have := ht.1; unfold sizeBound at this; omega)]
  | dt j =>
    have hneed := hs.1
    have hdt := hd
    simp only [Srt.need] at hneed
    replace hdt : j ∈ ds := by simpa [Srt.dtOk] using hdt
    have hj : (mkSorts nU bvs ds)[j + 3]? =
        some ⟨UInt32.ofNat (j + 3), .dt, UInt32.ofNat j, 0⟩ := by
      rw [mkSorts, Array.getElem?_append_left (by simp; omega),
        Array.getElem?_append_right (by simp)]
      simp [List.getElem?_range (show j < nU by omega), slotKind, hdt]
    unfold resolveSort
    simp only [Srt.sid, hj, Srt.toSmt]
    rw [toNat_ofNat32 (by have := ht.1; unfold sizeBound at this; omega)]
  | bv w =>
    have hbv := hs.2
    simp only [Srt.bvOk, Option.isSome_iff_exists] at hbv
    obtain ⟨i, hi⟩ := hbv
    have hbi := bvIdx?_some hi
    have hiLt : i < bvs.length := (List.getElem?_eq_some_iff.mp hbi).1
    obtain ⟨hwPos, hwMax⟩ := ht.2 w (List.mem_of_getElem? hbi)
    have hw32 : w < 2 ^ 32 := by unfold maxBvWidth at hwMax; omega
    have hget : (mkSorts nU bvs ds)[nU + 3 + i]? =
        some ⟨UInt32.ofNat (nU + 3 + i), .bv, UInt32.ofNat w, 0⟩ := by
      let pre : Array SortRec :=
        #[⟨0, .bool, 0, 0⟩, ⟨1, .int, 0, 0⟩, ⟨2, .real, 0, 0⟩] ++
          ((List.range nU).map fun j =>
            (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).toArray
      have hpreSz : pre.size = 3 + nU := by
        simp only [pre, Array.size_append, List.size_toArray, List.length_map, List.length_range]
        rfl
      change (pre ++ (mkBvSorts (nU + 3) bvs).toArray)[nU + 3 + i]? = _
      rw [Array.getElem?_append_right (by rw [hpreSz]; omega)]
      simp [hpreSz, show nU + 3 + i - (3 + nU) = i by omega, mkBvSorts_getElem?, hbi]
    unfold resolveSort
    simp only [Srt.sid, hi, Option.getD_some, hget, Srt.toSmt, toNat_ofNat32 hw32, hwPos,
      ↓reduceIte]

theorem Srt.sid_lt_size {s : Srt} {nU : Nat} {bvs : List Nat} (hs : Srt.DeclOk nU bvs s) :
    s.sid nU bvs < nU + 3 + bvs.length := by
  cases s with
  | bool | int => simp only [Srt.sid]; omega
  | usort j | dt j => have := hs.1; simp only [Srt.sid, Srt.need] at this ⊢; omega
  | bv w =>
    have hbv := hs.2
    simp only [Srt.bvOk, Option.isSome_iff_exists] at hbv
    obtain ⟨i, hi⟩ := hbv
    have hiLt : i < bvs.length := (List.getElem?_eq_some_iff.mp (bvIdx?_some hi)).1
    simp only [Srt.sid, hi, Option.getD_some]; omega

theorem Srt.sid_lt {s : Srt} {nU : Nat} {bvs : List Nat} (hs : Srt.DeclOk nU bvs s)
    (ht : BvTabOk nU bvs) : s.sid nU bvs < 2 ^ 32 := by
  have := Srt.sid_lt_size hs; have := ht.1; unfold sizeBound at this; omega

theorem need_foldr_ge {s : Srt} :
    ∀ {l : List Srt} (r : Nat), s ∈ l → s.need ≤ l.foldr (fun s n => max s.need n) r
  | _ :: _, _, .head _ => by simp only [List.foldr_cons]; omega
  | _ :: _, r, .tail _ h => by have := need_foldr_ge r h; simp only [List.foldr_cons]; omega

theorem foldr_ge_init : ∀ (l : List Srt) (r : Nat), r ≤ l.foldr (fun s n => max s.need n) r
  | [], _ => Nat.le_refl _
  | _ :: l, r => by have := foldr_ge_init l r; simp only [List.foldr_cons]; omega

theorem FnSig.need_ret (sig : FnSig) : sig.ret.need ≤ sig.need :=
  foldr_ge_init _ _

theorem FnSig.need_arg {sig : FnSig} {s : Srt} (hs : s ∈ sig.args) : s.need ≤ sig.need :=
  need_foldr_ge _ hs

theorem FnSig.declOk_ret {nU : Nat} {bvs : List Nat} {sig : FnSig}
    (h : FnSig.DeclOk nU bvs sig) : Srt.DeclOk nU bvs sig.ret := by
  obtain ⟨h1, h2⟩ := h
  simp only [FnSig.bvOk, Bool.and_eq_true] at h2
  exact ⟨Nat.le_trans (FnSig.need_ret _) h1, h2.1⟩

theorem FnSig.declOk_arg {nU : Nat} {bvs : List Nat} {sig : FnSig} {s : Srt}
    (h : FnSig.DeclOk nU bvs sig) (hs : s ∈ sig.args) : Srt.DeclOk nU bvs s := by
  obtain ⟨h1, h2⟩ := h
  simp only [FnSig.bvOk, Bool.and_eq_true, List.all_eq_true] at h2
  exact ⟨Nat.le_trans (FnSig.need_arg hs) h1, h2.2 s hs⟩

theorem FnSig.dtOk_ret {ds : List Nat} {sig : FnSig} (h : sig.dtOk ds = true) :
    sig.ret.dtOk ds = true := by
  simp only [FnSig.dtOk, Bool.and_eq_true] at h
  exact h.1

theorem FnSig.dtOk_arg {ds : List Nat} {sig : FnSig} {s : Srt} (h : sig.dtOk ds = true)
    (hs : s ∈ sig.args) : s.dtOk ds = true := by
  simp only [FnSig.dtOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 s hs

/-! ## Pool segments, state extension, and invariants -/

theorem lt_of_getElem? {α : Type} {a : Array α} {k : Nat} {x : α} (h : a[k]? = some x) :
    k < a.size :=
  (Array.getElem?_eq_some_iff.mp h).1

theorem getElem?_of_prefix {α : Type} {a b : Array α} (h : a.toList <+: b.toList) {i : Nat}
    {x : α} (hx : a[i]? = some x) : b[i]? = some x := by
  rw [← Array.getElem?_toList] at hx ⊢
  obtain ⟨t, ht⟩ := h
  have hi : i < a.toList.length := (List.getElem?_eq_some_iff.mp hx).1
  rw [← ht, List.getElem?_append_left hi, hx]

/-- `seg` is stored in `pool` from index `off` on. -/
def Seg {α : Type} (pool : Array α) : Nat → List α → Prop
  | _, [] => True
  | off, a :: as => pool[off]? = some a ∧ Seg pool (off + 1) as

theorem Seg.mono {α : Type} {pool pool' : Array α} (h : pool.toList <+: pool'.toList) :
    ∀ {off : Nat} {seg : List α}, Seg pool off seg → Seg pool' off seg
  | _, [], _ => trivial
  | _, _ :: _, ⟨h1, h2⟩ => ⟨getElem?_of_prefix h h1, Seg.mono h h2⟩

theorem Seg.append {α : Type} (pool : Array α) :
    ∀ (seg pre : List α), Seg (pool ++ (pre ++ seg).toArray) (pool.size + pre.length) seg
  | [], _ => trivial
  | a :: as, pre => by
    refine ⟨?_, ?_⟩
    · rw [Array.getElem?_append_right (by omega)]
      simp
    · have := Seg.append pool as (pre ++ [a])
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
        List.length_cons, List.length_nil] at this
      rwa [Nat.add_assoc]

theorem Seg.bound {α : Type} {pool : Array α} :
    ∀ {off : Nat} {seg : List α}, Seg pool off seg → seg = [] ∨ off + seg.length ≤ pool.size
  | _, [], _ => .inl rfl
  | off, _ :: _, ⟨h1, h2⟩ => by
    have h1' := (Array.getElem?_eq_some_iff.mp h1).1
    rcases Seg.bound h2 with h | h
    · subst h; right; simp only [List.length_cons, List.length_nil]; omega
    · right; simp only [List.length_cons]; omega

theorem Seg.len_lt {α : Type} {pool : Array α} {off : Nat} {seg : List α} (h : Seg pool off seg)
    (hp : pool.size < sizeBound) : seg.length < 2 ^ 32 := by
  unfold sizeBound at hp
  rcases h.bound with h | h
  · subst h; simp
  · omega

theorem Seg.extract {α : Type} {pool : Array α} :
    ∀ {off : Nat} {seg : List α}, Seg pool off seg →
      (pool.extract off (off + seg.length)).toList = seg
  | _, [], _ => by simp
  | off, a :: as, ⟨h1, h2⟩ => by
    have ih := Seg.extract h2
    have hlt := lt_of_getElem? h1
    rw [Array.toList_extract] at ih ⊢
    simp only [List.length_cons, List.extract_eq_take_drop, Nat.add_sub_cancel_left] at ih ⊢
    rw [List.drop_eq_getElem_cons (by simpa using hlt), List.take_succ_cons, ih]
    simp [(Array.getElem?_eq_some_iff.mp h1).2]

/-! ### Tables of encoder states -/

theorem withNat_eq {α : Type} (n : Nat) (f : Nat → α) : withNat n f = f n := by
  cases n <;> rfl

theorem foldl_cons_reverse {α β : Type} (f : α → β) :
    ∀ (l : List α) (acc : List β),
      (l.foldl (fun acc x => f x :: acc) acc).reverse = acc.reverse ++ l.map f
  | [], _ => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, foldl_cons_reverse f l, List.reverse_cons]
    simp

/-- Extension of encoder states: every table only grows. -/
structure EncState.Le (st st' : EncState) : Prop where
  syms : st.syms.toList <+: st'.syms.toList
  nodes : st.nodes.toList <+: st'.nodes.toList
  pool : st.pool.toList <+: st'.pool.toList
  lits : st.lits.toList <+: st'.lits.toList
  nU : st.nU = st'.nU
  bvs : st.bvs = st'.bvs

theorem EncState.Le.refl (st : EncState) : st.Le st :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, rfl, rfl⟩

theorem EncState.Le.trans {a b c : EncState} (h₁ : a.Le b) (h₂ : b.Le c) : a.Le c :=
  ⟨h₁.syms.trans h₂.syms, h₁.nodes.trans h₂.nodes, h₁.pool.trans h₂.pool,
    h₁.lits.trans h₂.lits, h₁.nU.trans h₂.nU, h₁.bvs.trans h₂.bvs⟩

/-- Final states: all ids fit in a `u32` and all declared `BitVec` widths are valid. -/
structure EncState.Small (F : EncState) : Prop where
  nodes : F.nodes.size < sizeBound
  pool : F.pool.size < sizeBound
  lits : F.lits.size < sizeBound
  syms : F.syms.size < sizeBound
  tab : BvTabOk F.nU F.bvs

/-- Entry `e` is symbol `m`: its record matches its signature, whose argument sorts are in the
pool and whose sorts are declared. -/
def SymOk (st : EncState) (m : Nat) (e : SymEntry) : Prop :=
  FnSig.DeclOk st.nU st.bvs e.sig ∧ ∃ off,
    e.symRec =
      { self := UInt32.ofNat m, kind := .funSym,
        arity := UInt32.ofNat e.sig.args.length,
        retSort := UInt32.ofNat (e.sig.ret.sid st.nU st.bvs),
        argPoolOff := UInt32.ofNat off } ∧
    Seg st.pool off (e.sig.args.map fun s => UInt32.ofNat (s.sid st.nU st.bvs))

theorem SymOk.mono {st st' : EncState} {m : Nat} {e : SymEntry} (h : st.Le st')
    (he : SymOk st m e) : SymOk st' m e := by
  obtain ⟨hdecl, off, hrec, hseg⟩ := he
  rw [h.nU, h.bvs] at hdecl hrec hseg
  exact ⟨hdecl, off, hrec, Seg.mono h.pool hseg⟩

theorem EncState.size_syms (st : EncState) : st.syms.size = st.symsR.length := by
  simp [EncState.syms]

theorem EncState.size_nodes (st : EncState) : st.nodes.size = st.nodesR.length := by
  simp [EncState.nodes]

theorem EncState.size_pool (st : EncState) : st.pool.size = st.poolR.length := by
  simp [EncState.pool]

theorem EncState.size_lits (st : EncState) : st.lits.size = st.litsR.length := by
  simp [EncState.lits]

/-- Reachable states: every entry of the symbol table is well formed, the nodes start with
`true` and `false`, and the counters are the (small) table sizes. -/
structure EncState.Inv (st : EncState) : Prop where
  syms : ∀ m e, st.syms[m]? = some e → SymOk st m e
  init : initNodes <+: st.nodes.toList
  nSyms : st.nSyms = st.symsR.length
  nNodes : st.nNodes = st.nodesR.length
  nPool : st.nPool = st.poolR.length
  nLits : st.nLits = st.litsR.length
  symsB : st.nSyms < sizeBound
  nodesB : st.nNodes < sizeBound
  poolB : st.nPool < sizeBound
  litsB : st.nLits < sizeBound

theorem EncState.Inv.small {F : EncState} (hi : F.Inv) (ht : BvTabOk F.nU F.bvs) : F.Small :=
  ⟨by rw [F.size_nodes, ← hi.nNodes]; exact hi.nodesB,
    by rw [F.size_pool, ← hi.nPool]; exact hi.poolB,
    by rw [F.size_lits, ← hi.nLits]; exact hi.litsB,
    by rw [F.size_syms, ← hi.nSyms]; exact hi.symsB,
    ht⟩

/-- Sorts of the arguments `args` resolve from their pool segment. -/
theorem resolveSortList_seg {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs)
    (pool : Array UInt32) :
    ∀ (args : List Srt) (off : Nat), (∀ s ∈ args, Srt.DeclOk nU bvs s) →
      (∀ s ∈ args, s.dtOk ds = true) →
      Seg pool off (args.map fun s => UInt32.ofNat (s.sid nU bvs)) →
      resolveSortList (mkSorts nU bvs ds) pool off args.length = some (args.map Srt.toSmt)
  | [], _, _, _, _ => rfl
  | a :: as, off, hdecl, hdt, ⟨h1, h2⟩ => by
    have ha := hdecl a (List.mem_cons_self ..)
    simp only [List.length_cons, resolveSortList, h1, Option.bind_eq_bind, Option.bind_some,
      toNat_ofNat32 (Srt.sid_lt ha ht), resolveSort_mkSorts ha ht (hdt a (List.mem_cons_self ..)),
      resolveSortList_seg ht pool as (off + 1)
        (fun s hs => hdecl s (List.mem_cons_of_mem _ hs))
        (fun s hs => hdt s (List.mem_cons_of_mem _ hs)) h2,
      List.map_cons]

theorem decodeSymFunSig_ok {F : EncState} (hF : F.Small) {m : Nat} {e : SymEntry}
    (h : SymOk F m e) {ds : List Nat} (hd : e.sig.dtOk ds = true) :
    decodeSymFunSig (mkSorts F.nU F.bvs ds) F.pool e.symRec = e.sig.toFunSig := by
  obtain ⟨hdecl, off, hrec, hseg⟩ := h
  have hlen : e.sig.args.length < 2 ^ 32 := by
    simpa using hseg.len_lt hF.pool
  have hret := FnSig.declOk_ret hdecl
  rw [hrec]
  simp only [decodeSymFunSig, toNat_ofNat32 hlen,
    toNat_ofNat32 (Srt.sid_lt hret hF.tab), resolveSort_mkSorts hret hF.tab (FnSig.dtOk_ret hd)]
  have hargs : ∀ s ∈ e.sig.args, Srt.DeclOk F.nU F.bvs s :=
    fun s hs => FnSig.declOk_arg hdecl hs
  rcases hseg.bound with h | h
  · simp [FnSig.toFunSig, List.map_eq_nil_iff.mp h, resolveSortList]
  · rw [toNat_ofNat32 (by have := hF.pool; unfold sizeBound at this; omega),
      resolveSortList_seg hF.tab F.pool e.sig.args off hargs (fun s hs => FnSig.dtOk_arg hd hs)
        hseg]
    rfl

/-! ## The model -/

/-- The DAG of the problem of a final state, with the datatypes `dts`. -/
def EncState.dag (st : EncState) (dts : List DtSpec := []) : DagTable :=
  { sorts := mkSorts st.nU st.bvs (dts.map (·.slot)),
    syms := (st.symsR.reverse.map (·.wireRec dts)).toArray,
    nodes := st.nodes, pool := st.pool, lits := st.lits }

variable {dts : List DtSpec}

theorem syms_getElem? (st : EncState) (m : Nat) : st.syms[m]? = st.symsR.reverse[m]? := by
  simp [EncState.syms]

theorem dag_syms_getElem? (st : EncState) (m : Nat) :
    (st.dag dts).syms[m]? = (st.syms[m]?).map (·.wireRec dts) := by
  simp only [EncState.dag, List.getElem?_toArray, syms_getElem?, List.getElem?_map]

theorem funs_get {F : EncState} (hF : F.Small) (hi : F.Inv) {m : Nat} {e : SymEntry}
    (he : F.syms[m]? = some e) (hd : e.sig.dtOk (dts.map (·.slot)) = true) :
    ∃ hm : m < (dagToSig (F.dag dts)).funs.length,
      (dagToSig (F.dag dts)).funs.get ⟨m, hm⟩ = e.sig.toFunSig := by
  have he0 := he
  rw [syms_getElem?] at he
  obtain ⟨hm, he'⟩ := List.getElem?_eq_some_iff.mp he
  refine ⟨by simpa [dagToSig, EncState.dag] using hm, ?_⟩
  simp only [dagToSig, EncState.dag, List.get_eq_getElem, List.getElem_map, List.toList_toArray,
    he']
  exact decodeSymFunSig_ok hF (hi.syms m e he0) hd

/-- Transport of a function value along an equality of signatures. -/
def castFun {R : Type} {U D : Nat → Type} {G G' : FunSig} (h : G = G')
    (v : FunVal R U D G.args G.ret) : FunVal R U D G'.args G'.ret :=
  h ▸ v

/-- The default function value of a signature. -/
def dfltFun (c : Ctx) (G : FunSig) : FunVal Rat c.sorts.U c.sorts.U G.args G.ret :=
  FunVal.const _ (Value.defaultOf Rat _ _ c.sorts.dflt c.sorts.dflt _)

/-- Value of a symbol standing for `src` at signature `sig`. -/
def Ctx.srcVal (c : Ctx) : SymSrc → (sig : FnSig) → sig.Val c.sorts.U
  | .fn f, sig => c.funVal f sig
  | .atom k, ⟨[], s⟩ => c.get k s
  | .atom _, sig => FnSig.dfltFun c.sorts sig.args sig.ret

/-- Interpretation of symbol `m`: the value in `c` of its table entry. -/
def encSymVal (c : Ctx) (F : EncState) (dts : List DtSpec)
    (m : Fin (dagToSig (F.dag dts)).funs.length) :
    FunVal Rat c.sorts.U c.sorts.U ((dagToSig (F.dag dts)).funs.get m).args
      ((dagToSig (F.dag dts)).funs.get m).ret :=
  match F.syms[m.val]? with
  | some e =>
    if h : e.sig.toFunSig = (dagToSig (F.dag dts)).funs.get m then
      castFun h (FnSig.up e.sig.args e.sig.ret (c.srcVal e.src e.sig))
    else dfltFun c _
  | none => dfltFun c _

/-- The model of the problem of final state `F` given by context `c`. -/
def encModel (c : Ctx) (F : EncState) (dts : List DtSpec := []) : Model (dagToSig (F.dag dts)) where
  R := Rat
  realField := instRealFieldRat
  U := c.sorts.U
  uNonempty j := ⟨c.sorts.dflt j⟩
  D := c.sorts.U
  dNonempty j := ⟨c.sorts.dflt j⟩
  sym := encSymVal c F dts
  divZ _ := 0
  modZ _ := 0
  divR _ := 0

/-- Applying a symbol whose interpretation is (a transport of) `v`. -/
theorem evalSymApply_of {sig : Sig} (M : Model sig) {m : Nat} (hm : m < sig.funs.length)
    {G : FunSig} (hG : G = sig.funs.get ⟨m, hm⟩) (v : FunVal M.R M.U M.D G.args G.ret)
    (hv : M.sym ⟨m, hm⟩ = castFun hG v)
    {argVals : List (Option (Σ σ : SmtSort, M.Val σ))} {xs : M.Args G.args}
    (hx : buildArgsVal? G.args argVals = some xs) :
    evalSymApply M m argVals = some ⟨G.ret, FunVal.apply v xs⟩ := by
  unfold evalSymApply
  simp only [hm, ↓reduceDIte, Model.symApply, hv]
  clear hv
  revert hx
  revert xs v
  generalize sig.funs.get ⟨m, hm⟩ = G' at hG ⊢
  subst hG
  intro v xs hx
  simp [hx, castFun]

theorem encModel_sym {c : Ctx} {F : EncState} (hF : F.Small) (hi : F.Inv) {m : Nat} {e : SymEntry}
    (he : F.syms[m]? = some e) (hd : e.sig.dtOk (dts.map (·.slot)) = true) :
    ∃ (hm : m < (dagToSig (F.dag dts)).funs.length)
      (hG : e.sig.toFunSig = (dagToSig (F.dag dts)).funs.get ⟨m, hm⟩),
      (encModel c F dts).sym ⟨m, hm⟩ =
        castFun hG (FnSig.up e.sig.args e.sig.ret (c.srcVal e.src e.sig)) := by
  obtain ⟨hm, hG⟩ := funs_get hF hi he hd
  refine ⟨hm, hG.symm, ?_⟩
  simp only [encModel, encSymVal]
  split
  · rename_i e' he'
    rw [he] at he'
    cases he'
    simp only [hG, ↓reduceDIte]
  · rename_i he'
    rw [he] at he'
    cases he'

/-! ## Evaluation of encoded nodes -/

/-- Node `k` of final state `F` evaluates to the goal value `v` of sort `s`. -/
def Ev (c : Ctx) (F : EncState) (ρ : VarEnv (encModel c F dts)) (k : Nat) (s : Srt)
    (v : s.carrier c.sorts.U) : Prop :=
  evalDagNode (F.dag dts) (encModel c F dts) ρ k = some ⟨s.toSmt, Srt.up s v⟩

theorem node_lt32 {F : EncState} (hF : F.Small) {k : Nat} {r : NodeRec}
    (h : F.nodes[k]? = some r) : k < 2 ^ 32 := by
  have := lt_of_getElem? h; have := hF.nodes; unfold sizeBound at this; omega

theorem resolveSort_rec {F : EncState} (hF : F.Small) {s : Srt}
    (hs : Srt.DeclOk F.nU F.bvs s) (hsd : s.dtOk (dts.map (·.slot)) = true) :
    resolveSort (F.dag dts).sorts (UInt32.ofNat (s.sid F.nU F.bvs)).toNat = some s.toSmt := by
  rw [toNat_ofNat32 (Srt.sid_lt hs hF.tab)]
  exact resolveSort_mkSorts hs hF.tab hsd

theorem ev_inline1 {c : Ctx} {F : EncState} (hF : F.Small) (ρ : VarEnv (encModel c F dts))
    {k a : Nat} {op : NodeOp} {s : Srt}
    (hk : F.nodes[k]? = some (mkNodeRec op .inline1 a 0 s F.nU F.bvs))
    (ha : a < k) (hs : Srt.DeclOk F.nU F.bvs s) (hsd : s.dtOk (dts.map (·.slot)) = true)
    {v0 : Σ σ : SmtSort, (encModel c F dts).Val σ}
    (hv0 : evalDagNode (F.dag dts) (encModel c F dts) ρ a = some v0) :
    evalDagNode (F.dag dts) (encModel c F dts) ρ k =
      evalUnaryOp (encModel c F dts) op s.toSmt 0 v0 := by
  have h32 := node_lt32 hF hk
  rw [evalDagNode_inline1 (F.dag dts) _ ρ (n := mkNodeRec op .inline1 a 0 s F.nU F.bvs)
    (resSort := s.toSmt) hk (NodeOp.ofUInt16?_toUInt16 op) (resolveSort_rec hF hs hsd) rfl
    (by simp only [mkNodeRec, toNat_ofNat32 (show a < 2 ^ 32 by omega)]; exact ha)]
  simp only [mkNodeRec, toNat_ofNat32 (show a < 2 ^ 32 by omega), hv0]
  rfl

theorem ev_inline2 {c : Ctx} {F : EncState} (hF : F.Small) (ρ : VarEnv (encModel c F dts))
    {k a b : Nat} {op : NodeOp} {s : Srt}
    (hk : F.nodes[k]? = some (mkNodeRec op .inline2 a b s F.nU F.bvs))
    (ha : a < k) (hb : b < k) (hs : Srt.DeclOk F.nU F.bvs s)
    (hsd : s.dtOk (dts.map (·.slot)) = true) (hidx : isIndexedInline2Op op = false)
    {v0 v1 : Σ σ : SmtSort, (encModel c F dts).Val σ}
    (hv0 : evalDagNode (F.dag dts) (encModel c F dts) ρ a = some v0)
    (hv1 : evalDagNode (F.dag dts) (encModel c F dts) ρ b = some v1) :
    evalDagNode (F.dag dts) (encModel c F dts) ρ k = evalBinaryOp (encModel c F dts) op v0 v1 := by
  have h32 := node_lt32 hF hk
  rw [evalDagNode_inline2 (F.dag dts) _ ρ (n := mkNodeRec op .inline2 a b s F.nU F.bvs)
    (resSort := s.toSmt) hk (NodeOp.ofUInt16?_toUInt16 op) (resolveSort_rec hF hs hsd) rfl
    (by simp only [mkNodeRec, toNat_ofNat32 (show a < 2 ^ 32 by omega)]; exact ha)
    (by simp only [mkNodeRec, toNat_ofNat32 (show b < 2 ^ 32 by omega)]; exact hb) hidx]
  simp only [mkNodeRec, toNat_ofNat32 (show a < 2 ^ 32 by omega),
    toNat_ofNat32 (show b < 2 ^ 32 by omega), hv0, hv1]

theorem symKind_ne_varSym (dts : List DtSpec) (src : SymSrc) :
    (symKind dts src == .varSym) = false := by
  cases src <;> simp only [symKind] <;> (try split) <;> (try split) <;> rfl

theorem ev_symRef {c : Ctx} {F : EncState} (hF : F.Small) (hi : F.Inv)
    (ρ : VarEnv (encModel c F dts)) {k m : Nat} {e : SymEntry} {s : Srt}
    (hk : F.nodes[k]? = some (mkNodeRec .symRef .symRef m 0 s F.nU F.bvs))
    (he : F.syms[m]? = some e) (hargs : e.sig.args = []) (hret : e.sig.ret = s)
    (hd : e.sig.dtOk (dts.map (·.slot)) = true) :
    evalDagNode (F.dag dts) (encModel c F dts) ρ k = evalSymApply (encModel c F dts) m [] := by
  obtain ⟨hdecl, off, hrec, -⟩ := hi.syms m e he
  have hm : m < 2 ^ 32 := by
    have := lt_of_getElem? he; have := hF.syms; unfold sizeBound at this; omega
  have hs : Srt.DeclOk F.nU F.bvs s := hret ▸ FnSig.declOk_ret hdecl
  have hsd : s.dtOk (dts.map (·.slot)) = true := hret ▸ FnSig.dtOk_ret hd
  have := evalDagNode_symRef_fun (F.dag dts) (encModel c F dts) ρ
    (n := mkNodeRec .symRef .symRef m 0 s F.nU F.bvs)
    (sr := e.wireRec dts) (resSort := s.toSmt) hk
    (NodeOp.ofUInt16?_toUInt16 .symRef) (resolveSort_rec hF hs hsd)
    rfl rfl (by simp [dag_syms_getElem?, mkNodeRec, toNat_ofNat32 hm, he])
    (by simp only [SymEntry.wireRec]; rw [hrec, hargs]; rfl)
    (by simp only [SymEntry.wireRec]; rw [hrec, hret]; rfl) (symKind_ne_varSym _ _)
  rw [this]
  simp only [mkNodeRec, toNat_ofNat32 hm]

/-- Unfolding of `evalDagNode` on a `symApp` node with pool segment `[m, ids…]`. -/
theorem ev_symApp {c : Ctx} {F : EncState} (hF : F.Small) (ρ : VarEnv (encModel c F dts))
    {k off m : Nat} {ids : List Nat} {s : Srt}
    (hk : F.nodes[k]? = some (mkNodeRec .symApp .symApp off (ids.length + 1) s F.nU F.bvs))
    (hseg : Seg F.pool off (UInt32.ofNat m :: ids.map UInt32.ofNat)) (hids : ∀ x ∈ ids, x < k)
    (hs : Srt.DeclOk F.nU F.bvs s) (hsd : s.dtOk (dts.map (·.slot)) = true) (hm : m < 2 ^ 32) :
    evalDagNode (F.dag dts) (encModel c F dts) ρ k =
      evalSymApply (encModel c F dts) m
        (ids.map fun x => evalDagNode (F.dag dts) (encModel c F dts) ρ x) := by
  have hb := hseg.bound
  simp only [reduceCtorEq, List.length_cons, List.length_map, false_or] at hb
  have hp := hF.pool
  have hk32 := node_lt32 hF hk
  unfold sizeBound at hp
  have hext := Seg.extract hseg.2
  simp only [List.length_map] at hext
  conv => lhs; unfold evalDagNode
  simp only [EncState.dag] at hk ⊢
  simp only [hk, mkNodeRec, NodeOp.ofUInt16?_toUInt16, toNat_ofNat32 (Srt.sid_lt hs hF.tab),
    resolveSort_mkSorts hs hF.tab hsd,
    toNat_ofNat32 (show off < 2 ^ 32 by omega),
    toNat_ofNat32 (show ids.length + 1 < 2 ^ 32 by omega),
    show off + (ids.length + 1) = off + 1 + ids.length by omega, hext]
  simp only [show 1 ≤ ids.length + 1 by omega, show off + 1 + ids.length ≤ F.pool.size by omega,
    decide_true, Bool.and_self, ↓reduceIte,
    Array.getD_eq_getD_getElem?, hseg.1, Option.getD_some, toNat_ofNat32 hm, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  have := hids x hx
  simp [toNat_ofNat32 (show x < 2 ^ 32 by omega), this]

/-- Unfolding of `evalDagNode` on a pooled `ite` node with pool segment `[p, a, b]`. -/
theorem ev_ite {c : Ctx} {F : EncState} (hF : F.Small) (ρ : VarEnv (encModel c F dts))
    {k off p a b : Nat} {s : Srt}
    (hk : F.nodes[k]? = some (mkNodeRec .ite .pooled off 3 s F.nU F.bvs))
    (hseg : Seg F.pool off [UInt32.ofNat p, UInt32.ofNat a, UInt32.ofNat b])
    (hp : p < k) (ha : a < k) (hb : b < k) (hs : Srt.DeclOk F.nU F.bvs s)
    (hsd : s.dtOk (dts.map (·.slot)) = true) :
    evalDagNode (F.dag dts) (encModel c F dts) ρ k =
      evalPooledOp (F.dag dts) (encModel c F dts) .ite s.toSmt [p, a, b]
        [evalDagNode (F.dag dts) (encModel c F dts) ρ p,
          evalDagNode (F.dag dts) (encModel c F dts) ρ a,
          evalDagNode (F.dag dts) (encModel c F dts) ρ b] := by
  have hbd := hseg.bound
  simp only [reduceCtorEq, List.length_cons, List.length_nil, false_or] at hbd
  have hpool := hF.pool
  have hk32 := node_lt32 hF hk
  unfold sizeBound at hpool
  have hext := Seg.extract hseg
  simp only [List.length_cons, List.length_nil] at hext
  conv => lhs; unfold evalDagNode
  simp only [EncState.dag] at hk ⊢
  simp only [hk, mkNodeRec, NodeOp.ofUInt16?_toUInt16, toNat_ofNat32 (Srt.sid_lt hs hF.tab),
    resolveSort_mkSorts hs hF.tab hsd, toNat_ofNat32 (show off < 2 ^ 32 by omega),
    toNat_ofNat32 (show (3 : Nat) < 2 ^ 32 by omega), hext]
  simp only [show off + 3 ≤ F.pool.size by omega, ↓reduceIte, List.map_cons, List.map_nil,
    toNat_ofNat32 (show p < 2 ^ 32 by omega), toNat_ofNat32 (show a < 2 ^ 32 by omega),
    toNat_ofNat32 (show b < 2 ^ 32 by omega), hp, ha, hb, ↓reduceDIte]

theorem decodeLimbsNat_limbsOf {lits : Array UInt64} :
    ∀ {fuel n off : Nat} {ls : List UInt64}, limbsOf fuel n = some ls → Seg lits off ls →
      decodeLimbsNat lits off ls.length = n
  | 0, n, _, ls, h, _ => by
    simp only [limbsOf] at h
    split at h
    · cases h; simp [decodeLimbsNat, *]
    · cases h
  | fuel + 1, n, off, ls, h, hseg => by
    simp only [limbsOf] at h
    split at h
    · cases h; simp [decodeLimbsNat, *]
    · obtain ⟨ls', h', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := hseg
      simp only [List.length_cons, decodeLimbsNat, Array.getD_eq_getD_getElem?, h1,
        Option.getD_some, decodeLimbsNat_limbsOf h' h2]
      rw [UInt64.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))]
      exact Nat.mod_add_div n _

theorem fixedLimbsLE_length : ∀ (cnt n : Nat), (fixedLimbsLE cnt n).length = cnt
  | 0, _ => rfl
  | cnt + 1, n => by simp [fixedLimbsLE, fixedLimbsLE_length cnt]

theorem decodeLimbsNat_fixedLimbsLE {lits : Array UInt64} :
    ∀ {cnt n off : Nat}, n < 2 ^ (64 * cnt) → Seg lits off (fixedLimbsLE cnt n) →
      decodeLimbsNat lits off cnt = n
  | 0, n, _, hn, _ => by
    have : n = 0 := by simpa using hn
    subst this; rfl
  | cnt + 1, n, off, hn, ⟨h1, h2⟩ => by
    have hpow : 2 ^ (64 * (cnt + 1)) = 2 ^ 64 * 2 ^ (64 * cnt) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hdiv : n / 2 ^ 64 < 2 ^ (64 * cnt) :=
      Nat.div_lt_of_lt_mul (by rwa [← hpow])
    simp only [decodeLimbsNat, Array.getD_eq_getD_getElem?, h1, Option.getD_some,
      decodeLimbsNat_fixedLimbsLE hdiv h2]
    rw [UInt64.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))]
    exact Nat.mod_add_div n _

theorem declOk_bool (nU : Nat) (bvs : List Nat) : Srt.DeclOk nU bvs .bool :=
  ⟨Nat.zero_le _, rfl⟩

theorem declOk_int (nU : Nat) (bvs : List Nat) : Srt.DeclOk nU bvs .int :=
  ⟨Nat.zero_le _, rfl⟩

theorem ev_intLit {c : Ctx} {F : EncState} (hF : F.Small) (ρ : VarEnv (encModel c F dts))
    {k off : Nat} {z : Int} {ls : List UInt64}
    (hk : F.nodes[k]? = some
      (mkNodeRec (if z < 0 then .intNeg else .intPos) .literal off ls.length .int F.nU F.bvs))
    (hl : limbsOf maxLimbs z.natAbs = some ls) (hseg : Seg F.lits off ls)
    (hoff : off ≤ F.lits.size) :
    Ev c F ρ k .int z := by
  have hb := hseg.bound
  have hlits := hF.lits
  unfold sizeBound at hlits
  have hlen : ls.length < 2 ^ 32 := by
    rcases hb with h | h
    · simp [h]
    · omega
  have hdec := decodeLimbsNat_limbsOf hl hseg
  unfold Ev
  conv => lhs; unfold evalDagNode
  simp only [EncState.dag] at hk ⊢
  have hsort := resolveSort_mkSorts (declOk_int F.nU F.bvs) hF.tab (ds := (dts.map (·.slot))) rfl
  simp only [hk, mkNodeRec, NodeOp.ofUInt16?_toUInt16, toNat_ofNat32 (show off < 2 ^ 32 by omega),
    toNat_ofNat32 hlen, hdec, toNat_ofNat32 (Srt.sid_lt (declOk_int F.nU F.bvs) hF.tab),
    hsort, Srt.toSmt, show off + ls.length ≤ F.lits.size by rcases hb with h | h <;> simp_all,
    ↓reduceIte]
  by_cases hz : z < 0
  · simp only [hz, ↓reduceIte, show 0 < z.natAbs by omega]
    rw [show -(z.natAbs : Int) = z by omega]; rfl
  · simp only [hz, ↓reduceIte]
    rw [show (z.natAbs : Int) = z by omega]; rfl

theorem ev_bvLit {c : Ctx} {F : EncState} (hF : F.Small) (ρ : VarEnv (encModel c F dts))
    {k off w val : Nat}
    (hk : F.nodes[k]? = some
      (mkNodeRec .bvLit .literal off ((w + 63) / 64) (.bv w) F.nU F.bvs))
    (hs : Srt.DeclOk F.nU F.bvs (.bv w))
    (hseg : Seg F.lits off (fixedLimbsLE ((w + 63) / 64) (val % 2 ^ w)))
    (hoff : off ≤ F.lits.size) :
    Ev c F ρ k (.bv w) (BitVec.ofNat w val) := by
  let cnt := (w + 63) / 64
  have hb := hseg.bound
  rw [fixedLimbsLE_length] at hb
  have hlits := hF.lits
  unfold sizeBound at hlits
  have hcnt32 : (w + 63) / 64 < 2 ^ 32 := by
    rcases hb with h | h
    · have := congrArg List.length h
      rw [fixedLimbsLE_length, List.length_nil] at this
      omega
    · omega
  have hmodLt : val % 2 ^ w < 2 ^ (64 * cnt) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
      (Nat.pow_le_pow_right (by decide) (by dsimp [cnt]; omega))
  have hdec := decodeLimbsNat_fixedLimbsLE hmodLt hseg
  have hleSz : off + (w + 63) / 64 ≤ F.lits.size := by
    rcases hb with h | h
    · have := congrArg List.length h
      rw [fixedLimbsLE_length, List.length_nil] at this
      omega
    · exact h
  have hoff32 : off < 2 ^ 32 := by omega
  have hev := evalDagNode_bvLit (F.dag dts) (encModel c F dts) ρ hk
    (NodeOp.ofUInt16?_toUInt16 .bvLit) (resolveSort_rec hF hs rfl) rfl
    (by simp only [EncState.dag, mkNodeRec, toNat_ofNat32 hoff32, toNat_ofNat32 hcnt32]
        exact hleSz)
  unfold Ev
  rw [hev]
  simp only [EncState.dag, mkNodeRec, toNat_ofNat32 hoff32, toNat_ofNat32 hcnt32]
  rw [hdec]
  have hbvEq : BitVec.ofNat w (val % 2 ^ w) = BitVec.ofNat w val := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [hbvEq]; rfl

theorem size_le {α : Type} {a b : Array α} (h : a.toList <+: b.toList) : a.size ≤ b.size := by
  simpa using h.length_le

theorem buildArgsVal?_cons {sig : Sig} {M : Model sig} {σ : SmtSort} {σs : List SmtSort}
    {v : Option (Σ σ : SmtSort, M.Val σ)} {vs : List (Option (Σ σ : SmtSort, M.Val σ))}
    {x : M.Val σ} {xs : M.Args σs} (hv : v = some ⟨σ, x⟩) (hvs : buildArgsVal? σs vs = some xs) :
    buildArgsVal? (σ :: σs) (v :: vs) = some (.cons x xs) := by
  subst hv
  simp [buildArgsVal?, castVal?, hvs]

theorem evalBinaryOp_eq {sig : Sig} (M : Model sig) (σ : SmtSort) (x y : M.Val σ) :
    evalBinaryOp M .eq ⟨σ, x⟩ ⟨σ, y⟩ = some ⟨.bool, x = y⟩ := by
  unfold evalBinaryOp
  simp only [↓reduceDIte]
  rfl

theorem init_node {F : EncState} (hi : F.Inv) {k : Nat} {r : NodeRec}
    (h : initNodes[k]? = some r) : F.nodes[k]? = some r := by
  rw [← Array.getElem?_toList]
  obtain ⟨t, ht⟩ := hi.init
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem ev_tt {c : Ctx} {F : EncState} (hi : F.Inv) (hF : F.Small) (ρ : VarEnv (encModel c F dts)) :
    Ev c F ρ 0 .bool True :=
  evalDagNode_boolTrue (F.dag dts) _ ρ (n := mkNodeRec .boolTrue .inline0 0 0 .bool)
    (init_node hi rfl) (NodeOp.ofUInt16?_toUInt16 .boolTrue) rfl
    (resolveSort_rec hF (declOk_bool F.nU F.bvs) rfl)

theorem ev_ff {c : Ctx} {F : EncState} (hi : F.Inv) (hF : F.Small) (ρ : VarEnv (encModel c F dts)) :
    Ev c F ρ 1 .bool False :=
  evalDagNode_boolFalse (F.dag dts) _ ρ (n := mkNodeRec .boolFalse .inline0 0 0 .bool)
    (init_node hi rfl) (NodeOp.ofUInt16?_toUInt16 .boolFalse) rfl
    (resolveSort_rec hF (declOk_bool F.nU F.bvs) rfl)

/-! ## Encoder steps -/

theorem prefix_reverse_cons {α : Type} (x : α) (l : List α) :
    l.reverse.toArray.toList <+: (x :: l).reverse.toArray.toList := by
  simp

theorem prefix_foldl_cons {α β : Type} (f : α → β) (l : List α) (acc : List β) :
    acc.reverse.toArray.toList <+:
      (l.foldl (fun acc x => f x :: acc) acc).reverse.toArray.toList := by
  simp

theorem length_foldl_cons {α β : Type} (f : α → β) (l : List α) (acc : List β) :
    (l.foldl (fun acc x => f x :: acc) acc).length = acc.length + l.length := by
  rw [← List.length_reverse, foldl_cons_reverse]
  simp

theorem seg_foldl_cons {α β : Type} (f : α → β) (l : List α) (acc : List β) :
    Seg (l.foldl (fun acc x => f x :: acc) acc).reverse.toArray acc.length (l.map f) := by
  have := Seg.append acc.reverse.toArray (l.map f) []
  simpa [foldl_cons_reverse] using this

theorem push_spec {st st' : EncState} {r : NodeRec} (hi : st.Inv) (h : st.push r = some st') :
    st'.Inv ∧ st.Le st' ∧ st'.syms = st.syms ∧ st'.nodes[st.nodes.size]? = some r ∧
      st'.nodes.size = st.nodes.size + 1 ∧ st'.nSyms = st.nSyms ∧ st'.nU = st.nU ∧
      st'.bvs = st.bvs ∧ st'.mls = st.mls ∧ st'.mi = st.mi := by
  obtain ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ := st
  simp only [EncState.push, withNat_eq] at h
  split at h
  · rename_i hb
    cases h
    obtain ⟨hsy, hin, h1, h2, h3, h4, b1, b2, b3, b4⟩ := hi
    have hn := prefix_reverse_cons r ns
    refine ⟨⟨hsy, hin.trans hn, h1, by simp only [List.length_cons] at h2 ⊢; omega, h3, h4, b1,
      hb, b3, b4⟩, ⟨List.prefix_refl _, hn, List.prefix_refl _, List.prefix_refl _, rfl, rfl⟩,
      rfl, by simp [EncState.nodes], by simp [EncState.nodes], rfl, rfl, rfl, rfl, rfl⟩
  · cases h

theorem addSym_spec {st st' : EncState} {src : SymSrc} {sig : FnSig} (hi : st.Inv)
    (hdecl : FnSig.DeclOk st.nU st.bvs sig) (h : st.addSym src sig = some st') :
    st'.Inv ∧ st.Le st' ∧ st'.nodes = st.nodes ∧ st'.nU = st.nU ∧ st'.bvs = st.bvs ∧
      st'.mls = st.mls ∧ st'.mi = st.mi ∧ st'.syms.size = st.syms.size + 1 ∧
      ∃ r, st'.syms[st.syms.size]? = some ⟨src, sig, r⟩ := by
  obtain ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ := st
  simp only [EncState.addSym, withNat_eq] at h
  split at h
  · rename_i hb
    cases h
    obtain ⟨hsy, hin, h1, h2, h3, h4, b1, b2, b3, b4⟩ := hi
    dsimp only at h1 h2 h3 h4 hdecl
    let e0 : SymEntry := ⟨src, sig, ⟨UInt32.ofNat nsy, .funSym, UInt32.ofNat sig.args.length,
      UInt32.ofNat (sig.ret.sid nU bvs), UInt32.ofNat np⟩⟩
    have hle : EncState.Le ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩
        ⟨e0 :: sy, nsy + 1, ns, nn,
          sig.args.foldl (fun po s => UInt32.ofNat (s.sid nU bvs) :: po) po,
          np + sig.args.length, li, nl, nU, bvs, mls, mi⟩ :=
      ⟨prefix_reverse_cons e0 sy, List.prefix_refl _, prefix_foldl_cons _ sig.args po,
        List.prefix_refl _, rfl, rfl⟩
    refine ⟨⟨fun m e he => ?_, hin, by dsimp only; simp only [List.length_cons]; omega, h2,
      by dsimp only; rw [length_foldl_cons]; omega,
      h4, hb.1, b2, hb.2, b4⟩, hle, rfl, rfl, rfl, rfl, rfl,
      by simp [EncState.syms], _, by simp [EncState.syms]; rfl⟩
    rw [syms_getElem?, List.reverse_cons] at he
    rcases Nat.lt_or_ge m sy.length with hm | hm
    · rw [List.getElem?_append_left (by simpa using hm)] at he
      exact (hsy m e (by rw [syms_getElem?]; exact he)).mono hle
    · rw [List.getElem?_append_right (by simpa using hm)] at he
      have hm' : m = sy.length ∧ e0 = e := by
        simp only [List.length_reverse, List.getElem?_singleton] at he
        split at he
        · exact ⟨by omega, by cases he; rfl⟩
        · cases he
      obtain ⟨rfl, rfl⟩ := hm'
      refine ⟨hdecl, np, by rw [← h1], ?_⟩
      show Seg (sig.args.foldl (fun po s => UInt32.ofNat (s.sid nU bvs) :: po) po).reverse.toArray
        np _
      rw [h3]
      exact seg_foldl_cons _ sig.args po
  · cases h

theorem pushApp_spec {st st' : EncState} {m : Nat} {ids : List Nat} {s : Srt} (hi : st.Inv)
    (h : st.pushApp m ids s = some st') :
    st'.Inv ∧ st.Le st' ∧ st'.syms = st.syms ∧
      st'.nodes[st.nodes.size]? =
        some (mkNodeRec .symApp .symApp st.pool.size (ids.length + 1) s st.nU st.bvs) ∧
      Seg st'.pool st.pool.size (UInt32.ofNat m :: ids.map UInt32.ofNat) ∧
      st'.nodes.size = st.nodes.size + 1 ∧ st'.nU = st.nU ∧ st'.bvs = st.bvs ∧
      st'.mls = st.mls ∧ st'.mi = st.mi := by
  obtain ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ := st
  simp only [EncState.pushApp, withNat_eq] at h
  split at h
  · rename_i hb
    obtain ⟨hsy, hin, h1, h2, h3, h4, b1, b2, b3, b4⟩ := hi
    dsimp only at h1 h2 h3 h4
    let st1 : EncState := ⟨sy, nsy, ns, nn, (m :: ids).foldl (fun po i => UInt32.ofNat i :: po) po,
      np + (ids.length + 1), li, nl, nU, bvs, mls, mi⟩
    have hle : EncState.Le ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ st1 :=
      ⟨List.prefix_refl _, List.prefix_refl _, prefix_foldl_cons _ (m :: ids) po,
        List.prefix_refl _, rfl, rfl⟩
    have hi1 : st1.Inv :=
      ⟨fun m e he => (hsy m e he).mono hle, hin, h1, h2,
        by dsimp only [st1]; rw [length_foldl_cons]; simp only [List.length_cons]; omega, h4, b1,
        b2, hb, b4⟩
    obtain ⟨i2, l2, hs2, hn2, hsz2, -, hu2, hbv2, hm2, hi2⟩ := push_spec hi1 h
    refine ⟨i2, hle.trans l2, hs2, ?_, ?_, hsz2, hu2, hbv2, hm2, hi2⟩
    · rw [EncState.size_pool]; dsimp only; rw [← h3]; exact hn2
    · rw [EncState.size_pool]; dsimp only
      exact Seg.mono l2.pool (seg_foldl_cons UInt32.ofNat (m :: ids) po)
  · cases h

theorem pushPooled_spec {st st' : EncState} {op : NodeOp} {ids : List Nat} {s : Srt}
    (hi : st.Inv) (h : st.pushPooled op ids s = some st') :
    st'.Inv ∧ st.Le st' ∧ st'.syms = st.syms ∧
      st'.nodes[st.nodes.size]? =
        some (mkNodeRec op .pooled st.pool.size ids.length s st.nU st.bvs) ∧
      Seg st'.pool st.pool.size (ids.map UInt32.ofNat) ∧
      st'.nodes.size = st.nodes.size + 1 ∧ st'.nU = st.nU ∧ st'.bvs = st.bvs ∧
      st'.mls = st.mls ∧ st'.mi = st.mi := by
  obtain ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ := st
  simp only [EncState.pushPooled, withNat_eq] at h
  split at h
  · rename_i hb
    obtain ⟨hsy, hin, h1, h2, h3, h4, b1, b2, b3, b4⟩ := hi
    dsimp only at h1 h2 h3 h4
    let st1 : EncState := ⟨sy, nsy, ns, nn, ids.foldl (fun po i => UInt32.ofNat i :: po) po,
      np + ids.length, li, nl, nU, bvs, mls, mi⟩
    have hle : EncState.Le ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ st1 :=
      ⟨List.prefix_refl _, List.prefix_refl _, prefix_foldl_cons _ ids po,
        List.prefix_refl _, rfl, rfl⟩
    have hi1 : st1.Inv :=
      ⟨fun m e he => (hsy m e he).mono hle, hin, h1, h2,
        by dsimp only [st1]; rw [length_foldl_cons]; omega, h4, b1, b2, hb, b4⟩
    obtain ⟨i2, l2, hs2, hn2, hsz2, -, hu2, hbv2, hm2, hi2⟩ := push_spec hi1 h
    refine ⟨i2, hle.trans l2, hs2, ?_, ?_, hsz2, hu2, hbv2, hm2, hi2⟩
    · rw [EncState.size_pool]; dsimp only; rw [← h3]; exact hn2
    · rw [EncState.size_pool]; dsimp only
      exact Seg.mono l2.pool (seg_foldl_cons UInt32.ofNat ids po)
  · cases h

theorem pushLit_spec {st st' : EncState} {z : Int} (hi : st.Inv) (h : st.pushLit z = some st') :
    st'.Inv ∧ st.Le st' ∧ st'.syms = st.syms ∧ st'.nodes.size = st.nodes.size + 1 ∧
      st'.nU = st.nU ∧ st'.bvs = st.bvs ∧ st'.mls = st.mls ∧ st'.mi = st.mi ∧
      ∀ (c : Ctx) (F : EncState), st'.Le F → F.Small → ∀ ρ : VarEnv (encModel c F dts),
        Ev c F ρ st.nodes.size .int z := by
  obtain ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ := st
  simp only [EncState.pushLit] at h
  split at h
  · rename_i ls hl
    rw [withNat_eq] at h
    split at h
    · rename_i hb
      obtain ⟨hsy, hin, h1, h2, h3, h4, b1, b2, b3, b4⟩ := hi
      dsimp only at h1 h2 h3 h4
      let st1 : EncState := ⟨sy, nsy, ns, nn, po, np, ls.foldl (fun li l => l :: li) li,
        nl + ls.length, nU, bvs, mls, mi⟩
      have hle : EncState.Le ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ st1 :=
        ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
          prefix_foldl_cons (fun l => l) ls li, rfl, rfl⟩
      have hi1 : st1.Inv :=
        ⟨hsy, hin, h1, h2, h3, by dsimp only [st1]; rw [length_foldl_cons (fun l => l)]; omega, b1,
          b2, b3, hb⟩
      obtain ⟨i2, l2, hs2, hn2, hsz2, -, hu2, hbv2, hm2, hi2⟩ := push_spec hi1 h
      refine ⟨i2, hle.trans l2, hs2, hsz2, hu2, hbv2, hm2, hi2, fun c F hF hsF ρ => ?_⟩
      have hseg := seg_foldl_cons (fun l : UInt64 => l) ls li
      rw [List.map_id'] at hseg
      refine ev_intLit hsF ρ (getElem?_of_prefix hF.nodes hn2) hl ?_ ?_
      · rw [h4]; exact Seg.mono (l2.trans hF).lits hseg
      · have := size_le (l2.trans hF).lits
        rw [EncState.size_lits] at this
        dsimp only [st1] at this
        rw [length_foldl_cons (fun l => l)] at this
        omega
    · cases h
  · cases h

theorem pushBvLit_spec {st st' : EncState} {w val : Nat} (hi : st.Inv)
    (hs : Srt.DeclOk st.nU st.bvs (.bv w)) (h : st.pushBvLit w val = some st') :
    st'.Inv ∧ st.Le st' ∧ st'.syms = st.syms ∧ st'.nodes.size = st.nodes.size + 1 ∧
      st'.nU = st.nU ∧ st'.bvs = st.bvs ∧ st'.mls = st.mls ∧ st'.mi = st.mi ∧
      ∀ (c : Ctx) (F : EncState), st'.Le F → F.Small →
        ∀ ρ : VarEnv (encModel c F dts), Ev c F ρ st.nodes.size (.bv w) (BitVec.ofNat w val) := by
  obtain ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ := st
  simp only [EncState.pushBvLit] at h
  split at h
  · rw [withNat_eq] at h
    split at h
    · rename_i hb
      obtain ⟨hsy, hin, h1, h2, h3, h4, b1, b2, b3, b4⟩ := hi
      dsimp only at h1 h2 h3 h4 hs
      let cnt := (w + 63) / 64
      let ls := fixedLimbsLE cnt (val % 2 ^ w)
      let st1 : EncState := ⟨sy, nsy, ns, nn, po, np, ls.foldl (fun li l => l :: li) li,
        nl + cnt, nU, bvs, mls, mi⟩
      have hle : EncState.Le ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ st1 :=
        ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
          prefix_foldl_cons (fun l => l) ls li, rfl, rfl⟩
      have hlsLen : ls.length = cnt := fixedLimbsLE_length cnt _
      have hi1 : st1.Inv :=
        ⟨hsy, hin, h1, h2, h3,
          by dsimp only [st1]; rw [length_foldl_cons (fun l => l), hlsLen]; omega,
          b1, b2, b3, hb⟩
      obtain ⟨i2, l2, hs2, hn2, hsz2, -, hu2, hbv2, hm2, hi2⟩ := push_spec hi1 h
      refine ⟨i2, hle.trans l2, hs2, hsz2, hu2, hbv2, hm2, hi2, fun c F hF hsF ρ => ?_⟩
      have hseg := seg_foldl_cons (fun l : UInt64 => l) ls li
      rw [List.map_id'] at hseg
      have hleAll := hle.trans (l2.trans hF)
      have hn2' : F.nodes[st1.nodes.size]? =
          some (mkNodeRec .bvLit .literal nl cnt (.bv w) F.nU F.bvs) := by
        rw [← hleAll.nU, ← hleAll.bvs]
        exact getElem?_of_prefix hF.nodes hn2
      have hsF' : Srt.DeclOk F.nU F.bvs (.bv w) := by
        rw [← hleAll.nU, ← hleAll.bvs]; exact hs
      refine ev_bvLit hsF ρ hn2' hsF' ?_ ?_
      · rw [h4]; exact Seg.mono (l2.trans hF).lits hseg
      · have := size_le (l2.trans hF).lits
        rw [EncState.size_lits] at this
        dsimp only [st1] at this
        rw [length_foldl_cons (fun l => l), hlsLen] at this
        omega
    · cases h
  · cases h

/-! ## Encoding nodes -/

/-- Sundance node `Goal.nid L a` evaluates to the value of goal node `a` in `c`. -/
def GEv (c : Ctx) (F : EncState) (g : Goal) (L a : Nat) : Prop :=
  ∀ ρ : VarEnv (encModel c F g.dts), Ev c F ρ (Goal.nid L a) (g.srts.get a) (c.get a (g.srts.get a))

theorem GEv.at {c : Ctx} {F : EncState} {g : Goal} {L a : Nat} {s : Srt} (h : GEv c F g L a)
    (hs : g.srts.get a = s) (ρ : VarEnv (encModel c F g.dts)) :
    Ev c F ρ (Goal.nid L a) s (c.get a s) := by
  have := h ρ; rw [hs] at this; exact this

theorem child_spec {g : Goal} {k a : Nat} {s : Srt} (h : g.child k s a = true) :
    a < k ∧ g.srts.get a = s := by
  simpa [Goal.child] using h

theorem nid_lt {L a k : Nat} (ha : a < k) (hk : 2 ≤ k) : Goal.nid L a < Goal.nid L k := by
  unfold Goal.nid; split <;> split <;> omega

theorem GEv.of {c : Ctx} {F : EncState} {g : Goal} {L k : Nat} {s : Srt} (hs : g.srts.get k = s)
    (h : ∀ ρ : VarEnv (encModel c F g.dts), Ev c F ρ (Goal.nid L k) s (c.get k s)) :
    GEv c F g L k := by
  unfold GEv; rw [hs]; exact h

theorem children_lt {g : Goal} {k : Nat} :
    ∀ {ss : List Srt} {args : List Nat}, g.children k ss args = true → ∀ a ∈ args, a < k
  | [], [], _ => by simp
  | _ :: _, _ :: _, h => by
    simp only [Goal.children, Bool.and_eq_true] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (child_spec h.1).1
    · exact children_lt h.2 a ha
  | [], _ :: _, h | _ :: _, [], h => by simp [Goal.children] at h

theorem ite_none_eq_some {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α}
    (h : (if p then x else none) = some y) : p ∧ x = some y := by
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

theorem srtsNeed_get : ∀ (a : Lean.RArray Srt) (k : Nat), (a.get k).need ≤ srtsNeed a
  | .leaf _, _ => Nat.le_refl _
  | .branch _ l r, k => by
    have hl := srtsNeed_get l k
    have hr := srtsNeed_get r k
    rw [Lean.RArray.get_eq_getImpl] at hl hr ⊢
    simp only [Lean.RArray.getImpl, srtsNeed]
    split <;> omega

theorem srtsBvOk_get :
    ∀ {bvs : List Nat} {a : Lean.RArray Srt}, srtsBvOk bvs a = true →
      ∀ (k : Nat), (a.get k).bvOk bvs = true
  | _, .leaf _, h, _ => h
  | _, .branch _ l r, h, k => by
    simp only [srtsBvOk, Bool.and_eq_true] at h
    have hl := srtsBvOk_get h.1 k
    have hr := srtsBvOk_get h.2 k
    rw [Lean.RArray.get_eq_getImpl] at hl hr ⊢
    simp only [Lean.RArray.getImpl]
    split <;> assumption

theorem srtsDtOk_get :
    ∀ {ds : List Nat} {a : Lean.RArray Srt}, srtsDtOk ds a = true →
      ∀ (k : Nat), (a.get k).dtOk ds = true
  | _, .leaf _, h, _ => h
  | _, .branch _ l r, h, k => by
    simp only [srtsDtOk, Bool.and_eq_true] at h
    have hl := srtsDtOk_get h.1 k
    have hr := srtsDtOk_get h.2 k
    rw [Lean.RArray.get_eq_getImpl] at hl hr ⊢
    simp only [Lean.RArray.getImpl]
    split <;> assumption

theorem foldl_max_ge_init :
    ∀ (l : List FnSig) (n : Nat), n ≤ l.foldl (fun n sig => max n sig.need) n
  | [], _ => Nat.le_refl _
  | sig :: l, n => Nat.le_trans (Nat.le_max_left n sig.need) (foldl_max_ge_init l _)

theorem foldl_max_ge_mem :
    ∀ {l : List FnSig} (n : Nat) {sig : FnSig}, sig ∈ l →
      sig.need ≤ l.foldl (fun n sig => max n sig.need) n
  | _ :: l, n, _, .head _ => Nat.le_trans (Nat.le_max_right n _) (foldl_max_ge_init l _)
  | a :: l, n, _, .tail _ h => foldl_max_ge_mem (l := l) (max n a.need) h

theorem Goal.need_srt (g : Goal) (k : Nat) : (g.srts.get k).need ≤ g.nU :=
  Nat.le_trans (srtsNeed_get g.srts k) (foldl_max_ge_init _ _)

theorem Goal.need_fun {g : Goal} {sig : FnSig} (hf : sig ∈ g.funs) : sig.need ≤ g.nU :=
  foldl_max_ge_mem _ hf

/-- Facts about the state `st` before node `k` that do not depend on the final state. -/
structure StInv (g : Goal) (L : Nat) (st : EncState) (k : Nat) : Prop where
  inv : st.Inv
  k2 : 2 ≤ k
  size : st.nodes.size = Goal.nid L k
  mls : st.mi + st.mls.length = L + 2
  nU : st.nU = g.nU
  bvs : st.bvs = g.bvWidths
  bvSrt : srtsBvOk g.bvWidths g.srts = true
  funs : ∀ f sig, g.funs[f]? = some sig → ∃ r, st.syms[f]? = some (SymEntry.mk (.fn f) sig r)
  dtSrt : srtsDtOk g.ds g.srts = true
  dtFun : ∀ sig ∈ g.funs, sig.dtOk g.ds = true

/-- In final state `F`, the nodes before `k` and the remaining literal nodes of `st` evaluate to
their values. -/
structure Sem (c : Ctx) (g : Goal) (L : Nat) (F st : EncState) (k : Nat) : Prop where
  prev : ∀ a < k, GEv c F g L a
  lits : ∀ j z, st.mls[j]? = some z → ∀ ρ : VarEnv (encModel c F g.dts), Ev c F ρ (st.mi + j) .int z

/-- Encoding node `k` went from `st` to `st'`. -/
def Step (c : Ctx) (g : Goal) (L : Nat) (st st' : EncState) (k : Nat) : Prop :=
  StInv g L st' (k + 1) ∧ st.Le st' ∧
    ∀ F, st'.Le F → F.Inv → F.Small → Sem c g L F st k → Sem c g L F st' (k + 1)

theorem prev_succ {c : Ctx} {F : EncState} {g : Goal} {L k : Nat}
    (h : ∀ a < k, GEv c F g L a) (hk : GEv c F g L k) : ∀ a < k + 1, GEv c F g L a := by
  intro a ha
  rcases Nat.lt_or_ge a k with h' | h'
  · exact h a h'
  · rw [show a = k by omega]; exact hk

theorem nid_succ {L k : Nat} (hk : 2 ≤ k) : Goal.nid L k + 1 = Goal.nid L (k + 1) := by
  unfold Goal.nid; split <;> split <;> omega

/-- A step that appends one node and keeps the literal nodes. -/
theorem Step.of {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k : Nat} (hs : StInv g L st k)
    (hi : st'.Inv) (hle : st.Le st') (hsz : st'.nodes.size = st.nodes.size + 1)
    (hmls : st'.mls = st.mls) (hmi : st'.mi = st.mi)
    (hev : ∀ F, st'.Le F → F.Inv → F.Small → (∀ a < k, GEv c F g L a) → GEv c F g L k) :
    Step c g L st st' k :=
  ⟨⟨hi, Nat.le_succ_of_le hs.k2, by rw [hsz, hs.size, nid_succ hs.k2],
    by rw [hmls, hmi]; exact hs.mls,
    hle.nU.symm.trans hs.nU, hle.bvs.symm.trans hs.bvs, hs.bvSrt,
    fun f sig hf => (hs.funs f sig hf).imp fun _ hr => getElem?_of_prefix hle.syms hr,
    hs.dtSrt, hs.dtFun⟩, hle,
    fun F hF hiF hsF hsem => ⟨prev_succ hsem.prev (hev F hF hiF hsF hsem.prev),
      by rw [hmls, hmi]; exact hsem.lits⟩⟩

/-- Sort `s` of node `k` is declared in every final state. -/
theorem StInv.declOk {g : Goal} {L : Nat} {st F : EncState} {k : Nat} {s : Srt}
    (hs : StInv g L st k) (hF : st.Le F) (hsk : g.srts.get k = s) :
    Srt.DeclOk F.nU F.bvs s :=
  ⟨by rw [← hF.nU, hs.nU, ← hsk]; exact g.need_srt k,
   by rw [← hF.bvs, hs.bvs, ← hsk]; exact srtsBvOk_get hs.bvSrt k⟩

/-- Sort `s` of node `k` uses the datatype slots of `g` as declared. -/
theorem StInv.dtOk {g : Goal} {L : Nat} {st : EncState} {k : Nat} {s : Srt}
    (hs : StInv g L st k) (hsk : g.srts.get k = s) : s.dtOk (g.dts.map (·.slot)) = true := by
  rw [← hsk]; exact srtsDtOk_get hs.dtSrt k

/-- A step that appends the node `f st.nU st.bvs` of sort `s`. -/
theorem Step.push {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k : Nat} (hs : StInv g L st k)
    {f : Nat → List Nat → NodeRec} {s : Srt} (hsk : g.srts.get k = s)
    (h : st.push (f st.nU st.bvs) = some st')
    (hev : ∀ F, st.Le F → F.Inv → F.Small → (∀ a < k, GEv c F g L a) →
      F.nodes[Goal.nid L k]? = some (f F.nU F.bvs) → Srt.DeclOk F.nU F.bvs s →
      s.dtOk (g.dts.map (·.slot)) = true →
      ∀ ρ : VarEnv (encModel c F g.dts), Ev c F ρ (Goal.nid L k) s (c.get k s)) :
    Step c g L st st' k := by
  obtain ⟨i1, l, -, hnode, hsz, -, -, -, hm, hi⟩ := push_spec hs.inv h
  refine Step.of hs i1 l hsz hm hi fun F hF hiF hsF prev => GEv.of hsk ?_
  have hle := l.trans hF
  refine hev F hle hiF hsF prev ?_ (hs.declOk hle hsk) (hs.dtOk hsk)
  rw [← hs.size, ← hle.nU, ← hle.bvs]; exact getElem?_of_prefix hF.nodes hnode

theorem step_un {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k : Nat}
    (hs : StInv g L st k) {op : NodeOp} {s sa : Srt} {a : Nat} (hsk : g.srts.get k = s)
    (ha : g.child k sa a = true) (h : st.push1 op (Goal.nid L a) s = some st')
    (hval : ∀ F : EncState,
      evalUnaryOp (encModel c F g.dts) op s.toSmt 0 ⟨sa.toSmt, sa.up (c.get a sa)⟩ =
      some ⟨s.toSmt, s.up (c.get k s)⟩) :
    Step c g L st st' k := by
  obtain ⟨ha, hsa⟩ := child_spec ha
  refine Step.push (f := fun nU bvs => mkNodeRec op .inline1 (Goal.nid L a) 0 s nU bvs)
    hs hsk h fun F _ _ hsF prev hr hn hnd ρ => ?_
  rw [Ev, ev_inline1 hsF ρ hr (nid_lt ha hs.k2) hn hnd ((prev a ha).at hsa ρ)]
  exact hval F

theorem step_bin {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k : Nat}
    (hs : StInv g L st k) {op : NodeOp} {s sa sb : Srt} {a b : Nat} (hsk : g.srts.get k = s)
    (ha : g.child k sa a = true) (hb : g.child k sb b = true)
    (hidx : isIndexedInline2Op op = false)
    (h : st.push2 op (Goal.nid L a) (Goal.nid L b) s = some st')
    (hval : ∀ F : EncState, evalBinaryOp (encModel c F g.dts) op ⟨sa.toSmt, sa.up (c.get a sa)⟩
      ⟨sb.toSmt, sb.up (c.get b sb)⟩ = some ⟨s.toSmt, s.up (c.get k s)⟩) :
    Step c g L st st' k := by
  obtain ⟨ha, hsa⟩ := child_spec ha
  obtain ⟨hb, hsb⟩ := child_spec hb
  refine Step.push (f := fun nU bvs => mkNodeRec op .inline2 (Goal.nid L a) (Goal.nid L b) s nU bvs)
    hs hsk h fun F _ _ hsF prev hr hn hnd ρ => ?_
  rw [Ev, ev_inline2 hsF ρ hr (nid_lt ha hs.k2) (nid_lt hb hs.k2) hn hnd hidx
    ((prev a ha).at hsa ρ) ((prev b hb).at hsb ρ)]
  exact hval F

theorem step_bvUn {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k w a : Nat}
    {op : NodeOp} (hs : StInv g L st k)
    (h : encBvUn g L st k op w a = some st')
    (hval : ∀ F : EncState,
      evalUnaryOp (encModel c F g.dts) op (.bv w) 0 ⟨.bv w, c.get a (.bv w)⟩ =
        some ⟨.bv w, c.get k (.bv w)⟩) :
    Step c g L st st' k := by
  obtain ⟨⟨hsk, ha⟩, h⟩ := ite_none_eq_some h
  exact step_un hs hsk ha h hval

theorem step_bvBin {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k w a b : Nat}
    {op : NodeOp} (hs : StInv g L st k) (hidx : isIndexedInline2Op op = false)
    (h : encBvBin g L st k op w a b = some st')
    (hval : ∀ F : EncState,
      evalBinaryOp (encModel c F g.dts) op ⟨.bv w, c.get a (.bv w)⟩ ⟨.bv w, c.get b (.bv w)⟩ =
        some ⟨.bv w, c.get k (.bv w)⟩) :
    Step c g L st st' k := by
  obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
  exact step_bin hs hsk ha hb hidx h hval

theorem step_bvCmp {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k w a b : Nat}
    {op : NodeOp} (hs : StInv g L st k) (hidx : isIndexedInline2Op op = false)
    (h : encBvCmp g L st k op w a b = some st')
    (hval : ∀ F : EncState,
      evalBinaryOp (encModel c F g.dts) op ⟨.bv w, c.get a (.bv w)⟩ ⟨.bv w, c.get b (.bv w)⟩ =
        some ⟨.bool, c.get k .bool⟩) :
    Step c g L st st' k := by
  obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
  exact step_bin hs hsk ha hb hidx h hval

/-- The arguments of an application evaluate to `Ctx.upArgs`. -/
theorem buildArgs_ok {c : Ctx} {F : EncState} {g : Goal} {L k : Nat}
    (prev : ∀ a < k, GEv c F g L a) (ρ : VarEnv (encModel c F g.dts)) :
    ∀ {ss : List Srt} {args : List Nat}, g.children k ss args = true →
      buildArgsVal? (ss.map Srt.toSmt)
        ((args.map (Goal.nid L)).map fun x => evalDagNode (F.dag g.dts) (encModel c F g.dts) ρ x) =
        some (c.upArgs ss args)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Goal.children, Bool.and_eq_true] at h
    obtain ⟨ha, hsa⟩ := child_spec h.1
    simp only [List.map_cons]
    exact buildArgsVal?_cons ((prev _ ha).at hsa ρ) (buildArgs_ok prev ρ h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [Goal.children] at h

theorem funs_getD {g : Goal} {f : Nat} {sig : FnSig} (hf : g.funs[f]? = some sig) :
    g.funs.getD f default = sig := by
  simp [List.getD_eq_getElem?_getD, hf]

theorem step_app0 {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k f : Nat} {sig : FnSig}
    (hs : StInv g L st k) (hf : g.funs[f]? = some sig)
    (hc : g.srts.get k = sig.ret ∧ g.children k sig.args [] = true)
    (hH : c.get k sig.ret = c.applyArgs sig.args [] (c.funVal f sig))
    (h : st.push (mkNodeRec .symRef .symRef f 0 sig.ret st.nU st.bvs) = some st') :
    Step c g L st st' k := by
  obtain ⟨r, hr⟩ := hs.funs f sig hf
  obtain ⟨sargs, sret⟩ := sig
  cases sargs with
  | cons => simp [Goal.children] at hc
  | nil =>
    refine Step.push (f := fun nU bvs => mkNodeRec .symRef .symRef f 0 sret nU bvs)
      hs hc.1 h fun F hF hiF hsF _ hk _ _ ρ => ?_
    have he := getElem?_of_prefix hF.syms hr
    have hd := hs.dtFun _ (List.mem_of_getElem? hf)
    obtain ⟨hm, hG, hv⟩ := encModel_sym (c := c) hsF hiF he hd
    rw [Ev, ev_symRef hsF hiF ρ hk he rfl rfl hd, evalSymApply_of _ hm hG _ hv (xs := .nil) rfl, hH]
    rfl

theorem step_app {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k f : Nat} {sig : FnSig}
    {args : List Nat} (hs : StInv g L st k) (hf : g.funs[f]? = some sig)
    (hc : g.srts.get k = sig.ret ∧ g.children k sig.args args = true)
    (hH : c.get k sig.ret = c.applyArgs sig.args args (c.funVal f sig))
    (h : st.pushApp f (args.map (Goal.nid L)) sig.ret = some st') :
    Step c g L st st' k := by
  obtain ⟨r, hr⟩ := hs.funs f sig hf
  obtain ⟨i1, l, -, hnode, hseg, hsz, -, -, hm, hi⟩ := pushApp_spec hs.inv h
  refine Step.of hs i1 l hsz hm hi fun F hF hiF hsF prev => GEv.of hc.1 fun ρ => ?_
  have hle := l.trans hF
  have hk : F.nodes[Goal.nid L k]? =
      some (mkNodeRec .symApp .symApp st.pool.size ((args.map (Goal.nid L)).length + 1) sig.ret
        F.nU F.bvs) := by
    rw [← hs.size, ← hle.nU, ← hle.bvs]; exact getElem?_of_prefix hF.nodes hnode
  have he := getElem?_of_prefix hle.syms hr
  have hf32 : f < 2 ^ 32 := by
    have := lt_of_getElem? he; have := hsF.syms; unfold sizeBound at this; omega
  have hids : ∀ x ∈ args.map (Goal.nid L), x < Goal.nid L k := by
    simp only [List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact nid_lt (children_lt hc.2 a ha) hs.k2
  obtain ⟨hm, hG, hv⟩ := encModel_sym (c := c) hsF hiF he (hs.dtFun _ (List.mem_of_getElem? hf))
  rw [Ev, ev_symApp hsF ρ hk (Seg.mono hF.pool hseg) hids (hs.declOk hle hc.1) (hs.dtOk hc.1) hf32,
    evalSymApply_of _ hm hG _ hv (buildArgs_ok prev ρ hc.2)]
  have := FnSig.apply_up (R := Rat) c sig.args args (c.funVal f sig)
  exact congrArg (fun v => (some ⟨sig.ret.toSmt, v⟩ : Option (Σ σ, (encModel c F g.dts).Val σ)))
    (this.trans (congrArg _ hH.symm))

theorem step_atom {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k : Nat} {s : Srt}
    (hs : StInv g L st k) (hsk : g.srts.get k = s)
    (h : (match st.addSym (.atom k) ⟨[], s⟩ with
      | some st' => st'.push (mkNodeRec .symRef .symRef st.nSyms 0 s st.nU st.bvs)
      | none => none) = some st') :
    Step c g L st st' k := by
  split at h
  · rename_i st1 h1
    have hsDecl : FnSig.DeclOk st.nU st.bvs ⟨[], s⟩ := by
      refine ⟨by rw [hs.nU, ← hsk]; exact g.need_srt k, ?_⟩
      simp only [FnSig.bvOk, List.all_nil, Bool.and_true]
      rw [hs.bvs, ← hsk]
      exact srtsBvOk_get hs.bvSrt k
    have hd : FnSig.dtOk (g.dts.map (·.slot)) ⟨[], s⟩ = true := by
      simp only [FnSig.dtOk, List.all_nil, Bool.and_true]
      exact hs.dtOk hsk
    obtain ⟨i1, l1, hn1, -, -, hm1, hi1, -, r, hr⟩ := addSym_spec hs.inv hsDecl h1
    obtain ⟨i2, l2, -, hnode2, hsz2, -, -, -, hm2, hi2⟩ := push_spec i1 h
    refine Step.of hs i2 (l1.trans l2) (by rw [hsz2, hn1]) (hm2.trans hm1)
      (hi2.trans hi1) fun F hF hiF hsF _ => GEv.of hsk fun ρ => ?_
    have hle := l1.trans (l2.trans hF)
    have hk : F.nodes[Goal.nid L k]? =
        some (mkNodeRec .symRef .symRef st.nSyms 0 s F.nU F.bvs) := by
      rw [← hs.size, ← hn1, ← hle.nU, ← hle.bvs]; exact getElem?_of_prefix hF.nodes hnode2
    rw [hs.inv.nSyms, ← EncState.size_syms] at hk
    have he := getElem?_of_prefix (l2.trans hF).syms hr
    obtain ⟨hm, hG, hv⟩ := encModel_sym (c := c) hsF hiF he hd
    rw [Ev, ev_symRef hsF hiF ρ hk he rfl rfl hd, evalSymApply_of _ hm hG _ hv (xs := .nil) rfl]
    rfl
  · cases h

theorem step_mulLit {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k : Nat} {z : Int}
    {a : Nat} (hs : StInv g L st k) (hH : c.get k .int = z * c.get a .int)
    (h : encNode g L st k (.mulLit z a) = some st') :
    Step c g L st st' k := by
  obtain ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls0, mi⟩ := st
  cases mls0 with
  | nil => cases h
  | cons z' mls =>
    simp only [encNode, withNat_eq] at h
    obtain ⟨⟨rfl, hsk, ha⟩, hp⟩ := ite_none_eq_some h
    rw [EncState.push2] at hp
    obtain ⟨ha, hsa⟩ := child_spec ha
    let st1 : EncState := ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi + 1⟩
    have hle1 : EncState.Le ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, z' :: mls, mi⟩ st1 :=
      ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, rfl, rfl⟩
    obtain ⟨hsy, hin, h1, h2, h3, h4, b1, b2, b3, b4⟩ := hs.inv
    obtain ⟨i2, l2, -, hnode, hsz, -, hu2, hbv2, hm2, hi2⟩ :=
      push_spec (st := st1) ⟨hsy, hin, h1, h2, h3, h4, b1, b2, b3, b4⟩ hp
    have hmi : mi < Goal.nid L k := by
      have := hs.mls; have := hs.k2; simp only [List.length_cons] at *
      unfold Goal.nid; split <;> omega
    refine ⟨⟨i2, Nat.le_succ_of_le hs.k2,
      by rw [hsz]; exact (congrArg (· + 1) hs.size).trans (nid_succ hs.k2), ?_,
      hu2.trans hs.nU, hbv2.trans hs.bvs, hs.bvSrt, fun f sig hf =>
        (hs.funs f sig hf).imp fun _ hr => getElem?_of_prefix (hle1.trans l2).syms hr,
      hs.dtSrt, hs.dtFun⟩,
      hle1.trans l2, fun F hF hiF hsF hsem => ⟨prev_succ hsem.prev (GEv.of hsk fun ρ => ?_), ?_⟩⟩
    · have := hs.mls; rw [hm2, hi2]; simp only [List.length_cons] at this
      dsimp only [st1]; omega
    · have hk : F.nodes[Goal.nid L k]? =
          some (mkNodeRec .intMul .inline2 mi (Goal.nid L a) .int F.nU F.bvs) := by
        rw [← hs.size]; exact getElem?_of_prefix hF.nodes hnode
      rw [Ev, ev_inline2 hsF ρ hk hmi (nid_lt ha hs.k2)
        (hs.declOk (hle1.trans (l2.trans hF)) hsk) (hs.dtOk hsk) rfl
        (hsem.lits 0 z' rfl ρ) ((hsem.prev a ha).at hsa ρ), hH]
      rfl
    · intro j y hj ρ
      rw [hm2] at hj
      rw [hi2]
      have := hsem.lits (j + 1) y hj ρ
      dsimp only [st1]
      rwa [show mi + (j + 1) = mi + 1 + j by omega] at this

/-- `smtIte` agrees with the two-implication semantics of `Node.ite`. -/
theorem smtIte_of_guards {α : Type} {P : Prop} {v x y : α} (h₁ : P → v = x) (h₂ : ¬ P → v = y) :
    Ops.Core.smtIte P x y = v := by
  unfold Ops.Core.smtIte
  by_cases hP : P
  · rw [ite_eq_left hP, h₁ hP]
  · rw [ite_eq_right hP, h₂ hP]

theorem step_ite {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k p a b : Nat} {s : Srt}
    (hs : StInv g L st k)
    (hc : g.srts.get k = s ∧ g.child k .bool p = true ∧ g.child k s a = true ∧
      g.child k s b = true)
    (hH : (Node.ite s p a b).Holds c g.funs k)
    (h : st.pushPooled .ite [Goal.nid L p, Goal.nid L a, Goal.nid L b] s = some st') :
    Step c g L st st' k := by
  obtain ⟨hsk, hp, ha, hb⟩ := hc
  obtain ⟨hp, hsp⟩ := child_spec hp
  obtain ⟨ha, hsa⟩ := child_spec ha
  obtain ⟨hb, hsb⟩ := child_spec hb
  obtain ⟨i1, l, -, hnode, hseg, hsz, -, -, hm, hi⟩ := pushPooled_spec hs.inv h
  refine Step.of hs i1 l hsz hm hi fun F hF hiF hsF prev => GEv.of hsk fun ρ => ?_
  have hle := l.trans hF
  have hk : F.nodes[Goal.nid L k]? =
      some (mkNodeRec .ite .pooled st.pool.size 3 s F.nU F.bvs) := by
    rw [← hs.size, ← hle.nU, ← hle.bvs]; exact getElem?_of_prefix hF.nodes hnode
  rw [Ev, ev_ite hsF ρ hk (Seg.mono hF.pool hseg) (nid_lt hp hs.k2) (nid_lt ha hs.k2)
    (nid_lt hb hs.k2) (hs.declOk hle hsk) (hs.dtOk hsk), (prev p hp).at hsp ρ, (prev a ha).at hsa ρ,
    (prev b hb).at hsb ρ]
  simp only [Srt.toSmt, evalPooledOp, ↓reduceDIte]
  exact congrArg (fun v => (some ⟨s.toSmt, v⟩ : Option (Σ σ, (encModel c F g.dts).Val σ)))
    (smtIte_of_guards (fun h => congrArg s.up (hH.1 h)) (fun h => congrArg s.up (hH.2 h)))

theorem encNode_spec {c : Ctx} {g : Goal} {L : Nat} {st st' : EncState} {k : Nat}
    (hs : StInv g L st k) : ∀ {n : Node}, n.Holds c g.funs k → encNode g L st k n = some st' →
      Step c g L st st' k
  | .atom s, _, h => by
    obtain ⟨hsk, h⟩ := ite_none_eq_some h
    exact step_atom hs hsk h
  | .app f args, hH, h => by
    rw [encNode] at h
    split at h
    · rename_i sig hf
      obtain ⟨hc, h⟩ := ite_none_eq_some h
      rw [Node.Holds, funs_getD hf] at hH
      split at h
      · exact step_app0 hs hf hc hH h
      · exact step_app hs hf hc hH h
    · cases h
  | .tt, _, h => by cases h
  | .ff, _, h => by cases h
  | .not a, hH, h => by
    obtain ⟨⟨hsk, ha⟩, h⟩ := ite_none_eq_some h
    exact step_un hs hsk ha h fun _ => by rw [hH]; rfl
  | .and a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    exact step_bin hs hsk ha hb rfl h fun _ => by rw [hH]; rfl
  | .or a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    exact step_bin hs hsk ha hb rfl h fun _ => by rw [hH]; rfl
  | .imp a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    exact step_bin hs hsk ha hb rfl h fun _ => by rw [hH]; rfl
  | .iff a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    refine step_bin hs hsk ha hb rfl h fun _ => ?_
    erw [evalBinaryOp_eq, hH, ← propext eq_iff_iff]
    rfl
  | .eq s a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    refine step_bin hs hsk ha hb rfl h fun F => ?_
    erw [evalBinaryOp_eq, hH]
    exact congrArg (fun P => (some ⟨.bool, P⟩ : Option (Σ σ, (encModel c F g.dts).Val σ)))
      (Srt.up_eq_up (R := Rat) s (c.get a s) (c.get b s))
  | .intLit z, hH, h => by
    obtain ⟨hsk, h⟩ := ite_none_eq_some h
    obtain ⟨i1, l, -, hsz, -, -, hm, hi, hev⟩ := pushLit_spec hs.inv h
    refine Step.of hs i1 l hsz hm hi fun F hF _ hsF _ => GEv.of hsk fun ρ => ?_
    rw [hH, ← hs.size]
    exact hev c F hF hsF ρ
  | .add a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    exact step_bin hs hsk ha hb rfl h fun _ => by rw [hH]; rfl
  | .sub a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    exact step_bin hs hsk ha hb rfl h fun _ => by rw [hH]; rfl
  | .neg a, hH, h => by
    obtain ⟨⟨hsk, ha⟩, h⟩ := ite_none_eq_some h
    exact step_un hs hsk ha h fun _ => by rw [hH]; rfl
  | .mulLit z a, hH, h => step_mulLit hs hH h
  | .le a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    exact step_bin hs hsk ha hb rfl h fun _ => by rw [hH]; rfl
  | .lt a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    exact step_bin hs hsk ha hb rfl h fun _ => by rw [hH]; rfl
  | .bvLit w val, hH, h => by
    obtain ⟨hsk, h⟩ := ite_none_eq_some h
    obtain ⟨i1, l, -, hsz, -, -, hm, hi, hev⟩ :=
      pushBvLit_spec hs.inv (hs.declOk (.refl st) hsk) h
    refine Step.of hs i1 l hsz hm hi fun F hF _ hsF _ => GEv.of hsk fun ρ => ?_
    rw [hH, ← hs.size]
    exact hev c F hF hsF ρ
  | .bvnot w a, hH, h => step_bvUn hs h fun _ => by rw [hH]; rfl
  | .bvneg w a, hH, h => step_bvUn hs h fun _ => by rw [hH]; rfl
  | .bvand w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvor w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvxor w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvadd w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvsub w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvmul w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvudiv w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvurem w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvsdiv w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvsrem w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvsmod w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvshl w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvlshr w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvashr w a b, hH, h =>
    step_bvBin hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvconcat w₁ w₂ a b, hH, h => by
    obtain ⟨⟨hsk, ha, hb⟩, h⟩ := ite_none_eq_some h
    exact step_bin hs hsk ha hb rfl h fun _ => by rw [hH]; rfl
  | .bvult w a b, hH, h =>
    step_bvCmp hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvule w a b, hH, h =>
    step_bvCmp hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvslt w a b, hH, h =>
    step_bvCmp hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .bvsle w a b, hH, h =>
    step_bvCmp hs rfl h fun _ => by unfold evalBinaryOp; simp only [↓reduceDIte]; rw [hH]; rfl
  | .ite s p a b, hH, h => by
    obtain ⟨hc, h⟩ := ite_none_eq_some h
    exact step_ite hs hc hH h

theorem encNodes_spec (c : Ctx) (g : Goal) (L : Nat) :
    ∀ (ns : List Node) (st F : EncState) (k n : Nat), StInv g L st k → NodesHold c g.funs k ns →
      encNodes g L st k ns = some (F, n) →
      n = k + ns.length ∧ StInv g L F n ∧ st.Le F ∧
        ∀ F', F.Le F' → F'.Inv → F'.Small → Sem c g L F' st k → Sem c g L F' F n
  | [], st, F, k, n, hs, _, h => by
    cases h; exact ⟨rfl, hs, .refl _, fun _ _ _ _ h => h⟩
  | m :: ns, st, F, k, n, hs, hH, h => by
    rw [encNodes] at h
    split at h
    · rename_i st1 h1
      obtain ⟨s1, l1, e1⟩ := encNode_spec hs hH.1 h1
      obtain ⟨rfl, s2, l2, e2⟩ := encNodes_spec c g L ns st1 F (k + 1) n s1 hH.2 h
      refine ⟨by simp only [List.length_cons]; omega, s2, l1.trans l2,
        fun F' hF' hi hs' hsem => e2 F' hF' hi hs' (e1 F' (l2.trans hF') hi hs' hsem)⟩
    · cases h

/-! ## The initial state -/

theorem addFuns_spec :
    ∀ (sigs : List FnSig) (st st' : EncState) (f : Nat), st.Inv → st.syms.size = f →
      (∀ sig ∈ sigs, FnSig.DeclOk st.nU st.bvs sig) → st.addFuns f sigs = some st' →
      st'.Inv ∧ st.Le st' ∧ st'.nodes = st.nodes ∧ st'.mls = st.mls ∧ st'.mi = st.mi ∧
        ∀ i sig, sigs[i]? = some sig →
          ∃ r, st'.syms[f + i]? = some (SymEntry.mk (.fn (f + i)) sig r)
  | [], st, st', _, hi, _, _, h => by
    cases h; exact ⟨hi, .refl st, rfl, rfl, rfl, by simp⟩
  | sig :: sigs, st, st', f, hi, hf, hdecl, h => by
    rw [EncState.addFuns] at h
    split at h
    · rename_i st1 h1
      obtain ⟨i1, l1, hn1, hu1, hbv1, hm1, hi1, hsz1, r, hr⟩ :=
        addSym_spec hi (hdecl sig (List.mem_cons_self ..)) h1
      obtain ⟨i2, l2, hn2, hm2, hi2, h2⟩ := addFuns_spec sigs st1 st' (f + 1) i1 (by rw [hsz1, hf])
        (fun s hs => by rw [hu1, hbv1]; exact hdecl s (List.mem_cons_of_mem _ hs)) h
      refine ⟨i2, l1.trans l2, hn2.trans hn1, hm2.trans hm1, hi2.trans hi1, ?_⟩
      rintro (_ | i) sig' h
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨r, getElem?_of_prefix l2.syms (hf ▸ hr)⟩
      · obtain ⟨r', hr'⟩ := h2 i sig' (by simpa using h)
        exact ⟨r', by rw [show f + (i + 1) = f + 1 + i by omega]; exact hr'⟩
    · cases h

theorem addLits_spec (c : Ctx) :
    ∀ (zs : List Int) (st st' : EncState), st.Inv → st.addLits zs = some st' →
      st'.Inv ∧ st.Le st' ∧ st'.syms = st.syms ∧ st'.nodes.size = st.nodes.size + zs.length ∧
        st'.nU = st.nU ∧ st'.bvs = st.bvs ∧ st'.mls = st.mls ∧ st'.mi = st.mi ∧
        ∀ F, st'.Le F → F.Small → ∀ j z, zs[j]? = some z → ∀ ρ : VarEnv (encModel c F dts),
          Ev c F ρ (st.nodes.size + j) .int z
  | [], st, st', hi, h => by
    cases h; exact ⟨hi, .refl st, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
  | z :: zs, st, st', hi, h => by
    rw [EncState.addLits] at h
    split at h
    · rename_i st1 h1
      obtain ⟨i1, l1, hs1, hz1, hu1, hbv1, hm1, hi1, e1⟩ := pushLit_spec hi h1
      obtain ⟨i2, l2, hs2, hz2, hu2, hbv2, hm2, hi2, e2⟩ := addLits_spec c zs st1 st' i1 h
      refine ⟨i2, l1.trans l2, hs2.trans hs1, by rw [hz2, hz1, List.length_cons]; omega,
        hu2.trans hu1, hbv2.trans hbv1, hm2.trans hm1, hi2.trans hi1, ?_⟩
      intro F hF hsF j y hj ρ
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact e1 c F (l2.trans hF) hsF ρ
      | succ j =>
        have := e2 F hF hsF j y (by simpa using hj) ρ
        rwa [hz1, show st.nodes.size + 1 + j = st.nodes.size + (j + 1) by omega] at this
    · cases h

theorem start_spec (c : Ctx) {g : Goal} {mls : List Int} {st : EncState}
    (hBvSrt : srtsBvOk g.bvWidths g.srts = true)
    (hBvFun : ∀ sig ∈ g.funs, sig.bvOk g.bvWidths = true)
    (hDtSrt : srtsDtOk g.ds g.srts = true)
    (hDtFun : ∀ sig ∈ g.funs, sig.dtOk g.ds = true)
    (h : EncState.start g.nU g.funs mls g.bvWidths = some st) :
    StInv g mls.length st 2 ∧
      ∀ F, st.Le F → F.Small → ∀ j z, st.mls[j]? = some z →
        ∀ ρ : VarEnv (encModel c F g.dts), Ev c F ρ (st.mi + j) .int z := by
  unfold EncState.start at h
  split at h
  · rename_i st1 h1
    have hi0 : EncState.Inv
        ⟨[], 0, initNodes.reverse, 2, [], 0, [], 0, g.nU, g.bvWidths, mls, 2⟩ :=
      ⟨fun m e he => by simp [EncState.syms] at he, by simp [EncState.nodes], rfl, rfl, rfl, rfl,
        by simp [sizeBound], by simp [sizeBound], by simp [sizeBound], by simp [sizeBound]⟩
    obtain ⟨i1, l1, hn1, hm1, hi1, hf1⟩ := addFuns_spec g.funs _ st1 0 hi0 rfl
      (fun sig hs => ⟨g.need_fun hs, hBvFun sig hs⟩) h1
    obtain ⟨i2, l2, hs2, hz2, hu2, hbv2, hm2, hi2, e2⟩ := addLits_spec c mls _ st i1 h
    rw [hn1] at hz2 e2
    rw [hm1] at hm2
    rw [hi1] at hi2
    refine ⟨⟨i2, Nat.le_refl _, by rw [hz2]; simp [EncState.nodes, Goal.nid, initNodes],
      by rw [hm2, hi2]; simp; omega, hu2.trans l1.nU.symm, hbv2.trans l1.bvs.symm, hBvSrt,
      fun f sig hf => ?_, hDtSrt, hDtFun⟩, ?_⟩
    · obtain ⟨r, hr⟩ := hf1 f sig hf
      simp only [Nat.zero_add] at hr
      exact ⟨r, getElem?_of_prefix l2.syms hr⟩
    · rw [hm2, hi2]
      exact e2
  · cases h

/-! ## Datatype declarations -/

/-- The semantic declaration of a datatype of a goal. -/
def DtSpec.toDecl (d : DtSpec) : DtDecl :=
  ⟨d.slot, d.ctors.map fun ct => ⟨ct.fn, ct.sels⟩⟩

/-- The datatype side condition of `encode_sound`: at every final encoder state `F` of `g`, the
model `encModel c F g.dts` satisfies the datatype axioms of `g.dts` (see `Goal.DtOk.encDtOk`). -/
def Goal.EncDtOk (g : Goal) (c : Ctx) : Prop :=
  ∀ F : EncState, F.Small → F.Inv →
    (∀ f sig, g.funs[f]? = some sig → ∃ r, F.syms[f]? = some (SymEntry.mk (.fn f) sig r)) →
    g.dtsOk = true →
      DtModelAxioms (dagToSig (F.dag g.dts)) (g.dts.map DtSpec.toDecl) (encModel c F g.dts)

theorem Goal.encDtOk_nil {g : Goal} (c : Ctx) (h : g.dts = []) : g.EncDtOk c := by
  intro F _ _ _ _
  rw [h]
  exact dtModelAxioms_nil _ _

theorem toDecl_toWire {nU : Nat} {bvs ds : List Nat} (ht : BvTabOk nU bvs) :
    ∀ (l : List DtSpec), (∀ d ∈ l, d.slot < nU ∧ d.slot ∈ ds ∧
        ∀ ct ∈ d.ctors, ct.fn < 2 ^ 32 ∧ ∀ s ∈ ct.sels, s < 2 ^ 32) →
      (l.map DtSpec.toWire).filterMap (fun dw =>
        match resolveSort (mkSorts nU bvs ds) dw.sortId.toNat with
        | some (.dt dtId) =>
          some { dtId := dtId
                 ctors := dw.ctors.toList.map fun cw =>
                   { ctorSym := cw.ctorSym.toNat
                     selSyms := cw.selSyms.toList.map UInt32.toNat } }
        | _ => none) = l.map DtSpec.toDecl
  | [], _ => rfl
  | d :: l, h => by
    obtain ⟨hlt, hmem, hct⟩ := h d (List.mem_cons_self ..)
    have hdecl : Srt.DeclOk nU bvs (.dt d.slot) := ⟨by simp only [Srt.need]; omega, rfl⟩
    have hres := resolveSort_mkSorts hdecl ht (ds := ds) (by simpa [Srt.dtOk] using hmem)
    simp only [Srt.sid, Srt.toSmt] at hres
    have h32 : d.slot + 3 < 2 ^ 32 := by have := ht.1; unfold sizeBound at this; omega
    simp only [List.map_cons, List.filterMap_cons, DtSpec.toWire, toNat_ofNat32 h32, hres,
      toDecl_toWire ht l (fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))]
    simp only [List.map_map, DtSpec.toDecl, List.cons.injEq, DtDecl.mk.injEq,
      true_and, and_true]
    refine List.map_congr_left fun ct hct' => ?_
    obtain ⟨hfn, hsel⟩ := hct ct hct'
    simp only [Function.comp, toNat_ofNat32 hfn, DtCtorDecl.mk.injEq, true_and]
    simp only [List.map_map]
    conv => rhs; rw [← List.map_id ct.sels]
    exact List.map_congr_left fun s hs => toNat_ofNat32 (hsel s hs)

/-! ## Soundness -/

theorem RootsHold.mem {c : Ctx} : ∀ {rs : List Nat}, RootsHold c rs → ∀ r ∈ rs, c.get r .bool
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, r, .tail _ hr => RootsHold.mem hs r hr

theorem selsOk_mem {funs : List FnSig} {j : Nat} :
    ∀ {as : List Srt} {ss : List Nat}, selsOk funs j as ss = true →
      ∀ s ∈ ss, ∃ sig, funs[s]? = some sig
  | [], [], _, s, hs => by cases hs
  | _ :: _, _ :: _, h, s, hs => by
    simp only [selsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, h.1⟩
    · exact selsOk_mem h.2 s hs
  | [], _ :: _, h, _, _ => by simp [selsOk] at h
  | _ :: _, [], h, _, _ => by simp [selsOk] at h

/-- If the encoding of `g` succeeds and `g` holds in `c` (with its datatype axioms), then the
problem has a model of its asserts satisfying the datatype axioms of its raw `PROB.DT` table. -/
theorem encode_model {g : Goal} {p : SundanceProb} (h : encode g = some p) (c : Ctx)
    (hc : g.Holds c) (hdt : g.EncDtOk c) :
    ∃ M : Model (probToSig p), DtModelAxioms (probToSig p) (probToDtDeclsRaw p) M ∧
      ∀ tid ∈ p.asserts.toList, evalBoolNode (probToDag p) M (defaultVarEnv M) tid := by
  unfold encode at h
  split at h
  · rename_i rest hnodes
    rw [Goal.Holds, hnodes] at hc
    obtain ⟨⟨h0, h1, hrest⟩, hroots⟩ := hc
    split at h
    · rename_i st0 hst
      dsimp only at h
      split at h
      · rename_i F n hF
        split at h
        · rename_i hok
          cases h
          rw [Bool.and_eq_true] at hok
          obtain ⟨hok, hdts⟩ := hok
          have hdtsOk := hdts
          simp only [Goal.finalOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
          obtain ⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hr⟩, hbvW⟩, hbvSrt⟩, hbvFun⟩, hsz⟩ := hok
          simp only [Goal.dtsOk, Bool.and_eq_true, List.all_eq_true] at hdts
          obtain ⟨⟨⟨⟨⟨hdtSrt, hdtFun⟩, hdecls⟩, -⟩, -⟩, -⟩ := hdts
          obtain ⟨s0, e0⟩ := start_spec c hbvSrt hbvFun hdtSrt hdtFun hst
          have hL : st0.nNodes - 2 = (mulLits rest).length := by
            have := s0.size; rw [s0.inv.nNodes, ← EncState.size_nodes, this]; simp [Goal.nid]
          rw [hL] at hF ⊢
          obtain ⟨rfl, sF, l0, eF⟩ := encNodes_spec c g _ rest st0 F 2 n s0 hrest hF
          have htab : BvTabOk F.nU F.bvs := by
            rw [sF.nU, sF.bvs]; exact ⟨hsz, hbvW⟩
          have hsF : F.Small := sF.inv.small htab
          have hsem := eF F (.refl F) sF.inv hsF ⟨fun a ha => ?_, e0 F l0 hsF⟩
          · refine ⟨encModel c F g.dts, ?_, fun tid htid => ?_⟩
            · have hax := hdt F hsF sF.inv sF.funs hdtsOk
              have hb : ∀ f sig, g.funs[f]? = some sig → f < 2 ^ 32 := fun f sig hf => by
                obtain ⟨r, hr⟩ := sF.funs f sig hf
                have := lt_of_getElem? hr; have := hsF.syms; unfold sizeBound at this; omega
              have hconds : ∀ d ∈ g.dts, d.slot < F.nU ∧ d.slot ∈ g.dts.map (·.slot) ∧
                  ∀ ct ∈ d.ctors, ct.fn < 2 ^ 32 ∧ ∀ s ∈ ct.sels, s < 2 ^ 32 := by
                intro d hd
                obtain ⟨hslot, hcts⟩ := hdecls d hd
                refine ⟨by rw [sF.nU]; exact of_decide_eq_true hslot, ?_, fun ct hct => ?_⟩
                · simp only [List.mem_map]
                  exact ⟨d, hd, rfl⟩
                · have hok := hcts ct hct
                  simp only [CtorSpec.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
                  refine ⟨hb _ _ hok.1, fun s hs => ?_⟩
                  obtain ⟨sig', hs'⟩ := selsOk_mem hok.2 s hs
                  exact hb _ _ hs'
              have hraw : ∀ q : SundanceProb, q.sorts = mkSorts F.nU F.bvs (g.dts.map (·.slot)) →
                  q.dts = (g.dts.map DtSpec.toWire).toArray →
                  probToDtDeclsRaw q = g.dts.map DtSpec.toDecl := by
                intro q hqs hqd
                unfold probToDtDeclsRaw
                rw [hqs, hqd, List.toList_toArray]
                exact toDecl_toWire htab g.dts hconds
              rw [hraw _ rfl rfl]
              exact hax
            · simp only [mkSundanceProb, List.toList_toArray, List.mem_map] at htid
              obtain ⟨r, hrm, rfl⟩ := htid
              obtain ⟨hrl, hrs⟩ := child_spec (hr r hrm)
              have hlt := nid_lt (L := (mulLits rest).length) hrl (by omega)
              rw [← sF.size] at hlt
              have h32 : Goal.nid (mulLits rest).length r < 2 ^ 32 := by
                have := hsF.nodes; unfold sizeBound at this; omega
              have hv := (hsem.prev r hrl).at hrs (defaultVarEnv _)
              unfold evalBoolNode
              rw [toNat_ofNat32 h32]
              erw [hv]
              exact hroots.mem r hrm
          · rcases Nat.lt_or_ge a 1 with ha' | ha'
            · rw [show a = 0 by omega]
              have h0 : c.get 0 .bool = True := h0
              exact GEv.of hs0 fun ρ => by rw [h0]; exact ev_tt sF.inv hsF ρ
            · rw [show a = 1 by omega]
              have h1 : c.get 1 .bool = False := h1
              exact GEv.of hs1 fun ρ => by rw [h1]; exact ev_ff sF.inv hsF ρ
        · cases h
      · cases h
    · cases h
  · cases h

/-- If the encoding of `g` succeeds and `g` holds in `c` (with its datatype axioms), then the
problem is satisfiable. -/
theorem encode_sound {g : Goal} {p : SundanceProb} (h : encode g = some p) (c : Ctx)
    (hc : g.Holds c) (hdt : g.EncDtOk c) : ¬ SundanceUnsat p := by
  obtain ⟨M, hax, has⟩ := encode_model h c hc hdt
  intro hunsat
  refine hunsat M ⟨?_, has⟩
  unfold probToDtDecls
  split
  · exact hax
  · exact dtModelAxioms_nil _ _

/-- `encode_sound` for goals without datatypes. -/
theorem encode_sound_of_nil {g : Goal} {p : SundanceProb} (h : encode g = some p) (c : Ctx)
    (hc : g.Holds c) (hdts : g.dts = []) : ¬ SundanceUnsat p :=
  encode_sound h c hc (Goal.encDtOk_nil c hdts)

end

public section

/-! ## Soundness of mixed `QF_UFLIA` finite-image `usort → Int` lowering -/

/-- Least node index in `[lo, lo + cnt)` whose value at `.usort j` in `c` equals `x`, if any. -/
private noncomputable def findUsortAux (c : Ctx) (j : Nat) (x : c.sorts.U j) :
    Nat → Nat → Option Nat
  | _, 0 => none
  | lo, cnt + 1 =>
    if @decide (c.get lo (.usort j) = x) (Classical.propDecidable _) then some lo
    else findUsortAux c j x (lo + 1) cnt

private theorem findUsortAux_some {c : Ctx} {j : Nat} {x : c.sorts.U j} :
    ∀ {cnt lo k : Nat}, findUsortAux c j x lo cnt = some k →
      k < lo + cnt ∧ c.get k (.usort j) = x
  | 0, _, _, h => by cases h
  | cnt + 1, lo, k, h => by
    unfold findUsortAux at h
    split at h
    · rename_i heq
      cases h
      exact ⟨by omega, @of_decide_eq_true _ (Classical.propDecidable _) heq⟩
    · obtain ⟨hlt, heq⟩ := findUsortAux_some h
      exact ⟨by omega, heq⟩

private theorem findUsortAux_isSome {c : Ctx} {j : Nat} :
    ∀ {cnt lo a : Nat}, lo ≤ a → a < lo + cnt →
      ∃ k, findUsortAux c j (c.get a (.usort j)) lo cnt = some k
  | 0, _, _, _, hhi => absurd hhi (by omega)
  | cnt + 1, lo, a, hlo, hhi => by
    unfold findUsortAux
    split
    · exact ⟨lo, rfl⟩
    · rename_i hne
      have hne' : c.get lo (.usort j) ≠ c.get a (.usort j) :=
        fun h => hne (@decide_eq_true _ (Classical.propDecidable _) h)
      have haGt : lo + 1 ≤ a := by
        rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
        · exact absurd rfl hne'
        · exact hlt
      exact findUsortAux_isSome haGt (by omega)

/-- Finite-image encoding of `c.sorts.U j` into `Int` over the first `N` nodes of `c`. -/
private noncomputable def encU (c : Ctx) (N j : Nat) (x : c.sorts.U j) : Int :=
  match findUsortAux c j x 0 N with
  | some k => Int.ofNat k
  | none => -1

/-- Left inverse of `encU` on node values `< N` (falls back to `c.sorts.dflt j` off-image). -/
private def decU (c : Ctx) (N j : Nat) (z : Int) : c.sorts.U j :=
  if 0 ≤ z ∧ z.toNat < N then c.get z.toNat (.usort j) else c.sorts.dflt j

private theorem decU_encU_on_nodes {c : Ctx} {N j a : Nat} (ha : a < N) :
    decU c N j (encU c N j (c.get a (.usort j))) = c.get a (.usort j) := by
  obtain ⟨k, hk⟩ := findUsortAux_isSome (c := c) (j := j) (Nat.zero_le a) (by omega : a < 0 + N)
  obtain ⟨hkLt, hkEq⟩ := findUsortAux_some hk
  have hkN : k < N := by omega
  have hpos : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
  have htoNat : (Int.ofNat k).toNat = k := rfl
  simp only [encU, hk, decU, hpos, htoNat, hkN, and_self, ↓reduceIte, hkEq]

private theorem encU_inj_on_nodes {c : Ctx} {N j a b : Nat} (ha : a < N) (hb : b < N) :
    (encU c N j (c.get a (.usort j)) = encU c N j (c.get b (.usort j))) ↔
      c.get a (.usort j) = c.get b (.usort j) :=
  ⟨fun h => by
    have := congrArg (decU c N j) h
    rwa [decU_encU_on_nodes ha, decU_encU_on_nodes hb] at this,
   congrArg _⟩

private noncomputable def Srt.upUflia (c : Ctx) (N : Nat) :
    (s : Srt) → s.carrier c.sorts.U → s.lowerUflia.carrier (c.sorts.U)
  | .bool, x => x
  | .int, x => x
  | .usort j, x => encU c N j x
  | .bv _, x => x
  | .dt _, x => x

private def Srt.downUflia (c : Ctx) (N : Nat) :
    (s : Srt) → s.lowerUflia.carrier (c.sorts.U) → s.carrier c.sorts.U
  | .bool, x => x
  | .int, x => x
  | .usort j, x => decU c N j x
  | .bv _, x => x
  | .dt _, x => x

private theorem Srt.downUflia_upUflia_node {c : Ctx} {N a : Nat} (ha : a < N) (s : Srt) :
    Srt.downUflia c N s (Srt.upUflia c N s (c.get a s)) = c.get a s := by
  cases s with
  | bool | int | bv _ | dt _ => rfl
  | usort j => exact decU_encU_on_nodes ha

private theorem Srt.upUflia_eq_node {c : Ctx} {N a b : Nat} (ha : a < N) (hb : b < N) (s : Srt) :
    (Srt.upUflia c N s (c.get a s) = Srt.upUflia c N s (c.get b s)) =
      (c.get a s = c.get b s) := by
  cases s with
  | bool | int | bv _ | dt _ => rfl
  | usort j => exact propext (encU_inj_on_nodes ha hb)

private noncomputable def FnSig.lowerFun (c : Ctx) (N : Nat) :
    (args : List Srt) → (r : Srt) → FnSig.funCarrier c.sorts.U args r →
      FnSig.funCarrier (c.sorts.U) (args.map Srt.lowerUflia) r.lowerUflia
  | [], r, v => Srt.upUflia c N r v
  | s :: ss, r, f => fun x => FnSig.lowerFun c N ss r (f (Srt.downUflia c N s x))

private def mkRArrayRange {α : Type} (f : Nat → α) : Nat → Nat → Lean.RArray α
  | lo, 0 => .leaf (f lo)
  | lo, 1 => .leaf (f lo)
  | lo, n + 2 => .branch (lo + 1) (.leaf (f lo)) (mkRArrayRange f (lo + 1) (n + 1))

private theorem mkRArrayRange_get {α : Type} (f : Nat → α) :
    ∀ (n lo i : Nat), i < n → (mkRArrayRange f lo n).get (lo + i) = f (lo + i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, lo, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | n + 2, lo, 0, _ => by
    rw [Lean.RArray.get_eq_getImpl]
    simp [mkRArrayRange, Lean.RArray.getImpl]
  | n + 2, lo, i + 1, hi => by
    rw [Lean.RArray.get_eq_getImpl]
    unfold mkRArrayRange Lean.RArray.getImpl
    simp only [show ¬ (lo + (i + 1) < lo + 1) by omega, ↓reduceIte, ← Lean.RArray.get_eq_getImpl]
    rw [show lo + (i + 1) = (lo + 1) + i by omega]
    exact mkRArrayRange_get f (n + 1) (lo + 1) i (by omega)

private noncomputable def lowerFunsAux (c : Ctx) (N : Nat) :
    Nat → List FnSig → List (Σ sig : FnSig, sig.Val (c.sorts.U))
  | _, [] => []
  | f, sig :: sigs =>
    ⟨sig.lowerUflia, FnSig.lowerFun c N sig.args sig.ret (c.funVal f sig)⟩ ::
      lowerFunsAux c N (f + 1) sigs

private theorem lowerFunsAux_getElem? (c : Ctx) (N : Nat) :
    ∀ (sigs : List FnSig) (base i : Nat) {sig : FnSig},
      sigs[i]? = some sig →
      (lowerFunsAux c N base sigs)[i]? =
        some ⟨sig.lowerUflia, FnSig.lowerFun c N sig.args sig.ret (c.funVal (base + i) sig)⟩
  | [], _, _, _, h => by simp at h
  | _ :: _, base, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [lowerFunsAux]
  | _ :: sigs, base, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [lowerFunsAux, List.getElem?_cons_succ,
      lowerFunsAux_getElem? c N sigs (base + 1) i h]
    rw [show base + 1 + i = base + (i + 1) by omega]

private noncomputable abbrev Ctx.lowerUfliaCore (g : Goal) (c : Ctx) : Ctx :=
  let N := g.nodes.length
  { sorts := c.sorts
    funs := lowerFunsAux c N 0 g.funs
    vals := mkRArrayRange
      (fun k : Nat =>
        let s := g.srts.get k
        (⟨s.lowerUflia, Srt.upUflia c N s (c.get k s)⟩ : SVal (c.sorts.U)))
      0 N }

/-- Lower `c` to an uninterpreted-sort-free context for `g.lowerUfliaRaw` (identity when
`g.lowerUfliaRaw = g`). -/
private noncomputable def Ctx.lowerUfliaRaw (g : Goal) (c : Ctx) : Ctx :=
  if g.mixUflia && g.dts.isEmpty then c.lowerUfliaCore g else c

private theorem Ctx.get_mk (sorts : UTab) (funs : List (Σ sig : FnSig, sig.Val sorts.U))
    (vals : Lean.RArray (SVal sorts.U)) (k : Nat) (s : Srt) (v : s.carrier sorts.U)
    (h : vals.get k = ⟨s, v⟩) :
    (Ctx.mk sorts funs vals).get k s = v := by
  unfold Ctx.get; rw [h]; simp

private theorem Ctx.funVal_mk (sorts : UTab) (funs : List (Σ sig : FnSig, sig.Val sorts.U))
    (vals : Lean.RArray (SVal sorts.U)) (f : Nat) (sig : FnSig) (v : sig.Val sorts.U)
    (h : funs[f]? = some ⟨sig, v⟩) :
    (Ctx.mk sorts funs vals).funVal f sig = v := by
  unfold Ctx.funVal; rw [h]; simp

private theorem lowerUfliaCore_get {g : Goal} {c : Ctx} {k : Nat} {s : Srt}
    (hk : k < g.nodes.length) (hs : g.srts.get k = s) :
    (c.lowerUfliaCore g).get k s.lowerUflia = Srt.upUflia c g.nodes.length s (c.get k s) := by
  subst hs
  refine Ctx.get_mk _ _ _ k _ _ ?_
  have h := mkRArrayRange_get
    (fun i : Nat => (⟨(g.srts.get i).lowerUflia,
      Srt.upUflia c g.nodes.length (g.srts.get i) (c.get i (g.srts.get i))⟩ : SVal (c.sorts.U)))
    g.nodes.length 0 k hk
  rw [Nat.zero_add] at h
  exact h

private theorem lowerUfliaCore_get_bool {g : Goal} {c : Ctx} {k : Nat}
    (hk : k < g.nodes.length) (hs : g.srts.get k = .bool) :
    (c.lowerUfliaCore g).get k .bool = c.get k .bool :=
  lowerUfliaCore_get hk hs

private theorem lowerUfliaCore_get_int {g : Goal} {c : Ctx} {k : Nat}
    (hk : k < g.nodes.length) (hs : g.srts.get k = .int) :
    (c.lowerUfliaCore g).get k .int = c.get k .int :=
  lowerUfliaCore_get hk hs

private theorem lowerUfliaCore_get_bv {g : Goal} {c : Ctx} {k w : Nat}
    (hk : k < g.nodes.length) (hs : g.srts.get k = .bv w) :
    (c.lowerUfliaCore g).get k (.bv w) = c.get k (.bv w) :=
  lowerUfliaCore_get hk hs

private theorem lowerUfliaCore_funVal {g : Goal} {c : Ctx} {f : Nat} {sig : FnSig}
    (hf : g.funs[f]? = some sig) :
    (c.lowerUfliaCore g).funVal f sig.lowerUflia =
      FnSig.lowerFun c g.nodes.length sig.args sig.ret (c.funVal f sig) := by
  have h := lowerFunsAux_getElem? c g.nodes.length g.funs 0 f hf
  rw [Nat.zero_add] at h
  exact Ctx.funVal_mk _ _ _ f _ _ h

private theorem lowerUfliaCore_applyArgs {g : Goal} {c : Ctx} {k : Nat} {r : Srt}
    (hk : k ≤ g.nodes.length) :
    ∀ (ss : List Srt) (args : List Nat) (fn : FnSig.funCarrier c.sorts.U ss r),
      g.children k ss args = true →
      (c.lowerUfliaCore g).applyArgs (ss.map Srt.lowerUflia) args
        (FnSig.lowerFun c g.nodes.length ss r fn) =
      Srt.upUflia c g.nodes.length r (c.applyArgs ss args fn)
  | [], [], _, _ => rfl
  | s :: ss, a :: as, fn, hch => by
    simp only [Goal.children, Bool.and_eq_true] at hch
    obtain ⟨ha, hsa⟩ := child_spec hch.1
    have haN : a < g.nodes.length := Nat.lt_of_lt_of_le ha hk
    dsimp only [List.map, Ctx.applyArgs, FnSig.lowerFun]
    rw [lowerUfliaCore_get haN hsa, Srt.downUflia_upUflia_node haN s]
    exact lowerUfliaCore_applyArgs hk ss as (fn (c.get a s)) hch.2
  | [], _ :: _, _, hch | _ :: _, [], _, hch => by simp [Goal.children] at hch

private theorem lowerUfliaCore_nodeHolds {g : Goal} {c : Ctx} {k : Nat} {nd : Node}
    (hk : k < g.nodes.length) (hsort : g.nodeSorted k nd = true) (hH : nd.Holds c g.funs k) :
    nd.lowerUflia.Holds (c.lowerUfliaCore g) (g.funs.map FnSig.lowerUflia) k := by
  cases nd with
  | atom s => trivial
  | app f args =>
    simp only [Goal.nodeSorted] at hsort
    cases hf : g.funs[f]? with
    | none => rw [hf] at hsort; cases hsort
    | some sig =>
      rw [hf] at hsort
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort
      have hmap : (g.funs.map FnSig.lowerUflia)[f]? = some sig.lowerUflia := by
        simp [hf]
      have hd1 : g.funs.getD f default = sig := funs_getD hf
      have hd2 : (g.funs.map FnSig.lowerUflia).getD f default = sig.lowerUflia := by
        simp [List.getD_eq_getElem?_getD, hmap]
      dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
      rw [hd1] at hH
      rw [hd2, lowerUfliaCore_funVal hf]
      change (c.lowerUfliaCore g).get k sig.ret.lowerUflia =
        (c.lowerUfliaCore g).applyArgs (sig.args.map Srt.lowerUflia) args
          (FnSig.lowerFun c g.nodes.length sig.args sig.ret (c.funVal f sig))
      rw [lowerUfliaCore_get hk hsort.1,
        lowerUfliaCore_applyArgs (Nat.le_of_lt hk) sig.args args _ hsort.2, hH]
  | tt | ff =>
    simp only [Goal.nodeSorted, decide_eq_true_eq] at hsort
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsort, hH]
  | not a =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨ha, hsa⟩ := child_spec hsort.2
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsort.1,
      lowerUfliaCore_get_bool (Nat.lt_trans ha hk) hsa, hH]
  | and a b | or a b | imp a b | iff a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsk,
      lowerUfliaCore_get_bool (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_bool (Nat.lt_trans hb hk) hsb, hH]
  | eq s a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    have haN := Nat.lt_trans ha hk
    have hbN := Nat.lt_trans hb hk
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsk, lowerUfliaCore_get haN hsa, lowerUfliaCore_get hbN hsb,
      Srt.upUflia_eq_node haN hbN s, hH]
  | intLit z =>
    simp only [Goal.nodeSorted, decide_eq_true_eq] at hsort
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_int hk hsort, hH]
  | neg a | mulLit _ a =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨ha, hsa⟩ := child_spec hsort.2
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_int hk hsort.1,
      lowerUfliaCore_get_int (Nat.lt_trans ha hk) hsa, hH]
  | add a b | sub a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_int hk hsk,
      lowerUfliaCore_get_int (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_int (Nat.lt_trans hb hk) hsb, hH]
  | le a b | lt a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsk,
      lowerUfliaCore_get_int (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_int (Nat.lt_trans hb hk) hsb, hH]
  | bvLit w val =>
    simp only [Goal.nodeSorted, decide_eq_true_eq] at hsort
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bv hk hsort, hH]
  | bvnot w a | bvneg w a =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨ha, hsa⟩ := child_spec hsort.2
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bv hk hsort.1,
      lowerUfliaCore_get_bv (Nat.lt_trans ha hk) hsa, hH]
  | bvand w a b | bvor w a b | bvxor w a b | bvadd w a b | bvsub w a b | bvmul w a b
  | bvudiv w a b | bvurem w a b | bvsdiv w a b | bvsrem w a b | bvsmod w a b
  | bvshl w a b | bvlshr w a b | bvashr w a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bv hk hsk,
      lowerUfliaCore_get_bv (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_bv (Nat.lt_trans hb hk) hsb, hH]
  | bvconcat w₁ w₂ a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bv hk hsk,
      lowerUfliaCore_get_bv (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_bv (Nat.lt_trans hb hk) hsb, hH]
  | bvult w a b | bvule w a b | bvslt w a b | bvsle w a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsk,
      lowerUfliaCore_get_bv (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_bv (Nat.lt_trans hb hk) hsb, hH]
  | ite s p a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨⟨hsk, hp⟩, ha⟩, hb⟩ := hsort
    obtain ⟨hp, hsp⟩ := child_spec hp
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool (Nat.lt_trans hp hk) hsp, lowerUfliaCore_get hk hsk,
      lowerUfliaCore_get (Nat.lt_trans ha hk) hsa, lowerUfliaCore_get (Nat.lt_trans hb hk) hsb]
    exact ⟨fun h => congrArg _ (hH.1 h), fun h => congrArg _ (hH.2 h)⟩

private theorem lowerUfliaCore_nodesHold {g : Goal} {c : Ctx} :
    ∀ (ns : List Node) (k : Nat),
      k + ns.length = g.nodes.length →
      g.nodesSorted k ns = true →
      NodesHold c g.funs k ns →
      NodesHold (c.lowerUfliaCore g) (g.funs.map FnSig.lowerUflia) k (ns.map Node.lowerUflia) ∧
        g.roots.all (g.child g.nodes.length .bool) = true
  | [], k, hlen, hsort, _ => by
    simp only [List.length_nil, Nat.add_zero] at hlen
    subst hlen
    exact ⟨trivial, hsort⟩
  | nd :: ns, k, hlen, hsort, hH => by
    simp only [Goal.nodesSorted, withNat_eq, Bool.and_eq_true] at hsort
    have hk : k < g.nodes.length := by simp only [List.length_cons] at hlen; omega
    obtain ⟨hrest, hroots⟩ := lowerUfliaCore_nodesHold ns (k + 1)
      (by simp only [List.length_cons] at hlen; omega) hsort.2 hH.2
    exact ⟨⟨lowerUfliaCore_nodeHolds hk hsort.1 hH.1, hrest⟩, hroots⟩

private theorem lowerUfliaCore_rootsHold {g : Goal} {c : Ctx} :
    ∀ (rs : List Nat),
      rs.all (g.child g.nodes.length .bool) = true →
      RootsHold c rs →
      RootsHold (c.lowerUfliaCore g) rs
  | [], _, _ => trivial
  | r :: rs, hok, hR => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hrLt, hrSrt⟩ := child_spec hok.1
    refine ⟨?_, lowerUfliaCore_rootsHold rs hok.2 hR.2⟩
    rw [lowerUfliaCore_get_bool hrLt hrSrt]
    exact hR.1

private theorem lowerUfliaRaw_holds (g : Goal) (c : Ctx) (hc : g.Holds c) :
    g.lowerUfliaRaw.Holds (c.lowerUfliaRaw g) := by
  unfold Goal.lowerUfliaRaw Ctx.lowerUfliaRaw
  split
  · rename_i hmix
    simp only [Goal.mixUflia, Bool.and_eq_true] at hmix
    obtain ⟨hnodes, hroots⟩ :=
      lowerUfliaCore_nodesHold g.nodes 0 (Nat.zero_add _) hmix.1.2 hc.1
    exact ⟨hnodes, lowerUfliaCore_rootsHold g.roots hroots hc.2⟩
  · exact hc

/-! ### Soundness of `Goal.addIntTri` -/

private def TriItem.Valid (c : Ctx) (N : Nat) : TriItem → Prop
  | .reuseEq eqId a b =>
    eqId < N ∧ a < N ∧ b < N ∧ c.get eqId .bool = (c.get a .int = c.get b .int)
  | .freshEq a b => a < N ∧ b < N

private theorem collectReuseEq_valid {g : Goal} {c : Ctx} {N : Nat} :
    ∀ (ns : List Node) (k : Nat),
      k + ns.length = N →
      g.nodesSorted k ns = true →
      NodesHold c g.funs k ns →
      ∀ item ∈ collectReuseEq g.roots k ns, item.Valid c N
  | [], _, _, _, _, _, hm => by simp [collectReuseEq] at hm
  | nd :: ns, k, hlen, hsort, hH, item, hm => by
    simp only [Goal.nodesSorted, withNat_eq, Bool.and_eq_true] at hsort
    have hk : k < N := by simp only [List.length_cons] at hlen; omega
    have hih := collectReuseEq_valid (N := N) ns (k + 1)
      (by simp only [List.length_cons] at hlen; omega) hsort.2 hH.2
    cases nd with
    | eq s a b =>
      cases s with
      | int =>
        simp only [collectReuseEq, withNat_eq] at hm
        split at hm
        · exact hih item hm
        · rcases List.mem_cons.mp hm with rfl | hm
          · simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
            obtain ⟨⟨_, ha⟩, hb⟩ := hsort.1
            exact ⟨hk, Nat.lt_trans (child_spec ha).1 hk,
              Nat.lt_trans (child_spec hb).1 hk, hH.1⟩
          · exact hih item hm
      | bool | usort _ | bv _ | dt _ =>
        simp only [collectReuseEq, withNat_eq] at hm
        exact hih item hm
    | atom _ | app _ _ | tt | ff | not _ | and _ _ | or _ _ | imp _ _ | iff _ _
    | intLit _ | add _ _ | sub _ _ | neg _ | mulLit _ _ | le _ _ | lt _ _
    | bvLit _ _ | bvnot _ _ | bvneg _ _ | bvand _ _ _ | bvor _ _ _ | bvxor _ _ _
    | bvadd _ _ _ | bvsub _ _ _ | bvmul _ _ _ | bvudiv _ _ _ | bvurem _ _ _
    | bvsdiv _ _ _ | bvsrem _ _ _ | bvsmod _ _ _ | bvshl _ _ _ | bvlshr _ _ _
    | bvashr _ _ _ | bvconcat _ _ _ _ | bvult _ _ _ | bvule _ _ _
    | bvslt _ _ _ | bvsle _ _ _ | ite _ _ _ _ =>
      simp only [collectReuseEq, withNat_eq] at hm
      exact hih item hm

private theorem triItems_valid {g : Goal} {c : Ctx}
    (hsort : g.nodesSorted 0 g.nodes = true) (hH : NodesHold c g.funs 0 g.nodes) :
    ∀ item ∈ g.triItems g.nodes.length, item.Valid c g.nodes.length := by
  intro item hm
  simp only [Goal.triItems, List.mem_append] at hm
  rcases hm with hm | hm
  · exact collectReuseEq_valid g.nodes 0 (Nat.zero_add _) hsort hH item hm
  · simp only [List.mem_filterMap] at hm
    obtain ⟨⟨u, v⟩, _, hfm⟩ := hm
    split at hfm
    · rename_i hch
      cases hfm
      simp only [Bool.and_eq_true] at hch
      exact ⟨(child_spec hch.1).1, (child_spec hch.2).1⟩
    · cases hfm

private def triItemVals (c : Ctx) : TriItem → List (SVal c.sorts.U)
  | .reuseEq eqId a b =>
    let xa := c.get a .int
    let xb := c.get b .int
    [⟨.bool, xa < xb⟩, ⟨.bool, xb < xa⟩, ⟨.bool, xa < xb ∨ xb < xa⟩,
     ⟨.bool, c.get eqId .bool ∨ (xa < xb ∨ xb < xa)⟩]
  | .freshEq a b =>
    let xa := c.get a .int
    let xb := c.get b .int
    [⟨.bool, xa = xb⟩, ⟨.bool, xa < xb⟩, ⟨.bool, xb < xa⟩,
     ⟨.bool, xa < xb ∨ xb < xa⟩, ⟨.bool, xa = xb ∨ (xa < xb ∨ xb < xa)⟩]

private def triVals (c : Ctx) : List TriItem → List (SVal c.sorts.U)
  | [] => []
  | item :: rest => triItemVals c item ++ triVals c rest

private abbrev Ctx.extVals (c : Ctx) (N : Nat) (vs : List (SVal c.sorts.U)) : Ctx :=
  { sorts := c.sorts
    funs := c.funs
    vals := .branch N c.vals
      (mkRArrayRange (fun k => vs.getD (k - N) ⟨.bool, True⟩) N vs.length) }

private theorem extVals_funVal {c : Ctx} {N : Nat} {vs : List (SVal c.sorts.U)}
    (f : Nat) (sig : FnSig) :
    (c.extVals N vs).funVal f sig = c.funVal f sig := by
  revert vs; rcases c with ⟨sorts, funs, vals⟩; intro _
  unfold Ctx.funVal Ctx.extVals; dsimp only
  cases funs[f]? <;> rfl

private theorem extVals_get_lt {c : Ctx} {N k : Nat} {vs : List (SVal c.sorts.U)}
    (hk : k < N) (s : Srt) :
    (c.extVals N vs).get k s = c.get k s := by
  have hv : (c.extVals N vs).vals.get k = c.vals.get k := by
    change (Lean.RArray.branch N c.vals _).get k = c.vals.get k
    rw [Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]
    simp only [hk, ↓reduceIte, ← Lean.RArray.get_eq_getImpl]
  conv => lhs; unfold Ctx.get
  conv => rhs; unfold Ctx.get
  rw [hv]

private theorem extVals_get_ge_bool {c : Ctx} {N j : Nat} {vs : List (SVal c.sorts.U)} {P : Prop}
    (hj : vs[j]? = some ⟨.bool, P⟩) :
    (c.extVals N vs).get (N + j) .bool = P := by
  have hjLt : j < vs.length := (List.getElem?_eq_some_iff.mp hj).1
  refine Ctx.get_mk _ _ _ (N + j) .bool P ?_
  rw [Lean.RArray.get_eq_getImpl]
  unfold Lean.RArray.getImpl
  simp only [show ¬ (N + j < N) by omega, ↓reduceIte, ← Lean.RArray.get_eq_getImpl]
  rw [mkRArrayRange_get _ vs.length N j hjLt]
  simp [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hj]

private theorem extVals_applyArgs {g : Goal} {c : Ctx} {N k : Nat} {vs : List (SVal c.sorts.U)}
    {r : Srt} (hk : k ≤ N) :
    ∀ (ss : List Srt) (args : List Nat) (fn : FnSig.funCarrier c.sorts.U ss r),
      g.children k ss args = true →
      (c.extVals N vs).applyArgs ss args fn = c.applyArgs ss args fn
  | [], [], _, _ => rfl
  | s :: ss, a :: as, fn, hch => by
    simp only [Goal.children, Bool.and_eq_true] at hch
    have haN : a < N := Nat.lt_of_lt_of_le (child_spec hch.1).1 hk
    dsimp only [Ctx.applyArgs]
    rw [extVals_get_lt haN s]
    exact extVals_applyArgs hk ss as (fn (c.get a s)) hch.2
  | [], _ :: _, _, hch | _ :: _, [], _, hch => by simp [Goal.children] at hch

private theorem extVals_nodeHolds {g : Goal} {c : Ctx} {N k : Nat} {vs : List (SVal c.sorts.U)}
    {nd : Node} (hk : k < N) (hsort : g.nodeSorted k nd = true) (hH : nd.Holds c g.funs k) :
    nd.Holds (c.extVals N vs) g.funs k := by
  cases nd with
  | atom _ => trivial
  | app f args =>
    simp only [Goal.nodeSorted] at hsort
    cases hf : g.funs[f]? with
    | none => rw [hf] at hsort; cases hsort
    | some sig =>
      rw [hf] at hsort
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort
      dsimp only [Node.Holds] at hH ⊢
      rw [funs_getD hf] at hH ⊢
      rw [extVals_get_lt hk sig.ret,
        extVals_applyArgs (Nat.le_of_lt hk) sig.args args _ hsort.2, extVals_funVal]
      exact hH
  | tt | ff | intLit _ | bvLit _ _ =>
    dsimp only [Node.Holds] at hH ⊢
    rwa [extVals_get_lt hk]
  | not a | neg a | mulLit _ a | bvnot _ a | bvneg _ a =>
    simp only [Goal.nodeSorted, Bool.and_eq_true] at hsort
    have haN := Nat.lt_trans (child_spec hsort.2).1 hk
    dsimp only [Node.Holds] at hH ⊢
    rwa [extVals_get_lt hk, extVals_get_lt haN]
  | and a b | or a b | imp a b | iff a b | eq _ a b | add a b | sub a b | le a b | lt a b
  | bvand _ a b | bvor _ a b | bvxor _ a b | bvadd _ a b | bvsub _ a b | bvmul _ a b
  | bvudiv _ a b | bvurem _ a b | bvsdiv _ a b | bvsrem _ a b | bvsmod _ a b
  | bvshl _ a b | bvlshr _ a b | bvashr _ a b | bvconcat _ _ a b
  | bvult _ a b | bvule _ a b | bvslt _ a b | bvsle _ a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true] at hsort
    have haN := Nat.lt_trans (child_spec hsort.1.2).1 hk
    have hbN := Nat.lt_trans (child_spec hsort.2).1 hk
    dsimp only [Node.Holds] at hH ⊢
    rwa [extVals_get_lt hk, extVals_get_lt haN, extVals_get_lt hbN]
  | ite _ p a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true] at hsort
    have hpN := Nat.lt_trans (child_spec hsort.1.1.2).1 hk
    have haN := Nat.lt_trans (child_spec hsort.1.2).1 hk
    have hbN := Nat.lt_trans (child_spec hsort.2).1 hk
    dsimp only [Node.Holds] at hH ⊢
    rwa [extVals_get_lt hk, extVals_get_lt hpN, extVals_get_lt haN, extVals_get_lt hbN]

private theorem extVals_nodesHold {g : Goal} {c : Ctx} {N : Nat} {vs : List (SVal c.sorts.U)} :
    ∀ (ns : List Node) (k : Nat),
      k + ns.length = N →
      g.nodesSorted k ns = true →
      NodesHold c g.funs k ns →
      NodesHold (c.extVals N vs) g.funs k ns ∧ g.roots.all (g.child N .bool) = true
  | [], k, hlen, hsort, _ => by
    simp only [List.length_nil, Nat.add_zero] at hlen
    subst hlen
    exact ⟨trivial, hsort⟩
  | nd :: ns, k, hlen, hsort, hH => by
    simp only [Goal.nodesSorted, withNat_eq, Bool.and_eq_true] at hsort
    have hk : k < N := by simp only [List.length_cons] at hlen; omega
    obtain ⟨hrest, hroots⟩ := extVals_nodesHold (N := N) ns (k + 1)
      (by simp only [List.length_cons] at hlen; omega) hsort.2 hH.2
    exact ⟨⟨extVals_nodeHolds hk hsort.1 hH.1, hrest⟩, hroots⟩

private theorem extVals_rootsHold {g : Goal} {c : Ctx} {N : Nat} {vs : List (SVal c.sorts.U)} :
    ∀ (rs : List Nat),
      rs.all (g.child N .bool) = true →
      RootsHold c rs →
      RootsHold (c.extVals N vs) rs
  | [], _, _ => trivial
  | r :: rs, hok, hR => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have hrN := (child_spec hok.1).1
    refine ⟨?_, extVals_rootsHold rs hok.2 hR.2⟩
    rw [extVals_get_lt hrN .bool]
    exact hR.1

private theorem nodesHold_append_local {c : Ctx} {funs : List FnSig} :
    ∀ (xs ys : List Node) (k : Nat),
      NodesHold c funs k xs → NodesHold c funs (k + xs.length) ys →
      NodesHold c funs k (xs ++ ys)
  | [], ys, k, _, hy => by simpa using hy
  | _ :: xs, ys, k, hx, hy =>
    ⟨hx.1, nodesHold_append_local xs ys (k + 1) hx.2
      (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hy)⟩

private theorem rootsHold_append_local {c : Ctx} :
    ∀ (xs ys : List Nat), RootsHold c xs → RootsHold c ys → RootsHold c (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: xs, ys, hx, hy => ⟨hx.1, rootsHold_append_local xs ys hx.2 hy⟩

private theorem getElem?_mid {α : Type} (pre mid suf : List α) {i : Nat} {x : α}
    (h : mid[i]? = some x) :
    (pre ++ (mid ++ suf))[pre.length + i]? = some x := by
  have hi : i < mid.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, h]

private theorem int_tri (x y : Int) : x = y ∨ (x < y ∨ y < x) := by omega

private theorem buildTriNodes_holds {c : Ctx} {funs : List FnSig} {N : Nat}
    {vs : List (SVal c.sorts.U)} :
    ∀ (items : List TriItem) (pre : List (SVal c.sorts.U)),
      vs = pre ++ triVals c items →
      (∀ item ∈ items, item.Valid c N) →
      NodesHold (c.extVals N vs) funs (N + pre.length) (buildTriNodes (N + pre.length) items).1 ∧
        RootsHold (c.extVals N vs) (buildTriNodes (N + pre.length) items).2
  | [], _, _, _ => ⟨trivial, trivial⟩
  | .reuseEq eqId a b :: rest, pre, hvs, hval => by
    obtain ⟨heqLt, haLt, hbLt, heqVal⟩ := hval _ List.mem_cons_self
    let mid := triItemVals c (.reuseEq eqId a b)
    have hvs' : vs = pre ++ (mid ++ triVals c rest) := by simpa [triVals, mid] using hvs
    have hg0 : (c.extVals N vs).get (N + pre.length) .bool = (c.get a .int < c.get b .int) := by
      rw [show N + pre.length = N + (pre.length + 0) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 0) rfl)
    have hg1 : (c.extVals N vs).get (N + pre.length + 1) .bool = (c.get b .int < c.get a .int) := by
      rw [show N + pre.length + 1 = N + (pre.length + 1) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 1) rfl)
    have hg2 : (c.extVals N vs).get (N + pre.length + 2) .bool =
        (c.get a .int < c.get b .int ∨ c.get b .int < c.get a .int) := by
      rw [show N + pre.length + 2 = N + (pre.length + 2) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 2) rfl)
    have hg3 : (c.extVals N vs).get (N + pre.length + 3) .bool =
        (c.get eqId .bool ∨ (c.get a .int < c.get b .int ∨ c.get b .int < c.get a .int)) := by
      rw [show N + pre.length + 3 = N + (pre.length + 3) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 3) rfl)
    have hih := buildTriNodes_holds (funs := funs) rest (pre ++ mid)
      (by simpa [List.append_assoc] using hvs')
      (fun it hit => hval it (List.mem_cons_of_mem _ hit))
    have hlen : N + (pre ++ mid).length = N + pre.length + 4 := by
      simp only [List.length_append, List.length_cons, List.length_nil, mid, triItemVals]; omega
    rw [hlen] at hih
    simp only [buildTriNodes, withNat_eq, show N + pre.length + 1 + 1 = N + pre.length + 2 by omega,
      show N + pre.length + 2 + 1 = N + pre.length + 3 by omega,
      show N + pre.length + 3 + 1 = N + pre.length + 4 by omega]
    refine ⟨⟨?_, ?_, ?_, ?_, hih.1⟩, ⟨?_, hih.2⟩⟩
    · dsimp only [Node.Holds]; rw [hg0, extVals_get_lt haLt, extVals_get_lt hbLt]
    · dsimp only [Node.Holds]; rw [hg1, extVals_get_lt hbLt, extVals_get_lt haLt]
    · dsimp only [Node.Holds]; rw [hg2, hg0, hg1]
    · dsimp only [Node.Holds]; rw [hg3, extVals_get_lt heqLt, hg2]
    · rw [hg3, heqVal]; exact int_tri (c.get a .int) (c.get b .int)
  | .freshEq a b :: rest, pre, hvs, hval => by
    obtain ⟨haLt, hbLt⟩ := hval _ List.mem_cons_self
    let mid := triItemVals c (.freshEq a b)
    have hvs' : vs = pre ++ (mid ++ triVals c rest) := by simpa [triVals, mid] using hvs
    have hg0 : (c.extVals N vs).get (N + pre.length) .bool = (c.get a .int = c.get b .int) := by
      rw [show N + pre.length = N + (pre.length + 0) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 0) rfl)
    have hg1 : (c.extVals N vs).get (N + pre.length + 1) .bool = (c.get a .int < c.get b .int) := by
      rw [show N + pre.length + 1 = N + (pre.length + 1) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 1) rfl)
    have hg2 : (c.extVals N vs).get (N + pre.length + 2) .bool = (c.get b .int < c.get a .int) := by
      rw [show N + pre.length + 2 = N + (pre.length + 2) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 2) rfl)
    have hg3 : (c.extVals N vs).get (N + pre.length + 3) .bool =
        (c.get a .int < c.get b .int ∨ c.get b .int < c.get a .int) := by
      rw [show N + pre.length + 3 = N + (pre.length + 3) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 3) rfl)
    have hg4 : (c.extVals N vs).get (N + pre.length + 4) .bool =
        (c.get a .int = c.get b .int ∨
          (c.get a .int < c.get b .int ∨ c.get b .int < c.get a .int)) := by
      rw [show N + pre.length + 4 = N + (pre.length + 4) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 4) rfl)
    have hih := buildTriNodes_holds (funs := funs) rest (pre ++ mid)
      (by simpa [List.append_assoc] using hvs')
      (fun it hit => hval it (List.mem_cons_of_mem _ hit))
    have hlen : N + (pre ++ mid).length = N + pre.length + 5 := by
      simp only [List.length_append, List.length_cons, List.length_nil, mid, triItemVals]; omega
    rw [hlen] at hih
    simp only [buildTriNodes, withNat_eq, show N + pre.length + 1 + 1 = N + pre.length + 2 by omega,
      show N + pre.length + 2 + 1 = N + pre.length + 3 by omega,
      show N + pre.length + 3 + 1 = N + pre.length + 4 by omega,
      show N + pre.length + 4 + 1 = N + pre.length + 5 by omega]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, hih.1⟩, ⟨?_, hih.2⟩⟩
    · dsimp only [Node.Holds]; rw [hg0, extVals_get_lt haLt, extVals_get_lt hbLt]
    · dsimp only [Node.Holds]; rw [hg1, extVals_get_lt haLt, extVals_get_lt hbLt]
    · dsimp only [Node.Holds]; rw [hg2, extVals_get_lt hbLt, extVals_get_lt haLt]
    · dsimp only [Node.Holds]; rw [hg3, hg1, hg2]
    · dsimp only [Node.Holds]; rw [hg4, hg0, hg3]
    · rw [hg4]; exact int_tri (c.get a .int) (c.get b .int)

private def Ctx.addIntTri (g : Goal) (c : Ctx) : Ctx :=
  if g.bvWidths.isEmpty && decide (g.nU = 0) && g.hasInt && g.nodesSorted 0 g.nodes then
    let N := g.nodes.length
    match g.triItems N with
    | [] => c
    | items => c.extVals N (triVals c items)
  else c

private theorem addIntTri_holds (g : Goal) (c : Ctx) (hc : g.Holds c) :
    g.addIntTri.Holds (c.addIntTri g) := by
  unfold Goal.addIntTri Ctx.addIntTri
  split
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    dsimp only
    cases hitems : g.triItems g.nodes.length with
    | nil => exact hc
    | cons item rest =>
      dsimp only
      obtain ⟨hBaseN, hRootsOk⟩ :=
        extVals_nodesHold (vs := triVals c (item :: rest)) g.nodes 0 (Nat.zero_add _) hcond.2 hc.1
      have hBaseR :=
        extVals_rootsHold (vs := triVals c (item :: rest)) g.roots hRootsOk hc.2
      have hValid : ∀ it ∈ item :: rest, it.Valid c g.nodes.length := by
        rw [← hitems]
        exact triItems_valid hcond.2 hc.1
      obtain ⟨hExtraN, hExtraR⟩ :=
        buildTriNodes_holds (funs := g.funs) (N := g.nodes.length)
          (vs := triVals c (item :: rest)) (item :: rest) [] (by simp) hValid
      simp only [List.length_nil, Nat.add_zero] at hExtraN hExtraR
      exact ⟨nodesHold_append_local g.nodes _ 0 hBaseN (by simpa using hExtraN),
        rootsHold_append_local g.roots _ hBaseR hExtraR⟩
  · exact hc

/-- Lower `c` to an uninterpreted-sort-free context for `g.lowerUflia` (with values for any
appended `Int` trichotomy nodes). -/
noncomputable def Ctx.lowerUflia (g : Goal) (c : Ctx) : Ctx :=
  (c.lowerUfliaRaw g).addIntTri g.lowerUfliaRaw

/-- Finite-image `usort → Int` lowering (plus `Int` trichotomy pre-assertion) preserves
`Goal.Holds`. -/
theorem lowerUflia_holds (g : Goal) (c : Ctx) (hc : g.Holds c) :
    g.lowerUflia.Holds (c.lowerUflia g) :=
  addIntTri_holds g.lowerUfliaRaw (c.lowerUfliaRaw g) (lowerUfliaRaw_holds g c hc)

#assert_std3 encode_model
#assert_std3 encode_sound
#assert_std3 encode_sound_of_nil
#assert_std3 lowerUflia_holds

end -- public section

end LeanQbe.T.Examples.Sundance.Tactic

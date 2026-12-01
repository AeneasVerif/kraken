/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Fold
public import LeanQbe.T.Module
public import LeanQbe.T.WP
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes

/-!
# Pure Depth-10 Binary-Tree Slab Memory & Verified `TFlat` Interpreter (`Cec.HybSlab`)

Arch-free, kernel-reducible (`@[expose]`) pure slab memory (`1024`-byte depth-10 `HybBTree`) and
verified `TFlat` interpreter (`interpHybSlab`) proved sound directly against `Func.wp` semantics
(`interpHybSlab_wp_sound`, `<= std3`, `0` `sorry`, `0` legacy `Proof.*` imports). Used by
`Cec.HybLink` to establish kernel-verified non-vacuity (`ret = 20#64` accept and `ret = 10#64`
counterexample) for `cec_check_bytes_hybrid`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.HybSlab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## 1. Pure Depth-10 Binary-Tree Byte Slab (`HybBTree`, `HybSlab`) -/

inductive HybBTree where
  | leaf (b : UInt8)
  | node (l r : HybBTree)

@[expose] def HybBTree.zero : Nat → HybBTree
  | 0 => .leaf 0
  | d + 1 => let t := HybBTree.zero d; .node t t

@[expose] def HybBTree.get : Nat → HybBTree → Nat → UInt8
  | 0, .leaf b, _ => b
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then HybBTree.get d l (idx / 2) else HybBTree.get d r (idx / 2)
  | _, _, _ => 0

@[expose] def HybBTree.set : Nat → HybBTree → Nat → UInt8 → HybBTree
  | 0, .leaf _, _, v => .leaf v
  | d + 1, .node l r, idx, v =>
    if idx % 2 == 0 then .node (HybBTree.set d l (idx / 2) v) r
    else .node l (HybBTree.set d r (idx / 2) v)
  | _, t, _, _ => t

@[expose] def HybBTree.setBytesAux (d : Nat) (t : HybBTree) (off : Nat) : List UInt8 → HybBTree
  | [] => t
  | b :: bs => HybBTree.setBytesAux d (HybBTree.set d t off b) (off + 1) bs

@[expose] def HybBTree.getBytesAux (d : Nat) (t : HybBTree) (off : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => HybBTree.get d t off :: HybBTree.getBytesAux d t (off + 1) n

inductive HybBTree.Wf : Nat → HybBTree → Prop where
  | leaf (b : UInt8) : HybBTree.Wf 0 (.leaf b)
  | node {d l r} : HybBTree.Wf d l → HybBTree.Wf d r → HybBTree.Wf (d + 1) (.node l r)

theorem HybBTree.zero_wf : ∀ d, HybBTree.Wf d (HybBTree.zero d)
  | 0 => .leaf 0
  | d + 1 => .node (HybBTree.zero_wf d) (HybBTree.zero_wf d)

theorem HybBTree.get_zero : ∀ d idx, HybBTree.get d (HybBTree.zero d) idx = 0
  | 0, _ => rfl
  | d + 1, idx => by
    dsimp only [HybBTree.zero, HybBTree.get]
    split <;> exact HybBTree.get_zero d (idx / 2)

theorem HybBTree.set_wf {d t} (hwf : HybBTree.Wf d t) (idx : Nat) (v : UInt8) :
    HybBTree.Wf d (HybBTree.set d t idx v) := by
  induction hwf generalizing idx with
  | leaf _ => exact .leaf v
  | node hl hr ihl ihr =>
    dsimp only [HybBTree.set]
    split
    · exact .node (ihl (idx / 2)) hr
    · exact .node hl (ihr (idx / 2))

theorem HybBTree.setBytesAux_wf {d t} (hwf : HybBTree.Wf d t) (off : Nat) (bs : List UInt8) :
    HybBTree.Wf d (HybBTree.setBytesAux d t off bs) := by
  induction bs generalizing t off with
  | nil => exact hwf
  | cons b bs ih => exact ih (HybBTree.set_wf hwf off b) (off + 1)

theorem HybBTree.get_set_self {d t} (hwf : HybBTree.Wf d t) (idx : Nat) (v : UInt8) :
    HybBTree.get d (HybBTree.set d t idx v) idx = v := by
  induction hwf generalizing idx with
  | leaf _ => rfl
  | node _ _ ihl ihr =>
    dsimp only [HybBTree.set]
    split
    · rename_i h; simp only [HybBTree.get, h, ↓reduceIte]; exact ihl (idx / 2)
    · rename_i h; simp only [HybBTree.get, h]; exact ihr (idx / 2)

theorem HybBTree.get_set_ne {d t} (hwf : HybBTree.Wf d t) {i j : Nat}
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) (hne : i ≠ j) (v : UInt8) :
    HybBTree.get d (HybBTree.set d t i v) j = HybBTree.get d t j := by
  induction hwf generalizing i j with
  | leaf _ => omega
  | @node d' _ _ _ _ ihl ihr =>
    have hp : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only [HybBTree.set, HybBTree.get]
    by_cases hi0 : (i % 2 == 0) = true <;> by_cases hj0 : (j % 2 == 0) = true
    · simp only [hi0, hj0, ↓reduceIte, HybBTree.get]
      exact ihl (by omega) (by omega) (by simp only [beq_iff_eq] at hi0 hj0; omega)
    · simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte, HybBTree.get]
    · simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte, HybBTree.get]
    · simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte, HybBTree.get]
      exact ihr (by omega) (by omega) (by simp only [beq_iff_eq] at hi0 hj0; omega)

theorem HybBTree.get_setBytesAux_out {d t} (hwf : HybBTree.Wf d t) {off idx : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 2 ^ d) (hidx : idx < 2 ^ d)
    (hout : idx < off ∨ off + bs.length ≤ idx) :
    HybBTree.get d (HybBTree.setBytesAux d t off bs) idx = HybBTree.get d t idx := by
  induction bs generalizing t off with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hout
    dsimp only [HybBTree.setBytesAux]
    rw [ih (HybBTree.set_wf hwf off b) (by omega) (by omega)]
    exact HybBTree.get_set_ne hwf (by omega) hidx (by omega) b

theorem HybBTree.get_setBytesAux_in {d t} (hwf : HybBTree.Wf d t) {off k : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 2 ^ d) (hk : k < bs.length) :
    HybBTree.get d (HybBTree.setBytesAux d t off bs) (off + k) = bs[k] := by
  induction bs generalizing t off k with
  | nil => simp at hk
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hk
    dsimp only [HybBTree.setBytesAux]
    cases k with
    | zero =>
      rw [Nat.add_zero,
        HybBTree.get_setBytesAux_out (HybBTree.set_wf hwf off b) (by omega) (by omega) (by omega)]
      exact HybBTree.get_set_self hwf off b
    | succ k' =>
      rw [show off + (k' + 1) = (off + 1) + k' by omega]
      exact ih (HybBTree.set_wf hwf off b) (by omega) (by omega)

private theorem HybBTree.getBytesAux_eq_map (d : Nat) (t : HybBTree) :
    ∀ (n off : Nat),
      HybBTree.getBytesAux d t off n = (List.range n).map (fun i => HybBTree.get d t (off + i))
  | 0, _ => rfl
  | n + 1, off => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    dsimp only [HybBTree.getBytesAux, Function.comp_def]
    rw [Nat.add_zero, HybBTree.getBytesAux_eq_map d t n (off + 1)]
    congr 1; apply List.map_congr_left; intro i _; rw [Nat.add_assoc, Nat.add_comm 1 i]

structure HybSlab where
  base : BitVec 64
  len : Nat
  tree : HybBTree

@[expose] def HybSlab.loadBytes (s : HybSlab) (a : BitVec 64) (n : Nat) : Option (List UInt8) :=
  let off := (a - s.base).toNat
  if off + n ≤ s.len then some (HybBTree.getBytesAux 10 s.tree off n) else none

@[expose] def HybSlab.loadInt (s : HybSlab) (a : BitVec 64) (n : Nat) : Option Int :=
  (s.loadBytes a n).map Int.ofBytes

@[expose] def HybSlab.loadVal (s : HybSlab) (t : Ty) (a : BitVec 64) : Option (Val t) :=
  (s.loadInt a t.bytes).bind fun i =>
    match t with
    | .bool => if i == 0 || i == 1 then some (i == 1) else none
    | .bits n => some (ofBits (.bits n) (BitVec.ofInt n i))
    | .float f => some (ofBits (.float f) (BitVec.ofInt f.width i))
    | .pair x y => some (ofBits (.pair x y) (BitVec.ofInt (x.size + y.size) i))

@[expose] def HybSlab.storeMem (s : HybSlab) (t : Ty) (a : BitVec 64) (v : Val t) :
    Option HybSlab :=
  let off := (a - s.base).toNat
  if off + t.bytes ≤ s.len then
    let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
    some { s with tree := HybBTree.setBytesAux 10 s.tree off bs }
  else none

@[expose] def HybSlab.Rel (s : HybSlab) (m : Mem 64) : Prop :=
  s.len ≤ 1024 ∧ HybBTree.Wf 10 s.tree ∧
    ∀ p : BitVec 64,
      m[p]? =
        if (p - s.base).toNat < s.len then some (HybBTree.get 10 s.tree (p - s.base).toNat)
        else none

private theorem mapM_id_map_some {α β : Type _} (xs : List α) (f : α → β) :
    (xs.map (fun x => some (f x))).mapM id = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.mapM_cons, id_eq, ih]; rfl

private theorem bv64_add_sub_comm (a b c : BitVec 64) : a + b - c = (a - c) + b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have := a.isLt; have := b.isLt; have := c.isLt; omega

private theorem bv64_sub_add_sub (p a base : BitVec 64) : p - base = (a - base) + (p - a) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have := p.isLt; have := a.isLt; have := base.isLt; omega

private theorem bv64_sub_eq_sub_sub (p a base : BitVec 64) : p - a = (p - base) - (a - base) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub]
  have := p.isLt; have := a.isLt; have := base.isLt; omega

private theorem sub_add_ofNat_toNat {a base : BitVec 64} {i : Nat}
    (h : (a - base).toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i - base).toNat = (a - base).toNat + i := by
  rw [bv64_add_sub_comm, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem HybSlab.loadBytes_eq {s : HybSlab} {m : Mem 64} (hrel : s.Rel m)
    {a : BitVec 64} {n : Nat} {bs : List UInt8} (hl : s.loadBytes a n = some bs) :
    m.loadBytes a n = some bs := by
  rcases hrel with ⟨hlen, _, hget⟩
  dsimp only [HybSlab.loadBytes] at hl
  split at hl
  · rename_i hfit; cases hl; rw [mem_loadBytes_def]
    have hmap : (List.range n).map (fun i => m.get? (a + BitVec.ofNat 64 i)) =
        (List.range n).map (fun i => some (HybBTree.get 10 s.tree ((a - s.base).toNat + i))) := by
      apply List.map_congr_left; intro i hi
      have hi' := List.mem_range.mp hi
      rw [Std.ExtHashMap.get?_eq_getElem?, hget, sub_add_ofNat_toNat (by omega)]
      simp only [show (a - s.base).toNat + i < s.len by omega, ↓reduceIte]
    rw [hmap, mapM_id_map_some, HybBTree.getBytesAux_eq_map]
  · cases hl

private theorem HybSlab.loadVal_eq {s : HybSlab} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {a : BitVec 64} {v : Val t} (hl : s.loadVal t a = some v) :
    LeanQbe.T.loadVal m t a = some v := by
  dsimp only [HybSlab.loadVal, HybSlab.loadInt] at hl
  cases hlb : s.loadBytes a t.bytes with
  | none => rw [hlb] at hl; cases hl
  | some bs =>
    rw [hlb] at hl; dsimp only [LeanQbe.T.loadVal]
    rw [mem_loadInt_def, HybSlab.loadBytes_eq hrel hlb]; exact hl

private theorem HybSlab.storeMem_rel {s s' : HybSlab} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {a : BitVec 64} {v : Val t} (hs : s.storeMem t a v = some s') :
    (∃ i, m.loadInt a t.bytes = some i) ∧ s'.Rel (LeanQbe.T.storeMem m t a v) := by
  rcases hrel with ⟨hlen, hwf, hget⟩
  dsimp only [HybSlab.storeMem] at hs
  split at hs
  · rename_i hfit; cases hs
    have hlb : m.loadBytes a t.bytes =
        some (HybBTree.getBytesAux 10 s.tree (a - s.base).toNat t.bytes) :=
      HybSlab.loadBytes_eq ⟨hlen, hwf, hget⟩
        (by dsimp only [HybSlab.loadBytes]; simp only [hfit, ↓reduceIte])
    refine ⟨⟨Int.ofBytes _, by rw [mem_loadInt_def, hlb]; rfl⟩, ?_⟩
    let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
    have hbsLen : bs.length = t.bytes := Int.toBytes_length _ _
    refine ⟨hlen, HybBTree.setBytesAux_wf hwf _ bs, fun p => ?_⟩
    dsimp only [LeanQbe.T.storeMem]
    rw [mem_storeInt_def, mem_storeBytes_def, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union, get?_At bs a p (by omega)]
    by_cases hpa : (p - a).toNat < bs.length
    · rw [List.getElem?_eq_getElem hpa, Option.some_or]
      have hps : (p - s.base).toNat = (a - s.base).toNat + (p - a).toNat := by
        rw [bv64_sub_add_sub p a s.base, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      simp only [show (p - s.base).toNat < s.len by omega, ↓reduceIte]
      rw [hps, HybBTree.get_setBytesAux_in hwf (by omega) hpa]
    · rw [List.getElem?_eq_none (by omega), Option.none_or, hget p]
      by_cases hlt : (p - s.base).toNat < s.len
      · simp only [hlt, ↓reduceIte]
        have hout : (p - s.base).toNat < (a - s.base).toNat ∨
            (a - s.base).toNat + bs.length ≤ (p - s.base).toNat := by
          by_cases h1 : (p - s.base).toNat < (a - s.base).toNat
          · exact Or.inl h1
          · right
            have hle : a - s.base ≤ p - s.base := BitVec.le_def.mpr (by omega)
            have hto : (p - a).toNat = (p - s.base).toNat - (a - s.base).toNat := by
              rw [bv64_sub_eq_sub_sub p a s.base, BitVec.toNat_sub_of_le hle]
            omega
        rw [HybBTree.get_setBytesAux_out hwf (by omega) (by omega) hout]
      · simp only [hlt, ↓reduceIte]
  · cases hs

/-! ## 2. Exposed Pure Slab Interpreter & Direct `Func.wp` Soundness -/

structure HybFrame (rs : List Ty) where
  entries : List ((_ : List Ty) × TFlat rs)
  vs : List ((t : Ty) × Val t)

@[expose] def hybPushBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig →
    List ((_ : List Ty) × TFlat rs) → List ((_ : List Ty) × TFlat rs)
  | [], .nil, acc => acc
  | _ :: _, .cons (ts := ts) b bs, acc => hybPushBlocks bs (⟨ts, b⟩ :: acc)

@[expose] def HybFrame.ofTBlocks {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (vs : List ((t : Ty) × Val t)) : HybFrame rs :=
  ⟨hybPushBlocks bodies [], vs⟩

@[expose] def hybLookupLabel {rs : List Ty} : List (HybFrame rs) → Nat →
    Option ((_ : List Ty) × TFlat rs × List ((t : Ty) × Val t) × List (HybFrame rs))
  | [], _ => none
  | frame :: rest, j =>
    if j < frame.entries.length then
      match listGet? frame.entries j with
      | some ⟨ts, b⟩ => some ⟨ts, b, frame.vs, frame :: rest⟩
      | none => none
    else
      hybLookupLabel rest (j - frame.entries.length)

@[expose] def hybEvalArg (vs : List ((t : Ty) × Val t)) {t : Ty} : Arg K t → Option (Val t)
  | .var i => lookupV vs t i
  | .imm c => some c

@[expose] def hybEvalArgs (vs : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match hybEvalArg vs a, hybEvalArgs vs as with
    | some v, some vs' => some (v, vs')
    | _, _ => none

@[expose] def hybEvalOp (vs : List ((t : Ty) × Val t)) {rs : List Ty}
    (op : Op K rs) : Option (Tup Val rs) :=
  match hybEvalArgs vs op.args with
  | some args => op.code.eval? args
  | none => none

structure HybFlatEntry where
  name : Sym
  as : List Ty
  rs : List Ty
  tf : TFlat rs

@[expose] def hybReifyFns (fns : List Fn) : List HybFlatEntry :=
  fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

@[expose] def hybLookupFlat (tbl : List HybFlatEntry) (f : Sym) (as bs : List Ty) :
    Option (TFlat bs) :=
  match tbl.find? (fun e => e.name == f && Ty.listBeq e.as as && Ty.listBeq e.rs bs) with
  | some e =>
    match listTyDecEq e.rs bs with
    | isTrue h => some (h ▸ e.tf)
    | isFalse _ => none
  | none => none

@[expose] def interpHybSlab (tbl : List HybFlatEntry) (fuel : Nat) {rs : List Ty}
    (ls : List (HybFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (s : HybSlab) : Option (Tup Val rs × HybSlab) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match hybEvalOp vs op with
      | some r => interpHybSlab tbl fuel ls (pushTup r vs) k s
      | none => none
    | .load t a k =>
      match hybEvalArg vs a with
      | some a_val =>
        match s.loadVal t a_val with
        | some v => interpHybSlab tbl fuel ls (⟨t, v⟩ :: vs) k s
        | none => none
      | none => none
    | .store (t := t) v a k =>
      match hybEvalArg vs v, hybEvalArg vs a with
      | some v_val, some a_val =>
        match s.storeMem t a_val v_val with
        | some s' => interpHybSlab tbl fuel ls vs k s'
        | none => none
      | _, _ => none
    | .call f (as := as) bs args k =>
      match hybEvalArgs vs args with
      | some vargs =>
        match hybLookupFlat tbl f as bs with
        | some calleeTf =>
          match interpHybSlab tbl fuel [] (pushTup vargs []) calleeTf s with
          | some (rets, s') => interpHybSlab tbl fuel ls (pushTup rets vs) k s'
          | none => none
        | none => none
      | none => none
    | .jnz c t e =>
      match hybEvalArg vs c with
      | some true => interpHybSlab tbl fuel ls vs t s
      | some false => interpHybSlab tbl fuel ls vs e s
      | none => none
    | .jump (ts := ts) j args =>
      match hybEvalArgs vs args with
      | some vargs =>
        match hybLookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts => interpHybSlab tbl fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b s
          | isFalse _ => none
        | none => none
      | none => none
    | .ret vs' =>
      match hybEvalArgs vs vs' with
      | some rets => some (rets, s)
      | none => none
    | .exit _ _ => none
    | .hlt => none
    | .group bodies k =>
      interpHybSlab tbl fuel (HybFrame.ofTBlocks bodies vs :: ls) vs k s

private theorem hybEvalArg_of_denoteArg {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {a' : Arg Val t} (h : denoteArg vs a = some a') :
    hybEvalArg vs a = some a'.val := by
  cases a with
  | var i =>
    dsimp only [denoteArg] at h
    cases hl : lookupV vs t i with
    | none => rw [hl] at h; cases h
    | some v => rw [hl] at h; cases h; dsimp only [hybEvalArg]; rw [hl]; rfl
  | imm c => cases h; rfl

private theorem hybEvalArgs_of_denoteArgs {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {args' : Tup (Arg Val) ts} →
    denoteArgs vs args = some args' → hybEvalArgs vs args = some (vals args')
  | [], (), (), _ => rfl
  | _ :: _, (a, as), (a', as'), h => by
    dsimp only [denoteArgs] at h
    cases h1 : denoteArg vs a with
    | none => rw [h1] at h; cases h
    | some da =>
      cases h2 : denoteArgs vs as with
      | none => rw [h1, h2] at h; cases h
      | some das =>
        rw [h1, h2] at h; cases h
        dsimp only [hybEvalArgs]
        rw [hybEvalArg_of_denoteArg h1, hybEvalArgs_of_denoteArgs h2]
        rfl

private theorem hybPushBlocks_append {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    hybPushBlocks bodies acc = hybPushBlocks bodies [] ++ acc
  | [], .nil, _ => rfl
  | _ :: _, .cons (ts := ts) b bs, acc => by
    change hybPushBlocks bs (⟨ts, b⟩ :: acc) = hybPushBlocks bs [⟨ts, b⟩] ++ acc
    rw [hybPushBlocks_append bs (⟨ts, b⟩ :: acc), hybPushBlocks_append bs [⟨ts, b⟩]]
    simp only [List.append_assoc, List.singleton_append]

private def hybMkJs (tbl : List HybFlatEntry) (fuel : Nat) {rs : List Ty} (Q : Post rs)
    {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (HybFrame rs)) (vs : List ((t : Ty) × Val t)) : Tup Cont sig :=
  match sig, bodies with
  | [], .nil => ()
  | _ :: _, .cons b bs =>
    (fun xs m' => ∀ f ≤ fuel, ∀ s s' res, s.Rel m' →
        interpHybSlab tbl f frame_ls (pushTup xs vs) b s = some (res, s') →
        ∃ m'', s'.Rel m'' ∧ Q res m'',
     hybMkJs tbl fuel Q bs frame_ls vs)

private inductive HybEntriesRel (tbl : List HybFlatEntry) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (ls_tgt : List (HybFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : HybEntriesRel tbl fuel Q ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f ≤ fuel, ∀ xs m' s s' res, J xs m' → s.Rel m' →
        interpHybSlab tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
        ∃ m'', s'.Rel m'' ∧ Q res m'') →
      HybEntriesRel tbl fuel Q ls_tgt vs_saved entries seg →
      HybEntriesRel tbl fuel Q ls_tgt vs_saved (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

private theorem hybEntriesRel_mono {tbl : List HybFlatEntry} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_tgt : List (HybFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : HybEntriesRel tbl fuel' Q ls_tgt vs_saved entries seg) :
    HybEntriesRel tbl fuel Q ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.le_trans hf hle)) ih

private theorem hybEntriesRel_append {tbl : List HybFlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (HybFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : HybEntriesRel tbl fuel Q ls_tgt vs_saved e1 s1)
    (h2 : HybEntriesRel tbl fuel Q ls_tgt vs_saved e2 s2) :
    HybEntriesRel tbl fuel Q ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem hybEntriesRel_ofTBlocks (tbl : List HybFlatEntry) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (frame_ls : List (HybFrame rs)) (vs : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    HybEntriesRel tbl fuel Q frame_ls vs
      (hybPushBlocks bodies []) (pushTup (hybMkJs tbl fuel Q bodies frame_ls vs) [])
  | [], .nil => .nil
  | ts :: _, .cons b bs => by
    change HybEntriesRel tbl fuel Q frame_ls vs
      (hybPushBlocks bs [⟨ts, b⟩]) (pushTup (hybMkJs tbl fuel Q bs frame_ls vs) [⟨ts, _⟩])
    rw [hybPushBlocks_append bs [⟨ts, b⟩],
      pushTup_append (hybMkJs tbl fuel Q bs frame_ls vs) [⟨ts, _⟩]]
    exact hybEntriesRel_append (hybEntriesRel_ofTBlocks tbl fuel Q frame_ls vs bs)
      (.cons b _ (fun f hf _ _ s s' res hj hrel hr => hj f hf s s' res hrel hr) .nil)

private theorem hybEntriesRel_length {tbl : List HybFlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (HybFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : HybEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem hybEntriesRel_listGet? {tbl : List HybFlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (HybFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : HybEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ h : ts = ts', ∀ f ≤ fuel, ∀ xs m' s s' res, (h ▸ J) xs m' → s.Rel m' →
          interpHybSlab tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
          ∃ m'', s'.Rel m'' ∧ Q res m''
      | none, none => True
      | _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact hybEntriesRel_listGet? hrest idx

private inductive HybFramesRel (tbl : List HybFlatEntry) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) : List (HybFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : HybFramesRel tbl fuel Q [] []
  | cons (frame : HybFrame rs) (rest : List (HybFrame rs))
      (seg ls_d' : List ((ts : List Ty) × Cont ts)) :
      HybEntriesRel tbl fuel Q (frame :: rest) frame.vs frame.entries seg →
      HybFramesRel tbl fuel Q rest ls_d' →
      HybFramesRel tbl fuel Q (frame :: rest) (seg ++ ls_d')

private theorem hybFramesRel_mono {tbl : List HybFlatEntry} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs}
    {ls_i : List (HybFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : HybFramesRel tbl fuel' Q ls_i ls_d) :
    HybFramesRel tbl fuel Q ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hE _ ih =>
    exact .cons frame rest seg ls_d' (hybEntriesRel_mono hle hE) ih

private theorem hybFramesRel_lookup {tbl : List HybFlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_i : List (HybFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : HybFramesRel tbl fuel Q ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (j' : Cont ts),
      lookupL ls_d ts j = some j' →
      ∃ b vs_tgt ls_tgt,
        hybLookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
        ∀ f ≤ fuel, ∀ xs m' s s' res, j' xs m' → s.Rel m' →
          interpHybSlab tbl f ls_tgt (pushTup xs vs_tgt) b s = some (res, s') →
          ∃ m'', s'.Rel m'' ∧ Q res m'' := by
  induction hrel with
  | nil => intro ts j j' hj; dsimp only [lookupL, listGet?] at hj; cases hj
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j j' hj
    have hlen : frame.entries.length = seg.length := hybEntriesRel_length hEntries
    dsimp only [hybLookupLabel]
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte]
      dsimp only [lookupL] at hj
      rw [listGet?_append_left seg ls_d' j (hlen ▸ hj_lt)] at hj
      have hget := hybEntriesRel_listGet? hEntries j
      cases hg1 : listGet? frame.entries j with
      | none =>
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hj; cases hj
        | some _ => rw [hg1, hg2] at hget; exact hget.elim
      | some entry =>
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2] at hget; exact hget.elim
        | some entry' =>
          rcases entry with ⟨ts_e, b⟩; rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2] at hget; rcases hget with ⟨rfl, hJ⟩
          rw [hg2] at hj; dsimp only [lookupL, castListTy] at hj
          cases hdec : listTyDecEq ts_e ts with
          | isFalse _ => rw [hdec] at hj; cases hj
          | isTrue heq =>
            rw [hdec] at hj; cases hj; cases heq
            exact ⟨b, frame.vs, frame :: rest, rfl, hJ⟩
    · simp only [hj_lt, ↓reduceIte]; dsimp only [lookupL] at hj
      rw [listGet?_append_right seg ls_d' j (hlen ▸ Nat.le_of_not_lt hj_lt)] at hj
      rw [hlen]; exact ih ts (j - seg.length) j' hj

private theorem hybClosed_of_mkJs (tbl : List HybFlatEntry) (fuel : Nat) {rs : List Ty}
    (Γ : Env) (Q : Post rs) (X : XPost) (frame_ls : List (HybFrame rs))
    (vs : List ((t : Ty) × Val t)) (ls_d' : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (∀ {ts : List Ty} (b : TFlat rs) (xs : Tup Val ts) (m' : Mem 64),
      wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m' →
      ∀ f ≤ fuel, ∀ s s' res, s.Rel m' →
        interpHybSlab tbl f frame_ls (pushTup xs vs) b s = some (res, s') →
        ∃ m'', s'.Rel m'' ∧ Q res m'') →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d') (hybMkJs tbl fuel Q bodies frame_ls vs)
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, hIH =>
    ⟨fun xs m' hwp f hf s s' res hrel hr => hIH b xs m' hwp f hf s s' res hrel hr,
     hybClosed_of_mkJs tbl fuel Γ Q X frame_ls vs ls_d' bs
       (fun b' xs m' hwp f hf s s' res hrel hr => hIH b' xs m' hwp f hf s s' res hrel hr)⟩

/-- Soundness contract relating a reified flat-entry table to an environment `Γ`. -/
@[expose] def HybTblSound (Γ : Env) (tbl : List HybFlatEntry) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (tf : TFlat bs),
    hybLookupFlat tbl f as bs = some tf →
    ∀ xs m P E, Γ f as bs xs m P E →
      wp Γ P E (denote Val Cont tf (pushTup xs []) []) m

/-- Build `HybTblSound Γ (hybReifyFns sub)` from per-function `Fn.Wf` and `Γ → Func.wp Γ`. -/
theorem hybTblSound_of_wp {Γ : Env} {sub : List Fn}
    (hwf : ∀ fn ∈ sub, fn.Wf)
    (hwp : ∀ fn ∈ sub, ∀ xs m P E, Γ fn.name fn.as fn.rs xs m P E → Func.wp Γ fn.body xs m P E) :
    HybTblSound Γ (hybReifyFns sub) := by
  intro f as bs tf hl xs m P E hG
  dsimp only [hybLookupFlat] at hl
  cases hf : (hybReifyFns sub).find?
      (fun e => e.name == f && Ty.listBeq e.as as && Ty.listBeq e.rs bs) with
  | none => rw [hf] at hl; cases hl
  | some e =>
    rw [hf] at hl
    have hmemE := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    rcases List.mem_map.mp hmemE with ⟨fn, hfn, rfl⟩
    rcases hpred with ⟨⟨rfl, rfl⟩, rfl⟩
    dsimp only at hl
    cases hdec : listTyDecEq fn.rs fn.rs with
    | isFalse hne => exact absurd rfl hne
    | isTrue heq =>
      rw [hdec] at hl; cases hl
      exact Func.renorm_spec (hwf fn hfn) (hwp fn hfn xs m P E hG)

private theorem interpHybSlab_wp_sound_aux {Γ : Env} {tbl : List HybFlatEntry}
    (htbl : HybTblSound Γ tbl) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (HybFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs)
      (s s' : HybSlab) (res : Tup Val rs) (m : Mem 64),
      HybFramesRel tbl fuel Q ls_i ls_d →
      s.Rel m →
      wp Γ Q X (denote Val Cont tf vs ls_d) m →
      interpHybSlab tbl fuel ls_i vs tf s = some (res, s') →
      ∃ m', s'.Rel m' ∧ Q res m' := by
  intro fuel
  induction fuel using nat_strong_induction with
  | h fuel ih =>
    intro rs Q X ls_i ls_d vs tf s s' res m hFrel hSrel hwp hrun
    cases fuel with
    | zero => cases hrun
    | succ fuel =>
      have hle : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hlt : fuel < fuel + 1 := Nat.lt_succ_self fuel
      have hFrel' := hybFramesRel_mono hle hFrel
      cases tf with
      | let_ op k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs op.args with
        | none => rw [hargs] at hwp; exact hwp.elim
        | some dargs =>
          rw [hargs] at hwp; dsimp only [wp] at hwp
          rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, hev, hwp_k⟩
          have hop : hybEvalOp vs op = some r := by
            dsimp only [hybEvalOp]; rw [hybEvalArgs_of_denoteArgs hargs]; exact hev
          dsimp only [interpHybSlab] at hrun; rw [hop] at hrun
          exact ih fuel hlt Q X ls_i ls_d (pushTup r vs) k s s' res m hFrel' hSrel hwp_k hrun
      | load t a k =>
        dsimp only [denote] at hwp
        cases ha : denoteArg vs a with
        | none => rw [ha] at hwp; exact hwp.elim
        | some da =>
          rw [ha] at hwp; dsimp only [wp] at hwp
          rcases hwp with ⟨v, hload, hwp_k⟩
          dsimp only [interpHybSlab] at hrun; rw [hybEvalArg_of_denoteArg ha] at hrun
          dsimp only at hrun
          cases hv : s.loadVal t da.val with
          | none => rw [hv] at hrun; cases hrun
          | some v' =>
            rw [hv] at hrun; dsimp only at hrun
            have hveq : v' = v := by
              have h1 := HybSlab.loadVal_eq hSrel hv
              rw [hload, Option.some.injEq] at h1; exact h1.symm
            subst hveq
            exact ih fuel hlt Q X ls_i ls_d (⟨t, v'⟩ :: vs) k s s' res m hFrel' hSrel hwp_k hrun
      | store v a k =>
        dsimp only [denote] at hwp
        cases hv : denoteArg vs v with
        | none => rw [hv] at hwp; exact hwp.elim
        | some dv =>
          cases ha : denoteArg vs a with
          | none => rw [hv, ha] at hwp; exact hwp.elim
          | some da =>
            rw [hv, ha] at hwp; dsimp only [wp] at hwp
            rcases hwp with ⟨_, hwp_k⟩
            dsimp only [interpHybSlab] at hrun
            rw [hybEvalArg_of_denoteArg hv, hybEvalArg_of_denoteArg ha] at hrun
            dsimp only at hrun
            cases hst : s.storeMem _ da.val dv.val with
            | none => rw [hst] at hrun; cases hrun
            | some s1 =>
              rw [hst] at hrun; dsimp only at hrun
              exact ih fuel hlt Q X ls_i ls_d vs k s1 s' res
                (LeanQbe.T.storeMem m _ da.val dv.val) hFrel' (HybSlab.storeMem_rel hSrel hst).2
                hwp_k hrun
      | call f bs args k =>
        dsimp only [denote] at hwp
        cases ha : denoteArgs vs args with
        | none => rw [ha] at hwp; exact hwp.elim
        | some dargs =>
          rw [ha] at hwp; dsimp only [wp] at hwp
          rcases hwp with ⟨P, E, hG, hP, _⟩
          dsimp only [interpHybSlab] at hrun; rw [hybEvalArgs_of_denoteArgs ha] at hrun
          dsimp only at hrun
          cases hl : hybLookupFlat tbl f _ bs with
          | none => rw [hl] at hrun; cases hrun
          | some calleeTf =>
            rw [hl] at hrun; dsimp only at hrun
            cases hc : interpHybSlab tbl fuel [] (pushTup (vals dargs) []) calleeTf s with
            | none => rw [hc] at hrun; cases hrun
            | some p =>
              rcases p with ⟨rets, s1⟩; rw [hc] at hrun; dsimp only at hrun
              have hwp_c := htbl f _ bs calleeTf hl (vals dargs) m P E hG
              obtain ⟨m1, hrel1, hPrets⟩ := ih fuel hlt P E [] [] (pushTup (vals dargs) [])
                calleeTf s s1 rets m .nil hSrel hwp_c hc
              exact ih fuel hlt Q X ls_i ls_d (pushTup rets vs) k s1 s' res m1 hFrel' hrel1
                (hP rets m1 hPrets) hrun
      | jnz c t e =>
        dsimp only [denote] at hwp
        cases hc : denoteArg vs c with
        | none => rw [hc] at hwp; exact hwp.elim
        | some dc =>
          rw [hc] at hwp; dsimp only [wp] at hwp
          dsimp only [interpHybSlab] at hrun; rw [hybEvalArg_of_denoteArg hc] at hrun
          cases hval : dc.val with
          | true =>
            rw [hval] at hrun; dsimp only at hrun
            exact ih fuel hlt Q X ls_i ls_d vs t s s' res m hFrel' hSrel (hwp.1 hval) hrun
          | false =>
            rw [hval] at hrun; dsimp only at hrun
            exact ih fuel hlt Q X ls_i ls_d vs e s s' res m hFrel' hSrel (hwp.2 hval) hrun
      | jump j args =>
        dsimp only [denote] at hwp
        cases hj : lookupL ls_d _ j with
        | none => rw [hj] at hwp; exact hwp.elim
        | some j' =>
          cases ha : denoteArgs vs args with
          | none => rw [hj, ha] at hwp; exact hwp.elim
          | some dargs =>
            rw [hj, ha] at hwp; dsimp only [wp] at hwp
            rcases hybFramesRel_lookup hFrel _ j j' hj with ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩
            dsimp only [interpHybSlab] at hrun
            rw [hybEvalArgs_of_denoteArgs ha, hlook] at hrun; dsimp only at hrun
            cases hdec : listTyDecEq _ _ with
            | isFalse hne => exact absurd rfl hne
            | isTrue heq =>
              cases heq; rw [hdec] at hrun; dsimp only at hrun
              exact hcont fuel hle (vals dargs) m s s' res hwp hSrel hrun
      | ret vs' =>
        dsimp only [denote] at hwp
        cases ha : denoteArgs vs vs' with
        | none => rw [ha] at hwp; exact hwp.elim
        | some dargs =>
          rw [ha] at hwp; dsimp only [wp] at hwp
          dsimp only [interpHybSlab] at hrun; rw [hybEvalArgs_of_denoteArgs ha] at hrun
          dsimp only at hrun; cases hrun; exact ⟨m, hSrel, hwp⟩
      | exit _ _ => cases hrun
      | hlt => cases hrun
      | group bodies k =>
        dsimp only [denote, wp] at hwp
        let frame := HybFrame.ofTBlocks bodies vs
        let Js := hybMkJs tbl fuel Q bodies (frame :: ls_i) vs
        have hrel_frame := hybEntriesRel_ofTBlocks tbl fuel Q (frame :: ls_i) vs bodies
        have hrel' : HybFramesRel tbl fuel Q (frame :: ls_i) (pushTup Js ls_d) := by
          rw [pushTup_append Js ls_d]
          exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hFrel'
        have hclosed : Closed Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js := by
          apply hybClosed_of_mkJs tbl fuel Γ Q X (frame :: ls_i) vs (pushTup Js ls_d) bodies
          intro _ b' xs' m' hwp_b f hf s0 s0' res0 hSrel0 hr0
          exact ih f (Nat.lt_succ_of_le hf) Q X (frame :: ls_i) (pushTup Js ls_d)
            (pushTup xs' vs) b' s0 s0' res0 m' (hybFramesRel_mono hf hrel') hSrel0 hwp_b hr0
        dsimp only [interpHybSlab] at hrun
        exact ih fuel hlt Q X (frame :: ls_i) (pushTup Js ls_d) vs k s s' res m hrel' hSrel
          (hwp Js hclosed) hrun

/-- Top-level `Func.wp` soundness for `interpHybSlab`: any terminating run produces a concrete
post-memory `m'` satisfying `Q res m'`. -/
theorem interpHybSlab_func_wp_sound {Γ : Env} {tbl : List HybFlatEntry}
    (htbl : HybTblSound Γ tbl) {as rs : List Ty} {body : Func as rs} (hwf : Func.Wf body)
    (fuel : Nat) {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    {s s' : HybSlab} {res : Tup Val rs}
    (hrel : s.Rel m) (hwp : Func.wp Γ body xs m Q X)
    (hrun : interpHybSlab tbl fuel [] (pushTup xs []) (reifyFunc body) s = some (res, s')) :
    ∃ m' : Mem 64, s'.Rel m' ∧ Q res m' :=
  interpHybSlab_wp_sound_aux htbl fuel Q X [] [] (pushTup xs []) (reifyFunc body) s s' res m
    .nil hrel (Func.renorm_spec hwf hwp) hrun

/-! ## 3. Generic `callsOk` & `List.filter` Helpers for Acyclic Module Deduplication -/

mutual
theorem expr_callsOk_mono {s₁ s₂ : List SigEntry} {ex : List Sym}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) → e.callsOk s₁ ex → e.callsOk s₂ ex
  | .let_ _ k, hc => expr_callsOk_mono hsub (k (Tup.units _)) hc
  | .load _ _ k, hc => expr_callsOk_mono hsub (k ()) hc
  | .store _ _ k, hc => expr_callsOk_mono hsub k hc
  | .call _ _ k, hc => ⟨hsub _ hc.1, expr_callsOk_mono hsub (k (Tup.units _)) hc.2⟩
  | .jnz _ t e, hc => ⟨expr_callsOk_mono hsub t hc.1, expr_callsOk_mono hsub e hc.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, hc => hc
  | .group bodies k, hc =>
    ⟨blocks_callsOk_mono hsub (bodies (Tup.units _)) hc.1,
     expr_callsOk_mono hsub (k (Tup.units _)) hc.2⟩

theorem blocks_callsOk_mono {s₁ s₂ : List SigEntry} {ex : List Sym}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk s₁ ex → bs.callsOk s₂ ex
  | _, .nil, _ => trivial
  | _, .cons b bs, hc =>
    ⟨expr_callsOk_mono hsub (b (Tup.units _)) hc.1, blocks_callsOk_mono hsub bs hc.2⟩
end

theorem filter_split_exists {α : Type _} (p : α → Bool) :
    ∀ {xs pre' post' : List α} {a : α},
      xs.filter p = pre' ++ a :: post' →
      ∃ pre post, xs = pre ++ a :: post ∧ pre.filter p = pre'
  | [], pre', _, _, h => by cases pre' <;> simp at h
  | x :: xs, pre', post', a, h => by
    simp only [List.filter_cons] at h
    cases hx : p x with
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, post, hxs, hpre⟩ := filter_split_exists p h
      exact ⟨x :: pre, post, by rw [hxs]; rfl, by simp [hx, hpre]⟩
    | true =>
      simp only [hx, ↓reduceIte] at h
      cases pre' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact ⟨[], xs, by rw [h.1]; rfl, rfl⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨pre, post, hxs, hpre⟩ := filter_split_exists p h.2
        exact ⟨x :: pre, post, by rw [hxs]; rfl,
          by rw [List.filter_cons, hx]; simp only [↓reduceIte, h.1, hpre]⟩

end LeanQbe.T.Examples.Cec.HybSlab

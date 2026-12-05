/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.Proofs.FullNv
import LeanQbe.T.Examples.Cec.Build.Flat
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Deterministic `SlabMem` `Func.wp` Completeness for CEC v2 NV Witnesses (`Cec.NvSlabWp`)

Arch-free (`0` `Amd64`/`Arm64` imports) helper proving completeness of deterministic flat-slab
execution with respect to `Func.wp` for `cecPlanLinkedMod`, yielding `nvPlanEnv` (extending
`cecPlanLinkedEnv` with exact `20#64` accept and `10#64` CEX concrete-slab witnesses) for
machine-code non-vacuity in `Cec.LinkedPlanBridge`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.NvSlabWp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.KissatLink
open Kraken

/-! ## 1. Pure Binary-Tree Slab Memory -/

private inductive NvBTree where
  | leaf (b : UInt8)
  | node (l r : NvBTree)

private def NvBTree.zero : Nat → NvBTree
  | 0 => .leaf 0
  | d + 1 => let t := NvBTree.zero d; .node t t

private def NvBTree.get : Nat → NvBTree → Nat → UInt8
  | 0, .leaf b, _ => b
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then NvBTree.get d l (idx / 2) else NvBTree.get d r (idx / 2)
  | _, _, _ => 0

private def NvBTree.set : Nat → NvBTree → Nat → UInt8 → NvBTree
  | 0, .leaf _, _, v => .leaf v
  | d + 1, .node l r, idx, v =>
    if idx % 2 == 0 then .node (NvBTree.set d l (idx / 2) v) r
    else .node l (NvBTree.set d r (idx / 2) v)
  | _, t, _, _ => t

private def NvBTree.setBytesAux (d : Nat) (t : NvBTree) (off : Nat) : List UInt8 → NvBTree
  | [] => t
  | b :: bs => NvBTree.setBytesAux d (NvBTree.set d t off b) (off + 1) bs

private def NvBTree.getBytesAux (d : Nat) (t : NvBTree) (off : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => NvBTree.get d t off :: NvBTree.getBytesAux d t (off + 1) n

private inductive NvBTree.Wf : Nat → NvBTree → Prop where
  | leaf (b : UInt8) : NvBTree.Wf 0 (.leaf b)
  | node {d l r} : NvBTree.Wf d l → NvBTree.Wf d r → NvBTree.Wf (d + 1) (.node l r)

private theorem NvBTree.zero_wf : ∀ d, NvBTree.Wf d (NvBTree.zero d)
  | 0 => .leaf 0
  | d + 1 => .node (NvBTree.zero_wf d) (NvBTree.zero_wf d)

private theorem NvBTree.get_zero : ∀ d idx, NvBTree.get d (NvBTree.zero d) idx = 0
  | 0, _ => rfl
  | d + 1, idx => by
    dsimp only [NvBTree.zero, NvBTree.get]
    split <;> exact NvBTree.get_zero d (idx / 2)

private theorem NvBTree.set_wf {d t} (hwf : NvBTree.Wf d t) (idx : Nat) (v : UInt8) :
    NvBTree.Wf d (NvBTree.set d t idx v) := by
  induction hwf generalizing idx with
  | leaf _ => exact .leaf v
  | node hl hr ihl ihr =>
    dsimp only [NvBTree.set]
    split
    · exact .node (ihl (idx / 2)) hr
    · exact .node hl (ihr (idx / 2))

private theorem NvBTree.setBytesAux_wf {d t} (hwf : NvBTree.Wf d t) (off : Nat) (bs : List UInt8) :
    NvBTree.Wf d (NvBTree.setBytesAux d t off bs) := by
  induction bs generalizing t off with
  | nil => exact hwf
  | cons b bs ih => exact ih (NvBTree.set_wf hwf off b) (off + 1)

private theorem NvBTree.get_set_self {d t} (hwf : NvBTree.Wf d t) (idx : Nat) (v : UInt8) :
    NvBTree.get d (NvBTree.set d t idx v) idx = v := by
  induction hwf generalizing idx with
  | leaf _ => rfl
  | node _ _ ihl ihr =>
    dsimp only [NvBTree.set]
    split
    · rename_i h
      simp only [NvBTree.get, h, ↓reduceIte]
      exact ihl (idx / 2)
    · rename_i h
      simp only [NvBTree.get, h]
      exact ihr (idx / 2)

private theorem NvBTree.get_set_ne {d t} (hwf : NvBTree.Wf d t) {i j : Nat}
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) (hne : i ≠ j) (v : UInt8) :
    NvBTree.get d (NvBTree.set d t i v) j = NvBTree.get d t j := by
  induction hwf generalizing i j with
  | leaf _ => omega
  | @node d' _ _ _ _ ihl ihr =>
    have hp : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only [NvBTree.set, NvBTree.get]
    by_cases hi0 : (i % 2 == 0) = true <;> by_cases hj0 : (j % 2 == 0) = true
    · simp only [hi0, hj0, ↓reduceIte, NvBTree.get]
      have hdiv : i / 2 ≠ j / 2 := by simp only [beq_iff_eq] at hi0 hj0; omega
      exact ihl (by omega) (by omega) hdiv
    · simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte, NvBTree.get]
    · simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte, NvBTree.get]
    · simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte, NvBTree.get]
      have hdiv : i / 2 ≠ j / 2 := by simp only [beq_iff_eq] at hi0 hj0; omega
      exact ihr (by omega) (by omega) hdiv

private theorem NvBTree.get_setBytesAux_out {d t} (hwf : NvBTree.Wf d t) {off idx : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 2 ^ d) (hidx : idx < 2 ^ d)
    (hout : idx < off ∨ off + bs.length ≤ idx) :
    NvBTree.get d (NvBTree.setBytesAux d t off bs) idx = NvBTree.get d t idx := by
  induction bs generalizing t off with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hout
    dsimp only [NvBTree.setBytesAux]
    rw [ih (NvBTree.set_wf hwf off b) (by omega) (by omega)]
    exact NvBTree.get_set_ne hwf (by omega) hidx (by omega) b

private theorem NvBTree.get_setBytesAux_in {d t} (hwf : NvBTree.Wf d t) {off k : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 2 ^ d) (hk : k < bs.length) :
    NvBTree.get d (NvBTree.setBytesAux d t off bs) (off + k) = bs[k] := by
  induction bs generalizing t off k with
  | nil => simp at hk
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hk
    dsimp only [NvBTree.setBytesAux]
    cases k with
    | zero =>
      rw [Nat.add_zero]
      rw [NvBTree.get_setBytesAux_out (NvBTree.set_wf hwf off b) (by omega) (by omega) (by omega)]
      exact NvBTree.get_set_self hwf off b
    | succ k' =>
      have hshift : off + (k' + 1) = (off + 1) + k' := by omega
      rw [hshift]
      exact ih (NvBTree.set_wf hwf off b) (by omega) (by omega)

private structure NvSlabMem where
  base : BitVec 64
  len : Nat
  tree : NvBTree

private def NvSlabMem.loadBytes (s : NvSlabMem) (a : BitVec 64) (n : Nat) : Option (List UInt8) :=
  let off := (a - s.base).toNat
  if off + n ≤ s.len then some (NvBTree.getBytesAux 10 s.tree off n) else none

private def NvSlabMem.loadInt (s : NvSlabMem) (a : BitVec 64) (n : Nat) : Option Int :=
  (s.loadBytes a n).map Int.ofBytes

private def NvSlabMem.loadVal (s : NvSlabMem) (t : Ty) (a : BitVec 64) : Option (Val t) :=
  (s.loadInt a t.bytes).bind fun i =>
    match t with
    | .bool => if i == 0 || i == 1 then some (i == 1) else none
    | .bits n => some (ofBits (.bits n) (BitVec.ofInt n i))
    | .float f => some (ofBits (.float f) (BitVec.ofInt f.width i))
    | .pair x y => some (ofBits (.pair x y) (BitVec.ofInt (x.size + y.size) i))

private def NvSlabMem.storeMem (s : NvSlabMem) (t : Ty) (a : BitVec 64) (v : Val t) :
    Option NvSlabMem :=
  let off := (a - s.base).toNat
  if off + t.bytes ≤ s.len then
    let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
    some { s with tree := NvBTree.setBytesAux 10 s.tree off bs }
  else
    none

private def NvSlabMem.Rel (s : NvSlabMem) (m : Mem 64) : Prop :=
  s.len ≤ 1024 ∧ NvBTree.Wf 10 s.tree ∧
    ∀ p : BitVec 64,
      m[p]? =
        if (p - s.base).toNat < s.len then some (NvBTree.get 10 s.tree (p - s.base).toNat)
        else none

private theorem mapM_id_map_some {α : Type _} (xs : List α) {β : Type _} (f : α → β) :
    (xs.map (fun x => some (f x))).mapM id = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, id_eq, ih]
    rfl

private theorem NvBTree.getBytesAux_eq_map (d : Nat) (t : NvBTree) :
    ∀ (n off : Nat),
      NvBTree.getBytesAux d t off n = (List.range n).map (fun i => NvBTree.get d t (off + i))
  | 0, _ => rfl
  | n + 1, off => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    dsimp only [NvBTree.getBytesAux, Function.comp_def]
    rw [Nat.add_zero, NvBTree.getBytesAux_eq_map d t n (off + 1)]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [Nat.add_assoc, Nat.add_comm 1 i]

private theorem bv64_add_sub_comm (a b c : BitVec 64) : a + b - c = (a - c) + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  omega

private theorem bv64_sub_add_sub (p a base : BitVec 64) : p - base = (a - base) + (p - a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have hp := p.isLt; have ha := a.isLt; have hb := base.isLt
  omega

private theorem bv64_sub_eq_sub_sub (p a base : BitVec 64) : p - a = (p - base) - (a - base) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub]
  have hp := p.isLt; have ha := a.isLt; have hb := base.isLt
  omega

private theorem sub_add_ofNat_toNat {a base : BitVec 64} {i : Nat}
    (h : (a - base).toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i - base).toNat = (a - base).toNat + i := by
  rw [bv64_add_sub_comm, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem NvSlabMem.loadBytes_eq {s : NvSlabMem} {m : Mem 64} (hrel : s.Rel m)
    {a : BitVec 64} {n : Nat} {bs : List UInt8} (hl : s.loadBytes a n = some bs) :
    m.loadBytes a n = some bs := by
  rcases hrel with ⟨hlen, _, hget⟩
  dsimp only [NvSlabMem.loadBytes] at hl
  split at hl
  · rename_i hfit
    cases hl
    rw [mem_loadBytes_def]
    have hmap : (List.range n).map (fun i => m.get? (a + BitVec.ofNat 64 i)) =
        (List.range n).map (fun i => some (NvBTree.get 10 s.tree ((a - s.base).toNat + i))) := by
      apply List.map_congr_left
      intro i hi
      have hi' : i < n := List.mem_range.mp hi
      have hsub := sub_add_ofNat_toNat (a := a) (base := s.base) (i := i) (by omega)
      rw [Std.ExtHashMap.get?_eq_getElem?, hget, hsub]
      have hlt : (a - s.base).toNat + i < s.len := by omega
      simp only [hlt, ↓reduceIte]
    rw [hmap, mapM_id_map_some, NvBTree.getBytesAux_eq_map]
  · cases hl

private theorem NvSlabMem.loadVal_eq {s : NvSlabMem} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {a : BitVec 64} {v : Val t} (hl : s.loadVal t a = some v) :
    LeanQbe.T.loadVal m t a = some v := by
  dsimp only [NvSlabMem.loadVal, NvSlabMem.loadInt] at hl
  cases hlb : s.loadBytes a t.bytes with
  | none => rw [hlb] at hl; cases hl
  | some bs =>
    rw [hlb] at hl
    dsimp only [LeanQbe.T.loadVal]
    rw [mem_loadInt_def, NvSlabMem.loadBytes_eq hrel hlb]
    exact hl

private theorem NvSlabMem.storeMem_rel {s s' : NvSlabMem} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {a : BitVec 64} {v : Val t} (hs : s.storeMem t a v = some s') :
    (∃ i, m.loadInt a t.bytes = some i) ∧ s'.Rel (LeanQbe.T.storeMem m t a v) := by
  rcases hrel with ⟨hlen, hwf, hget⟩
  dsimp only [NvSlabMem.storeMem] at hs
  split at hs
  · rename_i hfit
    cases hs
    have hlb : m.loadBytes a t.bytes =
        some (NvBTree.getBytesAux 10 s.tree (a - s.base).toNat t.bytes) :=
      NvSlabMem.loadBytes_eq ⟨hlen, hwf, hget⟩
        (by dsimp only [NvSlabMem.loadBytes]; simp only [hfit, ↓reduceIte])
    refine ⟨⟨Int.ofBytes _, by rw [mem_loadInt_def, hlb]; rfl⟩, ?_⟩
    let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
    have hbsLen : bs.length = t.bytes := Int.toBytes_length _ _
    refine ⟨hlen, NvBTree.setBytesAux_wf hwf _ bs, fun p => ?_⟩
    dsimp only [LeanQbe.T.storeMem]
    rw [mem_storeInt_def, mem_storeBytes_def, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union, get?_At bs a p (by omega)]
    by_cases hpa : (p - a).toNat < bs.length
    · rw [List.getElem?_eq_getElem hpa, Option.some_or]
      have hps : (p - s.base).toNat = (a - s.base).toNat + (p - a).toNat := by
        rw [bv64_sub_add_sub p a s.base, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hlt : (p - s.base).toNat < s.len := by omega
      simp only [hlt, ↓reduceIte]
      rw [hps, NvBTree.get_setBytesAux_in hwf (by omega) hpa]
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
        rw [NvBTree.get_setBytesAux_out hwf (by omega) (by omega) hout]
      · simp only [hlt, ↓reduceIte]
  · cases hs

/-! ## 2. Deterministic Non-Float `OpCode` Evaluator & `wp` Completeness -/

private def opCodeIsDet : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .fadd _ | _, _, .fsub _ | _, _, .fmul _ | _, _, .fdiv _
  | _, _, .ffma _ | _, _, .fsqrt _ | _, _, .fneg _ | _, _, .fabs _
  | _, _, .fcmp _ _ _ _ | _, _, .fptoui _ _ | _, _, .fptosi _ _
  | _, _, .uitofp _ _ | _, _, .sitofp _ _ | _, _, .fcvt _ _ => false
  | _, _, _ => true

private theorem opCode_wp_of_det_eval? :
    {sig rs : List Ty} → (c : OpCode sig rs) → (args : Tup Val sig) →
    {res : Tup Val rs} → (post : Tup Val rs → Prop) →
    opCodeIsDet c = true → c.eval? args = some res → post res → c.wp args post
  | _, _, .copy _, (_, ()), _, _, _, h, hp | _, _, .not _, (_, ()), _, _, _, h, hp
  | _, _, .clz _, (_, ()), _, _, _, h, hp | _, _, .cls _, (_, ()), _, _, _, h, hp
  | _, _, .rbit _, (_, ()), _, _, _, h, hp | _, _, .ctz _, (_, ()), _, _, _, h, hp
  | _, _, .popcnt _, (_, ()), _, _, _, h, hp | _, _, .ofBool _, (_, ()), _, _, _, h, hp
  | _, _, .unpair _ _, (_, ()), _, _, _, h, hp | _, _, .bitcast _ _ _, (_, ()), _, _, _, h, hp
  | _, _, .and _, (_, _, ()), _, _, _, h, hp | _, _, .or _, (_, _, ()), _, _, _, h, hp
  | _, _, .xor _, (_, _, ()), _, _, _, h, hp | _, _, .umulw _, (_, _, ()), _, _, _, h, hp
  | _, _, .smulw _, (_, _, ()), _, _, _, h, hp | _, _, .udiv0 _, (_, _, ()), _, _, _, h, hp
  | _, _, .sdiv0 _, (_, _, ()), _, _, _, h, hp | _, _, .mkpair _ _, (_, _, ()), _, _, _, h, hp
  | _, _, .sha256msg1, (_, _, ()), _, _, _, h, hp | _, _, .sha256msg2, (_, _, ()), _, _, _, h, hp
  | _, _, .ternlog _ _, (_, _, _, ()), _, _, _, h, hp
  | _, _, .fshl _, (_, _, _, ()), _, _, _, h, hp | _, _, .fshr _, (_, _, _, ()), _, _, _, h, hp
  | _, _, .select _, (_, _, _, ()), _, _, _, h, hp | _, _, .addc _, (_, _, _, ()), _, _, _, h, hp
  | _, _, .subb _, (_, _, _, ()), _, _, _, h, hp
  | _, _, .sha256rnds2, (_, _, _, ()), _, _, _, h, hp
  | _, _, .prefetch _, (_, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; cases h; exact hp
  | _, _, .blend _ _ rfl, (_, _, _, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; cases h; exact hp
  | _, _, .add t, (_, _, ()), _, _, _, h, hp | _, _, .sub t, (_, _, ()), _, _, _, h, hp
  | _, _, .mul t, (_, _, ()), _, _, _, h, hp | _, _, .neg t, (_, ()), _, _, _, h, hp
  | _, _, .shl t, (_, _, ()), _, _, _, h, hp | _, _, .lshr t, (_, _, ()), _, _, _, h, hp
  | _, _, .ashr t, (_, _, ()), _, _, _, h, hp | _, _, .rotl t, (_, _, ()), _, _, _, h, hp
  | _, _, .rotr t, (_, _, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp]
    cases hf : t.hasFloat
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h; exact hp
    · simp only [hf, ↓reduceIte] at h; cases h
  | _, _, .cmp _ t _ rfl, (_, _, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp]
    cases hf : t.hasFloat
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, cast_eq] at h ⊢; cases h; exact hp
    · simp only [hf, ↓reduceIte] at h; cases h
  | _, _, .bswap t, (_, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp]
    cases hb : t.bswapOk
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h; exact hp
  | _, _, .zext m n, (_, ()), _, _, _, h, hp | _, _, .sext m n, (_, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp]
    split at h
    · rename_i hle; cases h; exact ⟨hle, hp⟩
    · cases h
  | _, _, .trunc m n, (_, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp]
    split at h
    · rename_i hle; cases h; exact ⟨hle, hp⟩
    · cases h
  | _, _, .udiv _, (_, _, ()), _, _, _, h, hp | _, _, .urem _, (_, _, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp]
    split at h
    · rename_i hne; cases h; exact ⟨hne, hp⟩
    · cases h
  | _, _, .sdiv _, (_, _, ()), _, _, _, h, hp | _, _, .srem _, (_, _, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp]
    split at h
    · rename_i hdef; cases h; exact ⟨hdef, hp⟩
    · cases h
  | _, _, .shufd t _, (_, ()), _, _, _, h, hp | _, _, .shufb t, (_, _, ()), _, _, _, h, hp
  | _, _, .alignr t _, (_, _, ()), _, _, _, h, hp
  | _, _, .blendw t _, (_, _, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp]
    split at h
    · rename_i hsz; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsz
      exact ⟨hsz.1, hsz.2, hp⟩
    · cases h
  | _, _, .fadd _, _, _, _, hd, _, _ | _, _, .fsub _, _, _, _, hd, _, _
  | _, _, .fmul _, _, _, _, hd, _, _ | _, _, .fdiv _, _, _, _, hd, _, _
  | _, _, .ffma _, _, _, _, hd, _, _ | _, _, .fsqrt _, _, _, _, hd, _, _
  | _, _, .fneg _, _, _, _, hd, _, _ | _, _, .fabs _, _, _, _, hd, _, _
  | _, _, .fcmp _ _ _ _, _, _, _, hd, _, _ | _, _, .fptoui _ _, _, _, _, hd, _, _
  | _, _, .fptosi _ _, _, _, _, hd, _, _ | _, _, .uitofp _ _, _, _, _, hd, _, _
  | _, _, .sitofp _ _, _, _, _, hd, _, _ | _, _, .fcvt _ _, _, _, _, hd, _, _ => by
    cases hd

/-! ## 3. Flat Slab Interpreter & `Func.wp` Completeness -/

private structure NvSlabFrame (rs : List Ty) where
  entries : List ((_ : List Ty) × TFlat rs)
  vs : List ((t : Ty) × Val t)

private def nvPushBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig →
    List ((_ : List Ty) × TFlat rs) → List ((_ : List Ty) × TFlat rs)
  | [], .nil, acc => acc
  | _ :: _, .cons (ts := ts) b bs, acc => nvPushBlocks bs (⟨ts, b⟩ :: acc)

private def NvSlabFrame.ofTBlocks {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (vs : List ((t : Ty) × Val t)) : NvSlabFrame rs :=
  ⟨nvPushBlocks bodies [], vs⟩

private def nvLookupLabel {rs : List Ty} : List (NvSlabFrame rs) → Nat →
    Option ((_ : List Ty) × TFlat rs × List ((t : Ty) × Val t) × List (NvSlabFrame rs))
  | [], _ => none
  | frame :: rest, j =>
    if j < frame.entries.length then
      match listGet? frame.entries j with
      | some ⟨ts, b⟩ => some ⟨ts, b, frame.vs, frame :: rest⟩
      | none => none
    else
      nvLookupLabel rest (j - frame.entries.length)

private def nvEvalArg (vs : List ((t : Ty) × Val t)) {t : Ty} : Arg K t → Option (Val t)
  | .var i => lookupV vs t i
  | .imm c => some c

private def nvEvalArgs (vs : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match nvEvalArg vs a, nvEvalArgs vs as with
    | some v, some vs' => some (v, vs')
    | _, _ => none

private def nvEvalDetOp (vs : List ((t : Ty) × Val t)) {rs : List Ty}
    (op : Op K rs) : Option (Tup Val rs) :=
  if opCodeIsDet op.code then
    match nvEvalArgs vs op.args with
    | some args => op.code.eval? args
    | none => none
  else
    none

private structure NvFlatEntry where
  name : Sym
  as : List Ty
  rs : List Ty
  tf : TFlat rs

private def nvLookupFlat (tbl : List NvFlatEntry) (f : Sym) (as bs : List Ty) : Option (TFlat bs) :=
  match tbl.find? (fun e => e.name == f && Ty.listBeq e.as as && Ty.listBeq e.rs bs) with
  | some e =>
    match listTyDecEq e.rs bs with
    | isTrue h => some (h ▸ e.tf)
    | isFalse _ => none
  | none => none

private def nvInterpFlat (tbl : List NvFlatEntry) (fuel : Nat) {rs : List Ty}
    (ls : List (NvSlabFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (s : NvSlabMem) : Option (Tup Val rs × NvSlabMem) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match nvEvalDetOp vs op with
      | some r => nvInterpFlat tbl fuel ls (pushTup r vs) k s
      | none => none
    | .load t a k =>
      match nvEvalArg vs a with
      | some a_val =>
        match s.loadVal t a_val with
        | some v => nvInterpFlat tbl fuel ls (⟨t, v⟩ :: vs) k s
        | none => none
      | none => none
    | .store (t := t) v a k =>
      match nvEvalArg vs v, nvEvalArg vs a with
      | some v_val, some a_val =>
        match s.storeMem t a_val v_val with
        | some s' => nvInterpFlat tbl fuel ls vs k s'
        | none => none
      | _, _ => none
    | .call f (as := as) bs args k =>
      match nvEvalArgs vs args with
      | some vargs =>
        match nvLookupFlat tbl f as bs with
        | some calleeTf =>
          match nvInterpFlat tbl fuel [] (pushTup vargs []) calleeTf s with
          | some (rets, s') => nvInterpFlat tbl fuel ls (pushTup rets vs) k s'
          | none => none
        | none => none
      | none => none
    | .jnz c t e =>
      match nvEvalArg vs c with
      | some true => nvInterpFlat tbl fuel ls vs t s
      | some false => nvInterpFlat tbl fuel ls vs e s
      | none => none
    | .jump (ts := ts) j args =>
      match nvEvalArgs vs args with
      | some vargs =>
        match nvLookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
            nvInterpFlat tbl fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b s
          | isFalse _ => none
        | none => none
      | none => none
    | .ret vs' =>
      match nvEvalArgs vs vs' with
      | some rets => some (rets, s)
      | none => none
    | .exit _ _ => none
    | .hlt => none
    | .group bodies k =>
      nvInterpFlat tbl fuel (NvSlabFrame.ofTBlocks bodies vs :: ls) vs k s

private def nvSlabEnv (tbl : List NvFlatEntry) : Env :=
  fun f as bs xs m Q _X =>
    ∃ (tf : TFlat bs) (fuel : Nat) (s s' : NvSlabMem) (res : Tup Val bs),
      nvLookupFlat tbl f as bs = some tf ∧
      s.Rel m ∧
      nvInterpFlat tbl fuel [] (pushTup xs []) tf s = some (res, s') ∧
      ∀ m', s'.Rel m' → Q res m'

private theorem denoteArg_of_nvEvalArg {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {v : Val t} (h : nvEvalArg vs a = some v) :
    ∃ a' : Arg Val t, denoteArg vs a = some a' ∧ a'.val = v := by
  cases a with
  | var i =>
    dsimp only [nvEvalArg] at h
    exact ⟨.var v, by dsimp only [denoteArg]; rw [h], rfl⟩
  | imm c =>
    cases h
    exact ⟨.imm v, rfl, rfl⟩

private theorem denoteArgs_of_nvEvalArgs {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {vargs : Tup Val ts} →
    nvEvalArgs vs args = some vargs →
    ∃ dargs : Tup (Arg Val) ts, denoteArgs vs args = some dargs ∧ vals dargs = vargs
  | [], (), (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), _, h => by
    dsimp only [nvEvalArgs] at h
    cases h1 : nvEvalArg vs a with
    | none => rw [h1] at h; cases h
    | some v =>
      cases h2 : nvEvalArgs vs as with
      | none => rw [h1, h2] at h; cases h
      | some vs' =>
        rw [h1, h2] at h; cases h
        obtain ⟨da, hda, hva⟩ := denoteArg_of_nvEvalArg h1
        obtain ⟨das, hdas, hvas⟩ := denoteArgs_of_nvEvalArgs h2
        exact ⟨(da, das), by dsimp only [denoteArgs]; rw [hda, hdas], Prod.ext hva hvas⟩

private theorem nvPushBlocks_append {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    nvPushBlocks bodies acc = nvPushBlocks bodies [] ++ acc
  | [], .nil, _ => rfl
  | _ :: _, .cons (ts := ts) b bs, acc => by
    change nvPushBlocks bs (⟨ts, b⟩ :: acc) = nvPushBlocks bs [⟨ts, b⟩] ++ acc
    rw [nvPushBlocks_append bs (⟨ts, b⟩ :: acc), nvPushBlocks_append bs [⟨ts, b⟩]]
    simp only [List.append_assoc, List.singleton_append]

private inductive WpEntriesRel (tbl : List NvFlatEntry) (fuel : Nat) {rs : List Ty} (Q : Post rs)
    (ls_tgt : List (NvSlabFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : WpEntriesRel tbl fuel Q ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f < fuel, ∀ (xs : Tup Val ts) m' s s' res, s.Rel m' →
        nvInterpFlat tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
        (∀ m'', s'.Rel m'' → Q res m'') → J xs m') →
      WpEntriesRel tbl fuel Q ls_tgt vs_saved entries seg →
      WpEntriesRel tbl fuel Q ls_tgt vs_saved (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

private theorem wpEntriesRel_mono {tbl : List NvFlatEntry} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_tgt : List (NvSlabFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpEntriesRel tbl fuel' Q ls_tgt vs_saved entries seg) :
    WpEntriesRel tbl fuel Q ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.lt_of_lt_of_le hf hle)) ih

private theorem wpEntriesRel_append {tbl : List NvFlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (NvSlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : WpEntriesRel tbl fuel Q ls_tgt vs_saved e1 s1)
    (h2 : WpEntriesRel tbl fuel Q ls_tgt vs_saved e2 s2) :
    WpEntriesRel tbl fuel Q ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem wpEntriesRel_length {tbl : List NvFlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (NvSlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem wpEntriesRel_listGet? {tbl : List NvFlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (NvSlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : WpEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ h : ts = ts', ∀ f < fuel, ∀ (xs : Tup Val ts) m' s s' res, s.Rel m' →
          nvInterpFlat tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
          (∀ m'', s'.Rel m'' → Q res m'') → (h ▸ J) xs m'
      | none, none => True
      | _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact wpEntriesRel_listGet? hrest idx

private theorem wpEntriesRel_of_closed {tbl : List NvFlatEntry} {fuel : Nat} {rs : List Ty}
    {Γ : Env} {Q : Post rs} {X : XPost}
    {frame_ls : List (NvSlabFrame rs)} {vs : List ((t : Ty) × Val t)}
    {ls_d' : List ((ts : List Ty) × Cont ts)} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (Js : Tup Cont sig) →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d') Js →
    (∀ {ts : List Ty} (b : TFlat rs) (f : Nat), f < fuel →
      ∀ (xs : Tup Val ts) m' s s' res, s.Rel m' →
        nvInterpFlat tbl f frame_ls (pushTup xs vs) b s = some (res, s') →
        (∀ m'', s'.Rel m'' → Q res m'') →
        wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m') →
    WpEntriesRel tbl fuel Q frame_ls vs (nvPushBlocks bodies []) (pushTup Js [])
  | [], .nil, (), _, _ => .nil
  | ts :: _, .cons b bs, (J, Js), hcl, hIH => by
    change WpEntriesRel tbl fuel Q frame_ls vs
      (nvPushBlocks bs [⟨ts, b⟩]) (pushTup Js [⟨ts, J⟩])
    rw [nvPushBlocks_append bs [⟨ts, b⟩], pushTup_append Js [⟨ts, J⟩]]
    exact wpEntriesRel_append
      (wpEntriesRel_of_closed bs Js hcl.2 hIH)
      (.cons b J (fun f hf xs m' s s' res hrel hrun hQ =>
        hcl.1 xs m' (hIH b f hf xs m' s s' res hrel hrun hQ)) .nil)

private inductive WpFramesRel (tbl : List NvFlatEntry) (fuel : Nat) {rs : List Ty} (Q : Post rs) :
    List (NvSlabFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : WpFramesRel tbl fuel Q [] []
  | cons (frame : NvSlabFrame rs) (rest : List (NvSlabFrame rs))
      (seg ls_d' : List ((ts : List Ty) × Cont ts)) :
      WpEntriesRel tbl fuel Q (frame :: rest) frame.vs frame.entries seg →
      WpFramesRel tbl fuel Q rest ls_d' →
      WpFramesRel tbl fuel Q (frame :: rest) (seg ++ ls_d')

private theorem wpFramesRel_mono {tbl : List NvFlatEntry} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs}
    {ls_i : List (NvSlabFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : WpFramesRel tbl fuel' Q ls_i ls_d) :
    WpFramesRel tbl fuel Q ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hE _ ih =>
    exact .cons frame rest seg ls_d' (wpEntriesRel_mono hle hE) ih

private theorem wpFramesRel_lookup {tbl : List NvFlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_i : List (NvSlabFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : WpFramesRel tbl fuel Q ls_i ls_d) :
    ∀ {ts : List Ty} {j : Nat} {b : TFlat rs} {vs_tgt : List ((t : Ty) × Val t)}
      {ls_tgt : List (NvSlabFrame rs)},
      nvLookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
      ∃ J : Cont ts,
        lookupL ls_d ts j = some J ∧
        ∀ f < fuel, ∀ (xs : Tup Val ts) m' s s' res, s.Rel m' →
          nvInterpFlat tbl f ls_tgt (pushTup xs vs_tgt) b s = some (res, s') →
          (∀ m'', s'.Rel m'' → Q res m'') → J xs m' := by
  induction hrel with
  | nil =>
    intro ts j b vs_tgt ls_tgt hlook; cases hlook
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j b vs_tgt ls_tgt hlook
    have hlen : frame.entries.length = seg.length := wpEntriesRel_length hEntries
    dsimp only [nvLookupLabel] at hlook
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte] at hlook
      have hget := wpEntriesRel_listGet? hEntries j
      cases hg1 : listGet? frame.entries j with
      | none => rw [hg1] at hlook; cases hlook
      | some entry =>
        rcases entry with ⟨ts_e, b_e⟩
        rw [hg1] at hlook; cases hlook
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2] at hget; exact hget.elim
        | some entry' =>
          rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2] at hget
          rcases hget with ⟨rfl, hJ⟩
          refine ⟨J, ?_, hJ⟩
          dsimp only [lookupL]
          rw [listGet?_append_left seg ls_d' j (hlen ▸ hj_lt), hg2]
          dsimp only [castListTy]
          cases hdec : listTyDecEq ts ts with
          | isFalse hne => exact absurd rfl hne
          | isTrue _ => rfl
    · simp only [hj_lt, ↓reduceIte] at hlook
      obtain ⟨J, hl, hJ⟩ := ih hlook
      refine ⟨J, ?_, hJ⟩
      dsimp only [lookupL] at hl ⊢
      rw [listGet?_append_right seg ls_d' j (hlen ▸ Nat.le_of_not_lt hj_lt), ← hlen]
      exact hl

private theorem nvInterpFlat_wp_complete {tbl : List NvFlatEntry} {Γ : Env}
    (hΓ : ∀ f as bs xs m P E, nvSlabEnv tbl f as bs xs m P E → Γ f as bs xs m P E) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (NvSlabFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs)
      (s s' : NvSlabMem) (res : Tup Val rs) (m : Mem 64),
      WpFramesRel tbl fuel Q ls_i ls_d →
      s.Rel m →
      nvInterpFlat tbl fuel ls_i vs tf s = some (res, s') →
      (∀ m', s'.Rel m' → Q res m') →
      wp Γ Q X (denote Val Cont tf vs ls_d) m := by
  intro fuel
  induction fuel using nat_strong_induction with
  | h fuel ih =>
    intro rs Q X ls_i ls_d vs tf s s' res m hFrel hSrel hrun hQ
    cases fuel with
    | zero => cases hrun
    | succ fuel =>
      have hle : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hlt : fuel < fuel + 1 := Nat.lt_succ_self fuel
      have hFrel' := wpFramesRel_mono hle hFrel
      cases tf with
      | let_ op k =>
        dsimp only [nvInterpFlat] at hrun
        cases hop : nvEvalDetOp vs op with
        | none => rw [hop] at hrun; cases hrun
        | some r =>
          rw [hop] at hrun
          dsimp only [nvEvalDetOp] at hop
          cases hdet : opCodeIsDet op.code with
          | false => simp only [hdet, Bool.false_eq_true, ↓reduceIte] at hop; cases hop
          | true =>
            simp only [hdet, ↓reduceIte] at hop
            cases hargs : nvEvalArgs vs op.args with
            | none => rw [hargs] at hop; cases hop
            | some vargs =>
              rw [hargs] at hop
              obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_nvEvalArgs hargs
              dsimp only [denote]; rw [hdargs]; dsimp only [wp, Op.wp]; rw [hvals]
              exact opCode_wp_of_det_eval? op.code vargs _ hdet hop
                (ih fuel hlt Q X ls_i ls_d (pushTup r vs) k s s' res m hFrel' hSrel hrun hQ)
      | load t a k =>
        dsimp only [nvInterpFlat] at hrun
        cases ha : nvEvalArg vs a with
        | none => rw [ha] at hrun; cases hrun
        | some av =>
          rw [ha] at hrun; dsimp only at hrun
          cases hv : s.loadVal t av with
          | none => rw [hv] at hrun; cases hrun
          | some v =>
            rw [hv] at hrun; dsimp only at hrun
            obtain ⟨da, hda, hva⟩ := denoteArg_of_nvEvalArg ha
            dsimp only [denote]; rw [hda]; dsimp only [wp]; rw [hva]
            exact ⟨v, NvSlabMem.loadVal_eq hSrel hv,
              ih fuel hlt Q X ls_i ls_d (⟨t, v⟩ :: vs) k s s' res m hFrel' hSrel hrun hQ⟩
      | store v a k =>
        dsimp only [nvInterpFlat] at hrun
        cases hv : nvEvalArg vs v with
        | none => rw [hv] at hrun; cases hrun
        | some vv =>
          cases ha : nvEvalArg vs a with
          | none => rw [hv, ha] at hrun; cases hrun
          | some av =>
            rw [hv, ha] at hrun; dsimp only at hrun
            cases hst : s.storeMem _ av vv with
            | none => rw [hst] at hrun; cases hrun
            | some s1 =>
              rw [hst] at hrun; dsimp only at hrun
              obtain ⟨dv, hdv, hvv⟩ := denoteArg_of_nvEvalArg hv
              obtain ⟨da, hda, hav⟩ := denoteArg_of_nvEvalArg ha
              obtain ⟨hld, hrel1⟩ := NvSlabMem.storeMem_rel hSrel hst
              dsimp only [denote]; rw [hdv, hda]; dsimp only [wp]; rw [hvv, hav]
              exact ⟨hld,
                ih fuel hlt Q X ls_i ls_d vs k s1 s' res
                  (LeanQbe.T.storeMem m _ av vv) hFrel' hrel1 hrun hQ⟩
      | call f bs args k =>
        dsimp only [nvInterpFlat] at hrun
        cases ha : nvEvalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : nvLookupFlat tbl f _ bs with
          | none => rw [hl] at hrun; cases hrun
          | some calleeTf =>
            rw [hl] at hrun; dsimp only at hrun
            cases hc : nvInterpFlat tbl fuel [] (pushTup vargs []) calleeTf s with
            | none => rw [hc] at hrun; cases hrun
            | some p =>
              rcases p with ⟨rets, s1⟩
              rw [hc] at hrun; dsimp only at hrun
              obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_nvEvalArgs ha
              dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]
              refine ⟨fun r m1 => r = rets ∧ s1.Rel m1, X,
                hΓ _ _ _ _ _ _ _ ⟨calleeTf, fuel, s, s1, rets, hl, hSrel, hc,
                  fun m1 hm1 => ⟨rfl, hm1⟩⟩,
                fun r m1 ⟨hr, hm1⟩ => ?_,
                fun _ _ _ _ hX => hX⟩
              subst hr
              exact ih fuel hlt Q X ls_i ls_d (pushTup r vs) k s1 s' res m1 hFrel' hm1 hrun hQ
      | jnz c t e =>
        dsimp only [nvInterpFlat] at hrun
        cases hc : nvEvalArg vs c with
        | none => rw [hc] at hrun; cases hrun
        | some b =>
          obtain ⟨dc, hdc, hvc⟩ := denoteArg_of_nvEvalArg hc
          dsimp only [denote]; rw [hdc]; dsimp only [wp]; rw [hvc]
          cases b with
          | true =>
            rw [hc] at hrun; dsimp only at hrun
            exact ⟨fun _ => ih fuel hlt Q X ls_i ls_d vs t s s' res m hFrel' hSrel hrun hQ,
              (fun h => nomatch h)⟩
          | false =>
            rw [hc] at hrun; dsimp only at hrun
            exact ⟨(fun h => nomatch h),
              fun _ => ih fuel hlt Q X ls_i ls_d vs e s s' res m hFrel' hSrel hrun hQ⟩
      | jump j args =>
        dsimp only [nvInterpFlat] at hrun
        cases ha : nvEvalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : nvLookupLabel ls_i j with
          | none => rw [hl] at hrun; cases hrun
          | some entry =>
            rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
            rw [hl] at hrun; dsimp only at hrun
            cases hdec : listTyDecEq ts' _ with
            | isFalse _ => rw [hdec] at hrun; cases hrun
            | isTrue heq =>
              cases heq
              rw [hdec] at hrun; dsimp only at hrun
              obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_nvEvalArgs ha
              obtain ⟨J, hJlook, hJ⟩ := wpFramesRel_lookup hFrel hl
              dsimp only [denote]; rw [hJlook, hdargs]; dsimp only [wp]; rw [hvals]
              exact hJ fuel hlt vargs m s s' res hSrel hrun hQ
      | ret vs' =>
        dsimp only [nvInterpFlat] at hrun
        cases ha : nvEvalArgs vs vs' with
        | none => rw [ha] at hrun; cases hrun
        | some rets =>
          rw [ha] at hrun; cases hrun
          obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_nvEvalArgs ha
          dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]
          exact hQ m hSrel
      | exit _ _ => cases hrun
      | hlt => cases hrun
      | group bodies k =>
        dsimp only [nvInterpFlat] at hrun
        dsimp only [denote, wp]
        intro Js hclosed
        let frame := NvSlabFrame.ofTBlocks bodies vs
        have hrel_frame : ∀ f ≤ fuel,
            WpFramesRel tbl f Q (frame :: ls_i) (pushTup Js ls_d) := by
          intro f hf
          induction f using nat_strong_induction with
          | h f ihf =>
            have hE : WpEntriesRel tbl f Q (frame :: ls_i) vs frame.entries (pushTup Js []) := by
              refine wpEntriesRel_of_closed bodies Js hclosed ?_
              intro _ b' f' hf' xs' m' s0 s0' res0 hSrel0 hrun0 hQ0
              exact ih f' (by omega) Q X (frame :: ls_i) (pushTup Js ls_d)
                (pushTup xs' vs) b' s0 s0' res0 m'
                (ihf f' hf' (by omega)) hSrel0 hrun0 hQ0
            rw [pushTup_append Js ls_d]
            exact .cons frame ls_i (pushTup Js []) ls_d hE (wpFramesRel_mono (by omega) hFrel')
        exact ih fuel hlt Q X (frame :: ls_i) (pushTup Js ls_d) vs k s s' res m
          (hrel_frame fuel (Nat.le_refl _)) hSrel hrun hQ

/-! ## 4. Augmented `nvPlanEnv` & Concrete Accept / CEX Witnesses -/

private noncomputable def nvCecFlatTbl : List NvFlatEntry :=
  LeanQbe.T.Examples.Cec.Build.cecFlatFns.map fun tf => ⟨tf.name, tf.as, tf.rs, tf.body⟩

/-- Environment extending `cecPlanLinkedEnv` with deterministic concrete-slab `Func.wp` specs. -/
def nvPlanEnv : Env :=
  fun f as bs xs m Q X =>
    cecPlanLinkedEnv f as bs xs m Q X ∨ nvSlabEnv nvCecFlatTbl f as bs xs m Q X

private theorem nodup_map_eq_of_mem {α β : Type _} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (heq : f a = f b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

private theorem cecPlanLinked_wp :
    ∀ f ∈ cecPlanLinkedMod.fns, ∀ xs m Q X,
      cecPlanLinkedEnv f.name f.as f.rs xs m Q X → Func.wp cecPlanLinkedEnv f.body xs m Q X :=
  fun f hf => by
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
    exact (cecPlanLinked_moduleOk.fnsOk pre f post hsp).2.2

/-- Every function in `cecPlanLinkedMod` implements `nvPlanEnv`. -/
theorem nvPlanEnv_wp :
    ∀ f ∈ cecPlanLinkedMod.fns, ∀ xs m Q X,
      nvPlanEnv f.name f.as f.rs xs m Q X → Func.wp nvPlanEnv f.body xs m Q X := by
  intro f hf xs m Q X h
  rcases h with hOrig | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg)
      (cecPlanLinked_wp f hf xs m Q X hOrig)
  · rcases hSlab with ⟨tf, fuel, s, s', res, hlook, hSrel, hrun, hQ⟩
    dsimp only [nvLookupFlat] at hlook
    cases hfind : nvCecFlatTbl.find?
        (fun e => e.name == f.name && Ty.listBeq e.as f.as && Ty.listBeq e.rs f.rs) with
    | none => rw [hfind] at hlook; cases hlook
    | some e =>
      rw [hfind] at hlook
      have hmemE := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
      rcases List.mem_map.mp hmemE with ⟨tfn, htfn, rfl⟩
      have hcore : tfn.toFn ∈ cecCoreModule.fns := by
        rw [← LeanQbe.T.Examples.Cec.Build.cecFlatMod_fns_eq,
          LeanQbe.T.Examples.Cec.Build.cecFlatMod_fns_flat_eq]
        exact List.mem_map_of_mem htfn
      have hgM : tfn.toFn ∈ cecPlanLinkedMod.fns := List.mem_append_right _ hcore
      have hnd : (cecPlanLinkedMod.fns.map Fn.name).Nodup := by
        have := cecPlanLinked_moduleOk.nodup
        simpa [Module.namesNodup, Module.names, cecPlanLinkedMod, cecLinkedModOf,
          cecKbCoreModOf, Module.link, Module.inlinePlan,
          Kissat.Src.Full.kissatModule, List.map_nil, List.append_nil] using this
      have hgf : tfn.toFn = f := nodup_map_eq_of_mem hnd hgM hf hpred.1.1
      subst hgf
      dsimp only [TFlatFn.toFn] at hlook ⊢
      cases hdec : listTyDecEq tfn.rs tfn.rs with
      | isFalse hne => exact absurd rfl hne
      | isTrue _ =>
        rw [hdec] at hlook; cases hlook
        exact nvInterpFlat_wp_complete (Γ := nvPlanEnv)
          (fun _ _ _ _ _ _ _ hs => Or.inr hs)
          fuel Q X [] [] (pushTup xs []) tfn.body s s' res m .nil hSrel hrun hQ

/-- `nvPlanEnv` ignores exit continuations at `"cec_check_bytes"`. -/
theorem nvPlanEnv_noExit :
    ∀ args m Q X X',
      nvPlanEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] args m Q X →
      nvPlanEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] args m Q X' := by
  intro args m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (cecLinkedEnvOf_noExit _ _ _ _ _ _ _ _ _ h1)
  · exact Or.inr h2

private def nvAcceptSlab : NvSlabMem :=
  { base := nvWorkPtr
  , len := 668
  , tree := NvBTree.setBytesAux 10 (NvBTree.zero 10) 640 nvProbBs }

private def nvCexSlab : NvSlabMem :=
  { base := nvWorkPtr
  , len := 692
  , tree := NvBTree.setBytesAux 10
      (NvBTree.setBytesAux 10 (NvBTree.zero 10) 640 nvBadProbBs) 668 nvCexHintsBs }

private theorem nvAcceptSlab_rel : nvAcceptSlab.Rel nvMem := by
  refine ⟨by decide, NvBTree.setBytesAux_wf (NvBTree.zero_wf 10) _ _, fun p => ?_⟩
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvProbBs.length = 28 := rfl
  have hlen : nvSlabBytes.length = 668 := by
    rw [nvSlabBytes, List.length_append, hl_w, hl_p]
  dsimp only [nvMem]
  rw [get?_At nvSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  dsimp only [nvAcceptSlab]
  suffices h : ∀ idx : Nat,
      nvSlabBytes[idx]? =
        if idx < 668 then
          some (NvBTree.get 10 (NvBTree.setBytesAux 10 (NvBTree.zero 10) 640 nvProbBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 668
  · simp only [hlt, ↓reduceIte]
    rw [nvSlabBytes]
    by_cases hw : idx < 640
    · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
      simp only [hw, ↓reduceIte]
      rw [NvBTree.get_setBytesAux_out (NvBTree.zero_wf 10) (by rw [hl_p]; decide) (by omega)
        (Or.inl hw), NvBTree.get_zero]
    · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
      have hB := NvBTree.get_setBytesAux_in (NvBTree.zero_wf 10) (off := 640) (k := idx - 640)
        (bs := nvProbBs) (by rw [hl_p]; decide) (by omega)
      rw [show 640 + (idx - 640) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem nvCexSlab_rel : nvCexSlab.Rel nvCexMem := by
  refine ⟨by decide,
    NvBTree.setBytesAux_wf (NvBTree.setBytesAux_wf (NvBTree.zero_wf 10) _ _) _ _, fun p => ?_⟩
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvBadProbBs.length = 28 := rfl
  have hl_h : nvCexHintsBs.length = 24 := rfl
  have hl_wp : (nvWorkBs ++ nvBadProbBs).length = 668 := by
    rw [List.length_append, hl_w, hl_p]
  have hlen : nvCexSlabBytes.length = 692 := by
    rw [nvCexSlabBytes, List.length_append, hl_wp, hl_h]
  dsimp only [nvCexMem]
  rw [get?_At nvCexSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  dsimp only [nvCexSlab]
  suffices h : ∀ idx : Nat,
      nvCexSlabBytes[idx]? =
        if idx < 692 then
          some (NvBTree.get 10
            (NvBTree.setBytesAux 10
              (NvBTree.setBytesAux 10 (NvBTree.zero 10) 640 nvBadProbBs) 668 nvCexHintsBs) idx)
        else none from h _
  intro idx
  have hwf1 := NvBTree.setBytesAux_wf (NvBTree.zero_wf 10) 640 nvBadProbBs
  by_cases hlt : idx < 692
  · simp only [hlt, ↓reduceIte]
    rw [nvCexSlabBytes]
    by_cases hwp : idx < 668
    · rw [List.getElem?_append_left (by omega)]
      rw [NvBTree.get_setBytesAux_out hwf1 (by rw [hl_h]; decide) (by omega) (Or.inl hwp)]
      by_cases hw : idx < 640
      · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
        simp only [hw, ↓reduceIte]
        rw [NvBTree.get_setBytesAux_out (NvBTree.zero_wf 10) (by rw [hl_p]; decide) (by omega)
          (Or.inl hw), NvBTree.get_zero]
      · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
        have hB := NvBTree.get_setBytesAux_in (NvBTree.zero_wf 10) (off := 640) (k := idx - 640)
          (bs := nvBadProbBs) (by rw [hl_p]; decide) (by omega)
        rw [show 640 + (idx - 640) = idx by omega] at hB
        rw [hB]
    · rw [List.getElem?_append_right (by omega), hl_wp, List.getElem?_eq_getElem (by omega)]
      have hB := NvBTree.get_setBytesAux_in hwf1 (off := 668) (k := idx - 668)
        (bs := nvCexHintsBs) (by rw [hl_h]; decide) (by omega)
      rw [show 668 + (idx - 668) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private noncomputable def nvRunAccept : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
  match nvLookupFlat nvCecFlatTbl "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] with
  | some tf =>
    match nvInterpFlat nvCecFlatTbl 400 [] (pushTup args []) tf nvAcceptSlab with
    | some ((r, ()), _) => some r
    | none => none
  | none => none

private noncomputable def nvRunCex : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
  match nvLookupFlat nvCecFlatTbl "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] with
  | some tf =>
    match nvInterpFlat nvCecFlatTbl 400 [] (pushTup args []) tf nvCexSlab with
    | some ((r, ()), _) => some r
    | none => none
  | none => none

private theorem nvRunAccept_eq : nvRunAccept = some cecAccept64 := by
  t_kernel_rfl

private theorem nvRunCex_eq : nvRunCex = some cecSat64 := by
  t_kernel_rfl

/-- Concrete `nvPlanEnv` witness forcing return value `20#64` on `nvMem` (`nvProbBs`, `[]`). -/
theorem nvPlanEnv_accept_witness :
    nvPlanEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()) nvMem
      (fun rets _ => rets = (cecAccept64, ())) (fun _ _ _ _ => False) := by
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
  have hrun := nvRunAccept_eq
  dsimp only [nvRunAccept] at hrun
  cases hl : nvLookupFlat nvCecFlatTbl "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] with
  | none => rw [hl] at hrun; cases hrun
  | some tf =>
    rw [hl] at hrun; dsimp only at hrun
    cases hi : nvInterpFlat nvCecFlatTbl 400 [] (pushTup args []) tf nvAcceptSlab with
    | none => rw [hi] at hrun; cases hrun
    | some p =>
      rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
      rw [hi] at hrun; dsimp only at hrun; cases hrun
      exact Or.inr ⟨tf, 400, nvAcceptSlab, s', (cecAccept64, ()), hl, nvAcceptSlab_rel, hi,
        fun _ _ => rfl⟩

/-- Concrete `nvPlanEnv` witness forcing return value `10#64` on `nvCexMem`
(`nvBadProbBs`, `nvCexHintsBs`). -/
theorem nvPlanEnv_cex_witness :
    nvPlanEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ()) nvCexMem
      (fun rets _ => rets = (cecSat64, ())) (fun _ _ _ _ => False) := by
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
  have hrun := nvRunCex_eq
  dsimp only [nvRunCex] at hrun
  cases hl : nvLookupFlat nvCecFlatTbl "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] with
  | none => rw [hl] at hrun; cases hrun
  | some tf =>
    rw [hl] at hrun; dsimp only at hrun
    cases hi : nvInterpFlat nvCecFlatTbl 400 [] (pushTup args []) tf nvCexSlab with
    | none => rw [hi] at hrun; cases hrun
    | some p =>
      rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
      rw [hi] at hrun; dsimp only at hrun; cases hrun
      exact Or.inr ⟨tf, 400, nvCexSlab, s', (cecSat64, ()), hl, nvCexSlab_rel, hi,
        fun _ _ => rfl⟩

end LeanQbe.T.Examples.Cec.NvSlabWp

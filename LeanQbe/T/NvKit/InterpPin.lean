/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatInterp
public import LeanQbe.T.ModuleLink
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Module-Agnostic Kernel-Reduction Slab Interpreter & `Func.wp` Pinning (`NvKit.InterpPin`)

Arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`) kit for
kernel-verified non-vacuity (NV) witnesses of closed QBE modules:
- `BTree` / `SlabMem`: pure binary-tree byte memory of depth `s.depth` (`2 ^ s.depth` bytes,
  `O(depth)` kernel reads/writes) related to `Mem 64` by `SlabMem.Rel`.
- `interp`: deterministic (`opCodeIsDet`, no float ops) fuel-bounded flat interpreter over a
  `List TFlatFn` function table, designed to be reduced by `t_kernel_rfl`; `runCall` looks the
  entry point up by name.
- Soundness (`interp_wp_sound`, `wp_pin_of_interp`, `wp_pin_of_runCall`): every postcondition
  valid in `Func.wp (Env.ofModule M Γ)` holds at the interpreter's concrete result.
- Completeness (`interp_wp_complete`, `slabEnv`, `slabEnv_wp_of_mem`, `slabEnv_of_runCall`): a
  concrete run is a `Func.wp`-valid spec environment usable by machine-code `FnSpec` lifts.
A table entry `e` only needs `e.toFn ∈ M.fns` (`reifyFns_in` covers `reifyFunc`-built tables).
-/

set_option autoImplicit false

namespace LeanQbe.T.NvKit

open Std.ExtHashMap
open LeanQbe.T

@[expose] public section

/-! ## 1. Pure Binary-Tree Slab Memory (`BTree`, `SlabMem`) -/

inductive BTree where
  | leaf (b : UInt8)
  | node (l r : BTree)

def BTree.zero : Nat → BTree
  | 0 => .leaf 0
  | d + 1 => let t := BTree.zero d; .node t t

def BTree.get : Nat → BTree → Nat → UInt8
  | 0, .leaf b, _ => b
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then BTree.get d l (idx / 2) else BTree.get d r (idx / 2)
  | _, _, _ => 0

def BTree.set : Nat → BTree → Nat → UInt8 → BTree
  | 0, .leaf _, _, v => .leaf v
  | d + 1, .node l r, idx, v =>
    if idx % 2 == 0 then .node (BTree.set d l (idx / 2) v) r
    else .node l (BTree.set d r (idx / 2) v)
  | _, t, _, _ => t

def BTree.setBytesAux (d : Nat) (t : BTree) (off : Nat) : List UInt8 → BTree
  | [] => t
  | b :: bs => BTree.setBytesAux d (BTree.set d t off b) (off + 1) bs

def BTree.getBytesAux (d : Nat) (t : BTree) (off : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => BTree.get d t off :: BTree.getBytesAux d t (off + 1) n

inductive BTree.Wf : Nat → BTree → Prop where
  | leaf (b : UInt8) : BTree.Wf 0 (.leaf b)
  | node {d l r} : BTree.Wf d l → BTree.Wf d r → BTree.Wf (d + 1) (.node l r)

theorem BTree.zero_wf : ∀ d, BTree.Wf d (BTree.zero d)
  | 0 => .leaf 0
  | d + 1 => .node (BTree.zero_wf d) (BTree.zero_wf d)

theorem BTree.get_zero : ∀ d idx, BTree.get d (BTree.zero d) idx = 0
  | 0, _ => rfl
  | d + 1, idx => by
    dsimp only [BTree.zero, BTree.get]
    split <;> exact BTree.get_zero d (idx / 2)

theorem BTree.set_wf {d t} (hwf : BTree.Wf d t) (idx : Nat) (v : UInt8) :
    BTree.Wf d (BTree.set d t idx v) := by
  induction hwf generalizing idx with
  | leaf _ => exact .leaf v
  | node hl hr ihl ihr =>
    dsimp only [BTree.set]
    split
    · exact .node (ihl (idx / 2)) hr
    · exact .node hl (ihr (idx / 2))

theorem BTree.setBytesAux_wf {d t} (hwf : BTree.Wf d t) (off : Nat) (bs : List UInt8) :
    BTree.Wf d (BTree.setBytesAux d t off bs) := by
  induction bs generalizing t off with
  | nil => exact hwf
  | cons b bs ih => exact ih (BTree.set_wf hwf off b) (off + 1)

theorem BTree.get_set_self {d t} (hwf : BTree.Wf d t) (idx : Nat) (v : UInt8) :
    BTree.get d (BTree.set d t idx v) idx = v := by
  induction hwf generalizing idx with
  | leaf _ => rfl
  | node _ _ ihl ihr =>
    dsimp only [BTree.set]
    split
    · rename_i h
      simp only [BTree.get, h, ↓reduceIte]
      exact ihl (idx / 2)
    · rename_i h
      simp only [BTree.get, h]
      exact ihr (idx / 2)

theorem BTree.get_set_ne {d t} (hwf : BTree.Wf d t) {i j : Nat}
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) (hne : i ≠ j) (v : UInt8) :
    BTree.get d (BTree.set d t i v) j = BTree.get d t j := by
  induction hwf generalizing i j with
  | leaf _ => omega
  | @node d' _ _ _ _ ihl ihr =>
    have hp : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only [BTree.set, BTree.get]
    by_cases hi0 : (i % 2 == 0) = true <;> by_cases hj0 : (j % 2 == 0) = true
    · simp only [hi0, hj0, ↓reduceIte, BTree.get]
      have hdiv : i / 2 ≠ j / 2 := by simp only [beq_iff_eq] at hi0 hj0; omega
      exact ihl (by omega) (by omega) hdiv
    · simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte, BTree.get]
    · simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte, BTree.get]
    · simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte, BTree.get]
      have hdiv : i / 2 ≠ j / 2 := by simp only [beq_iff_eq] at hi0 hj0; omega
      exact ihr (by omega) (by omega) hdiv

theorem BTree.get_setBytesAux_out {d t} (hwf : BTree.Wf d t) {off idx : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 2 ^ d) (hidx : idx < 2 ^ d)
    (hout : idx < off ∨ off + bs.length ≤ idx) :
    BTree.get d (BTree.setBytesAux d t off bs) idx = BTree.get d t idx := by
  induction bs generalizing t off with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hout
    dsimp only [BTree.setBytesAux]
    rw [ih (BTree.set_wf hwf off b) (by omega) (by omega)]
    exact BTree.get_set_ne hwf (by omega) hidx (by omega) b

theorem BTree.get_setBytesAux_in {d t} (hwf : BTree.Wf d t) {off k : Nat}
    {bs : List UInt8} (hbd : off + bs.length ≤ 2 ^ d) (hk : k < bs.length) :
    BTree.get d (BTree.setBytesAux d t off bs) (off + k) = bs[k] := by
  induction bs generalizing t off k with
  | nil => simp at hk
  | cons b bs ih =>
    simp only [List.length_cons] at hbd hk
    dsimp only [BTree.setBytesAux]
    cases k with
    | zero =>
      rw [Nat.add_zero]
      rw [BTree.get_setBytesAux_out (BTree.set_wf hwf off b) (by omega) (by omega) (by omega)]
      exact BTree.get_set_self hwf off b
    | succ k' =>
      have hshift : off + (k' + 1) = (off + 1) + k' := by omega
      rw [hshift]
      exact ih (BTree.set_wf hwf off b) (by omega) (by omega)

structure SlabMem where
  base : BitVec 64
  depth : Nat
  len : Nat
  tree : BTree

def SlabMem.loadBytes (s : SlabMem) (a : BitVec 64) (n : Nat) : Option (List UInt8) :=
  let off := (a - s.base).toNat
  if off + n ≤ s.len then some (BTree.getBytesAux s.depth s.tree off n) else none

def SlabMem.loadInt (s : SlabMem) (a : BitVec 64) (n : Nat) : Option Int :=
  (s.loadBytes a n).map Int.ofBytes

def SlabMem.loadVal (s : SlabMem) (t : Ty) (a : BitVec 64) : Option (Val t) :=
  (s.loadInt a t.bytes).bind fun i =>
    match t with
    | .bool => if i == 0 || i == 1 then some (i == 1) else none
    | .bits n => some (ofBits (.bits n) (BitVec.ofInt n i))
    | .float f => some (ofBits (.float f) (BitVec.ofInt f.width i))
    | .pair x y => some (ofBits (.pair x y) (BitVec.ofInt (x.size + y.size) i))

def SlabMem.storeMem (s : SlabMem) (t : Ty) (a : BitVec 64) (v : Val t) : Option SlabMem :=
  let off := (a - s.base).toNat
  if off + t.bytes ≤ s.len then
    let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
    some { s with tree := BTree.setBytesAux s.depth s.tree off bs }
  else
    none

def SlabMem.Rel (s : SlabMem) (m : Mem 64) : Prop :=
  s.len ≤ 2 ^ s.depth ∧ s.len ≤ 2 ^ 64 ∧ BTree.Wf s.depth s.tree ∧
    ∀ p : BitVec 64,
      m[p]? =
        if (p - s.base).toNat < s.len then some (BTree.get s.depth s.tree (p - s.base).toNat)
        else none

private theorem mapM_id_map_some {α : Type _} (xs : List α) {β : Type _} (f : α → β) :
    (xs.map (fun x => some (f x))).mapM id = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, id_eq, ih]
    rfl

theorem BTree.getBytesAux_eq_map (d : Nat) (t : BTree) :
    ∀ (n off : Nat),
      BTree.getBytesAux d t off n = (List.range n).map (fun i => BTree.get d t (off + i))
  | 0, _ => rfl
  | n + 1, off => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    dsimp only [BTree.getBytesAux, Function.comp_def]
    rw [Nat.add_zero, BTree.getBytesAux_eq_map d t n (off + 1)]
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

theorem SlabMem.loadBytes_eq {s : SlabMem} {m : Mem 64} (hrel : s.Rel m)
    {a : BitVec 64} {n : Nat} {bs : List UInt8} (hl : s.loadBytes a n = some bs) :
    m.loadBytes a n = some bs := by
  rcases hrel with ⟨_, hlen, _, hget⟩
  dsimp only [SlabMem.loadBytes] at hl
  split at hl
  · rename_i hfit
    cases hl
    rw [mem_loadBytes_def]
    have hmap : (List.range n).map (fun i => m.get? (a + BitVec.ofNat 64 i)) =
        (List.range n).map (fun i => some (BTree.get s.depth s.tree ((a - s.base).toNat + i))) := by
      apply List.map_congr_left
      intro i hi
      have hi' : i < n := List.mem_range.mp hi
      have hsub := sub_add_ofNat_toNat (a := a) (base := s.base) (i := i) (by omega)
      rw [Std.ExtHashMap.get?_eq_getElem?, hget, hsub]
      have hlt : (a - s.base).toNat + i < s.len := by omega
      simp only [hlt, ↓reduceIte]
    rw [hmap, mapM_id_map_some, BTree.getBytesAux_eq_map]
  · cases hl

theorem SlabMem.loadVal_eq {s : SlabMem} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {a : BitVec 64} {v : Val t} (hl : s.loadVal t a = some v) :
    LeanQbe.T.loadVal m t a = some v := by
  dsimp only [SlabMem.loadVal, SlabMem.loadInt] at hl
  cases hlb : s.loadBytes a t.bytes with
  | none => rw [hlb] at hl; cases hl
  | some bs =>
    rw [hlb] at hl
    dsimp only [LeanQbe.T.loadVal]
    rw [mem_loadInt_def, SlabMem.loadBytes_eq hrel hlb]
    exact hl

theorem SlabMem.storeMem_rel {s s' : SlabMem} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {a : BitVec 64} {v : Val t} (hs : s.storeMem t a v = some s') :
    (∃ i, m.loadInt a t.bytes = some i) ∧ s'.Rel (LeanQbe.T.storeMem m t a v) := by
  rcases hrel with ⟨hlend, hlen, hwf, hget⟩
  dsimp only [SlabMem.storeMem] at hs
  split at hs
  · rename_i hfit
    cases hs
    have hlb : m.loadBytes a t.bytes =
        some (BTree.getBytesAux s.depth s.tree (a - s.base).toNat t.bytes) :=
      SlabMem.loadBytes_eq ⟨hlend, hlen, hwf, hget⟩
        (by dsimp only [SlabMem.loadBytes]; simp only [hfit, ↓reduceIte])
    refine ⟨⟨Int.ofBytes _, by rw [mem_loadInt_def, hlb]; rfl⟩, ?_⟩
    let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
    have hbsLen : bs.length = t.bytes := Int.toBytes_length _ _
    refine ⟨hlend, hlen, BTree.setBytesAux_wf hwf _ bs, fun p => ?_⟩
    dsimp only [LeanQbe.T.storeMem]
    rw [mem_storeInt_def, mem_storeBytes_def, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union, get?_At bs a p (by omega)]
    by_cases hpa : (p - a).toNat < bs.length
    · rw [List.getElem?_eq_getElem hpa, Option.some_or]
      have hps : (p - s.base).toNat = (a - s.base).toNat + (p - a).toNat := by
        rw [bv64_sub_add_sub p a s.base, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hlt : (p - s.base).toNat < s.len := by omega
      simp only [hlt, ↓reduceIte]
      rw [hps, BTree.get_setBytesAux_in hwf (by omega) hpa]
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
        rw [BTree.get_setBytesAux_out hwf (by omega) (by omega) hout]
      · simp only [hlt, ↓reduceIte]
  · cases hs

/-! ## 2. Deterministic Non-Float `OpCode` Evaluator -/

def opCodeIsDet : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .fadd _ | _, _, .fsub _ | _, _, .fmul _ | _, _, .fdiv _
  | _, _, .ffma _ | _, _, .fsqrt _ | _, _, .fneg _ | _, _, .fabs _
  | _, _, .fcmp _ _ _ _ | _, _, .fptoui _ _ | _, _, .fptosi _ _
  | _, _, .uitofp _ _ | _, _, .sitofp _ _ | _, _, .fcvt _ _ | _, _, .vfcvt _ _ => false
  | _, _, _ => true

theorem opCode_wp_of_det_eval? :
    {sig rs : List Ty} → (c : OpCode sig rs) → (args : Tup Val sig) →
    {res : Tup Val rs} → (post : Tup Val rs → Prop) →
    opCodeIsDet c = true → c.eval? args = some res → post res → c.wp args post
  | _, _, .copy _, (_, ()), _, _, _, h, hp | _, _, .declassify _, (_, ()), _, _, _, h, hp
  | _, _, .neg _, (_, ()), _, _, _, h, hp
  | _, _, .not _, (_, ()), _, _, _, h, hp | _, _, .bswap _, (_, ()), _, _, _, h, hp
  | _, _, .clz _, (_, ()), _, _, _, h, hp | _, _, .cls _, (_, ()), _, _, _, h, hp
  | _, _, .rbit _, (_, ()), _, _, _, h, hp | _, _, .ctz _, (_, ()), _, _, _, h, hp
  | _, _, .popcnt _, (_, ()), _, _, _, h, hp | _, _, .zext _ _, (_, ()), _, _, _, h, hp
  | _, _, .sext _ _, (_, ()), _, _, _, h, hp | _, _, .trunc _ _, (_, ()), _, _, _, h, hp
  | _, _, .ofBool _, (_, ()), _, _, _, h, hp | _, _, .unpair _ _, (_, ()), _, _, _, h, hp
  | _, _, .bitcast _ _ _, (_, ()), _, _, _, h, hp | _, _, .shufd _ _, (_, ()), _, _, _, h, hp
  | _, _, .vmovemask _, (_, ()), _, _, _, h, hp | _, _, .splat _ _, (_, ()), _, _, _, h, hp
  | _, _, .extractLane _ _ _, (_, ()), _, _, _, h, hp
  | _, _, .add _, (_, _, ()), _, _, _, h, hp | _, _, .sub _, (_, _, ()), _, _, _, h, hp
  | _, _, .mul _, (_, _, ()), _, _, _, h, hp | _, _, .and _, (_, _, ()), _, _, _, h, hp
  | _, _, .or _, (_, _, ()), _, _, _, h, hp | _, _, .xor _, (_, _, ()), _, _, _, h, hp
  | _, _, .shl _, (_, _, ()), _, _, _, h, hp | _, _, .lshr _, (_, _, ()), _, _, _, h, hp
  | _, _, .ashr _, (_, _, ()), _, _, _, h, hp | _, _, .rotl _, (_, _, ()), _, _, _, h, hp
  | _, _, .rotr _, (_, _, ()), _, _, _, h, hp
  | _, _, .umulw _, (_, _, ()), _, _, _, h, hp | _, _, .smulw _, (_, _, ()), _, _, _, h, hp
  | _, _, .udiv0 _, (_, _, ()), _, _, _, h, hp | _, _, .sdiv0 _, (_, _, ()), _, _, _, h, hp
  | _, _, .urem0 _, (_, _, ()), _, _, _, h, hp | _, _, .srem0 _, (_, _, ()), _, _, _, h, hp
  | _, _, .mkpair _ _, (_, _, ()), _, _, _, h, hp
  | _, _, .shufb _, (_, _, ()), _, _, _, h, hp | _, _, .alignr _ _, (_, _, ()), _, _, _, h, hp
  | _, _, .blendw _ _, (_, _, ()), _, _, _, h, hp
  | _, _, .pcmpMask _ _, (_, _, ()), _, _, _, h, hp
  | _, _, .insertLane _ _ _, (_, _, ()), _, _, _, h, hp
  | _, _, .perm128 _ _, (_, _, ()), _, _, _, h, hp | _, _, .permd _ _, (_, _, ()), _, _, _, h, hp
  | _, _, .sha256msg1, (_, _, ()), _, _, _, h, hp | _, _, .sha256msg2, (_, _, ()), _, _, _, h, hp
  | _, _, .ternlog _ _, (_, _, _, ()), _, _, _, h, hp
  | _, _, .fshl _, (_, _, _, ()), _, _, _, h, hp | _, _, .fshr _, (_, _, _, ()), _, _, _, h, hp
  | _, _, .select _, (_, _, _, ()), _, _, _, h, hp | _, _, .addc _, (_, _, _, ()), _, _, _, h, hp
  | _, _, .subb _, (_, _, _, ()), _, _, _, h, hp
  | _, _, .sha256rnds2, (_, _, _, ()), _, _, _, h, hp
  | _, _, .prefetch _, (_, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; cases h; exact hp
  | _, _, .cmp _ _ _ rfl, (_, _, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; simp only [cast_eq] at h; cases h; exact hp
  | _, _, .blend _ _ rfl, (_, _, _, ()), _, _, _, h, hp => by
    dsimp only [OpCode.eval?] at h; cases h; exact hp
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
  | _, _, .fadd _, _, _, _, hd, _, _ | _, _, .fsub _, _, _, _, hd, _, _
  | _, _, .fmul _, _, _, _, hd, _, _ | _, _, .fdiv _, _, _, _, hd, _, _
  | _, _, .ffma _, _, _, _, hd, _, _ | _, _, .fsqrt _, _, _, _, hd, _, _
  | _, _, .fneg _, _, _, _, hd, _, _ | _, _, .fabs _, _, _, _, hd, _, _
  | _, _, .fcmp _ _ _ _, _, _, _, hd, _, _ | _, _, .fptoui _ _, _, _, _, hd, _, _
  | _, _, .fptosi _ _, _, _, _, hd, _, _ | _, _, .uitofp _ _, _, _, _, hd, _, _
  | _, _, .sitofp _ _, _, _, _, hd, _, _ | _, _, .fcvt _ _, _, _, _, hd, _, _
  | _, _, .vfcvt _ _, _, _, _, hd, _, _ => by
    cases hd

/-! ## 3. Deterministic Flat Slab Interpreter (`interp`) -/

structure SlabFrame (rs : List Ty) where
  entries : List ((_ : List Ty) × TFlat rs)
  vs : List ((t : Ty) × Val t)

def slabPushBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig →
    List ((_ : List Ty) × TFlat rs) → List ((_ : List Ty) × TFlat rs)
  | [], .nil, acc => acc
  | _ :: _, .cons (ts := ts) b bs, acc => slabPushBlocks bs (⟨ts, b⟩ :: acc)

def SlabFrame.ofTBlocks {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (vs : List ((t : Ty) × Val t)) : SlabFrame rs :=
  ⟨slabPushBlocks bodies [], vs⟩

def slabLookupLabel {rs : List Ty} : List (SlabFrame rs) → Nat →
    Option ((_ : List Ty) × TFlat rs × List ((t : Ty) × Val t) × List (SlabFrame rs))
  | [], _ => none
  | frame :: rest, j =>
    if j < frame.entries.length then
      match listGet? frame.entries j with
      | some ⟨ts, b⟩ => some ⟨ts, b, frame.vs, frame :: rest⟩
      | none => none
    else
      slabLookupLabel rest (j - frame.entries.length)

def slabEvalArg (vs : List ((t : Ty) × Val t)) {t : Ty} : Arg K t → Option (Val t)
  | .var i => lookupV vs t i
  | .imm c => some c

def slabEvalArgs (vs : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match slabEvalArg vs a, slabEvalArgs vs as with
    | some v, some vs' => some (v, vs')
    | _, _ => none

def slabEvalOp (vs : List ((t : Ty) × Val t)) {rs : List Ty}
    (op : Op K rs) : Option (Tup Val rs) :=
  if opCodeIsDet op.code then
    match slabEvalArgs vs op.args with
    | some args => op.code.eval? args
    | none => none
  else
    none

def reifyFns (fns : List Fn) : List TFlatFn :=
  fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

def lookupFlat (tbl : List TFlatFn) (f : Sym) (as bs : List Ty) : Option (TFlat bs) :=
  match tbl.find? (fun e => e.name == f && Ty.listBeq e.as as && Ty.listBeq e.rs bs) with
  | some e =>
    match listTyDecEq e.rs bs with
    | isTrue h => some (h ▸ e.body)
    | isFalse _ => none
  | none => none

def interp (tbl : List TFlatFn) (fuel : Nat) {rs : List Ty}
    (ls : List (SlabFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (s : SlabMem) : Option (Tup Val rs × SlabMem) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match slabEvalOp vs op with
      | some r => interp tbl fuel ls (pushTup r vs) k s
      | none => none
    | .load t a k =>
      match slabEvalArg vs a with
      | some a_val =>
        match s.loadVal t a_val with
        | some v => interp tbl fuel ls (⟨t, v⟩ :: vs) k s
        | none => none
      | none => none
    | .store (t := t) v a k =>
      match slabEvalArg vs v, slabEvalArg vs a with
      | some v_val, some a_val =>
        match s.storeMem t a_val v_val with
        | some s' => interp tbl fuel ls vs k s'
        | none => none
      | _, _ => none
    | .call f (as := as) bs args k _ =>
      match slabEvalArgs vs args with
      | some vargs =>
        match lookupFlat tbl f as bs with
        | some calleeTf =>
          match interp tbl fuel [] (pushTup vargs []) calleeTf s with
          | some (rets, s') => interp tbl fuel ls (pushTup rets vs) k s'
          | none => none
        | none => none
      | none => none
    | .callTable ctbl (as := as) bs idx args k =>
      match slabEvalArg vs idx, slabEvalArgs vs args with
      | some vidx, some vargs =>
        match ctbl.targets[vidx.toNat]? with
        | some f =>
          match lookupFlat tbl f as bs with
          | some calleeTf =>
            match interp tbl fuel [] (pushTup vargs []) calleeTf s with
            | some (rets, s') => interp tbl fuel ls (pushTup rets vs) k s'
            | none => none
          | none => none
        | none => none
      | _, _ => none
    | .stackalloc _ _ _ _ _ => none
    | .jnz c t e =>
      match slabEvalArg vs c with
      | some true => interp tbl fuel ls vs t s
      | some false => interp tbl fuel ls vs e s
      | none => none
    | .jump (ts := ts) j args =>
      match slabEvalArgs vs args with
      | some vargs =>
        match slabLookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
            interp tbl fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b s
          | isFalse _ => none
        | none => none
      | none => none
    | .ret vs' =>
      match slabEvalArgs vs vs' with
      | some rets => some (rets, s)
      | none => none
    | .exit _ _ => none
    | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ => none
    | .hlt => none
    | .group bodies k =>
      interp tbl fuel (SlabFrame.ofTBlocks bodies vs :: ls) vs k s

/-! ## 4. `Func.wp` Soundness (`interp_wp_sound`) -/

private theorem slabEvalArg_of_denoteArg {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {a' : Arg Val t} (h : denoteArg vs a = some a') :
    slabEvalArg vs a = some a'.val := by
  cases a with
  | var i =>
    dsimp only [denoteArg] at h
    cases hl : lookupV vs t i with
    | none => rw [hl] at h; cases h
    | some v => rw [hl] at h; cases h; dsimp only [slabEvalArg]; rw [hl]; rfl
  | imm c => cases h; rfl

private theorem slabEvalArgs_of_denoteArgs {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {args' : Tup (Arg Val) ts} →
    denoteArgs vs args = some args' → slabEvalArgs vs args = some (vals args')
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
        dsimp only [slabEvalArgs]
        rw [slabEvalArg_of_denoteArg h1, slabEvalArgs_of_denoteArgs h2]
        rfl

private theorem slabPushBlocks_append {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    slabPushBlocks bodies acc = slabPushBlocks bodies [] ++ acc
  | [], .nil, _ => rfl
  | _ :: _, .cons (ts := ts) b bs, acc => by
    change slabPushBlocks bs (⟨ts, b⟩ :: acc) = slabPushBlocks bs [⟨ts, b⟩] ++ acc
    rw [slabPushBlocks_append bs (⟨ts, b⟩ :: acc), slabPushBlocks_append bs [⟨ts, b⟩]]
    simp only [List.append_assoc, List.singleton_append]

private def slabMkJs (tbl : List TFlatFn) (fuel : Nat) {rs : List Ty} (Q : Post rs)
    {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (SlabFrame rs)) (vs : List ((t : Ty) × Val t)) : Tup Cont sig :=
  match sig, bodies with
  | [], .nil => ()
  | _ :: _, .cons b bs =>
    (fun xs m' => ∀ f ≤ fuel, ∀ s s' res, s.Rel m' →
        interp tbl f frame_ls (pushTup xs vs) b s = some (res, s') →
        ∃ m'', s'.Rel m'' ∧ Q res m'',
     slabMkJs tbl fuel Q bs frame_ls vs)

inductive SlabEntriesRel (tbl : List TFlatFn) (fuel : Nat) {rs : List Ty} (Q : Post rs)
    (ls_tgt : List (SlabFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : SlabEntriesRel tbl fuel Q ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f ≤ fuel, ∀ xs m' s s' res, J xs m' → s.Rel m' →
        interp tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
        ∃ m'', s'.Rel m'' ∧ Q res m'') →
      SlabEntriesRel tbl fuel Q ls_tgt vs_saved entries seg →
      SlabEntriesRel tbl fuel Q ls_tgt vs_saved (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

private theorem slabEntriesRel_mono {tbl : List TFlatFn} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : SlabEntriesRel tbl fuel' Q ls_tgt vs_saved entries seg) :
    SlabEntriesRel tbl fuel Q ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.le_trans hf hle)) ih

private theorem slabEntriesRel_append {tbl : List TFlatFn} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : SlabEntriesRel tbl fuel Q ls_tgt vs_saved e1 s1)
    (h2 : SlabEntriesRel tbl fuel Q ls_tgt vs_saved e2 s2) :
    SlabEntriesRel tbl fuel Q ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem slabEntriesRel_ofTBlocks (tbl : List TFlatFn) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (frame_ls : List (SlabFrame rs)) (vs : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    SlabEntriesRel tbl fuel Q frame_ls vs
      (slabPushBlocks bodies []) (pushTup (slabMkJs tbl fuel Q bodies frame_ls vs) [])
  | [], .nil => .nil
  | ts :: _, .cons b bs => by
    change SlabEntriesRel tbl fuel Q frame_ls vs
      (slabPushBlocks bs [⟨ts, b⟩]) (pushTup (slabMkJs tbl fuel Q bs frame_ls vs) [⟨ts, _⟩])
    rw [slabPushBlocks_append bs [⟨ts, b⟩],
      pushTup_append (slabMkJs tbl fuel Q bs frame_ls vs) [⟨ts, _⟩]]
    exact slabEntriesRel_append
      (slabEntriesRel_ofTBlocks tbl fuel Q frame_ls vs bs)
      (.cons b _ (fun f hf _ _ s s' res hj hrel hr => hj f hf s s' res hrel hr) .nil)

private theorem slabEntriesRel_length {tbl : List TFlatFn} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : SlabEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem slabEntriesRel_listGet? {tbl : List TFlatFn} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : SlabEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ h : ts = ts', ∀ f ≤ fuel, ∀ xs m' s s' res, (h ▸ J) xs m' → s.Rel m' →
          interp tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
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
    | cons _ _ _ hrest => exact slabEntriesRel_listGet? hrest idx

inductive SlabFramesRel (tbl : List TFlatFn) (fuel : Nat) {rs : List Ty} (Q : Post rs) :
    List (SlabFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : SlabFramesRel tbl fuel Q [] []
  | cons (frame : SlabFrame rs) (rest : List (SlabFrame rs))
      (seg ls_d' : List ((ts : List Ty) × Cont ts)) :
      SlabEntriesRel tbl fuel Q (frame :: rest) frame.vs frame.entries seg →
      SlabFramesRel tbl fuel Q rest ls_d' →
      SlabFramesRel tbl fuel Q (frame :: rest) (seg ++ ls_d')

private theorem slabFramesRel_mono {tbl : List TFlatFn} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs}
    {ls_i : List (SlabFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : SlabFramesRel tbl fuel' Q ls_i ls_d) :
    SlabFramesRel tbl fuel Q ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hE _ ih =>
    exact .cons frame rest seg ls_d' (slabEntriesRel_mono hle hE) ih

private theorem slabFramesRel_lookup {tbl : List TFlatFn} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_i : List (SlabFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : SlabFramesRel tbl fuel Q ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (j' : Cont ts),
      lookupL ls_d ts j = some j' →
      ∃ b vs_tgt ls_tgt,
        slabLookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
        ∀ f ≤ fuel, ∀ xs m' s s' res, j' xs m' → s.Rel m' →
          interp tbl f ls_tgt (pushTup xs vs_tgt) b s = some (res, s') →
          ∃ m'', s'.Rel m'' ∧ Q res m'' := by
  induction hrel with
  | nil =>
    intro ts j j' hj; dsimp only [lookupL, listGet?] at hj; cases hj
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j j' hj
    have hlen : frame.entries.length = seg.length := slabEntriesRel_length hEntries
    dsimp only [slabLookupLabel]
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte]
      dsimp only [lookupL] at hj
      rw [listGet?_append_left seg ls_d' j (hlen ▸ hj_lt)] at hj
      have hget := slabEntriesRel_listGet? hEntries j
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
          rw [hg1, hg2] at hget
          rcases hget with ⟨rfl, hJ⟩
          rw [hg2] at hj; dsimp only [lookupL, castListTy] at hj
          cases hdec : listTyDecEq ts_e ts with
          | isFalse _ => rw [hdec] at hj; cases hj
          | isTrue heq =>
            rw [hdec] at hj; cases hj; cases heq
            exact ⟨b, frame.vs, frame :: rest, rfl, hJ⟩
    · simp only [hj_lt, ↓reduceIte]
      dsimp only [lookupL] at hj
      rw [listGet?_append_right seg ls_d' j (hlen ▸ Nat.le_of_not_lt hj_lt)] at hj
      rw [hlen]
      exact ih ts (j - seg.length) j' hj

private theorem slabClosed_of_mkJs (tbl : List TFlatFn) (fuel : Nat) {rs : List Ty}
    (Γ : Env) (Q : Post rs) (X : XPost) (frame_ls : List (SlabFrame rs))
    (vs : List ((t : Ty) × Val t)) (ls_d' : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (∀ {ts : List Ty} (b : TFlat rs) (xs : Tup Val ts) (m' : Mem 64),
      wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m' →
      ∀ f ≤ fuel, ∀ s s' res, s.Rel m' →
        interp tbl f frame_ls (pushTup xs vs) b s = some (res, s') →
        ∃ m'', s'.Rel m'' ∧ Q res m'') →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d') (slabMkJs tbl fuel Q bodies frame_ls vs)
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, hIH =>
    ⟨fun xs m' hwp f hf s s' res hrel hr => hIH b xs m' hwp f hf s s' res hrel hr,
     slabClosed_of_mkJs tbl fuel Γ Q X frame_ls vs ls_d' bs
       (fun b' xs m' hwp f hf s s' res hrel hr => hIH b' xs m' hwp f hf s s' res hrel hr)⟩

def TblSound (Γ : Env) (tbl : List TFlatFn) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (tf : TFlat bs),
    lookupFlat tbl f as bs = some tf →
    ∀ xs m P E, Γ f as bs xs m P E →
      wp Γ P E (denote Val Cont tf (pushTup xs []) []) m

theorem interp_wp_sound {Γ : Env} {tbl : List TFlatFn}
    (htbl : TblSound Γ tbl) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (SlabFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs)
      (s s' : SlabMem) (res : Tup Val rs) (m : Mem 64),
      SlabFramesRel tbl fuel Q ls_i ls_d →
      s.Rel m →
      wp Γ Q X (denote Val Cont tf vs ls_d) m →
      interp tbl fuel ls_i vs tf s = some (res, s') →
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
      have hFrel' := slabFramesRel_mono hle hFrel
      cases tf with
      | let_ op k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs op.args with
        | none => rw [hargs] at hwp; exact hwp.elim
        | some dargs =>
          rw [hargs] at hwp; dsimp only [wp] at hwp
          rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, hev, hwp_k⟩
          dsimp only [interp] at hrun
          cases hop : slabEvalOp vs op with
          | none => rw [hop] at hrun; cases hrun
          | some r' =>
            rw [hop] at hrun
            have hr : r' = r := by
              dsimp only [slabEvalOp] at hop
              split at hop
              · rw [slabEvalArgs_of_denoteArgs hargs] at hop; dsimp only at hop
                rw [hev] at hop; cases hop; rfl
              · cases hop
            subst hr
            exact ih fuel hlt Q X ls_i ls_d (pushTup r' vs) k s s' res m hFrel' hSrel hwp_k hrun
      | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => cases hrun
      | load t a k =>
        dsimp only [denote] at hwp
        cases ha : denoteArg vs a with
        | none => rw [ha] at hwp; exact hwp.elim
        | some da =>
          rw [ha] at hwp; dsimp only [wp] at hwp
          rcases hwp with ⟨v, hload, hwp_k⟩
          dsimp only [interp] at hrun
          rw [slabEvalArg_of_denoteArg ha] at hrun
          dsimp only at hrun
          cases hv : s.loadVal t da.val with
          | none => rw [hv] at hrun; cases hrun
          | some v' =>
            rw [hv] at hrun
            dsimp only at hrun
            have hveq : v' = v := by
              have h1 := SlabMem.loadVal_eq hSrel hv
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
            dsimp only [interp] at hrun
            rw [slabEvalArg_of_denoteArg hv, slabEvalArg_of_denoteArg ha] at hrun
            dsimp only at hrun
            cases hst : s.storeMem _ da.val dv.val with
            | none => rw [hst] at hrun; cases hrun
            | some s1 =>
              rw [hst] at hrun
              dsimp only at hrun
              have hrel1 := (SlabMem.storeMem_rel hSrel hst).2
              exact ih fuel hlt Q X ls_i ls_d vs k s1 s' res
                (LeanQbe.T.storeMem m _ da.val dv.val) hFrel' hrel1 hwp_k hrun
      | call f bs args k =>
        dsimp only [denote] at hwp
        cases ha : denoteArgs vs args with
        | none => rw [ha] at hwp; exact hwp.elim
        | some dargs =>
          rw [ha] at hwp; dsimp only [wp] at hwp
          rcases hwp with ⟨P, E, hG, hP, _⟩
          dsimp only [interp] at hrun
          rw [slabEvalArgs_of_denoteArgs ha] at hrun
          dsimp only at hrun
          cases hl : lookupFlat tbl f _ bs with
          | none => rw [hl] at hrun; cases hrun
          | some calleeTf =>
            rw [hl] at hrun
            dsimp only at hrun
            cases hc : interp tbl fuel [] (pushTup (vals dargs) []) calleeTf s with
            | none => rw [hc] at hrun; cases hrun
            | some p =>
              rcases p with ⟨rets, s1⟩
              rw [hc] at hrun
              dsimp only at hrun
              have hwp_c := htbl f _ bs calleeTf hl (vals dargs) m P E hG
              obtain ⟨m1, hrel1, hPrets⟩ := ih fuel hlt P E [] [] (pushTup (vals dargs) [])
                calleeTf s s1 rets m .nil hSrel hwp_c hc
              exact ih fuel hlt Q X ls_i ls_d (pushTup rets vs) k s1 s' res m1 hFrel' hrel1
                (hP rets m1 hPrets) hrun
      | callTable ctbl bs idx args k =>
        dsimp only [denote] at hwp
        cases hi : denoteArg vs idx with
        | none => rw [hi] at hwp; exact hwp.elim
        | some didx =>
          cases ha : denoteArgs vs args with
          | none => rw [hi, ha] at hwp; exact hwp.elim
          | some dargs =>
            rw [hi, ha] at hwp; dsimp only [wp] at hwp
            rcases hwp with ⟨f, hf, P, E, hG, hP, _⟩
            dsimp only [interp] at hrun
            rw [slabEvalArg_of_denoteArg hi, slabEvalArgs_of_denoteArgs ha] at hrun
            dsimp only at hrun
            rw [hf] at hrun; dsimp only at hrun
            cases hl : lookupFlat tbl f _ bs with
            | none => rw [hl] at hrun; cases hrun
            | some calleeTf =>
              rw [hl] at hrun
              dsimp only at hrun
              cases hc : interp tbl fuel [] (pushTup (vals dargs) []) calleeTf s with
              | none => rw [hc] at hrun; cases hrun
              | some p =>
                rcases p with ⟨rets, s1⟩
                rw [hc] at hrun
                dsimp only at hrun
                have hwp_c := htbl f _ bs calleeTf hl (vals dargs) m P E hG
                obtain ⟨m1, hrel1, hPrets⟩ := ih fuel hlt P E [] [] (pushTup (vals dargs) [])
                  calleeTf s s1 rets m .nil hSrel hwp_c hc
                exact ih fuel hlt Q X ls_i ls_d (pushTup rets vs) k s1 s' res m1 hFrel' hrel1
                  (hP rets m1 hPrets) hrun
      | stackalloc _ _ _ _ _ => cases hrun
      | jnz c t e =>
        dsimp only [denote] at hwp
        cases hc : denoteArg vs c with
        | none => rw [hc] at hwp; exact hwp.elim
        | some dc =>
          rw [hc] at hwp; dsimp only [wp] at hwp
          dsimp only [interp] at hrun
          rw [slabEvalArg_of_denoteArg hc] at hrun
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
            rcases slabFramesRel_lookup hFrel _ j j' hj with ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩
            dsimp only [interp] at hrun
            rw [slabEvalArgs_of_denoteArgs ha, hlook] at hrun
            dsimp only at hrun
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
          dsimp only [interp] at hrun
          rw [slabEvalArgs_of_denoteArgs ha] at hrun
          dsimp only at hrun
          cases hrun
          exact ⟨m, hSrel, hwp⟩
      | exit _ _ => cases hrun
      | hlt => cases hrun
      | group bodies k =>
        dsimp only [denote, wp] at hwp
        let frame := SlabFrame.ofTBlocks bodies vs
        let Js := slabMkJs tbl fuel Q bodies (frame :: ls_i) vs
        have hrel_frame := slabEntriesRel_ofTBlocks tbl fuel Q (frame :: ls_i) vs bodies
        have hrel' : SlabFramesRel tbl fuel Q (frame :: ls_i) (pushTup Js ls_d) := by
          rw [pushTup_append Js ls_d]
          exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hFrel'
        have hclosed : Closed Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js := by
          apply slabClosed_of_mkJs tbl fuel Γ Q X (frame :: ls_i) vs (pushTup Js ls_d) bodies
          intro _ b' xs' m' hwp_b f hf s0 s0' res0 hSrel0 hr0
          exact ih f (Nat.lt_succ_of_le hf) Q X (frame :: ls_i) (pushTup Js ls_d)
            (pushTup xs' vs) b' s0 s0' res0 m' (slabFramesRel_mono hf hrel') hSrel0 hwp_b hr0
        dsimp only [interp] at hrun
        exact ih fuel hlt Q X (frame :: ls_i) (pushTup Js ls_d) vs k s s' res m hrel' hSrel
          (hwp Js hclosed) hrun

/-! ## 5. `Func.wp` Completeness (`interp_wp_complete`) -/

/-- Spec environment asserting a concrete deterministic slab run of `f` in `tbl`. -/
def slabEnv (tbl : List TFlatFn) : Env :=
  fun f as bs xs m Q _X =>
    ∃ (tf : TFlat bs) (fuel : Nat) (s s' : SlabMem) (res : Tup Val bs),
      lookupFlat tbl f as bs = some tf ∧
      s.Rel m ∧
      interp tbl fuel [] (pushTup xs []) tf s = some (res, s') ∧
      ∀ m', s'.Rel m' → Q res m'

private theorem denoteArg_of_slabEvalArg {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {v : Val t} (h : slabEvalArg vs a = some v) :
    ∃ a' : Arg Val t, denoteArg vs a = some a' ∧ a'.val = v := by
  cases a with
  | var i =>
    dsimp only [slabEvalArg] at h
    exact ⟨.var v, by dsimp only [denoteArg]; rw [h], rfl⟩
  | imm c =>
    cases h
    exact ⟨.imm v, rfl, rfl⟩

private theorem denoteArgs_of_slabEvalArgs {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {vargs : Tup Val ts} →
    slabEvalArgs vs args = some vargs →
    ∃ dargs : Tup (Arg Val) ts, denoteArgs vs args = some dargs ∧ vals dargs = vargs
  | [], (), (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), _, h => by
    dsimp only [slabEvalArgs] at h
    cases h1 : slabEvalArg vs a with
    | none => rw [h1] at h; cases h
    | some v =>
      cases h2 : slabEvalArgs vs as with
      | none => rw [h1, h2] at h; cases h
      | some vs' =>
        rw [h1, h2] at h; cases h
        obtain ⟨da, hda, hva⟩ := denoteArg_of_slabEvalArg h1
        obtain ⟨das, hdas, hvas⟩ := denoteArgs_of_slabEvalArgs h2
        exact ⟨(da, das), by dsimp only [denoteArgs]; rw [hda, hdas], Prod.ext hva hvas⟩

inductive WpEntriesRel (tbl : List TFlatFn) (fuel : Nat) {rs : List Ty} (Q : Post rs)
    (ls_tgt : List (SlabFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : WpEntriesRel tbl fuel Q ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f < fuel, ∀ (xs : Tup Val ts) m' s s' res, s.Rel m' →
        interp tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
        (∀ m'', s'.Rel m'' → Q res m'') → J xs m') →
      WpEntriesRel tbl fuel Q ls_tgt vs_saved entries seg →
      WpEntriesRel tbl fuel Q ls_tgt vs_saved (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

private theorem wpEntriesRel_mono {tbl : List TFlatFn} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_tgt : List (SlabFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpEntriesRel tbl fuel' Q ls_tgt vs_saved entries seg) :
    WpEntriesRel tbl fuel Q ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.lt_of_lt_of_le hf hle)) ih

private theorem wpEntriesRel_append {tbl : List TFlatFn} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : WpEntriesRel tbl fuel Q ls_tgt vs_saved e1 s1)
    (h2 : WpEntriesRel tbl fuel Q ls_tgt vs_saved e2 s2) :
    WpEntriesRel tbl fuel Q ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem wpEntriesRel_length {tbl : List TFlatFn} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem wpEntriesRel_listGet? {tbl : List TFlatFn} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : WpEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ h : ts = ts', ∀ f < fuel, ∀ (xs : Tup Val ts) m' s s' res, s.Rel m' →
          interp tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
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

private theorem wpEntriesRel_of_closed {tbl : List TFlatFn} {fuel : Nat} {rs : List Ty}
    {Γ : Env} {Q : Post rs} {X : XPost}
    {frame_ls : List (SlabFrame rs)} {vs : List ((t : Ty) × Val t)}
    {ls_d' : List ((ts : List Ty) × Cont ts)} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (Js : Tup Cont sig) →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d') Js →
    (∀ {ts : List Ty} (b : TFlat rs) (f : Nat), f < fuel →
      ∀ (xs : Tup Val ts) m' s s' res, s.Rel m' →
        interp tbl f frame_ls (pushTup xs vs) b s = some (res, s') →
        (∀ m'', s'.Rel m'' → Q res m'') →
        wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m') →
    WpEntriesRel tbl fuel Q frame_ls vs (slabPushBlocks bodies []) (pushTup Js [])
  | [], .nil, (), _, _ => .nil
  | ts :: _, .cons b bs, (J, Js), hcl, hIH => by
    change WpEntriesRel tbl fuel Q frame_ls vs
      (slabPushBlocks bs [⟨ts, b⟩]) (pushTup Js [⟨ts, J⟩])
    rw [slabPushBlocks_append bs [⟨ts, b⟩], pushTup_append Js [⟨ts, J⟩]]
    exact wpEntriesRel_append
      (wpEntriesRel_of_closed bs Js hcl.2 hIH)
      (.cons b J (fun f hf xs m' s s' res hrel hrun hQ =>
        hcl.1 xs m' (hIH b f hf xs m' s s' res hrel hrun hQ)) .nil)

inductive WpFramesRel (tbl : List TFlatFn) (fuel : Nat) {rs : List Ty} (Q : Post rs) :
    List (SlabFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : WpFramesRel tbl fuel Q [] []
  | cons (frame : SlabFrame rs) (rest : List (SlabFrame rs))
      (seg ls_d' : List ((ts : List Ty) × Cont ts)) :
      WpEntriesRel tbl fuel Q (frame :: rest) frame.vs frame.entries seg →
      WpFramesRel tbl fuel Q rest ls_d' →
      WpFramesRel tbl fuel Q (frame :: rest) (seg ++ ls_d')

private theorem wpFramesRel_mono {tbl : List TFlatFn} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs}
    {ls_i : List (SlabFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : WpFramesRel tbl fuel' Q ls_i ls_d) :
    WpFramesRel tbl fuel Q ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hE _ ih =>
    exact .cons frame rest seg ls_d' (wpEntriesRel_mono hle hE) ih

private theorem wpFramesRel_lookup {tbl : List TFlatFn} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_i : List (SlabFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : WpFramesRel tbl fuel Q ls_i ls_d) :
    ∀ {ts : List Ty} {j : Nat} {b : TFlat rs} {vs_tgt : List ((t : Ty) × Val t)}
      {ls_tgt : List (SlabFrame rs)},
      slabLookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
      ∃ J : Cont ts,
        lookupL ls_d ts j = some J ∧
        ∀ f < fuel, ∀ (xs : Tup Val ts) m' s s' res, s.Rel m' →
          interp tbl f ls_tgt (pushTup xs vs_tgt) b s = some (res, s') →
          (∀ m'', s'.Rel m'' → Q res m'') → J xs m' := by
  induction hrel with
  | nil =>
    intro ts j b vs_tgt ls_tgt hlook; cases hlook
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j b vs_tgt ls_tgt hlook
    have hlen : frame.entries.length = seg.length := wpEntriesRel_length hEntries
    dsimp only [slabLookupLabel] at hlook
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

theorem interp_wp_complete {tbl : List TFlatFn} {Γ : Env}
    (hΓ : ∀ f as bs xs m P E, slabEnv tbl f as bs xs m P E → Γ f as bs xs m P E) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (SlabFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs)
      (s s' : SlabMem) (res : Tup Val rs) (m : Mem 64),
      WpFramesRel tbl fuel Q ls_i ls_d →
      s.Rel m →
      interp tbl fuel ls_i vs tf s = some (res, s') →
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
        dsimp only [interp] at hrun
        cases hop : slabEvalOp vs op with
        | none => rw [hop] at hrun; cases hrun
        | some r =>
          rw [hop] at hrun
          dsimp only [slabEvalOp] at hop
          cases hdet : opCodeIsDet op.code with
          | false => simp only [hdet, Bool.false_eq_true, ↓reduceIte] at hop; cases hop
          | true =>
            simp only [hdet, ↓reduceIte] at hop
            cases hargs : slabEvalArgs vs op.args with
            | none => rw [hargs] at hop; cases hop
            | some vargs =>
              rw [hargs] at hop
              obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_slabEvalArgs hargs
              dsimp only [denote]; rw [hdargs]; dsimp only [wp, Op.wp]; rw [hvals]
              exact opCode_wp_of_det_eval? op.code vargs _ hdet hop
                (ih fuel hlt Q X ls_i ls_d (pushTup r vs) k s s' res m hFrel' hSrel hrun hQ)
      | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => cases hrun
      | load t a k =>
        dsimp only [interp] at hrun
        cases ha : slabEvalArg vs a with
        | none => rw [ha] at hrun; cases hrun
        | some av =>
          rw [ha] at hrun; dsimp only at hrun
          cases hv : s.loadVal t av with
          | none => rw [hv] at hrun; cases hrun
          | some v =>
            rw [hv] at hrun; dsimp only at hrun
            obtain ⟨da, hda, hva⟩ := denoteArg_of_slabEvalArg ha
            dsimp only [denote]; rw [hda]; dsimp only [wp]; rw [hva]
            exact ⟨v, SlabMem.loadVal_eq hSrel hv,
              ih fuel hlt Q X ls_i ls_d (⟨t, v⟩ :: vs) k s s' res m hFrel' hSrel hrun hQ⟩
      | store v a k =>
        dsimp only [interp] at hrun
        cases hv : slabEvalArg vs v with
        | none => rw [hv] at hrun; cases hrun
        | some vv =>
          cases ha : slabEvalArg vs a with
          | none => rw [hv, ha] at hrun; cases hrun
          | some av =>
            rw [hv, ha] at hrun; dsimp only at hrun
            cases hst : s.storeMem _ av vv with
            | none => rw [hst] at hrun; cases hrun
            | some s1 =>
              rw [hst] at hrun; dsimp only at hrun
              obtain ⟨dv, hdv, hvv⟩ := denoteArg_of_slabEvalArg hv
              obtain ⟨da, hda, hav⟩ := denoteArg_of_slabEvalArg ha
              obtain ⟨hld, hrel1⟩ := SlabMem.storeMem_rel hSrel hst
              dsimp only [denote]; rw [hdv, hda]; dsimp only [wp]; rw [hvv, hav]
              exact ⟨hld,
                ih fuel hlt Q X ls_i ls_d vs k s1 s' res
                  (LeanQbe.T.storeMem m _ av vv) hFrel' hrel1 hrun hQ⟩
      | call f bs args k =>
        dsimp only [interp] at hrun
        cases ha : slabEvalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : lookupFlat tbl f _ bs with
          | none => rw [hl] at hrun; cases hrun
          | some calleeTf =>
            rw [hl] at hrun; dsimp only at hrun
            cases hc : interp tbl fuel [] (pushTup vargs []) calleeTf s with
            | none => rw [hc] at hrun; cases hrun
            | some p =>
              rcases p with ⟨rets, s1⟩
              rw [hc] at hrun; dsimp only at hrun
              obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_slabEvalArgs ha
              dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]
              refine ⟨fun r m1 => r = rets ∧ s1.Rel m1, X,
                hΓ _ _ _ _ _ _ _ ⟨calleeTf, fuel, s, s1, rets, hl, hSrel, hc,
                  fun m1 hm1 => ⟨rfl, hm1⟩⟩,
                fun r m1 ⟨hr, hm1⟩ => ?_,
                fun _ _ _ _ hX => hX⟩
              subst hr
              exact ih fuel hlt Q X ls_i ls_d (pushTup r vs) k s1 s' res m1 hFrel' hm1 hrun hQ
      | callTable ctbl bs idx args k =>
        dsimp only [interp] at hrun
        cases hi : slabEvalArg vs idx with
        | none => rw [hi] at hrun; cases hrun
        | some vidx =>
          cases ha : slabEvalArgs vs args with
          | none => rw [hi, ha] at hrun; cases hrun
          | some vargs =>
            rw [hi, ha] at hrun; dsimp only at hrun
            cases htgt : ctbl.targets[vidx.toNat]? with
            | none => rw [htgt] at hrun; cases hrun
            | some f =>
              rw [htgt] at hrun; dsimp only at hrun
              cases hl : lookupFlat tbl f _ bs with
              | none => rw [hl] at hrun; cases hrun
              | some calleeTf =>
                rw [hl] at hrun; dsimp only at hrun
                cases hc : interp tbl fuel [] (pushTup vargs []) calleeTf s with
                | none => rw [hc] at hrun; cases hrun
                | some p =>
                  rcases p with ⟨rets, s1⟩
                  rw [hc] at hrun; dsimp only at hrun
                  obtain ⟨didx, hdidx, hvidx⟩ := denoteArg_of_slabEvalArg hi
                  obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_slabEvalArgs ha
                  dsimp only [denote]; rw [hdidx, hdargs]; dsimp only [wp]; rw [hvidx, hvals]
                  refine ⟨f, htgt, fun r m1 => r = rets ∧ s1.Rel m1, X,
                    hΓ _ _ _ _ _ _ _ ⟨calleeTf, fuel, s, s1, rets, hl, hSrel, hc,
                      fun m1 hm1 => ⟨rfl, hm1⟩⟩,
                    fun r m1 ⟨hr, hm1⟩ => ?_,
                    fun _ _ _ _ hX => hX⟩
                  subst hr
                  exact ih fuel hlt Q X ls_i ls_d (pushTup r vs) k s1 s' res m1 hFrel' hm1 hrun hQ
      | stackalloc _ _ _ _ _ => cases hrun
      | jnz c t e =>
        dsimp only [interp] at hrun
        cases hc : slabEvalArg vs c with
        | none => rw [hc] at hrun; cases hrun
        | some b =>
          obtain ⟨dc, hdc, hvc⟩ := denoteArg_of_slabEvalArg hc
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
        dsimp only [interp] at hrun
        cases ha : slabEvalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : slabLookupLabel ls_i j with
          | none => rw [hl] at hrun; cases hrun
          | some entry =>
            rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
            rw [hl] at hrun; dsimp only at hrun
            cases hdec : listTyDecEq ts' _ with
            | isFalse _ => rw [hdec] at hrun; cases hrun
            | isTrue heq =>
              cases heq
              rw [hdec] at hrun; dsimp only at hrun
              obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_slabEvalArgs ha
              obtain ⟨J, hJlook, hJ⟩ := wpFramesRel_lookup hFrel hl
              dsimp only [denote]; rw [hJlook, hdargs]; dsimp only [wp]; rw [hvals]
              exact hJ fuel hlt vargs m s s' res hSrel hrun hQ
      | ret vs' =>
        dsimp only [interp] at hrun
        cases ha : slabEvalArgs vs vs' with
        | none => rw [ha] at hrun; cases hrun
        | some rets =>
          rw [ha] at hrun; cases hrun
          obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_slabEvalArgs ha
          dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]
          exact hQ m hSrel
      | exit _ _ => cases hrun
      | hlt => cases hrun
      | group bodies k =>
        dsimp only [interp] at hrun
        dsimp only [denote, wp]
        intro Js hclosed
        let frame := SlabFrame.ofTBlocks bodies vs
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


/-! ## 6. Generic Tables, `Func.wp` Pinning & Concrete Slab Environments -/

/-- Run the table entry named `f` (signature `as → bs`) on `xs` from slab `s`. -/
def runCall (tbl : List TFlatFn) (fuel : Nat) (f : Sym) {as bs : List Ty} (xs : Tup Val as)
    (s : SlabMem) : Option (Tup Val bs × SlabMem) :=
  match lookupFlat tbl f as bs with
  | some tf => interp tbl fuel [] (pushTup xs []) tf s
  | none => none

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

/-- `lookupFlat` only returns bodies of table entries with the requested name & signature. -/
theorem lookupFlat_some {tbl : List TFlatFn} {f : Sym} {as bs : List Ty} {tf : TFlat bs}
    (hl : lookupFlat tbl f as bs = some tf) :
    ∃ e ∈ tbl, ∃ (_ : e.name = f) (_ : e.as = as) (hr : e.rs = bs), hr ▸ e.body = tf := by
  dsimp only [lookupFlat] at hl
  cases hf : tbl.find? (fun e => e.name == f && Ty.listBeq e.as as && Ty.listBeq e.rs bs) with
  | none => rw [hf] at hl; cases hl
  | some e =>
    rw [hf] at hl
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    rcases hpred with ⟨⟨hn, ha⟩, hr⟩
    refine ⟨e, List.mem_of_find?_eq_some hf, hn, ha, hr, ?_⟩
    dsimp only at hl
    cases hdec : listTyDecEq e.rs bs with
    | isFalse hne => exact absurd hr hne
    | isTrue h' => rw [hdec] at hl; cases hl; rfl

/-- Any table whose entries all denote functions of `M` is sound for `Env.ofModule M Γ`. -/
theorem tblSound_of_flat {Γ : Env} {M : Module} (hM : ModuleOk Γ M) {tbl : List TFlatFn}
    (htbl : ∀ e ∈ tbl, e.toFn ∈ M.fns) : TblSound (Env.ofModule M Γ) tbl := by
  intro f as bs tf hl xs m P E hG
  obtain ⟨e, hmem, rfl, rfl, rfl, rfl⟩ := lookupFlat_some hl
  exact hM.ofModule.wp_mem (htbl e hmem) (fn := e.toFn) hG

/-- Any `reifyFns`-built table whose functions are well-formed and satisfy `Func.wp Γ` is sound
for an arbitrary environment `Γ` (including non-`Env.ofModule` SCC/linked environments). -/
theorem tblSound_of_wp {Γ : Env} {fns : List Fn}
    (hwf : ∀ fn ∈ fns, fn.Wf)
    (hwp : ∀ fn ∈ fns, ∀ xs m P E, Γ fn.name fn.as fn.rs xs m P E → Func.wp Γ fn.body xs m P E) :
    TblSound Γ (reifyFns fns) := by
  intro f as bs tf hl xs m P E hG
  obtain ⟨e, hmem, rfl, rfl, rfl, rfl⟩ := lookupFlat_some hl
  rcases List.mem_map.mp hmem with ⟨fn, hfn, rfl⟩
  exact Func.renorm_spec (hwf fn hfn) (hwp fn hfn xs m P E hG)

/-- **`Func.wp` pin (arbitrary `TblSound Γ`):** generalizes `wp_pin_of_interp` from
`Env.ofModule M Γ` to any environment `Γ` for which `TblSound Γ tbl` holds. -/
theorem wp_pin_of_interp_tbl {Γ : Env} {tbl : List TFlatFn} (htbl : TblSound Γ tbl)
    {as rs : List Ty} {body : Func as rs} (hwf : body.Wf)
    {xs : Tup Val as} {m : Mem 64} {s s' : SlabMem} (hrel : s.Rel m) {fuel : Nat}
    {res : Tup Val rs}
    (hrun : interp tbl fuel [] (pushTup xs []) (reifyFunc body) s = some (res, s'))
    {Q : Post rs} {X : XPost} (hwp : Func.wp Γ body xs m Q X) :
    ∃ m', s'.Rel m' ∧ Q res m' :=
  interp_wp_sound htbl fuel Q X [] [] (pushTup xs []) (reifyFunc body)
    s s' res m .nil hrel (Func.renorm_spec hwf hwp) hrun

/-- `reifyFunc`-built tables over a sub-list of `M.fns` denote functions of `M`. -/
theorem reifyFns_in {Γ : Env} {M : Module} (hM : ModuleOk Γ M) {sub : List Fn}
    (hsub : ∀ fn ∈ sub, fn ∈ M.fns) : ∀ e ∈ reifyFns sub, e.toFn ∈ M.fns := by
  intro e he
  rcases List.mem_map.mp he with ⟨fn, hfn, rfl⟩
  have hfnM := hsub fn hfn
  have hren := Func.renorm_eq_self (hM.wf_mem hfnM)
  show (⟨fn.name, fn.as, fn.rs, Func.renorm fn.body⟩ : Fn) ∈ M.fns
  rw [hren]
  exact hfnM

/-- **`Func.wp` pin:** every postcondition `Q` valid for `body` in `Env.ofModule M Γ` holds at the
concrete result of a successful `interp` run of `reifyFunc body` (no vacuous `UB`/other result). -/
theorem wp_pin_of_interp {Γ : Env} {M : Module} (hM : ModuleOk Γ M) {tbl : List TFlatFn}
    (htbl : ∀ e ∈ tbl, e.toFn ∈ M.fns) {as rs : List Ty} {body : Func as rs} (hwf : body.Wf)
    {xs : Tup Val as} {m : Mem 64} {s s' : SlabMem} (hrel : s.Rel m) {fuel : Nat}
    {res : Tup Val rs}
    (hrun : interp tbl fuel [] (pushTup xs []) (reifyFunc body) s = some (res, s'))
    {Q : Post rs} {X : XPost} (hwp : Func.wp (Env.ofModule M Γ) body xs m Q X) :
    ∃ m', s'.Rel m' ∧ Q res m' :=
  interp_wp_sound (tblSound_of_flat hM htbl) fuel Q X [] [] (pushTup xs []) (reifyFunc body)
    s s' res m .nil hrel (Func.renorm_spec hwf hwp) hrun

/-- **`Func.wp` pin by name:** as `wp_pin_of_interp`, for the module function `fn` run through
`runCall` (requires `M`'s function names to be distinct). -/
theorem wp_pin_of_runCall {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    (hnd : (M.fns.map Fn.name).Nodup) {tbl : List TFlatFn} (htbl : ∀ e ∈ tbl, e.toFn ∈ M.fns)
    {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64} {s s' : SlabMem}
    (hrel : s.Rel m) {fuel : Nat} {res : Tup Val fn.rs}
    (hrun : runCall tbl fuel fn.name xs s = some (res, s'))
    {Q : Post fn.rs} {X : XPost} (hwp : Func.wp (Env.ofModule M Γ) fn.body xs m Q X) :
    ∃ m', s'.Rel m' ∧ Q res m' := by
  dsimp only [runCall] at hrun
  cases hl : lookupFlat tbl fn.name fn.as fn.rs with
  | none => rw [hl] at hrun; cases hrun
  | some tf =>
    rw [hl] at hrun; dsimp only at hrun
    obtain ⟨e, hmem, hn, _, _, htf⟩ := lookupFlat_some hl
    have hge : e.toFn = fn := nodup_map_eq_of_mem hnd (htbl e hmem) hfn hn
    subst hge
    cases htf
    exact interp_wp_sound (tblSound_of_flat hM htbl) fuel Q X [] [] (pushTup xs []) e.body
      s s' res m .nil hrel hwp hrun

/-- Every function of `M` implements any environment `Γ` that contains `slabEnv tbl`. -/
theorem slabEnv_wp_of_mem {M : Module} (hnd : (M.fns.map Fn.name).Nodup) {tbl : List TFlatFn}
    (htbl : ∀ e ∈ tbl, e.toFn ∈ M.fns) {Γ : Env}
    (hΓ : ∀ f as bs xs m P E, slabEnv tbl f as bs xs m P E → Γ f as bs xs m P E) :
    ∀ f ∈ M.fns, ∀ xs m Q X,
      slabEnv tbl f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X := by
  intro f hf xs m Q X h
  rcases h with ⟨tf, fuel, s, s', res, hlook, hSrel, hrun, hQ⟩
  obtain ⟨e, hmem, hn, _, _, htf⟩ := lookupFlat_some hlook
  have hge : e.toFn = f := nodup_map_eq_of_mem hnd (htbl e hmem) hf hn
  subst hge
  cases htf
  exact interp_wp_complete hΓ fuel Q X [] [] (pushTup xs []) e.body s s' res m .nil hSrel hrun hQ

/-- A successful `runCall` from a slab related to `m` satisfies any postcondition `Q` implied by
`(res, m')` where `s'.Rel m'`. -/
theorem slabEnv_of_runCall_q {tbl : List TFlatFn} {fuel : Nat} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {s s' : SlabMem} {res : Tup Val bs} (hrel : s.Rel m)
    (hrun : runCall tbl fuel f xs s = some (res, s')) (Q : Post bs)
    (hQ : ∀ m', s'.Rel m' → Q res m') (X : XPost) :
    slabEnv tbl f as bs xs m Q X := by
  dsimp only [runCall] at hrun
  cases hl : lookupFlat tbl f as bs with
  | none => rw [hl] at hrun; cases hrun
  | some tf =>
    rw [hl] at hrun; dsimp only at hrun
    exact ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩

/-- A successful `runCall` from a slab related to `m` is a concrete `slabEnv` witness. -/
theorem slabEnv_of_runCall {tbl : List TFlatFn} {fuel : Nat} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {s s' : SlabMem} {res : Tup Val bs} (hrel : s.Rel m)
    (hrun : runCall tbl fuel f xs s = some (res, s')) (X : XPost) :
    slabEnv tbl f as bs xs m (fun r _ => r = res) X :=
  slabEnv_of_runCall_q hrel hrun (fun r _ => r = res) (fun _ _ => rfl) X

/-- Extract the final slab from a run whose projected result is known. -/
theorem runCall_of_map_fst {tbl : List TFlatFn} {fuel : Nat} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {s : SlabMem} {res : Tup Val bs}
    (h : (runCall tbl fuel f xs s).map Prod.fst = some res) :
    ∃ s', runCall tbl fuel f xs s = some (res, s') := by
  cases hr : runCall tbl fuel f xs s with
  | none => rw [hr] at h; cases h
  | some p => rw [hr] at h; cases h; exact ⟨p.2, rfl⟩

end

end LeanQbe.T.NvKit

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Proofs.Full
public import LeanQbe.T.Examples.Cec.KissatLink
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# CEC v2 Non-Vacuity Witnesses: NV-0 & Kernel-Verified NV-1 Execution (`Cec.Proofs.FullNv`)

Establishes both static (`NV-0`) and kernel-verified closed-module execution (`NV-1`) non-vacuity
for `cec_check_bytes` (`0` `public section`, `0` legacy `Proof.*` imports, `<= std3`):
- **NV-0:** `nvProbBs` (`MiterEquiv`), `nvBadProbBs` (`MiterNonEquiv`), and concrete `Mem 64`
  slabs (`nvMem`, `nvCexMem`) discharging the three-buffer `cecCheckBytesSpec` precondition.
- **NV-1 (accept, `ret = 20#64`):** A private verified pure binary-tree slab interpreter
  (`interpFlatSlab`) reduces `cec_check_bytes` on `(nvProbBs, [], 640 B work)` to `20#64` inside
  the Lean kernel via `t_kernel_rfl` and proves directly in `Func.wp` semantics that every
  postcondition `Q` valid for `cec_check_bytes` under `Env.ofModule cecLinkedMod cecLinkedEnv`
  on `nvMem` holds at `(20#64, m')` (forcing `ret = 20#64` and ruling out vacuous `0`/`10`/UB).
- **NV-1 (counterexample, `ret = 10#64`):** Same verified reduction on
  `(nvBadProbBs, nvCexHintsBs, 640 B work)` forces `(10#64, m')` under `Func.wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.FullNv

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink

/-! ## 1. Concrete `CEC2` / `CEH2` Wire Payloads (`NV-0`) -/

/-- Equivalent `CEC2` problem buffer (`n_pi = 1`, `n_gates = 0`, `n_out = 1`, outs `[(2, 2)]`,
`28` bytes = `7` little-endian `u32` words). -/
@[expose] public def nvProbBs : List UInt8 :=
  [ 0x43, 0x45, 0x43, 0x32
  , 2, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0
  , 1, 0, 0, 0
  , 2, 0, 0, 0
  , 2, 0, 0, 0 ]

/-- Non-equivalent `CEC2` problem buffer (`n_pi = 1`, `n_gates = 0`, `n_out = 1`, outs `[(2, 3)]`,
`28` bytes = `7` little-endian `u32` words). -/
@[expose] public def nvBadProbBs : List UInt8 :=
  [ 0x43, 0x45, 0x43, 0x32
  , 2, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0
  , 1, 0, 0, 0
  , 2, 0, 0, 0
  , 3, 0, 0, 0 ]

/-- `CEH2` hint stream carrying one `CEC_OP_CEX_PI` record (`n_words = 1`, `bits = [0]`,
`24` bytes = `6` little-endian `u32` words). -/
@[expose] public def nvCexHintsBs : List UInt8 :=
  [ 0x43, 0x45, 0x48, 0x32
  , 1, 0, 0, 0
  , 5, 0, 0, 0
  , 8, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0 ]

/-- Parsed `CecProb` for `nvProbBs`. -/
@[expose] public def nvProb : CecProb :=
  { orig := { A := 1, nodes := #[] }, outs := [(2, 2)] }

/-- Parsed `CecProb` for `nvBadProbBs`. -/
@[expose] public def nvBadProb : CecProb :=
  { orig := { A := 1, nodes := #[] }, outs := [(2, 3)] }

public theorem nvProbBs_parse : parseCecProb nvProbBs = some nvProb := by
  unfold parseCecProb
  simp [nvProbBs, nvProb, rd32List, rd32LE, cec2Magic, cec2Version, cecMaxNodes, cecMaxOut,
    parseGates, parseOutPairs]

public theorem nvProb_miterEquiv : MiterEquiv nvProb.toMiter := by
  intro ρ p hp
  simp only [nvProb, CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  rfl

/-- `NV-0` (equiv): `nvProbBs` parses to a combinationally equivalent `CecMiter`. -/
public theorem cec_nv_parse_equiv :
    ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter :=
  ⟨nvProb, nvProbBs_parse, nvProb_miterEquiv⟩

public theorem nvBadProbBs_parse : parseCecProb nvBadProbBs = some nvBadProb := by
  unfold parseCecProb
  simp [nvBadProbBs, nvBadProb, rd32List, rd32LE, cec2Magic, cec2Version, cecMaxNodes, cecMaxOut,
    parseGates, parseOutPairs]

public theorem nvBadProb_miterNonEquiv : MiterNonEquiv nvBadProb.toMiter := by
  refine ⟨fun _ => false, (2, 3), by simp [nvBadProb, CecProb.toMiter], ?_⟩
  decide

/-- `NV-0` (non-equiv): `nvBadProbBs` parses to a combinationally non-equivalent `CecMiter`. -/
public theorem cec_nv_parse_nonequiv :
    ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter :=
  ⟨nvBadProb, nvBadProbBs_parse, nvBadProb_miterNonEquiv⟩

/-! ## 2. Concrete `Mem 64` Precondition Slabs (`668` B Accept & `692` B CEX) -/

@[expose] public def nvWorkPtr : BitVec 64 := 0x1000#64
@[expose] public def nvWorkCap : BitVec 64 := 0x280#64
@[expose] public def nvProbPtr : BitVec 64 := 0x1280#64
@[expose] public def nvProbLen : BitVec 64 := 28#64
@[expose] public def nvHintsPtr : BitVec 64 := 0x129C#64
@[expose] public def nvHintsLen : BitVec 64 := 0#64
@[expose] public def nvCexHintsLen : BitVec 64 := 24#64

@[expose] public def nvWorkBs : List UInt8 :=
  List.replicate 640 (0 : UInt8)

@[expose] public def nvSlabBytes : List UInt8 :=
  nvWorkBs ++ nvProbBs

@[expose] public def nvCexSlabBytes : List UInt8 :=
  nvWorkBs ++ nvBadProbBs ++ nvCexHintsBs

/-- Concrete `668`-byte `Mem 64` slab (`640` B workspace at `0x1000` + `nvProbBs` at `0x1280`). -/
@[expose] public def nvMem : Mem 64 :=
  nvSlabBytes.At nvWorkPtr

/-- Concrete `692`-byte `Mem 64` slab (`640` B work + `nvBadProbBs` + `nvCexHintsBs`). -/
@[expose] public def nvCexMem : Mem 64 :=
  nvCexSlabBytes.At nvWorkPtr

public theorem nvProbBs_length : nvProbBs.length = nvProbLen.toNat := rfl

public theorem nvBadProbBs_length : nvBadProbBs.length = nvProbLen.toNat := rfl

public theorem nvCexHintsBs_length : nvCexHintsBs.length = nvCexHintsLen.toNat := rfl

public theorem nvWorkBs_length : nvWorkBs.length = nvWorkCap.toNat := by
  rw [nvWorkBs, List.length_replicate]; rfl

/-- `nvMem` satisfies the three-buffer separation-logic footprint of `cecCheckBytesSpec`. -/
public theorem nvMem_sep :
    (bytesMem nvProbPtr nvProbBs ⋆ bytesMem nvHintsPtr [] ⋆ bytesMem nvWorkPtr nvWorkBs ⋆
      (emp : Mem 64 → Prop)) nvMem := by
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvProbBs.length = 28 := rfl
  have hlen : nvWorkBs.length + nvProbBs.length ≤ 2 ^ 64 := by
    rw [hl_w, hl_p]; decide
  have hsep := Mem.At_append_sep nvWorkBs nvProbBs nvWorkPtr hlen
  have hself : Eq (nvSlabBytes.At nvWorkPtr) nvMem := rfl
  have hadr : nvWorkPtr + BitVec.ofNat 64 nvWorkBs.length = nvProbPtr := by
    rw [hl_w]; rfl
  rw [show nvSlabBytes = nvWorkBs ++ nvProbBs from rfl, hsep, hadr] at hself
  have hwp : (bytesMem nvWorkPtr nvWorkBs ⋆ bytesMem nvProbPtr nvProbBs) nvMem := by
    rw [bytesMem_eq_At nvWorkPtr nvWorkBs (by rw [hl_w]; decide),
      bytesMem_eq_At nvProbPtr nvProbBs (by rw [hl_p]; decide)]
    exact hself
  have hpw : (bytesMem nvProbPtr nvProbBs ⋆ bytesMem nvWorkPtr nvWorkBs) nvMem := by
    rw [sep_comm]; exact hwp
  simpa [bytesMem_nil, Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep, sep_assoc] using hpw

/-- `nvCexMem` satisfies the three-buffer separation-logic footprint of `cecCheckBytesSpec`. -/
public theorem nvCexMem_sep :
    (bytesMem nvProbPtr nvBadProbBs ⋆ bytesMem nvHintsPtr nvCexHintsBs ⋆
      bytesMem nvWorkPtr nvWorkBs ⋆ (emp : Mem 64 → Prop)) nvCexMem := by
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvBadProbBs.length = 28 := rfl
  have hl_h : nvCexHintsBs.length = 24 := rfl
  have hl_wp : (nvWorkBs ++ nvBadProbBs).length = 668 := by
    rw [List.length_append, hl_w, hl_p]
  have hsep1 := Mem.At_append_sep (nvWorkBs ++ nvBadProbBs) nvCexHintsBs nvWorkPtr
    (by rw [hl_wp, hl_h]; decide)
  have hsep2 := Mem.At_append_sep nvWorkBs nvBadProbBs nvWorkPtr
    (by rw [hl_w, hl_p]; decide)
  have hadr1 : nvWorkPtr + BitVec.ofNat 64 (nvWorkBs ++ nvBadProbBs).length = nvHintsPtr := by
    rw [hl_wp]; rfl
  have hadr2 : nvWorkPtr + BitVec.ofNat 64 nvWorkBs.length = nvProbPtr := by
    rw [hl_w]; rfl
  have hself : Eq (nvCexSlabBytes.At nvWorkPtr) nvCexMem := rfl
  rw [show nvCexSlabBytes = (nvWorkBs ++ nvBadProbBs) ++ nvCexHintsBs from rfl,
    hsep1, hadr1, hsep2, hadr2] at hself
  have hbm :
      ((bytesMem nvWorkPtr nvWorkBs ⋆ bytesMem nvProbPtr nvBadProbBs) ⋆
        bytesMem nvHintsPtr nvCexHintsBs) nvCexMem := by
    rw [bytesMem_eq_At nvWorkPtr nvWorkBs (by rw [hl_w]; decide),
      bytesMem_eq_At nvProbPtr nvBadProbBs (by rw [hl_p]; decide),
      bytesMem_eq_At nvHintsPtr nvCexHintsBs (by rw [hl_h]; decide)]
    exact hself
  have heq :
      ((bytesMem nvWorkPtr nvWorkBs ⋆ bytesMem nvProbPtr nvBadProbBs) ⋆
        bytesMem nvHintsPtr nvCexHintsBs) =
      (bytesMem nvProbPtr nvBadProbBs ⋆ bytesMem nvHintsPtr nvCexHintsBs ⋆
        bytesMem nvWorkPtr nvWorkBs ⋆ (emp : Mem 64 → Prop)) := by
    rw [Std.ExtHashMap.sep_emp]
    ac_rfl
  exact heq ▸ hbm

/-- Concrete `Mem 64` non-vacuity witness showing `nvMem` discharges `cec_check_bytes_sound`. -/
public theorem nv_cec_check_bytes_wp :
    Func.wp cecSolvedEnv Src.Driver.cec_check_bytes_body
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()) nvMem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = nvWorkCap.toNat ∧
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) ∧
          (res = cecAccept64 →
            ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter) ∧
          (res = cecSat64 →
            ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem nvProbPtr nvProbBs ⋆ bytesMem nvHintsPtr [] ⋆ bytesMem nvWorkPtr workBs' ⋆
            (emp : Mem 64 → Prop)) m')
      (fun _ _ _ _ => False) :=
  cec_check_bytes_sound nvProbPtr nvProbLen nvHintsPtr nvHintsLen nvWorkPtr nvWorkCap
    nvProbBs [] nvWorkBs emp nvMem _ nvProbBs_length rfl nvWorkBs_length nvMem_sep
    (fun _ workBs' _ hwl hdom h20 h10 hm' => ⟨workBs', hwl, hdom, h20, h10, hm'⟩)

/-! ## 3. Private Pure Binary-Tree Slab Memory (`BTree`, `SlabMem`) -/

private inductive BTree where
  | leaf (b : UInt8)
  | node (l r : BTree)

private def BTree.zero : Nat → BTree
  | 0 => .leaf 0
  | d + 1 => let t := BTree.zero d; .node t t

private def BTree.get : Nat → BTree → Nat → UInt8
  | 0, .leaf b, _ => b
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then BTree.get d l (idx / 2) else BTree.get d r (idx / 2)
  | _, _, _ => 0

private def BTree.set : Nat → BTree → Nat → UInt8 → BTree
  | 0, .leaf _, _, v => .leaf v
  | d + 1, .node l r, idx, v =>
    if idx % 2 == 0 then .node (BTree.set d l (idx / 2) v) r
    else .node l (BTree.set d r (idx / 2) v)
  | _, t, _, _ => t

private def BTree.setBytesAux (d : Nat) (t : BTree) (off : Nat) : List UInt8 → BTree
  | [] => t
  | b :: bs => BTree.setBytesAux d (BTree.set d t off b) (off + 1) bs

private def BTree.getBytesAux (d : Nat) (t : BTree) (off : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => BTree.get d t off :: BTree.getBytesAux d t (off + 1) n

private inductive BTree.Wf : Nat → BTree → Prop where
  | leaf (b : UInt8) : BTree.Wf 0 (.leaf b)
  | node {d l r} : BTree.Wf d l → BTree.Wf d r → BTree.Wf (d + 1) (.node l r)

private theorem BTree.zero_wf : ∀ d, BTree.Wf d (BTree.zero d)
  | 0 => .leaf 0
  | d + 1 => .node (BTree.zero_wf d) (BTree.zero_wf d)

private theorem BTree.get_zero : ∀ d idx, BTree.get d (BTree.zero d) idx = 0
  | 0, _ => rfl
  | d + 1, idx => by
    dsimp only [BTree.zero, BTree.get]
    split <;> exact BTree.get_zero d (idx / 2)

private theorem BTree.set_wf {d t} (hwf : BTree.Wf d t) (idx : Nat) (v : UInt8) :
    BTree.Wf d (BTree.set d t idx v) := by
  induction hwf generalizing idx with
  | leaf _ => exact .leaf v
  | node hl hr ihl ihr =>
    dsimp only [BTree.set]
    split
    · exact .node (ihl (idx / 2)) hr
    · exact .node hl (ihr (idx / 2))

private theorem BTree.setBytesAux_wf {d t} (hwf : BTree.Wf d t) (off : Nat) (bs : List UInt8) :
    BTree.Wf d (BTree.setBytesAux d t off bs) := by
  induction bs generalizing t off with
  | nil => exact hwf
  | cons b bs ih => exact ih (BTree.set_wf hwf off b) (off + 1)

private theorem BTree.get_set_self {d t} (hwf : BTree.Wf d t) (idx : Nat) (v : UInt8) :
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

private theorem BTree.get_set_ne {d t} (hwf : BTree.Wf d t) {i j : Nat}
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

private theorem BTree.get_setBytesAux_out {d t} (hwf : BTree.Wf d t) {off idx : Nat}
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

private theorem BTree.get_setBytesAux_in {d t} (hwf : BTree.Wf d t) {off k : Nat}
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

private structure SlabMem where
  base : BitVec 64
  len : Nat
  tree : BTree

private def SlabMem.loadBytes (s : SlabMem) (a : BitVec 64) (n : Nat) : Option (List UInt8) :=
  let off := (a - s.base).toNat
  if off + n ≤ s.len then some (BTree.getBytesAux 10 s.tree off n) else none

private def SlabMem.loadInt (s : SlabMem) (a : BitVec 64) (n : Nat) : Option Int :=
  (s.loadBytes a n).map Int.ofBytes

private def SlabMem.loadVal (s : SlabMem) (t : Ty) (a : BitVec 64) : Option (Val t) :=
  (s.loadInt a t.bytes).bind fun i =>
    match t with
    | .bool => if i == 0 || i == 1 then some (i == 1) else none
    | .bits n => some (ofBits (.bits n) (BitVec.ofInt n i))
    | .float f => some (ofBits (.float f) (BitVec.ofInt f.width i))
    | .pair x y => some (ofBits (.pair x y) (BitVec.ofInt (x.size + y.size) i))

private def SlabMem.storeMem (s : SlabMem) (t : Ty) (a : BitVec 64) (v : Val t) : Option SlabMem :=
  let off := (a - s.base).toNat
  if off + t.bytes ≤ s.len then
    let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
    some { s with tree := BTree.setBytesAux 10 s.tree off bs }
  else
    none

private def SlabMem.Rel (s : SlabMem) (m : Mem 64) : Prop :=
  s.len ≤ 1024 ∧ BTree.Wf 10 s.tree ∧
    ∀ p : BitVec 64,
      m[p]? =
        if (p - s.base).toNat < s.len then some (BTree.get 10 s.tree (p - s.base).toNat)
        else none

private theorem mapM_id_map_some {α : Type _} (xs : List α) {β : Type _} (f : α → β) :
    (xs.map (fun x => some (f x))).mapM id = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, id_eq, ih]
    rfl

private theorem BTree.getBytesAux_eq_map (d : Nat) (t : BTree) :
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

private theorem SlabMem.loadBytes_eq {s : SlabMem} {m : Mem 64} (hrel : s.Rel m)
    {a : BitVec 64} {n : Nat} {bs : List UInt8} (hl : s.loadBytes a n = some bs) :
    m.loadBytes a n = some bs := by
  rcases hrel with ⟨hlen, _, hget⟩
  dsimp only [SlabMem.loadBytes] at hl
  split at hl
  · rename_i hfit
    cases hl
    rw [mem_loadBytes_def]
    have hmap : (List.range n).map (fun i => m.get? (a + BitVec.ofNat 64 i)) =
        (List.range n).map (fun i => some (BTree.get 10 s.tree ((a - s.base).toNat + i))) := by
      apply List.map_congr_left
      intro i hi
      have hi' : i < n := List.mem_range.mp hi
      have hsub := sub_add_ofNat_toNat (a := a) (base := s.base) (i := i) (by omega)
      rw [Std.ExtHashMap.get?_eq_getElem?, hget, hsub]
      have hlt : (a - s.base).toNat + i < s.len := by omega
      simp only [hlt, ↓reduceIte]
    rw [hmap, mapM_id_map_some, BTree.getBytesAux_eq_map]
  · cases hl

private theorem SlabMem.loadVal_eq {s : SlabMem} {m : Mem 64} (hrel : s.Rel m)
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

private theorem SlabMem.storeMem_rel {s s' : SlabMem} {m : Mem 64} (hrel : s.Rel m)
    {t : Ty} {a : BitVec 64} {v : Val t} (hs : s.storeMem t a v = some s') :
    (∃ i, m.loadInt a t.bytes = some i) ∧ s'.Rel (LeanQbe.T.storeMem m t a v) := by
  rcases hrel with ⟨hlen, hwf, hget⟩
  dsimp only [SlabMem.storeMem] at hs
  split at hs
  · rename_i hfit
    cases hs
    have hlb : m.loadBytes a t.bytes =
        some (BTree.getBytesAux 10 s.tree (a - s.base).toNat t.bytes) :=
      SlabMem.loadBytes_eq ⟨hlen, hwf, hget⟩
        (by dsimp only [SlabMem.loadBytes]; simp only [hfit, ↓reduceIte])
    refine ⟨⟨Int.ofBytes _, by rw [mem_loadInt_def, hlb]; rfl⟩, ?_⟩
    let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
    have hbsLen : bs.length = t.bytes := Int.toBytes_length _ _
    refine ⟨hlen, BTree.setBytesAux_wf hwf _ bs, fun p => ?_⟩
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

/-! ## 4. Private Pure Slab Interpreter & Direct `Func.wp` Soundness -/

private structure SlabFrame (rs : List Ty) where
  entries : List ((_ : List Ty) × TFlat rs)
  vs : List ((t : Ty) × Val t)

private def slabPushBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig →
    List ((_ : List Ty) × TFlat rs) → List ((_ : List Ty) × TFlat rs)
  | [], .nil, acc => acc
  | _ :: _, .cons (ts := ts) b bs, acc => slabPushBlocks bs (⟨ts, b⟩ :: acc)

private def SlabFrame.ofTBlocks {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (vs : List ((t : Ty) × Val t)) : SlabFrame rs :=
  ⟨slabPushBlocks bodies [], vs⟩

private def slabLookupLabel {rs : List Ty} : List (SlabFrame rs) → Nat →
    Option ((_ : List Ty) × TFlat rs × List ((t : Ty) × Val t) × List (SlabFrame rs))
  | [], _ => none
  | frame :: rest, j =>
    if j < frame.entries.length then
      match listGet? frame.entries j with
      | some ⟨ts, b⟩ => some ⟨ts, b, frame.vs, frame :: rest⟩
      | none => none
    else
      slabLookupLabel rest (j - frame.entries.length)

private def slabEvalArg (vs : List ((t : Ty) × Val t)) {t : Ty} : Arg K t → Option (Val t)
  | .var i => lookupV vs t i
  | .imm c => some c

private def slabEvalArgs (vs : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match slabEvalArg vs a, slabEvalArgs vs as with
    | some v, some vs' => some (v, vs')
    | _, _ => none

private def slabEvalOp (vs : List ((t : Ty) × Val t)) {rs : List Ty}
    (op : Op K rs) : Option (Tup Val rs) :=
  match slabEvalArgs vs op.args with
  | some args => op.code.eval? args
  | none => none

private structure FlatEntry where
  name : Sym
  as : List Ty
  rs : List Ty
  tf : TFlat rs

private def reifyFns (fns : List Fn) : List FlatEntry :=
  fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

private def lookupFlat (tbl : List FlatEntry) (f : Sym) (as bs : List Ty) : Option (TFlat bs) :=
  match tbl.find? (fun e => e.name == f && Ty.listBeq e.as as && Ty.listBeq e.rs bs) with
  | some e =>
    match listTyDecEq e.rs bs with
    | isTrue h => some (h ▸ e.tf)
    | isFalse _ => none
  | none => none

private def interpFlatSlab (tbl : List FlatEntry) (fuel : Nat) {rs : List Ty}
    (ls : List (SlabFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (s : SlabMem) : Option (Tup Val rs × SlabMem) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match slabEvalOp vs op with
      | some r => interpFlatSlab tbl fuel ls (pushTup r vs) k s
      | none => none
    | .load t a k =>
      match slabEvalArg vs a with
      | some a_val =>
        match s.loadVal t a_val with
        | some v => interpFlatSlab tbl fuel ls (⟨t, v⟩ :: vs) k s
        | none => none
      | none => none
    | .store (t := t) v a k =>
      match slabEvalArg vs v, slabEvalArg vs a with
      | some v_val, some a_val =>
        match s.storeMem t a_val v_val with
        | some s' => interpFlatSlab tbl fuel ls vs k s'
        | none => none
      | _, _ => none
    | .call f (as := as) bs args k =>
      match slabEvalArgs vs args with
      | some vargs =>
        match lookupFlat tbl f as bs with
        | some calleeTf =>
          match interpFlatSlab tbl fuel [] (pushTup vargs []) calleeTf s with
          | some (rets, s') => interpFlatSlab tbl fuel ls (pushTup rets vs) k s'
          | none => none
        | none => none
      | none => none
    | .jnz c t e =>
      match slabEvalArg vs c with
      | some true => interpFlatSlab tbl fuel ls vs t s
      | some false => interpFlatSlab tbl fuel ls vs e s
      | none => none
    | .jump (ts := ts) j args =>
      match slabEvalArgs vs args with
      | some vargs =>
        match slabLookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
            interpFlatSlab tbl fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b s
          | isFalse _ => none
        | none => none
      | none => none
    | .ret vs' =>
      match slabEvalArgs vs vs' with
      | some rets => some (rets, s)
      | none => none
    | .exit _ _ => none
    | .hlt => none
    | .group bodies k =>
      interpFlatSlab tbl fuel (SlabFrame.ofTBlocks bodies vs :: ls) vs k s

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

private def slabMkJs (tbl : List FlatEntry) (fuel : Nat) {rs : List Ty} (Q : Post rs)
    {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (SlabFrame rs)) (vs : List ((t : Ty) × Val t)) : Tup Cont sig :=
  match sig, bodies with
  | [], .nil => ()
  | _ :: _, .cons b bs =>
    (fun xs m' => ∀ f ≤ fuel, ∀ s s' res, s.Rel m' →
        interpFlatSlab tbl f frame_ls (pushTup xs vs) b s = some (res, s') →
        ∃ m'', s'.Rel m'' ∧ Q res m'',
     slabMkJs tbl fuel Q bs frame_ls vs)

private inductive SlabEntriesRel (tbl : List FlatEntry) (fuel : Nat) {rs : List Ty} (Q : Post rs)
    (ls_tgt : List (SlabFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : SlabEntriesRel tbl fuel Q ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f ≤ fuel, ∀ xs m' s s' res, J xs m' → s.Rel m' →
        interpFlatSlab tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
        ∃ m'', s'.Rel m'' ∧ Q res m'') →
      SlabEntriesRel tbl fuel Q ls_tgt vs_saved entries seg →
      SlabEntriesRel tbl fuel Q ls_tgt vs_saved (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

private theorem slabEntriesRel_mono {tbl : List FlatEntry} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : SlabEntriesRel tbl fuel' Q ls_tgt vs_saved entries seg) :
    SlabEntriesRel tbl fuel Q ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.le_trans hf hle)) ih

private theorem slabEntriesRel_append {tbl : List FlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : SlabEntriesRel tbl fuel Q ls_tgt vs_saved e1 s1)
    (h2 : SlabEntriesRel tbl fuel Q ls_tgt vs_saved e2 s2) :
    SlabEntriesRel tbl fuel Q ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem slabEntriesRel_ofTBlocks (tbl : List FlatEntry) (fuel : Nat) {rs : List Ty}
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

private theorem slabEntriesRel_length {tbl : List FlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : SlabEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem slabEntriesRel_listGet? {tbl : List FlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (SlabFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : SlabEntriesRel tbl fuel Q ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ h : ts = ts', ∀ f ≤ fuel, ∀ xs m' s s' res, (h ▸ J) xs m' → s.Rel m' →
          interpFlatSlab tbl f ls_tgt (pushTup xs vs_saved) b s = some (res, s') →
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

private inductive SlabFramesRel (tbl : List FlatEntry) (fuel : Nat) {rs : List Ty} (Q : Post rs) :
    List (SlabFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : SlabFramesRel tbl fuel Q [] []
  | cons (frame : SlabFrame rs) (rest : List (SlabFrame rs))
      (seg ls_d' : List ((ts : List Ty) × Cont ts)) :
      SlabEntriesRel tbl fuel Q (frame :: rest) frame.vs frame.entries seg →
      SlabFramesRel tbl fuel Q rest ls_d' →
      SlabFramesRel tbl fuel Q (frame :: rest) (seg ++ ls_d')

private theorem slabFramesRel_mono {tbl : List FlatEntry} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs}
    {ls_i : List (SlabFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : SlabFramesRel tbl fuel' Q ls_i ls_d) :
    SlabFramesRel tbl fuel Q ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hE _ ih =>
    exact .cons frame rest seg ls_d' (slabEntriesRel_mono hle hE) ih

private theorem slabFramesRel_lookup {tbl : List FlatEntry} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_i : List (SlabFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : SlabFramesRel tbl fuel Q ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (j' : Cont ts),
      lookupL ls_d ts j = some j' →
      ∃ b vs_tgt ls_tgt,
        slabLookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
        ∀ f ≤ fuel, ∀ xs m' s s' res, j' xs m' → s.Rel m' →
          interpFlatSlab tbl f ls_tgt (pushTup xs vs_tgt) b s = some (res, s') →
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

private theorem slabClosed_of_mkJs (tbl : List FlatEntry) (fuel : Nat) {rs : List Ty}
    (Γ : Env) (Q : Post rs) (X : XPost) (frame_ls : List (SlabFrame rs))
    (vs : List ((t : Ty) × Val t)) (ls_d' : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (∀ {ts : List Ty} (b : TFlat rs) (xs : Tup Val ts) (m' : Mem 64),
      wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m' →
      ∀ f ≤ fuel, ∀ s s' res, s.Rel m' →
        interpFlatSlab tbl f frame_ls (pushTup xs vs) b s = some (res, s') →
        ∃ m'', s'.Rel m'' ∧ Q res m'') →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d') (slabMkJs tbl fuel Q bodies frame_ls vs)
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, hIH =>
    ⟨fun xs m' hwp f hf s s' res hrel hr => hIH b xs m' hwp f hf s s' res hrel hr,
     slabClosed_of_mkJs tbl fuel Γ Q X frame_ls vs ls_d' bs
       (fun b' xs m' hwp f hf s s' res hrel hr => hIH b' xs m' hwp f hf s s' res hrel hr)⟩

private def TblSound (Γ : Env) (tbl : List FlatEntry) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (tf : TFlat bs),
    lookupFlat tbl f as bs = some tf →
    ∀ xs m P E, Γ f as bs xs m P E →
      wp Γ P E (denote Val Cont tf (pushTup xs []) []) m

private theorem tblSound_of_moduleOk {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    {sub : List Fn} (hsub : ∀ fn ∈ sub, fn ∈ M.fns) :
    TblSound (Env.ofModule M Γ) (reifyFns sub) := by
  intro f as bs tf hl xs m P E hG
  dsimp only [lookupFlat] at hl
  cases hf : (reifyFns sub).find?
      (fun e => e.name == f && Ty.listBeq e.as as && Ty.listBeq e.rs bs) with
  | none => rw [hf] at hl; cases hl
  | some e =>
    rw [hf] at hl
    have hmemE : e ∈ reifyFns sub := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    rcases List.mem_map.mp hmemE with ⟨fn, hfn, rfl⟩
    rcases hpred with ⟨⟨rfl, rfl⟩, rfl⟩
    dsimp only at hl
    cases hdec : listTyDecEq fn.rs fn.rs with
    | isFalse hne => exact absurd rfl hne
    | isTrue heq =>
      rw [hdec] at hl
      cases hl
      have hfnM := hsub fn hfn
      have hMod := hM.ofModule
      have hwf := hMod.wf_mem hfnM
      have hwp := hMod.wp_mem hfnM hG
      exact Func.renorm_spec hwf hwp

private theorem interpFlatSlab_wp_sound {Γ : Env} {tbl : List FlatEntry}
    (htbl : TblSound Γ tbl) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (SlabFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs)
      (s s' : SlabMem) (res : Tup Val rs) (m : Mem 64),
      SlabFramesRel tbl fuel Q ls_i ls_d →
      s.Rel m →
      wp Γ Q X (denote Val Cont tf vs ls_d) m →
      interpFlatSlab tbl fuel ls_i vs tf s = some (res, s') →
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
          have hop : slabEvalOp vs op = some r := by
            dsimp only [slabEvalOp]; rw [slabEvalArgs_of_denoteArgs hargs]; exact hev
          dsimp only [interpFlatSlab] at hrun; rw [hop] at hrun
          exact ih fuel hlt Q X ls_i ls_d (pushTup r vs) k s s' res m hFrel' hSrel hwp_k hrun
      | load t a k =>
        dsimp only [denote] at hwp
        cases ha : denoteArg vs a with
        | none => rw [ha] at hwp; exact hwp.elim
        | some da =>
          rw [ha] at hwp; dsimp only [wp] at hwp
          rcases hwp with ⟨v, hload, hwp_k⟩
          dsimp only [interpFlatSlab] at hrun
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
            dsimp only [interpFlatSlab] at hrun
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
          dsimp only [interpFlatSlab] at hrun
          rw [slabEvalArgs_of_denoteArgs ha] at hrun
          dsimp only at hrun
          cases hl : lookupFlat tbl f _ bs with
          | none => rw [hl] at hrun; cases hrun
          | some calleeTf =>
            rw [hl] at hrun
            dsimp only at hrun
            cases hc : interpFlatSlab tbl fuel [] (pushTup (vals dargs) []) calleeTf s with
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
      | jnz c t e =>
        dsimp only [denote] at hwp
        cases hc : denoteArg vs c with
        | none => rw [hc] at hwp; exact hwp.elim
        | some dc =>
          rw [hc] at hwp; dsimp only [wp] at hwp
          dsimp only [interpFlatSlab] at hrun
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
            dsimp only [interpFlatSlab] at hrun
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
          dsimp only [interpFlatSlab] at hrun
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
        dsimp only [interpFlatSlab] at hrun
        exact ih fuel hlt Q X (frame :: ls_i) (pushTup Js ls_d) vs k s s' res m hrel' hSrel
          (hwp Js hclosed) hrun

/-! ## 5. Kernel-Verified `NV-1` Accepting (`ret = 20`) & CEX (`ret = 10`) Theorems -/

private def cecFlatTbl : List FlatEntry :=
  reifyFns cecCoreModule.fns

private def nvAcceptSlab : SlabMem :=
  { base := nvWorkPtr
  , len := 668
  , tree := BTree.setBytesAux 10 (BTree.zero 10) 640 nvProbBs }

private def nvCexSlab : SlabMem :=
  { base := nvWorkPtr
  , len := 692
  , tree := BTree.setBytesAux 10
      (BTree.setBytesAux 10 (BTree.zero 10) 640 nvBadProbBs) 668 nvCexHintsBs }

private theorem nvAcceptSlab_rel : nvAcceptSlab.Rel nvMem := by
  refine ⟨by decide, BTree.setBytesAux_wf (BTree.zero_wf 10) _ _, fun p => ?_⟩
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
          some (BTree.get 10 (BTree.setBytesAux 10 (BTree.zero 10) 640 nvProbBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 668
  · simp only [hlt, ↓reduceIte]
    rw [nvSlabBytes]
    by_cases hw : idx < 640
    · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
      simp only [hw, ↓reduceIte]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 10) (by rw [hl_p]; decide) (by omega)
        (Or.inl hw), BTree.get_zero]
    · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 10) (off := 640) (k := idx - 640)
        (bs := nvProbBs) (by rw [hl_p]; decide) (by omega)
      rw [show 640 + (idx - 640) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem nvCexSlab_rel : nvCexSlab.Rel nvCexMem := by
  refine ⟨by decide,
    BTree.setBytesAux_wf (BTree.setBytesAux_wf (BTree.zero_wf 10) _ _) _ _, fun p => ?_⟩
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
          some (BTree.get 10
            (BTree.setBytesAux 10
              (BTree.setBytesAux 10 (BTree.zero 10) 640 nvBadProbBs) 668 nvCexHintsBs) idx)
        else none from h _
  intro idx
  have hwf1 := BTree.setBytesAux_wf (BTree.zero_wf 10) 640 nvBadProbBs
  by_cases hlt : idx < 692
  · simp only [hlt, ↓reduceIte]
    rw [nvCexSlabBytes]
    by_cases hwp : idx < 668
    · rw [List.getElem?_append_left (by omega)]
      rw [BTree.get_setBytesAux_out hwf1 (by rw [hl_h]; decide) (by omega) (Or.inl hwp)]
      by_cases hw : idx < 640
      · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
        simp only [hw, ↓reduceIte]
        rw [BTree.get_setBytesAux_out (BTree.zero_wf 10) (by rw [hl_p]; decide) (by omega)
          (Or.inl hw), BTree.get_zero]
      · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
        have hB := BTree.get_setBytesAux_in (BTree.zero_wf 10) (off := 640) (k := idx - 640)
          (bs := nvBadProbBs) (by rw [hl_p]; decide) (by omega)
        rw [show 640 + (idx - 640) = idx by omega] at hB
        rw [hB]
    · rw [List.getElem?_append_right (by omega), hl_wp, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in hwf1 (off := 668) (k := idx - 668)
        (bs := nvCexHintsBs) (by rw [hl_h]; decide) (by omega)
      rw [show 668 + (idx - 668) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private def runSlabAccept : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
  match interpFlatSlab cecFlatTbl 400 [] (pushTup args [])
      (reifyFunc Src.Driver.cec_check_bytes_body) nvAcceptSlab with
  | some ((r, ()), _) => some r
  | none => none

private def runSlabCex : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
  match interpFlatSlab cecFlatTbl 400 [] (pushTup args [])
      (reifyFunc Src.Driver.cec_check_bytes_body) nvCexSlab with
  | some ((r, ()), _) => some r
  | none => none

private theorem runSlabAccept_eq : runSlabAccept = some cecAccept64 := by
  t_kernel_rfl

private theorem runSlabCex_eq : runSlabCex = some cecSat64 := by
  t_kernel_rfl

private theorem cecFlatTbl_sound_linked :
    TblSound (Env.ofModule cecLinkedMod cecLinkedEnv) cecFlatTbl :=
  tblSound_of_moduleOk cecLinked_uninl_moduleOk (fun _ hfn => List.mem_append_right _ hfn)

/-- `NV-1` (accept, `ret = 20#64`): any postcondition `Q` valid for `cec_check_bytes` in the
closed `517`-function `cecLinkedMod` on `nvMem` MUST hold at `(20#64, m')` (kernel-reduced via
`t_kernel_rfl`, `<= std3`). Rules out vacuous `0`/`10`/UB returns. -/
public theorem cec_check_bytes_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        Src.Driver.cec_check_bytes_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()) nvMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' := by
  intro Q hwp
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
  have hrun := runSlabAccept_eq
  dsimp only [runSlabAccept] at hrun
  cases hs : interpFlatSlab cecFlatTbl 400 [] (pushTup args [])
      (reifyFunc Src.Driver.cec_check_bytes_body) nvAcceptSlab with
  | none => rw [hs] at hrun; cases hrun
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hrun
    dsimp only at hrun
    cases hrun
    have hren := Func.renorm_spec Src.Driver.cec_check_bytes_wf hwp
    obtain ⟨m', _, hQ⟩ := interpFlatSlab_wp_sound cecFlatTbl_sound_linked 400 Q
      (fun _ _ _ _ => False) [] [] (pushTup args [])
      (reifyFunc Src.Driver.cec_check_bytes_body) nvAcceptSlab s' (cecAccept64, ()) nvMem
      .nil nvAcceptSlab_rel hren hs
    exact ⟨m', hQ⟩

/-- `NV-1` (counterexample, `ret = 10#64`): any postcondition `Q` valid for `cec_check_bytes` in
the closed `517`-function `cecLinkedMod` on `nvCexMem` (`nvBadProbBs` + `nvCexHintsBs`) MUST hold
at `(10#64, m')` (kernel-reduced via `t_kernel_rfl`, `<= std3`). -/
public theorem cec_check_bytes_cex_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        Src.Driver.cec_check_bytes_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ()) nvCexMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecSat64, ()) m' := by
  intro Q hwp
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
  have hrun := runSlabCex_eq
  dsimp only [runSlabCex] at hrun
  cases hs : interpFlatSlab cecFlatTbl 400 [] (pushTup args [])
      (reifyFunc Src.Driver.cec_check_bytes_body) nvCexSlab with
  | none => rw [hs] at hrun; cases hrun
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hrun
    dsimp only at hrun
    cases hrun
    have hren := Func.renorm_spec Src.Driver.cec_check_bytes_wf hwp
    obtain ⟨m', _, hQ⟩ := interpFlatSlab_wp_sound cecFlatTbl_sound_linked 400 Q
      (fun _ _ _ _ => False) [] [] (pushTup args [])
      (reifyFunc Src.Driver.cec_check_bytes_body) nvCexSlab s' (cecSat64, ()) nvCexMem
      .nil nvCexSlab_rel hren hs
    exact ⟨m', hQ⟩

end LeanQbe.T.Examples.Cec.Proofs.FullNv

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.AigTemplates
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Aig` (`Spec.Aig`)

Defines all `11` per-function `Aig` contracts together with `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching `Src.Aig.fns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.Aig

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

/-- Canonical spec for `bv_hash_pair(lhs, rhs)` (untrusted HT needs zero hash semantics). -/
@[expose] def bvHashPairSpec : Spec [i32, i32] [i32] :=
  fun _xs m Q _X => ∀ r : BitVec 32, Q (r, ⟨⟩) m

theorem bvHashPairSpec_xfree : bvHashPairSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for `bv_aig_init(h, aig_ptr, aig_cap, ht_ptr, ht_mask, num_atoms)`. -/
@[expose] def bvAigInitSpec : Spec [i64, i64, i32, i64, i32, i32] [] :=
  fun ⟨h, aigPtr, aigCap, htPtr, htMask, numAtoms, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (htSlots : List (BitVec 32)) (R : Mem 64 → Prop),
      htSlots.length = htMask.toNat + 1 ∧
      htSlots.length ≤ 2 ^ 30 ∧
      numAtoms.toNat + 1 < 2 ^ 32 ∧
      (bvHdrMem h hdr ⋆ array (t := i32) htPtr htSlots ⋆ R) m ∧
      ∀ m' : Mem 64,
        (bvHdrMem h { hdr with
            aig_ptr := aigPtr, aig_cap := aigCap, ht_ptr := htPtr,
            ht_mask := htMask, num_atoms := numAtoms,
            aig_len := numAtoms + 1#32, oom := 0#32 } ⋆
          array (t := i32) htPtr (List.replicate (htMask.toNat + 1) 0#32) ⋆ R) m' →
        Q ⟨⟩ m'

theorem bvAigInitSpec_xfree : bvAigInitSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for `bv_mk_and(h, lhs, rhs)`. -/
abbrev bvMkAndSpec : Spec [i64, i32, i32] [i32] := bvAigBinSpec (· && ·) 1

theorem bvMkAndSpec_xfree : bvMkAndSpec.XFree := bvAigBinSpec_xfree

/-- Canonical spec for `bv_aig_not(l)`. -/
@[expose] def bvAigNotSpec : Spec [i32] [i32] :=
  fun ⟨l, ⟨⟩⟩ m Q _X => Q (l ^^^ 1#32, ⟨⟩) m

theorem bvAigNotSpec_xfree : bvAigNotSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for `bv_aig_or(h, a, b)`. -/
abbrev bvAigOrSpec : Spec [i64, i32, i32] [i32] := bvAigBinSpec (· || ·) 1

theorem bvAigOrSpec_xfree : bvAigOrSpec.XFree := bvAigBinSpec_xfree

/-- Canonical spec for `bv_aig_xor(h, a, b)`. -/
abbrev bvAigXorSpec : Spec [i64, i32, i32] [i32] := bvAigBinSpec (· ^^ ·) 3

theorem bvAigXorSpec_xfree : bvAigXorSpec.XFree := bvAigBinSpec_xfree

/-- Canonical spec for `bv_aig_beq(h, a, b)`. -/
abbrev bvAigBeqSpec : Spec [i64, i32, i32] [i32] := bvAigBinSpec (· == ·) 3

theorem bvAigBeqSpec_xfree : bvAigBeqSpec.XFree := bvAigBinSpec_xfree

/-- Canonical spec for `bv_aig_ite(h, c, t, f)`. -/
@[expose] def bvAigIteSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, c, t, f, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (g : Aig) (aigWords : List (BitVec 64))
      (htSlots : List (BitVec 32)) (R : Mem 64 → Prop),
      AigInv hdr g aigWords htSlots ∧
      (hdr.oom = 0#32 →
        (c >>> 1).toNat < hdr.aig_len.toNat ∧
        (t >>> 1).toNat < hdr.aig_len.toNat ∧
        (f >>> 1).toNat < hdr.aig_len.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
        (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 3 →
        AigInv hdr' g' aigWords' htSlots' →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 3 ≤ hdr.aig_cap.toNat →
          g.nodes.size + 3 ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
          ∀ ρ : Nat → Bool,
            g'.evalLit ρ (UInt32.ofBitVec ret) =
              cond (g.evalLit ρ (UInt32.ofBitVec c))
                (g.evalLit ρ (UInt32.ofBitVec t))
                (g.evalLit ρ (UInt32.ofBitVec f))) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

theorem bvAigIteSpec_xfree : bvAigIteSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for `bv_lits_mark(h)`. -/
@[expose] def bvLitsMarkSpec : Spec [i64] [i32] :=
  fun ⟨h, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (R : Mem 64 → Prop),
      (bvHdrMem h hdr ⋆ R) m ∧ Q (hdr.lits_len, ⟨⟩) m

theorem bvLitsMarkSpec_xfree : bvLitsMarkSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for `bv_lits_release(h, mark)`. -/
@[expose] def bvLitsReleaseSpec : Spec [i64, i32] [] :=
  fun ⟨h, mark, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (R : Mem 64 → Prop),
      (bvHdrMem h hdr ⋆ R) m ∧
      let len' := if mark.toNat ≤ hdr.lits_len.toNat then mark else hdr.lits_len
      ∀ m' : Mem 64, (bvHdrMem h { hdr with lits_len := len' } ⋆ R) m' → Q ⟨⟩ m'

theorem bvLitsReleaseSpec_xfree : bvLitsReleaseSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for `bv_lits_alloc(h, count)`. -/
@[expose] def bvLitsAllocSpec : Spec [i64, i32] [i32] :=
  fun ⟨h, count, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (R : Mem 64 → Prop),
      (bvHdrMem h hdr ⋆ R) m ∧
      if hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
          count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat then
        ∀ m' : Mem 64,
          (bvHdrMem h { hdr with lits_len := hdr.lits_len + count } ⋆ R) m' →
          Q (hdr.lits_len, ⟨⟩) m'
      else
        let oom' := if hdr.oom ≠ 0#32 then hdr.oom else 1#32
        ∀ m' : Mem 64,
          (bvHdrMem h { hdr with oom := oom' } ⋆ R) m' →
          Q (0xFFFFFFFF#32, ⟨⟩) m'

theorem bvLitsAllocSpec_xfree : bvLitsAllocSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical `11`-row `SpecEntry` table matching `Src.Aig.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_hash_pair", [i32, i32], [i32], bvHashPairSpec, true⟩
  , ⟨"bv_aig_init", [i64, i64, i32, i64, i32, i32], [], bvAigInitSpec, true⟩
  , ⟨"bv_mk_and", [i64, i32, i32], [i32], bvMkAndSpec, true⟩
  , ⟨"bv_aig_not", [i32], [i32], bvAigNotSpec, true⟩
  , ⟨"bv_aig_or", [i64, i32, i32], [i32], bvAigOrSpec, true⟩
  , ⟨"bv_aig_xor", [i64, i32, i32], [i32], bvAigXorSpec, true⟩
  , ⟨"bv_aig_beq", [i64, i32, i32], [i32], bvAigBeqSpec, true⟩
  , ⟨"bv_aig_ite", [i64, i32, i32, i32], [i32], bvAigIteSpec, true⟩
  , ⟨"bv_lits_mark", [i64], [i32], bvLitsMarkSpec, true⟩
  , ⟨"bv_lits_release", [i64, i32], [], bvLitsReleaseSpec, true⟩
  , ⟨"bv_lits_alloc", [i64, i32], [i32], bvLitsAllocSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvHashPairSpec_xfree
  · exact bvAigInitSpec_xfree
  · exact bvMkAndSpec_xfree
  · exact bvAigNotSpec_xfree
  · exact bvAigOrSpec_xfree
  · exact bvAigXorSpec_xfree
  · exact bvAigBeqSpec_xfree
  · exact bvAigIteSpec_xfree
  · exact bvLitsMarkSpec_xfree
  · exact bvLitsReleaseSpec_xfree
  · exact bvLitsAllocSpec_xfree

theorem mem_bv_hash_pair : ⟨"bv_hash_pair", [i32, i32], [i32], bvHashPairSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_hash_pair {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_hash_pair" bvHashPairSpec :=
  Env.Sat.has h mem_bv_hash_pair bvHashPairSpec_xfree

theorem mem_bv_aig_init :
    ⟨"bv_aig_init", [i64, i64, i32, i64, i32, i32], [], bvAigInitSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_aig_init {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_aig_init" bvAigInitSpec :=
  Env.Sat.has h mem_bv_aig_init bvAigInitSpec_xfree

theorem mem_bv_mk_and : ⟨"bv_mk_and", [i64, i32, i32], [i32], bvMkAndSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_mk_and {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_mk_and" bvMkAndSpec :=
  Env.Sat.has h mem_bv_mk_and bvMkAndSpec_xfree

theorem mem_bv_aig_not : ⟨"bv_aig_not", [i32], [i32], bvAigNotSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_aig_not {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_aig_not" bvAigNotSpec :=
  Env.Sat.has h mem_bv_aig_not bvAigNotSpec_xfree

theorem mem_bv_aig_or : ⟨"bv_aig_or", [i64, i32, i32], [i32], bvAigOrSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_bv_aig_or {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_aig_or" bvAigOrSpec :=
  Env.Sat.has h mem_bv_aig_or bvAigOrSpec_xfree

theorem mem_bv_aig_xor : ⟨"bv_aig_xor", [i64, i32, i32], [i32], bvAigXorSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_bv_aig_xor {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_aig_xor" bvAigXorSpec :=
  Env.Sat.has h mem_bv_aig_xor bvAigXorSpec_xfree

theorem mem_bv_aig_beq : ⟨"bv_aig_beq", [i64, i32, i32], [i32], bvAigBeqSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem has_bv_aig_beq {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_aig_beq" bvAigBeqSpec :=
  Env.Sat.has h mem_bv_aig_beq bvAigBeqSpec_xfree

theorem mem_bv_aig_ite : ⟨"bv_aig_ite", [i64, i32, i32, i32], [i32], bvAigIteSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem has_bv_aig_ite {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_aig_ite" bvAigIteSpec :=
  Env.Sat.has h mem_bv_aig_ite bvAigIteSpec_xfree

theorem mem_bv_lits_mark : ⟨"bv_lits_mark", [i64], [i32], bvLitsMarkSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_lits_mark {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_lits_mark" bvLitsMarkSpec :=
  Env.Sat.has h mem_bv_lits_mark bvLitsMarkSpec_xfree

theorem mem_bv_lits_release :
    ⟨"bv_lits_release", [i64, i32], [], bvLitsReleaseSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_lits_release {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_lits_release" bvLitsReleaseSpec :=
  Env.Sat.has h mem_bv_lits_release bvLitsReleaseSpec_xfree

theorem mem_bv_lits_alloc : ⟨"bv_lits_alloc", [i64, i32], [i32], bvLitsAllocSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_lits_alloc {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_lits_alloc" bvLitsAllocSpec :=
  Env.Sat.has h mem_bv_lits_alloc bvLitsAllocSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.Aig
end

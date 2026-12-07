/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude

/-!
# Shared AIG Bitvector & Step Helpers (`Proofs.Aig.Basic`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T Std.ExtHashMap
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Ref

public theorem u32_ofBv_xor1 (l : BitVec 32) :
    UInt32.ofBitVec (l ^^^ 1#32) = UInt32.ofBitVec l ^^^ 1 :=
  UInt32.toBitVec_inj.mp rfl

public theorem evalLit_ofBv_xor1 (g : Aig) (ρ : Nat → Bool) (l : BitVec 32) :
    g.evalLit ρ (UInt32.ofBitVec (l ^^^ 1#32)) = !(g.evalLit ρ (UInt32.ofBitVec l)) := by
  rw [u32_ofBv_xor1, Aig.evalLit_xor_one]

public theorem bv32_xor1_shr1_toNat (l : BitVec 32) :
    ((l ^^^ 1#32) >>> 1).toNat = (l >>> 1).toNat :=
  congrArg BitVec.toNat (by c0_bv_bit_grind : (l ^^^ 1#32) >>> 1 = l >>> 1)

public theorem u32_ofBv_shr1_toNat (l : BitVec 32) :
    ((UInt32.ofBitVec l) >>> 1).toNat = (l >>> 1).toNat := rfl

public theorem bv_mk_and_step {Γ : Env} (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {h : Val i64} (lhs rhs : Val i32)
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hinv : AigInv hdr g aw ht)
    (hbd : hdr.oom = 0#32 → (lhs >>> 1).toNat < hdr.aig_len.toNat ∧
      (rhs >>> 1).toNat < hdr.aig_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆ R) m)
    (hk : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aw' : List (BitVec 64)) (ht' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' →
      g'.nodes.size ≤ g.nodes.size + 1 → AigInv hdr' g' aw' ht' →
      (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ,
        g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆ array (t := i32) hdr'.ht_ptr ht' ⋆ R) m' →
      wp Γ Q X (k (ret, ())) m') :
    wp Γ Q X (.call "bv_mk_and" (as := [i64, i32, i32]) (bs := [i32])
      (Arg.var h, Arg.var lhs, Arg.var rhs, ()) k) m :=
  wp_call_of_spec _ _ (hMkAnd _ _ _ _ ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hk⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.Aig

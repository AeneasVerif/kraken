/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit

/-!
# Shared AIG Bitvector, Evaluation, & Step Helpers (`Proofs.Aig.Basic`)

Pure BitVec/`Aig.evalLit` lemmas and `bv_mk_and_step` composition helper shared across
`Proofs/Aig/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open Std.ExtHashMap
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Ref

public theorem u32_ofBv_xor1 (l : BitVec 32) :
    UInt32.ofBitVec (l ^^^ 1#32) = UInt32.ofBitVec l ^^^ 1 := by
  apply UInt32.toBitVec_inj.mp
  rfl

public theorem evalLit_ofBv_xor1 (g : Aig) (ρ : Nat → Bool) (l : BitVec 32) :
    g.evalLit ρ (UInt32.ofBitVec (l ^^^ 1#32)) = !(g.evalLit ρ (UInt32.ofBitVec l)) := by
  rw [u32_ofBv_xor1, Aig.evalLit_xor_one]

public theorem bv32_xor1_shr1_toNat (l : BitVec 32) :
    ((l ^^^ 1#32) >>> 1).toNat = (l >>> 1).toNat :=
  bv_c0_toNat_xor_one_ushiftRight_32 l

public theorem u32_ofBv_shr1_toNat (l : BitVec 32) :
    ((UInt32.ofBitVec l) >>> 1).toNat = (l >>> 1).toNat := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    bv_c0_toNat_ushiftRight_nat, Nat.pow_one]
  rfl

public theorem aig_ite_t {P : Prop} [Decidable P] {α : Type _} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

public theorem aig_ite_f {P : Prop} [Decidable P] {α : Type _} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

public theorem bv_mk_and_step {Γ : Env}
    (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : Val i64} (lhs rhs : Val i32) {hdr : BVHdrState} {g : Aig}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hinv : AigInv hdr g aigWords htSlots)
    (hbd : hdr.oom = 0#32 →
      (lhs >>> 1).toNat < hdr.aig_len.toNat ∧ (rhs >>> 1).toNat < hdr.aig_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ R) m)
    (hk : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' →
      g ≤ g' →
      g'.nodes.size ≤ g.nodes.size + 1 →
      AigInv hdr' g' aigWords' htSlots' →
      (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 →
        (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ : Nat → Bool,
          g'.evalLit ρ (UInt32.ofBitVec ret) =
            (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
      wp Γ Q X (k (ret, ())) m') :
    wp Γ Q X (.call "bv_mk_and" (as := [i64, i32, i32]) (bs := [i32])
      (Arg.var (t := i64) h, Arg.var (t := i32) lhs, Arg.var (t := i32) rhs, ()) k) m := by
  c0_call hMkAnd
  exact ⟨hdr, g, aigWords, htSlots, R, hinv, hbd, hm,
    fun ret hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 heval hm' =>
      hk ret hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 heval hm'⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Aig

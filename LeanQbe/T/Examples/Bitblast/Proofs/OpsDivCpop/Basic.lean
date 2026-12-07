/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.AigTemplates
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Rules

/-!
# Shared AIG, Slice, Memory, & Step Helpers (`Proofs.OpsDivCpop.Basic`)

Pure BitVec/`Aig.evalLit`/`SliceLitsWf`/`sliceVal` lemmas and `BVHdrState`/`litsPool` step
helpers shared across `Proofs/OpsDivCpop/*.lean` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

attribute [local framecalc] LeanQbe.T.Examples.Bitblast.Proofs.Lib.bvHdrMem_eq_bytes

/-! ## Pure AIG Literal & `sliceVal` / `SliceLitsWf` Helpers -/

public theorem lit_toNat_lt_of_shift {v : BitVec 32} {n : Nat} (h : (v >>> 1).toNat < n) :
    (UInt32.ofBitVec v).toNat < 2 * n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  simp only [UInt32.toNat] at h ⊢
  omega

public theorem aigLit_xor_one_shift (l : BitVec 32) : (l ^^^ 1#32) >>> 1 = l >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (1#32 : BitVec 32).getLsbD (1 + i) = false := by
    have hpow : 1 < 2 ^ (1 + i) :=
      Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) 2)
    have htb : Nat.testBit 1 (1 + i) = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]
    rw [BitVec.getLsbD_ofNat]; simp [htb]
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, h1]
  simp

public theorem evalLit_zero (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofBitVec 0#32) = false := by
  simp [Aig.evalLit, Aig.evalNode_zero]

public theorem evalLit_one (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofBitVec 1#32) = true := by
  simp only [Aig.evalLit]
  have hsh : (UInt32.ofBitVec 1#32 >>> 1).toNat = 0 := rfl
  have hand : ((UInt32.ofBitVec 1#32 &&& 1) != 0) = true := rfl
  rw [hsh, hand, Aig.evalNode_zero]
  rfl

public theorem evalLit_xor_one (g : Aig) (ρ : Nat → Bool) (l : BitVec 32) :
    g.evalLit ρ (UInt32.ofBitVec (l ^^^ 1#32)) = !(g.evalLit ρ (UInt32.ofBitVec l)) := by
  have hsh : (UInt32.ofBitVec (l ^^^ 1#32) >>> 1).toNat = (UInt32.ofBitVec l >>> 1).toNat := by
    change ((l ^^^ 1#32) >>> 1).toNat = (l >>> 1).toNat
    rw [aigLit_xor_one_shift]
  have hbit : ((UInt32.ofBitVec (l ^^^ 1#32) &&& 1) != 0) =
      !((UInt32.ofBitVec l &&& 1) != 0) := by
    cases h0 : l.getLsbD 0
    · have hl : l &&& 1#32 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with | zero => simpa using h0 | succ k => simp
      have hr : (l ^^^ 1#32) &&& 1#32 = 1#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with | zero => simpa using h0 | succ k => simp
      have hl' : UInt32.ofBitVec l &&& 1 = UInt32.ofBitVec 0#32 := congrArg UInt32.ofBitVec hl
      have hr' : UInt32.ofBitVec (l ^^^ 1#32) &&& 1 = UInt32.ofBitVec 1#32 :=
        congrArg UInt32.ofBitVec hr
      rw [hl', hr']; decide
    · have hl : l &&& 1#32 = 1#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with | zero => simpa using h0 | succ k => simp
      have hr : (l ^^^ 1#32) &&& 1#32 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with | zero => simpa using h0 | succ k => simp
      have hl' : UInt32.ofBitVec l &&& 1 = UInt32.ofBitVec 1#32 := congrArg UInt32.ofBitVec hl
      have hr' : UInt32.ofBitVec (l ^^^ 1#32) &&& 1 = UInt32.ofBitVec 0#32 :=
        congrArg UInt32.ofBitVec hr
      rw [hl', hr']; decide
  simp only [Aig.evalLit, hsh, hbit]
  cases g.evalNode ρ (UInt32.ofBitVec l >>> 1).toNat <;>
    cases ((UInt32.ofBitVec l &&& 1) != 0) <;> rfl

public theorem evalLit_extend_of_inv {hdr : BVHdrState} {g g' : Aig}
    {aw : List (BitVec 64)} {ht : List (BitVec 32)} {v : BitVec 32} {ρ : Nat → Bool}
    (hinv : AigInv hdr g aw ht) (hle : g ≤ g') (hlt : (v >>> 1).toNat < hdr.aig_len.toNat) :
    g'.evalLit ρ (UInt32.ofBitVec v) = g.evalLit ρ (UInt32.ofBitVec v) := by
  have h1 : (v >>> 1).toNat < g.A + 1 + g.nodes.size := by
    rw [← hinv.aig_len_eq]; exact hlt
  exact Aig.evalLit_extend hle (lit_toNat_lt_of_shift h1)

public theorem aig_len_pos_of_inv {hdr : BVHdrState} {g : Aig}
    {aw : List (BitVec 64)} {ht : List (BitVec 32)}
    (hinv : AigInv hdr g aw ht) : 0 < hdr.aig_len.toNat := by
  rw [hinv.aig_len_eq]; omega

public theorem aigLen_le_of_inv_le {hdr hdr' : BVHdrState} {g g' : Aig}
    {aw aw' : List (BitVec 64)} {ht ht' : List (BitVec 32)}
    (hinv : AigInv hdr g aw ht) (hinv' : AigInv hdr' g' aw' ht') (hle : g ≤ g') :
    hdr.aig_len.toNat ≤ hdr'.aig_len.toNat := by
  rw [hinv.aig_len_eq, hinv'.aig_len_eq]
  have hA : g.A = g'.A := hle.1
  have hnd : g.nodes.size ≤ g'.nodes.size := hle.2.1
  omega

public theorem sliceVal_extend {hdr : BVHdrState} {g g' : Aig}
    {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {off w : Nat} {ρ : Nat → Bool}
    (hinv : AigInv hdr g aw ht) (hle : g ≤ g') (hwf : SliceLitsWf hdr lp off w) :
    sliceVal g' ρ lp off w = sliceVal g ρ lp off w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [sliceVal_getLsbD hj, sliceVal_getLsbD hj]
  exact evalLit_extend_of_inv hinv hle (hwf.2 j hj)

public theorem sliceVal_zero_of_all {g : Aig} {ρ : Nat → Bool}
    {lp : List (BitVec 32)} {off w : Nat}
    (hz : ∀ j, j < w → lp.getD (off + j) 0#32 = 0#32) :
    sliceVal g ρ lp off w = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [sliceVal_getLsbD hj, hz j hj, evalLit_zero, BitVec.getLsbD_zero]

public theorem sliceLitsWf_zero_of_all {hdr : BVHdrState} {lp : List (BitVec 32)} {off w : Nat}
    (hpos : 0 < hdr.aig_len.toNat) (hb : off + w ≤ hdr.lits_len.toNat)
    (hz : ∀ j, j < w → lp.getD (off + j) 0#32 = 0#32) :
    SliceLitsWf hdr lp off w := by
  refine ⟨hb, fun j hj => ?_⟩
  rw [hz j hj]
  simpa using hpos

public theorem sliceLitsWf_of_agree {hdr : BVHdrState} {lp lp' : List (BitVec 32)}
    {off w : Nat}
    (hagree : ∀ p, off ≤ p → p < off + w → lp'.getD p 0#32 = lp.getD p 0#32)
    (hwf : SliceLitsWf hdr lp off w) :
    SliceLitsWf hdr lp' off w := by
  refine ⟨hwf.1, fun j hj => ?_⟩
  rw [hagree (off + j) (by omega) (by omega)]
  exact hwf.2 j hj

public theorem sliceLitsWf_of_inv_le {hdr hdr' : BVHdrState} {g g' : Aig}
    {aw aw' : List (BitVec 64)} {ht ht' lp lp' : List (BitVec 32)} {off w : Nat}
    (hinv : AigInv hdr g aw ht) (hinv' : AigInv hdr' g' aw' ht')
    (hle : g ≤ g') (hlen : hdr.lits_len.toNat ≤ hdr'.lits_len.toNat)
    (hwf : SliceLitsWf hdr lp off w)
    (hagree : ∀ p, off ≤ p → p < off + w → lp'.getD p 0#32 = lp.getD p 0#32) :
    SliceLitsWf hdr' lp' off w :=
  sliceLitsWf_mono hwf (aigLen_le_of_inv_le hinv hinv' hle) hlen hagree

public theorem getD_set_eq {α : Type _} (xs : List α) (i j : Nat) (v d : α)
    (hi : i < xs.length) :
    (xs.set i v).getD j d = if j = i then v else xs.getD j d := by
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega),
      Option.getD_some]
  · simp only [hji, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]

public theorem getD_set_ne {α : Type _} (xs : List α) (i j : Nat) (v d : α)
    (hji : j ≠ i) :
    (xs.set i v).getD j d = xs.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]

public theorem blastFrame_with_lits_len (hdr : BVHdrState) (len : BitVec 32) :
    hdr.DcBlastFrame { hdr with lits_len := len } :=
  Modifies.set_lits_len _ hdr len

public theorem aigInv_with_lits_len_oom {hdr : BVHdrState} {g : Aig}
    {aw : List (BitVec 64)} {ht : List (BitVec 32)}
    (hinv : AigInv hdr g aw ht) (llen o : BitVec 32) :
    AigInv { hdr with lits_len := llen, oom := o } g aw ht :=
  ⟨hinv.wf, hinv.num_atoms_eq, hinv.aig_len_eq, hinv.aig_len_le_cap,
   hinv.aig_cap_eq, hinv.aig_cap_lt, hinv.gates_bound, hinv.words_match,
   hinv.ht_len, hinv.ht_mask_lt, hinv.ht_pos, hinv.ht_bound⟩

public theorem aigInv_of_dcBlastFrame {hdr hdr' : BVHdrState} {g : Aig}
    {aw : List (BitVec 64)} {ht : List (BitVec 32)}
    (hinv : AigInv hdr g aw ht) (hf : hdr.DcBlastFrame hdr') (hlen : hdr'.aig_len = hdr.aig_len) :
    AigInv hdr' g aw ht :=
  hinv.of_modifies hf hlen

/-! ## Shared C0 `BVHdr` / `litsPool` / AIG Binary Step Helpers -/

public theorem aigBinOom_wp {rs : List Ty} (Γ : Env) {fn : String}
    {op : Bool → Bool → Bool} {maxNew : Nat} (hΓ : Γ.Has fn (bvAigBinSpec op maxNew))
    {h : Val i64} {lhs rhs : Val i32}
    {cont : Tup Val [i32] → Expr Val Cont rs} {failExpr : Expr Val Cont rs}
    {Q : Post rs} {X : XPost}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots)
    (ho : hdr.oom = 0#32)
    (hlhs : (lhs >>> 1).toNat < hdr.aig_len.toNat)
    (hrhs : (rhs >>> 1).toNat < hdr.aig_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m)
    (hfail : ∀ hdr' g' aw' ht' m',
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + maxNew →
      AigInv hdr' g' aw' ht' → hdr'.oom ≠ 0#32 →
      (g.A + 1 + g.nodes.size + maxNew ≤ hdr.aig_cap.toNat →
        g.nodes.size + maxNew ≤ bvMaxGates → False) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr litsPool ⋆ R) m' →
      wp Γ Q X failExpr m')
    (hsucc : ∀ (ret : BitVec 32) hdr' g' aw' ht' m',
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + maxNew →
      AigInv hdr' g' aw' ht' → hdr'.oom = 0#32 →
      (ret >>> 1).toNat < hdr'.aig_len.toNat →
      (∀ ρ, g'.evalLit ρ (UInt32.ofBitVec ret) =
        op (g.evalLit ρ (UInt32.ofBitVec lhs)) (g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr litsPool ⋆ R) m' →
      wp Γ Q X (cont (ret, ⟨⟩)) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) fn (Arg.var h, Arg.var lhs, Arg.var rhs, ())
        fun (p : Tup Val [i32]) =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm 120#64)) fun p1 =>
        Expr.load i32 (Arg.var p1.fst) fun ld =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
          (Arg.var ld) (Arg.imm 0#32)) fun p2 =>
        Expr.jnz (Arg.var p2.fst) failExpr (cont p)) m := by
  c0_hcall hΓ
  refine ⟨hdr, g, aigWords, htSlots, array (t := i32) hdr.lits_ptr litsPool ⋆ R,
    hinv, fun _ => ⟨hlhs, hrhs⟩, opMem_to_aig hm, ?_⟩
  intro ret hdr' g' aw' ht' m' hf' hg' hsz' hinv' _ hoom' hres' hm'
  rw [← hf'.lits_ptr] at hm'
  have hm'' := opMem_of_aig hm'
  clear hm'
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hne : hdr'.oom ≠ 0#32 := hc
        clear hc
        exact hfail hdr' g' aw' ht' m' hf' hg' hsz' hinv' hne
          (fun ha hb => hne (hoom' ho ha hb)) hm''
    · ftactic =>
        have ho' : hdr'.oom = 0#32 := hc
        clear hc
        rcases hres' ho' with ⟨hwf, heval⟩
        exact hsucc ret hdr' g' aw' ht' m' hf' hg' hsz' hinv' ho' hwf heval hm''

public theorem wp_load_hdr_oom {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : Val i64} {hdr : BVHdrState}
    {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hk : wp Γ Q X (k hdr.oom) m) :
    wp Γ Q X
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm (t := i64) 120#64)) fun p_addr =>
        Expr.load i32 (Arg.var p_addr.fst) k) m := by
  sym =>
    fsteps_nogrp
    ftactic => exact hk

public theorem wp_store_hdr_oom {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : Val i64} {hdr : BVHdrState}
    {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hk : ∀ m', (bvHdrMem h { hdr with oom := 1#32 } ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm (t := i64) 120#64)) fun p_addr =>
        Expr.store (t := i32) (Arg.imm 1#32) (Arg.var p_addr.fst) k) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hk _ ?_
      framecalc

public theorem wp_load_hdr_lits_ptr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : Val i64} {hdr : BVHdrState}
    {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hk : wp Γ Q X (k hdr.lits_ptr) m) :
    wp Γ Q X
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm (t := i64) 56#64)) fun p_addr =>
        Expr.load i64 (Arg.var p_addr.fst) k) m := by
  sym =>
    fsteps_nogrp
    ftactic => exact hk

public theorem wp_load_lits {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : Val i64} {hdr : BVHdrState}
    {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {idx : BitVec 32} {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (ha : a.val = hdr.lits_ptr + BitVec.zeroExtend 64 idx * 4#64)
    (hlt : idx.toNat < lp.length)
    (hk : wp Γ Q X (k (lp.getD idx.toNat 0#32)) m) :
    wp Γ Q X (Expr.load i32 a k) m := by
  have hby : (i32 : Ty).bytes = 4 := rfl
  have ha' : a.val = hdr.lits_ptr + BitVec.ofNat 64 (Ty.bytes i32 * idx.toNat) := by
    rw [ha, hby]; congr 1; bv_omega
  apply wp_load_array (i := idx.toNat) (by decide) ha' hlt (opMem_to_lits hm)
  have hget : lp[idx.toNat] = lp.getD idx.toNat 0#32 := by
    simp [List.getD_eq_getElem?_getD, hlt]
  rwa [hget]

public theorem wp_store_lits {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : Val i64} {hdr : BVHdrState}
    {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {idx : BitVec 32} {v : Arg Val i32} {a : Arg Val i64} {k : Expr Val Cont rs}
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (ha : a.val = hdr.lits_ptr + BitVec.zeroExtend 64 idx * 4#64)
    (hlt : idx.toNat < lp.length)
    (hk : ∀ m', (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
        array (t := i32) hdr.lits_ptr (lp.set idx.toNat v.val) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) v a k) m := by
  have hby : (i32 : Ty).bytes = 4 := rfl
  have ha' : a.val = hdr.lits_ptr + BitVec.ofNat 64 (Ty.bytes i32 * idx.toNat) := by
    rw [ha, hby]; congr 1; bv_omega
  apply wp_store_array (i := idx.toNat) (by decide) ha' hlt (opMem_to_lits hm)
  intro m' hm'
  exact hk m' (opMem_of_lits hm')

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

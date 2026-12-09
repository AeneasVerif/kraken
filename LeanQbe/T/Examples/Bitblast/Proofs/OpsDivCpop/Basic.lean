/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.AigTemplates
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude

/-!
# Shared AIG, Slice, & Call-Step Helpers (`Proofs.OpsDivCpop.Basic`)

Pure `BitVec`/`Aig.evalLit`/`SliceLitsWf`/`sliceVal` lemmas and `wp_call_of_spec` call-step
wrappers shared across `Proofs/OpsDivCpop/*.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

open scoped LeanQbe.T.C0Grind

/-! ## Pure AIG Literal, `BitVec`, `List`, & `SliceLitsWf` / `sliceVal` Helpers -/

public theorem lit_toNat_lt_of_shift {v : BitVec 32} {n : Nat} (h : (v >>> 1).toNat < n) :
    (UInt32.ofBitVec v).toNat < 2 * n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  simp only [UInt32.toNat] at h ⊢
  c0_grind

public theorem aigLit_xor_one_shift (l : BitVec 32) : (l ^^^ 1#32) >>> 1 = l >>> 1 := by
  c0_bv_bit_grind

public theorem evalLit_zero (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofBitVec 0#32) = false :=
  Aig.evalLit_zero g ρ

public theorem evalLit_one (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofBitVec 1#32) = true :=
  Aig.evalLit_one g ρ

public theorem evalLit_xor_one (g : Aig) (ρ : Nat → Bool) (l : BitVec 32) :
    g.evalLit ρ (UInt32.ofBitVec (l ^^^ 1#32)) = !(g.evalLit ρ (UInt32.ofBitVec l)) := by
  rw [show UInt32.ofBitVec (l ^^^ 1#32) = UInt32.ofBitVec l ^^^ 1 from
    UInt32.toBitVec_inj.mp rfl, Aig.evalLit_xor_one]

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
  rw [hinv.aig_len_eq]; c0_grind

public theorem aigLen_le_of_inv_le {hdr hdr' : BVHdrState} {g g' : Aig}
    {aw aw' : List (BitVec 64)} {ht ht' : List (BitVec 32)}
    (hinv : AigInv hdr g aw ht) (hinv' : AigInv hdr' g' aw' ht') (hle : g ≤ g') :
    hdr.aig_len.toNat ≤ hdr'.aig_len.toNat := by
  rw [hinv.aig_len_eq, hinv'.aig_len_eq]
  have := hle.1; have := hle.2.1; c0_grind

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
  rw [hz j hj]; simpa using hpos

public theorem sliceLitsWf_of_agree {hdr : BVHdrState} {lp lp' : List (BitVec 32)}
    {off w : Nat}
    (hagree : ∀ p, off ≤ p → p < off + w → lp'.getD p 0#32 = lp.getD p 0#32)
    (hwf : SliceLitsWf hdr lp off w) :
    SliceLitsWf hdr lp' off w := by
  refine ⟨hwf.1, fun j hj => ?_⟩
  rw [hagree (off + j) (by c0_grind) (by c0_grind)]
  exact hwf.2 j hj

public theorem sliceLitsWf_of_inv_le {hdr hdr' : BVHdrState} {g g' : Aig}
    {aw aw' : List (BitVec 64)} {ht ht' lp lp' : List (BitVec 32)} {off w : Nat}
    (hinv : AigInv hdr g aw ht) (hinv' : AigInv hdr' g' aw' ht')
    (hle : g ≤ g') (hlen : hdr.lits_len.toNat ≤ hdr'.lits_len.toNat)
    (hwf : SliceLitsWf hdr lp off w)
    (hagree : ∀ p, off ≤ p → p < off + w → lp'.getD p 0#32 = lp.getD p 0#32) :
    SliceLitsWf hdr' lp' off w :=
  sliceLitsWf_mono hwf (aigLen_le_of_inv_le hinv hinv' hle) hlen hagree

public theorem getD_set_self {α : Type _} (xs : List α) (d : α) {i : Nat} (v : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

public theorem getD_set_eq {α : Type _} (xs : List α) (i j : Nat) (v d : α)
    (hi : i < xs.length) :
    (xs.set i v).getD j d = if j = i then v else xs.getD j d := by
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]; exact getD_set_self xs d v hi
  · simp [hji, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]

public theorem getD_set_ne {α : Type _} (xs : List α) (i j : Nat) (v d : α)
    (hji : j ≠ i) : (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]

public theorem getElem_eq_getD {α : Type _} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs[i]'hi = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, hi]

public theorem bv32_ofNat_toNat {j : Nat} (hj : j < 2 ^ 32) :
    (BitVec.ofNat 32 j).toNat = j := by
  wnf_omega

public theorem bv32_ofNat_add1 {j : Nat} (hj : j + 1 < 2 ^ 32) :
    BitVec.ofNat 32 j + (1 : BitVec 32) = BitVec.ofNat 32 (j + 1) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

public theorem bv32_ofNat_sub1 {j : Nat} (hj1 : 1 ≤ j) (hj : j < 2 ^ 32) :
    BitVec.ofNat 32 j - (1 : BitVec 32) = BitVec.ofNat 32 (j - 1) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

public theorem bv32_add_ofNat_toNat (off : BitVec 32) {j : Nat} (h : off.toNat + j < 2 ^ 32) :
    (off + BitVec.ofNat 32 j).toNat = off.toNat + j := by
  wnf_omega

public theorem blastFrame_with_lits_len (hdr : BVHdrState) (len : BitVec 32) :
    hdr.DcBlastFrame { hdr with lits_len := len } :=
  Modifies.set_lits_len _ hdr len

public theorem aigInv_with_lits_len_oom {hdr : BVHdrState} {g : Aig}
    {aw : List (BitVec 64)} {ht : List (BitVec 32)}
    (hinv : AigInv hdr g aw ht) (llen o : BitVec 32) :
    AigInv { hdr with lits_len := llen, oom := o } g aw ht :=
  { hinv with }

public theorem aigInv_of_dcBlastFrame {hdr hdr' : BVHdrState} {g : Aig}
    {aw : List (BitVec 64)} {ht : List (BitVec 32)}
    (hinv : AigInv hdr g aw ht) (hf : hdr.DcBlastFrame hdr') (hlen : hdr'.aig_len = hdr.aig_len) :
    AigInv hdr' g aw ht :=
  hinv.of_modifies hf hlen

/-! ## Shared `wp_call_of_spec` Call-Step Helpers -/

public theorem call_spec {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {S : Spec as bs} (hΓ : ∀ xs m' Q' X', S xs m' Q' X' → Γ f as bs xs m' Q' X')
    (hS : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  wp_call_of_spec args k (hΓ (vals args) m _ X hS)

public theorem lits_release_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hRel : ∀ xs m' Q' X', bvLitsReleaseSpec xs m' Q' X' →
      Γ "bv_lits_release" [i64, i32] [] xs m' Q' X')
    {h : Val i64} {mark : Val i32} {k : Tup Val [] → Expr Val Cont rs}
    {hdr : BVHdrState} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hle : mark.toNat ≤ hdr.lits_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hk : ∀ m', (bvHdrMem h { hdr with lits_len := mark } ⋆
      array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      array (t := i32) hdr.lits_ptr lp ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "bv_lits_release" (as := [i64, i32]) (bs := [])
      (.var h, .var mark, ()) k) m := by
  refine wp_call_of_spec _ _ (hRel _ _ _ _ ⟨hdr, _, opMem_to_hdr hm, ?_⟩)
  dsimp only [Arg.val]; simp only [hle, ↓reduceIte]
  exact fun m' hm' => hk m' (opMem_of_hdr hm')

public theorem lits_alloc_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hAlloc : ∀ xs m' Q' X', bvLitsAllocSpec xs m' Q' X' →
      Γ "bv_lits_alloc" [i64, i32] [i32] xs m' Q' X')
    {h : Val i64} {cnt : Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    {hdr : BVHdrState} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ho : hdr.oom = 0#32) (hlcap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hok : cnt.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat →
      ∀ m', (bvHdrMem h { hdr with lits_len := hdr.lits_len + cnt } ⋆
        array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
        array (t := i32) hdr.lits_ptr lp ⋆ R) m' →
      wp Γ Q X (k (hdr.lits_len, ())) m')
    (hfail : ¬ (cnt.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat) →
      ∀ m', (bvHdrMem h { hdr with oom := 1#32 } ⋆
        array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
        array (t := i32) hdr.lits_ptr lp ⋆ R) m' →
      wp Γ Q X (k (0xFFFFFFFF#32, ())) m') :
    wp Γ Q X (.call "bv_lits_alloc" (as := [i64, i32]) (bs := [i32])
      (.var h, .var cnt, ()) k) m := by
  refine wp_call_of_spec _ _ (hAlloc _ _ _ _ ⟨hdr, _, opMem_to_hdr hm, ?_⟩)
  dsimp only [Arg.val]
  by_cases hfit : cnt.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat
  · simp only [ho, hlcap, hfit, and_self, ↓reduceIte]
    have heq : { hdr with lits_len := hdr.lits_len + cnt, oom := 0#32 } =
        { hdr with lits_len := hdr.lits_len + cnt } := by
      cases hdr; dsimp only at ho; subst ho; rfl
    rw [heq]
    exact fun m' hm' => hok hfit m' (opMem_of_hdr hm')
  · simp only [ho, hlcap, hfit, and_false, ne_eq, not_true_eq_false, ↓reduceIte]
    exact fun m' hm' => hfail hfit m' (opMem_of_hdr hm')

public theorem aigBin_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fn : String} {op : Bool → Bool → Bool} {maxNew : Nat}
    (hΓ : ∀ xs m' Q' X', bvAigBinSpec op maxNew xs m' Q' X' →
      Γ fn [i64, i32, i32] [i32] xs m' Q' X')
    {h : Val i64} {lhs rhs : Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aw ht) (ho : hdr.oom = 0#32)
    (hlhs : (lhs >>> 1).toNat < hdr.aig_len.toNat)
    (hrhs : (rhs >>> 1).toNat < hdr.aig_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hk : ∀ (ret : BitVec 32) hdr' g' aw' ht' m',
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + maxNew →
      AigInv hdr' g' aw' ht' →
      (g.A + 1 + g.nodes.size + maxNew ≤ hdr.aig_cap.toNat →
        g.nodes.size + maxNew ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ, g'.evalLit ρ (UInt32.ofBitVec ret) =
          op (g.evalLit ρ (UInt32.ofBitVec lhs))
            (g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp ⋆ R) m' →
      wp Γ Q X (k (ret, ())) m') :
    wp Γ Q X (.call fn (as := [i64, i32, i32]) (bs := [i32])
      (.var h, .var lhs, .var rhs, ()) k) m := by
  refine wp_call_of_spec _ _
    (hΓ _ _ _ _ ⟨hdr, g, aw, ht, array (t := i32) hdr.lits_ptr lp ⋆ R,
      hinv, fun _ => ⟨hlhs, hrhs⟩, opMem_to_aig hm,
      fun ret hdr' g' aw' ht' m' hf hg hsz hi _ ho' hr hm' => ?_⟩)
  rw [← hf.lits_ptr] at hm'
  exact hk ret hdr' g' aw' ht' m' hf hg hsz hi (ho' ho) hr (opMem_of_aig hm')

public theorem aigIte_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hIte : ∀ xs m' Q' X', bvAigIteSpec xs m' Q' X' →
      Γ "bv_aig_ite" [i64, i32, i32, i32] [i32] xs m' Q' X')
    {h : Val i64} {c t f : Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aw ht) (ho : hdr.oom = 0#32)
    (hc : (c >>> 1).toNat < hdr.aig_len.toNat)
    (ht_lt : (t >>> 1).toNat < hdr.aig_len.toNat)
    (hf_lt : (f >>> 1).toNat < hdr.aig_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hk : ∀ (ret : BitVec 32) hdr' g' aw' ht' m',
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 3 →
      AigInv hdr' g' aw' ht' →
      (g.A + 1 + g.nodes.size + 3 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 3 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ, g'.evalLit ρ (UInt32.ofBitVec ret) =
          cond (g.evalLit ρ (UInt32.ofBitVec c))
            (g.evalLit ρ (UInt32.ofBitVec t))
            (g.evalLit ρ (UInt32.ofBitVec f))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp ⋆ R) m' →
      wp Γ Q X (k (ret, ())) m') :
    wp Γ Q X (.call "bv_aig_ite" (as := [i64, i32, i32, i32]) (bs := [i32])
      (.var h, .var c, .var t, .var f, ()) k) m := by
  refine wp_call_of_spec _ _
    (hIte _ _ _ _ ⟨hdr, g, aw, ht, array (t := i32) hdr.lits_ptr lp ⋆ R,
      hinv, fun _ => ⟨hc, ht_lt, hf_lt⟩, opMem_to_aig hm,
      fun ret hdr' g' aw' ht' m' hf hg hsz hi _ ho' hr hm' => ?_⟩)
  rw [← hf.lits_ptr] at hm'
  exact hk ret hdr' g' aw' ht' m' hf hg hsz hi (ho' ho) hr (opMem_of_aig hm')

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

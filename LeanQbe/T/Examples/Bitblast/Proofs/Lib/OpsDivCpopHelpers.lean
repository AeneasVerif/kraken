/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_into
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_slice
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_sub_with_borrow
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_udiv_umod
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_udiv
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_umod
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_add_into
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_cpop_layer
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_cpop
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit

/-!
# `OpsDivCpop` Spec Tables & Division/Popcount Helpers (`Proofs.Lib.OpsDivCpopHelpers`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-- Extern spec rows matching `opsDivCpopExterns`. -/
@[expose] public def opsDivCpopDeps : List SpecEntry :=
  [ ⟨"bv_mk_and", [i64, i32, i32], [i32], bvMkAndSpec, true⟩
  , ⟨"bv_aig_not", [i32], [i32], bvAigNotSpec, true⟩
  , ⟨"bv_aig_or", [i64, i32, i32], [i32], bvAigOrSpec, true⟩
  , ⟨"bv_aig_xor", [i64, i32, i32], [i32], bvAigXorSpec, true⟩
  , ⟨"bv_aig_ite", [i64, i32, i32, i32], [i32], bvAigIteSpec, true⟩
  , ⟨"bv_lits_mark", [i64], [i32], bvLitsMarkSpec, true⟩
  , ⟨"bv_lits_release", [i64, i32], [], bvLitsReleaseSpec, true⟩
  , ⟨"bv_lits_alloc", [i64, i32], [i32], bvLitsAllocSpec, true⟩
  , ⟨"bv_slice_ok", [i64, i32, i32], [Ty.bool], bvSliceOkSpec, true⟩
  , ⟨"bv_blast_eq", [i64, i32, i32, i32], [i32], bvBlastEqSpec, true⟩
  ]

/-- Canonical spec rows matching `opsDivCpopFns`. -/
@[expose] public def opsDivCpopSpecs : List SpecEntry :=
  [ ⟨"bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [Ty.bool], bvBlastIteIntoSpec, true⟩
  , ⟨"bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32], bvBlastIteSliceSpec, true⟩
  , ⟨"bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32],
      bvBlastSubWithBorrowSpec, true⟩
  , ⟨"bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32], bvBlastUdivUmodSpec, true⟩
  , ⟨"bv_blast_udiv", [i64, i32, i32, i32], [i32], bvBlastUdivSpec, true⟩
  , ⟨"bv_blast_umod", [i64, i32, i32, i32], [i32], bvBlastUmodSpec, true⟩
  , ⟨"bv_blast_add_into", [i64, i32, i32, i32, i32], [Ty.bool], bvBlastAddIntoSpec, true⟩
  , ⟨"bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [Ty.bool], bvBlastCpopLayerSpec, true⟩
  , ⟨"bv_blast_cpop", [i64, i32, i32], [i32], bvBlastCpopSpec, true⟩
  ]

public theorem aigInv_blastFrame {hdr hdr' : BVHdrState} {g : Aig}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    (hinv : AigInv hdr g aigWords htSlots) (hf : hdr.DcBlastFrame hdr')
    (haig : hdr'.aig_len = hdr.aig_len) : AigInv hdr' g aigWords htSlots :=
  hinv.of_modifies hf haig

public theorem bvWorkspaceOk_of_blastFrame {pin : Bool} {cfg : BVWorkspaceCfg}
    {hdr hdr' : BVHdrState}
    {g' : Aig} {atomBases sliceOffs : List (BitVec 32)}
    {aigWords aigWords' : List (BitVec 64)} {htSlots htSlots' litsPool litsPool' : List (BitVec 32)}
    (hws : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hf : hdr.DcBlastFrame hdr') (hinv : AigInv hdr' g' aigWords' htSlots')
    (hlp : litsPool'.length = litsPool.length) :
    BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs aigWords' htSlots' litsPool' :=
  hws.of_modifies_aigInv hf hinv hlp

/-! ## `SliceLitsWf`, `DisjointSlice`, and `sliceVal` lemmas -/

public theorem disjointSlice_symm {off1 w1 off2 w2 : Nat}
    (h : DisjointSlice off1 w1 off2 w2) : DisjointSlice off2 w2 off1 w1 := by
  unfold DisjointSlice at *; omega

public theorem disjointSlice_sub {off1 w1 off2 w2 off1' w1' off2' w2' : Nat}
    (h : DisjointSlice off1 w1 off2 w2)
    (hs1 : off1 ≤ off1' ∧ off1' + w1' ≤ off1 + w1)
    (hs2 : off2 ≤ off2' ∧ off2' + w2' ≤ off2 + w2) :
    DisjointSlice off1' w1' off2' w2' := by
  unfold DisjointSlice at *; omega

public theorem sliceLitsWf_mono {hdr hdr' : BVHdrState} {lp lp' : List (BitVec 32)}
    {off w : Nat} (hwf : SliceLitsWf hdr lp off w)
    (haig : hdr.aig_len.toNat ≤ hdr'.aig_len.toNat)
    (hlen : hdr.lits_len.toNat ≤ hdr'.lits_len.toNat)
    (hagree : ∀ p, off ≤ p → p < off + w → lp'.getD p 0#32 = lp.getD p 0#32) :
    SliceLitsWf hdr' lp' off w := by
  rcases hwf with ⟨h1, h2⟩
  refine ⟨by omega, fun j hj => ?_⟩
  rw [hagree (off + j) (by omega) (by omega)]
  exact Nat.lt_of_lt_of_le (h2 j hj) haig

public theorem sliceLitsWf_sub {hdr : BVHdrState} {lp : List (BitVec 32)}
    {off w off' w' : Nat} (hwf : SliceLitsWf hdr lp off w)
    (hsub : off ≤ off' ∧ off' + w' ≤ off + w) :
    SliceLitsWf hdr lp off' w' := by
  rcases hwf with ⟨h1, h2⟩
  refine ⟨by omega, fun j hj => ?_⟩
  have hlt := h2 (off' - off + j) (by omega)
  have heq : off + (off' - off + j) = off' + j := by omega
  rw [heq] at hlt
  exact hlt

public theorem sliceLitsWf_zero {hdr : BVHdrState} {lp : List (BitVec 32)} (off : Nat)
    (hoff : off ≤ hdr.lits_len.toNat) : SliceLitsWf hdr lp off 0 :=
  ⟨hoff, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩

public theorem sliceVal_getLsbD {g : Aig} {ρ : Nat → Bool} {lp : List (BitVec 32)}
    {off w j : Nat} (hj : j < w) :
    (sliceVal g ρ lp off w).getLsbD j =
      g.evalLit ρ (UInt32.ofBitVec (lp.getD (off + j) 0#32)) := by
  unfold sliceVal
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]

public theorem sliceVal_eq_of_agree {g : Aig} {ρ : Nat → Bool} {lp lp' : List (BitVec 32)}
    {off w : Nat} (hagree : ∀ p, off ≤ p → p < off + w → lp'.getD p 0#32 = lp.getD p 0#32) :
    sliceVal g ρ lp' off w = sliceVal g ρ lp off w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sliceVal_getLsbD hi, sliceVal_getLsbD hi]
  rw [hagree (off + i) (by omega) (by omega)]

public theorem sliceVal_extend_aig {hdr : BVHdrState} {g g' : Aig}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {ρ : Nat → Bool} {lp : List (BitVec 32)} {off w : Nat}
    (hinv : AigInv hdr g aigWords htSlots) (hext : g ≤ g')
    (hwf : SliceLitsWf hdr lp off w) :
    sliceVal g' ρ lp off w = sliceVal g ρ lp off w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sliceVal_getLsbD hi, sliceVal_getLsbD hi]
  have hlt := hwf.2 i hi
  have hlit : (UInt32.ofBitVec (lp.getD (off + i) 0#32)).toNat <
      2 * (g.A + 1 + g.nodes.size) := by
    have haig : ((lp.getD (off + i) 0#32) >>> 1).toNat < g.A + 1 + g.nodes.size := by
      rw [← hinv.aig_len_eq]; exact hlt
    have hdiv : (UInt32.ofBitVec (lp.getD (off + i) 0#32)).toNat / 2 =
        ((lp.getD (off + i) 0#32) >>> 1).toNat := by
      simp [UInt32.toNat, Nat.shiftRight_eq_div_pow]
    omega
  exact Aig.evalLit_extend hext hlit

public theorem sliceDenotes_iff_of_le {g : Aig} {ρ : Nat → Bool} {lp : List (BitVec 32)}
    {off w : Nat} {v : BitVec w} (hoff : off + w ≤ lp.length) :
    SliceDenotes g ρ (litsSlice lp off w) v ↔ sliceVal g ρ lp off w = v := by
  constructor
  · intro ⟨_, hbits⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [sliceVal_getLsbD hi]
    have hb := hbits i hi
    rw [litsSlice_getD hoff hi] at hb
    simpa using hb
  · rintro rfl
    refine ⟨litsSlice_length hoff, fun j hj => ?_⟩
    rw [litsSlice_getD hoff hj, sliceVal_getLsbD hj]

public theorem sliceDenotes_iff_sliceVal {g : Aig} {ρ : Nat → Bool} {lp : List (BitVec 32)}
    {off w : Nat} {v : BitVec w} (hw : 0 < w) :
    SliceDenotes g ρ (litsSlice lp off w) v ↔ off + w ≤ lp.length ∧ sliceVal g ρ lp off w = v := by
  constructor
  · intro h
    have hlen := h.1
    rw [litsSlice] at hlen
    simp [List.length_take, List.length_drop] at hlen
    have hoff : off + w ≤ lp.length := by omega
    exact ⟨hoff, (sliceDenotes_iff_of_le hoff).mp h⟩
  · rintro ⟨hoff, hval⟩
    exact (sliceDenotes_iff_of_le hoff).mpr hval

/-! ## `BitVec` and arithmetic helper lemmas for `OpsDivCpop` -/

public theorem bv_ite_bit_spec (c t f : Bool) :
    (if c then t else f) = ((c && t) || (!c && f)) := by
  cases c <;> simp

public theorem bv_sub_step_carry (a b cin : Bool) :
    Bool.atLeastTwo a (!b) cin = ((a && !b) || (cin && (a ^^ !b))) := by
  cases a <;> cases b <;> cases cin <;> rfl

public theorem bv_add_step_carry (a b cin : Bool) :
    Bool.atLeastTwo a b cin = ((a && b) || (cin && (a ^^ b))) := by
  cases a <;> cases b <;> cases cin <;> rfl

public theorem bv_sub_diff_getLsbD {w : Nat} (x y : BitVec w) {j : Nat} (hj : j < w) :
    (x - y).getLsbD j = ((x.getLsbD j ^^ !(y.getLsbD j)) ^^ BitVec.carry j x (~~~y) true) := by
  have hw1 : BitVec.setWidth w (BitVec.ofBool true) = 1#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have h1 : x - y = x + ~~~y + BitVec.setWidth w (BitVec.ofBool true) := by
    rw [hw1, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  rw [h1, BitVec.getLsbD_add_add_bool hj, BitVec.getLsbD_not]
  simp only [hj, decide_true, Bool.true_and]
  cases x.getLsbD j <;> cases y.getLsbD j <;> cases BitVec.carry j x (~~~y) true <;> rfl

public theorem bv_sub_borrow_done {w : Nat} (x y : BitVec w) :
    !(BitVec.carry w x (~~~y) true) = x.ult y := by
  rw [BitVec.ult_eq_not_carry]
  simp

public theorem bv_add_sum_getLsbD {w : Nat} (x y : BitVec w) {j : Nat} (hj : j < w) :
    (x + y).getLsbD j = ((x.getLsbD j ^^ y.getLsbD j) ^^ BitVec.carry j x y false) := by
  have h1 : x + y = x + y + BitVec.setWidth w (BitVec.ofBool false) := by simp
  rw [h1, BitVec.getLsbD_add_add_bool hj]
  cases x.getLsbD j <;> cases y.getLsbD j <;> cases BitVec.carry j x y false <;> rfl

public theorem divRec_succ_right {w : Nat} (k : Nat) (qr : BitVec.DivModArgs w)
    (st : BitVec.DivModState w) :
    BitVec.divRec (k + 1) qr st =
      BitVec.divSubtractShift qr (BitVec.divRec k qr st) := by
  induction k generalizing st with
  | zero => simp [BitVec.divRec]
  | succ k ih =>
    rw [BitVec.divRec_succ', ih, ← BitVec.divRec_succ']

public theorem divRec_wn {w : Nat} (k : Nat) (hk : k ≤ w) (qr : BitVec.DivModArgs w) :
    (BitVec.divRec k qr (BitVec.DivModState.init w)).wn = w - k := by
  induction k with
  | zero => simp [BitVec.divRec, BitVec.DivModState.init]
  | succ k ih =>
    rw [divRec_succ_right]
    simp [BitVec.divSubtractShift, ih (Nat.le_of_succ_le hk)]
    split <;> simp <;> omega

public theorem divRec_rPrime_getLsbD {w : Nat} (r : BitVec w) (nb : Bool) (j : Nat) (hj : j < w) :
    (r.shiftConcat nb).getLsbD j = if j = 0 then nb else r.getLsbD (j - 1) := by
  rw [BitVec.getLsbD_shiftConcat]
  cases j with
  | zero => simp [hj]
  | succ k => simp [hj]

public theorem divRec_step_state {w : Nat} (k : Nat) (hk : k < w) (n d : BitVec w) :
    let st := BitVec.divRec k { n := n, d := d } (BitVec.DivModState.init w)
    let st' := BitVec.divRec (k + 1) { n := n, d := d } (BitVec.DivModState.init w)
    let rPrime := st.r.shiftConcat (n.getLsbD (w - 1 - k))
    let borrow := rPrime.ult d
    let diff := rPrime - d
    st'.r = (if borrow then rPrime else diff) ∧
    st'.q = st.q.shiftConcat (!borrow) := by
  intro st st' rPrime borrow diff
  have hwn : st.wn = w - k := divRec_wn k (Nat.le_of_lt hk) { n := n, d := d }
  have hsub : w - k - 1 = w - 1 - k := by omega
  have hlt_eq : rPrime.ult d = decide (rPrime < d) := by
    rw [BitVec.ult]; simp [BitVec.lt_def]
  have hrec : st' = BitVec.divSubtractShift { n := n, d := d } st :=
    divRec_succ_right k { n := n, d := d } (BitVec.DivModState.init w)
  rw [hrec]
  dsimp [BitVec.divSubtractShift]
  rw [hwn, hsub]
  by_cases hlt : rPrime < d
  · have hb : borrow = true := by simp [borrow, hlt_eq, hlt]
    simp [hlt, hb, rPrime]
  · have hb : borrow = false := by simp [borrow, hlt_eq, hlt]
    simp [hlt, hb, rPrime, diff]

public theorem udiv_eq_of_divRec {w : Nat} (n d : BitVec w) :
    n / d = if d = 0#w then 0#w else
      (BitVec.divRec w { n := n, d := d } (BitVec.DivModState.init w)).q := by
  by_cases hd : d = 0#w
  · subst hd; simp [BitVec.udiv_zero]
  · simp [hd]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_udiv]
    · simp [hi]
    · rw [BitVec.lt_def]
      exact Nat.pos_of_ne_zero fun h => hd (BitVec.eq_of_toNat_eq (by simpa using h))

public theorem umod_eq_of_divRec {w : Nat} (n d : BitVec w) :
    n % d = if d = 0#w then n else
      (BitVec.divRec w { n := n, d := d } (BitVec.DivModState.init w)).r := by
  by_cases hd : d = 0#w
  · subst hd; simp [BitVec.umod_zero]
  · simp [hd]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_umod]
    simp [hi, hd]

public theorem sliceSum_zero (g : Aig) (ρ : Nat → Bool) (lp : List (BitVec 32)) (off w : Nat) :
    sliceSum g ρ lp off 0 w = 0#w := rfl

public theorem sliceSum_succ (g : Aig) (ρ : Nat → Bool) (lp : List (BitVec 32)) (off len w : Nat) :
    sliceSum g ρ lp off (len + 1) w =
      sliceSum g ρ lp off len w + sliceVal g ρ lp (off + len * w) w := by
  unfold sliceSum
  rw [List.range_succ, List.foldl_append]
  rfl

public theorem sliceSum_one (g : Aig) (ρ : Nat → Bool) (lp : List (BitVec 32)) (off w : Nat) :
    sliceSum g ρ lp off 1 w = sliceVal g ρ lp off w := by
  rw [sliceSum_succ, sliceSum_zero, Nat.zero_mul, Nat.add_zero, BitVec.zero_add]

public theorem sliceSum_eq_of_agree {g : Aig} {ρ : Nat → Bool} {lp lp' : List (BitVec 32)}
    {off len w : Nat}
    (hagree : ∀ p, off ≤ p → p < off + len * w → lp'.getD p 0#32 = lp.getD p 0#32) :
    sliceSum g ρ lp' off len w = sliceSum g ρ lp off len w := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [sliceSum_succ, sliceSum_succ]
    have ih' := ih fun p hp1 hp2 => hagree p hp1 (Nat.lt_of_lt_of_le hp2 (by
      rw [Nat.succ_mul]; omega))
    have hlast : sliceVal g ρ lp' (off + k * w) w = sliceVal g ρ lp (off + k * w) w :=
      sliceVal_eq_of_agree fun p hp1 hp2 => hagree p (by omega) (by rw [Nat.succ_mul]; omega)
    rw [ih', hlast]

public theorem sliceSum_extend_aig {hdr : BVHdrState} {g g' : Aig}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {ρ : Nat → Bool} {lp : List (BitVec 32)} {off len w : Nat}
    (hinv : AigInv hdr g aigWords htSlots) (hext : g ≤ g')
    (hwf : SliceLitsWf hdr lp off (len * w)) :
    sliceSum g' ρ lp off len w = sliceSum g ρ lp off len w := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [sliceSum_succ, sliceSum_succ]
    have hwf1 : SliceLitsWf hdr lp off (k * w) :=
      sliceLitsWf_sub hwf ⟨Nat.le_refl _, by rw [Nat.succ_mul]; omega⟩
    have hwf2 : SliceLitsWf hdr lp (off + k * w) w :=
      sliceLitsWf_sub hwf ⟨Nat.le_add_right _ _, by rw [Nat.succ_mul]; omega⟩
    rw [ih hwf1, sliceVal_extend_aig hinv hext hwf2]

public theorem cpop_w0 (x : BitVec 0) : x.cpop = 0#0 := Subsingleton.elim _ _

public theorem cpop_w1 (x : BitVec 1) : x.cpop = x := by
  have hnat : x.toNat = 0 ∨ x.toNat = 1 := by have := x.isLt; omega
  rcases hnat with h | h
  · have : x = 0#1 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this; decide
  · have : x = 1#1 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this; decide

public theorem sliceSum_cpop_init_aux {w : Nat} (x : BitVec w) (k : Nat) :
    (List.range k).foldl (fun acc i => acc + BitVec.ofNat w (x.getLsbD i).toNat) 0#w =
      BitVec.ofNat w (x.cpopNatRec k 0) := by
  have hgen : ∀ (m acc : Nat),
      (List.range m).foldl (fun a i => a + BitVec.ofNat w (x.getLsbD i).toNat)
        (BitVec.ofNat w acc) = BitVec.ofNat w (x.cpopNatRec m acc) := by
    intro m
    induction m with
    | zero =>
      intro acc
      simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append]
      change List.foldl (fun a i => a + BitVec.ofNat w (x.getLsbD i).toNat)
        (BitVec.ofNat w acc) (List.range m) + BitVec.ofNat w (x.getLsbD m).toNat = _
      rw [ih, BitVec.cpopNatRec_succ]
      have hstep : ∀ n s, BitVec.ofNat w (x.cpopNatRec n s) +
          BitVec.ofNat w (x.getLsbD m).toNat =
          BitVec.ofNat w (x.cpopNatRec n (s + (x.getLsbD m).toNat)) := by
        intro n
        induction n with
        | zero =>
          intro s
          simp [BitVec.ofNat_add]
        | succ n ihn =>
          intro s
          simp only [BitVec.cpopNatRec_succ]
          rw [ihn]
          ac_rfl
      exact hstep m acc
  simpa using hgen k 0

public theorem sliceSum_cpop_step_layer {g : Aig} {ρ : Nat → Bool}
    {lpIn lpOut : List (BitVec 32)} {in_off out_off in_len w : Nat}
    (hstep : ∀ i, i < (in_len + 1) / 2 →
      if 2 * i + 1 < in_len then
        sliceVal g ρ lpOut (out_off + i * w) w =
          sliceVal g ρ lpIn (in_off + (2 * i) * w) w +
            sliceVal g ρ lpIn (in_off + (2 * i + 1) * w) w
      else
        sliceVal g ρ lpOut (out_off + i * w) w =
          sliceVal g ρ lpIn (in_off + (2 * i) * w) w) :
    sliceSum g ρ lpOut out_off ((in_len + 1) / 2) w = sliceSum g ρ lpIn in_off in_len w := by
  have hprefix : ∀ k, 2 * k ≤ in_len →
      sliceSum g ρ lpOut out_off k w = sliceSum g ρ lpIn in_off (2 * k) w := by
    intro k hk
    induction k with
    | zero => simp [sliceSum_zero]
    | succ k ih =>
      have hk1 : 2 * k ≤ in_len := by omega
      have hlt_out : k < (in_len + 1) / 2 := by omega
      have hlt_in : 2 * k + 1 < in_len := by omega
      have hpair := hstep k hlt_out
      simp only [hlt_in, ↓reduceIte] at hpair
      rw [sliceSum_succ, ih hk1, hpair]
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2, sliceSum_succ, sliceSum_succ, BitVec.add_assoc]
  by_cases heven : in_len % 2 = 0
  · have hq : (in_len + 1) / 2 = in_len / 2 := by omega
    have hm : 2 * (in_len / 2) = in_len := by omega
    rw [hq, hprefix (in_len / 2) (by omega), hm]
  · have hodd : in_len = 2 * (in_len / 2) + 1 := by omega
    have hq : (in_len + 1) / 2 = in_len / 2 + 1 := by omega
    have hlt_out : in_len / 2 < (in_len + 1) / 2 := by omega
    have hnot : ¬ (2 * (in_len / 2) + 1 < in_len) := by omega
    have hlast := hstep (in_len / 2) hlt_out
    simp only [hnot, ↓reduceIte] at hlast
    rw [hq, sliceSum_succ, hprefix (in_len / 2) (by omega), hlast]
    have hrhs : sliceSum g ρ lpIn in_off in_len w =
        sliceSum g ρ lpIn in_off (2 * (in_len / 2)) w +
          sliceVal g ρ lpIn (in_off + (2 * (in_len / 2)) * w) w := by
      conv => lhs; rw [hodd, sliceSum_succ]
    exact hrhs.symm

public theorem cpop_next_len_lt {len : Nat} (hlen : 1 < len) : (len + 1) / 2 < len := by omega

public theorem cpop_gates_halving (len : Nat) (hlen : 1 ≤ len) :
    len / 2 + ((len + 1) / 2 - 1) = len - 1 := by omega

/-! ## Separation-logic focus/unfocus helpers for `OpsDivCpop` -/

public theorem hdr_with_oom_with_oom (hdr : BVHdrState) (a b : BitVec 32) :
    { { hdr with oom := a } with oom := b } = { hdr with oom := b } := rfl

public theorem hdr_with_oom_aigFrame {hdr : BVHdrState} {noom : BitVec 32} :
    hdr.AigFrame { hdr with oom := noom } :=
  Modifies.set_oom _ hdr noom

public theorem opMem_to_hdr {h : BitVec 64} {hdr : BVHdrState} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m) :
    (bvHdrMem h hdr ⋆ (array64 hdr.aig_ptr aigWords ⋆ array (t := i32) hdr.ht_ptr htSlots ⋆
      array (t := i32) hdr.lits_ptr litsPool ⋆ R)) m := by
  simpa [Std.ExtHashMap.sep_assoc] using hm

public theorem opMem_of_hdr {h : BitVec 64} {hdr : BVHdrState} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bvHdrMem h hdr ⋆ (array64 hdr.aig_ptr aigWords ⋆ array (t := i32) hdr.ht_ptr htSlots ⋆
      array (t := i32) hdr.lits_ptr litsPool ⋆ R)) m) :
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m := by
  simpa [Std.ExtHashMap.sep_assoc] using hm

public theorem opMem_of_hdr_emp {h : BitVec 64} {hdr : BVHdrState} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bvHdrMem h hdr ⋆ (array64 hdr.aig_ptr aigWords ⋆ (array (t := i32) hdr.ht_ptr htSlots ⋆
      (array (t := i32) hdr.lits_ptr litsPool ⋆ (R ⋆ Std.ExtHashMap.emp))))) m) :
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m := by
  simpa [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_emp] using hm

public theorem opMem_to_aig {h : BitVec 64} {hdr : BVHdrState} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m) :
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆ array (t := i32) hdr.ht_ptr htSlots ⋆
      (array (t := i32) hdr.lits_ptr litsPool ⋆ R)) m := by
  simpa [Std.ExtHashMap.sep_assoc] using hm

public theorem opMem_of_aig {h : BitVec 64} {hdr : BVHdrState} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆ array (t := i32) hdr.ht_ptr htSlots ⋆
      (array (t := i32) hdr.lits_ptr litsPool ⋆ R)) m) :
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m := by
  simpa [Std.ExtHashMap.sep_assoc] using hm

public theorem opMem_to_lits {h : BitVec 64} {hdr : BVHdrState} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m) :
    (array (t := i32) hdr.lits_ptr litsPool ⋆
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R)) m := by
  rw [Std.ExtHashMap.sep_comm]
  rw [Std.ExtHashMap.sep_assoc,
    Std.ExtHashMap.sep_comm (array (t := i32) hdr.lits_ptr litsPool) R,
    ← Std.ExtHashMap.sep_assoc] at hm
  exact hm

public theorem opMem_of_lits {h : BitVec 64} {hdr : BVHdrState} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) hdr.lits_ptr litsPool ⋆
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R)) m) :
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m := by
  rw [Std.ExtHashMap.sep_comm] at hm
  rw [Std.ExtHashMap.sep_assoc,
    Std.ExtHashMap.sep_comm R (array (t := i32) hdr.lits_ptr litsPool),
    ← Std.ExtHashMap.sep_assoc] at hm
  exact hm

public theorem opMem_of_lits_emp {h : BitVec 64} {hdr : BVHdrState} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) hdr.lits_ptr litsPool ⋆
      ((bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R) ⋆ Std.ExtHashMap.emp)) m) :
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m := by
  rw [Std.ExtHashMap.sep_emp] at hm
  exact opMem_of_lits hm

end LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

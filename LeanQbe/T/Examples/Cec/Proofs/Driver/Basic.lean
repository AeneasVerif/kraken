/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.Header.Base
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.Base
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base
public import LeanQbe.T.Examples.Cec.Spec.Driver.Base
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure & Frame Helpers for `Cec.Proofs.Driver` (`Driver.Basic`)

Provides bitvector/arithmetic helpers, `SubstOk`/`CecModelInv`/`CecExecInv` preservation lemmas,
and `cecArenaMem`/`cecFullMem` focus rewrites shared across `Cec.Proofs.Driver.*`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## 1. BitVec & Arithmetic Lemmas -/

private theorem bv64_mask8_lsb (i : Fin 64) :
    (0xFFFFFFFFFFFFFFF8#64 : BitVec 64).getLsbD i.1 = decide (3 ≤ i.1) := by
  revert i; decide

public theorem bv64_align8_eq_shl_shr (x : BitVec 64) :
    x &&& 0xFFFFFFFFFFFFFFF8#64 = (x >>> 3) <<< 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and, bv64_mask8_lsb ⟨i, hi⟩]
  by_cases h3 : 3 ≤ i
  · simp [h3]
  · simp [h3]

public theorem bv64_align8_toNat (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFF8#64).toNat = (x.toNat / 8) * 8 := by
  rw [bv64_align8_eq_shl_shr, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem bv32_mask2_lsb (i : Fin 32) :
    (0xFFFFFFFE#32 : BitVec 32).getLsbD i.1 = decide (1 ≤ i.1) := by
  revert i; decide

public theorem bv32_align2_eq_shl_shr (x : BitVec 32) :
    x &&& 0xFFFFFFFE#32 = (x >>> 1) <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and, bv32_mask2_lsb ⟨i, hi⟩]
  by_cases h1 : 1 ≤ i
  · have hne : ¬ i = 0 := by omega
    simp [h1, hne]
  · have h0 : i = 0 := by omega
    subst h0
    simp

public theorem bv32_align2_toNat (x : BitVec 32) :
    (x &&& 0xFFFFFFFE#32).toNat = (x.toNat / 2) * 2 := by
  rw [bv32_align2_eq_shl_shr, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

public theorem bv64_encodeGate64_lo (l r : UInt32) :
    ((encodeGate64 l r &&& 0xFFFFFFFF#64).setWidth 32) = l.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeGate64, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, hi, decide_true, Bool.true_and]
  have hmask : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = true := by
    have : ∀ j : Fin 32, (0xFFFFFFFF#64 : BitVec 64).getLsbD j.1 = true := by decide
    exact this ⟨i, hi⟩
  simp [hmask, show i < 64 by omega]

public theorem bv64_encodeGate64_hi (l r : UInt32) :
    ((encodeGate64 l r >>> 32).setWidth 32) = r.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeGate64, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, hi, decide_true, Bool.true_and]
  have hlt1 : ¬ (32 + i < 32) := by omega
  have hlt2 : 32 + i < 64 := by omega
  have hlt3 : i < 64 := by omega
  simp [hlt1, hlt2, hlt3]

public theorem bv32_lsr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  simp [Nat.shiftRight_eq_div_pow]

public theorem bv32_and1_toNat (x : BitVec 32) : (x &&& 1#32).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1

/-! ## 2. `SubstOk`, `CecModelInv`, & `CecExecInv` Preservation Helpers -/

public theorem substOk_of_ngExtends {orig ng ng' : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig ng subst cur) (hext : NgExtends ng ng') (hwf' : ng'.Wf) :
    SubstOk orig ng' subst cur := by
  refine ⟨hok.orig_wf, hwf', by rw [hext.1, hok.atoms_eq], hok.cur_ge, hok.cur_le,
    hok.subst_sz, ?_, ?_⟩
  · intro n hn
    have hb := hok.subst_bd n hn
    rw [hext.1]
    have := hext.2.1
    omega
  · intro n hn ρ
    have hb := hok.subst_bd n hn
    have hb' : (subst.getD n 0).toNat / 2 < ng.A + 1 + ng.nodes.size := by
      have hdiv : (subst.getD n 0 >>> 1).toNat = (subst.getD n 0).toNat / 2 := by
        rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
          show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      omega
    rw [hext.2.2 _ hb' ρ]
    exact hok.subst_ok n hn ρ

public theorem substInv_of_newLen_le {s s' : CecCtxState} {sub : List (BitVec 32)}
    (hsub : SubstInv s sub) (ho : s'.orig_len = s.orig_len) (hpi : s'.n_pi = s.n_pi)
    (hc : s'.cur = s.cur) (hle : s.new_len.toNat ≤ s'.new_len.toNat) :
    SubstInv s' sub := by
  rcases hsub with ⟨hl, h1, h2, h0, hpi_eq, hbd⟩
  refine ⟨by rw [ho, hl], by rw [hpi, hc]; exact h1, by rw [hc, ho]; exact h2, h0,
    by rw [hpi]; exact hpi_eq, ?_⟩
  intro i hi
  rw [hc] at hi
  obtain ⟨v, hv, hlt⟩ := hbd i hi
  exact ⟨v, hv, by omega⟩

public theorem cecLayoutInv_of_eq {s s' : CecCtxState} {b b' : CecBufs}
    (hlay : CecLayoutInv s b)
    (hwb : s'.work_base = s.work_base) (hwe : s'.work_end = s.work_end)
    (hol : s'.orig_len = s.orig_len) (hnc : s'.new_cap = s.new_cap)
    (hhc : s'.ht_cap = s.ht_cap) (hdc : s'.dimacs_cap = s.dimacs_cap)
    (hno : s'.n_out = s.n_out)
    (hoa : s'.orig_aig = s.orig_aig) (hna : s'.new_aig = s.new_aig)
    (hsub : s'.subst = s.subst) (hht : s'.ht = s.ht) (hout : s'.out_pairs = s.out_pairs)
    (hn2l : s'.node_to_local = s.node_to_local) (hl2n : s'.local_to_node = s.local_to_node)
    (hcb : s'.cone_buf = s.cone_buf) (hlb : s'.lits_buf = s.lits_buf)
    (hdb : s'.dimacs_buf = s.dimacs_buf) (hsw : s'.sub_work = s.sub_work)
    (hlo : b'.origW.length = s'.orig_len.toNat)
    (hln : b'.newW.length = s'.new_cap.toNat)
    (hls : b'.sub.length = s'.orig_len.toNat)
    (hlsp : b'.subPad.length = 4 * (s'.orig_len.toNat % 2))
    (hlh : b'.ht.length = s'.ht_cap.toNat)
    (hlout : b'.outW.length = s'.n_out.toNat)
    (hln2l : b'.n2l.length = s'.new_cap.toNat)
    (hll2n : b'.l2n.length = s'.new_cap.toNat)
    (hlc : b'.cone.length = s'.new_cap.toNat)
    (hll : b'.lits.length = 4)
    (hld : b'.dimBs.length = s'.dimacs_cap.toNat) :
    CecLayoutInv s' b' := by
  rcases hlay with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, _⟩
  refine ⟨by rw [hwb]; exact h1, by rw [hnc]; exact h2, by rw [hhc]; exact h3,
    by rw [hdc]; exact h4, hlsp, by rw [hoa, hwb]; exact h6,
    by rw [hna, hoa, hol]; exact h7, by rw [hsub, hna, hnc]; exact h8,
    by rw [hht, hsub, hol, hlsp, hol, ← h5]; exact h9,
    by rw [hout, hht, hhc]; exact h10, by rw [hn2l, hout, hno]; exact h11,
    by rw [hl2n, hn2l, hnc]; exact h12, by rw [hcb, hl2n, hnc]; exact h13,
    by rw [hlb, hcb, hnc]; exact h14, by rw [hdb, hlb]; exact h15,
    by rw [hsw, hdb, hdc]; exact h16,
    by rw [hsw, hwb, hol, hnc, hlsp, hhc, hno, hdc, hol, ← h5]; exact h17,
    by rw [hsw, hwe]; exact h18, by rw [hdc]; exact h19, by rw [hdc]; exact h20,
    hlo, hln, hls, hlh, hlout, hln2l, hll2n, hlc, hll, hld⟩

private theorem bv64_add_toNat_le {p q : BitVec 64} {k : Nat}
    (h : q = p + BitVec.ofNat 64 k) : q.toNat ≤ p.toNat + k := by
  subst h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)

/-- Bounds `dimacs_buf + dimacs_cap < 2^64` directly from the arena pointer chain. -/
public theorem cecLayoutInv_dimacs_fit {s : CecCtxState} {b : CecBufs}
    (hlay : CecLayoutInv s b) :
    s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 := by
  rcases hlay with ⟨_, _, _, _, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _, h17, _⟩
  have h1 := bv64_add_toNat_le h6
  have h2 := bv64_add_toNat_le h7
  have h3 := bv64_add_toNat_le h8
  have h4 := bv64_add_toNat_le h9
  have h5 := bv64_add_toNat_le h10
  have h6' := bv64_add_toNat_le h11
  have h7' := bv64_add_toNat_le h12
  have h8' := bv64_add_toNat_le h13
  have h9' := bv64_add_toNat_le h14
  have h10' := bv64_add_toNat_le (k := 16) h15
  have hswLt := s.sub_work.isLt
  omega

public theorem cecModelInv_to_coneSatBufsOk {s : CecCtxState} {b : CecBufs}
    (hlay : CecLayoutInv s b) :
    ConeSatBufsOk s b.l2n b.cone b.lits b.dimBs := by
  have hfit := cecLayoutInv_dimacs_fit hlay
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsw, hd64, _,
    _, _, _, _, _, _, hl2n, hcone, hlits, hdim⟩
  exact ⟨hl2n, hcone, hlits, hd64, hfit, hdim, Nat.le_of_lt hsw⟩

public theorem cecArenaMem_to_foldMiterXor (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (cecCtxMem s.work_base s ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.ht b.ht ⋆
        array (t := i32) s.subst b.sub ⋆ array64 s.out_pairs b.outW ⋆
        (array64 s.orig_aig b.origW ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s.node_to_local b.n2l ⋆
          array (t := i32) s.local_to_node b.l2n ⋆
          array (t := i32) s.cone_buf b.cone ⋆
          array (t := i32) s.lits_buf b.lits ⋆
          bytesMem s.dimacs_buf b.dimBs ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat)) := by
  unfold cecArenaMem
  ac_rfl

public theorem cecArenaMem_to_initKitten (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (cecCtxMem s.work_base s ⋆ bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
        (array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆
          array (t := i32) s.subst b.sub ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
          array (t := i32) s.node_to_local b.n2l ⋆
          array (t := i32) s.local_to_node b.l2n ⋆
          array (t := i32) s.cone_buf b.cone ⋆
          array (t := i32) s.lits_buf b.lits)) := by
  unfold cecArenaMem
  ac_rfl

public theorem cecArenaMem_to_checkCexPi (s : CecCtxState) (b : CecBufs) :
    cecArenaMem s b =
      (cecCtxMem s.work_base s ⋆ array64 s.orig_aig b.origW ⋆ array64 s.out_pairs b.outW ⋆
        array (t := i32) s.local_to_node b.l2n ⋆
        (array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s.ht b.ht ⋆ array (t := i32) s.node_to_local b.n2l ⋆
          array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
          bytesMem s.dimacs_buf b.dimBs ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat)) := by
  unfold cecArenaMem
  ac_rfl

public theorem cecExecInv_after_hintsPos {s s' : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hs' : { s with hints_pos := s'.hints_pos } = s')
    (hstr : ¬ hintsBs.isEmpty → StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs) :
    CecExecInv s' b probBs hintsBs orig ng outs := by
  have heq : s' = { s with hints_pos := s'.hints_pos } := hs'.symm
  rw [heq] at hstr ⊢
  rcases hex with ⟨hmod, hsubok, hparse, hpend, hhints, hout, hcex⟩
  refine ⟨hmod, hsubok, hparse, hpend, ?_, hout, hcex⟩
  by_cases hemp : hintsBs.isEmpty
  · simp only [hemp, ↓reduceIte] at hhints ⊢
    exact hhints
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    exact hstr hemp

/-- Collapse an initialized `cecCtxMem` plus raw tail buffer back into a raw work byte slice. -/
public theorem cecCtx_tail_collapse {cx : BitVec 64} {s : CecCtxState}
    {tailBs : List UInt8} {workCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcap : cecCtxBytesNat + tailBs.length = workCap)
    (hm : (cecCtxMem cx s ⋆ bytesMem (cx + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m) :
    ∃ workBs : List UInt8, workBs.length = workCap ∧ (bytesMem cx workBs ⋆ R) m := by
  have hlen : (toCecCtx s).toBytes.length = cecCtxBytesNat := toCecCtx_toBytes_len s
  refine ⟨(toCecCtx s).toBytes ++ tailBs, by simp [hlen, hcap], ?_⟩
  rcases sep_iff.mp hm with ⟨mlr, mr, hun, hdisj, hmlr, hr⟩
  rcases sep_iff.mp hmlr with ⟨ml, mm, hun1, hdisj1, hl, hmm⟩
  have h1 : (bytesMem cx (toCecCtx s).toBytes ⋆
      bytesMem (cx + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m :=
    sep_iff.mpr ⟨mlr, mr, hun, hdisj,
      sep_iff.mpr ⟨ml, mm, hun1, hdisj1, cecCtxMem_to_bytesMem hl, hmm⟩, hr⟩
  rwa [bytesMem_join (by rw [hlen])] at h1

private theorem foldl_stepVal_getElem?_lt (nodes : Array (UInt32 × UInt32)) (acc : Array Bool)
    (i : Nat) (hi : i < acc.size) :
    (nodes.foldl Aig.stepVal acc)[i]? = acc[i]? := by
  rw [← Array.foldl_toList]
  induction nodes.toList generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (Aig.stepVal acc g).size := by
      unfold Aig.stepVal; rw [Array.size_push]; omega
    rw [ih (Aig.stepVal acc g) hlt]
    unfold Aig.stepVal
    rw [Array.getElem?_push_lt hi, (Array.getElem?_eq_getElem hi).symm]

private theorem array_getD_eq_getElem?_getD {α : Type} (a : Array α) (n : Nat) (d : α) :
    a.getD n d = (a[n]?).getD d := by
  by_cases h : n < a.size <;> simp [Array.getD, h]

/-- Two AIGs with the same atom count agree on every node index `n ≤ g₁.A`. -/
public theorem evalNode_eq_of_le_A {g₁ g₂ : Aig} (hA : g₁.A = g₂.A) (ρ : Nat → Bool)
    {n : Nat} (hn : n ≤ g₁.A) : g₁.evalNode ρ n = g₂.evalNode ρ n := by
  unfold Aig.evalNode Aig.evalNodes
  rw [array_getD_eq_getElem?_getD, array_getD_eq_getElem?_getD]
  have hs₁ : n < (Aig.initVals g₁.A ρ).size := by
    unfold Aig.initVals; rw [Array.size_ofFn]; omega
  have hs₂ : n < (Aig.initVals g₂.A ρ).size := by
    unfold Aig.initVals; rw [Array.size_ofFn]; omega
  rw [foldl_stepVal_getElem?_lt g₁.nodes _ n hs₁,
    foldl_stepVal_getElem?_lt g₂.nodes _ n hs₂, hA]

private theorem list_map_toArray_getD {xs : List (BitVec 32)} {i : Nat} {v : BitVec 32}
    (hv : xs[i]? = some v) :
    (xs.map UInt32.ofBitVec).toArray.getD i 0 = UInt32.ofBitVec v := by
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hv).1
  have hget := (List.getElem?_eq_some_iff.mp hv).2
  simp [Array.getD, hi, hget]

/-- Initial `SubstOk` invariant produced by `cec_init_tables` before executing hints. -/
public theorem substOk_init {s : CecCtxState} {origW : List (BitVec 64)}
    {newW : List (BitVec 64)} {sub : List (BitVec 32)} {orig : Aig}
    (horig : OrigAigInv s origW orig)
    (hnew : NewAigInv s newW { A := s.n_pi.toNat, nodes := #[] })
    (hsub : SubstInv s sub) (hcur : s.cur.toNat = s.n_pi.toNat + 1) :
    SubstOk orig { A := s.n_pi.toNat, nodes := #[] } (sub.map UInt32.ofBitVec).toArray
      s.cur.toNat := by
  let emptyNg : Aig := { A := s.n_pi.toNat, nodes := #[] }
  rcases horig with ⟨hwfO, hpiO, holO, hmaxO, _⟩
  rcases hnew with ⟨hwfN, hpiN, hnlN, _⟩
  rcases hsub with ⟨hsubLen, _, _, hsub0, hsubPi, hsubBd⟩
  have hnl0 : s.new_len.toNat = s.n_pi.toNat + 1 := by
    change s.new_len.toNat = s.n_pi.toNat + 1 + (#[] : Array _).size at hnlN
    simpa using hnlN
  have hszN : emptyNg.nodes.size = 0 := rfl
  refine ⟨hwfO, hwfN, hpiO, by omega, by omega, by simp [hsubLen, holO], ?_, ?_⟩
  · intro n hn
    obtain ⟨v, hv, hlt⟩ := hsubBd n hn
    rw [list_map_toArray_getD hv, UInt32.toNat_shiftRight,
      show (1 : UInt32).toNat = 1 from rfl, show 1 % 32 = 1 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
    change v.toNat / 2 < emptyNg.A + 1 + emptyNg.nodes.size
    rw [hszN]; dsimp only [emptyNg]; omega
  · intro n hn ρ
    have hnLe : n ≤ s.n_pi.toNat := by omega
    cases n with
    | zero =>
      rw [list_map_toArray_getD hsub0, show UInt32.ofBitVec 0#32 = 0 from rfl,
        show UInt32.ofNat (2 * 0) = 0 from rfl, Aig.evalLit_zero, Aig.evalLit_zero]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hv := hsubPi (k + 1) hk1 hnLe
      rw [list_map_toArray_getD hv, show UInt32.ofBitVec (BitVec.ofNat 32 (2 * (k + 1))) =
        UInt32.ofNat (2 * (k + 1)) from rfl]
      unfold Aig.evalLit
      have h2lt : 2 * (k + 1) < 2 ^ 32 := by have := hmaxO; unfold cecMaxNodesNat at *; omega
      have hdiv : (UInt32.ofNat (2 * (k + 1)) >>> 1).toNat = k + 1 := by
        rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
          show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one,
          UInt32.toNat_ofNat', Nat.mod_eq_of_lt h2lt]
        omega
      rw [hdiv]
      exact congrArg (· ^^ _) (evalNode_eq_of_le_A hpiO ρ hnLe)

/-! ## 3. `CEC2` Header Decoding & Post-Kitten Model Preservation -/

/-- Little-endian 32-bit read congruence between `rd32LE` and `rd32At`. -/
public theorem rd32LE_eq_rd32At (bs : List UInt8) {off : Nat} (h : off + 4 ≤ bs.length) :
    rd32LE bs off = some (rd32At bs off, off + 4) := by
  have h0 : bs[off]?.getD 0 = bs[off] := by
    simp [List.getElem?_eq_getElem (by omega : off < bs.length)]
  have h1 : bs[off + 1]?.getD 0 = bs[off + 1] := by
    simp [List.getElem?_eq_getElem (by omega : off + 1 < bs.length)]
  have h2 : bs[off + 2]?.getD 0 = bs[off + 2] := by
    simp [List.getElem?_eq_getElem (by omega : off + 2 < bs.length)]
  have h3 : bs[off + 3]?.getD 0 = bs[off + 3] := by
    simp [List.getElem?_eq_getElem (by omega : off + 3 < bs.length)]
  simp [rd32LE, h, rd32At, h0, h1, h2, h3]

/-- Decode the 5-word `CEC2` problem header via `rd32List bs 5 0 #[]`. -/
public theorem rd32List_five (bs : List UInt8) (h20 : 20 ≤ bs.length) :
    rd32List bs 5 0 #[] =
      some (#[rd32At bs 0, rd32At bs 4, rd32At bs 8, rd32At bs 12, rd32At bs 16], 20) := by
  have e0 : rd32LE bs 0 = some (rd32At bs 0, 4) := rd32LE_eq_rd32At bs (by omega)
  have e1 : rd32LE bs 4 = some (rd32At bs 4, 8) := rd32LE_eq_rd32At bs (by omega)
  have e2 : rd32LE bs 8 = some (rd32At bs 8, 12) := rd32LE_eq_rd32At bs (by omega)
  have e3 : rd32LE bs 12 = some (rd32At bs 12, 16) := rd32LE_eq_rd32At bs (by omega)
  have e4 : rd32LE bs 16 = some (rd32At bs 16, 20) := rd32LE_eq_rd32At bs (by omega)
  simp [rd32List, e0, e1, e2, e3, e4]

/-- `CecModelInv` is preserved when `cec_init_kitten` updates `kissat_hdr`/`kitten_*` & `dimBs`. -/
public theorem cecModelInv_of_kitten {s s' : CecCtxState} {b : CecBufs} {dimBs' : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    (hmod : CecModelInv s b orig ng outs) (hdim : dimBs'.length = s.dimacs_cap.toNat)
    (hs' :
      s' = { s with
        kissat_hdr := s'.kissat_hdr
        kitten_ok := s'.kitten_ok
        kitten_max_v := s'.kitten_max_v }) :
    CecModelInv s' { b with dimBs := dimBs' } orig ng outs := by
  rcases hmod with ⟨hlay, horig, hnew, hht, hsub, hout, hn2l⟩
  have hlayC := hlay
  rcases hlayC with ⟨_, _, _, _, hsubPadL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hOrigL, hNewL, hSubL, hHtL, hOutL, hN2lL, hL2nL, hConeL, hLitsL, _⟩
  have heq := hs'
  have hw := congrArg CecCtxState.work_base heq
  have hwe := congrArg CecCtxState.work_end heq
  have hol := congrArg CecCtxState.orig_len heq
  have hnc := congrArg CecCtxState.new_cap heq
  have hhc := congrArg CecCtxState.ht_cap heq
  have hdc := congrArg CecCtxState.dimacs_cap heq
  have hno := congrArg CecCtxState.n_out heq
  have hoa := congrArg CecCtxState.orig_aig heq
  have hna := congrArg CecCtxState.new_aig heq
  have hsu := congrArg CecCtxState.subst heq
  have hh := congrArg CecCtxState.ht heq
  have hou := congrArg CecCtxState.out_pairs heq
  have hn2 := congrArg CecCtxState.node_to_local heq
  have hl2 := congrArg CecCtxState.local_to_node heq
  have hcb := congrArg CecCtxState.cone_buf heq
  have hlb := congrArg CecCtxState.lits_buf heq
  have hdb := congrArg CecCtxState.dimacs_buf heq
  have hsw := congrArg CecCtxState.sub_work heq
  have hpi : s'.n_pi = s.n_pi := by simpa using congrArg CecCtxState.n_pi heq
  have hnl : s'.new_len = s.new_len := by simpa using congrArg CecCtxState.new_len heq
  have hcu : s'.cur = s.cur := by simpa using congrArg CecCtxState.cur heq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cecLayoutInv_of_eq hlay hw hwe hol hnc hhc hdc hno hoa hna hsu hh hou hn2 hl2 hcb hlb
      hdb hsw (by rw [hol]; exact hOrigL) (by rw [hnc]; exact hNewL)
      (by rw [hol]; exact hSubL) (by rw [hol]; exact hsubPadL)
      (by rw [hhc]; exact hHtL) (by rw [hno]; exact hOutL)
      (by rw [hnc]; exact hN2lL) (by rw [hnc]; exact hL2nL)
      (by rw [hnc]; exact hConeL) hLitsL (by rw [hdc]; exact hdim)
  · rcases horig with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, by rw [hpi]; exact h2, by rw [hol]; exact h3, by rw [hol]; exact h4,
      by rw [hol]; exact h5, fun i hi1 hi2 => by rw [hol] at hi2; exact h6 i hi1 hi2⟩
  · rcases hnew with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, by rw [hpi]; exact h2, by rw [hnl]; exact h3, by rw [hnl, hnc]; exact h4,
      by rw [hnc]; exact h5, by rw [hnc]; exact h6, fun i hi1 hi2 => by
        rw [hnl] at hi2; exact h7 i hi1 hi2⟩
  · rcases hht with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨by rw [hhc]; exact h1, by rw [hhc]; exact h2, by rw [hhc]; exact h3,
      by rw [hhc]; exact h4, by rw [hhc, hnc]; exact h5,
      fun sl hsl => by rw [hhc] at hsl; rw [hpi, hnl]; exact h6 sl hsl,
      fun i j hi hj => by rw [hhc] at hi hj; exact h7 i j hi hj,
      fun nid hnid1 hnid2 => by
        rw [hpi] at hnid1; rw [hnl] at hnid2; rw [hhc]; exact h8 nid hnid1 hnid2,
      fun sl idx hsl => by rw [hhc] at hsl; rw [hhc]; exact h9 sl idx hsl⟩
  · rcases hsub with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by rw [hol]; exact h1, by rw [hpi, hcu]; exact h2, by rw [hcu, hol]; exact h3, h4,
      fun i hi1 hi2 => by rw [hpi] at hi2; exact h5 i hi1 hi2,
      fun i hi => by
        rw [hcu] at hi; obtain ⟨v, hv, hlt⟩ := h6 i hi; exact ⟨v, hv, by rw [hnl]; exact hlt⟩⟩
  · rcases hout with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by rw [hno]; exact h1, by rw [hno]; exact h2, by rw [hno]; exact h3,
      by rw [hno]; exact h4, fun j hj => by
        rw [hno] at hj
        obtain ⟨p, hp1, hp2, hp3, hp4⟩ := h5 j hj
        exact ⟨p, hp1, hp2, by rw [hol]; exact hp3, by rw [hol]; exact hp4⟩⟩
  · rw [hnc]; exact hn2l

end LeanQbe.T.Examples.Cec.Proofs.Driver

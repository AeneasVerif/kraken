/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_check_equiv_sim
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_map_cut_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_chunk
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Cec.Src.ConeSim
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_check_equiv_sim` (`Cec.Proofs.ConeSim.cec_check_equiv_sim`)

Proves `cec_check_equiv_sim_wp` against `cecCheckEquivSimSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSim

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Src.ConeSim
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem bv32_add1_lt_sim {c n : BitVec 32} (h : c.toNat < n.toNat) :
    (c + 1).toNat = c.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem bv32_eq_one_of_le1_ne0 {f : BitVec 32} (hle : f.toNat ≤ 1) (hne : ¬ f = 0#32) :
    f = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  have hne0 : f.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
  change f.toNat = 1; omega

private theorem sim_nv64_toNat {nCut nCone : BitVec 32} (hcut : nCut.toNat ≤ 12) :
    (1#64 + nCut.zeroExtend 64 + nCone.zeroExtend 64).toNat = 1 + nCut.toNat + nCone.toNat := by
  have h1 := nCone.isLt
  have h2 := nCut.isLt
  have hA : (nCut.zeroExtend 64).toNat = nCut.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans h2 (by decide))]
  have hB : (nCone.zeroExtend 64).toNat = nCone.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))]
  rw [BitVec.toNat_add, BitVec.toNat_add, hA, hB, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem sim_nv_bound {nCut nCone newLen : BitVec 32} (hcut : nCut.toNat ≤ 12)
    (hnot : ¬ newLen.toNat % 2 ^ 64 <
      (BitVec.toNat (1 : BitVec 64) + nCut.toNat + nCone.toNat) % 2 ^ 64) :
    1 + nCut.toNat + nCone.toNat ≤ newLen.toNat := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have := newLen.isLt; have := nCone.isLt
  rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot
  exact Nat.le_of_not_lt hnot

private theorem sim_dim_need {nCut nCone dimCap : BitVec 32} (hcut : nCut.toNat ≤ 12)
    (hnot : ¬ dimCap.toNat % 2 ^ 64 <
      (BitVec.toNat (1 : BitVec 64) + nCut.toNat + nCone.toNat) % 2 ^ 64 *
        BitVec.toNat (8 : BitVec 64) % 2 ^ 64) :
    8 * (1 + nCut.toNat + nCone.toNat) ≤ dimCap.toNat := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have := dimCap.isLt; have := nCone.isLt
  rw [h1, h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hnot
  rw [Nat.mul_comm]
  exact Nat.le_of_not_lt hnot

private theorem agree_chunk_step {P : Nat → Prop} {c : Nat}
    (hagree : ∀ a < c * 64, P a)
    (hchunk : ∀ b < 64, P (c * 64 + b)) :
    ∀ a < (c + 1) * 64, P a := by
  intro a ha
  by_cases ha_old : a < c * 64
  · exact hagree a ha_old
  · have hb : a - c * 64 < 64 := by omega
    have heq : c * 64 + (a - c * 64) = a := by omega
    rw [← heq]; exact hchunk (a - c * 64) hb

private theorem substInv_of_hints_pos {s s1 : CecCtxState} {sub : List (BitVec 32)}
    (h : s1 = { s with hints_pos := s1.hints_pos }) (hi : SubstInv s sub) : SubstInv s1 sub := by
  rcases hi with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [h]; exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem coneSatBufsOk_of_hints_pos {s s1 : CecCtxState}
    {l2n cone l2n1 cone1 lits : List (BitVec 32)} {dimBs : List UInt8}
    (h : s1 = { s with hints_pos := s1.hints_pos }) (hb : ConeSatBufsOk s l2n cone lits dimBs)
    (hl : l2n1.length = s.new_cap.toNat) (hc : cone1.length = s.new_cap.toNat) :
    ConeSatBufsOk s1 l2n1 cone1 lits dimBs := by
  rw [h]; exact ⟨hl, hc, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩

private theorem simCutConeInv_of_hints_pos {s s1 : CecCtxState} {ng : Aig}
    {nCut nCone nv : Nat} {n2l1 l2n1 cone1 : List (BitVec 32)}
    (h : s1 = { s with hints_pos := s1.hints_pos })
    (hsim : SimCutConeInv s ng nCut nCone nv n2l1 l2n1 cone1) :
    SimCutConeInv s1 ng nCut nCone (1 + nCut + nCone) n2l1 l2n1 cone1 := by
  rcases hsim with ⟨hnv, hpm, hl2n0, hn2l0, hcb0, hok0⟩
  rw [h]; exact ⟨rfl, hnv ▸ hpm, hl2n0, hn2l0, hcb0, hok0⟩

private theorem coneSatMem_eq_of_hints_pos {s s1 : CecCtxState}
    (h : s1 = { s with hints_pos := s1.hints_pos })
    (newW : List (BitVec 64)) (n2l l2n cone lits : List (BitVec 32)) (dimBs : List UInt8) :
    coneSatMem s1 newW n2l l2n cone lits dimBs =
      (cecCtxMem s.work_base s1 ⋆ array64 s.new_aig newW ⋆
        array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
        array (t := i32) s.cone_buf cone ⋆ array (t := i32) s.lits_buf lits ⋆
        bytesMem s.dimacs_buf dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) := by
  unfold coneSatMem; rw [h]

private def simClearRest (s : CecCtxState) (newW : List (BitVec 64))
    (cone lits : List (BitVec 32)) (dimBs : List UInt8) (sub : List (BitVec 32))
    (hintsBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆
    array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R

private theorem cs_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem sim_pack_clear {s s1 : CecCtxState}
    (h : s1 = { s with hints_pos := s1.hints_pos })
    {newW : List (BitVec 64)} {n2l l2n cone lits sub : List (BitVec 32)}
    {dimBs hintsBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (coneSatMem s1 newW n2l l2n cone lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m) :
    (cecCtxMem s.work_base s1 ⋆ array (t := i32) s1.node_to_local n2l ⋆
      array (t := i32) s1.local_to_node l2n ⋆ simClearRest s newW cone lits dimBs sub hintsBs R)
      m := by
  rw [coneSatMem_eq_of_hints_pos h] at hm
  unfold simClearRest
  rw [show s1.node_to_local = s.node_to_local by rw [h],
    show s1.local_to_node = s.local_to_node by rw [h]]
  exact cs_sep_of_eq hm (by ac_rfl)

private theorem sim_unpack_clear {s s1 : CecCtxState}
    (h : s1 = { s with hints_pos := s1.hints_pos })
    {newW : List (BitVec 64)} {n2l l2n cone lits sub : List (BitVec 32)}
    {dimBs hintsBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cecCtxMem s.work_base s1 ⋆ array (t := i32) s1.node_to_local n2l ⋆
      array (t := i32) s1.local_to_node l2n ⋆ simClearRest s newW cone lits dimBs sub hintsBs R)
      m) :
    (coneSatMem s1 newW n2l l2n cone lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m := by
  rw [coneSatMem_eq_of_hints_pos h]
  unfold simClearRest at hm
  rw [show s1.node_to_local = s.node_to_local by rw [h],
    show s1.local_to_node = s.local_to_node by rw [h]] at hm
  exact cs_sep_of_eq hm (by ac_rfl)

private def simChunkRest (s : CecCtxState) (l2n lits sub : List (BitVec 32))
    (hintsBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.lits_buf lits ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R

private theorem sim_pack_chunk {s s1 : CecCtxState}
    (h : s1 = { s with hints_pos := s1.hints_pos })
    {newW : List (BitVec 64)} {n2l l2n cone lits sub : List (BitVec 32)}
    {dimBs hintsBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (coneSatMem s1 newW n2l l2n cone lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m) :
    (cecCtxMem s.work_base s1 ⋆ array64 s1.new_aig newW ⋆
      array (t := i32) s1.node_to_local n2l ⋆ array (t := i32) s1.cone_buf cone ⋆
      bytesMem s1.dimacs_buf dimBs ⋆ simChunkRest s l2n lits sub hintsBs R) m := by
  rw [coneSatMem_eq_of_hints_pos h] at hm
  unfold simChunkRest
  rw [show s1.new_aig = s.new_aig by rw [h],
    show s1.node_to_local = s.node_to_local by rw [h],
    show s1.cone_buf = s.cone_buf by rw [h],
    show s1.dimacs_buf = s.dimacs_buf by rw [h]]
  exact cs_sep_of_eq hm (by ac_rfl)

private theorem sim_unpack_chunk {s s1 : CecCtxState}
    (h : s1 = { s with hints_pos := s1.hints_pos })
    {newW : List (BitVec 64)} {n2l l2n cone lits sub : List (BitVec 32)}
    {dimBs hintsBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cecCtxMem s.work_base s1 ⋆ array64 s1.new_aig newW ⋆
      array (t := i32) s1.node_to_local n2l ⋆ array (t := i32) s1.cone_buf cone ⋆
      bytesMem s1.dimacs_buf dimBs ⋆ simChunkRest s l2n lits sub hintsBs R) m) :
    (coneSatMem s1 newW n2l l2n cone lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m := by
  rw [coneSatMem_eq_of_hints_pos h]
  unfold simChunkRest at hm
  rw [show s1.new_aig = s.new_aig by rw [h],
    show s1.node_to_local = s.node_to_local by rw [h],
    show s1.cone_buf = s.cone_buf by rw [h],
    show s1.dimacs_buf = s.dimacs_buf by rw [h]] at hm
  exact cs_sep_of_eq hm (by ac_rfl)

private def simOtherMem (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone lits : List (BitVec 32)) (dimBs hintsBs : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
    array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
    array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    bytesMem s.hints_ptr hintsBs ⋆ R

private def simN2lRest (s : CecCtxState) (newW : List (BitVec 64))
    (l2n cone lits sub : List (BitVec 32)) (dimBs hintsBs : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.local_to_node l2n ⋆
    array (t := i32) s.cone_buf cone ⋆ array (t := i32) s.lits_buf lits ⋆
    bytesMem s.dimacs_buf dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R

private theorem bv32_xor_and1_ushr1_lt_sim {w o : BitVec 32} {n : Nat}
    (hw : w.toNat / 2 < n) : ((w ^^^ (o &&& 1#32)) >>> 1).toNat < n := by
  have h1 : ((w ^^^ (o &&& 1#32)) >>> 1) = (w >>> 1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases hlt : i + 1 < 32 <;> simp [BitVec.getLsbD_ushiftRight]
  rw [h1]
  change (w >>> (1 : Nat)).toNat < n
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  exact hw

private theorem nChunks_pow2_le6 {nCut : BitVec 32} (hle : nCut.toNat ≤ 6) :
    2 ^ nCut.toNat ≤ (1#32).toNat * 64 := by
  have h6 : 2 ^ nCut.toNat ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hle
  rw [show (2 : Nat) ^ 6 = 64 by decide] at h6
  rw [show (1#32 : BitVec 32).toNat = 1 from rfl]
  omega

private theorem nChunks_pow2_gt6 {nCut : BitVec 32} (hcut : nCut.toNat ≤ 12)
    (hgt : ¬ nCut.toNat ≤ 6) :
    2 ^ nCut.toNat ≤ ((1 : BitVec 32) <<< ((nCut - 6).toNat % 32)).toNat * 64 := by
  have hsub : (nCut - 6).toNat = nCut.toNat - 6 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 6 ≤ nCut.toNat; omega))]; rfl
  have hmod : (nCut - 6).toNat % 32 = nCut.toNat - 6 := by omega
  rw [hmod, BitVec.toNat_shiftLeft, show (1 : BitVec 32).toNat = 1 from rfl, Nat.shiftLeft_eq]
  have hpow : 2 ^ (nCut.toNat - 6) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show (2 : Nat) ^ 6 = 64 by decide] at hpow
  rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega), show 64 = 2 ^ 6 by decide, ← Nat.pow_add,
    show nCut.toNat - 6 + 6 = nCut.toNat by omega]
  exact Nat.le_refl _

private theorem wp_sim_chunks_tail {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hChunk : Γ.Has "cec_sim_chunk" cecSimChunkSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (target refLit flags nCut nCone lhs rwLit nv : BitVec 32)
    (s s1 : CecCtxState) (newW : List (BitVec 64))
    (sub n2l1 l2n1 cone1 lits : List (BitVec 32))
    (dimBs hintsBs : List UInt8) (orig ng : Aig)
    (R : Mem 64 → Prop) (m1 : Mem 64)
    (htGt : s.n_pi.toNat < target.toNat)
    (htLt : target.toNat < s.cur.toNat)
    (hcut : nCut.toNat ≤ cecSimMaxCutNat)
    (hnvBound : 1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat)
    (hdimNeed : 8 * (1 + nCut.toNat + nCone.toNat) ≤ s.dimacs_cap.toNat)
    (hlhsEq : sub[target.toNat]? = some lhs)
    (hlhsLt : (lhs >>> 1).toNat < s.new_len.toNat)
    (hrwLt : (rwLit >>> 1).toNat < s.new_len.toNat)
    (hflg : (flags = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
      (flags = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat))
    (haig : NewAigInv s newW ng)
    (hsubInv : SubstInv s sub)
    (hsok : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (hbufs1 : ConeSatBufsOk s1 l2n1 cone1 lits dimBs)
    (hs1Eq : s1 = { s with hints_pos := s1.hints_pos })
    (hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs)
    (hsim : SimCutConeInv s ng nCut.toNat nCone.toNat nv.toNat n2l1 l2n1 cone1)
    (hvl : ∃ vl, n2l1[(lhs >>> 1).toNat]? = some vl ∧ vl ≠ cecNone32)
    (hvr : ∃ vr, n2l1[(rwLit >>> 1).toNat]? = some vr ∧ vr ≠ cecNone32)
    (hm1 : (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m1)
    (hQ : ∀ (ok : Bool) (s' : CecCtxState)
      (sub' n2l' l2n' cone' : List (BitVec 32)) (dimBs' : List UInt8) m',
      s' = { s with hints_pos := s'.hints_pos } →
      SubstInv s' sub' →
      SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat →
      LocalClearInv s.new_cap.toNat n2l' →
      ConeSatBufsOk s' l2n' cone' lits dimBs' →
      StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
      (coneSatMem s' newW n2l' l2n' cone' lits dimBs' ⋆
        array (t := i32) s.subst sub' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
      (ok = true →
        s.n_pi.toNat < target.toNat ∧ target.toNat < s.cur.toNat ∧
        nCut.toNat ≤ cecSimMaxCutNat ∧
        ((flags = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
         (flags = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat)) ∧
        ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone') →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun (_J_1, ()) => Blocks.cons
          (fun (p_12, ()) =>
            Expr.group (sig := [[i32]])
              (fun (J_2, ()) => Blocks.cons
                (fun (p_13, ()) =>
                  Expr.let_ ⟨OpCode.cmp .ult i32 .bool rfl,
                    (Arg.var p_13, Arg.var p_12, ())⟩ fun p_14 =>
                  Expr.jnz (Arg.var (t := .bool) p_14.1)
                    (Expr.call (rs := [.bool])
                      (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool])
                      "cec_sim_chunk"
                      (Arg.var s.work_base, Arg.var lhs, Arg.var rwLit,
                        Arg.var nCut, Arg.var nCone, Arg.var p_13, ()) fun p_15 =>
                      Expr.jnz (Arg.var (t := .bool) p_15.1)
                        (Expr.let_ ⟨OpCode.add i32, (Arg.var p_13, Arg.imm (t := i32) 1, ())⟩
                          fun p => Expr.jump J_2 (Arg.var p.1, ()))
                        (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [])
                          "cec_clear_local" (Arg.var s.work_base, Arg.var nv, ()) fun _ =>
                          Expr.ret (Arg.imm (t := .bool) false, ())))
                    (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [])
                      "cec_clear_local" (Arg.var s.work_base, Arg.var nv, ()) fun _ =>
                      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var target, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 4, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var s.subst, Arg.var p.1, ())⟩ fun p =>
                      Expr.store (t := i32) (Arg.var rwLit) (Arg.var p.1)
                        (Expr.ret (Arg.imm (t := .bool) true, ()))))
                Blocks.nil)
              fun (J_2, ()) => Expr.jump J_2 (Arg.imm (t := i32) 0, ()))
          Blocks.nil)
        fun (J_1, ()) =>
          Expr.let_ ⟨OpCode.cmp .ule i32 .bool rfl,
            (Arg.var nCut, Arg.imm (t := i32) 6, ())⟩ fun p_10 =>
          Expr.jnz (Arg.var (t := .bool) p_10.1)
            (Expr.jump J_1 (Arg.imm (t := i32) 1, ()))
            (Expr.let_ ⟨OpCode.sub i32, (Arg.var nCut, Arg.imm (t := i32) 6, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.shl i32, (Arg.imm (t := i32) 1, Arg.var p.1, ())⟩ fun p_11 =>
              Expr.jump J_1 (Arg.var p_11.1, ()))) m1 := by
  have hs1_nl : s1.new_len = s.new_len := by rw [hs1Eq]
  have hs1_nc : s1.new_cap = s.new_cap := by rw [hs1Eq]
  have hs1_dc : s1.dimacs_cap = s.dimacs_cap := by rw [hs1Eq]
  have hs1_cur : s1.cur = s.cur := by rw [hs1Eq]
  have hs1_subInv : SubstInv s1 sub := substInv_of_hints_pos hs1Eq hsubInv
  have hs1_sok : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s1.cur.toNat := by
    rw [hs1_cur]; exact hsok
  have hs1_aig : NewAigInv s1 newW ng := by rw [hs1Eq]; exact haig
  have hpm1 : ConePartialMap s1.new_len.toNat s1.new_cap.toNat nv.toNat n2l1 l2n1 := by
    rw [hs1_nl, hs1_nc]; exact hsim.2.1
  have haig1_nv : SimCutConeInv s1 ng nCut.toNat nCone.toNat (1 + nCut.toNat + nCone.toNat)
      n2l1 l2n1 cone1 := simCutConeInv_of_hints_pos hs1Eq hsim
  refine wp_join_group (ts := [i32])
    (fun (nChunks, ()) ml =>
      2 ^ nCut.toNat ≤ nChunks.toNat * 64 ∧ ml = m1)
    (fun J_1 (nChunks, ()) ml ⟨hpow, hml_eq⟩ => by
      symm at hml_eq; subst hml_eq
      simp only [Blocks.get]
      sym =>
        fsteps_nogrp
        tactic =>
          refine wp_loop_inv (ts := [i32])
            (fun (c, ()) ml =>
              ∃ dimBsL : List UInt8,
                c.toNat ≤ nChunks.toNat ∧
                ConeSatBufsOk s1 l2n1 cone1 lits dimBsL ∧
                (∀ a, a < c.toNat * 64 →
                  evalSimLit ng n2l1 l2n1 nCut.toNat a (UInt32.ofBitVec lhs) =
                    evalSimLit ng n2l1 l2n1 nCut.toNat a (UInt32.ofBitVec rwLit)) ∧
                (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBsL ⋆
                  array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) ml)
            (fun (c, ()) _ => nChunks.toNat - c.toNat)
            (fun J_2 _ => by
              sym =>
                fsteps
                tactic =>
                  exact ⟨dimBs, Nat.zero_le _, hbufs1, fun a ha => by exfalso; simp at ha, hm1⟩)
            (fun J_2 (c, ()) ml ⟨dimBsL, hcLe, hbufsL, hagree, hml⟩ ih => by
              simp only [Blocks.get]
              have hclearFail : ∀ dimBsF mF,
                  ConeSatBufsOk s1 l2n1 cone1 lits dimBsF →
                  (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBsF ⋆
                    array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) mF →
                  wp Γ Q X
                    (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [])
                      "cec_clear_local" (Arg.var s.work_base, Arg.var nv, ()) fun _ =>
                      Expr.ret (Arg.imm (t := .bool) false, ())) mF := by
                intro dimBsF mF hbufsF hmF
                apply wp_call_of_spec; apply hClear
                dsimp only [vals, Arg.val]
                have hclr_pre := sim_pack_clear hs1Eq hmF
                refine ⟨s1, n2l1, l2n1, _, hpm1, hclr_pre, ?_⟩
                intro n2l' m' hclr' hm'
                sym =>
                  fsteps
                  tactic =>
                    exact hQ false s1 sub n2l' l2n1 cone1 dimBsF m' hs1Eq hs1_subInv hs1_sok
                      (by rwa [← hs1_nc]) hbufsF hstr1 (sim_unpack_clear hs1Eq hm')
                      (fun h => by cases h)
              sym =>
                fsteps
                · tactic =>
                    have hcLt : c.toNat < nChunks.toNat := ‹c.toNat < nChunks.toNat›
                    have hm_ch := sim_pack_chunk hs1Eq hml
                    apply wp_call_of_spec; apply hChunk
                    dsimp only [vals, Arg.val]
                    have hdimLenL : dimBsL.length = s1.dimacs_cap.toNat := hbufsL.2.2.2.2.2.1
                    have hdimFitL : dimBsL.length ≤ 2 ^ 64 := by
                      rw [hdimLenL]
                      exact Nat.le_trans (Nat.le_of_lt s1.dimacs_cap.isLt) (by decide)
                    have hdimWrapL : s1.dimacs_buf.toNat + dimBsL.length < 2 ^ 64 := by
                      rw [hdimLenL]; exact hbufsL.2.2.2.2.1
                    refine ⟨s1, newW, n2l1, l2n1, cone1, dimBsL, ng, _,
                      hcut, by rw [hs1_nl]; exact hnvBound,
                      by rw [hdimLenL, hs1_dc]; exact hdimNeed,
                      hdimFitL, hdimWrapL, by rw [hs1_nl]; exact hlhsLt,
                      by rw [hs1_nl]; exact hrwLt, hs1_aig, haig1_nv, hvl, hvr, hm_ch, ?_⟩
                    intro okCh dimBs' m' hdim' hm' hch_ok
                    have hbufs' : ConeSatBufsOk s1 l2n1 cone1 lits dimBs' :=
                      ⟨hbufsL.1, hbufsL.2.1, hbufsL.2.2.1, hbufsL.2.2.2.1,
                        hbufsL.2.2.2.2.1, hdim'.trans hdimLenL, hbufsL.2.2.2.2.2.2⟩
                    have hm'_sat := sim_unpack_chunk hs1Eq hm'
                    sym =>
                      fsteps
                      · tactic =>
                          rw [bv32_add1_lt_sim hcLt]
                          exact Nat.sub_succ_lt_self nChunks.toNat c.toNat hcLt
                      · tactic =>
                          have hc1 : (c + 1).toNat = c.toNat + 1 := bv32_add1_lt_sim hcLt
                          refine ⟨dimBs', by rw [hc1]; exact Nat.succ_le_of_lt hcLt, hbufs', ?_,
                            hm'_sat⟩
                          rw [hc1]
                          exact agree_chunk_step hagree (hch_ok ‹okCh = true›)
                      · tactic => exact hclearFail dimBs' m' hbufs' hm'_sat
                · tactic =>
                    have hcEq : c.toNat = nChunks.toNat :=
                      Nat.le_antisymm hcLe (Nat.le_of_not_lt ‹¬ c.toNat < nChunks.toNat›)
                    rw [hcEq] at hagree
                    have hall : ∀ a, a < 2 ^ nCut.toNat →
                        evalSimLit ng n2l1 l2n1 nCut.toNat a (UInt32.ofBitVec lhs) =
                          evalSimLit ng n2l1 l2n1 nCut.toNat a (UInt32.ofBitVec rwLit) :=
                      fun a ha => hagree a (Nat.lt_of_lt_of_le ha hpow)
                    have heq_ng : ∀ ρ : Nat → Bool,
                        ng.evalLit ρ (UInt32.ofBitVec lhs) =
                          ng.evalLit ρ (UInt32.ofBitVec rwLit) := fun ρ => by
                      rcases hvl with ⟨vl, hvlEq, hvlNe⟩
                      rcases hvr with ⟨vr, hvrEq, hvrNe⟩
                      have hvlN2l : (lhs >>> 1).toNat < s.new_cap.toNat := by
                        rw [← hsim.2.1.1]; exact (List.getElem?_eq_some_iff.mp hvlEq).1
                      have hvrN2l : (rwLit >>> 1).toNat < s.new_cap.toNat := by
                        rw [← hsim.2.1.1]; exact (List.getElem?_eq_some_iff.mp hvrEq).1
                      have hvlLt : vl.toNat < 1 + nCut.toNat + nCone.toNat := by
                        rw [← hsim.1]
                        exact conePartialMap_lookup_v_lt hsim.2.1 s.new_cap.isLt hvlN2l hvlEq hvlNe
                      have hvrLt : vr.toNat < 1 + nCut.toNat + nCone.toNat := by
                        rw [← hsim.1]
                        exact conePartialMap_lookup_v_lt hsim.2.1 s.new_cap.isLt hvrN2l hvrEq hvrNe
                      exact cut_sim_sound hsim.2.2.2.2.2 hvlEq hvlLt hvrEq hvrLt hall ρ
                    apply wp_call_of_spec; apply hClear
                    dsimp only [vals, Arg.val]
                    have hclr_pre := sim_pack_clear hs1Eq hml
                    refine ⟨s1, n2l1, l2n1, _, hpm1, hclr_pre, ?_⟩
                    intro n2l' m' hclr' hm'
                    have htSub : target.toNat < sub.length :=
                      hsubInv.1 ▸ Nat.lt_of_lt_of_le htLt hsubInv.2.2.1
                    have hm'_st : (array (t := i32) s.subst sub ⋆
                        (coneSatMem s1 newW n2l' l2n1 cone1 lits dimBsL ⋆
                          bytesMem s.hints_ptr hintsBs ⋆ R)) m' := by
                      have hTmp := sim_unpack_clear hs1Eq hm'
                      exact cs_sep_of_eq hTmp (by ac_rfl)
                    clear hm'
                    sym =>
                      fsteps
                      tactic =>
                        rename_i m_f pk hpk _ hm_f
                        rw [hpk] at hm_f
                        have hs1_subInv' :=
                          substInv_set_target_sim hs1Eq hsubInv htGt htLt hrwLt
                        have hs1_sok' : SubstOk orig ng
                            ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray
                            s1.cur.toNat := by
                          rw [hs1_cur]
                          exact substOk_set_target_sim haig hsok hsubInv.2.2.1 hsubInv.1 htLt
                            hlhsEq hrwLt heq_ng
                        have hm_ret : (coneSatMem s1 newW n2l' l2n1 cone1 lits dimBsL ⋆
                            array (t := i32) s.subst (sub.set target.toNat rwLit) ⋆
                            bytesMem s.hints_ptr hintsBs ⋆ R) m_f :=
                          cs_sep_of_eq hm_f (by ac_rfl)
                        exact hQ true s1 (sub.set target.toNat rwLit) n2l' l2n1 cone1 dimBsL m_f
                          hs1Eq hs1_subInv' hs1_sok' (by rwa [← hs1_nc]) hbufsL hstr1 hm_ret
                          (fun _ => ⟨htGt, htLt, hcut, hflg, hsim.2.2.2.2.1⟩)))
    (fun J_1 _ => by
      sym =>
        fsteps
        · tactic =>
            exact ⟨nChunks_pow2_le6 ‹nCut.toNat ≤ 6›, rfl⟩
        · tactic =>
            exact ⟨nChunks_pow2_gt6 (by unfold cecSimMaxCutNat at hcut; exact hcut)
              ‹¬ nCut.toNat ≤ 6›, rfl⟩)

/-- WP soundness proof for `cec_check_equiv_sim` against `cecCheckEquivSimSpec`. -/
public theorem cec_check_equiv_sim_wp (Γ : Env)
    (hSubstLit : Γ.Has "cec_subst_lit" cecSubstLitSpec)
    (hMap : Γ.Has "cec_sim_map_cut_cone" cecSimMapCutConeSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (hChunk : Γ.Has "cec_sim_chunk" cecSimChunkSpec) :
    ∀ xs m Q X, cecCheckEquivSimSpec xs m Q X →
      Func.wp Γ cec_check_equiv_sim_body xs m Q X := by
  rintro ⟨cxPtr, target, refLit, flags, nCut, nCone, ⟨⟩⟩ m Q X
    ⟨s, newW, sub, n2l, l2n, cone, lits, dimBs, hintsBs, orig, ng, R,
      hcx, haig, hsubInv, hsok, hclr, hbufs, hstr, hm, hQ⟩
  subst hcx
  have hFail : Q (false, ()) m :=
    hQ false s sub n2l l2n cone dimBs m rfl hsubInv hsok hclr hbufs hstr hm
      (fun h => False.elim (Bool.noConfusion h))
  have hm_at : (Eq ((toCecCtx s).toBytes.At s.work_base) ⋆ array (t := i32) s.subst sub ⋆
      simOtherMem s newW n2l l2n cone lits dimBs hintsBs R) m := by
    unfold coneSatMem at hm; rw [cecCtxMem_eq_At] at hm; unfold simOtherMem
    exact cs_sep_of_eq hm (by ac_rfl)
  clear hm
  unfold Func.wp cec_check_equiv_sim_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic =>
        have hflLe : flags.toNat ≤ 1 := Nat.le_of_not_lt ‹¬ 1 < flags.toNat›
        have htGt : s.n_pi.toNat < target.toNat := Nat.lt_of_not_le ‹¬ target.toNat ≤ s.n_pi.toNat›
        have htLt : target.toNat < s.cur.toNat := Nat.lt_of_not_le ‹¬ s.cur.toNat ≤ target.toNat›
        have hcut : nCut.toNat ≤ cecSimMaxCutNat := Nat.le_of_not_lt ‹¬ 12 < nCut.toNat›
        have hnvBound : 1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat :=
          sim_nv_bound hcut ‹_›
        have hdimNeed : 8 * (1 + nCut.toNat + nCone.toNat) ≤ s.dimacs_cap.toNat :=
          sim_dim_need hcut ‹_›
        have htSub : target.toNat < sub.length :=
          hsubInv.1 ▸ Nat.lt_of_lt_of_le htLt hsubInv.2.2.1
        obtain ⟨lhs, hlhsEq, hlhsLt⟩ := hsubInv.2.2.2.2.2 target.toNat htLt
        have hlhsGet : sub[target.toNat]'htSub = lhs :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem htSub, hlhsEq])
        refine wp_load_array (t := i32) (base := s.subst) (xs := sub) (i := target.toNat)
          (R := Eq ((toCecCtx s).toBytes.At s.work_base) ⋆
            simOtherMem s newW n2l l2n cone lits dimBs hintsBs R)
          (by decide) ?_ htSub (cs_sep_of_eq hm_at (by ac_rfl)) ?_
        · dsimp only [Arg.val]
          rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, c0_u32_mul_ofNat]
          rfl
        · dsimp only
          rw [hlhsGet]
          apply wp_join_group (ts := [i32])
              (fun (rwLit, ()) ml =>
                (rwLit >>> 1).toNat < s.new_len.toNat ∧
                ((flags = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
                 (flags = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat)) ∧
                ml = m)
          ·
              rintro _J ⟨rwLit, ⟨⟩⟩ ml ⟨hrwLt, hflg, hml_eq⟩
              symm at hml_eq; subst hml_eq
              have hmap_pre : (cecCtxMem s.work_base s ⋆ array64 s.new_aig newW ⋆
                  array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
                  array (t := i32) s.cone_buf cone ⋆ bytesMem s.hints_ptr hintsBs ⋆
                  (array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs ⋆
                    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
                    array (t := i32) s.subst sub ⋆ R)) m := by
                rw [cecCtxMem_eq_At]; unfold simOtherMem at hm_at
                exact cs_sep_of_eq hm_at (by ac_rfl)
              sym =>
                fsteps
                tactic =>
                  apply wp_call_of_spec; apply hMap
                  dsimp only [vals, Arg.val]
                  have hnewLen1 : 1 ≤ s.new_len.toNat := by
                    rw [haig.2.2.1]
                    exact Nat.le_trans (Nat.le_add_left 1 ng.A) (Nat.le_add_right _ _)
                  refine ⟨s, newW, n2l, l2n, cone, hintsBs, ng, _, hnewLen1,
                    haig.2.2.2.1, hnvBound, haig, hclr, hbufs.1, hbufs.2.1, hstr, hmap_pre, ?_⟩
                  intro okMap nv s1 n2l1 l2n1 cone1 m1 hs1Eq hstr1 hl2n1 hcone1 hmapOk
                    hmapFail hm1
                  have hs1_nc : s1.new_cap = s.new_cap := by rw [hs1Eq]
                  have hs1_cur : s1.cur = s.cur := by rw [hs1Eq]
                  have hs1_subInv : SubstInv s1 sub := substInv_of_hints_pos hs1Eq hsubInv
                  have hs1_sok :
                      SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s1.cur.toNat := by
                    rw [hs1_cur]; exact hsok
                  have hbufs1 : ConeSatBufsOk s1 l2n1 cone1 lits dimBs :=
                    coneSatBufsOk_of_hints_pos hs1Eq hbufs hl2n1 hcone1
                  have hm1_sat : (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBs ⋆
                      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m1 := by
                    rw [coneSatMem_eq_of_hints_pos hs1Eq]
                    dsimp only [i32] at hm1 ⊢
                    exact cs_sep_of_eq hm1 (by ac_rfl)
                  sym =>
                    fsteps
                    · tactic =>
                        have hsim := hmapOk ‹okMap = true›
                        have hlhsN2l : (lhs >>> 1).toNat < n2l1.length :=
                          hsim.2.1.1 ▸ Nat.lt_of_lt_of_le hlhsLt hsim.2.1.2.2.2.1
                        have hrwN2l : (rwLit >>> 1).toNat < n2l1.length :=
                          hsim.2.1.1 ▸ Nat.lt_of_lt_of_le hrwLt hsim.2.1.2.2.2.1
                        have hm1_at : (Eq ((toCecCtx s1).toBytes.At s.work_base) ⋆
                            array (t := i32) s1.node_to_local n2l1 ⋆
                            simN2lRest s newW l2n1 cone1 lits sub dimBs hintsBs R) m1 := by
                          rw [coneSatMem_eq_of_hints_pos hs1Eq, cecCtxMem_eq_At] at hm1_sat
                          rw [show s1.node_to_local = s.node_to_local by rw [hs1Eq]]
                          unfold simN2lRest; exact cs_sep_of_eq hm1_sat (by ac_rfl)
                        clear hm1 hm1_sat
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            refine wp_join_group (ts := []) (fun () ml => ml = m1)
                              (fun _ () ml hml_eq => by
                                symm at hml_eq; subst hml_eq
                                dsimp only [Blocks.get]
                                apply wp_call_of_spec; apply hClear
                                dsimp only [vals, Arg.val]
                                have hpm1 : ConePartialMap s1.new_len.toNat s1.new_cap.toNat
                                    nv.toNat n2l1 l2n1 := by
                                  rw [show s1.new_len = s.new_len by rw [hs1Eq], hs1_nc]
                                  exact hsim.2.1
                                have hm1_back : (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBs ⋆
                                    array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆
                                    R) m1 := by
                                  rw [coneSatMem_eq_of_hints_pos hs1Eq]
                                  rw [← cecCtxMem_eq_At, show s1.node_to_local = s.node_to_local by
                                    rw [hs1Eq]] at hm1_at
                                  unfold simN2lRest at hm1_at
                                  dsimp only [i32] at hm1_at ⊢
                                  exact cs_sep_of_eq hm1_at (by ac_rfl)
                                exact ⟨s1, n2l1, l2n1, _, hpm1, sim_pack_clear hs1Eq hm1_back,
                                  fun n2l' m' _ hm' => by
                                    sym =>
                                      fsteps
                                      tactic =>
                                        exact hQ false s1 sub n2l' l2n1 cone1 dimBs m' hs1Eq
                                          hs1_subInv hs1_sok (by rwa [← hs1_nc]) hbufs1 hstr1
                                          (sim_unpack_clear hs1Eq hm') (fun h' => by cases h')⟩)
                              (fun _ _ => by
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact rfl
                                  · tactic => exact rfl
                                  · tactic =>
                                      have hvlNe :
                                          n2l1[(lhs >>> 1).toNat]? ≠ some cecNone32 := by
                                        have hne :
                                            n2l1[(lhs >>> 1).toNat]'hlhsN2l ≠ 4294967295#32 := by
                                          assumption
                                        intro heq; rw [List.getElem?_eq_getElem hlhsN2l] at heq
                                        exact hne (Option.some.inj heq)
                                      have hvrNe :
                                          n2l1[(rwLit >>> 1).toNat]? ≠ some cecNone32 := by
                                        have hne :
                                            n2l1[(rwLit >>> 1).toNat]'hrwN2l ≠ 4294967295#32 := by
                                          assumption
                                        intro heq; rw [List.getElem?_eq_getElem hrwN2l] at heq
                                        exact hne (Option.some.inj heq)
                                      have hvl : ∃ vl, n2l1[(lhs >>> 1).toNat]? = some vl ∧
                                          vl ≠ cecNone32 :=
                                        ⟨n2l1[(lhs >>> 1).toNat]'hlhsN2l,
                                          List.getElem?_eq_getElem hlhsN2l,
                                          fun h => hvlNe
                                            (by rw [List.getElem?_eq_getElem hlhsN2l, h])⟩
                                      have hvr : ∃ vr, n2l1[(rwLit >>> 1).toNat]? = some vr ∧
                                          vr ≠ cecNone32 :=
                                        ⟨n2l1[(rwLit >>> 1).toNat]'hrwN2l,
                                          List.getElem?_eq_getElem hrwN2l,
                                          fun h => hvrNe
                                            (by rw [List.getElem?_eq_getElem hrwN2l, h])⟩
                                      have hm1_sat' :
                                          (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBs ⋆
                                          array (t := i32) s.subst sub ⋆
                                          bytesMem s.hints_ptr hintsBs ⋆ R) m1 := by
                                        rw [coneSatMem_eq_of_hints_pos hs1Eq]
                                        rw [← cecCtxMem_eq_At,
                                          show s1.node_to_local = s.node_to_local by rw [hs1Eq]]
                                          at hm1_at
                                        unfold simN2lRest at hm1_at
                                        dsimp only [i32] at hm1_at ⊢
                                        exact cs_sep_of_eq hm1_at (by ac_rfl)
                                      exact wp_sim_chunks_tail hChunk hClear target refLit flags
                                        nCut nCone lhs rwLit nv s s1 newW sub n2l1 l2n1 cone1 lits
                                        dimBs hintsBs orig ng R m1 htGt htLt hcut hnvBound hdimNeed
                                        hlhsEq hlhsLt hrwLt hflg haig hsubInv hsok hbufs1 hs1Eq
                                        hstr1 hsim hvl hvr hm1_sat' hQ)
                    · tactic =>
                        have hclr1 := hmapFail ‹okMap = false›
                        exact hQ false s1 sub n2l1 l2n1 cone1 dimBs m1 hs1Eq hs1_subInv hs1_sok
                          hclr1 hbufs1 hstr1 hm1_sat
                          (fun h => False.elim (Bool.noConfusion h))
          ·
              intro J hJ
              sym =>
                fsteps
                · tactic => exact hFail
                · tactic =>
                    have hrefCur : (refLit >>> 1).toNat < s.cur.toNat :=
                      Nat.lt_of_not_le ‹¬ s.cur.toNat ≤ (refLit >>> 1).toNat›
                    have hrefSub : (refLit >>> 1).toNat < sub.length :=
                      hsubInv.1 ▸ Nat.lt_of_lt_of_le hrefCur hsubInv.2.2.1
                    obtain ⟨w, hw, hwBd⟩ := hsubInv.2.2.2.2.2 _ hrefCur
                    apply wp_call_of_spec; apply hSubstLit
                    dsimp only [vals, Arg.val]
                    refine ⟨sub, w,
                      Eq ((toCecCtx s).toBytes.At s.work_base) ⋆
                        simOtherMem s newW n2l l2n cone lits dimBs hintsBs R,
                      hrefSub, hw, cs_sep_of_eq hm_at (by ac_rfl), ?_⟩
                    have hrwNat : ((w ^^^ (refLit &&& 1#32)) >>> 1).toNat < s.new_len.toNat :=
                      bv32_xor_and1_ushr1_lt_sim hwBd
                    have hfl1 : flags = 1#32 := ‹flags = 1#32›
                    dsimp only [vals, Arg.val]
                    exact hJ (w ^^^ (refLit &&& 1#32), ()) m ⟨hrwNat, Or.inr ⟨hfl1, hrefCur⟩, rfl⟩
                · tactic => exact hFail
                · tactic =>
                    have hfl0 : flags = 0#32 := by
                      by_cases h0 : flags = 0#32
                      · exact h0
                      · exact absurd (bv32_eq_one_of_le1_ne0 hflLe h0) ‹¬ flags = 1#32›
                    have hlt : (refLit >>> 1).toNat < s.new_len.toNat :=
                      Nat.lt_of_not_le ‹¬ s.new_len.toNat ≤ (refLit >>> 1).toNat›
                    exact ⟨hlt, Or.inl ⟨hfl0, hlt⟩, rfl⟩

end LeanQbe.T.Examples.Cec.Proofs.ConeSim

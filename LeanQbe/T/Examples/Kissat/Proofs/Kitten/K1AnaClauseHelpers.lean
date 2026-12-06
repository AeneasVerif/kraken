/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ana
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc Helpers for `kitten_analyze_clause` (`Proofs.Kitten.K1AnaClauseHelpers`)

Contains `K1AnaMem`, `k1_ana_mark`, `k1_ana_mark_vlvl0`, and pure invariant lemmas
(`0` `Proof.*` imports, `0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Kitten

local macro "kac_let_simp" : tactic => `(tactic|
  simp only [
    LeanQbe.T.op1_eq_mk, LeanQbe.T.op2_eq_mk, LeanQbe.T.op3_eq_mk,
    LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
    LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_neg_eq, LeanQbe.T.wp_let_and_eq,
    LeanQbe.T.wp_let_or_eq, LeanQbe.T.wp_let_xor_eq, LeanQbe.T.wp_let_not_eq,
    LeanQbe.T.wp_let_shl_eq, LeanQbe.T.wp_let_lshr_eq, LeanQbe.T.wp_let_ashr_eq,
    LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_let_select_eq, LeanQbe.T.wp_let_zext_eq,
    LeanQbe.T.wp_let_sext_eq, LeanQbe.T.wp_let_trunc_eq, LeanQbe.T.wp_let_ofBool_eq,
    LeanQbe.T.wp_jump, LeanQbe.T.wp_ret,
    LeanQbe.T.OpCode.eq, LeanQbe.T.OpCode.ne, LeanQbe.T.OpCode.ult, LeanQbe.T.OpCode.ule,
    LeanQbe.T.OpCode.ugt, LeanQbe.T.OpCode.uge, LeanQbe.T.OpCode.slt, LeanQbe.T.OpCode.sle,
    LeanQbe.T.OpCode.sgt, LeanQbe.T.OpCode.sge,
    LeanQbe.T.vals_nil, LeanQbe.T.vals_cons, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm,
    LeanQbe.T.Blocks.get_here, LeanQbe.T.Blocks.get_there,
    LeanQbe.T.Ty.hasFloat,
    LeanQbe.T.evalBits_eq_beq, LeanQbe.T.evalBits_ne_bne,
    LeanQbe.T.evalBits_ult_eq, LeanQbe.T.evalBits_ule_eq, LeanQbe.T.evalBits_ugt_eq,
    LeanQbe.T.evalBits_uge_eq, LeanQbe.T.evalBits_slt_eq, LeanQbe.T.evalBits_sle_eq,
    LeanQbe.T.evalBits_sgt_eq, LeanQbe.T.evalBits_sge_eq,
    LeanQbe.T.evalBool_eq_beq, LeanQbe.T.evalBool_ne_bne,
    LeanQbe.T.lift1, LeanQbe.T.lift2, LeanQbe.T.lift3, LeanQbe.T.liftCmp,
    cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
    BitVec.reduceToNat, BitVec.reduceSignExtend, BitVec.reduceSetWidth, BitVec.reduceAdd,
    BitVec.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLeDiff])

local macro "kac_cond " h:ident : tactic =>
  `(tactic| (try simp only [bv_c0, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true,
    Bool.not_eq_false, beq_iff_eq, bne_iff_ne, ne_eq] at $h:ident))


@[expose, reducible] public def K1AnaMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                    (kittenAnaRest E kPtr ks ⋆ R)))))))))

@[expose, reducible] public def k1AnaMemState (ks0 st : KittenState) : KittenState :=
  { st with nana := ks0.nana, nkl := ks0.nkl, openCnt := ks0.openCnt, hdrTail := ks0.hdrTail }

public theorem k1a_pull1 {A0 A1 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ R)) = (A1 ⋆ (A0 ⋆ R)) := by
  rw [← sep_assoc, sep_comm A0 A1, sep_assoc]

private theorem k1a_pull2 {A0 A1 A2 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) = (A2 ⋆ (A0 ⋆ (A1 ⋆ R))) := by
  rw [k1a_pull1 (A0 := A1), k1a_pull1]

public theorem k1a_pull3 {A0 A1 A2 A3 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R)))) = (A3 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R)))) := by
  rw [k1a_pull2 (A0 := A1), k1a_pull1]

private theorem k1a_pull4 {A0 A1 A2 A3 A4 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) = (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R))))) := by
  rw [k1a_pull2 (A0 := A2), k1a_pull2]

private theorem k1a_pull5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) =
      (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [k1a_pull4 (A0 := A1), k1a_pull1]

public theorem k1a_pull6 {A0 A1 A2 A3 A4 A5 A6 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R))))))) =
      (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R))))))) := by
  rw [k1a_pull5 (A0 := A1), k1a_pull1]

public theorem k1a_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k1a_pull6 (A0 := A1), k1a_pull1]

public theorem k1a_pull8 {A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  rw [k1a_pull4 (A0 := A4), k1a_pull4]

public theorem k1_ana_hdr_set4 (ks st : KittenState)
    (ht_len : ks.hdrTail.length = 7)
    (ht_eq : st.hdrTail = ks.hdrTail.set 3 (st.hdrTail[3]?.getD 0#32)) :
    ((((kittenHdrWords (k1AnaMemState ks st)).set 28 (st.hdrTail[3]?.getD 0#32)).set
      17 st.nana).set 16 st.nkl).set 20 st.openCnt = kittenHdrWords st := by
  have hht : ∃ h0 h1 h2 h3 h4 h5 h6, ks.hdrTail = [h0, h1, h2, h3, h4, h5, h6] := by
    rcases h : ks.hdrTail with
      _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _⟩⟩⟩⟩⟩⟩⟩ <;> simp_all
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hht⟩ := hht
  generalize hx : st.hdrTail[3]?.getD 0#32 = x at ht_eq ⊢
  cases st; simp only at ht_eq
  simp only [kittenHdrWords, hht, ht_eq, List.cons_append, List.nil_append, List.set]

public theorem k1_ana_mem_set {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (fl' an' : List (BitVec 32)) (na' : BitVec 32)
    (hm : (array (t := i32) kPtr (kittenHdrWords (k1AnaMemState ks0 st)) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) st.lvlArr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) st.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fl' ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) an' ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) st.kl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) st.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) st.clSz ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) st.arena ⋆
                      (kittenAnaRest E kPtr (k1AnaMemState ks0 st) ⋆ R)))))))))) m) :
    K1AnaMem E kPtr (k1AnaMemState ks0 { st with flags := fl', ana := an', nana := na' }) R m :=
  hm

private theorem k1_ana_mem_set_vlvl0 {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (fl' an' kl' ar' : List (BitVec 32))
    (ht' : List (BitVec 32)) (na' nk' : BitVec 32)
    (hm : (array (t := i32) kPtr (kittenHdrWords (k1AnaMemState ks0 st)) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) st.lvlArr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) st.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fl' ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) an' ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) kl' ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) st.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) st.clSz ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar' ⋆
                      (kittenAnaRest E kPtr (k1AnaMemState ks0 st) ⋆ R)))))))))) m) :
    K1AnaMem E kPtr (k1AnaMemState ks0 { st with
      flags := fl', ana := an', nana := na', kl := kl', nkl := nk',
      arena := ar', hdrTail := ht' }) R m :=
  hm

public theorem k1_ana_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 +
        (E.mv32 >>> (1 : Nat)) + (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; have := kittenSub_mc32_toNat hE
  unfold KittenSub.oClOff KittenSub.oWLink; grind

public theorem k1_ana_sk_noop {E : KittenSub} {skip l : BitVec 32} {st : KittenState}
    (h1 : l >>> 1 = skip ∨ (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32) :
    k1AnaLit E skip st l = st := by
  unfold k1AnaLit; dsimp only
  rcases h1 with h | h
  · rw [k1a_ite_t h]
  · by_cases hs : l >>> 1 = skip
    · rw [k1a_ite_t hs]
    · rw [k1a_ite_f hs, k1a_ite_f h]

public theorem k1_anaPrologue_shapes {E : KittenSub} {ks : KittenState} {cid : BitVec 32}
    (hsh : ks.ShapesOk E) : (k1AnaPrologue E ks cid).ShapesOk E := by
  unfold k1AnaPrologue; dsimp only
  split
  · exact { hsh with
      arena_len := by simp [hsh.arena_len], hdrTail_len := by simp [hsh.hdrTail_len] }
  · exact hsh

public theorem k1_anaPrologue_hdrTail {E : KittenSub} {ks : KittenState} {cid : BitVec 32}
    (ht_len : ks.hdrTail.length = 7) :
    (k1AnaPrologue E ks cid).hdrTail =
      ks.hdrTail.set 3 ((k1AnaPrologue E ks cid).hdrTail[3]?.getD 0#32) := by
  unfold k1AnaPrologue; dsimp only
  split
  · rw [List.getElem?_set_self (by omega), Option.getD_some]
  · simp [List.getElem?_eq_getElem (by omega : 3 < ks.hdrTail.length)]

private theorem k1_anaLit_shapes {E : KittenSub} {skip : BitVec 32} {ks : KittenState}
    {l : BitVec 32} (hsh : ks.ShapesOk E) :
    (k1AnaLit E skip ks l).ShapesOk E := by
  unfold k1AnaLit; dsimp only
  by_cases hs : l >>> 1 = skip
  · rw [k1a_ite_t hs]; exact hsh
  rw [k1a_ite_f hs]
  by_cases hf : (ks.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
  · rw [k1a_ite_t hf]
    let fl' := ks.flags.set (l >>> 1).toNat (ks.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32)
    let ks1 : KittenState := { ks with flags := fl' }
    have hsh1 : ks1.ShapesOk E :=
      { hsh with flags_len := by rw [List.length_set]; exact hsh.flags_len }
    let ks2 : KittenState := if ks1.nana.toNat < E.effV then
        { ks1 with ana := ks1.ana.set ks1.nana.toNat (l >>> 1), nana := ks1.nana + 1#32 }
      else ks1
    have hsh2 : ks2.ShapesOk E := by
      dsimp only [ks2]; by_cases hn : ks1.nana.toNat < E.effV
      · rw [k1a_ite_t hn]; exact { hsh1 with ana_len := by simp [hsh1.ana_len] }
      · rw [k1a_ite_f hn]; exact hsh1
    change (if ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = ks.lvl then
        { ks2 with openCnt := ks2.openCnt + 1#32 }
      else
        let ks3 : KittenState := if ks2.nkl.toNat < E.effV then
            { ks2 with kl := ks2.kl.set ks2.nkl.toNat l, nkl := ks2.nkl + 1#32 }
          else ks2
        if ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32 then
          let r0 := ks3.rsn[(l >>> 1).toNat]?.getD 0#32
          let na := ks3.hdrTail[3]?.getD 0#32
          if r0 ≠ 0xFFFFFFFF#32 ∧ ks3.alen.toNat + na.toNat < E.acap then
            { ks3 with
              arena := ks3.arena.set (ks3.alen.toNat + na.toNat) r0
              hdrTail := ks3.hdrTail.set 3 (na + 1#32) }
          else ks3
        else ks3).ShapesOk E
    by_cases htop : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = ks.lvl
    · rw [k1a_ite_t htop]; exact { hsh2 with }
    · rw [k1a_ite_f htop]; dsimp only
      let ks3 : KittenState := if ks2.nkl.toNat < E.effV then
          { ks2 with kl := ks2.kl.set ks2.nkl.toNat l, nkl := ks2.nkl + 1#32 }
        else ks2
      have hsh3 : ks3.ShapesOk E := by
        dsimp only [ks3]; by_cases hk : ks2.nkl.toNat < E.effV
        · rw [k1a_ite_t hk]; exact { hsh2 with kl_len := by simp [hsh2.kl_len] }
        · rw [k1a_ite_f hk]; exact hsh2
      by_cases hz : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32
      · rw [k1a_ite_t hz]
        by_cases ha : ks3.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            ks3.alen.toNat + (ks3.hdrTail[3]?.getD 0#32).toNat < E.acap
        · rw [k1a_ite_t ha]
          exact { hsh3 with
            arena_len := by rw [List.length_set]; exact hsh3.arena_len
            hdrTail_len := by rw [List.length_set]; exact hsh3.hdrTail_len }
        · rw [k1a_ite_f ha]; exact hsh3
      · rw [k1a_ite_f hz]; exact hsh3
  · rw [k1a_ite_f hf]; exact hsh

public theorem k1_anaPrefix_shapes {E : KittenSub} {skip : BitVec 32} {ks0 : KittenState}
    {off : Nat} (hsh : ks0.ShapesOk E) :
    ∀ n, (k1AnaPrefix E skip ks0 off n).ShapesOk E
  | 0 => hsh
  | n + 1 => k1_anaLit_shapes (k1_anaPrefix_shapes hsh n)

private theorem k1_anaLit_hdrTail {E : KittenSub} {skip : BitVec 32} {ks0 st : KittenState}
    {l : BitVec 32} (ht_len : ks0.hdrTail.length = 7)
    (ht_eq : st.hdrTail = ks0.hdrTail.set 3 (st.hdrTail[3]?.getD 0#32)) :
    (k1AnaLit E skip st l).hdrTail =
      ks0.hdrTail.set 3 ((k1AnaLit E skip st l).hdrTail[3]?.getD 0#32) := by
  unfold k1AnaLit; dsimp only
  by_cases hs : l >>> 1 = skip
  · rw [k1a_ite_t hs]; exact ht_eq
  rw [k1a_ite_f hs]
  by_cases hf : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
  · rw [k1a_ite_t hf]
    let fl' := st.flags.set (l >>> 1).toNat (st.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32)
    let ks1 : KittenState := { st with flags := fl' }
    let ks2 : KittenState := if ks1.nana.toNat < E.effV then
        { ks1 with ana := ks1.ana.set ks1.nana.toNat (l >>> 1), nana := ks1.nana + 1#32 }
      else ks1
    have hks2_ht : ks2.hdrTail = st.hdrTail := by
      dsimp only [ks2, ks1]; by_cases hn : st.nana.toNat < E.effV <;> simp [hn]
    let ks3 : KittenState := if ks2.nkl.toNat < E.effV then
        { ks2 with kl := ks2.kl.set ks2.nkl.toNat l, nkl := ks2.nkl + 1#32 }
      else ks2
    have hks3_ht : ks3.hdrTail = st.hdrTail := by
      dsimp only [ks3]; by_cases hk : ks2.nkl.toNat < E.effV <;> simp [hk, hks2_ht]
    by_cases htop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl
    · rw [k1a_ite_t htop]; dsimp only; rw [hks2_ht]; exact ht_eq
    · rw [k1a_ite_f htop]
      by_cases hz : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32
      · rw [k1a_ite_t hz]
        by_cases ha : ks3.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            ks3.alen.toNat + (ks3.hdrTail[3]?.getD 0#32).toNat < E.acap
        · rw [k1a_ite_t ha]; dsimp only
          have hset3 : (ks3.hdrTail.set 3 ((ks3.hdrTail[3]?.getD 0#32) + 1#32)) =
              ks0.hdrTail.set 3 ((ks3.hdrTail[3]?.getD 0#32) + 1#32) := by
            rw [hks3_ht, ht_eq]
            apply List.ext_getElem (by simp)
            intro j hj _
            by_cases h3 : j = 3 <;> simp [h3]
          rw [hset3, List.getElem?_set_self (by rw [ht_len]; omega), Option.getD_some]
        · rw [k1a_ite_f ha, hks3_ht]; exact ht_eq
      · rw [k1a_ite_f hz, hks3_ht]; exact ht_eq
  · rw [k1a_ite_f hf]; exact ht_eq

public theorem k1_anaPrefix_hdrTail {E : KittenSub} {skip : BitVec 32} {ks0 st0 : KittenState}
    {off : Nat} (ht_len : ks0.hdrTail.length = 7)
    (ht0 : st0.hdrTail = ks0.hdrTail.set 3 (st0.hdrTail[3]?.getD 0#32)) :
    ∀ n, (k1AnaPrefix E skip st0 off n).hdrTail =
      ks0.hdrTail.set 3 ((k1AnaPrefix E skip st0 off n).hdrTail[3]?.getD 0#32)
  | 0 => ht0
  | n + 1 => k1_anaLit_hdrTail ht_len (k1_anaPrefix_hdrTail ht_len ht0 n)

public theorem k1_ana_mem_cast {E : KittenSub} {kPtr : BitVec 64} {ks0 st1 st2 : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (heq : k1AnaMemState ks0 st1 = k1AnaMemState ks0 st2)
    (hm : K1AnaMem E kPtr (k1AnaMemState ks0 st1) R m) :
    K1AnaMem E kPtr (k1AnaMemState ks0 st2) R m := by
  rwa [← heq]

public theorem k1_ana_mem_fl_set {a : BitVec 64} {xs1 : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) a xs1 ⋆ Rest) m)
    (xs2 : List (BitVec 32)) (h : xs1 = xs2) : (array (t := i32) a xs2 ⋆ Rest) m :=
  h ▸ hm

@[expose] public def k1aHideMem (P : Prop) : Prop := P

public theorem k1_ana_mark {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState} {skip_v l vlvl klvl vLit : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (Jf : Cont [i32, i32, i32])
    (flArr : List (BitVec 32))
    (hE : E.Valid)
    (hmv : E.mv32.toNat = E.effV)
    (hsh_st : st.ShapesOk E)
    (hsk_ne : l >>> 1 ≠ skip_v)
    (hv_nz : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 ≠ 0#32)
    (hfl0 : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32)
    (hvlvl : vlvl = st.lvlArr[(l >>> 1).toNat]?.getD 0#32)
    (hklvl : klvl = st.lvl)
    (hvLit : vLit = l >>> 1)
    (hflArr : flArr = st.flags.set (l >>> 1).toNat
      (st.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32))
    (hm : K1AnaMem E kPtr (k1AnaMemState ks0 { st with flags := flArr }) R m)
    (hJf : ∀ s m', s = k1AnaLit E skip_v st l ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' →
      Jf (s.nana, s.nkl, s.openCnt, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun _Js_1 => Blocks.cons (fun p =>
          Expr.group (sig := [[i32, i32]])
            (fun _Js_2 => Blocks.cons (fun p_69 =>
              Expr.jump Jf (Arg.var p.fst, Arg.var p_69.fst, Arg.var p_69.snd.fst, ()))
              Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var vlvl, Arg.var klvl, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var st.openCnt, Arg.imm 1, ()) } fun p =>
                Expr.jump Js.fst (Arg.var st.nkl, Arg.var p.fst, ()))
              (Expr.group (sig := [[i32]])
                (fun _Js_2 => Blocks.cons (fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, Arg.var st.openCnt, ())) Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                    args := (Arg.var st.nkl, Arg.var E.mv32, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var st.nkl, ()) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                          Arg.var p.fst, ()) } fun p =>
                    Expr.store (Arg.var (t := i32) l) (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var st.nkl, Arg.imm 1, ()) } fun p =>
                        Expr.jump Js.fst (Arg.var p.fst, ())))
                  (Expr.jump Js.fst (Arg.var st.nkl, ()))))
          Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
            args := (Arg.var st.nana, Arg.var E.mv32, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var st.nana, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p.fst, ()) }
              fun p =>
            Expr.store (Arg.var (t := i32) vLit) (Arg.var p.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var st.nana, Arg.imm 1, ()) } fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ())))
          (Expr.jump Js.fst (Arg.var st.nana, ())))
      m := by
  let st1 : KittenState := { st with flags := flArr }
  let st2 : KittenState :=
    if st1.nana.toNat < E.effV then
      { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
    else st1
  have hkana_st2 :
      k1AnaLit E skip_v st l =
        if st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl then
          { st2 with openCnt := st2.openCnt + 1#32 }
        else if st2.nkl.toNat < E.effV then
          { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
        else st2 := by
    unfold k1AnaLit; dsimp only [st2, st1]
    rw [k1a_ite_f hsk_ne, k1a_ite_t hfl0, ← hflArr]
    by_cases hna : st.nana.toNat < E.effV
    · have hc1 : ({ st with flags := flArr }.nana.toNat < E.effV) := hna
      by_cases htop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl
      · simp only [hc1, htop, ↓reduceIte]
      · simp only [hc1, htop, hv_nz, ↓reduceIte]
    · have hc1 : ¬ ({ st with flags := flArr }.nana.toNat < E.effV) := hna
      by_cases htop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl
      · simp only [hc1, htop, ↓reduceIte]
      · simp only [hc1, htop, hv_nz, ↓reduceIte]
  have hst2_nkl : st2.nkl = st.nkl := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst2_opn : st2.openCnt = st.openCnt := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  dsimp only [K1AnaMem] at hm
  refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.nana, ()))
    (fun s m3 => s = st2 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m3) ?_ ?_
  · rintro Jna _ m3 ⟨rfl, hm3⟩
    rw [Blocks.get_here]
    refine wp_join_state (ts := [i32, i32]) (α := KittenState)
      (fun s => (s.nkl, s.openCnt, ()))
      (fun s m4 => s = k1AnaLit E skip_v st l ∧
        K1AnaMem E kPtr (k1AnaMemState ks0 s) R m4) ?_ ?_
    · rintro Jvl _ m4 ⟨rfl, hm4⟩
      rw [Blocks.get_here]
      have hst2_na : st2.nana = (k1AnaLit E skip_v st l).nana := by
        rw [hkana_st2]
        split
        · rfl
        · split <;> rfl
      rw [hst2_na]
      exact hJf _ _ ⟨rfl, hm4⟩
    · intro Jvl hJvl
      sym =>
        fsteps_nogrp
        · ftactic =>
            have htop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl := by
              have hc : vlvl = klvl := by assumption
              rwa [hvlvl, hklvl] at hc
            let st3 : KittenState := { st2 with openCnt := st2.openCnt + 1#32 }
            have heq_k : st3 = k1AnaLit E skip_v st l := by
              dsimp only [st3]; rw [hkana_st2, k1a_ite_t htop]
            rw [← hst2_nkl, ← hst2_opn]
            exact hJvl st3 m3 ⟨heq_k, hm3⟩
        · ftactic =>
            have hntop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 ≠ st.lvl := by
              have hc : vlvl ≠ klvl := by assumption
              rwa [hvlvl, hklvl] at hc
            refine wp_join_state (ts := [i32]) (α := KittenState)
              (fun s => (s.nkl, ()))
              (fun s m4 => s = k1AnaLit E skip_v st l ∧
                K1AnaMem E kPtr (k1AnaMemState ks0 s) R m4) ?_ ?_
            · rintro Jnkl _ m4 ⟨rfl, hm4⟩
              rw [Blocks.get_here]
              have hop : (k1AnaLit E skip_v st l).openCnt = st.openCnt := by
                rw [hkana_st2, k1a_ite_f hntop]
                by_cases hkn : st2.nkl.toNat < E.effV
                · rw [k1a_ite_t hkn]; exact hst2_opn
                · rw [k1a_ite_f hkn]; exact hst2_opn
              rw [← hop]
              exact hJvl _ m4 ⟨rfl, hm4⟩
            · intro Jnkl hJnkl_raw
              have hJnkl : Unit → ∀ s m',
                  s = k1AnaLit E skip_v st l ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' →
                  Jnkl (s.nkl, ()) m' := fun _ => hJnkl_raw
              clear hJnkl_raw
              kac_let_simp
              refine wp_jnz_of (fun hc_lt => ?_) (fun hc_ge => ?_)
              · try simp only [Arg.val_var] at hc_lt
                kac_cond hc_lt
                have hnk_mv : st2.nkl.toNat < E.effV := by
                  have hc : st.nkl.toNat < E.mv32.toNat := by assumption
                  rw [hmv] at hc; rw [hst2_nkl]; exact hc
                have hnk_len : st.nkl.toNat < (k1AnaMemState ks0 st2).kl.length := by
                  dsimp only [k1AnaMemState]
                  have hkl_l : st2.kl.length = E.effV := by
                    dsimp only [st2, st1]
                    by_cases hn : st.nana.toNat < E.effV <;> simp [hn, hsh_st.kl_len]
                  rw [hkl_l, ← hst2_nkl]; exact hnk_mv
                kac_let_simp
                have h4b : i32.bytes = 4 := rfl
                have hptr_kl :
                    (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oKl) +
                      BitVec.setWidth 64 st.nkl * 4#64)).val =
                    (kPtr + BitVec.ofNat 64 (4 * E.oKl)) +
                      BitVec.ofNat 64 (i32.bytes * st.nkl.toNat) := by
                  simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
                  have hle_kl : st.nkl.toNat < E.effV := hst2_nkl ▸ hnk_mv
                  have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at this
                  simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                  omega
                dsimp only [K1AnaMem] at hm3
                rw [k1a_pull5] at hm3
                refine wp_store_array (by decide) hptr_kl hnk_len hm3 fun mKl hmKl => ?_
                rw [← k1a_pull5] at hmKl
                kac_let_simp
                let st3 : KittenState :=
                  { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
                have heq_k : st3 = k1AnaLit E skip_v st l := by
                  dsimp only [st3]; rw [hkana_st2, k1a_ite_f hntop, k1a_ite_t hnk_mv]
                have hmKl' : K1AnaMem E kPtr (k1AnaMemState ks0 st3) R mKl := by
                  dsimp only [st3, K1AnaMem]; rwa [hst2_nkl]
                change Jnkl (st.nkl + 1#32, ()) mKl
                rw [← hst2_nkl]
                exact hJnkl () st3 mKl ⟨heq_k, hmKl'⟩
              · try simp only [Arg.val_var] at hc_ge
                kac_cond hc_ge
                have hnk_ge : ¬ st2.nkl.toNat < E.effV := by
                  have hc : ¬ st.nkl.toNat < E.mv32.toNat := by assumption
                  rw [hmv] at hc; rw [hst2_nkl]; exact hc
                change Jnkl (st.nkl, ()) m3
                rw [← hst2_nkl]
                exact hJnkl () st2 m3
                  ⟨Eq.symm (by rw [hkana_st2, k1a_ite_f hntop, k1a_ite_f hnk_ge]), hm3⟩
  · intro Jna hJna_raw
    have hJna : Unit → ∀ s m',
        s = st2 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' → Jna (s.nana, ()) m' :=
      fun _ => hJna_raw
    clear hJna_raw
    kac_let_simp
    refine wp_jnz_of (fun hc_lt => ?_) (fun hc_ge => ?_)
    · try simp only [Arg.val_var] at hc_lt
      kac_cond hc_lt
      have hna_mv : st.nana.toNat < E.effV := by
        have hc : st.nana.toNat < E.mv32.toNat := by assumption
        rwa [hmv] at hc
      have hna_len : st.nana.toNat < (k1AnaMemState ks0 st1).ana.length := by
        dsimp only [k1AnaMemState, st1]; rw [hsh_st.ana_len]; exact hna_mv
      kac_let_simp
      have h4b : i32.bytes = 4 := rfl
      have hptr_ana :
          (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oAna) +
            BitVec.setWidth 64 st.nana * 4#64)).val =
          (kPtr + BitVec.ofNat 64 (4 * E.oAna)) +
            BitVec.ofNat 64 (i32.bytes * st.nana.toNat) := by
        simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
        have := E.mv32.isLt; have : E.effV < 2 ^ 32 := by rw [← hmv]; exact this
        simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [k1a_pull4] at hm
      refine wp_store_array (by decide) hptr_ana hna_len hm fun mNa hmNa => ?_
      rw [← k1a_pull4] at hmNa
      kac_let_simp
      let st2t : KittenState :=
        { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
      have hst2_eq : st2 = st2t := by
        dsimp only [st2, st2t]; exact k1a_ite_t (by dsimp only [st1]; exact hna_mv)
      have hna_eq : st2.nana = st.nana + 1#32 := by rw [hst2_eq]
      change Jna (st.nana + 1#32, ()) mNa
      rw [← hna_eq]
      have hmNa' : K1AnaMem E kPtr (k1AnaMemState ks0 st2t) R mNa := by
        dsimp only [st2t]; rw [hvLit] at hmNa
        exact k1_ana_mem_set (st := st1) flArr (st1.ana.set st1.nana.toNat (l >>> 1))
          (st1.nana + 1#32) hmNa
      exact hJna () st2 mNa ⟨rfl, by rw [hst2_eq]; exact hmNa'⟩
    · try simp only [Arg.val_var] at hc_ge
      kac_cond hc_ge
      have hna_ge : ¬ st.nana.toNat < E.effV := by
        have hc : ¬ st.nana.toNat < E.mv32.toNat := by assumption
        rwa [hmv] at hc
      have hst2_eq : st2 = st1 := by
        dsimp only [st2]; exact k1a_ite_f (by dsimp only [st1]; exact hna_ge)
      change Jna (st.nana, ()) m
      rw [show st.nana = st2.nana from by rw [hst2_eq]]
      exact hJna () st2 m ⟨rfl, by rw [hst2_eq]; exact hm⟩

public theorem k1_ana_mark_vlvl0 {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState}
    {skip_v l vLit nant : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (Jf : Cont [i32, i32, i32]) (flArr : List (BitVec 32))
    (hE : E.Valid)
    (hac : E.acap < Ref.dimacsBound)
    (hmv : E.mv32.toNat = E.effV)
    (hsh_st : st.ShapesOk E)
    (hsk_ne : l >>> 1 ≠ skip_v)
    (hv_z : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32)
    (hlvl_nz : st.lvl ≠ 0#32)
    (hfl0 : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32)
    (hv_mv : (l >>> 1).toNat < E.effV)
    (hvLit : vLit = l >>> 1)
    (hnant : nant = st.hdrTail[3]?.getD 0#32)
    (hacap_st : st.acap = BitVec.ofNat 32 E.acap)
    (hal_na : st.alen.toNat + nant.toNat ≤ E.acap)
    (hflArr : flArr = st.flags.set (l >>> 1).toNat
      (st.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32))
    (hm : K1AnaMem E kPtr (k1AnaMemState ks0 { st with flags := flArr }) R m)
    (hJf : ∀ s m', s = k1AnaLit E skip_v st l ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' →
      Jf (s.nana, s.nkl, s.hdrTail[3]?.getD 0#32, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun _Js_1 => Blocks.cons (fun p =>
          Expr.group (sig := [[i32]])
            (fun _Js_2 => Blocks.cons (fun p_88 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var vLit, ()) }
                fun p_89 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_89.fst, Arg.imm 4, ()) } fun p_90 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)), Arg.var p_90.fst, ()) }
                fun p_91 =>
              Expr.load i32 (Arg.var p_91.fst) fun ld =>
              Expr.group (sig := [[i32]])
                (fun _Js_3 => Blocks.cons (fun p_92 =>
                  Expr.jump Jf (Arg.var p.fst, Arg.var p_88.fst, Arg.var p_92.fst, ())) Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var st.alen, Arg.var nant, ()) } fun p =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                        args := (Arg.var p.fst, Arg.var st.acap, ()) } fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var st.alen, Arg.var nant, ()) } fun p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                          fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.store (Arg.var ld) (Arg.var p.fst)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var nant, Arg.imm 1, ()) } fun p =>
                            Expr.jump Js.fst (Arg.var p.fst, ())))
                      (Expr.jump Js.fst (Arg.var nant, ())))
                  (Expr.jump Js.fst (Arg.var nant, ())))
              Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var st.nkl, Arg.var E.mv32, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var st.nkl, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                      Arg.var p.fst, ()) } fun p =>
                Expr.store (Arg.var (t := i32) l) (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var st.nkl, Arg.imm 1, ()) } fun p =>
                    Expr.jump Js.fst (Arg.var p.fst, ())))
              (Expr.jump Js.fst (Arg.var st.nkl, ())))
          Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
            args := (Arg.var st.nana, Arg.var E.mv32, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var st.nana, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)),
                  Arg.var p.fst, ()) } fun p =>
            Expr.store (Arg.var (t := i32) vLit) (Arg.var p.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var st.nana, Arg.imm 1, ()) } fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ())))
          (Expr.jump Js.fst (Arg.var st.nana, ())))
      m := by
  let st1 : KittenState := { st with flags := flArr }
  let st2 : KittenState :=
    if st1.nana.toNat < E.effV then
      { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
    else st1
  let st3 : KittenState :=
    if st2.nkl.toNat < E.effV then
      { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
    else st2
  have hk_st3 :
      k1AnaLit E skip_v st l =
        let r0 := st3.rsn[(l >>> 1).toNat]?.getD 0#32
        let na := st3.hdrTail[3]?.getD 0#32
        if r0 ≠ 0xFFFFFFFF#32 ∧ st3.alen.toNat + na.toNat < E.acap then
          { st3 with
            arena := st3.arena.set (st3.alen.toNat + na.toNat) r0
            hdrTail := st3.hdrTail.set 3 (na + 1#32) }
        else st3 := by
    unfold k1AnaLit; dsimp only
    rw [k1a_ite_f hsk_ne, k1a_ite_t hfl0, ← hflArr]
    rw [k1a_ite_f (by rw [hv_z]; exact hlvl_nz.symm), k1a_ite_t hv_z]
  have hst2_nkl : st2.nkl = st.nkl := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst2_rsn : st2.rsn = st.rsn := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst2_ht : st2.hdrTail = st.hdrTail := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst2_al : st2.alen = st.alen := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst3_na : st3.nana = st2.nana := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp [h]
  have hst3_rsn : st3.rsn = st.rsn := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp [h, hst2_rsn]
  have hst3_ht : st3.hdrTail = st.hdrTail := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp [h, hst2_ht]
  have hst3_al : st3.alen = st.alen := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp [h, hst2_al]
  dsimp only [K1AnaMem] at hm
  refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.nana, ()))
    (fun s m3 => s = st2 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m3) ?_ ?_
  · rintro Jna _ m3 ⟨rfl, hm3⟩
    rw [Blocks.get_here]
    refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.nkl, ()))
      (fun s m4 => s = st3 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m4) ?_ ?_
    · rintro Jnkl _ m4 ⟨rfl, hm4⟩
      rw [Blocks.get_here]
      kac_let_simp
      have hv_rsn_len : (l >>> 1).toNat < (k1AnaMemState ks0 st3).rsn.length := by
        change (l >>> 1).toNat < st3.rsn.length; rw [hst3_rsn, hsh_st.rsn_len]; exact hv_mv
      have hptr_rsn :
          (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oRsn) +
            BitVec.setWidth 64 vLit * 4#64)).val =
          (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) +
            BitVec.ofNat 64 (i32.bytes * (l >>> 1).toNat) := by
        simp only [Arg.val, hvLit]
        congr 1; apply BitVec.eq_of_toNat_eq
        have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at hac
        change (l >>> 1).toNat < E.effV at hv_mv
        have h4b : i32.bytes = 4 := rfl
        simp only [h4b, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      dsimp only [K1AnaMem] at hm4
      rw [k1a_pull2] at hm4
      refine wp_load_array (by decide) hptr_rsn hv_rsn_len hm4 ?_
      rw [← k1a_pull2] at hm4
      kac_let_simp
      let r0_val := (k1AnaMemState ks0 st3).rsn[(l >>> 1).toNat]'hv_rsn_len
      have hr0_def : r0_val = st3.rsn[(l >>> 1).toNat]?.getD 0#32 := by
        dsimp only [r0_val, k1AnaMemState]
        rw [List.getElem?_eq_getElem hv_rsn_len, Option.getD_some]
      refine wp_join_state (ts := [i32]) (α := KittenState)
        (fun s => (s.hdrTail[3]?.getD 0#32, ()))
        (fun s m5 => s = k1AnaLit E skip_v st l ∧
          K1AnaMem E kPtr (k1AnaMemState ks0 s) R m5) ?_ ?_
      · rintro Jant _ m5 ⟨rfl, hm5⟩
        rw [Blocks.get_here]
        have hfin_na : st2.nana = (k1AnaLit E skip_v st l).nana := by
          rw [hk_st3]
          by_cases ha : st3.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
              st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap
          · rw [k1a_ite_t ha]; exact hst3_na.symm
          · rw [k1a_ite_f ha]; exact hst3_na.symm
        have hfin_nk : st3.nkl = (k1AnaLit E skip_v st l).nkl := by
          rw [hk_st3]
          by_cases ha : st3.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
              st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap
          · rw [k1a_ite_t ha]
          · rw [k1a_ite_f ha]
        rw [hfin_na, hfin_nk]
        exact hJf _ _ ⟨rfl, hm5⟩
      · intro Jant hJant
        have hac_32 : st.acap.toNat = E.acap := by
          rw [hacap_st, BitVec.toNat_ofNat]; unfold Ref.dimacsBound at hac
          exact Nat.mod_eq_of_lt (by omega)
        have hal_na32 : (st.alen + nant).toNat = st.alen.toNat + nant.toNat := by
          unfold Ref.dimacsBound at hac; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        refine wp_jnz_of (fun hr0_ne => ?_) (fun hr0_eqf => ?_)
        · try simp only [Arg.val_var, Arg.val_imm] at hr0_ne
          kac_cond hr0_ne
          have hr0_ne' : r0_val ≠ 0xFFFFFFFF#32 := by
            revert hr0_ne
            simp only [r0_val, liftCmp, CmpOp.evalBits, decide_eq_true_eq]
            exact fun h => h
          kac_let_simp
          refine wp_jnz_of (fun hal_lt_c => ?_) (fun hal_ge_c => ?_)
          · try simp only [Arg.val_var] at hal_lt_c
            kac_cond hal_lt_c
            have hal_lt : st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap := by
              have hc : (st.alen + nant).toNat < st.acap.toNat := by assumption
              rwa [hal_na32, hac_32, hnant, ← hst3_al, ← hst3_ht] at hc
            have har_len : st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat <
                (k1AnaMemState ks0 st3).arena.length := by
              have h1 : st2.arena.length = E.acap := by
                dsimp only [st2, st1]
                by_cases hn : st.nana.toNat < E.effV
                · rw [k1a_ite_t hn]; exact hsh_st.arena_len
                · rw [k1a_ite_f hn]; exact hsh_st.arena_len
              have h2 : st3.arena.length = E.acap := by
                dsimp only [st3]
                by_cases hk : st2.nkl.toNat < E.effV
                · rw [k1a_ite_t hk]; exact h1
                · rw [k1a_ite_f hk]; exact h1
              change _ < st3.arena.length; rw [h2]; exact hal_lt
            kac_let_simp
            have hptr_ar :
                (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
                  BitVec.setWidth 64 (st.alen + nant) * 4#64)).val =
                (kPtr + BitVec.ofNat 64 (4 * E.oArena)) +
                  BitVec.ofNat 64 (i32.bytes *
                    (st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat)) := by
              simp only [Arg.val]
              congr 1; apply BitVec.eq_of_toNat_eq
              unfold Ref.dimacsBound at hac
              have h4b : i32.bytes = 4 := rfl
              simp only [h4b, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
              rw [hal_na32, hnant, hst3_al, hst3_ht]; omega
            rw [k1a_pull8] at hm4
            refine wp_store_array (by decide) hptr_ar har_len hm4 fun mAr hmAr => ?_
            rw [← k1a_pull8] at hmAr
            kac_let_simp
            let st4 : KittenState :=
              { st3 with
                arena := st3.arena.set
                  (st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat) r0_val
                hdrTail := st3.hdrTail.set 3 ((st3.hdrTail[3]?.getD 0#32) + 1#32) }
            have heq_k : st4 = k1AnaLit E skip_v st l := by
              dsimp only [st4]; rw [hk_st3]; dsimp only
              rw [k1a_ite_t ⟨by rwa [← hr0_def], hal_lt⟩, hr0_def]
            have hm4' : K1AnaMem E kPtr (k1AnaMemState ks0 st4) R mAr := by
              dsimp only [st4]; exact hmAr
            have hht4 : st4.hdrTail[3]?.getD 0#32 = nant + 1#32 := by
              dsimp only [st4]
              have hlen : 3 < st3.hdrTail.length := by rw [hst3_ht, hsh_st.hdrTail_len]; omega
              rw [List.getElem?_set_self hlen, Option.getD_some, hst3_ht, ← hnant]
            change Jant (nant + 1#32, ()) mAr
            rw [← hht4]
            exact hJant st4 mAr ⟨heq_k, hm4'⟩
          · try simp only [Arg.val_var] at hal_ge_c
            kac_cond hal_ge_c
            have hal_ge : ¬ st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap := by
              have hc : ¬ (st.alen + nant).toNat < st.acap.toNat := by assumption
              rwa [hal_na32, hac_32, hnant, ← hst3_al, ← hst3_ht] at hc
            have heq_k : st3 = k1AnaLit E skip_v st l := by
              rw [hk_st3]; dsimp only; rw [k1a_ite_f (fun h => hal_ge h.2)]
            change Jant (nant, ()) m4
            rw [hnant, ← hst3_ht]
            exact hJant st3 m4 ⟨heq_k, hm4⟩
        · try simp only [Arg.val_var, Arg.val_imm] at hr0_eqf
          kac_cond hr0_eqf
          have hr0_eqf' : r0_val = 0xFFFFFFFF#32 := by
            revert hr0_eqf
            simp only [r0_val, liftCmp, CmpOp.evalBits, decide_eq_false_iff_not, Decidable.not_not]
            exact fun h => h
          have heq_k : st3 = k1AnaLit E skip_v st l := by
            rw [hk_st3]; dsimp only; rw [k1a_ite_f (fun h => h.1 (by rwa [← hr0_def]))]
          change Jant (nant, ()) m4
          rw [hnant, ← hst3_ht]
          exact hJant st3 m4 ⟨heq_k, hm4⟩
    · intro Jnkl hJnkl
      kac_let_simp
      refine wp_jnz_of (fun hc_lt => ?_) (fun hc_ge => ?_)
      · try simp only [Arg.val_var] at hc_lt
        kac_cond hc_lt
        have hnk_mv : st2.nkl.toNat < E.effV := by
          have hc : st.nkl.toNat < E.mv32.toNat := by assumption
          rw [hmv] at hc; rw [hst2_nkl]; exact hc
        have hnk_len : st.nkl.toNat < (k1AnaMemState ks0 st2).kl.length := by
          dsimp only [k1AnaMemState]
          have hkl_l : st2.kl.length = E.effV := by
            dsimp only [st2, st1]
            by_cases hn : st.nana.toNat < E.effV <;> simp [hn, hsh_st.kl_len]
          rw [hkl_l, ← hst2_nkl]; exact hnk_mv
        kac_let_simp
        have hptr_kl :
            (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oKl) +
              BitVec.setWidth 64 st.nkl * 4#64)).val =
            (kPtr + BitVec.ofNat 64 (4 * E.oKl)) +
              BitVec.ofNat 64 (i32.bytes * st.nkl.toNat) := by
          simp only [Arg.val]; congr 1; apply BitVec.eq_of_toNat_eq
          have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at hac
          change st2.nkl.toNat < E.effV at hnk_mv
          have h4b : i32.bytes = 4 := rfl
          simp only [h4b, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [← hst2_nkl]; omega
        dsimp only [K1AnaMem] at hm3
        rw [k1a_pull5] at hm3
        refine wp_store_array (by decide) hptr_kl hnk_len hm3 fun mKl hmKl => ?_
        rw [← k1a_pull5] at hmKl
        kac_let_simp
        let st3t : KittenState :=
          { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
        have hst3_eq : st3 = st3t := by dsimp only [st3, st3t]; exact k1a_ite_t hnk_mv
        have hnkl_eq : st3.nkl = st.nkl + 1#32 := by rw [hst3_eq]; dsimp only [st3t]; rw [hst2_nkl]
        change Jnkl (st.nkl + 1#32, ()) mKl
        rw [← hnkl_eq]
        have hmKl' : K1AnaMem E kPtr (k1AnaMemState ks0 st3t) R mKl := by
          dsimp only [st3t, K1AnaMem]; rw [hst2_nkl]; exact hmKl
        exact hJnkl st3 mKl ⟨rfl, by rw [hst3_eq]; exact hmKl'⟩
      · try simp only [Arg.val_var] at hc_ge
        kac_cond hc_ge
        have hnk_ge : ¬ st2.nkl.toNat < E.effV := by
          have hc : ¬ st.nkl.toNat < E.mv32.toNat := by assumption
          rw [hmv] at hc; rw [hst2_nkl]; exact hc
        have hst3_eq : st3 = st2 := by dsimp only [st3]; exact k1a_ite_f hnk_ge
        change Jnkl (st.nkl, ()) m3
        rw [← hst2_nkl, ← hst3_eq]
        exact hJnkl st3 m3 ⟨rfl, by rw [hst3_eq]; exact hm3⟩
  · intro Jna hJna
    kac_let_simp
    refine wp_jnz_of (fun hc_lt => ?_) (fun hc_ge => ?_)
    · try simp only [Arg.val_var] at hc_lt
      kac_cond hc_lt
      have hna_mv : st.nana.toNat < E.effV := by
        have hc : st.nana.toNat < E.mv32.toNat := by assumption
        rwa [hmv] at hc
      have hna_len : st.nana.toNat < (k1AnaMemState ks0 st1).ana.length := by
        dsimp only [k1AnaMemState, st1]; rw [hsh_st.ana_len]; exact hna_mv
      kac_let_simp
      have hptr_ana :
          (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oAna) +
            BitVec.setWidth 64 st.nana * 4#64)).val =
          (kPtr + BitVec.ofNat 64 (4 * E.oAna)) +
            BitVec.ofNat 64 (i32.bytes * st.nana.toNat) := by
        simp only [Arg.val]; congr 1; apply BitVec.eq_of_toNat_eq
        have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at hac
        have h4b : i32.bytes = 4 := rfl
        simp only [h4b, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [k1a_pull4] at hm
      refine wp_store_array (by decide) hptr_ana hna_len hm fun mNa hmNa => ?_
      rw [← k1a_pull4] at hmNa
      kac_let_simp
      let st2t : KittenState :=
        { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
      have hst2_eq : st2 = st2t := by
        dsimp only [st2, st2t]; exact k1a_ite_t (by dsimp only [st1]; exact hna_mv)
      have hna_eq : st2.nana = st.nana + 1#32 := by rw [hst2_eq]
      change Jna (st.nana + 1#32, ()) mNa
      rw [← hna_eq]
      have hmNa' : K1AnaMem E kPtr (k1AnaMemState ks0 st2t) R mNa := by
        dsimp only [st2t]; rw [hvLit] at hmNa
        exact k1_ana_mem_set (st := st1) flArr (st1.ana.set st1.nana.toNat (l >>> 1))
          (st1.nana + 1#32) hmNa
      exact hJna st2 mNa ⟨rfl, by rw [hst2_eq]; exact hmNa'⟩
    · try simp only [Arg.val_var] at hc_ge
      kac_cond hc_ge
      have hna_ge : ¬ st.nana.toNat < E.effV := by
        have hc : ¬ st.nana.toNat < E.mv32.toNat := by assumption
        rwa [hmv] at hc
      have hst2_eq : st2 = st1 := by
        dsimp only [st2]; exact k1a_ite_f (by dsimp only [st1]; exact hna_ge)
      change Jna (st.nana, ()) m
      rw [show st.nana = st2.nana from by rw [hst2_eq]]
      exact hJna st2 m ⟨rfl, by rw [hst2_eq]; exact hm⟩

private theorem k1_anaLit_nant_le {E : KittenSub} {skip : BitVec 32} {ks : KittenState}
    {l : BitVec 32}
    (hac : E.acap < Ref.dimacsBound) (hsh : ks.ShapesOk E)
    (hle : ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat ≤ E.acap) :
    (k1AnaLit E skip ks l).alen.toNat +
      ((k1AnaLit E skip ks l).hdrTail[3]?.getD 0#32).toNat ≤ E.acap := by
  unfold k1AnaLit; dsimp only
  by_cases hs : l >>> 1 = skip
  · rw [k1a_ite_t hs]; exact hle
  rw [k1a_ite_f hs]
  by_cases hf : (ks.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
  · rw [k1a_ite_t hf]
    by_cases htop : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = ks.lvl
    · rw [k1a_ite_t htop]
      have hal : ∀ (stx : KittenState), stx.alen = ks.alen → stx.hdrTail = ks.hdrTail →
          ({ stx with openCnt := stx.openCnt + 1#32 }.alen.toNat +
            ({ stx with openCnt := stx.openCnt + 1#32 }.hdrTail[3]?.getD 0#32).toNat ≤ E.acap) :=
        fun stx h1 h2 => by dsimp only; rwa [h1, h2]
      refine hal _ ?_ ?_ <;> by_cases hn : ks.nana.toNat < E.effV <;> simp [hn]
    · rw [k1a_ite_f htop]
      by_cases hz : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32
      · rw [k1a_ite_t hz]
        have hstep : ∀ (stx : KittenState), stx.alen = ks.alen → stx.hdrTail = ks.hdrTail →
            stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat ≤ E.acap →
            (if stx.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat < E.acap then
              { stx with
                arena := stx.arena.set (stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat)
                  (stx.rsn[(l >>> 1).toNat]?.getD 0#32)
                hdrTail := stx.hdrTail.set 3 ((stx.hdrTail[3]?.getD 0#32) + 1#32) }
            else stx).alen.toNat +
              ((if stx.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                  stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat < E.acap then
                { stx with
                  arena := stx.arena.set (stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat)
                    (stx.rsn[(l >>> 1).toNat]?.getD 0#32)
                  hdrTail := stx.hdrTail.set 3 ((stx.hdrTail[3]?.getD 0#32) + 1#32) }
              else stx).hdrTail[3]?.getD 0#32).toNat ≤ E.acap := fun stx h1 h2 hle' => by
          by_cases ha : stx.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
              stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat < E.acap
          · rw [k1a_ite_t ha]; dsimp only
            have hht : 3 < stx.hdrTail.length := by rw [h2, hsh.hdrTail_len]; omega
            have hna1 : ((stx.hdrTail[3]?.getD 0#32) + 1#32).toNat =
                (stx.hdrTail[3]?.getD 0#32).toNat + 1 := by
              unfold Ref.dimacsBound at hac
              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            rw [List.getElem?_set_self hht, Option.getD_some, hna1]; omega
          · rw [k1a_ite_f ha]; exact hle'
        refine hstep _ ?_ ?_ ?_ <;>
          by_cases hn : ks.nana.toNat < E.effV <;> by_cases hk : ks.nkl.toNat < E.effV <;>
          simp [hn, hk, hle]
      · rw [k1a_ite_f hz]
        have hal : ∀ (stx : KittenState), stx.alen = ks.alen → stx.hdrTail = ks.hdrTail →
            stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat ≤ E.acap :=
          fun stx h1 h2 => by rwa [h1, h2]
        refine hal _ ?_ ?_ <;>
          by_cases hn : ks.nana.toNat < E.effV <;> by_cases hk : ks.nkl.toNat < E.effV <;>
          simp [hn, hk]
  · rw [k1a_ite_f hf]; exact hle

public theorem k1_anaPrefix_nant_le {E : KittenSub} {skip : BitVec 32} {ks0 : KittenState}
    {off : Nat} (hac : E.acap < Ref.dimacsBound) (hsh : ks0.ShapesOk E)
    (hle : ks0.alen.toNat + (ks0.hdrTail[3]?.getD 0#32).toNat ≤ E.acap) :
    ∀ n, (k1AnaPrefix E skip ks0 off n).alen.toNat +
      ((k1AnaPrefix E skip ks0 off n).hdrTail[3]?.getD 0#32).toNat ≤ E.acap
  | 0 => hle
  | n + 1 => k1_anaLit_nant_le hac (k1_anaPrefix_shapes hsh n)
      (k1_anaPrefix_nant_le hac hsh hle n)


end LeanQbe.T.Examples.Kissat.Proofs.Kitten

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
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Kitten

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

@[expose, reducible] public noncomputable def k1AnaMemState (ks0 st : KittenState) : KittenState :=
  { st with nana := ks0.nana, nkl := ks0.nkl, openCnt := ks0.openCnt, hdrTail := ks0.hdrTail }

public theorem k1_ana_hdr_set4 (ks st : KittenState)
    (ht_len : ks.hdrTail.length = 7)
    (ht_eq : st.hdrTail = ks.hdrTail.set 3 (st.hdrTail[3]?.getD 0#32)) :
    ((((kittenHdrWords (k1AnaMemState ks st)).set 28 (st.hdrTail[3]?.getD 0#32)).set
      17 st.nana).set 16 st.nkl).set 20 st.openCnt = kittenHdrWords st := by
  have hht : ∃ h0 h1 h2 h3 h4 h5 h6, ks.hdrTail = [h0, h1, h2, h3, h4, h5, h6] := by
    match ks.hdrTail, ht_len with
    | [h0, h1, h2, h3, h4, h5, h6], _ => exact ⟨h0, h1, h2, h3, h4, h5, h6, rfl⟩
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

public theorem k1_ana_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 +
        (E.mv32 >>> (1 : Nat)) + (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; have := kittenSub_mc32_toNat hE
  unfold KittenSub.oClOff KittenSub.oWLink; wnf_omega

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
      arena_len := List.length_set.trans hsh.arena_len
      hdrTail_len := List.length_set.trans hsh.hdrTail_len }
  · exact hsh

public theorem k1_anaPrologue_hdrTail {E : KittenSub} {ks : KittenState} {cid : BitVec 32}
    (ht_len : ks.hdrTail.length = 7) :
    (k1AnaPrologue E ks cid).hdrTail =
      ks.hdrTail.set 3 ((k1AnaPrologue E ks cid).hdrTail[3]?.getD 0#32) := by
  unfold k1AnaPrologue; dsimp only
  split
  · rw [List.getElem?_set_self (by wnf_omega), Option.getD_some]
  · have h3 : 3 < ks.hdrTail.length := by wnf_omega
    rw [List.getElem?_eq_getElem h3, Option.getD_some, List.set_getElem_self]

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
      { hsh with flags_len := List.length_set.trans hsh.flags_len }
    let ks2 : KittenState := if ks1.nana.toNat < E.effV then
        { ks1 with ana := ks1.ana.set ks1.nana.toNat (l >>> 1), nana := ks1.nana + 1#32 }
      else ks1
    have hsh2 : ks2.ShapesOk E := by
      dsimp only [ks2]; by_cases hn : ks1.nana.toNat < E.effV
      · rw [k1a_ite_t hn]; exact { hsh1 with ana_len := List.length_set.trans hsh1.ana_len }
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
        · rw [k1a_ite_t hk]; exact { hsh2 with kl_len := List.length_set.trans hsh2.kl_len }
        · rw [k1a_ite_f hk]; exact hsh2
      by_cases hz : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32
      · rw [k1a_ite_t hz]
        by_cases ha : ks3.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            ks3.alen.toNat + (ks3.hdrTail[3]?.getD 0#32).toNat < E.acap
        · rw [k1a_ite_t ha]
          exact { hsh3 with
            arena_len := List.length_set.trans hsh3.arena_len
            hdrTail_len := List.length_set.trans hsh3.hdrTail_len }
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
      dsimp only [ks2, ks1]; by_cases hn : st.nana.toNat < E.effV <;> simp only [hn, ↓reduceIte]
    let ks3 : KittenState := if ks2.nkl.toNat < E.effV then
        { ks2 with kl := ks2.kl.set ks2.nkl.toNat l, nkl := ks2.nkl + 1#32 }
      else ks2
    have hks3_ht : ks3.hdrTail = st.hdrTail := by
      dsimp only [ks3]
      by_cases hk : ks2.nkl.toNat < E.effV <;> simp only [hk, ↓reduceIte, hks2_ht]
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
            rw [hks3_ht, ht_eq, List.set_set]
          rw [hset3, List.getElem?_set_self (by wnf_omega), Option.getD_some]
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

private theorem k1_ana_push_nana {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState} {l vLit : BitVec 32}
    {flArr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (Jna : Cont [i32])
    (hmv : E.mv32.toNat = E.effV) (hsh_st : st.ShapesOk E) (hvLit : vLit = l >>> 1)
    (hm : K1AnaMem E kPtr (k1AnaMemState ks0 { st with flags := flArr }) R m)
    (hJna : ∀ s m',
      let st1 : KittenState := { st with flags := flArr }
      s = (if st1.nana.toNat < E.effV then
        { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
      else st1) ∧
      K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' → Jna (s.nana, ()) m') :
    wp Γ Q X
      (Expr.let_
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
              Expr.jump Jna (Arg.var p.fst, ())))
        (Expr.jump Jna (Arg.var st.nana, ())))
      m := by
  let st1 : KittenState := { st with flags := flArr }
  let st2 : KittenState :=
    if st1.nana.toNat < E.effV then
      { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
    else st1
  have hana_eq : (k1AnaMemState ks0 st1).ana.length = E.mv32.toNat := by
    dsimp only [k1AnaMemState, st1]; rw [hsh_st.ana_len, hmv]
  dsimp only [K1AnaMem] at hm
  have hJna_hold : Unit → _ := fun () => hJna
  clear hJna
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i mNa pk_ana hpk_ana _ hmNa
        have hna_mv : st.nana.toNat < E.effV := by
          have hc : st.nana.toNat < E.mv32.toNat := by assumption
          rwa [hmv] at hc
        rw [hpk_ana, hvLit] at hmNa
        let st2t : KittenState :=
          { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
        have hst2_eq : st2 = st2t := by
          dsimp only [st2, st2t]; exact k1a_ite_t (by dsimp only [st1]; exact hna_mv)
        have hna_eq : st2.nana = st.nana + 1#32 := by rw [hst2_eq]
        change Jna (st.nana + 1#32, ()) mNa
        rw [← hna_eq]
        have hmNa' : K1AnaMem E kPtr (k1AnaMemState ks0 st2t) R mNa := by
          dsimp only [st2t]
          exact k1_ana_mem_set (st := st1) flArr (st1.ana.set st1.nana.toNat (l >>> 1))
            (st1.nana + 1#32) hmNa
        exact hJna_hold () st2 mNa ⟨rfl, by rw [hst2_eq]; exact hmNa'⟩
    · ftactic =>
        have hna_ge : ¬ st.nana.toNat < E.effV := by
          have hc : ¬ st.nana.toNat < E.mv32.toNat := by assumption
          rwa [hmv] at hc
        have hst2_eq : st2 = st1 := by
          dsimp only [st2]; exact k1a_ite_f (by dsimp only [st1]; exact hna_ge)
        have hm1 : K1AnaMem E kPtr (k1AnaMemState ks0 st1) R m := hm
        rw [show st.nana = st2.nana from by rw [hst2_eq]]
        exact hJna_hold () st2 m ⟨rfl, by rw [hst2_eq]; exact hm1⟩

private theorem k1_ana_push_nkl {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 st2 : KittenState} {l nkl0 : BitVec 32}
    {R : Mem 64 → Prop} {m3 : Mem 64} (Jnkl : Cont [i32])
    (hE : E.Valid) (hmv : E.mv32.toNat = E.effV)
    (hst2_nkl : st2.nkl = nkl0) (hkl_l : st2.kl.length = E.effV)
    (hm3 : K1AnaMem E kPtr (k1AnaMemState ks0 st2) R m3)
    (hJnkl : ∀ s m',
      s = (if st2.nkl.toNat < E.effV then
        { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
      else st2) ∧
      K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' → Jnkl (s.nkl, ()) m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var nkl0, Arg.var E.mv32, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nkl0, ()) } fun p =>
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
                args := (Arg.var nkl0, Arg.imm 1, ()) } fun p =>
              Expr.jump Jnkl (Arg.var p.fst, ())))
        (Expr.jump Jnkl (Arg.var nkl0, ())))
      m3 := by
  let st3 : KittenState :=
    if st2.nkl.toNat < E.effV then
      { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
    else st2
  have _ := hE
  have hkl_eq : (k1AnaMemState ks0 st2).kl.length = E.mv32.toNat := by
    dsimp only [k1AnaMemState]; rw [hkl_l, hmv]
  dsimp only [K1AnaMem] at hm3
  have hJnkl_hold : Unit → _ := fun () => hJnkl
  clear hJnkl
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i mKl pk_kl hpk_kl _ hmKl
        have hnk_mv : st2.nkl.toNat < E.effV := by
          have hc : nkl0.toNat < E.mv32.toNat := by assumption
          rw [hmv] at hc; rw [hst2_nkl]; exact hc
        rw [hpk_kl] at hmKl
        let st3t : KittenState :=
          { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
        have hst3_eq : st3 = st3t := by dsimp only [st3, st3t]; exact k1a_ite_t hnk_mv
        have hnkl_eq : st3.nkl = nkl0 + 1#32 := by
          rw [hst3_eq]; dsimp only [st3t]; rw [hst2_nkl]
        change Jnkl (nkl0 + 1#32, ()) mKl
        rw [← hnkl_eq]
        have hmKl' : K1AnaMem E kPtr (k1AnaMemState ks0 st3t) R mKl := by
          dsimp only [st3t, K1AnaMem]; rw [hst2_nkl]; exact hmKl
        exact hJnkl_hold () st3 mKl ⟨rfl, by rw [hst3_eq]; exact hmKl'⟩
    · ftactic =>
        have hnk_ge : ¬ st2.nkl.toNat < E.effV := by
          have hc : ¬ nkl0.toNat < E.mv32.toNat := by assumption
          rw [hmv] at hc; rw [hst2_nkl]; exact hc
        have hst3_eq : st3 = st2 := by dsimp only [st3]; exact k1a_ite_f hnk_ge
        have hm3' : K1AnaMem E kPtr (k1AnaMemState ks0 st2) R m3 := hm3
        rw [← hst2_nkl, ← hst3_eq]
        exact hJnkl_hold () st3 m3 ⟨rfl, by rw [hst3_eq]; exact hm3'⟩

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
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp only [h, ↓reduceIte]
  have hst2_opn : st2.openCnt = st.openCnt := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp only [h, ↓reduceIte]
  have hst2_kl : st2.kl.length = E.effV := by
    dsimp only [st2, st1]
    by_cases h : st.nana.toNat < E.effV <;> simp only [h, ↓reduceIte, hsh_st.kl_len]
  refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.nana, ()))
    (fun s m3 => s = st2 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m3) ?_
    (fun Jna hJna => k1_ana_push_nana Jna hmv hsh_st hvLit hm hJna)
  rintro Jna _ m3 ⟨rfl, hm3⟩
  rw [Blocks.get_here]
  refine wp_join_state (ts := [i32, i32]) (α := KittenState)
    (fun s => (s.nkl, s.openCnt, ()))
    (fun s m4 => s = k1AnaLit E skip_v st l ∧
      K1AnaMem E kPtr (k1AnaMemState ks0 s) R m4) ?_ ?_
  · rintro Jvl _ m4 ⟨rfl, hm4⟩
    rw [Blocks.get_here]
    have hst2_na : st2.nana = (k1AnaLit E skip_v st l).nana := by
      rw [hkana_st2]; split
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
              K1AnaMem E kPtr (k1AnaMemState ks0 s) R m4) ?_
            (fun Jnkl hJnkl => k1_ana_push_nkl Jnkl hE hmv hst2_nkl hst2_kl hm3 fun s m' hs =>
              hJnkl s m' ⟨by rw [hs.1, hkana_st2, k1a_ite_f hntop], hs.2⟩)
          rintro Jnkl _ m4 ⟨rfl, hm4⟩
          rw [Blocks.get_here]
          have hop : (k1AnaLit E skip_v st l).openCnt = st.openCnt := by
            rw [hkana_st2, k1a_ite_f hntop]
            by_cases hkn : st2.nkl.toNat < E.effV
            · rw [k1a_ite_t hkn]; exact hst2_opn
            · rw [k1a_ite_f hkn]; exact hst2_opn
          rw [← hop]
          exact hJvl _ m4 ⟨rfl, hm4⟩

private theorem k1_ana_vlvl0_rsn {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 st st2 st3 : KittenState}
    {skip_v l vLit nant p_na p_nk : BitVec 32} {R : Mem 64 → Prop} {m4 : Mem 64}
    (Jf : Cont [i32, i32, i32])
    (hE : E.Valid) (hac : E.acap < Ref.dimacsBound)
    (hsh_st : st.ShapesOk E) (hv_mv : (l >>> 1).toNat < E.effV)
    (hvLit : vLit = l >>> 1) (hnant : nant = st.hdrTail[3]?.getD 0#32)
    (hacap_st : st.acap = BitVec.ofNat 32 E.acap)
    (hal_na : st.alen.toNat + nant.toNat ≤ E.acap)
    (hk_st3 : k1AnaLit E skip_v st l =
      let r0 := st3.rsn[(l >>> 1).toNat]?.getD 0#32
      let na := st3.hdrTail[3]?.getD 0#32
      if r0 ≠ 0xFFFFFFFF#32 ∧ st3.alen.toNat + na.toNat < E.acap then
        { st3 with
          arena := st3.arena.set (st3.alen.toNat + na.toNat) r0
          hdrTail := st3.hdrTail.set 3 (na + 1#32) }
      else st3)
    (hp_na : p_na = st2.nana) (hp_nk : p_nk = st3.nkl)
    (hst3_na : st3.nana = st2.nana) (hst3_rsn : st3.rsn = st.rsn)
    (hst3_ht : st3.hdrTail = st.hdrTail) (hst3_al : st3.alen = st.alen)
    (hst3_ar : st3.arena.length = E.acap)
    (hm4 : K1AnaMem E kPtr (k1AnaMemState ks0 st3) R m4)
    (hJf : ∀ s m', s = k1AnaLit E skip_v st l ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' →
      Jf (s.nana, s.nkl, s.hdrTail[3]?.getD 0#32, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var vLit, ()) }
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
          Expr.jump Jf (Arg.var p_na, Arg.var p_nk, Arg.var p_92.fst, ())) Blocks.nil)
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
      m4 := by
  have _ := hE
  have hv_rsn_len : vLit.toNat < (k1AnaMemState ks0 st3).rsn.length := by
    change vLit.toNat < st3.rsn.length; rw [hvLit, hst3_rsn, hsh_st.rsn_len]; exact hv_mv
  have hac_32 : st.acap.toNat = E.acap := by
    rw [hacap_st, BitVec.toNat_ofNat]; unfold Ref.dimacsBound at hac
    exact Nat.mod_eq_of_lt (by wnf_omega)
  have hal_na32 : (st.alen + nant).toNat = st.alen.toNat + nant.toNat := by
    unfold Ref.dimacsBound at hac; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by wnf_omega)]
  have har_eq_cap : (k1AnaMemState ks0 st3).arena.length = st.acap.toNat := by
    change st3.arena.length = st.acap.toNat; rw [hst3_ar, hac_32]
  dsimp only [K1AnaMem] at hm4
  sym =>
    fsteps_nogrp
    ftactic =>
      let r0_val := (k1AnaMemState ks0 st3).rsn[vLit.toNat]'hv_rsn_len
      have hr0_def : r0_val = st3.rsn[(l >>> 1).toNat]?.getD 0#32 := by
        dsimp only [r0_val, k1AnaMemState]
        have hv_l : (l >>> 1).toNat < st3.rsn.length := by rw [← hvLit]; exact hv_rsn_len
        simp only [hvLit, List.getElem?_eq_getElem hv_l, Option.getD_some]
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
        rw [hp_na, hp_nk, hfin_na, hfin_nk]
        exact hJf _ _ ⟨rfl, hm5⟩
      · intro Jant hJant
        have hm4_mem : K1AnaMem E kPtr (k1AnaMemState ks0 st3) R m4 := hm4
        have hJant_hold : Unit → _ := fun () => hJant
        clear hJant
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i _ pk_ar hpk_ar _ hmAr
              have hr0_ne' : r0_val ≠ 0xFFFFFFFF#32 := by assumption
              have hal_lt : st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap := by
                have hc : st.alen.toNat + nant.toNat < st.acap.toNat := by
                  first | assumption | (rw [← hal_na32]; assumption)
                rwa [hac_32, hnant, ← hst3_al, ← hst3_ht] at hc
              rw [hpk_ar] at hmAr
              let st4 : KittenState :=
                { st3 with
                  arena := st3.arena.set
                    (st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat) r0_val
                  hdrTail := st3.hdrTail.set 3 ((st3.hdrTail[3]?.getD 0#32) + 1#32) }
              have heq_k : st4 = k1AnaLit E skip_v st l := by
                dsimp only [st4]; rw [hk_st3]; dsimp only
                rw [k1a_ite_t ⟨by rwa [← hr0_def], hal_lt⟩, hr0_def]
              have hidx_eq : st.alen.toNat + nant.toNat =
                  st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat := by
                rw [hnant, hst3_al, hst3_ht]
              try rw [hal_na32] at hmAr
              rw [hidx_eq] at hmAr
              have hht4 : st4.hdrTail[3]?.getD 0#32 = nant + 1#32 := by
                dsimp only [st4]
                have hlen : 3 < st3.hdrTail.length := by
                  rw [hst3_ht, hsh_st.hdrTail_len]; wnf_omega
                rw [List.getElem?_set_self hlen, Option.getD_some, hst3_ht, ← hnant]
              change Jant (nant + 1#32, ()) _
              rw [← hht4]
              refine hJant_hold () st4 _ ⟨heq_k, ?_⟩
              dsimp only [st4, r0_val, K1AnaMem, k1AnaMemState] at hmAr ⊢
              exact hmAr
          · ftactic =>
              have hal_ge : ¬ st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap := by
                have hc : ¬ st.alen.toNat + nant.toNat < st.acap.toNat := by
                  first | assumption | (rw [← hal_na32]; assumption)
                rwa [hac_32, hnant, ← hst3_al, ← hst3_ht] at hc
              have heq_k : st3 = k1AnaLit E skip_v st l := by
                rw [hk_st3]; dsimp only; rw [k1a_ite_f (fun h => hal_ge h.2)]
              rw [hnant, ← hst3_ht]
              exact hJant_hold () st3 m4 ⟨heq_k, hm4_mem⟩
          · ftactic =>
              have hr0_eqf' : r0_val = 0xFFFFFFFF#32 := by assumption
              have heq_k : st3 = k1AnaLit E skip_v st l := by
                rw [hk_st3]; dsimp only; rw [k1a_ite_f (fun h => h.1 (by rwa [← hr0_def]))]
              rw [hnant, ← hst3_ht]
              exact hJant_hold () st3 m4 ⟨heq_k, hm4_mem⟩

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
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp only [h, ↓reduceIte]
  have hst2_rsn : st2.rsn = st.rsn := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp only [h, ↓reduceIte]
  have hst2_ht : st2.hdrTail = st.hdrTail := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp only [h, ↓reduceIte]
  have hst2_al : st2.alen = st.alen := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp only [h, ↓reduceIte]
  have hst2_kl : st2.kl.length = E.effV := by
    dsimp only [st2, st1]
    by_cases h : st.nana.toNat < E.effV <;> simp only [h, ↓reduceIte, hsh_st.kl_len]
  have hst2_ar : st2.arena.length = E.acap := by
    dsimp only [st2, st1]
    by_cases h : st.nana.toNat < E.effV <;> simp only [h, ↓reduceIte, hsh_st.arena_len]
  have hst3_na : st3.nana = st2.nana := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp only [h, ↓reduceIte]
  have hst3_rsn : st3.rsn = st.rsn := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp only [h, ↓reduceIte, hst2_rsn]
  have hst3_ht : st3.hdrTail = st.hdrTail := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp only [h, ↓reduceIte, hst2_ht]
  have hst3_al : st3.alen = st.alen := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp only [h, ↓reduceIte, hst2_al]
  have hst3_ar : st3.arena.length = E.acap := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp only [h, ↓reduceIte, hst2_ar]
  refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.nana, ()))
    (fun s m3 => s = st2 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m3) ?_
    (fun Jna hJna => k1_ana_push_nana Jna hmv hsh_st hvLit hm hJna)
  rintro Jna _ m3 ⟨rfl, hm3⟩
  rw [Blocks.get_here]
  refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.nkl, ()))
    (fun s m4 => s = st3 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m4) ?_
    (fun Jnkl hJnkl => k1_ana_push_nkl Jnkl hE hmv hst2_nkl hst2_kl hm3 hJnkl)
  rintro Jnkl _ m4 ⟨rfl, hm4⟩
  rw [Blocks.get_here]
  exact k1_ana_vlvl0_rsn Jf hE hac hsh_st hv_mv hvLit hnant hacap_st hal_na hk_st3 rfl rfl
    hst3_na hst3_rsn hst3_ht hst3_al hst3_ar hm4 hJf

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
      refine hal _ ?_ ?_ <;> by_cases hn : ks.nana.toNat < E.effV <;> simp only [hn, ↓reduceIte]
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
            have hht : 3 < stx.hdrTail.length := by rw [h2, hsh.hdrTail_len]; wnf_omega
            have hna1 : ((stx.hdrTail[3]?.getD 0#32) + 1#32).toNat =
                (stx.hdrTail[3]?.getD 0#32).toNat + 1 := by
              unfold Ref.dimacsBound at hac
              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by wnf_omega)]
            rw [List.getElem?_set_self hht, Option.getD_some, hna1]; wnf_omega
          · rw [k1a_ite_f ha]; exact hle'
        refine hstep _ ?_ ?_ ?_ <;>
          by_cases hn : ks.nana.toNat < E.effV <;> by_cases hk : ks.nkl.toNat < E.effV <;>
          simp only [hn, hk, ↓reduceIte, hle]
      · rw [k1a_ite_f hz]
        have hal : ∀ (stx : KittenState), stx.alen = ks.alen → stx.hdrTail = ks.hdrTail →
            stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat ≤ E.acap :=
          fun stx h1 h2 => by rwa [h1, h2]
        refine hal _ ?_ ?_ <;>
          by_cases hn : ks.nana.toNat < E.effV <;> by_cases hk : ks.nkl.toNat < E.effV <;>
          simp only [hn, hk, ↓reduceIte]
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

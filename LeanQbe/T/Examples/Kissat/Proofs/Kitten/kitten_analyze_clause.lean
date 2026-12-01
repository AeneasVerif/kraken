/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze_clause
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ana
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kitten_analyze_clause` (`Proofs.Kitten.kitten_analyze_clause`)

Proves `Func.wp Γ kitten_analyze_clause_body` against `kittenAnalyzeClauseSpec` under
`framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

@[reducible] private def K1AnaMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                  (kittenAnaRest E kPtr ks ⋆ R))))))))

@[reducible] private def k1AnaMemState (ks0 st : KittenState) : KittenState :=
  { st with nana := ks0.nana, nkl := ks0.nkl, openCnt := ks0.openCnt }

private theorem k1_ana_hdr_set3 (ks : KittenState) (na nk op : BitVec 32) :
    (((kittenHdrWords ks).set (68 / 4) na).set (64 / 4) nk).set (80 / 4) op =
      kittenHdrWords { ks with nana := na, nkl := nk, openCnt := op } := rfl

private theorem k1_ana_mem_set {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (fl' an' : List (BitVec 32)) (na' : BitVec 32)
    (hm : (array (t := i32) kPtr (kittenHdrWords (k1AnaMemState ks0 st)) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) st.lvlArr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fl' ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) an' ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) st.kl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) st.clOff ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) st.clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) st.arena ⋆
                    (kittenAnaRest E kPtr (k1AnaMemState ks0 st) ⋆ R))))))))) m) :
    K1AnaMem E kPtr (k1AnaMemState ks0 { st with flags := fl', ana := an', nana := na' }) R m :=
  hm

private theorem k1_ana_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 +
        (E.mv32 >>> (1 : Nat)) + (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hmv := kittenSub_mv32_toNat hE
  have hmc := kittenSub_mc32_toNat hE
  have h12 : ((12 : BitVec 32) * E.mv32).toNat = 12 * E.effV := by
    change (BitVec.ofNat 32 12 * E.mv32).toNat = 12 * E.effV
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hmv]
    rw [Nat.mod_eq_of_lt (by omega : 12 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 12 * E.effV < 2 ^ 32)]
  have hs1 : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by rw [k1_bv32_lshr_1, hmv]
  have hs2 : (E.mc32 <<< (2 : Nat)).toNat = 4 * E.maxCl := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hmc]; omega
  have hov : E.oClOff = 32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl := by
    simp only [KittenSub.oClOff, KittenSub.oWLink]
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add,
    h12, hs1, hs2]
  rw [show (32 : BitVec 32).toNat = 32 from rfl, show (4 : BitVec 64).toNat = 4 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV + E.effV / 2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl) * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by rw [hov]; omega : 4 * E.oClOff < 2 ^ 64)]
  rw [hov]; omega

private theorem k1_ana_sk_noop {E : KittenSub} {skip l : BitVec 32} {st : KittenState}
    (h1 : l >>> 1 = skip ∨ st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32 ∨
      (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32) :
    k1AnaLit E skip st l = st := by
  unfold k1AnaLit; dsimp only
  rcases h1 with h | h | h
  · rw [k1a_ite_t h]
  · by_cases hs : l >>> 1 = skip
    · rw [k1a_ite_t hs]
    · rw [k1a_ite_f hs, k1a_ite_t h]
  · by_cases hs : l >>> 1 = skip
    · rw [k1a_ite_t hs]
    · by_cases hv : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32
      · rw [k1a_ite_f hs, k1a_ite_t hv]
      · rw [k1a_ite_f hs, k1a_ite_f hv, k1a_ite_f h]

private theorem k1_anaLit_shapes {E : KittenSub} {skip : BitVec 32} {ks : KittenState}
    {l : BitVec 32} (hsh : ks.ShapesOk E) :
    (k1AnaLit E skip ks l).ShapesOk E := by
  unfold k1AnaLit; dsimp only
  split
  · exact hsh
  · split
    · exact hsh
    · split
      · split <;> split <;> try split
        all_goals exact { hsh with
          flags_len := by simp [hsh.flags_len]
          ana_len := by simp [hsh.ana_len]
          kl_len := by simp [hsh.kl_len] }
      · exact hsh

private theorem k1_anaPrefix_shapes {E : KittenSub} {skip : BitVec 32} {ks0 : KittenState}
    {off : Nat} (hsh : ks0.ShapesOk E) :
    ∀ n, (k1AnaPrefix E skip ks0 off n).ShapesOk E
  | 0 => hsh
  | n + 1 => k1_anaLit_shapes (k1_anaPrefix_shapes hsh n)

private theorem k1_ana_mem_cast {E : KittenSub} {kPtr : BitVec 64} {ks0 st1 st2 : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (heq : k1AnaMemState ks0 st1 = k1AnaMemState ks0 st2)
    (hm : K1AnaMem E kPtr (k1AnaMemState ks0 st1) R m) :
    K1AnaMem E kPtr (k1AnaMemState ks0 st2) R m := by
  rwa [← heq]

private theorem k1_ana_mark {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState} {skip_v l vlvl klvl vLit : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (Jf : Cont [i32, i32, i32])
    (flArr : List (BitVec 32))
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
    unfold k1AnaLit; dsimp only
    rw [k1a_ite_f hsk_ne, k1a_ite_f hv_nz, k1a_ite_t hfl0, ← hflArr]
  have hst2_nkl : st2.nkl = st.nkl := by dsimp only [st2, st1]; split <;> rfl
  have hst2_opn : st2.openCnt = st.openCnt := by dsimp only [st2, st1]; split <;> rfl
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
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hnk_mv : st2.nkl.toNat < E.effV := by
                      have hc : st.nkl.toNat < E.mv32.toNat := by assumption
                      rw [hmv] at hc; rw [hst2_nkl]; exact hc
                    have hnk_len : st.nkl.toNat < (k1AnaMemState ks0 st2).kl.length := by
                      dsimp only [k1AnaMemState, st2, st1]
                      split <;> simp [hsh_st.kl_len, hst2_nkl ▸ hnk_mv]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i _ pkl pkl_h _ hmKl
                        rw [pkl_h] at hmKl
                        let st3 : KittenState :=
                          { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
                        have heq_k : st3 = k1AnaLit E skip_v st l := by
                          dsimp only [st3]; rw [hkana_st2, k1a_ite_f hntop, k1a_ite_t hnk_mv]
                        rw [← hst2_nkl] at hmKl ⊢
                        exact hJnkl () st3 _ ⟨heq_k, hmKl⟩
                · ftactic =>
                    have hnk_ge : ¬ st2.nkl.toNat < E.effV := by
                      have hc : ¬ st.nkl.toNat < E.mv32.toNat := by assumption
                      rw [hmv] at hc; rw [hst2_nkl]; exact hc
                    rw [← hst2_nkl]
                    exact hJnkl () st2 m3
                      ⟨Eq.symm (by rw [hkana_st2, k1a_ite_f hntop, k1a_ite_f hnk_ge]), hm3⟩
  · intro Jna hJna_raw
    have hJna : Unit → ∀ s m',
        s = st2 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' → Jna (s.nana, ()) m' :=
      fun _ => hJna_raw
    clear hJna_raw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hna_mv : st.nana.toNat < E.effV := by
            have hc : st.nana.toNat < E.mv32.toNat := by assumption
            rwa [hmv] at hc
          have hna_len : st.nana.toNat < (k1AnaMemState ks0 st1).ana.length := by
            dsimp only [k1AnaMemState, st1]; rw [hsh_st.ana_len]; exact hna_mv
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ pna pna_h _ hmNa
              rw [pna_h, hvLit] at hmNa
              let st2t : KittenState :=
                { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
              have hst2_eq : st2 = st2t := by
                dsimp only [st2, st2t]; exact k1a_ite_t (by dsimp only [st1]; exact hna_mv)
              have hna_eq : st2.nana = st.nana + 1 := by rw [hst2_eq]; rfl
              rw [← hna_eq]
              refine hJna () st2 _ ⟨rfl, ?_⟩
              rw [hst2_eq]
              exact k1_ana_mem_set (st := st1) flArr (st1.ana.set st1.nana.toNat (l >>> 1))
                (st1.nana + 1#32) hmNa
      · ftactic =>
          have hna_ge : ¬ st.nana.toNat < E.effV := by
            have hc : ¬ st.nana.toNat < E.mv32.toNat := by assumption
            rwa [hmv] at hc
          have hst2_eq : st2 = st1 := by
            dsimp only [st2]; exact k1a_ite_f (by dsimp only [st1]; exact hna_ge)
          have hna_eq : st2.nana = st.nana := by rw [hst2_eq]
          rw [← hna_eq]
          refine hJna () st2 _ ⟨rfl, ?_⟩
          rw [hst2_eq]; exact hm

private theorem k1_ana_step {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState} {skip_v off sz i : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (L1 : Cont [i32, i32, i32, i32])
    (hac : E.acap < Ref.dimacsBound)
    (hmv : E.mv32.toNat = E.effV)
    (hi_lt : i.toNat < sz.toNat)
    (hst : st = k1AnaPrefix E skip_v ks0 off.toNat i.toNat)
    (hsh : ks0.ShapesOk E)
    (hspan : off.toNat + sz.toNat ≤ ks0.alen.toNat)
    (hal : ks0.alen.toNat ≤ E.acap)
    (hlit : (ks0.arena[off.toNat + i.toNat]?.getD 0#32).toNat < 2 * ks0.nv.toNat)
    (hnv : ks0.nv.toNat ≤ E.effV)
    (hm : K1AnaMem E kPtr (k1AnaMemState ks0 st) R m)
    (ih : ∀ st' : BitVec 32 × KittenState, ∀ m',
      sz.toNat - st'.1.toNat < sz.toNat - i.toNat →
      st'.1.toNat ≤ sz.toNat ∧ st'.2 = k1AnaPrefix E skip_v ks0 off.toNat st'.1.toNat ∧
        K1AnaMem E kPtr (k1AnaMemState ks0 st'.2) R m' →
        L1 (st'.2.nana, st'.2.nkl, st'.2.openCnt, st'.1, ()) m') :
    wp Γ Q X
      (Expr.load i32
        (Arg.var
          (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.setWidth 64 (off + i) * 4, ()).fst)
        fun ld_8 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var ld_8, Arg.imm 1, ()) }
          fun p_64 =>
        Expr.group (sig := [[i32, i32, i32]])
          (fun _Js_1 => Blocks.cons (fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var i, Arg.imm 1, ()) }
              fun p_65 =>
            Expr.jump L1 (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
              Arg.var p_65.fst, ())) Blocks.nil)
          fun Js =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
              args := (Arg.var p_64.fst, Arg.var skip_v, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_64.fst, ()) }
              fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oLvl)), Arg.var p.fst, ()) }
                fun p =>
              Expr.load i32 (Arg.var p.fst) fun ld_9 =>
              Expr.group (sig := [[i32, i32, i32]])
                (fun _Js_1 => Blocks.cons (fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
                  Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                    args := (Arg.var ld_9, Arg.imm 0, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_64.fst, ()) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                          Arg.var p.fst, ()) } fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld_10 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld_10, Arg.imm 2, ()) } fun p =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_64.fst, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p_64.fst, ()) } fun p_65 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_65.fst, Arg.imm 4, ()) } fun p_66 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                              Arg.var p_66.fst, ()) } fun p_67 =>
                        Expr.load i32 (Arg.var p_67.fst) fun ld_11 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.or i32,
                            args := (Arg.var ld_11, Arg.imm 2, ()) } fun p_68 =>
                        Expr.store (Arg.var p_68.fst) (Arg.var p.fst)
                          (Expr.group (sig := [[i32]])
                            (fun _Js_1 => Blocks.cons (fun p =>
                              Expr.group (sig := [[i32, i32]])
                                (fun _Js_2 => Blocks.cons (fun p_69 =>
                                  Expr.jump Js.fst (Arg.var p.fst, Arg.var p_69.fst,
                                    Arg.var p_69.snd.fst, ())) Blocks.nil)
                                fun Js =>
                                Expr.let_
                                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                    args := (Arg.var ld_9, Arg.var ks0.lvl, ()) } fun p =>
                                Expr.jnz (Arg.var p.fst)
                                  (Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var st.openCnt, Arg.imm 1, ()) } fun p =>
                                    Expr.jump Js.fst (Arg.var st.nkl, Arg.var p.fst, ()))
                                  (Expr.group (sig := [[i32]])
                                    (fun _Js_2 => Blocks.cons (fun p =>
                                      Expr.jump Js.fst (Arg.var p.fst, Arg.var st.openCnt, ()))
                                      Blocks.nil)
                                    fun Js =>
                                    Expr.let_
                                      { sig := [i32, i32],
                                        code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                        args := (Arg.var st.nkl, Arg.var E.mv32, ()) } fun p =>
                                    Expr.jnz (Arg.var p.fst)
                                      (Expr.let_
                                        { sig := [i32], code := OpCode.zext 32 64,
                                          args := (Arg.var st.nkl, ()) } fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                                              Arg.var p.fst, ()) } fun p =>
                                        Expr.store (Arg.var ld_8) (Arg.var p.fst)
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
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var st.nana, ()) } fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)),
                                      Arg.var p.fst, ()) } fun p =>
                                Expr.store (Arg.var p_64.fst) (Arg.var p.fst)
                                  (Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var st.nana, Arg.imm 1, ()) } fun p =>
                                    Expr.jump Js.fst (Arg.var p.fst, ())))
                              (Expr.jump Js.fst (Arg.var st.nana, ()))))
                      (Expr.jump Js.fst (Arg.var st.nana, Arg.var st.nkl, Arg.var st.openCnt, ())))
                  (Expr.jump Js.fst (Arg.var st.nana, Arg.var st.nkl, Arg.var st.openCnt, ())))
            (Expr.jump Js.fst (Arg.var st.nana, Arg.var st.nkl, Arg.var st.openCnt, ())))
      m := by
  have hi1 : (i + 1#32).toNat = i.toNat + 1 := by
    unfold Ref.dimacsBound at hac
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hoi_cap : off.toNat + i.toNat < E.acap := by omega
  have hoi_32 : off.toNat + i.toNat < 2 ^ 32 := by unfold Ref.dimacsBound at hac; omega
  have hoi_eq : (off + i).toNat = off.toNat + i.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hoi_32]
  obtain ⟨_, _, _, _, _, _, hfr_eq⟩ := k1AnaPrefix_frame E skip_v ks0 off.toNat i.toNat
  rw [← hst] at hfr_eq
  have har : st.arena = ks0.arena := by rw [hfr_eq]
  have hsh_st : st.ShapesOk E := by rw [hst]; exact k1_anaPrefix_shapes hsh i.toNat
  have hoi_ks : off.toNat + i.toNat < ks0.arena.length := by rw [hsh.arena_len]; exact hoi_cap
  let l := ks0.arena[off.toNat + i.toNat]'hoi_ks
  have hl_get : ks0.arena[off.toNat + i.toNat]?.getD 0#32 = l := by
    rw [List.getElem?_eq_getElem hoi_ks, Option.getD_some]
  have hl : l.toNat < 2 * ks0.nv.toNat := by rw [← hl_get]; exact hlit
  have hoi_len : (off + i).toNat < st.arena.length := by
    rw [hsh_st.arena_len, hoi_eq]; exact hoi_cap
  have hl_st_add : st.arena[(off + i).toNat]'hoi_len = l := by simp only [l, har, hoi_eq]
  have hl_st : st.arena[off.toNat + i.toNat]?.getD 0#32 = l := by rw [har]; exact hl_get
  obtain ⟨hv_eq, _⟩ := k1_bv32_div2_lt hl
  have hv_mv : (l >>> 1).toNat < E.effV := by rw [hv_eq]; omega
  have hv_lvl_len : (l >>> 1).toNat < st.lvlArr.length := by rw [hsh_st.lvlArr_len]; exact hv_mv
  have hv_fl_len : (l >>> 1).toNat < st.flags.length := by rw [hsh_st.flags_len]; exact hv_mv
  have hmod_eq : (off.toNat + i.toNat) % 2 ^ 32 = (off + i).toNat := by
    rw [Nat.mod_eq_of_lt hoi_32, hoi_eq]
  have hmod_len : (off.toNat + i.toNat) % 2 ^ 32 < st.arena.length := by
    rw [hmod_eq]; exact hoi_len
  have hmod_arena : st.arena[(off.toNat + i.toNat) % 2 ^ 32]'hmod_len = l := by
    simp only [hmod_eq]; exact hl_st_add
  have hv_eq_mod :
      (st.arena[(off.toNat + i.toNat) % 2 ^ 32]'hmod_len >>> 1).toNat = (l >>> 1).toNat := by
    rw [hmod_arena]
  have hv_mod_lvl :
      (st.arena[(off.toNat + i.toNat) % 2 ^ 32]'hmod_len >>> 1).toNat < st.lvlArr.length := by
    rw [hv_eq_mod]; exact hv_lvl_len
  have hv_mod_fl :
      (st.arena[(off.toNat + i.toNat) % 2 ^ 32]'hmod_len >>> 1).toNat < st.flags.length := by
    rw [hv_eq_mod]; exact hv_fl_len
  have hst_lvl_eq : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvlArr[(l >>> 1).toNat]'hv_lvl_len :=
    by rw [List.getElem?_eq_getElem hv_lvl_len, Option.getD_some]
  have hst_fl_eq : st.flags[(l >>> 1).toNat]?.getD 0#32 = st.flags[(l >>> 1).toNat]'hv_fl_len := by
    rw [List.getElem?_eq_getElem hv_fl_len, Option.getD_some]
  have hv_add_lvl : (st.arena[(off + i).toNat]'hoi_len >>> 1).toNat < st.lvlArr.length := by
    rw [hl_st_add]; exact hv_lvl_len
  have hv_add_fl : (st.arena[(off + i).toNat]'hoi_len >>> 1).toNat < st.flags.length := by
    rw [hl_st_add]; exact hv_fl_len
  have hnext_eq : k1AnaPrefix E skip_v ks0 off.toNat (i.toNat + 1) = k1AnaLit E skip_v st l := by
    rw [hst]
    change k1AnaLit E skip_v (k1AnaPrefix E skip_v ks0 off.toNat i.toNat)
      ((k1AnaPrefix E skip_v ks0 off.toNat i.toNat).arena[off.toNat + i.toNat]?.getD 0#32) = _
    rw [← hst]; exact congrArg (k1AnaLit E skip_v st) hl_st
  dsimp only [K1AnaMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := [i32, i32, i32]) (α := KittenState)
        (fun s => (s.nana, s.nkl, s.openCnt, ()))
        (fun s m3 => s = k1AnaLit E skip_v st l ∧
          K1AnaMem E kPtr (k1AnaMemState ks0 s) R m3) ?_ ?_
      · rintro Jv s m3 ⟨rfl, hm3⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ih (i + 1#32, k1AnaLit E skip_v st l) m3 (by dsimp only; rw [hi1]; omega)
              ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1, hnext_eq], hm3⟩
      · intro Jv hJv
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsk_ne : l >>> 1 ≠ skip_v := by
                have hc : (st.arena[(off + i).toNat]'hoi_len >>> 1) ≠ skip_v := by assumption
                rwa [hl_st_add] at hc
              refine wp_join_state (ts := [i32, i32, i32]) (α := KittenState)
                (fun s => (s.nana, s.nkl, s.openCnt, ()))
                (fun s m3 => s = k1AnaLit E skip_v st l ∧
                  K1AnaMem E kPtr (k1AnaMemState ks0 s) R m3) ?_ ?_
              · rintro Jf s m3 ⟨rfl, hm3⟩
                rw [Blocks.get_here]; exact hJv _ _ ⟨rfl, hm3⟩
              · intro Jf hJf
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hv_nz : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 ≠ 0#32 := by
                        have hc : BitVec.toNat 0#32 <
                            (st.lvlArr[(st.arena[(off.toNat + i.toNat) % 2 ^ 32]'hmod_len >>>
                              1).toNat]'hv_mod_lvl).toNat := by assumption
                        simp only [hmod_arena] at hc
                        rw [hst_lvl_eq]; intro hz; rw [hz] at hc; exact absurd hc (by decide)
                      have hfl0 : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32 := by
                        have hc :
                            ((st.flags[(st.arena[(off.toNat + i.toNat) % 2 ^ 32]'hmod_len >>>
                              1).toNat]'hv_mod_fl) &&& 2#32) = 0#32 := by assumption
                        simp only [hmod_arena] at hc
                        rw [hst_fl_eq]; exact hc
                      rename_i _ p_fl p_fl_h _ hmFl
                      have hfl_add :
                          st.flags[(st.arena[(off + i).toNat]'hoi_len >>> 1).toNat]'hv_add_fl =
                            st.flags[(l >>> 1).toNat]?.getD 0#32 := by
                        simp only [hl_st_add]; exact hst_fl_eq.symm
                      have hv_add :
                          (st.arena[(off + i).toNat]'hoi_len >>> 1).toNat = (l >>> 1).toNat := by
                        simp only [hl_st_add]
                      have hflArr : p_fl = st.flags.set (l >>> 1).toNat
                          (st.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32) := by
                        rw [p_fl_h, hfl_add, hv_add]
                      have hmFl' : K1AnaMem E kPtr
                          (k1AnaMemState ks0 { st with flags := p_fl }) R _ :=
                        k1_ana_mem_set (st := st) p_fl st.ana st.nana hmFl
                      have hst_lvl : ks0.lvl = st.lvl := by rw [hfr_eq]
                      simp only [hl_st_add]
                      refine k1_ana_mark Jf p_fl hmv hsh_st hsk_ne hv_nz hfl0
                        hst_lvl_eq.symm hst_lvl ?_ hflArr hmFl' hJf
                      · rfl
                  · ftactic =>
                      have hfl_nz : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
                        have hc :
                            ((st.flags[(st.arena[(off.toNat + i.toNat) % 2 ^ 32]'hmod_len >>>
                              1).toNat]'hv_mod_fl) &&& 2#32) ≠ 0#32 := by assumption
                        simp only [hmod_arena] at hc
                        rw [hst_fl_eq]; exact hc
                      exact ⟨(k1_ana_sk_noop (Or.inr (Or.inr hfl_nz))).symm, hm⟩
                  · ftactic =>
                      have hv0 : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32 := by
                        have hc : ¬ BitVec.toNat 0#32 <
                            (st.lvlArr[(st.arena[(off + i).toNat]'hoi_len >>> 1).toNat]'
                              hv_add_lvl).toNat := by assumption
                        simp only [hl_st_add] at hc
                        rw [hst_lvl_eq]
                        exact BitVec.eq_of_toNat_eq (by
                          have hz : BitVec.toNat 0#32 = 0 := rfl; omega)
                      exact ⟨(k1_ana_sk_noop (Or.inr (Or.inl hv0))).symm, hm⟩
          · ftactic =>
              have hsk_eq : l >>> 1 = skip_v := by
                have hc : st.arena[(off + i).toNat]'hoi_len >>> 1 = skip_v := by assumption
                rwa [hl_st_add] at hc
              exact ⟨(k1_ana_sk_noop (Or.inl hsk_eq)).symm, hm⟩

private theorem k1_ana_exit_mem {E : KittenSub} {kPtr : BitVec 64} {ks st : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) kPtr
      ((((kittenHdrWords (k1AnaMemState ks st)).set (68 / 4) st.nana).set (64 / 4) st.nkl).set
        (80 / 4) st.openCnt) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) (k1AnaMemState ks st).lvlArr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) (k1AnaMemState ks st).flags ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) (k1AnaMemState ks st).ana ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) (k1AnaMemState ks st).kl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
                (k1AnaMemState ks st).clOff ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
                  (k1AnaMemState ks st).clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                    (k1AnaMemState ks st).arena ⋆
                    (kittenAnaRest E kPtr (k1AnaMemState ks st) ⋆ R))))))))) m) :
    (kittenMem E kPtr st ⋆ R) m := by
  rw [k1_ana_hdr_set3] at hm
  have h0 : { k1AnaMemState ks st with nana := st.nana, nkl := st.nkl, openCnt := st.openCnt } =
      st := by cases st; rfl
  rw [h0] at hm
  have heq_lvl : (k1AnaMemState ks st).lvlArr = st.lvlArr := rfl
  have heq_fl : (k1AnaMemState ks st).flags = st.flags := rfl
  have heq_an : (k1AnaMemState ks st).ana = st.ana := rfl
  have heq_kl : (k1AnaMemState ks st).kl = st.kl := rfl
  have heq_co : (k1AnaMemState ks st).clOff = st.clOff := rfl
  have heq_cs : (k1AnaMemState ks st).clSz = st.clSz := rfl
  have heq_ar : (k1AnaMemState ks st).arena = st.arena := rfl
  have heq_rst : kittenAnaRest E kPtr (k1AnaMemState ks st) = kittenAnaRest E kPtr st := rfl
  rw [heq_lvl, heq_fl, heq_an, heq_kl, heq_co, heq_cs, heq_ar, heq_rst] at hm
  rw [kittenMem_eq_ana E kPtr st]; simpa only [sep_assoc] using hm

private theorem k1_ana_exit {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks st : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hkh_st : (kittenHdrWords (k1AnaMemState ks st)).length = 32)
    (hm : K1AnaMem E kPtr (k1AnaMemState ks st) R m)
    (hret : ∀ m', (kittenMem E kPtr st ⋆ R) m' → Q () m') :
    wp Γ Q X
      (Expr.store (Arg.var (t := i32) st.nana)
        (Arg.var (kPtr + BitVec.ofNat 64 17 * 4, ()).fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 16, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
            fun p =>
          Expr.store (Arg.var (t := i32) st.nkl) (Arg.var p.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 20, ()) }
              fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
              Expr.store (Arg.var (t := i32) st.openCnt) (Arg.var p.fst) (Expr.ret ()))))
      m := by
  dsimp only [K1AnaMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i
        _ p17 p17_h _ _
        _ p16 p16_h _ _
        _ p20 p20_h _ hmFin
      rw [p20_h, p16_h, p17_h] at hmFin
      exact k1_ana_exit_mem hmFin

/-- FrameCalc `Func.wp` proof for `kitten_analyze_clause`. -/
public theorem kitten_analyze_clause_wp (Γ : Env) :
    ∀ args m Q X, kittenAnalyzeClauseSpec args m Q X →
      Func.wp Γ kitten_analyze_clause_body args m Q X := by
  rintro ⟨kPtr, cid, skip_v, ⟨⟩⟩ m Q X
    ⟨E, P, ks, idx, R, ⟨hE, hinv, hcid, hvdec, hlits, hskip⟩, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := hinv.shapes; have hnv := hinv.nv_le; have hnc := hinv.nc_le
  have hmv : ks.max_v = E.mv32 := hinv.max_v_eq
  have hmc : ks.max_cl = E.mc32 := hinv.max_cl_eq
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h2 : (kittenHdrWords ks)[8 / 4]'(by omega) = ks.lvl := rfl
  have h16 : (kittenHdrWords ks)[64 / 4]'(by omega) = ks.nkl := rfl
  have h17 : (kittenHdrWords ks)[68 / 4]'(by omega) = ks.nana := rfl
  have h20 : (kittenHdrWords ks)[80 / 4]'(by omega) = ks.openCnt := rfl
  have h21 : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[92 / 4]'(by omega) = E.mc32 := by rw [← hmc]; rfl
  have hcid_co : cid.toNat < ks.clOff.length := by rw [hsh.clOff_len]; omega
  have hcid_cs : cid.toNat < ks.clSz.length := by rw [hsh.clSz_len]; omega
  let off := ks.clOff[cid.toNat]'hcid_co
  let sz := ks.clSz[cid.toNat]'hcid_cs
  have hwf := hinv.cl_wf cid.toNat hcid
  have hspan : off.toNat + sz.toNat ≤ ks.alen.toNat := by
    have := hwf.2.1
    dsimp only [off, sz, kittenClauseOff, kittenClauseSize] at this ⊢
    rw [List.getElem?_eq_getElem hcid_co, List.getElem?_eq_getElem hcid_cs,
      Option.getD_some, Option.getD_some] at this
    exact this
  have hal := hinv.alen_le
  have hbd : kittenClauseOff ks cid.toNat + kittenClauseSize ks cid.toNat ≤ ks.arena.length := by
    rw [hsh.arena_len]
    dsimp only [kittenClauseOff, kittenClauseSize]
    rw [List.getElem?_eq_getElem hcid_co, List.getElem?_eq_getElem hcid_cs,
      Option.getD_some, Option.getD_some]
    exact Nat.le_trans hspan hal
  have hlit_lt : ∀ n < sz.toNat,
      (ks.arena[off.toNat + n]?.getD 0#32).toNat < 2 * ks.nv.toNat := fun n hn => by
    have hmem : (ks.arena[off.toNat + n]?.getD 0#32).toNat ∈
        kittenClauseLits ks cid.toNat := (kitten_mem_clauseLits_iff hbd).mpr ⟨n, by
      dsimp only [kittenClauseSize]
      rw [List.getElem?_eq_getElem hcid_cs, Option.getD_some]; exact hn, by
      simp only [off, kittenClauseOff, List.getElem?_eq_getElem hcid_co, Option.getD_some]⟩
    exact hwf.2.2.1 _ hmem
  have hptr_lv : kPtr + BitVec.ofNat 64 32 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl
  have hptr_fl := k1_ptr_flags kPtr hE
  have hptr_an := k1_ptr_ana kPtr hE
  have hptr_kl := k1_ptr_kl kPtr hE
  have hptr_co := k1_ana_ptr_cloff kPtr hE
  have hptr_cs := k1_ptr_clsz_step kPtr hE
  have hptr_ar := k1_ptr_arena_step kPtr hE
  unfold Func.wp kitten_analyze_clause_body
  simp only [kittenMem_eq_ana, sep_assoc] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [h21, h23, hptr_lv, hptr_fl, hptr_an, hptr_kl, hptr_co, hptr_cs, hptr_ar]
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_while_state (ts := [i32, i32, i32, i32]) (α := BitVec 32 × KittenState)
            (fun st => (st.2.nana, st.2.nkl, st.2.openCnt, st.1, ()))
            (fun st => sz.toNat - st.1.toNat)
            (fun st m' =>
              st.1.toNat ≤ sz.toNat ∧
              st.2 = k1AnaPrefix E skip_v ks off.toNat st.1.toNat ∧
              K1AnaMem E kPtr (k1AnaMemState ks st.2) R m')
            ?_ ?_
          · intro L1 hL
            exact wp_jump_state
              (proj := fun st : BitVec 32 × KittenState =>
                (st.2.nana, st.2.nkl, st.2.openCnt, st.1, ()))
              (0#32, ks) rfl
              (hL (0#32, ks) m ⟨Nat.zero_le _, rfl, hm⟩)
          · rintro L1 ⟨i, st⟩ m'' ⟨hi_le, hst, hm''⟩ ih
            rw [Blocks.get_here]
            dsimp only at hi_le hst hm'' ⊢
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hi_lt : i.toNat < sz.toNat := by assumption
                  exact k1_ana_step L1 hac.2 (kittenSub_mv32_toNat hE) hi_lt hst hsh hspan hal
                    (hlit_lt i.toNat hi_lt) hnv hm'' ih
              · ftactic =>
                  have hi_eq : i.toNat = sz.toNat := by
                    have hc : ¬ i.toNat < sz.toNat := by assumption
                    omega
                  obtain ⟨fl_f, an_f, na_f, op_f, kl_f, nk_f, hfr_eq⟩ :=
                    k1AnaPrefix_frame E skip_v ks off.toNat i.toNat
                  rw [← hst] at hfr_eq
                  have hkh_st : (kittenHdrWords (k1AnaMemState ks st)).length = 32 := by
                    have htl : (k1AnaMemState ks st).hdrTail = ks.hdrTail := by
                      dsimp only [k1AnaMemState]; rw [hfr_eq]
                    exact kittenHdrWords_length (htl ▸ hsh.hdrTail_len)
                  exact k1_ana_exit hkh_st hm'' fun mFin hmFin' => by
                    have hent := k1AnaPrefix_entails hE hinv hcid hvdec hlits hskip
                    have hst_fin : st = k1AnaPrefix E skip_v ks (kittenClauseOff ks cid.toNat)
                        (kittenClauseSize ks cid.toNat) := by
                      rw [hst, hi_eq]
                      simp only [off, sz, kittenClauseOff, kittenClauseSize,
                        List.getElem?_eq_getElem hcid_co, List.getElem?_eq_getElem hcid_cs,
                        Option.getD_some]
                    rw [hst_fin] at hmFin'
                    exact hQ _ _ ⟨hent.1, hent.2.1, hent.2.2.1, hent.2.2.2.1, hent.2.2.2.2⟩ hmFin'

end LeanQbe.T.Examples.Kissat.Proofs.Kitten

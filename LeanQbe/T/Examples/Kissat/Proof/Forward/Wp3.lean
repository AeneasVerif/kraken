/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Lemmas
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Lemmas1
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics

/-!
# Forward WP Proofs Part 3 (`Proof.Forward.Wp3`)

`kissat_forward_check_clause_wp` (`fullFwdCheckClM7Spec`).

Zero legacy imports (`Full*`, `PatchModule`, `Solver`), `0` `@[expose]` on theorems/lemmas,
every file `<= 1,500`L, every decl `<= 450`L, every line `<= 100` cols.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Forward

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
open LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
open Kraken.Bedrock2.Test

open scoped FullArenaTactics

local macro "fwd_call" h:term : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

private abbrev qL {ts rs : List Ty} (op : OpCode ts rs) (args : Tup (Arg Val) ts)
    (k : Tup Val rs → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ { sig := ts, code := op, args := args } k
private abbrev qA64 (a b : Arg Val i64) := qL (OpCode.add i64) (a, b, ())
private abbrev qS64 (a b : Arg Val i64) := qL (OpCode.sub i64) (a, b, ())
private abbrev qM64 (a b : Arg Val i64) := qL (OpCode.mul i64) (a, b, ())
private abbrev qShl (a b : Arg Val i64) := qL (OpCode.shl i64) (a, b, ())
private abbrev qA32 (a b : Arg Val i32) := qL (OpCode.add i32) (a, b, ())
private abbrev qO32 (a b : Arg Val i32) := qL (OpCode.or i32) (a, b, ())
private abbrev qN32 (a b : Arg Val i32) := qL (OpCode.and i32) (a, b, ())
private abbrev qX32 (a b : Arg Val i32) := qL (OpCode.xor i32) (a, b, ())
private abbrev qZ32 (a : Arg Val i32) := qL (OpCode.zext 32 64) (a, ())
private abbrev qSx (a : Arg Val i32) := qL (OpCode.sext 32 64) (a, ())
private abbrev qTr (a : Arg Val i32) := qL (OpCode.trunc 32 8) (a, ())
private abbrev qC32 (c : CmpOp) (a b : Arg Val i32) := qL (OpCode.cmp c i32 Ty.bool) (a, b, ())
private abbrev qC64 (c : CmpOp) (a b : Arg Val i64) := qL (OpCode.cmp c i64 Ty.bool) (a, b, ())

private abbrev s6aFwdPostFilterExpr (c : FullCfg) (cref hdr sz iv nsz : Val i32)
    (L : Cont [i32, i32]) : Expr Val Cont [Ty.bool] :=
    (qC32 CmpOp.uge (Arg.var (iv, nsz, ()).snd.fst) (Arg.var (hdr, sz, ()).snd.fst) fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm true, ()))
      (qC32 CmpOp.eq (Arg.var (iv, nsz, ()).snd.fst) (Arg.imm 0) fun p =>
      Expr.jnz (Arg.var p.fst)
        (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
        qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
        qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
        qO32 (Arg.var (hdr, sz, ()).fst) (Arg.imm 524288) fun p_1 =>
        Expr.store (Arg.var p_1.fst) (Arg.var p.fst)
          (qA64 (Arg.var (c.hdr, cref, ()).fst) (Arg.imm 472) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          qA64 (Arg.var ld) (Arg.imm 3) fun p =>
          qZ32 (Arg.var (hdr, sz, ()).snd.fst) fun p_2 =>
          qA64 (Arg.var p.fst) (Arg.var p_2.fst) fun p =>
          qA64 (Arg.var (c.hdr, cref, ()).fst) (Arg.imm 472) fun p_3 =>
          Expr.store (Arg.var p.fst) (Arg.var p_3.fst)
            (qA64 (Arg.var (c.hdr, cref, ()).fst) (Arg.imm 1024) fun p =>
            Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm false, ())))))
        (qC32 CmpOp.eq (Arg.var (iv, nsz, ()).snd.fst) (Arg.imm 1) fun p =>
        Expr.jnz (Arg.var p.fst)
          (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
          qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
          qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
          qO32 (Arg.var (hdr, sz, ()).fst) (Arg.imm 524288) fun p_1 =>
          Expr.store (Arg.var p_1.fst) (Arg.var p.fst)
            (qA64 (Arg.var (c.hdr, cref, ()).fst) (Arg.imm 472) fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld =>
            qA64 (Arg.var ld) (Arg.imm 3) fun p =>
            qZ32 (Arg.var (hdr, sz, ()).snd.fst) fun p_2 =>
            qA64 (Arg.var p.fst) (Arg.var p_2.fst) fun p =>
            qA64 (Arg.var (c.hdr, cref, ()).fst) (Arg.imm 472) fun p_3 =>
            Expr.store (Arg.var p.fst) (Arg.var p_3.fst)
              (qSx (Arg.imm 0) fun p =>
              qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
              qA64 (Arg.var c.pTmp) (Arg.var p.fst) fun p =>
              Expr.load i32 (Arg.var p.fst) fun ld =>
              Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
                (Arg.var (c.hdr, cref, ()).fst, Arg.var ld, ())
                fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_flush_units"
                  (Arg.var (c.hdr, cref, ()).fst, ()) fun p
                  =>
                Expr.ret (Arg.var p.fst, ())) (Expr.ret (Arg.imm false, ())))))
          (qC32 CmpOp.eq (Arg.var (iv, nsz, ()).snd.fst) (Arg.imm 2) fun p =>
          Expr.jnz (Arg.var p.fst)
            (qSx (Arg.imm 0) fun p =>
            qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
            qA64 (Arg.var c.pTmp) (Arg.var p.fst) fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
            qSx (Arg.imm 1) fun p =>
            qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
            qA64 (Arg.var c.pTmp) (Arg.var p.fst) fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld_1 =>
            Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
              (Arg.var (c.hdr, cref, ()).fst, Arg.var ld,
              Arg.var ld_1, ())
              fun p =>
            qC64 CmpOp.eq (Arg.var p.fst) (Arg.imm 20) fun p_1 =>
            Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm false, ()))
              (qC64 CmpOp.eq (Arg.var p.fst) (Arg.imm 2) fun p =>
              Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm true, ()))
                (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
                qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
                qO32 (Arg.var (hdr, sz, ()).fst) (Arg.imm 524288) fun p_2 =>
                qO32 (Arg.var p_2.fst) (Arg.imm 16777216) fun p_3 =>
                Expr.store (Arg.var p_3.fst) (Arg.var p.fst)
                  (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
                  qA64 (Arg.var p.fst) (Arg.imm 3) fun p =>
                  qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                  qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
                  Expr.store (Arg.var ld) (Arg.var p.fst)
                    (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
                    qA64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                    qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                    qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
                    Expr.store (Arg.var ld_1) (Arg.var p.fst)
                      (qA64 (Arg.var (c.hdr, cref, ()).fst) (Arg.imm 472) fun p =>
                      Expr.load i64 (Arg.var p.fst) fun ld =>
                      qA64 (Arg.var ld) (Arg.imm 3) fun p =>
                      qZ32 (Arg.var (hdr, sz, ()).snd.fst) fun p_4 =>
                      qA64 (Arg.var p.fst) (Arg.var p_4.fst) fun p =>
                      qA64 (Arg.var (c.hdr, cref, ()).fst) (Arg.imm 472) fun p_5 =>
                      Expr.store (Arg.var p.fst) (Arg.var p_5.fst)
                        (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_flush_units"
                          (Arg.var (c.hdr, cref, ()).fst, ())
                          fun p =>
                        Expr.ret (Arg.var p.fst, ()))))))))
            (Expr.group (fun (Js : Tup Cont [[i32]]) =>
      Blocks.cons (fun (p : Tup Val [i32]) =>
                qC32 CmpOp.ult (Arg.var p.fst) (Arg.var (iv, nsz, ()).snd.fst) fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p_2 =>
                  qA64 (Arg.var p_2.fst) (Arg.imm 3) fun p_3 =>
                  qZ32 (Arg.var p.fst) fun p_4 =>
                  qA64 (Arg.var p_3.fst) (Arg.var p_4.fst) fun p_5 =>
                  qM64 (Arg.var p_5.fst) (Arg.imm 4) fun p_6 =>
                  qA64 (Arg.var c.pArena) (Arg.var p_6.fst) fun p_7 =>
                  qZ32 (Arg.var p.fst) fun p_8 =>
                  qM64 (Arg.var p_8.fst) (Arg.imm 4) fun p_9 =>
                  qA64 (Arg.var c.pTmp) (Arg.var p_9.fst) fun p_10 =>
                  Expr.load i32 (Arg.var p_10.fst) fun ld =>
                  Expr.store (Arg.var ld) (Arg.var p_7.fst)
                    (qA32 (Arg.var p.fst) (Arg.imm 1) fun p =>
                    Expr.jump Js.fst (Arg.var p.fst, ())))
                  (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
                  qA64 (Arg.var p.fst) (Arg.imm 2) fun p =>
                  qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                  qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
                  Expr.store (Arg.var (iv, nsz, ()).snd.fst) (Arg.var p.fst)
                    (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
                    qA64 (Arg.var p.fst) (Arg.imm 1) fun p =>
                    qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                    qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
                    Expr.store (t := i32) (Arg.imm 2) (Arg.var p.fst)
                      (Expr.group (fun (_Js : Tup Cont [[i32]]) =>
      Blocks.cons (fun (p : Tup Val [i32]) =>
                          qO32 (Arg.var p.fst) (Arg.imm 16777216) fun p =>
                          qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p_2 =>
                          qM64 (Arg.var p_2.fst) (Arg.imm 4) fun p_3 =>
                          qA64 (Arg.var c.pArena) (Arg.var p_3.fst) fun p_4 =>
                          Expr.store (Arg.var p.fst) (Arg.var p_4.fst)
                            (Expr.jump (L, ()).fst
                              (Arg.var p.fst, Arg.var (iv, nsz, ()).snd.fst, ()))) Blocks.nil) fun
                        Js =>
                      qN32 (Arg.var (hdr, sz, ()).fst) (Arg.imm 8388608) fun p =>
                      qC32 CmpOp.eq (Arg.var p.fst) (Arg.imm 0) fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
                        qA64 (Arg.var p.fst) (Arg.imm 3) fun p =>
                        qZ32 (Arg.var (hdr, sz, ()).snd.fst) fun p_2 =>
                        qA64 (Arg.var p.fst) (Arg.var p_2.fst) fun p =>
                        qS64 (Arg.var p.fst) (Arg.imm 1) fun p =>
                        qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                        qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
                        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
                          (qO32 (Arg.var (hdr, sz, ()).fst) (Arg.imm 8388608) fun p =>
                          qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p_3 =>
                          qM64 (Arg.var p_3.fst) (Arg.imm 4) fun p_4 =>
                          qA64 (Arg.var c.pArena) (Arg.var p_4.fst) fun p_5 =>
                          Expr.store (Arg.var p.fst) (Arg.var p_5.fst)
                            (Expr.jump Js.fst (Arg.var p.fst, ()))))
                        (Expr.jump Js.fst (Arg.var (hdr, sz, ()).fst, ())))))) Blocks.nil) fun Js
              =>
            Expr.jump Js.fst (Arg.imm 0, ()))))))

private theorem fwd_post_filter_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" fullAddUnitSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" fullAddBinSpec)
    (hFlushUnits : Γ.Has "kissat_dense_flush_units" fullDenseFlushUnitsSpec)
    (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s0 st sf' : FullState)
    (R : Mem 64 → Prop) (cref hdr sz iv nsz : Val i32) (mf : Mem 64)
    (Q : Post [Ty.bool]) (X : XPost) (L : Cont [i32, i32])
    (hQ : ∀ ok s' m', FullDenseInvW c F0 F_cur s' → s'.core.cur_vars = s0.core.cur_vars →
      s'.core.arena_len = s0.core.arena_len → s'.core.fuel = s0.core.fuel →
      fullArenaClauseRefs s' = fullArenaClauseRefs s0 →
      s'.scratch.tarjan_mark = s0.scratch.tarjan_mark →
      s'.scratch.red_refs = s0.scratch.red_refs →
      (ok = false → F0.Unsat) → (FullMem c s' ⋆ R) m' → Q (ok, ()) m')
    (hL : ∀ n' xs m', n' < sz.toNat →
      (match xs with
      | (hdr, sz, ()) => ∃ st : FullState,
        n' = sz.toNat ∧ 3 ≤ sz.toNat ∧ FullDenseInvW c F0 F_cur st ∧
        st.core.cur_vars = s0.core.cur_vars ∧ st.core.arena_len = s0.core.arena_len ∧
        st.core.fuel = s0.core.fuel ∧ fullArenaClauseRefs st = fullArenaClauseRefs s0 ∧
        st.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
        st.scratch.red_refs = s0.scratch.red_refs ∧
        hdr = fullArenaHdr st cref.toNat ∧ sz.toNat = fullArenaClauseSizeCore st.core cref.toNat ∧
        fullArenaClauseGarb st cref.toNat = false ∧ (FullMem c st ⋆ R) m') →
      L xs m')
    (hmx : c.max_vars < 2 * 2 ^ 28) (harc : c.arena_cap < 2 * 2 ^ 28)
    (hsz3 : 3 ≤ sz.toNat) (hdwt : FullDenseInvW c F0 F_cur st)
    (hcvt : st.core.cur_vars = s0.core.cur_vars) (halt : st.core.arena_len = s0.core.arena_len)
    (hflt : st.core.fuel = s0.core.fuel) (hrefst : fullArenaClauseRefs st = fullArenaClauseRefs s0)
    (htmkt : st.scratch.tarjan_mark = s0.scratch.tarjan_mark)
    (hrrt : st.scratch.red_refs = s0.scratch.red_refs)
    (hhdrt : hdr = fullArenaHdr st cref.toNat)
    (hszt : sz.toNat = fullArenaClauseSizeCore st.core cref.toNat)
    (hngt : fullArenaClauseGarb st cref.toNat = false)
    (href_t : cref.toNat ∈ fullArenaClauseRefs st)
    (hsz_le_cv : sz.toNat ≤ st.core.cur_vars)
    (hdw_f' : FullDenseInvW c F0 F_cur sf') (href_u : cref.toNat ∈ fullArenaClauseRefs sf')
    (har_len_u : cref.toNat < sf'.core.arena.length)
    (hcr_aru : (cref.setWidth 64).toNat < sf'.core.arena.length)
    (hcvf : sf'.core.cur_vars = st.core.cur_vars)
    (half : sf'.core.arena_len = st.core.arena_len) (hflf : sf'.core.fuel = st.core.fuel)
    (hrefsf : fullArenaClauseRefs sf' = fullArenaClauseRefs st)
    (hhdr_f : hdr = fullArenaHdr sf' cref.toNat)
    (hsf'_tm_st : sf'.scratch.tarjan_mark = st.scratch.tarjan_mark)
    (hsf'_rr_st : sf'.scratch.red_refs = st.scratch.red_refs)
    (hsz_f : fullArenaClauseSizeCore sf'.core cref.toNat = sz.toNat)
    (hng_f : fullArenaClauseGarb sf' cref.toNat = false)
    (htl' : sf'.core.tmp.length = c.max_vars) (_hnsz_le : nsz.toNat ≤ iv.toNat)
    (hmf : (FullMem c sf' ⋆ R) mf)
    (hi_eq : iv.toNat = sz.toNat) (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((sf'.core.tmp.take nsz.toNat).map BitVec.toNat)))
    (htmp_nd : (((sf'.core.tmp.take nsz.toNat).map BitVec.toNat).map (· / 2)).Nodup)
    (htmp_lt : ∀ l ∈ (sf'.core.tmp.take nsz.toNat).map BitVec.toNat, l < 2 * sf'.core.cur_vars) :
    wp Γ Q X (s6aFwdPostFilterExpr c cref hdr sz iv nsz L) mf := by
  have hsf'_tm : sf'.scratch.tarjan_mark = s0.scratch.tarjan_mark := hsf'_tm_st.trans htmkt
  have hsf'_rr : sf'.scratch.red_refs = s0.scratch.red_refs := hsf'_rr_st.trans hrrt
  have hwf_t := hdwt.2.1.arena.refs_wf cref.toNat href_t
  have hal_t := hdwt.1.core_ok.arena_len_le
  have hwf_u := hdw_f'.2.1.arena.refs_wf cref.toNat href_u
  have hal_u := hdw_f'.1.core_ok.arena_len_le
  dsimp only [s6aFwdPostFilterExpr, qL, qA64, qS64, qM64, qShl, qA32, qO32, qN32, qX32,
    qZ32, qSx, qTr, qC32, qC64]
  c0_hsplit
  · c0_hsteps!
    exact hQ true sf' mf hdw_f' (hcvf.trans hcvt) (half.trans halt)
      (hflf.trans hflt) (hrefsf.trans hrefst) hsf'_tm hsf'_rr (fun h => by cases h) hmf
  · have hnsz_lt_sz : nsz.toNat < sz.toNat := by omega
    c0_hsplit
    · have hnsz0 : nsz.toNat = 0 := by rw [hc]; rfl
      rw [hnsz0, List.take_zero, List.map_nil] at htmp_ent
      have hunsat : (cnfOfClauses F_cur).Unsat := fwd_unsat_of_entails_nil htmp_ent
      c0_hsteps!
      let ag' := sf'.core.arena_garbage + 3#64 + sz.setWidth 64
      let ar' := sf'.core.arena.set (cref.setWidth 64).toNat (hdr ||| 0x00080000#32)
      let smg : FullState :=
        { sf' with core := { sf'.core with arena := ar', arena_garbage := ag' } }
      have hmg := fwd_denseInvW_markGarb hdw_f' href_u (arena' := ar')
        (ag' := ag') (by simp [ar', hdw_f'.1.core_ok.arena_len_arr]) (Or.inl (by
          dsimp only [ar']; rw [fwd_zext32_toNat, hhdr_f]
          exact List.getElem?_set_self har_len_u))
        (fun idx hne _ => by
          dsimp only [ar']; rw [fwd_zext32_toNat]; exact List.getElem?_set_ne hne.symm)
      let sinc := { smg with core := { smg.core with inconsistent := 1#64 } }
      exact hQ false sinc _ (fwd_denseInvW_set_inc hmg.1 hunsat)
        (hcvf.trans hcvt) (half.trans halt) (hflf.trans hflt)
        (hmg.2.trans (hrefsf.trans hrefst)) hsf'_tm hsf'_rr
        (fun _ => hdw_f'.2.1.ext_sound.2 hunsat) hm
    · c0_hsplit
      · have hnsz1 : nsz.toNat = 1 := by rw [hc]; rfl
        have h0_tmp : 0 < sf'.core.tmp.length := by
          rw [htl']; have := hdwt.1.core_ok.cur_vars_le; omega
        have htake1 : (sf'.core.tmp.take nsz.toNat).map BitVec.toNat =
            [(sf'.core.tmp[0]'h0_tmp).toNat] := by
          rw [hnsz1, show sf'.core.tmp.take 1 = [sf'.core.tmp[0]'h0_tmp] from
            match sf'.core.tmp, h0_tmp with | _ :: _, _ => rfl]; rfl
        rw [htake1] at htmp_ent
        c0_hsteps_nogrp
        let ag' := sf'.core.arena_garbage + 3#64 + sz.setWidth 64
        let ar' := sf'.core.arena.set (cref.setWidth 64).toNat (hdr ||| 0x00080000#32)
        let smg : FullState :=
          { sf' with core := { sf'.core with arena := ar', arena_garbage := ag' } }
        have hmg := fwd_denseInvW_markGarb hdw_f' href_u (arena' := ar')
          (ag' := ag') (by simp [ar', hdw_f'.1.core_ok.arena_len_arr]) (Or.inl (by
            dsimp only [ar']; rw [fwd_zext32_toNat, hhdr_f]
            exact List.getElem?_set_self har_len_u))
          (fun idx hne _ => by
            dsimp only [ar']; rw [fwd_zext32_toNat]; exact List.getElem?_set_ne hne.symm)
        have ht0_lt : (sf'.core.tmp[0]'h0_tmp).toNat < 2 * smg.core.cur_vars :=
          htmp_lt _ (by rw [htake1]; exact List.mem_singleton_self _)
        fwd_call hAddUnit
        refine ⟨c, F0, F_cur, smg, R, rfl, hmg.1.1, hmg.1.2.1, fun _ => htmp_ent, hm, ?_⟩
        intro ok vals' flags' lvl' rsns' trl' tp' te' prop' cl' unass' unfl'
          inc' phases' ta' ba' pt' pb' hp' ps' hl' qsi' qss' m_au s_au
          hlen_au hw_au hcl_au hfu_au _ hm_au
        have hdw_au := fwd_denseInvW_of_addUnit hmg.1 hlen_au hw_au hcl_au
          rfl rfl rfl rfl rfl rfl rfl
        c0_hsplit
        · c0_hsteps_nogrp; fwd_call hFlushUnits
          refine ⟨c, F0, F_cur, s_au, R, rfl, hdw_au, hm_au, ?_⟩
          intro ok2 s2 m2 hdw2 hcv2 hal2 hfl2 hrefs2 htmk2 hrr2 _ _ _ _ hf2 hm2
          c0_hsteps!
          exact hQ ok2 s2 m2 hdw2 (hcv2.trans (hcvf.trans hcvt))
            (hal2.trans (half.trans halt)) (hfl2.trans (hflf.trans hflt))
            (hrefs2.trans (hmg.2.trans (hrefsf.trans hrefst))) (htmk2.trans hsf'_tm)
            (hrr2.trans hsf'_rr) hf2 hm2
        · c0_hsteps!
          exact hQ false s_au m_au hdw_au (hcvf.trans hcvt) (half.trans halt)
            (hflf.trans hflt) (hmg.2.trans (hrefsf.trans hrefst)) hsf'_tm hsf'_rr
            (fun _ => (hfu_au ht0_lt (by simpa using hc)).1) hm_au
      · c0_hsplit
        · have hnsz2 : nsz.toNat = 2 := by rw [hc]; rfl
          have h0_tmp : 0 < sf'.core.tmp.length := by
            rw [htl']; have := hdwt.1.core_ok.cur_vars_le; omega
          have h1_tmp : 1 < sf'.core.tmp.length := by
            rw [htl']; have := hdwt.1.core_ok.cur_vars_le; omega
          have htake2 : (sf'.core.tmp.take nsz.toNat).map BitVec.toNat =
              [(sf'.core.tmp[0]'h0_tmp).toNat, (sf'.core.tmp[1]'h1_tmp).toNat] := by
            rw [hnsz2, show sf'.core.tmp.take 2 =
                [sf'.core.tmp[0]'h0_tmp, sf'.core.tmp[1]'h1_tmp] from
              match sf'.core.tmp, h0_tmp, h1_tmp with | _ :: _ :: _, _, _ => rfl]; rfl
          rw [htake2] at htmp_ent
          c0_hsteps_nogrp; fwd_call hAddBin
          refine ⟨c, F0, F_cur, sf', R, rfl, hdw_f'.1, hdw_f'.2.1,
            hdw_f'.2.2.2.2.2.1, fun _ _ => htmp_ent, hmf, ?_⟩
          intro br vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec'
            wstk' wlen' wu' nb' oom' inc' phases' wsort' m_b s_b hlen_b hw_b hbr_b h20_b _ hm_b
          have hdw_b : FullDenseInvW c F0 F_cur s_b :=
            fwd_denseInvW_of_addBin hdw_f' hlen_b hw_b rfl rfl rfl rfl rfl rfl rfl rfl
          c0_hsplit
          · c0_hsteps!
            exact hQ false s_b m_b hdw_b (hcvf.trans hcvt) (half.trans halt)
              (hflf.trans hflt) (hrefsf.trans hrefst) hsf'_tm hsf'_rr
              (fun _ => (h20_b hc).1) hm_b
          · c0_hsplit
            · c0_hsteps!
              exact hQ true s_b m_b hdw_b (hcvf.trans hcvt) (half.trans halt)
                (hflf.trans hflt) (hrefsf.trans hrefst) hsf'_tm hsf'_rr
                (fun h => by cases h) hm_b
            · have hcr3_ar : (cref.setWidth 64 + 3#64).toNat < s_b.core.arena.length := by
                rw [hdw_b.1.core_ok.arena_len_arr]; c0_bound
              have hcr4_ar : (cref.setWidth 64 + 4#64).toNat < s_b.core.arena.length := by
                rw [hdw_b.1.core_ok.arena_len_arr]; c0_bound
              c0_hsteps_nogrp
              have hmg := fwd_nsz2_garb_post hdw_b href_u hsz_f hhdr_f.symm h0_tmp h1_tmp
              fwd_call hFlushUnits
              refine ⟨c, F0, F_cur, _, R, rfl, hmg.1, hm, ?_⟩
              intro ok2 s2 m2 hdw2 hcv2 hal2 hfl2 hrefs2 htmk2 hrr2 _ _ _ _ hf2 hm2
              c0_hsteps!
              exact hQ ok2 s2 m2 hdw2 (hcv2.trans (hcvf.trans hcvt))
                (hal2.trans (half.trans halt)) (hfl2.trans (hflf.trans hflt))
                (hrefs2.trans (hmg.2.trans (hrefsf.trans hrefst))) (htmk2.trans hsf'_tm)
                (hrr2.trans hsf'_rr) hf2 hm2
        · have hnsz3 : 3 ≤ nsz.toNat := by
            have h0 : nsz.toNat ≠ 0 := fun h => ‹nsz ≠ 0#32› (BitVec.eq_of_toNat_eq h)
            have h1 : nsz.toNat ≠ 1 := fun h => ‹nsz ≠ 1#32› (BitVec.eq_of_toNat_eq h)
            have h2 : nsz.toNat ≠ 2 := fun h => hc (BitVec.eq_of_toNat_eq h)
            omega
          c0_hsteps_nogrp
          refine wp_loop_group (ts := [i32])
            (fun rem_c (ic, ()) mc => ∃ ar_c : List (BitVec 32),
              let sc : FullState := { sf' with core := { sf'.core with arena := ar_c } }
              ar_c.length = c.arena_cap ∧ ic.toNat ≤ nsz.toNat ∧ rem_c = nsz.toNat - ic.toNat ∧
              (∀ idx, idx < cref.toNat + 3 ∨ cref.toNat + 3 + ic.toNat ≤ idx →
                ar_c[idx]? = sf'.core.arena[idx]?) ∧
              (∀ idx < ic.toNat, ar_c[cref.toNat + 3 + idx]? = sf'.core.tmp[idx]?) ∧
              (FullMem c sc ⋆ R) mc)
            ?_ ?_
          · rintro Lc rem_c ⟨ic, ⟨⟩⟩ mc hLc ⟨ar_c, harc_l, hic_le, rfl, hout_c, hcopy_c, hmc⟩
            c0_hsplit
            · have hic_lt : ic.toNat < nsz.toNat := hc
              have hic_tmp : (ic.setWidth 64).toNat < sf'.core.tmp.length := by
                rw [htl', fwd_zext32_toNat]; have := hdwt.1.core_ok.cur_vars_le; omega
              have hic_ar : (cref.setWidth 64 + 3#64 + ic.setWidth 64).toNat <
                  ar_c.length := by rw [harc_l]; c0_bound
              have hic1 : (ic + 1#32).toNat = ic.toNat + 1 := by c0_bound
              have hcp := fwd_copy_iter hdwt href_t hszt hnsz_lt_sz
                harc_l htl' hout_c hcopy_c hic_lt hic_tmp hic_ar hic1
              c0_hsteps!
              exact hLc (nsz.toNat - (ic + 1#32).toNat) (ic + 1#32, ()) _
                (by omega) ⟨_, hcp.1, hcp.2.1, rfl, hcp.2.2.1, hcp.2.2.2, hm⟩
            · have hic_eq : ic.toNat = nsz.toNat := by omega
              have hcr2_arc : (cref.setWidth 64 + 2#64).toNat < ar_c.length := by
                rw [harc_l]; c0_bound
              have hcr1_arc : (cref.setWidth 64 + 1#64).toNat < ar_c.length := by
                rw [harc_l]; c0_bound
              c0_hsteps_nogrp
              let ar_w := (ar_c.set (cref.setWidth 64 + 2#64).toNat nsz).set
                (cref.setWidth 64 + 1#64).toNat 2#32
              refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
                (fun x => (x.1, ())) (fun x ms' =>
                  let sx : FullState := { sf' with core := { sf'.core with arena := x.2 } }
                  FullDenseInvW c F0 F_cur sx ∧
                  fullArenaClauseRefs sx = fullArenaClauseRefs sf' ∧
                  x.1 = fullArenaHdr sx cref.toNat ∧
                  fullArenaClauseSizeCore sx.core cref.toNat = nsz.toNat ∧
                  fullArenaClauseGarb sx cref.toNat = false ∧ (FullMem c sx ⋆ R) ms')
                (fun _ ⟨hdr_s, ar_s⟩ ms' ⟨hdws, hrefss, hhdrs, hszs, hngs, hms'⟩ => by
                  have href_s : cref.toNat ∈ fullArenaClauseRefs
                      { sf' with core := { sf'.core with arena := ar_s } } :=
                    hrefss.symm ▸ href_u
                  have hcr_ars : (cref.setWidth 64).toNat < ar_s.length := by
                    rw [hdws.1.core_ok.arena_len_arr, fwd_zext32_toNat]; omega
                  c0_hsteps!
                  obtain ⟨hdw_sub, hrefs_sub', hhdr_sub, hsz_sub, hng_sub⟩ :=
                    fwd_nsz3_sub_post hdws href_s hhdrs hszs hngs
                  let v_sub := hdr_s ||| 0x01000000#32
                  let s_sub : FullState :=
                    { sf' with core := { sf'.core with
                      arena := ar_s.set (cref.setWidth 64).toNat v_sub } }
                  exact hL nsz.toNat (v_sub, nsz, ()) _ hnsz_lt_sz
                    ⟨s_sub, rfl, hnsz3, hdw_sub, hcvf.trans hcvt, half.trans halt, hflf.trans hflt,
                     hrefs_sub'.trans (hrefss.trans (hrefsf.trans hrefst)), hsf'_tm, hsf'_rr,
                     hhdr_sub, hsz_sub, hng_sub, hm⟩)
                (fun Js hJs => by
                  have hsz_sf' : fullArenaClauseSizeCore sf'.core cref.toNat = sz.toNat := hsz_f
                  have hhdr_sf' : fullArenaHdrCore sf'.core cref.toNat = hdr := hhdr_f.symm
                  have hpad_orig :=
                    fwd_pad_orig (nsz := nsz) hdw_f' hdw_f' href_u hng_f hsz_sf'.symm rfl
                  have hcr0_eq : (cref.setWidth 64).toNat = cref.toNat := fwd_zext32_toNat cref
                  have hcr1_eq : (cref.setWidth 64 + 1#64).toNat = cref.toNat + 1 := by c0_bound
                  have hcr2_eq : (cref.setWidth 64 + 2#64).toNat = cref.toNat + 2 := by c0_bound
                  have hsent_eq : (cref.setWidth 64 + 3#64 + sz.setWidth 64 - 1#64).toNat =
                      cref.toNat + 3 + sz.toNat - 1 := by c0_bound
                  have hcr1_eq' : (cref.setWidth 64 + (1 : BitVec 64)).toNat = cref.toNat + 1 :=
                    hcr1_eq
                  have hcr2_eq' : (cref.setWidth 64 + (2 : BitVec 64)).toNat = cref.toNat + 2 :=
                    hcr2_eq
                  have hsent_eq' : (cref.setWidth 64 + (3 : BitVec 64) +
                      sz.setWidth 64 - (1 : BitVec 64)).toNat = cref.toNat + 3 + sz.toNat - 1 :=
                    hsent_eq
                  have h2_32 : (2 : BitVec 32) = 2#32 := rfl
                  have hfff_32 : (4294967295 : BitVec 32) = 0xFFFFFFFF#32 := rfl
                  have h80_32 : (8388608 : BitVec 32) = 0x00800000#32 := rfl
                  have hcv_f' : sz.toNat ≤ sf'.core.cur_vars := by
                    change sz.toNat ≤ sf'.core.cur_vars; rw [hcvf]; exact hsz_le_cv
                  have hngt_sf' : fullArenaClauseGarb sf' cref.toNat = false := by
                    unfold fullArenaClauseGarb fullArenaClauseGarbCore; rw [hhdr_sf']
                    change (fullArenaHdr st cref.toNat &&& 0x00080000#32 != 0#32) = false at hngt
                    rwa [← hhdrt] at hngt
                  c0_hsplit
                  · have hsh0 : (hdr &&& 0x00800000#32) = 0#32 := hc
                    have hsent_ar : (cref.setWidth 64 + 3#64 + sz.setWidth 64 - 1#64).toNat <
                        ar_w.length := by
                      rw [hsent_eq]; simp only [ar_w, List.length_set, harc_l]; omega
                    have hcr_arw : (cref.setWidth 64).toNat < ar_w.length := by
                      simp only [ar_w, List.length_set, harc_l, hcr0_eq]; omega
                    c0_hsteps!
                    have hstep := fwd_check_cl_shrink0 hdw_f' href_u
                      hngt_sf' hnsz3 (by omega) hsz_sf' hhdr_sf' hcv_f' htl'
                      harc_l (fun idx hidx => hout_c idx (by omega))
                      (fun k hk => hcopy_c k (by omega)) htmp_lt htmp_nd
                      htmp_ent hpad_orig hsh0 hcr2_eq' hcr1_eq' hsent_eq'
                      hcr0_eq h2_32 hfff_32 h80_32
                    exact hJs (hdr ||| 0x00800000#32, _) m
                      ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2, hm⟩
                  · have hsh1 : (hdr &&& 0x00800000#32) ≠ 0#32 := hc
                    c0_hsteps!
                    have hstep := fwd_check_cl_shrink1 hdw_f' href_u
                      hngt_sf' hnsz3 (by omega) hsz_sf' hhdr_sf' hcv_f' htl'
                      harc_l (fun idx hidx => hout_c idx (by omega))
                      (fun k hk => hcopy_c k (by omega)) htmp_lt htmp_nd
                      htmp_ent hpad_orig hsh1 hcr2_eq' hcr1_eq' h2_32
                    exact hJs (hdr, _) m ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
                       hstep.2.2.2.2, hm⟩)
          · intro Lc hLc; c0_hsteps!
            exact hLc nsz.toNat (0#32, ()) mf
              ⟨sf'.core.arena, hdw_f'.1.core_ok.arena_len_arr, Nat.zero_le _,
               by simp, fun _ _ => rfl, fun _ h => by
                 rw [show (0#32).toNat = 0 from rfl] at h; omega, hmf⟩

private abbrev s6aFwdMarkScanExpr (c : FullCfg) (cref hdr sz : Val i32)
    (sat_b : Bool) (drop_b unk_b : Val i32) (Jm : Cont [i32, i32, Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
    (qC32 CmpOp.eq (Arg.var (sat_b, drop_b, unk_b, ()).snd.fst) (Arg.imm 4294967295) fun p =>
    Expr.jnz (Arg.var p.fst)
      (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
      qA64 (Arg.var p.fst) (Arg.imm 3) fun p =>
      qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
      qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld =>
      qZ32 (Arg.var ld) fun p =>
      qSx (Arg.imm 1) fun p_1 =>
      qShl (Arg.var p.fst) (Arg.var p_1.fst) fun p =>
      qA64 (Arg.var p.fst) (Arg.imm 1) fun p =>
      qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
      qA64 (Arg.var c.pWvec) (Arg.var p.fst) fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld_1 =>
      Expr.group
        (fun (Js : Tup Cont [[i32, i32, i32]]) =>
          Blocks.cons (fun (p : Tup Val [i32, i32, i32]) => qC32 CmpOp.ult (Arg.var p.fst)
            (Arg.var (hdr, sz, ()).snd.fst)
          fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p_3 =>
            qA64 (Arg.var p_3.fst) (Arg.imm 3) fun p_4 =>
            qZ32 (Arg.var p.fst) fun p_5 =>
            qA64 (Arg.var p_4.fst) (Arg.var p_5.fst) fun p_6 =>
            qM64 (Arg.var p_6.fst) (Arg.imm 4) fun p_7 =>
            qA64 (Arg.var c.pArena) (Arg.var p_7.fst) fun p_8 =>
            Expr.load i32 (Arg.var p_8.fst) fun ld =>
            qZ32 (Arg.var ld) fun p_9 =>
            qA64 (Arg.var c.pLitMark) (Arg.var p_9.fst) fun p_10 =>
            qTr (Arg.imm 1) fun p_11 =>
            Expr.store (Arg.var p_11.fst) (Arg.var p_10.fst)
              (qZ32 (Arg.var ld) fun p_12 =>
              qSx (Arg.imm 1) fun p_13 =>
              qShl (Arg.var p_12.fst) (Arg.var p_13.fst) fun p_14 =>
              qA64 (Arg.var p_14.fst) (Arg.imm 1) fun p_15 =>
              qM64 (Arg.var p_15.fst) (Arg.imm 4) fun p_16 =>
              qA64 (Arg.var c.pWvec) (Arg.var p_16.fst) fun p_17 =>
              Expr.load i32 (Arg.var p_17.fst) fun ld_2 =>
              Expr.group
                (fun (_Js_1 : Tup Cont [[i32, i32]]) =>
                Blocks.cons
                  (fun (p_18 : Tup Val [i32, i32]) =>
                  qA32 (Arg.var p.fst) (Arg.imm 1) fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, Arg.var p_18.fst, Arg.var p_18.snd.fst, ()))
                  Blocks.nil) fun Js =>
              qC32 CmpOp.ult (Arg.var ld_2) (Arg.var p.snd.snd.fst) fun p_18 =>
              Expr.jnz (Arg.var p_18.fst) (Expr.jump Js.fst (Arg.var ld, Arg.var ld_2, ()))
                (Expr.jump Js.fst (Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))))
            (qA64 (Arg.var (c.hdr, cref, ()).fst) (Arg.imm 1136) fun p_3 =>
            Expr.load i64 (Arg.var p_3.fst) fun ld =>
            qA64 (Arg.var ld) (Arg.imm 1) fun p_4 =>
            qA64 (Arg.var (c.hdr, cref, ()).fst) (Arg.imm 1136) fun p_5 =>
            Expr.store (Arg.var p_4.fst) (Arg.var p_5.fst)
            (Expr.group
              (fun (_Js : Tup Cont [[i32, i32, .bool]]) =>
                Blocks.cons (fun (p : Tup Val [i32, i32, .bool]) => Expr.group
                  (fun (Js : Tup Cont [[i32]]) => Blocks.cons (fun (p_3 : Tup Val [i32]) =>
                    qC32 CmpOp.ult (Arg.var p_3.fst) (Arg.var (hdr, sz, ()).snd.fst) fun p_4 =>
                    Expr.jnz (Arg.var p_4.fst)
                      (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
                      qA64 (Arg.var p.fst) (Arg.imm 3) fun p =>
                      qZ32 (Arg.var p_3.fst) fun p_5 =>
                      qA64 (Arg.var p.fst) (Arg.var p_5.fst) fun p =>
                      qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                      qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
                      Expr.load i32 (Arg.var p.fst) fun ld =>
                      qZ32 (Arg.var ld) fun p =>
                      qA64 (Arg.var c.pLitMark) (Arg.var p.fst) fun p =>
                      qTr (Arg.imm 0) fun p_6 =>
                      Expr.store (Arg.var p_6.fst) (Arg.var p.fst)
                        (qA32 (Arg.var p_3.fst) (Arg.imm 1) fun p =>
                        Expr.jump Js.fst (Arg.var p.fst, ())))
                      (Expr.jump (Jm, ()).fst
                        (Arg.var p.fst, Arg.var p_3.fst, Arg.var p.snd.snd.fst, ()))) Blocks.nil)
                  fun Js =>
                Expr.jump Js.fst (Arg.imm 0, ())) Blocks.nil) fun Js =>
            Expr.group
              (fun (Js_1 : Tup Cont [[i32, i32]]) =>
                Blocks.cons (fun (p_3 : Tup Val [i32, i32]) => qC32 CmpOp.ult (Arg.var p_3.snd.fst)
                  (Arg.var (hdr, sz, ()).snd.fst)
                fun p_4 =>
                Expr.jnz (Arg.var p_4.fst)
                  (Expr.jnz (Arg.imm false)
                    (Expr.jump Js.fst
                      (Arg.var p_3.fst, Arg.var p_3.snd.fst, Arg.imm false, ()))
                    (Expr.group
                      (fun (_Js_2 : Tup Cont [[i32]]) =>
                      Blocks.cons
                        (fun (p_6 : Tup Val [i32]) =>
                        Expr.group
                          (fun (_Js_3 : Tup Cont [[i32]]) =>
                          Blocks.cons (fun (p : Tup Val [i32]) =>
                            Expr.call (as := [i64, i32, i32, i32,
                              .bool]) (bs := [i32]) "kissat_forward_scan_literal"
                              (Arg.var (c.hdr, cref, ()).fst, Arg.var (c.hdr, cref, ()).snd.fst,
                                Arg.var (hdr, sz, ()).snd.fst, Arg.var p.fst, Arg.imm true, ())
                              fun p_7 =>
                            qC32 CmpOp.eq (Arg.var p_7.fst) (Arg.imm 4294967294) fun p_8 =>
                            Expr.jnz (Arg.var p_8.fst)
                              (Expr.jump Js.fst
                                (Arg.var p_3.fst, Arg.var p_3.snd.fst, Arg.imm true, ()))
                              (Expr.group
                                (fun (_Js_d1 : Tup Cont [[i32]]) =>
                                Blocks.cons (fun (p_d1 : Tup Val [i32]) =>
                                  qX32 (Arg.var p.fst) (Arg.imm 1) fun p =>
                                  Expr.call (as := [i64, i32, i32, i32,
                                    .bool]) (bs := [i32]) "kissat_forward_scan_literal"
                                    (Arg.var (c.hdr, cref, ()).fst, Arg.var
                                      (c.hdr, cref, ()).snd.fst, Arg.var (hdr, sz, ()).snd.fst,
                                      Arg.var p.fst, Arg.imm false, ()) fun p =>
                                  qC32 CmpOp.eq (Arg.var p.fst) (Arg.imm 4294967294) fun p_10 =>
                                  Expr.jnz (Arg.var p_10.fst)
                                    (Expr.jump Js.fst
                                      (Arg.var p_d1.fst, Arg.var p_3.snd.fst, Arg.imm true, ()))
                                    (Expr.group
                                      (fun (_Js_d2 : Tup Cont [[i32]]) =>
                                      Blocks.cons (fun (p_d2 : Tup Val [i32]) =>
                                        qA32 (Arg.var p_3.snd.fst) (Arg.imm 1) fun p =>
                                        Expr.jump Js_1.fst
                                          (Arg.var p_d2.fst, Arg.var p.fst, ()))
                                      Blocks.nil) fun Js_d2 =>
                                    qC32 CmpOp.ne (Arg.var p.fst) (Arg.imm 4294967295) fun p_11 =>
                                    Expr.jnz (Arg.var p_11.fst)
                                      (Expr.jump Js_d2.fst (Arg.var p.fst, ()))
                                      (Expr.jump Js_d2.fst (Arg.var p_d1.fst, ()))))
                                Blocks.nil) fun Js_d1 =>
                              qC32 CmpOp.ne (Arg.var p_7.fst) (Arg.imm 4294967295) fun p_9 =>
                              Expr.jnz (Arg.var p_9.fst)
                                (Expr.jump Js_d1.fst (Arg.var p_7.fst, ()))
                                (Expr.jump Js_d1.fst (Arg.var p_3.fst, ()))))
                          Blocks.nil) fun Js =>
                        qC32 CmpOp.ugt (Arg.var p_3.snd.fst) (Arg.imm 0) fun p_7 =>
                        Expr.jnz (Arg.var p_7.fst)
                          (qC32 CmpOp.eq (Arg.var p_6.fst) (Arg.var p.snd.fst) fun p =>
                          Expr.jnz (Arg.var p.fst)
                            (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
                            qA64 (Arg.var p.fst) (Arg.imm 3) fun p =>
                            qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                            qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
                            Expr.load i32 (Arg.var p.fst) fun ld =>
                            Expr.jump Js.fst (Arg.var ld, ()))
                            (Expr.jump Js.fst (Arg.var p_6.fst, ())))
                          (Expr.jump Js.fst (Arg.var p_6.fst, ()))) Blocks.nil) fun Js =>
                    qC32 CmpOp.eq (Arg.var p_3.snd.fst) (Arg.imm 0) fun p_6 =>
                    Expr.jnz (Arg.var p_6.fst) (Expr.jump Js.fst (Arg.var p.snd.fst, ()))
                      (qZ32 (Arg.var (c.hdr, cref, ()).snd.fst) fun p =>
                      qA64 (Arg.var p.fst) (Arg.imm 3) fun p =>
                      qZ32 (Arg.var p_3.snd.fst) fun p_7 =>
                      qA64 (Arg.var p.fst) (Arg.var p_7.fst) fun p =>
                      qM64 (Arg.var p.fst) (Arg.imm 4) fun p =>
                      qA64 (Arg.var c.pArena) (Arg.var p.fst) fun p =>
                      Expr.load i32 (Arg.var p.fst) fun ld =>
                      Expr.jump Js.fst (Arg.var ld, ()))))
                  (Expr.jump Js.fst
                    (Arg.var p_3.fst, Arg.var p_3.snd.fst, Arg.imm false, ())))
              Blocks.nil) fun Js =>
            Expr.jump Js.fst
              (Arg.var (sat_b, drop_b, unk_b, ()).snd.fst, Arg.imm 0, ())))) Blocks.nil) fun Js =>
      Expr.jump Js.fst (Arg.imm 0, Arg.var ld, Arg.var ld_1, ()))
      (Expr.jump (Jm, ()).fst
        (Arg.var (sat_b, drop_b, unk_b, ()).snd.fst, Arg.var
          (sat_b, drop_b, unk_b, ()).snd.snd.fst, Arg.imm false, ())))

private def MarkScanInv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (st ss : FullState) (cref : BitVec 32) (lm' : List (BitVec 8)) : Prop :=
  ss.LengthsOk c ∧ FullWitnessInv c F0 F_cur ss.core ∧ FullArenaVarsNodup ss ∧
  ss.core.cur_vars = st.core.cur_vars ∧ ss.core.cur_level = 0 ∧
  ss.core.dense_mode ≠ 0#64 ∧ ss.core.arena_len = st.core.arena_len ∧
  ss.core.fuel = st.core.fuel ∧ ss.core.mrk = st.core.mrk ∧
  ss.core.lit_mark = lm' ∧ ss.scratch.tarjan_mark = st.scratch.tarjan_mark ∧
  ss.scratch.red_refs = st.scratch.red_refs ∧
  ss.scratch.last_learned = st.scratch.last_learned ∧
  ss.scratch.extend_len = st.scratch.extend_len ∧
  fullArenaClauseRefs ss = fullArenaClauseRefs st ∧
  fullArenaHdr ss cref.toNat = fullArenaHdr st cref.toNat ∧
  fullArenaClauseGarb ss cref.toNat = false ∧
  fullArenaClauseSize ss cref.toNat = fullArenaClauseSize st cref.toNat ∧
  fullArenaClauseLits ss cref.toNat = fullArenaClauseLits st cref.toNat

private theorem MarkScanInv.toDenseClr {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {st ss : FullState} {cref : BitVec 32} {lm' : List (BitVec 8)}
    (hdwt : FullDenseInvW c F0 F_cur st) (h : MarkScanInv c F0 F_cur st ss cref lm') :
    FullDenseInvW c F0 F_cur { ss with core := { ss.core with lit_mark := st.core.lit_mark } } := by
  obtain ⟨hlen, hw, hnd, hcv, hl0, hdm0, hal, hfl, hmrk, _, _, _, hll, hel, hrefs, _⟩ := h
  refine ⟨⟨{ hlen.core_ok with lit_mark_len := hdwt.1.core_ok.lit_mark_len }, hlen.scratch_ok⟩, ?_,
    ⟨fun v hv => by dsimp only; rw [hmrk]; exact hdwt.2.2.1.1 v hv, hdwt.2.2.1.2⟩,
    fun r hr hg => hnd r hr hg,
    ⟨fun i hi => by
       dsimp only; rw [hll]
       exact (hdwt.2.2.2.2.1.1 i hi).elim Or.inl fun h0 => Or.inr (hrefs.symm ▸ h0),
     by dsimp only; rw [hel]; exact hdwt.2.2.2.2.1.2⟩, hl0, hdm0⟩
  exact { hw with
    arena := { hw.arena with len_ok := hw.arena.len_ok },
    watches := hw.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr) }

private theorem MarkScanInv.step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {st ss1 ss2 : FullState} {cref : BitVec 32} {lm' : List (BitVec 8)}
    (h1 : MarkScanInv c F0 F_cur st ss1 cref lm')
    (hlen2 : ss2.LengthsOk c) (hw2 : FullWitnessInv c F0 F_cur ss2.core)
    (hcv2 : ss2.core.cur_vars = ss1.core.cur_vars)
    (hl02 : ss2.core.cur_level = 0) (hdn2 : ss2.core.dense_mode ≠ 0#64)
    (hnd2 : FullArenaVarsNodup ss2)
    (hal2 : ss2.core.arena_len = ss1.core.arena_len) (hfl2 : ss2.core.fuel = ss1.core.fuel)
    (hmrk2 : ss2.core.mrk = ss1.core.mrk) (hlm2 : ss2.core.lit_mark = ss1.core.lit_mark)
    (htmk2 : ss2.scratch.tarjan_mark = ss1.scratch.tarjan_mark)
    (hrr2 : ss2.scratch.red_refs = ss1.scratch.red_refs)
    (hll2 : ss2.scratch.last_learned = ss1.scratch.last_learned)
    (hel2 : ss2.scratch.extend_len = ss1.scratch.extend_len)
    (hrefs2 : fullArenaClauseRefs ss2 = fullArenaClauseRefs ss1)
    (hhdr2 : fullArenaHdr ss2 cref.toNat = fullArenaHdr ss1 cref.toNat)
    (hng2 : fullArenaClauseGarb ss2 cref.toNat = false)
    (hsz2 : fullArenaClauseSize ss2 cref.toNat = fullArenaClauseSize ss1 cref.toNat)
    (hlits2 : fullArenaClauseLits ss2 cref.toNat = fullArenaClauseLits ss1 cref.toNat) :
    MarkScanInv c F0 F_cur st ss2 cref lm' := by
  obtain ⟨_, _, _, hcv1, _, _, hal1, hfl1, hmrk1, hlm1, htmk1, hrr1, hll1, hel1, hrefs1, hhdr1,
    _, hsz1, hlits1⟩ := h1
  exact ⟨hlen2, hw2, hnd2, hcv2.trans hcv1, hl02, hdn2, hal2.trans hal1, hfl2.trans hfl1,
    hmrk2.trans hmrk1, hlm2.trans hlm1, htmk2.trans htmk1, hrr2.trans hrr1, hll2.trans hll1,
    hel2.trans hel1, hrefs2.trans hrefs1, hhdr2.trans hhdr1, hng2, hsz2.trans hsz1,
    hlits2.trans hlits1⟩

private theorem fwd_mark_scan_wp (Γ : Env)
    (hScanLit : Γ.Has "kissat_forward_scan_literal" fullFwdScanLitM7Spec)
    (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (_s0 st : FullState)
    (R : Mem 64 → Prop) (cref hdr sz : Val i32) (sat_b : Bool) (drop_b unk_b : Val i32)
    (m1 : Mem 64) (Q : Post [Ty.bool]) (X : XPost) (Jm : Cont [i32, i32, Ty.bool])
    (hJm : ∀ st_1 : Bool × BitVec 32 × BitVec 32 × FullState, ∀ m',
      st_1.2.2.2.core.cur_vars = st.core.cur_vars ∧
      st_1.2.2.2.core.arena_len = st.core.arena_len ∧ st_1.2.2.2.core.fuel = st.core.fuel ∧
      fullArenaClauseRefs st_1.2.2.2 = fullArenaClauseRefs st ∧
      fullArenaHdr st_1.2.2.2 cref.toNat = fullArenaHdr st cref.toNat ∧
      fullArenaClauseSizeCore st_1.2.2.2.core cref.toNat =
        fullArenaClauseSizeCore st.core cref.toNat ∧
      fullArenaClauseLits st_1.2.2.2 cref.toNat = fullArenaClauseLits st cref.toNat ∧
      fullArenaClauseGarb st_1.2.2.2 cref.toNat = false ∧
      st_1.2.2.2.scratch.tarjan_mark = st.scratch.tarjan_mark ∧
      st_1.2.2.2.scratch.red_refs = st.scratch.red_refs ∧
      FullDenseInvW c F0 F_cur st_1.2.2.2 ∧
      (st_1.1 = false → st_1.2.1 ≠ 0xFFFFFFFF#32 → (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((fullArenaClauseLits st cref.toNat).filter (· != st_1.2.1.toNat))) ∧
        st_1.2.1.toNat < 2 * st.core.cur_vars) ∧
      (FullMem c st_1.2.2.2 ⋆ R) m' → Jm (st_1.2.1, st_1.2.2.1, st_1.1, ()) m')
    (_hmx : c.max_vars < 2 * 2 ^ 28) (harc : c.arena_cap < 2 * 2 ^ 28)
    (hsz3 : 3 ≤ sz.toNat) (hdwt : FullDenseInvW c F0 F_cur st)
    (_hhdrt : hdr = fullArenaHdr st cref.toNat)
    (hszt : sz.toNat = fullArenaClauseSizeCore st.core cref.toNat)
    (hngt : fullArenaClauseGarb st cref.toNat = false)
    (href_t : cref.toNat ∈ fullArenaClauseRefs st)
    (hm1 : (FullMem c st ⋆ R) m1) (_hc_sat : sat_b = false)
    (hdrop_ent0 : drop_b ≠ 0xFFFFFFFF#32 → (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((fullArenaClauseLits st cref.toNat).filter (· != drop_b.toNat))))
    (hdrop_lt0 : drop_b ≠ 0xFFFFFFFF#32 → drop_b.toNat < 2 * st.core.cur_vars) :
    wp Γ Q X (s6aFwdMarkScanExpr c cref hdr sz sat_b drop_b unk_b Jm) m1 := by
  have hwf_t := hdwt.2.1.arena.refs_wf cref.toNat href_t
  have hal_t := hdwt.1.core_ok.arena_len_le
  have har_len_t : cref.toNat < st.core.arena.length := by rw [hdwt.1.core_ok.arena_len_arr]; omega
  have hcr_art : (cref.setWidth 64).toNat < st.core.arena.length := by
    rw [hdwt.1.core_ok.arena_len_arr, fwd_zext32_toNat]; omega
  have hms : (FullMem c st ⋆ R) m1 := hm1
  dsimp only [s6aFwdMarkScanExpr, qL, qA64, qS64, qM64, qShl, qA32, qO32, qN32, qX32,
    qZ32, qSx, qTr, qC32, qC64]
  c0_hsplit
  · have hdrop_ff : drop_b = 0xFFFFFFFF#32 := hc
    have hcr3_t : (cref.setWidth 64 + 3#64).toNat < st.core.arena.length := by
      rw [hdwt.1.core_ok.arena_len_arr]; c0_bound
    have hl0_lt : (st.core.arena[(cref.setWidth 64 + 3#64).toNat]'hcr3_t).toNat <
        2 * st.core.cur_vars := by
      have hmem : (st.core.arena[(cref.setWidth 64 + 3#64).toNat]'hcr3_t).toNat ∈
          fullArenaClauseLitsCore st.core cref.toNat := by
        rw [mem_fullArenaClauseLitsCore_iff (by rw [hdwt.1.core_ok.arena_len_arr]; omega)]
        exact ⟨0, by omega, congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)⟩
      exact hdwt.2.1.arena.lits_lt cref.toNat href_t hngt _ hmem
    have hl0_wv : ((st.core.arena[(cref.setWidth 64 + 3#64).toNat]'hcr3_t).setWidth
        64 <<< (1 : Nat) + 1#64).toNat < st.core.wvec.length := by
      rw [hdwt.1.core_ok.wvec_len]; have := hdwt.1.core_ok.cur_vars_le; c0_bound
    c0_hsteps_nogrp
    refine wp_loop_group (ts := [i32, i32, i32])
      (fun rem_m (i, min_l, min_deg, ()) mm => ∃ lm' : List (BitVec 8),
        let sm : FullState := { st with core := { st.core with lit_mark := lm' } }
        lm'.length = 2 * c.max_vars ∧ i.toNat ≤ sz.toNat ∧ rem_m = sz.toNat - i.toNat ∧
        min_l.toNat ∈ fullArenaClauseLits st cref.toNat ∧ (∀ x < 2 * c.max_vars,
          lm'[x]?.getD 0#8 ≠ 0#8 ↔ x ∈ (fullArenaClauseLits st cref.toNat).take i.toNat) ∧
        (FullMem c sm ⋆ R) mm)
      ?_ ?_
    · rintro Lm rem_m ⟨i, min_l, min_deg, ⟨⟩⟩ mm hLm
        ⟨lm', hlml, hi_le, rfl, hml_mem, hlm_tk, hmm⟩
      let sm : FullState := { st with core := { st.core with lit_mark := lm' } }
      c0_hsplit
      · have hi_lt : i.toNat < sz.toNat := hc
        have hcri : (cref.setWidth 64 + 3#64 + i.setWidth 64).toNat < st.core.arena.length := by
          rw [hdwt.1.core_ok.arena_len_arr]; c0_bound
        let li := st.core.arena[(cref.setWidth 64 + 3#64 + i.setWidth 64).toNat]'hcri
        have hli_at := fwd_cl_lit_at hdwt href_t hszt hi_lt
        have hli_eq : (fullArenaClauseLits st cref.toNat)[i.toNat]'hli_at.1 = li.toNat :=
          hli_at.2.trans (congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _))
        have hli_mem : li.toNat ∈ fullArenaClauseLits st cref.toNat :=
          hli_eq ▸ List.getElem_mem hli_at.1
        have hli_lt : li.toNat < 2 * st.core.cur_vars :=
          hdwt.2.1.arena.lits_lt cref.toNat href_t hngt _ hli_mem
        have hli_lm : (li.setWidth 64).toNat < lm'.length := by
          rw [hlml, fwd_zext32_toNat]; have := hdwt.1.core_ok.cur_vars_le; omega
        have hli_wv : (li.setWidth 64 <<< (1 : Nat) + 1#64).toNat < st.core.wvec.length := by
          rw [hdwt.1.core_ok.wvec_len]; have := hdwt.1.core_ok.cur_vars_le; c0_bound
        have hi1 : (i + 1#32).toNat = i.toNat + 1 := by c0_bound
        have hlm_next : ∀ x < 2 * c.max_vars,
            (lm'.set (li.setWidth 64).toNat 1#8)[x]?.getD 0#8 ≠ 0#8 ↔
              x ∈ (fullArenaClauseLits st cref.toNat).take (i + 1#32).toNat := by
          rw [hi1, fwd_zext32_toNat]
          exact fwd_lm_set_iff hlml hdwt.1.core_ok.cur_vars_le hli_lt hli_at.1 hli_eq hlm_tk
        c0_hsteps_nogrp
        refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
          (fun x => (x.1, x.2, ())) (fun x mj =>
            x.1.toNat ∈ fullArenaClauseLits st cref.toNat ∧
            (FullMem c { st with core := { st.core with
              lit_mark := lm'.set (li.setWidth 64).toNat 1#8 } } ⋆ R) mj)
          (fun _ ⟨ml', md'⟩ mj ⟨hml_m, hmj⟩ => by
            c0_hsteps!
            exact hLm (sz.toNat - (i + 1#32).toNat) (i + 1#32, ml', md', ()) mj
              (by omega) ⟨lm'.set (li.setWidth 64).toNat 1#8, by simp [hlml],
               by omega, rfl, hml_m, hlm_next, hmj⟩)
          (fun J68 hJ68 => by
            c0_hsplit
            · c0_hsteps!; exact hJ68 (li, _) _ ⟨hli_mem, by assumption⟩
            · c0_hsteps!; exact hJ68 (min_l, min_deg) _ ⟨hml_mem, by assumption⟩)
      · have hi_eq : i.toNat = sz.toNat := by omega
        have hC_len : (fullArenaClauseLits st cref.toNat).length = sz.toNat :=
          fwd_cl_lits_len hdwt href_t hszt
        have hlm_full : ∀ x < 2 * c.max_vars,
            lm'[x]?.getD 0#8 ≠ 0#8 ↔ x ∈ fullArenaClauseLits st cref.toNat := by
          intro x hx; simpa only [hi_eq, ← hC_len, List.take_length] using hlm_tk x hx
        have hlen_sm : sm.LengthsOk c :=
          ⟨{ hdwt.1.core_ok with lit_mark_len := hlml }, hdwt.1.scratch_ok⟩
        have hw_sm : FullWitnessInv c F0 F_cur sm.core :=
          { hdwt.2.1 with
            arena := { hdwt.2.1.arena with len_ok := hdwt.2.1.arena.len_ok },
            watches := hdwt.2.1.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr) }
        let sm1 : FullState :=
          { sm with scratch := { sm.scratch with ant_sz := sm.scratch.ant_sz + 1#64 } }
        have hms_init : MarkScanInv c F0 F_cur st sm1 cref lm' :=
          ⟨⟨hlen_sm.core_ok, { hlen_sm.scratch_ok with }⟩, hw_sm, hdwt.2.2.2.1, rfl,
           hdwt.2.2.2.2.2.1, hdwt.2.2.2.2.2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           hngt, rfl, rfl⟩
        c0_hsteps_nogrp
        refine wp_loop_break_group (brkTs := [i32, i32, .bool]) (lpTs := [i32, i32])
          (fun (drop_s, _, sub_s, ()) m_s => ∃ ss : FullState,
            MarkScanInv c F0 F_cur st ss cref lm' ∧
            (sub_s = false → drop_s ≠ 0xFFFFFFFF#32 → (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((fullArenaClauseLits st cref.toNat).filter (· != drop_s.toNat))) ∧
              drop_s.toNat < 2 * st.core.cur_vars) ∧
            (FullMem c ss ⋆ R) m_s)
          (fun rem_s (drop_s, is, ()) m_s => ∃ ss : FullState,
            is.toNat ≤ sz.toNat ∧ rem_s = sz.toNat - is.toNat ∧
            (drop_s ≠ 0xFFFFFFFF#32 → (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((fullArenaClauseLits st cref.toNat).filter (· != drop_s.toNat))) ∧
              drop_s.toNat < 2 * st.core.cur_vars) ∧
            MarkScanInv c F0 F_cur st ss cref lm' ∧ (FullMem c ss ⋆ R) m_s)
          ?_ ?_ ?_
        · rintro _ ⟨drop_s, _, sub_s, ⟨⟩⟩ m_s ⟨ss, hms_s, hscan_post, hm_s⟩
          c0_hsteps_nogrp
          let ss_clr : FullState :=
            { ss with core := { ss.core with lit_mark := st.core.lit_mark } }
          have hdw_ss_clr := hms_s.toDenseClr hdwt
          have href_ss : cref.toNat ∈ fullArenaClauseRefs ss_clr :=
            hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ href_t
          have hng_ss : fullArenaClauseGarb ss_clr cref.toNat = false :=
            hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hsz_ss : sz.toNat = fullArenaClauseSizeCore ss_clr.core cref.toNat := by
            rw [hszt]; exact hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
          have hlits_ss : fullArenaClauseLits ss_clr cref.toNat =
              fullArenaClauseLits st cref.toNat :=
            hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          refine wp_loop_group (ts := [i32]) (fun rem_u (iu, ()) mu => ∃ lm_u : List (BitVec 8),
              let su' : FullState := { ss_clr with core := { ss_clr.core with lit_mark := lm_u } }
              lm_u.length = 2 * c.max_vars ∧ iu.toNat ≤ sz.toNat ∧ rem_u = sz.toNat - iu.toNat ∧
              (∀ x < 2 * c.max_vars, lm_u[x]?.getD 0#8 ≠ 0#8 →
                  x ∈ (fullArenaClauseLits ss_clr cref.toNat).drop iu.toNat) ∧
              (FullMem c su' ⋆ R) mu)
            ?_ ?_
          · rintro Lu rem_u ⟨iu, ⟨⟩⟩ mu hLu ⟨lm_u, hlmu, hiu_le, rfl, hrem_lm, hmu⟩
            c0_hsplit
            · have hiu_lt : iu.toNat < sz.toNat := hc
              obtain ⟨hcri, hli_lm, hiu1, hlm_next⟩ :=
                fwd_unmark_iter hdw_ss_clr href_ss hng_ss hsz_ss hlmu hiu_lt hrem_lm
              c0_hsteps!
              exact hLu (sz.toNat - (iu + 1#32).toNat) (iu + 1#32, ()) _ (by omega)
                ⟨_, by simp [hlmu], by omega, rfl, hlm_next, hm⟩
            · have hiu_eq : iu.toNat = sz.toNat := by omega
              have hlm_clr : ∀ x < 2 * c.max_vars, lm_u[x]?.getD 0#8 = 0#8 :=
                fun x hx => Classical.byContradiction fun hnz => by
                  have hmem := hrem_lm x hx hnz
                  rw [hiu_eq, hlits_ss, ← hC_len, List.drop_length] at hmem; cases hmem
              let su_clr : FullState :=
                { ss_clr with core := { ss_clr.core with lit_mark := lm_u } }
              have hdw_clr := fwd_denseInvW_with_lit_mark hdw_ss_clr hlmu hlm_clr
              c0_hsteps!
              exact hJm (sub_s, drop_s, _, su_clr) mu
                ⟨hms_s.2.2.2.1, hms_s.2.2.2.2.2.2.1, hms_s.2.2.2.2.2.2.2.1,
                 hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlits_ss, hng_ss,
                 hms_s.2.2.2.2.2.2.2.2.2.2.1, hms_s.2.2.2.2.2.2.2.2.2.2.2.1,
                 hdw_clr, hscan_post, hmu⟩
          · intro Lu hLu; c0_hsteps!
            exact hLu sz.toNat (0#32, ()) _ ⟨lm', hlml, Nat.zero_le _, by simp,
                fun x hx hnz => by rw [hlits_ss]; exact (hlm_full x hx).mp hnz, by
                  have hlm_eq := hms_s.2.2.2.2.2.2.2.2.2.1
                  rw [show ({ ss_clr with core := { ss_clr.core with lit_mark := lm' } } :
                      FullState) = ss from by dsimp only [ss_clr]; rw [← hlm_eq]]
                  exact hm_s⟩
        · rintro Bs Ls rem_s ⟨drop_s, is, ⟨⟩⟩ m_s hBs hLs ⟨ss, his_le, rfl, hdrop_s, hms_s, hm_s⟩
          have hdw_ss_clr := hms_s.toDenseClr hdwt
          have href_ss : cref.toNat ∈ fullArenaClauseRefs ss :=
            hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ href_t
          have hng_ss : fullArenaClauseGarb ss cref.toNat = false :=
            hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hsz_ss : sz.toNat = fullArenaClauseSizeCore ss.core cref.toNat := by
            rw [hszt]; exact hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
          have hlits_ss : fullArenaClauseLits ss cref.toNat =
              fullArenaClauseLits st cref.toNat :=
            hms_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hwf_ss := hms_s.2.1.arena.refs_wf cref.toNat href_ss
          have hal_ss := hms_s.1.core_ok.arena_len_le
          c0_hsplit
          · have his_lt : is.toNat < sz.toNat := hc
            have hcri :
                (cref.setWidth 64 + 3#64 + is.setWidth 64).toNat < ss.core.arena.length := by
              rw [hms_s.1.core_ok.arena_len_arr]; c0_bound
            have hcr3_ss : (cref.setWidth 64 + 3#64).toNat < ss.core.arena.length := by
              rw [hms_s.1.core_ok.arena_len_arr]; c0_bound
            have hli_mem : (ss.core.arena[(cref.setWidth 64 + 3#64 +
                is.setWidth 64).toNat]'hcri).toNat ∈ fullArenaClauseLits st cref.toNat := by
              have hat := fwd_cl_lit_at hdw_ss_clr href_ss hsz_ss his_lt
              have hli_eq : (fullArenaClauseLits ss cref.toNat)[is.toNat]'hat.1 =
                  (ss.core.arena[(cref.setWidth 64 + 3#64 +
                    is.setWidth 64).toNat]'hcri).toNat :=
                hat.2.trans (congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ hcri))
              rw [← hlits_ss, ← hli_eq]; exact List.getElem_mem hat.1
            have hl0_mem : (ss.core.arena[(cref.setWidth 64 + 3#64).toNat]'
                hcr3_ss).toNat ∈ fullArenaClauseLits st cref.toNat := by
              have hat := fwd_cl_lit_at hdw_ss_clr href_ss hsz_ss (i := 0) (by omega)
              have hl0_eq : (fullArenaClauseLits ss cref.toNat)[0]'hat.1 =
                  (ss.core.arena[(cref.setWidth 64 + 3#64).toNat]'hcr3_ss).toNat :=
                hat.2.trans (congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ hcr3_ss))
              rw [← hlits_ss, ← hl0_eq]; exact List.getElem_mem hat.1
            have his1 : (is + 1#32).toNat = is.toNat + 1 := by c0_bound
            c0_hsplit
            · refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun l => (l, ()))
                (fun l => l.toNat ∈ fullArenaClauseLits st cref.toNat) (fun _ l1 hl1_mem => by
                  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun l => (l, ()))
                    (fun l => l.toNat ∈ fullArenaClauseLits st cref.toNat)
                    (fun _ l_use hl_mem => by
                      have hl_lt : l_use.toNat < 2 * ss.core.cur_vars := by
                        rw [hms_s.2.2.2.1]
                        exact hdwt.2.1.arena.lits_lt cref.toNat href_t hngt _ hl_mem
                      have hln_lt : (l_use ^^^ 1#32).toNat < 2 * ss.core.cur_vars := by
                        change l_use.toNat ^^^ 1 < 2 * ss.core.cur_vars
                        have := fullInv_var_xor1 l_use.toNat; omega
                      have hlm_ss : ∀ x < 2 * ss.core.cur_vars,
                          ss.core.lit_mark[x]?.getD 0#8 ≠ 0#8 ↔
                            x ∈ fullArenaClauseLits ss cref.toNat := fun x hx => by
                        rw [hms_s.2.2.2.2.2.2.2.2.2.1, hlits_ss]
                        exact hlm_full x (Nat.lt_of_lt_of_le hx (hms_s.2.2.2.1 ▸
                          Nat.mul_le_mul_left 2 hdwt.1.core_ok.cur_vars_le))
                      c0_hsteps_nogrp; fwd_call hScanLit
                      refine fullFwdScanLitM7Spec_intro rfl hms_s.1 hms_s.2.1 hms_s.2.2.2.2.1
                        hms_s.2.2.2.2.2.1 hms_s.2.2.1 href_ss hng_ss hsz_ss hl_lt
                        (fun _ => hlits_ss.symm ▸ hl_mem) hlm_ss hm_s ?_
                      intro r1 ss1 m1' hlen1 hw1 hcv1 hl01 hdn1 hnd1 hal1 hfl1 hmrk1 hlm1
                        htmk1 hrr1 hll1 hel1 hrefs1 hhdr1 hng1 hsz1 hlits1 hr1 hm1'
                      have hms1 := hms_s.step hlen1 hw1 hcv1 hl01 hdn1 hnd1 hal1 hfl1 hmrk1 hlm1
                        htmk1 hrr1 hll1 hel1 hrefs1 hhdr1 hng1 hsz1 hlits1
                      c0_hsplit
                      · c0_hsteps!; exact hBs (drop_s, is, true, ()) _ ⟨ss1, hms1, by simp, hm1'⟩
                      · refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                          (fun d => (d, ()))
                          (fun d => d ≠ 0xFFFFFFFF#32 →
                            (cnfOfClauses F_cur).EntailsClause
                              (cnfClause ((fullArenaClauseLits st cref.toNat).filter
                                (· != d.toNat))) ∧
                            d.toNat < 2 * st.core.cur_vars)
                          (fun _ drop_1 hdrop_1 => by
                            have hln_lt1 : (l_use ^^^ 1#32).toNat < 2 * ss1.core.cur_vars := by
                              rwa [hcv1]
                            have hlm_ss1 : ∀ x < 2 * ss1.core.cur_vars,
                                ss1.core.lit_mark[x]?.getD 0#8 ≠ 0#8 ↔
                                  x ∈ fullArenaClauseLits ss1 cref.toNat := fun x hx => by
                              rw [hms1.2.2.2.2.2.2.2.2.2.1,
                                hms1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                              exact hlm_full x (Nat.lt_of_lt_of_le hx (hms1.2.2.2.1 ▸
                                Nat.mul_le_mul_left 2 hdwt.1.core_ok.cur_vars_le))
                            have hsz_ss1 : sz.toNat = fullArenaClauseSizeCore ss1.core cref.toNat :=
                              hsz_ss.trans hsz1.symm
                            c0_hsteps_nogrp; fwd_call hScanLit
                            refine fullFwdScanLitM7Spec_intro rfl hlen1 hw1 hl01 hdn1 hnd1
                              (hrefs1.symm ▸ href_ss) hng1 hsz_ss1 hln_lt1
                              (fun h => False.elim (Bool.noConfusion h)) hlm_ss1 hm1' ?_
                            intro r2 ss2 m2' hlen2 hw2 hcv2 hl02 hdn2 hnd2 hal2 hfl2 hmrk2 hlm2
                              htmk2 hrr2 hll2 hel2 hrefs2 hhdr2 hng2 hsz2 hlits2 hr2 hm2'
                            have hms2 := hms1.step hlen2 hw2 hcv2 hl02 hdn2 hnd2 hal2 hfl2 hmrk2
                              hlm2 htmk2 hrr2 hll2 hel2 hrefs2 hhdr2 hng2 hsz2 hlits2
                            c0_hsplit
                            · c0_hsteps!
                              exact hBs (drop_1, is, true, ()) _ ⟨ss2, hms2, by simp, hm2'⟩
                            · refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                                (fun d => (d, ()))
                                (fun d => d ≠ 0xFFFFFFFF#32 →
                                  (cnfOfClauses F_cur).EntailsClause
                                    (cnfClause ((fullArenaClauseLits st cref.toNat).filter
                                      (· != d.toNat))) ∧
                                  d.toNat < 2 * st.core.cur_vars)
                                (fun _ drop_2 hdrop_2 => by
                                  c0_hsteps!
                                  exact hLs (sz.toNat - (is + 1#32).toNat)
                                    (drop_2, is + 1#32, ()) _ (by omega)
                                    ⟨ss2, by omega, rfl, hdrop_2, hms2, hm2'⟩)
                                (fun Jd2 hJd2 => by
                                  c0_hsplit
                                  · have hr2_ent : (cnfOfClauses F_cur).EntailsClause
                                        (cnfClause ((fullArenaClauseLits st
                                          cref.toNat).filter (· != r2.toNat))) := by
                                      dsimp only [Arg.val] at hlits1 hr2
                                      rw [← hlits_ss, ← hlits1]
                                      rcases hr2 with h1 | h2 | ⟨_, h3⟩
                                      · exact absurd h1 hc
                                      · exact absurd h2 ‹r2 ≠ 0xFFFFFFFE#32›
                                      · exact h3
                                    have hr2_lt : r2.toNat < 2 * st.core.cur_vars := by
                                      rcases hr2 with h1 | h2 | ⟨hr2_mem, _⟩
                                      · exact absurd h1 hc
                                      · exact absurd h2 ‹r2 ≠ 0xFFFFFFFE#32›
                                      · have hr2_st : r2.toNat ∈
                                            fullArenaClauseLits st cref.toNat := by
                                          dsimp only [Arg.val] at hlits1 hr2_mem
                                          rw [hlits1] at hr2_mem
                                          change r2.toNat ∈ fullArenaClauseLits
                                            { ss with core :=
                                              { ss.core with lit_mark := st.core.lit_mark } }
                                            cref.toNat at hr2_mem
                                          rwa [← hlits_ss]
                                        exact hdwt.2.1.arena.lits_lt cref.toNat href_t hngt _ hr2_st
                                    c0_hsteps!
                                    exact hJd2 r2 (fun _ => ⟨hr2_ent, hr2_lt⟩)
                                  · c0_hsteps!; exact hJd2 drop_1 hdrop_1))
                          (fun Jd1 hJd1 => by
                            c0_hsplit
                            · have hr1_ent : (cnfOfClauses F_cur).EntailsClause
                                  (cnfClause ((fullArenaClauseLits st cref.toNat).filter
                                    (· != r1.toNat))) := by
                                rw [← hlits_ss]
                                rcases hr1 with h1 | h2 | ⟨_, h3⟩
                                · exact absurd h1 hc
                                · exact absurd h2 ‹r1 ≠ 0xFFFFFFFE#32›
                                · exact h3
                              have hr1_lt : r1.toNat < 2 * st.core.cur_vars := by
                                rcases hr1 with h1 | h2 | ⟨hr1_mem, _⟩
                                · exact absurd h1 hc
                                · exact absurd h2 ‹r1 ≠ 0xFFFFFFFE#32›
                                · have hr1_st : r1.toNat ∈ fullArenaClauseLits st cref.toNat := by
                                    change r1.toNat ∈ fullArenaClauseLits ss cref.toNat at hr1_mem
                                    rwa [← hlits_ss]
                                  exact hdwt.2.1.arena.lits_lt cref.toNat href_t hngt _ hr1_st
                              c0_hsteps!; exact hJd1 r1 (fun _ => ⟨hr1_ent, hr1_lt⟩)
                            · c0_hsteps!; exact hJd1 drop_s hdrop_s))
                    (fun Jl2 hJl2 => by
                      c0_hsplit
                      · c0_hsplit
                        · c0_hsteps!; exact hJl2 _ hl0_mem
                        · c0_hsteps!; exact hJl2 l1 hl1_mem
                      · c0_hsteps!; exact hJl2 l1 hl1_mem))
                (fun Jl1 hJl1 => by
                  c0_hsplit
                  · c0_hsteps!; exact hJl1 min_l hml_mem
                  · c0_hsteps!; exact hJl1 _ hli_mem)
          · c0_hsteps!
            exact hBs (drop_s, is, false, ()) _
              ⟨ss, hms_s, fun _ => hdrop_s, hm_s⟩
        · intro _ Ls _ hLs; c0_hsteps!
          exact hLs sz.toNat (drop_b, 0#32, ()) _
            ⟨sm1, Nat.zero_le _, by simp, fun h => absurd hdrop_ff h, hms_init, hm⟩
    · intro Lm hLm; c0_hsteps!
      have hl0_mem : (st.core.arena[(cref.setWidth 64 + 3#64).toNat]'
          hcr3_t).toNat ∈ fullArenaClauseLits st cref.toNat := by
        have hat := fwd_cl_lit_at hdwt href_t hszt (i := 0) (by omega)
        have hl0_eq : (fullArenaClauseLits st cref.toNat)[0]'hat.1 =
            (st.core.arena[(cref.setWidth 64 + 3#64).toNat]'hcr3_t).toNat :=
          hat.2.trans (congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ hcr3_t))
        rw [← hl0_eq]; exact List.getElem_mem hat.1
      exact hLm sz.toNat (0#32, _, _, ()) _
        ⟨st.core.lit_mark, hdwt.1.core_ok.lit_mark_len, Nat.zero_le _, by simp,
         hl0_mem, fun x hx => by
           rw [show (0#32).toNat = 0 from rfl]
           simp only [List.take_zero, List.not_mem_nil]
           exact ⟨fun h => h (hdwt.2.2.1.2 x hx), False.elim⟩, hms⟩
  · c0_hsteps!
    exact hJm (false, drop_b, unk_b, _) _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hngt, rfl, rfl, hdwt,
       fun _ hne => ⟨hdrop_ent0 hne, (hdrop_lt0 hne)⟩, hms⟩

private theorem check_cl_mark_elim_lit_lt {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {cref sz im : BitVec 32} {v : BitVec 32}
    (hdw : FullDenseInvW c F0 F_cur s) (href : cref.toNat ∈ fullArenaClauseRefs s)
    (hng : fullArenaClauseGarb s cref.toNat = false)
    (hsz : sz.toNat = fullArenaClauseSizeCore s.core cref.toNat) (him : im.toNat < sz.toNat)
    (hcri : (cref.setWidth 64 + 3#64 + im.setWidth 64).toNat <
      (s.core.arena.set (cref.setWidth 64).toNat v).length) :
    ((s.core.arena.set (cref.setWidth 64).toNat v)[(cref.setWidth 64 + 3#64 +
      im.setWidth 64).toNat]'hcri).toNat < 2 * s.core.cur_vars := by
  have harc := c.harena; unfold dimacsBound at harc
  have hal := hdw.1.core_ok.arena_len_le
  have hwf := hdw.2.1.arena.refs_wf cref.toNat href
  have hcr_le : cref.toNat + 3 + im.toNat < c.arena_cap := by omega
  have him_c0 : (cref.toNat + 3 + im.toNat) =
      (cref.setWidth 64 + 3#64 + im.setWidth 64).toNat := by c0_bound
  have hml_eq : (s.core.arena.set (cref.setWidth 64).toNat v)[(cref.setWidth 64 + 3#64 +
      im.setWidth 64).toNat]'hcri = s.core.arena[cref.toNat + 3 + im.toNat]'(by
        rw [hdw.1.core_ok.arena_len_arr]; omega) := by
    rw [List.getElem_set_ne (by rw [fwd_zext32_toNat]; omega)]
    exact fwd_getElem_congr him_c0.symm _ _
  rw [hml_eq]
  have hat := fwd_cl_lit_at hdw href hsz (i := im.toNat) him
  rw [← hat.2]
  exact hdw.2.1.arena.lits_lt cref.toNat href hng _ (List.getElem_mem hat.1)

private abbrev checkClMarkElimLoopExpr (c : FullCfg) (cref sz : Val i32) :
    Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (Lm : Tup Cont [[i32]]) =>
      Blocks.cons
        (fun (p : Tup Val [i32]) =>
          qC32 CmpOp.ult (Arg.var p.fst) (Arg.var sz) fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (qZ32 (Arg.var cref) fun p_2 =>
            qA64 (Arg.var p_2.fst) (Arg.imm 3) fun p_3 =>
            qZ32 (Arg.var p.fst) fun p_4 =>
            qA64 (Arg.var p_3.fst) (Arg.var p_4.fst) fun p_5 =>
            qM64 (Arg.var p_5.fst) (Arg.imm 4) fun p_6 =>
            qA64 (Arg.var c.pArena) (Arg.var p_6.fst) fun p_7 =>
            Expr.load i32 (Arg.var p_7.fst) fun ld =>
            Expr.group
              (fun (_J : Tup Cont [[]]) =>
                Blocks.cons
                  (fun (_p : Tup Val []) =>
                    qA32 (Arg.var p.fst) (Arg.imm 1) fun p_8 =>
                    Expr.jump Lm.fst (Arg.var p_8.fst, ()))
                  Blocks.nil)
              fun J =>
              qZ32 (Arg.var ld) fun p_8 =>
              qA64 (Arg.var c.pVals) (Arg.var p_8.fst) fun p_9 =>
              Expr.load i8 (Arg.var p_9.fst) fun ld_1 =>
              qTr (Arg.imm 0) fun p_10 =>
              qL (OpCode.sext 8 32) (Arg.var ld_1, ()) fun p_11 =>
              qL (OpCode.sext 8 32) (Arg.var p_10.fst, ()) fun p_12 =>
              qC32 CmpOp.eq (Arg.var p_11.fst) (Arg.var p_12.fst) fun p_13 =>
              Expr.jnz (Arg.var p_13.fst)
                (qL (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p_14 =>
                 qZ32 (Arg.var p_14.fst) fun p_15 =>
                 qM64 (Arg.var p_15.fst) (Arg.imm 4) fun p_16 =>
                 qA64 (Arg.var c.pFlags) (Arg.var p_16.fst) fun p_17 =>
                 qL (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p_18 =>
                 qZ32 (Arg.var p_18.fst) fun p_19 =>
                 qM64 (Arg.var p_19.fst) (Arg.imm 4) fun p_20 =>
                 qA64 (Arg.var c.pFlags) (Arg.var p_20.fst) fun p_21 =>
                 Expr.load i32 (Arg.var p_21.fst) fun ld_2 =>
                 qO32 (Arg.var ld_2) (Arg.imm 16) fun p_22 =>
                 Expr.store (Arg.var p_22.fst) (Arg.var p_17.fst) (Expr.jump J.fst ()))
                (Expr.jump J.fst ()))
            (Expr.ret (Arg.imm true, ())))
        Blocks.nil)
    fun Lm => Expr.jump Lm.fst (Arg.imm 0, ())

private theorem check_cl_mark_elim_loop_wp (Γ : Env) {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {sf smg : FullState} {R : Mem 64 → Prop}
    {cref sz : BitVec 32} {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hmx : c.max_vars < 2 * 2 ^ 28) (harc : c.arena_cap < 2 * 2 ^ 28)
    (hdwf : FullDenseInvW c F0 F_cur sf) (href_f : cref.toNat ∈ fullArenaClauseRefs sf)
    (hng_f : fullArenaClauseGarb sf cref.toNat = false)
    (hsz_f : fullArenaClauseSizeCore sf.core cref.toNat = sz.toNat)
    (hdw_g : FullDenseInvW c F0 F_cur smg)
    (har_eq : ∀ i, i ≠ cref.toNat → smg.core.arena[i]? = sf.core.arena[i]?)
    (hvals_eq : smg.core.vals = sf.core.vals)
    (hm : (FullMem c smg ⋆ R) m)
    (hret : ∀ fl_m : List (BitVec 32), fl_m.length = c.max_vars → ∀ mm,
      (FullMem c { smg with core := { smg.core with flags := fl_m } } ⋆ R) mm →
      Q (true, ()) mm) :
    wp Γ Q X (checkClMarkElimLoopExpr c cref sz) m := by
  dsimp only [checkClMarkElimLoopExpr, qL, qA64, qM64, qA32, qO32, qZ32, qTr, qC32]
  refine wp_loop_group (ts := [i32])
    (fun rem_m (im, ()) mm => ∃ fl_m : List (BitVec 32),
      fl_m.length = c.max_vars ∧ im.toNat ≤ sz.toNat ∧ rem_m = sz.toNat - im.toNat ∧
      (FullMem c { smg with core := { smg.core with flags := fl_m } } ⋆ R) mm)
    ?_ ?_
  · rintro Lm rem_m ⟨im, ⟨⟩⟩ mm hLm ⟨fl_m, hflm, him_le, rfl, hmm⟩
    c0_hsplit
    · have him_lt : im.toNat < sz.toNat := hc
      have hcri : (cref.setWidth 64 + 3#64 + im.setWidth 64).toNat < smg.core.arena.length := by
        rw [hdw_g.1.core_ok.arena_len_arr]; have := hdwf.1.core_ok.arena_len_le
        have := hdwf.2.1.arena.refs_wf cref.toNat href_f; c0_bound
      have hcri_f : (cref.setWidth 64 + 3#64 + im.setWidth 64).toNat < sf.core.arena.length := by
        rw [hdwf.1.core_ok.arena_len_arr, ← hdw_g.1.core_ok.arena_len_arr]; exact hcri
      have hne_cr : (cref.setWidth 64 + 3#64 + im.setWidth 64).toNat ≠ cref.toNat := by
        have := hdwf.1.core_ok.arena_len_le; c0_bound
      have har_at : smg.core.arena[(cref.setWidth 64 + 3#64 + im.setWidth 64).toNat]'hcri =
          sf.core.arena[(cref.setWidth 64 + 3#64 + im.setWidth 64).toNat]'hcri_f := by
        have hq := har_eq _ hne_cr
        rwa [List.getElem?_eq_getElem hcri, List.getElem?_eq_getElem hcri_f,
          Option.some.injEq] at hq
      have hml_lt := check_cl_mark_elim_lit_lt (v := 0#32) hdwf href_f hng_f hsz_f.symm him_lt
        (by rw [List.length_set]; exact hcri_f)
      rw [List.getElem_set_ne (by rw [fwd_zext32_toNat]; exact hne_cr.symm)] at hml_lt
      have hml_lt' : (smg.core.arena[(cref.setWidth 64 + 3#64 + im.setWidth 64).toNat]'hcri).toNat <
          2 * sf.core.cur_vars := har_at ▸ hml_lt
      have hml_vals : (smg.core.arena[(cref.setWidth 64 + 3#64 +
          im.setWidth 64).toNat]'hcri).toNat < smg.core.vals.length := by
        rw [hvals_eq, hdwf.1.core_ok.vals_len]; have := hdwf.1.core_ok.cur_vars_le; omega
      have hml_fl : ((smg.core.arena[(cref.setWidth 64 + 3#64 + im.setWidth 64).toNat]'hcri >>>
          (1 : Nat)).setWidth 64).toNat < fl_m.length := by
        rw [hflm]; have := hdwf.1.core_ok.cur_vars_le; c0_bound
      have him1 : (im + 1#32).toNat = im.toNat + 1 := by c0_bound
      c0_hsteps_nogrp
      refine wp_join0 (P := fun mj => ∃ fl' : List (BitVec 32), fl'.length = c.max_vars ∧
          (FullMem c { smg with core := { smg.core with flags := fl' } } ⋆ R) mj)
        (fun _ mj ⟨fl', hfl', hmj⟩ => by
          c0_hsteps!; exact hLm (sz.toNat - (im + 1#32).toNat) (im + 1#32, ()) mj (by omega)
            ⟨fl', hfl', by omega, rfl, hmj⟩)
        (fun J hJ => by
          c0_hsplit
          · c0_hsteps!; exact hJ _ ⟨_, by simp [hflm], hm⟩
          · c0_hsteps!; exact hJ mm ⟨fl_m, hflm, hmm⟩)
    · c0_hsteps!; exact hret fl_m hflm mm hmm
  · intro Lm hLm; c0_hsteps!
    exact hLm sz.toNat (0#32, ()) _
      ⟨smg.core.flags, hdw_g.1.core_ok.flags_len, Nat.zero_le _, by simp, hm⟩

/-- Parametric `Func.wp` proof for `kissat_forward_check_clause`. -/
theorem kissat_forward_check_clause_wp (Γ : Env)
    (hScanLit : Γ.Has "kissat_forward_scan_literal" fullFwdScanLitM7Spec)
    (hUnwatch : Γ.Has "kissat_unwatch_large" fullUnwatchLargeSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" fullAddUnitSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" fullAddBinSpec)
    (hFlushUnits : Γ.Has "kissat_dense_flush_units" fullDenseFlushUnitsSpec) :
    ∀ a m Q X, fullFwdCheckClM7Spec a m Q X →
      Func.wp Γ kissat_forward_check_clause_body a m Q X := by
  rintro ⟨h, cref, ⟨⟩⟩ m0 Q X hSpec
  obtain ⟨c, F0, F_cur, s0, R, rfl, hdw0, href0, hm0, hQ⟩ :=
    fullFwdCheckClM7Spec_elim hSpec
  have hmx := c.hmaxv; have harc := c.harena; unfold dimacsBound at hmx harc
  have hwf0 := hdw0.2.1.arena.refs_wf cref.toNat href0
  have hal0_le := hdw0.1.core_ok.arena_len_le
  have har_len0 : cref.toNat < s0.core.arena.length := by rw [hdw0.1.core_ok.arena_len_arr]; omega
  have hcr_ar0 : (cref.setWidth 64).toNat < s0.core.arena.length := by
    rw [hdw0.1.core_ok.arena_len_arr, fwd_zext32_toNat]; omega
  have hcr2_ar0 : (cref.setWidth 64 + 2#64).toNat < s0.core.arena.length := by
    rw [hdw0.1.core_ok.arena_len_arr]; c0_bound
  let hdr0 := s0.core.arena[(cref.setWidth 64).toNat]'hcr_ar0
  let sz0 := s0.core.arena[(cref.setWidth 64 + 2#64).toNat]'hcr2_ar0
  unfold Func.wp kissat_forward_check_clause_body
  c0_hsplit
  · c0_hsteps!; exact hQ true s0 m0 hdw0 rfl rfl rfl rfl rfl rfl (fun h => by cases h) hm0
  · have hng0 : fullArenaClauseGarb s0 cref.toNat = false := by
      unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
      rw [List.getElem?_eq_getElem har_len0, Option.getD_some]
      have hget : s0.core.arena[cref.toNat]'har_len0 = hdr0 :=
        fwd_getElem_congr (fwd_zext32_toNat cref).symm _ _
      rw [hget]
      have h0 : (hdr0 &&& 0x00080000#32) = 0#32 := by
        change (hdr0 &&& (0x00080000#32 ||| 0x00400000#32)) = 0#32 at hc
        have hsub : (0x00080000#32 : BitVec 32) &&& (0x00080000#32 ||| 0x00400000#32) =
            0x00080000#32 := by decide
        have hc' := congrArg (· &&& 0x00080000#32) hc
        rw [BitVec.and_assoc, BitVec.and_comm _ 0x00080000#32, hsub, BitVec.zero_and] at hc'
        exact hc'
      rw [h0]; rfl
    c0_hsplit
    · c0_hsteps!; exact hQ true s0 m0 hdw0 rfl rfl rfl rfl rfl rfl (fun h => by cases h) hm0
    · have hsz0_eq : sz0.toNat = fullArenaClauseSizeCore s0.core cref.toNat := by
        unfold sz0 fullArenaClauseSizeCore
        rw [List.getElem?_eq_getElem (by rw [hdw0.1.core_ok.arena_len_arr]; omega),
          Option.getD_some]
        exact congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)
      have hhdr0_eq : hdr0 = fullArenaHdr s0 cref.toNat := by
        unfold hdr0 fullArenaHdr fullArenaHdrCore
        rw [List.getElem?_eq_getElem har_len0, Option.getD_some]
        exact fwd_getElem_congr (fwd_zext32_toNat cref) _ _
      c0_hsteps_nogrp
      refine wp_loop_group (ts := [i32, i32]) (fun rem (hdr, sz, ()) ms => ∃ st : FullState,
          rem = sz.toNat ∧ 3 ≤ sz.toNat ∧ FullDenseInvW c F0 F_cur st ∧
          st.core.cur_vars = s0.core.cur_vars ∧ st.core.arena_len = s0.core.arena_len ∧
          st.core.fuel = s0.core.fuel ∧ fullArenaClauseRefs st = fullArenaClauseRefs s0 ∧
          st.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
          st.scratch.red_refs = s0.scratch.red_refs ∧ hdr = fullArenaHdr st cref.toNat ∧
          sz.toNat = fullArenaClauseSizeCore st.core cref.toNat ∧
          fullArenaClauseGarb st cref.toNat = false ∧ (FullMem c st ⋆ R) ms)
        ?_ ?_
      · rintro L rem ⟨hdr, sz, ⟨⟩⟩ ms hL
          ⟨st, rfl, hsz3, hdwt, hcvt, halt, hflt, hrefst, htmkt, hrrt, hhdrt, hszt, hngt, hms⟩
        have href_t : cref.toNat ∈ fullArenaClauseRefs st := hrefst.symm ▸ href0
        have hwf_t := hdwt.2.1.arena.refs_wf cref.toNat href_t
        have hal_t := hdwt.1.core_ok.arena_len_le
        have har_len_t : cref.toNat < st.core.arena.length := by
          rw [hdwt.1.core_ok.arena_len_arr]; omega
        have hcr_art : (cref.setWidth 64).toNat < st.core.arena.length := by
          rw [hdwt.1.core_ok.arena_len_arr, fwd_zext32_toNat]; omega
        have hsz_le_cv : sz.toNat ≤ st.core.cur_vars := by
          have := fwd_clause_nodup_len_le hdwt href_t hngt
          change fullArenaClauseSizeCore st.core cref.toNat ≤ st.core.cur_vars at this; omega
        have hent_C := hdwt.2.1.arena.entails cref.toNat href_t hngt
        c0_hsplit
        · refine wp_loop_break_group (brkTs := [.bool, i32, i32]) (lpTs := [i32, i32])
            (fun (sat_b, drop_b, _, ()) m1 => m1 = ms ∧
              (sat_b = false → drop_b ≠ 0xFFFFFFFF#32 → drop_b.toNat < 2 * st.core.cur_vars ∧
                st.core.vals[drop_b.toNat]?.getD 0#8 = 0xFF#8))
            (fun rem_i (drop_i, i, ()) mi => mi = ms ∧
              i.toNat ≤ sz.toNat ∧ rem_i = sz.toNat - i.toNat ∧ (drop_i ≠ 0xFFFFFFFF#32 →
                drop_i.toNat < 2 * st.core.cur_vars ∧
                st.core.vals[drop_i.toNat]?.getD 0#8 = 0xFF#8))
            ?_ ?_ ?_
          · rintro _ ⟨sat_b, drop_b, _, ⟨⟩⟩ m1 ⟨rfl, hfalse_drop⟩
            c0_hsplit
            · c0_hsteps_nogrp
              let ag' := st.core.arena_garbage + 3#64 + sz.setWidth 64
              let ar' := st.core.arena.set (cref.setWidth 64).toNat (hdr ||| 0x00080000#32)
              let smg : FullState :=
                { st with core := { st.core with arena := ar', arena_garbage := ag' } }
              have hmg := fwd_denseInvW_markGarb hdwt href_t (arena' := ar') (ag' := ag')
                (by simp [ar', hdwt.1.core_ok.arena_len_arr]) (Or.inl (by
                  dsimp only [ar']; rw [fwd_zext32_toNat, hhdrt]
                  exact List.getElem?_set_self har_len_t))
                (fun i hne _ => by
                  dsimp only [ar']; rw [fwd_zext32_toNat]; exact List.getElem?_set_ne hne.symm)
              refine check_cl_mark_elim_loop_wp Γ hmx harc hdwt href_t hngt hszt.symm hmg.1
                (fun i hne => by
                  dsimp only [smg, ar']; rw [fwd_zext32_toNat]
                  exact List.getElem?_set_ne hne.symm)
                rfl hm fun fl_m hflm mm hmm =>
                hQ true _ mm (fwd_denseInvW_with_flags hmg.1 hflm) hcvt halt hflt
                  (hmg.2.trans hrefst) htmkt hrrt (fun h => by cases h) hmm
            · have hdrop_ent0 : drop_b ≠ 0xFFFFFFFF#32 → (cnfOfClauses F_cur).EntailsClause
                    (cnfClause ((fullArenaClauseLits st cref.toNat).filter
                      (· != drop_b.toNat))) :=
                fun hne => by
                  obtain ⟨hlt_d, hff_d⟩ := hfalse_drop hc hne
                  exact fwd_drop_false_lit hdwt.2.1 hdwt.2.2.2.2.2.1 hent_C hlt_d hff_d
              have hdrop_lt0 : drop_b ≠ 0xFFFFFFFF#32 → drop_b.toNat < 2 * st.core.cur_vars :=
                fun hne => (hfalse_drop hc hne).1
              refine wp_join_state (ts := [i32, i32, .bool])
                (α := Bool × BitVec 32 × BitVec 32 × FullState)
                (fun x => (x.2.1, x.2.2.1, x.1, ())) (fun x mj =>
                  x.2.2.2.core.cur_vars = st.core.cur_vars ∧
                  x.2.2.2.core.arena_len = st.core.arena_len ∧ x.2.2.2.core.fuel = st.core.fuel ∧
                  fullArenaClauseRefs x.2.2.2 = fullArenaClauseRefs st ∧
                  fullArenaHdr x.2.2.2 cref.toNat = fullArenaHdr st cref.toNat ∧
                  fullArenaClauseSizeCore x.2.2.2.core cref.toNat =
                    fullArenaClauseSizeCore st.core cref.toNat ∧
                  fullArenaClauseLits x.2.2.2 cref.toNat = fullArenaClauseLits st cref.toNat ∧
                  fullArenaClauseGarb x.2.2.2 cref.toNat = false ∧
                  x.2.2.2.scratch.tarjan_mark = st.scratch.tarjan_mark ∧
                  x.2.2.2.scratch.red_refs = st.scratch.red_refs ∧
                  FullDenseInvW c F0 F_cur x.2.2.2 ∧ (x.1 = false → x.2.1 ≠ 0xFFFFFFFF#32 →
                    (cnfOfClauses F_cur).EntailsClause
                      (cnfClause ((fullArenaClauseLits st cref.toNat).filter
                        (· != x.2.1.toNat))) ∧
                    x.2.1.toNat < 2 * st.core.cur_vars) ∧
                  (FullMem c x.2.2.2 ⋆ R) mj)
                (fun _ ⟨sub_b, drop_f, _unk, sf⟩ mj
                    ⟨hcvf, half, hflf, hrefsf, hhdr_eq_f, hsz_eq_f, hlits_eq_f, hng_f,
                     htm_f, hrr_f, hdwf, hdrop_ent, hmj⟩ => by
                have href_f : cref.toNat ∈ fullArenaClauseRefs sf := hrefsf.symm ▸ href_t
                have hhdr_f : hdr = fullArenaHdr sf cref.toNat := hhdrt.trans hhdr_eq_f.symm
                have hsz_f : fullArenaClauseSizeCore sf.core cref.toNat = sz.toNat :=
                  hsz_eq_f.trans hszt.symm
                have har_len_f : cref.toNat < sf.core.arena.length := by
                  rw [hdwf.1.core_ok.arena_len_arr]; omega
                have hcr_arf : (cref.setWidth 64).toNat < sf.core.arena.length := by
                  rw [hdwf.1.core_ok.arena_len_arr, fwd_zext32_toNat]; omega
                c0_hsplit
                · c0_hsteps_nogrp
                  let ag' := sf.core.arena_garbage + 3#64 + sz.setWidth 64
                  let ar' := sf.core.arena.set (cref.setWidth 64).toNat (hdr ||| 0x00080000#32)
                  let smg : FullState :=
                    { sf with
                      core := { sf.core with arena := ar', arena_garbage := ag' },
                      scratch := { sf.scratch with fwd_sub_cnt := sf.scratch.fwd_sub_cnt + 1#64 } }
                  have hmg := fwd_denseInvW_markGarb hdwf href_f (arena' := ar') (ag' := ag')
                    (by simp [ar', hdwf.1.core_ok.arena_len_arr]) (Or.inl (by
                      dsimp only [ar']; rw [fwd_zext32_toNat, hhdr_f]
                      exact List.getElem?_set_self har_len_f))
                    (fun i hne _ => by
                      dsimp only [ar']; rw [fwd_zext32_toNat]; exact List.getElem?_set_ne hne.symm)
                  have hdw_sub := fwd_denseInvW_with_scratch hmg.1
                    (sc' := smg.scratch) { hdwf.1.scratch_ok with } rfl rfl
                  refine check_cl_mark_elim_loop_wp Γ hmx harc hdwf href_f hng_f hsz_f hdw_sub
                    (fun i hne => by
                      dsimp only [smg, ar']; rw [fwd_zext32_toNat]
                      exact List.getElem?_set_ne hne.symm)
                    rfl hm fun fl_m hflm mm hmm =>
                    hQ true _ mm (fwd_denseInvW_with_flags hdw_sub hflm) (hcvf.trans hcvt)
                      (half.trans halt) (hflf.trans hflt) (hmg.2.trans (hrefsf.trans hrefst))
                      (htm_f.trans htmkt) (hrr_f.trans hrrt) (fun h => by cases h) hmm
                · c0_hsplit
                  · c0_hsteps!
                    exact hQ true sf mj hdwf (hcvf.trans hcvt) (half.trans halt) (hflf.trans hflt)
                      (hrefsf.trans hrefst) (htm_f.trans htmkt) (hrr_f.trans hrrt)
                      (fun h => by cases h) hmj
                  · obtain ⟨hent_drop, hdrop_lt⟩ := hdrop_ent ‹sub_b = false› hc
                    dsimp only at hdrop_lt
                    have hdrop_lt_f : drop_f.toNat < 2 * sf.core.cur_vars := by
                      rw [hcvf]; exact hdrop_lt
                    have hdrop_vals : drop_f.toNat < sf.core.vals.length := by
                      rw [hdwf.1.core_ok.vals_len]; have := hdwf.1.core_ok.cur_vars_le; omega
                    have hdrop_fl : ((drop_f >>> (1 : Nat)).setWidth 64).toNat <
                        sf.core.flags.length := by
                      rw [hdwf.1.core_ok.flags_len]; have := hdwf.1.core_ok.cur_vars_le; c0_bound
                    c0_hsteps_nogrp
                    refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
                      (fun fl1 mf1 => fl1.length = c.max_vars ∧
                        (FullMem c { sf with core := { sf.core with flags := fl1 } } ⋆ R) mf1)
                      (fun _ fl1 mf1 ⟨hfl1, hmf1⟩ => by
                        let sf0 : FullState := { sf with core := { sf.core with flags := fl1 } }
                        have hdwf0 : FullDenseInvW c F0 F_cur sf0 :=
                          fwd_denseInvW_with_flags hdwf hfl1
                        c0_hsteps_nogrp
                        let sf1 : FullState :=
                          { sf0 with scratch := { sf0.scratch with
                              fwd_str_cnt := sf0.scratch.fwd_str_cnt + 1#64 } }
                        have hdwf1 : FullDenseInvW c F0 F_cur sf1 :=
                          fwd_denseInvW_with_scratch hdwf0 (sc' := sf1.scratch)
                            { hdwf0.1.scratch_ok with } rfl rfl
                        fwd_call hUnwatch
                        refine ⟨c, sf1, R, rfl, hdwf1.1, (fwd_denseWatchesInv_of_w hdwf1).layout,
                          hm, ?_⟩
                        intro wvec' wstk' wu' m_u su hlen_u _ hwm_u hm_u
                        have hdw_u : FullDenseInvW c F0 F_cur su :=
                          fwd_denseInvW_of_unwatch hdwf1 hlen_u (hwm_u F_cur hdwf1.2.1.watches)
                        have href_u : cref.toNat ∈ fullArenaClauseRefs su := href_f
                        have har_len_u : cref.toNat < su.core.arena.length := har_len_f
                        have hcr_aru : (cref.setWidth 64).toNat < su.core.arena.length := hcr_arf
                        c0_hsteps_nogrp
                        refine wp_loop_group (ts := [i32, i32])
                          (fun rem_f (i, nsz, ()) mf => ∃ tmp' : List (BitVec 32),
                            let sf' : FullState := { su with core := { su.core with tmp := tmp' } }
                            tmp'.length = c.max_vars ∧
                            i.toNat ≤ sz.toNat ∧ rem_f = sz.toNat - i.toNat ∧
                            nsz.toNat ≤ i.toNat ∧
                            (tmp'.take nsz.toNat).map BitVec.toNat =
                              (((fullArenaClauseLits st cref.toNat).take i.toNat).filter
                                (· != drop_f.toNat)) ∧
                            (FullMem c sf' ⋆ R) mf)
                          ?_ ?_
                        · rintro Lf rem_f ⟨i, nsz, ⟨⟩⟩ mf hLf
                            ⟨tmp', htl', hi_le, rfl, hnsz_le, hfilt, hmf⟩
                          let sf' : FullState := { su with core := { su.core with tmp := tmp' } }
                          c0_hsplit
                          · have hi_lt : i.toNat < sz.toNat := hc
                            have hcri : (cref.setWidth 64 + 3#64 + i.setWidth 64).toNat <
                                su.core.arena.length := by
                              rw [hdw_u.1.core_ok.arena_len_arr]; c0_bound
                            let l_i := su.core.arena[(cref.setWidth 64 + 3#64 +
                              i.setWidth 64).toNat]'hcri
                            have hli_eq : (fullArenaClauseLits st cref.toNat)[i.toNat]'(by
                                  unfold fullArenaClauseLits fullArenaClauseLitsCore
                                  simp only [List.length_take, List.length_drop, List.length_map]
                                  rw [hdwt.1.core_ok.arena_len_arr]; omega) = l_i.toNat := by
                              have hat := fwd_cl_lit_at hdw_u href_u hsz_f.symm hi_lt
                              have hli_su : (fullArenaClauseLits su cref.toNat)[i.toNat]'hat.1 =
                                  l_i.toNat :=
                                hat.2.trans (congrArg BitVec.toNat
                                  (fwd_getElem_congr (by c0_bound) _ _))
                              simpa only [show fullArenaClauseLits su cref.toNat =
                                  fullArenaClauseLits st cref.toNat from hlits_eq_f] using hli_su
                            have htake_succ :
                                (fullArenaClauseLits st cref.toNat).take (i.toNat + 1) =
                                (fullArenaClauseLits st cref.toNat).take i.toNat ++
                                  [l_i.toNat] := by
                              rw [List.take_succ_eq_append_getElem (by
                                unfold fullArenaClauseLits fullArenaClauseLitsCore
                                simp only [List.length_take, List.length_drop, List.length_map]
                                rw [hdwt.1.core_ok.arena_len_arr]; omega), hli_eq]
                            have hi1 : (i + 1#32).toNat = i.toNat + 1 := by c0_bound
                            c0_hsteps_nogrp
                            refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
                              (fun x => (x.1, ())) (fun x mj =>
                                x.2.length = c.max_vars ∧ x.1.toNat ≤ i.toNat + 1 ∧
                                (x.2.take x.1.toNat).map BitVec.toNat =
                                  ((fullArenaClauseLits st cref.toNat).take (i.toNat + 1)).filter
                                    (· != drop_f.toNat) ∧
                                (FullMem c { su with core := { su.core with tmp := x.2 } } ⋆ R) mj)
                              (fun _ ⟨nsz', tmp''⟩ mj ⟨htl'', hnsz_le', hfilt', hmj⟩ => by
                                c0_hsteps!
                                exact hLf (sz.toNat - (i + 1#32).toNat) (i + 1#32, nsz', ()) mj
                                  (by omega) ⟨tmp'', htl'', by omega, rfl,
                                    by rw [hi1]; exact hnsz_le', by rw [hi1]; exact hfilt', hmj⟩)
                              (fun J52 hJ52 => by
                                c0_hsplit
                                · have hnsz_tmp : (nsz.setWidth 64).toNat < tmp'.length := by
                                    rw [htl', fwd_zext32_toNat]
                                    have := hdwt.1.core_ok.cur_vars_le; omega
                                  have hnsz1 : (nsz + 1#32).toNat = nsz.toNat + 1 := by c0_bound
                                  c0_hsteps!
                                  let tmp'' := tmp'.set (nsz.setWidth 64).toNat l_i
                                  have htake_set : (tmp''.take (nsz.toNat + 1)).map BitVec.toNat =
                                      (tmp'.take nsz.toNat).map BitVec.toNat ++ [l_i.toNat] := by
                                    have hlt_m : nsz.toNat + 1 ≤ tmp''.length := by
                                      simp only [tmp'', List.length_set, htl']
                                      have := hdwt.1.core_ok.cur_vars_le; omega
                                    rw [List.take_succ_eq_append_getElem hlt_m, List.map_append,
                                      List.map_singleton]
                                    congr 1
                                    · rw [List.take_set_of_le (by
                                        rw [fwd_zext32_toNat]; exact Nat.le_refl _)]
                                    · have h1 : tmp''[nsz.toNat]'(by
                                          simp only [tmp'', List.length_set, htl']
                                          have := hdwt.1.core_ok.cur_vars_le; omega) = l_i := by
                                        dsimp only [tmp'']
                                        rw [fwd_getElem_congr (fwd_zext32_toNat nsz).symm _
                                          (by simp only [List.length_set]; exact hnsz_tmp)]
                                        exact List.getElem_set_self
                                          (by rw [List.length_set]; exact hnsz_tmp)
                                      exact congrArg (fun x => [x.toNat]) h1
                                  have hl_c0 :
                                      su.core.arena[(cref.toNat + BitVec.toNat (3 : BitVec 64) +
                                        i.toNat) % 2 ^ 64]'(by
                                          rw [hdw_u.1.core_ok.arena_len_arr]; c0_bound) = l_i :=
                                    fwd_getElem_congr (by c0_bound) _ _
                                  rw [hl_c0] at hc
                                  exact hJ52 (nsz + 1#32, tmp'') _ ⟨by simp [tmp'', htl'],
                                    by rw [hnsz1]; omega, by
                                    rw [hnsz1, htake_set, htake_succ, List.filter_append, hfilt]
                                    have hne_n : (l_i.toNat != drop_f.toNat) = true :=
                                      bne_iff_ne.mpr fun h => hc (BitVec.eq_of_toNat_eq h)
                                    simp [hne_n], hm⟩
                                · have hl_c0 :
                                      su.core.arena[(cref.toNat + BitVec.toNat (3 : BitVec 64) +
                                        i.toNat) % 2 ^ 64]'(by
                                          rw [hdw_u.1.core_ok.arena_len_arr]; c0_bound) = l_i :=
                                    fwd_getElem_congr (by c0_bound) _ _
                                  rw [hl_c0] at hc
                                  c0_hsteps!
                                  exact hJ52 (nsz, tmp') mf ⟨htl', Nat.le_succ_of_le hnsz_le, by
                                    rw [htake_succ, List.filter_append, hfilt]
                                    have heq_n : (l_i.toNat != drop_f.toNat) = false :=
                                      bne_eq_false_iff_eq.mpr (congrArg BitVec.toNat hc)
                                    simp [heq_n], hmf⟩)
                          · have hdw_f' : FullDenseInvW c F0 F_cur sf' :=
                              fwd_denseInvW_with_tmp hdw_u htl'
                            have hi_eq : i.toNat = sz.toNat := by omega
                            have hC_len :
                                (fullArenaClauseLits st cref.toNat).length = sz.toNat := by
                              unfold fullArenaClauseLits fullArenaClauseLitsCore
                              simp only [List.length_map, List.length_take, List.length_drop]
                              rw [hdwt.1.core_ok.arena_len_arr]; omega
                            have htmp_eq : (tmp'.take nsz.toNat).map BitVec.toNat =
                                (fullArenaClauseLits st cref.toNat).filter (· != drop_f.toNat) := by
                              rw [hi_eq, ← hC_len, List.take_length] at hfilt; exact hfilt
                            have htmp_ent : (cnfOfClauses F_cur).EntailsClause
                                (cnfClause ((tmp'.take nsz.toNat).map BitVec.toNat)) := by
                              rw [htmp_eq]; exact hent_drop
                            have htmp_nd : (((tmp'.take nsz.toNat).map BitVec.toNat).map
                                (· / 2)).Nodup := by
                              rw [htmp_eq]
                              exact fwd_sublist_map_nodup (List.filter_sublist)
                                (hdwt.2.2.2.1 cref.toNat href_t hngt)
                            have htmp_lt : ∀ l ∈ (tmp'.take nsz.toNat).map BitVec.toNat,
                                l < 2 * sf'.core.cur_vars := fun l hl => by
                              rw [htmp_eq] at hl
                              have hmC := (List.mem_filter.mp hl).1
                              have hlt := hdwt.2.1.arena.lits_lt cref.toNat href_t hngt l hmC
                              dsimp only [sf', su, sf1]; rw [hcvf]; exact hlt
                            exact fwd_post_filter_wp Γ hAddUnit hAddBin hFlushUnits c F0 F_cur s0
                              st sf' R cref hdr sz i nsz mf Q X L hQ hL hmx harc hsz3
                              hdwt hcvt halt hflt hrefst htmkt hrrt hhdrt hszt hngt href_t hsz_le_cv
                              hdw_f' href_u har_len_u hcr_aru hcvf half hflf hrefsf hhdr_f htm_f
                              hrr_f hsz_f hng_f htl' hnsz_le hmf hi_eq htmp_ent htmp_nd htmp_lt
                        · intro Lf hLf; c0_hsteps!
                          exact hLf sz.toNat (0#32, 0#32, ()) m_u
                            ⟨su.core.tmp, hdw_u.1.core_ok.tmp_len_arr, Nat.zero_le _, by simp,
                             Nat.zero_le _, by simp, hm_u⟩)
                      (fun Jf hJf => by
                        c0_hsplit
                        · c0_hsteps!; exact hJf _ _ ⟨by simp [hdwf.1.core_ok.flags_len], hm⟩
                        · c0_hsteps!; exact hJf sf.core.flags mj ⟨hdwf.1.core_ok.flags_len, hmj⟩))
                (fun Jm hJm => by
                  exact fwd_mark_scan_wp Γ hScanLit c F0 F_cur s0 st R cref hdr sz
                    sat_b drop_b _ m1 Q X Jm (fun st_1 m' h => hJm st_1 m' h) hmx harc hsz3
                    hdwt hhdrt hszt hngt href_t hms hc hdrop_ent0 hdrop_lt0)
          · rintro Bi Li rem_i ⟨drop_i, i, ⟨⟩⟩ mi hBi hLi ⟨rfl, hi_le, rfl, hdrop_ok⟩
            c0_hsplit
            · have hi_lt : i.toNat < sz.toNat := hc
              have hcri :
                  (cref.setWidth 64 + 3#64 + i.setWidth 64).toNat < st.core.arena.length := by
                rw [hdwt.1.core_ok.arena_len_arr]; c0_bound
              let li := st.core.arena[(cref.setWidth 64 + 3#64 + i.setWidth 64).toNat]'hcri
              have hli_lt : li.toNat < 2 * st.core.cur_vars := by
                have hmem : li.toNat ∈ fullArenaClauseLitsCore st.core cref.toNat := by
                  rw [mem_fullArenaClauseLitsCore_iff (by rw [hdwt.1.core_ok.arena_len_arr]; omega)]
                  exact ⟨i.toNat, by omega,
                    congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)⟩
                exact hdwt.2.1.arena.lits_lt cref.toNat href_t hngt _ hmem
              have hli_v : (li.setWidth 64).toNat < st.core.vals.length := by
                rw [hdwt.1.core_ok.vals_len, fwd_zext32_toNat]
                have := hdwt.1.core_ok.cur_vars_le; omega
              have hi1 : (i + 1#32).toNat = i.toNat + 1 := by c0_bound
              c0_hsplit
              · c0_hsteps!; exact hBi (true, drop_i, i, ()) _ ⟨rfl, by simp⟩
              · refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun d => (d, ()))
                  (fun d => d ≠ 0xFFFFFFFF#32 →
                    d.toNat < 2 * st.core.cur_vars ∧ st.core.vals[d.toNat]?.getD 0#8 = 0xFF#8)
                  (fun _ d hd => by
                    c0_hsteps!
                    exact hLi (sz.toNat - (i + 1#32).toNat) (d, i + 1#32, ()) _ (by omega)
                      ⟨rfl, by omega, rfl, hd⟩)
                  (fun Jd hJd => by
                    c0_hsplit
                    · have hff_i : st.core.vals[li.toNat]?.getD 0#8 = 0xFF#8 := by
                        have hdom := hdwt.2.1.vals_domain li.toNat hli_lt
                        have hlt_v : li.toNat < st.core.vals.length := by
                          rw [hdwt.1.core_ok.vals_len]
                          have := hdwt.1.core_ok.cur_vars_le; omega
                        have hli_idx : (cref.toNat + BitVec.toNat (3 : BitVec 64) +
                            i.toNat) % 2 ^ 64 =
                            (cref.setWidth 64 + 3#64 + i.setWidth 64).toNat := by
                          have := hdwt.2.1.arena.refs_wf cref.toNat href_t
                          have := hdwt.1.core_ok.arena_len_le
                          rw [BitVec.toNat_add, BitVec.toNat_add, fwd_zext32_toNat,
                            fwd_zext32_toNat, show (3#64).toNat = 3 from rfl,
                            show BitVec.toNat (3 : BitVec 64) = 3 from rfl,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                            Nat.mod_eq_of_lt (by omega)]
                        have hli_c0 : st.core.arena[(cref.toNat + BitVec.toNat (3 : BitVec 64) +
                            i.toNat) % 2 ^ 64]'(by rw [hli_idx]; exact hcri) = li :=
                          fwd_getElem_congr hli_idx (by rw [hli_idx]; exact hcri) hcri
                        have hval_c0 : st.core.vals[(st.core.arena[(cref.toNat +
                                BitVec.toNat (3 : BitVec 64) + i.toNat) % 2 ^ 64]'(by
                                  rw [hli_idx]; exact hcri)).toNat]'(by
                                    rw [hli_c0]; exact hlt_v) =
                              st.core.vals[li.toNat]'hlt_v :=
                          fwd_getElem_congr (congrArg BitVec.toNat hli_c0) _ hlt_v
                        rw [List.getElem?_eq_getElem hlt_v, Option.getD_some] at hdom ⊢
                        exact fwd_bv8_dom_neg_slt hdom (by simpa only [hval_c0] using hc)
                      c0_hsplit
                      · c0_hsteps!; exact hJd li (fun _ => ⟨hli_lt, hff_i⟩)
                      · c0_hsteps!; exact hJd drop_i hdrop_ok
                    · c0_hsteps!; exact hJd drop_i hdrop_ok)
            · c0_hsteps!; exact hBi (false, drop_i, i, ()) _ ⟨rfl, fun _ => hdrop_ok⟩
          · intro _ Li _ hLi; c0_hsteps!
            exact hLi sz.toNat (0xFFFFFFFF#32, 0#32, ()) _
              ⟨rfl, Nat.zero_le _, by simp, fun h => absurd rfl h⟩
        · exact absurd hc (by decide)
      · intro L hL; c0_hsteps!
        exact hL sz0.toNat (hdr0, sz0, ()) m0
          ⟨s0, rfl, by omega, hdw0, rfl, rfl, rfl, rfl, rfl, rfl, hhdr0_eq, hsz0_eq, hng0, hm0⟩

end LeanQbe.T.Examples.Kissat.Proof.Forward

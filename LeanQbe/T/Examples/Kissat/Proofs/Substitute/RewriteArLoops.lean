/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArHelpers
import LeanQbe.T.Examples.Kissat.Src.Substitute
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Factored Inner-Loop WP Proofs for `kissat_substitute_clauses`
(`Proofs.Substitute.RewriteArLoops`)

Direct `FC.Head` + `BytesLemmas` + `ControlComb` proofs for the `chg = true` clause-rewrite body
(`ra_rewrite_clause`) extracted via `c0_subexpr!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Public Sub-AST Extraction & Pure/Spatial Micro-Kit -/

public abbrev raOp1 {t u : Ty} (c : OpCode [t] [u]) (a : Arg Val t) : Op Val [u] :=
  { sig := [t], code := c, args := (a, ()) }

public abbrev raOp2 {t u : Ty} (c : OpCode [t, t] [u]) (a b : Arg Val t) : Op Val [u] :=
  { sig := [t, t], code := c, args := (a, b, ()) }

c0_subexpr! computable raRewriteSub from kissat_substitute_clauses_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzT, to_call, callSkip,
   to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0]

private c0_subexpr! raGarbBodySub from raRewriteSub at
  [body 0, group, body 0, to_jnz, jnzF, entry, group, body 0]
private c0_subexpr! raMarkOrigSub from raGarbBodySub at [entry]

/-- AST for the `chg = true` clause-rewrite body (Loop 2 value/dedup/taut + Loop 3 + post-clear). -/
public abbrev raRewriteAst (J : Cont [i64, i64])
    (hp ar_ptr rp_ptr lm_ptr vals_ptr fl_ptr lvl_ptr orig_ptr cv ustk_ptr tmk_ptr
      p un ucap : BitVec 64)
    (hdr sz : BitVec 32) (np : BitVec 64) (saved : Bool) : Expr Val Cont [.bool] :=
  raRewriteSub hp ar_ptr rp_ptr vals_ptr fl_ptr lvl_ptr cv orig_ptr lm_ptr ustk_ptr ucap tmk_ptr
    (J, ()) un p hdr sz np saved

private def RaQPost (F : SubstExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
    SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
    RaNoLargePres h0 h' vs0 vs' → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
    h'.first_reducible = h0.first_reducible →
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat →
    vs'.repr = vs0.repr → (ok = false → F0.Unsat) → vs'.glue_used[23]? = vs0.glue_used[23]? →
    (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m'

section Kit
private theorem ra_add1_32 {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 :=
  bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem ra_add1_64 {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem ra_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem ra_lt_2m {a m : Nat} (h : a / 2 < m) : a < 2 * m :=
  Nat.mul_comm m 2 ▸ (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp h
private theorem ra_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) := by
  subst hn; congr 1
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem ra_addr1 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (1 * idx.toNat) := by
  rw [Nat.one_mul]; congr 1; exact BitVec.eq_of_toNat_eq (by
    rw [bv32_setWidth64_toNat, bv64_ofNat_toNat (Nat.lt_trans idx.isLt (by decide))])
private theorem ra_getD {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem ra_ni_self (h : FullHdr) : h.set_num_irred h.num_irred = h := by cases h; rfl
private theorem ra_nr_self (h : FullHdr) :
    h.set_num_redundant h.num_redundant = h := by cases h; rfl
private theorem ra_fl_self (vs : ArrVals) : { vs with flags := vs.flags } = vs := by cases vs; rfl
private theorem ra_tmk_self (vs : ArrVals) : { vs with tarjan_mark := vs.tarjan_mark } = vs := by
  cases vs; rfl
private theorem ra_blk_lt {p k sz n : Nat} (hk : k < 3 + sz) (h : p + 3 + sz ≤ n) : p + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_assoc p 3 sz ▸ Nat.add_lt_add_left hk p) h
private theorem ra_blk_last {p sz n : Nat} (h : p + 3 + sz ≤ n) : p + 3 + sz - 1 < n :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3)
    (Nat.le_trans (Nat.le_add_left 3 p) (Nat.le_add_right _ _))) Nat.zero_lt_one) h
private theorem ra_p3sz_sub1 {p : BitVec 64} {sz : BitVec 32}
    (h64 : p.toNat + 3 + sz.toNat < 2 ^ 64) :
    (p + 3#64 + sz.setWidth 64 - 1#64).toNat = p.toNat + 3 + sz.toNat - 1 := by
  have h1 := bv64_add3_zext_toNat (p := p) (j := sz) h64
  have hge : (1#64 : BitVec 64).toNat ≤ (p + 3#64 + sz.setWidth 64).toNat :=
    h1.symm ▸ Nat.le_trans (by decide : 1 ≤ 3)
      (Nat.le_trans (Nat.le_add_left 3 p.toNat) (Nat.le_add_right _ _))
  rw [bv64_sub_toNat hge, h1]; rfl

variable {A A' B B' C R : Mem 64 → Prop} {m : Mem 64} {G : Prop} {P : Mem 64 → Prop}
private theorem sep_ar (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem sep_al (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h
private theorem ex_l (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (A ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨B ⋆ R, sep_ar h⟩
private theorem ex_l2 (h : ∃ R, (((A ⋆ B) ⋆ C) ⋆ R) m) : ∃ R, (A ⋆ R) m := ex_l (ex_l h)
private theorem ex_r (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (B ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨A ⋆ R, sep_ar (sep_comm A B ▸ h)⟩
private theorem sep_l_u (f : ∀ {R}, (A ⋆ R) m → (∀ m', (A' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A' ⋆ B) ⋆ R) m' → P m') : G :=
  f (sep_ar h) fun m' hm' => hk m' (sep_al hm')
private theorem sep_l2_u (f : ∀ {R}, (A ⋆ R) m → (∀ m', (A' ⋆ R) m' → P m') → G)
    (h : (((A ⋆ B) ⋆ C) ⋆ R) m) (hk : ∀ m', (((A' ⋆ B) ⋆ C) ⋆ R) m' → P m') : G :=
  sep_l_u (sep_l_u f) h hk
private theorem sep_r_u (f : ∀ {R}, (B ⋆ R) m → (∀ m', (B' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A ⋆ B') ⋆ R) m' → P m') : G :=
  f (sep_ar (sep_comm A B ▸ h)) fun m' hm' => hk m' (sep_comm B' A ▸ sep_al hm')

variable {F : SubstExtraFrame} {hp : BitVec 64} {h0 h_out h1 h2 : FullHdr} {vs : ArrVals}
private theorem ra0_hdr (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (Eq (h1.At hp) ⋆ R') m := ex_l2 (ex_l2 (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩))))
private theorem ra0_ar (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.arena vs.arena ⋆ R') m :=
  ex_r (ex_l (ex_l2 (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩)))))
private theorem ra0_rp (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.repr vs.repr ⋆ R') m := ex_r (ex_l2 (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩))))
private theorem ra0_lm (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i8) h0.lit_mark vs.lit_mark ⋆ R') m :=
  ex_r (ex_l (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩))))
private theorem ra0_va (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i8) h0.values vs.values ⋆ R') m := ex_r (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩)))
private theorem ra0_ws1 (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.work_stk1 vs.work_stk1 ⋆ R') m :=
  ex_r (ex_l (ex_l2 (ex_l2 ⟨R, hm⟩)))
private theorem ra0_tmk (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.tarjan_mark vs.tarjan_mark ⋆ R') m := ex_r (ex_l2 (ex_l2 ⟨R, hm⟩))
private theorem ra0_sb (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.scratch_buf vs.scratch_buf ⋆ R') m := ex_r (ex_l2 ⟨R, hm⟩)
private theorem ra0_lvl (hfr0 : DenseHdrFrame h0 h_out) (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.level vs.level ⋆ R') m := by
  obtain ⟨R', h⟩ := ex_r (ex_l ⟨R, hm⟩)
  rw [ArrSet.congr_hdr hfr0.cfg.symm,
    ArrSet.carve (as := raScanRest) [.level] (by decide) (by decide) (by decide),
    ArrSet.cons, ArrSet.nil, sep_emp] at h
  exact ⟨_, sep_ar h⟩
private theorem ra0_upd_hdr (hm : RaScanMem0 F hp h0 h_out h1 vs R m)
    (step : ∀ {R'}, (Eq (h1.At hp) ⋆ R') m → (∀ m', (Eq (h2.At hp) ⋆ R') m' → P m') → G)
    (hk : ∀ m', RaScanMem0 F hp h0 h_out h2 vs R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_l2_u (sep_l2_u (sep_l2_u step)))) hm hk
private theorem ra0_upd_ar {ar' : List (BitVec 32)} (hm : RaScanMem0 F hp h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.arena vs.arena ⋆ R') m →
      (∀ m', (array (t := i32) h0.arena ar' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RaScanMem0 F hp h0 h_out h1 { vs with arena := ar' } R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_l2_u (sep_l2_u (sep_l_u (sep_r_u step))))) hm fun m' hm' =>
    hk m' (by dsimp only [RaScanMem0] at hm' ⊢; rw [ra_scanRest_eq]; exact hm')
private theorem ra0_upd_lm {lm' : List (BitVec 8)} (hm : RaScanMem0 F hp h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i8) h0.lit_mark vs.lit_mark ⋆ R') m →
      (∀ m', (array (t := i8) h0.lit_mark lm' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RaScanMem0 F hp h0 h_out h1 { vs with lit_mark := lm' } R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_l2_u (sep_l_u (sep_r_u step)))) hm fun m' hm' =>
    hk m' (by dsimp only [RaScanMem0] at hm' ⊢; rw [ra_scanRest_eq]; exact hm')
private theorem ra0_upd_ws1 {ws' : List (BitVec 32)} (hm : RaScanMem0 F hp h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.work_stk1 vs.work_stk1 ⋆ R') m →
      (∀ m', (array (t := i32) h0.work_stk1 ws' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RaScanMem0 F hp h0 h_out h1 { vs with work_stk1 := ws' } R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_l_u (sep_r_u step))) hm fun m' hm' =>
    hk m' (by dsimp only [RaScanMem0] at hm' ⊢; rw [ra_scanRest_eq]; exact hm')
private theorem ra0_upd_tmk {tmk' : List (BitVec 32)} (hm : RaScanMem0 F hp h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.tarjan_mark vs.tarjan_mark ⋆ R') m →
      (∀ m', (array (t := i32) h0.tarjan_mark tmk' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RaScanMem0 F hp h0 h_out h1 { vs with tarjan_mark := tmk' } R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_r_u step)) hm fun m' hm' =>
    hk m' (by dsimp only [RaScanMem0] at hm' ⊢; rw [ra_scanRest_eq]; exact hm')
private theorem ra0_upd_fl {fl' : List (BitVec 32)} (hm : RaScanMem0 F hp h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.flags vs.flags ⋆ R') m →
      (∀ m', (array (t := i32) h0.flags fl' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RaScanMem0 F hp h0 h_out h1 { vs with flags := fl' } R m' → P m') : G :=
  sep_l2_u (sep_l_u (sep_r_u step)) hm fun m' hm' =>
    hk m' (by dsimp only [RaScanMem0] at hm' ⊢; rw [ra_scanRest_eq]; exact hm')

variable {Γ : Env} {Q : Post [.bool]} {X : XPost}
private theorem ra_wp_call {ps rets : List Ty} {f : String} {args : Tup (Arg Val) ps}
    {vs_a : Tup Val ps} {k : Tup Val rets → Expr Val Cont [.bool]} {S : Spec ps rets}
    (hf : Γ.Has f S) (hvs : vals args = vs_a)
    (hcall : S vs_a m (fun r m' => wp Γ Q X (k r) m') X) : wp Γ Q X (.call f args k) m :=
  head_wp_call hvs (hf vs_a m _ X hcall)
private theorem ra_ld_hdr {h : FullHdr} {off : Nat} {val : BitVec 64}
    {k : BitVec 64 → Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : ∃ R, (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (raOp2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off))) fun p =>
      .load i64 (.var p.1) k) m := by
  rcases hm with ⟨R, hm⟩; refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk
private theorem ra_st_hdr {h h' : FullHdr} {off : Nat} {v0 : BitVec 64} {v : Arg Val i64}
    {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (raOp2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off))) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem ra_st_hdr_sub (hF : SubstExtraFrameOk F) {h h' : FullHdr} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hfr : DenseHdrFrame h h')
    (hm : (SubstMem hp h substClausesArrs vs ⋆ F hp h ⋆ R) m)
    (hk : ∀ m', (SubstMem hp h' substClausesArrs vs ⋆ F hp h' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (raOp2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off))) fun p =>
      .store (t := i64) v (.var p.1) k) m :=
  ra_st_hdr hoff hslice hupd (sep_ar (sep_ar hm)) fun m' hm' => hk m' (by
    have h1 := sep_al (sep_al hm'); unfold SubstMem at h1 ⊢
    rw [ArrSet.congr_hdr hfr.cfg, hF hp h h' hfr] at h1; exact h1)
private theorem ra_ld32_64 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : ∃ R, (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (raOp2 (.mul i64) (.var idx) (.imm 4#64)) fun o =>
      .let_ (raOp2 (.add i64) (.var base) (.var o.1)) fun p => .load i32 (.var p.1) k) m :=
  Exists.elim hm fun _ h => head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ra_addr4 hn) hlt h hk
private theorem ra_ld32_u32 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 32)}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (raOp1 (.zext 32 64) (.var idx)) fun z =>
      .let_ (raOp2 (.mul i64) (.var z.1) (.imm 4#64)) fun o =>
      .let_ (raOp2 (.add i64) (.var base) (.var o.1)) fun p => .load i32 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| ra_ld32_64 (bv32_setWidth64_toNat idx) hlt hm hk
private theorem ra_ld32_off3 {base p : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 32)}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hlt : p.toNat + 3 + idx.toNat < xs.length)
    (h64 : xs.length < 2 ^ 64) (hm : ∃ R, (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[p.toNat + 3 + idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (raOp2 (.add i64) (.var p) (.imm 3#64)) fun p1 =>
      .let_ (raOp1 (.zext 32 64) (.var idx)) fun p2 =>
      .let_ (raOp2 (.add i64) (.var p1.1) (.var p2.1)) fun p3 =>
      .let_ (raOp2 (.mul i64) (.var p3.1) (.imm 4#64)) fun o =>
      .let_ (raOp2 (.add i64) (.var base) (.var o.1)) fun a => .load i32 (.var a.1) k) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    ra_ld32_64 (bv64_add3_zext_toNat (Nat.lt_trans hlt h64)) hlt hm hk
private theorem ra_st32_64 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (raOp2 (.mul i64) (.var idx) (.imm 4#64)) fun o =>
      .let_ (raOp2 (.add i64) (.var base) (.var o.1)) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ra_addr4 hn) hlt hm hk
private theorem ra_st32_64_or {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {a b : Arg Val i32} {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n (a.val ||| b.val)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (raOp2 (.mul i64) (.var idx) (.imm 4#64)) fun o =>
      .let_ (raOp2 (.add i64) (.var base) (.var o.1)) fun p =>
      .let_ (raOp2 (.or i32) a b) fun v => .store (t := i32) (.var v.1) (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_or rfl rfl <|
    wp_store_array (t := i32) (by decide) (ra_addr4 hn) hlt hm hk
private theorem ra_st32_u32 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 32)}
    {v : Arg Val i32} {k : Expr Val Cont [.bool]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (raOp1 (.zext 32 64) (.var idx)) fun z =>
      .let_ (raOp2 (.mul i64) (.var z.1) (.imm 4#64)) fun o =>
      .let_ (raOp2 (.add i64) (.var base) (.var o.1)) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| ra_st32_64 (bv32_setWidth64_toNat idx) hlt hm hk
private theorem ra_ld8 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 8)}
    {k : BitVec 8 → Expr Val Cont [.bool]} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i8) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (raOp1 (.zext 32 64) (.var idx)) fun z =>
      .let_ (raOp2 (.add i64) (.var base) (.var z.1)) fun p => .load i8 (.var p.1) k) m :=
  Exists.elim hm fun _ h => head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (ra_addr1 base idx) hlt h hk
private theorem ra_st8 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 8)} {v : BitVec 32}
    {k : Expr Val Cont [.bool]} (hlt : idx.toNat < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) base (xs.set idx.toNat (v.setWidth 8)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (raOp1 (.zext 32 64) (.var idx)) fun z =>
      .let_ (raOp2 (.add i64) (.var base) (.var z.1)) fun p =>
      .let_ (raOp1 (.trunc 32 8) (.imm v)) fun pv => .store (t := i8) (.var pv.1) (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (ra_addr1 base idx) hlt hm hk
private theorem ra_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (raOp2 (.cmp .ult (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ra_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (raOp2 (.cmp .ule (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem ra_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (raOp2 (.cmp .ugt (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ra_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (raOp2 (.cmp .eq (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ra_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (raOp2 (.cmp .ne (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ra_dec_hdr {off : Nat} {v0 : BitVec 64} {h_dec : FullHdr} {J : Cont []}
    (hoff : off + 8 ≤ 1152) (hslice : (h1.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h1.toBytes.take off ++ Int.toBytes 8 (v0 - 1#64).toInt ++ h1.toBytes.drop (off + 8) =
      h_dec.toBytes) (hm : RaScanMem0 F hp h0 h_out h1 vs R m)
    (hDec : ∀ m', RaScanMem0 F hp h0 h_out h_dec vs R m' → J () m') (hKeep : J () m) :
    wp Γ Q X (.let_ (raOp2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off))) fun p1 =>
      .load i64 (.var p1.1) fun ld1 =>
      .let_ (raOp2 (.cmp .ugt i64 .bool rfl) (.var ld1) (.imm 0#64)) fun c =>
      .jnz (.var c.1)
        (.let_ (raOp2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off))) fun p2 =>
         .load i64 (.var p2.1) fun ld2 =>
         .let_ (raOp2 (.sub i64) (.var ld2) (.imm 1#64)) fun s =>
         .let_ (raOp2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off))) fun p3 =>
         .store (t := i64) (.var s.1) (.var p3.1) (.jump J ())) (.jump J ())) m :=
  ra_ld_hdr hoff hslice (ra0_hdr hm) <| ra_jnz_ugt
    (fun _ => ra_ld_hdr hoff hslice (ra0_hdr hm) <| head_wp_sub rfl rfl <|
      ra0_upd_hdr hm (fun h hk => ra_st_hdr hoff hslice hupd h hk)
        fun m' hm' => head_wp_jump rfl rfl (hDec m' hm'))
    (fun _ => head_wp_jump rfl rfl hKeep)
private theorem ra_i8_cmp0 {op : CmpOp} {v : BitVec 8} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : op.evalBits (v.signExtend 32) 0#32 = true → wp Γ Q X e₁ m)
    (hF : op.evalBits (v.signExtend 32) 0#32 = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (raOp1 (.trunc 32 8) (.imm 0#32)) fun z =>
      .let_ (raOp1 (.sext 8 32) (.var v)) fun sx =>
      .let_ (raOp1 (.sext 8 32) (.var z.1)) fun sz =>
      .let_ (raOp2 (.cmp op i32 .bool rfl) (.var sx.1) (.var sz.1)) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext_lit (by decide) rfl <| head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl hT hF
private theorem ra_u8_cmp0 {op : CmpOp} {v : BitVec 8} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : op.evalBits (v.setWidth 32) 0#32 = true → wp Γ Q X e₁ m)
    (hF : op.evalBits (v.setWidth 32) 0#32 = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (raOp1 (.trunc 32 8) (.imm 0#32)) fun z =>
      .let_ (raOp1 (.zext 8 32) (.var v)) fun zx =>
      .let_ (raOp1 (.zext 8 32) (.var z.1)) fun zz =>
      .let_ (raOp2 (.cmp op i32 .bool rfl) (.var zx.1) (.var zz.1)) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_zext rfl (by decide) <|
    head_wp_zext_lit (by decide) rfl <| head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl hT hF
end Kit

/-! ## 2. Garbage / Unit / Binary Post-Clear Branch (`ra_mark_orig_wp`, `ra_garb_body`) -/

private theorem ra_mark_orig_wp {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp p : BitVec 64} {hdr sz : BitVec 32} {saved : Bool}
    {h0 h_out : FullHdr} {vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64} {Jm : Cont []}
    (hfr0 : DenseHdrFrame h0 h_out) (hb : SubstHdrBounds h_out)
    (hlen3 : ArrLensOk h_out substClausesArrs vs3)
    (hp_blk : p.toNat + 3 + sz.toNat ≤ vs3.arena.length)
    (hsaved : saved = true → sz.toNat ≤ vs3.scratch_buf.length)
    (hm3 : RaScanMem0 F hp h0 h_out h_out vs3 R m3)
    (hJm : ∀ fl' m', fl'.length = vs3.flags.length →
      RaScanMem0 F hp h0 h_out h_out { vs3 with flags := fl' } R m' → Jm () m') :
    wp Γ Q X (raMarkOrigSub h0.arena h0.values h0.flags h0.level h0.cur_vars h0.scratch_buf
      p hdr sz saved (Jm, ())) m3 := by
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
    hfr0.cur_vars ▸ hmv_out ▸ hb.dense.cur_vars_le
  have har64 : vs3.arena.length < 2 ^ 64 :=
    (hlen3 .arena (by decide) : vs3.arena.length = h_out.arena_cap.toNat).symm ▸
      Nat.lt_trans hb.dense.arena_cap_lt (by decide)
  have hval3 : vs3.values.length = 2 * h0.max_vars.toNat := hmv_out ▸ hlen3 .values (by decide)
  have hlvl3 : vs3.level.length = h0.max_vars.toNat := hmv_out ▸ hlen3 .level (by decide)
  have hfl3 : vs3.flags.length = h0.max_vars.toNat := hmv_out ▸ hlen3 .flags (by decide)
  dsimp only [raMarkOrigSub]
  refine head_wp_and rfl rfl <| ra_jnz_eq (fun _ => ?_) (fun _ =>
    head_wp_jump rfl rfl (hJm vs3.flags m3 rfl (ra_fl_self vs3 ▸ hm3)))
  refine wp_while_state1 (α := BitVec 32) id (fun oi => sz.toNat - oi.toNat)
    (fun oi mM => ∃ flM, oi.toNat ≤ sz.toNat ∧ flM.length = vs3.flags.length ∧
      RaScanMem0 F hp h0 h_out h_out { vs3 with flags := flM } R mM)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ 0#32 m3
      ⟨vs3.flags, Nat.zero_le _, rfl, ra_fl_self vs3 ▸ hm3⟩) ?_
  rintro _ oi mM ⟨flM, _, hflM, hmM⟩ hJ; dsimp only [Blocks.get]
  refine ra_jnz_ult (fun hoi_lt => ?_) (fun _ => head_wp_jump rfl rfl (hJm flM mM hflM hmM))
  have hoi1 := ra_add1_32 hoi_lt
  refine wp_join_state1 (α := BitVec 32) id (fun _ m_ol => mM = m_ol)
    (fun _ ol _ hmeq => ?_) (fun _ hJol => ?_)
  · rcases hmeq with rfl; dsimp only [Blocks.get]
    refine head_wp_lshr_imm (c := 1) rfl (by decide) <| wp_join0
      (fun mJ => ∃ flJ, flJ.length = vs3.flags.length ∧
        RaScanMem0 F hp h0 h_out h_out { vs3 with flags := flJ } R mJ)
      (fun _ mJ ⟨flJ, hflJ, hmJ⟩ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJ (oi + 1#32) mJ (hoi1 ▸ ra_sub_succ hoi_lt)
          ⟨flJ, hoi1 ▸ Nat.succ_le_of_lt hoi_lt, hflJ, hmJ⟩) (fun _ hJfl => ?_)
    refine head_wp_zext rfl (by decide) <| ra_jnz_ult (fun hov_z => ?_)
      (fun _ => head_wp_jump rfl rfl (hJfl mM ⟨flM, hflM, hmM⟩))
    have hov_mv : (ol >>> (1 : Nat)).toNat < h0.max_vars.toNat :=
      Nat.lt_of_lt_of_le ((bv32_setWidth64_toNat _).symm ▸ hov_z) hcv_le
    have hol_va : ol.toNat < vs3.values.length :=
      hval3.symm ▸ ra_lt_2m (bv32_shr1_toNat ol ▸ hov_mv)
    have hov_fl : (ol >>> (1 : Nat)).toNat < flM.length := hflM.symm ▸ hfl3.symm ▸ hov_mv
    have hov_lv : (ol >>> (1 : Nat)).toNat < vs3.level.length := hlvl3.symm ▸ hov_mv
    have hmM_va := ra0_va hmM; have hmM_lv := ra0_lvl hfr0 hmM
    refine wp_join0 (fun m_b => mM = m_b) (fun _ _ hmeq => ?_) (fun _ hJb => ?_)
    · rcases hmeq with rfl; dsimp only [Blocks.get]
      exact ra0_upd_fl hmM (fun h hk => head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
        head_wp_add rfl rfl <| ra_ld32_u32 hov_fl ⟨_, h⟩ <| head_wp_or rfl rfl <|
        wp_store_array (t := i32) (by decide) (ra_addr4 (bv32_setWidth64_toNat _)) hov_fl h hk)
        fun m' hm' => head_wp_jump rfl rfl <| hJfl m' ⟨_, List.length_set.trans hflM, hm'⟩
    · exact ra_ld8 hol_va hmM_va <| ra_i8_cmp0
        (fun _ => head_wp_jump rfl rfl (hJb mM rfl))
        (fun _ => ra_ld32_u32 hov_lv hmM_lv <| ra_jnz_ne
          (fun _ => head_wp_jump rfl rfl (hJb mM rfl))
          (fun _ => head_wp_jump rfl rfl (hJfl mM ⟨flM, hflM, hmM⟩)))
  · have hmM_sb := ra0_sb hmM; have hmM_ar := ra0_ar hmM
    exact head_wp_jnz rfl
      (fun hs => ra_ld32_u32 (Nat.lt_of_lt_of_le hoi_lt (hsaved hs)) hmM_sb <|
        head_wp_jump rfl rfl (hJol _ mM rfl))
      (fun _ => ra_ld32_off3 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoi_lt (p.toNat + 3)) hp_blk)
        har64 hmM_ar <| head_wp_jump rfl rfl (hJol _ mM rfl))

private theorem ra_garb_body {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p un ucap : BitVec 64} {hdr sz nsz : BitVec 32} {saved taut : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3_0 : ArrVals} {R : Mem 64 → Prop} {m3_0 : Mem 64}
    {Js_done : Cont [i64]}
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hucap : ucap.toNat = 2 * h_out.max_vars.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hsaved : saved = true → sz.toNat ≤ h_out.scratch_cap.toNat)
    (hbrk : RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat)
    (hclr_0 : RaClear3Pure h_out vs_out vs2 vs3_0 p.toNat nsz.toNat nsz.toNat)
    (hm3_0 : RaScanMem0 F hp h0 h_out h_out vs3_0 R m3_0)
    (hQ : RaQPost F F0 F_cur hp h0 vs0 R Q)
    (hDone : ∀ un' : BitVec 64, ∀ h5 vs5 m5,
      RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → Js_done (un', ()) m5) :
    wp Γ Q X (raGarbBodySub hp h0.arena h0.values h0.flags h0.level h0.cur_vars
      h0.scratch_buf h0.work_stk1 ucap h0.tarjan_mark un p hdr sz saved taut nsz (Js_done, ()))
      m3_0 := by
  have harl3_0 : vs3_0.arena.length = h_out.arena_cap.toNat := hclr_0.len .arena (by decide)
  have hwf0 := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hp_blk_o : p.toNat + 3 + sz.toNat ≤ h_out.arena_cap.toNat :=
    hsz_eq.symm ▸ Nat.le_trans hwf0.2.2.1 (Nat.le_trans hwf0.2.2.2.1 ho.hb.dense.arena_len_le)
  have hsb_len : vs3_0.scratch_buf.length = h_out.scratch_cap.toNat :=
    hclr_0.len .scratch_buf (by decide)
  dsimp only [raGarbBodySub]
  refine wp_join0
    (fun m3 => ∃ fl', fl'.length = vs3_0.flags.length ∧
      RaScanMem0 F hp h0 h_out h_out { vs3_0 with flags := fl' } R m3)
    (fun _ m3 ⟨fl', hfl'_len, hm3⟩ => ?_)
    (fun _ hJm => ra_mark_orig_wp ho.fr ho.hb hclr_0.len (harl3_0.symm ▸ hp_blk_o)
      (fun hs => hsb_len.symm ▸ hsaved hs) hm3_0
      (fun fl' m' hfl' hm' => hJm m' ⟨fl', hfl', hm'⟩))
  let vs3 : ArrVals := { vs3_0 with flags := fl' }
  have hclr := ra_clear3_set_flags hclr_0 hfl'_len; clear hm3_0 hclr_0
  have hsz3 : 3 ≤ sz.toNat := hsz_eq ▸ hwf0.2.1
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hclr.len .arena (by decide)
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have htmkl3 : vs3.tarjan_mark.length = 2 * h_out.max_vars.toNat :=
    hclr.len .tarjan_mark (by decide)
  have hws1l3 : vs3.work_stk1.length = 2 * h_out.max_vars.toNat := hclr.len .work_stk1 (by decide)
  obtain ⟨hlm3_zero, har3_lt, _, har3_out, _, hcov3⟩ := ra_clear3_done hbrk hclr (Nat.lt_irrefl _)
  let ag4 : BitVec 64 := h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz
  let h_ag : FullHdr := h_out.set_arena_garbage ag4
  let vs4 : ArrVals := { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 0x00080000#32) }
  have hp_lt3 : p.toNat < vs3.arena.length :=
    Nat.add_zero p.toNat ▸ ra_blk_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right _ _))
      (harl3.symm ▸ hp_blk_o)
  refine ra0_upd_ar hm3 (fun h hk => ra_st32_64_or rfl hp_lt3 h hk) fun m_ar hm_ar => ?_
  refine ra_ld_hdr (by decide) (FullHdr.slice_arena_garbage h_out) (ra0_hdr hm_ar) <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
  refine ra0_upd_hdr hm_ar
    (fun h hk => ra_st_hdr (by decide) (FullHdr.slice_arena_garbage h_out)
      (FullHdr.set_arena_garbage_toBytes h_out ag4) h hk) fun m_ag hm_ag => ?_
  refine wp_join0
    (fun m4 => ∃ nr4 ni4,
      let h4 := (h_ag.set_num_redundant nr4).set_num_irred ni4
      RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un.toNat ∧
      RaScanMem0 F hp h0 h_out h4 vs4 R m4)
    (fun _ m4 ⟨nr4, ni4, hd4, hm4⟩ => ?_)
    (fun _ hJcnt => head_wp_and rfl rfl <| ra_jnz_ne
      (fun _ => wp_join0 (fun mr => ∃ nr4, RaScanMem0 F hp h0 h_out (h_ag.set_num_redundant nr4)
          vs4 R mr)
        (fun _ mr ⟨nr4, hmr⟩ => head_wp_jump rfl rfl <| hJcnt mr ⟨nr4, h_out.num_irred,
          (ra_garb_step (nr4 := nr4) (ni4 := h_out.num_irred) ho hp_ref hsz_eq hhdr_eq hclr
            hlm3_zero har3_out).2.2, (ra_ni_self (h_ag.set_num_redundant nr4)).symm ▸ hmr⟩)
        (fun _ hJ => ra_dec_hdr (by decide) (FullHdr.slice_num_redundant h_ag)
          (FullHdr.set_num_redundant_toBytes h_ag _) hm_ag
          (fun mr hmr => hJ mr ⟨h_ag.num_redundant - 1#64, hmr⟩)
          (hJ m_ag ⟨h_ag.num_redundant, (ra_nr_self h_ag).symm ▸ hm_ag⟩)))
      (fun _ => wp_join0 (fun mi => ∃ ni4, RaScanMem0 F hp h0 h_out (h_ag.set_num_irred ni4)
          vs4 R mi)
        (fun _ mi ⟨ni4, hmi⟩ => head_wp_jump rfl rfl <| hJcnt mi ⟨h_out.num_redundant, ni4,
          (ra_garb_step (nr4 := h_out.num_redundant) (ni4 := ni4) ho hp_ref hsz_eq hhdr_eq hclr
            hlm3_zero har3_out).2.2,
          (by rw [show h_out.num_redundant = h_ag.num_redundant from rfl, ra_nr_self] :
            (h_ag.set_num_redundant h_out.num_redundant).set_num_irred ni4 =
              h_ag.set_num_irred ni4).symm ▸ hmi⟩)
        (fun _ hJ => ra_dec_hdr (by decide) (FullHdr.slice_num_irred h_ag)
          (FullHdr.set_num_irred_toBytes h_ag _) hm_ag
          (fun mi hmi => hJ mi ⟨h_ag.num_irred - 1#64, hmi⟩)
          (hJ m_ag ⟨h_ag.num_irred, (ra_ni_self h_ag).symm ▸ hm_ag⟩))))
  let h4 := (h_ag.set_num_redundant nr4).set_num_irred ni4
  have hheq4 : RaHdrEq h_out h4 :=
    raHdrEq_set_num_irred (raHdrEq_set_num_redundant (raHdrEq_set_ag (raHdrEq_refl h_out) ag4) nr4)
      ni4
  refine wp_join0 (fun m_z => m4 = m_z) (fun _ _ hmeq => ?_) (fun _ hJz => ?_)
  · rcases hmeq with rfl
    refine wp_join_state1 (α := BitVec 64) id (fun un' mu => ∃ vs5,
      RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs5 un'.toNat ∧
      (taut = false ∧ nsz.toNat = 2 → un' = un ∧ vs5 = vs4 ∧ mu = m4) ∧
      RaScanMem0 F hp h0 h_out h4 vs5 R mu)
      (fun _ un' mu ⟨vs5, hd5, h5_eq4, hmu⟩ => ?_) (fun _ hJu => ?_)
    · refine wp_join0 (fun mb => ∃ h6 vs6,
        RaDonePure F0 F_cur h0 h_out h6 vs0 vs_out vs6 un'.toNat ∧
        (SubstMem hp h6 substClausesArrs vs6 ⋆ F hp h6 ⋆ R) mb)
        (fun _ mb ⟨h6, vs6, hd6, hmb⟩ => head_wp_jump rfl rfl (hDone un' h6 vs6 mb hd6 hmb))
        (fun _ hJb => ?_)
      refine head_wp_jnz rfl
        (fun _ => head_wp_jump rfl rfl <| hJb mu ⟨h4, vs5, hd5, ra_close_mem0 hF ho.fr hheq4 hmu⟩)
        (fun ht => ?_)
      refine ra_jnz_eq (fun hnsz_eq => ?_) (fun _ =>
        head_wp_jump rfl rfl <| hJb mu ⟨h4, vs5, hd5, ra_close_mem0 hF ho.fr hheq4 hmu⟩)
      have hnsz2 : nsz.toNat = 2 := congrArg BitVec.toNat hnsz_eq
      obtain ⟨rfl, rfl, rfl⟩ := h5_eq4 ⟨ht, hnsz2⟩
      obtain ⟨hp3_lt4, hp4_lt4, hent_bin⟩ := ra_addbin_prep ho hp_ref hng hsz_eq harl3 (vs5 := vs4)
        rfl rfl (hnsz2 ▸ hcov3 ht)
      have hp3_n : (p + 3#64).toNat = p.toNat + 3 := bv64_add3_toNat (Nat.lt_trans
        (ra_blk_lt (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz3) 3) hp_blk_o)
        (Nat.lt_trans ho.hb.dense.arena_cap_lt (by decide)))
      have hp4_n : (p + 4#64).toNat = p.toNat + 4 := bv64_add4_toNat (Nat.lt_trans
        (ra_blk_lt (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 3) hsz3) 3) hp_blk_o)
        (Nat.lt_trans ho.hb.dense.arena_cap_lt (by decide)))
      refine head_wp_add rfl rfl <| ra_ld32_64 hp3_n hp3_lt4 (ra0_ar hm4) <|
        head_wp_add rfl rfl <| ra_ld32_64 hp4_n hp4_lt4 (ra0_ar hm4) ?_
      have hmw4 := hd4.inv.core.witness.watches
      have hlay4 : WatchStackLayout h4.cur_vars.toNat h4.wlen.toNat
          vs4.watch_vec vs4.watch_stk := by
        unfold ModeWatchesInv at hmw4; rw [ite_eq_left hd4.inv.core.dense_zero] at hmw4
        exact hmw4.layout
      refine ra_wp_call hAddBin rfl ⟨F_cur, h4, vs4, R, hd4.hb, hd4.len,
        ⟨F_cur, h4.arena_len.toNat, vs4.arena, hmw4⟩, hlay4,
        fun _ _ => (ra_getD hp3_lt4).symm ▸ (ra_getD hp4_lt4).symm ▸ hent_bin,
        ra_close_mem0 hF ho.fr hheq4 hm4, ?_⟩
      intro br h6 vs6 m6 hfr6 hb6 hlen6 hpost6 hhdr6 hpres6 hm6
      have hd6 := ra_after_binRaw hd4 hfr6 hb6 hlen6 hpost6 hhdr6 hpres6
      refine ra_jnz_eq (fun hbr20 => False.elim <| by
        dsimp only [Arg.val] at hbr20
        rcases hpost6.ret with rfl | rfl | rfl <;> exact absurd hbr20 (by decide)) (fun _ => ?_)
      refine wp_join0 (fun mo => (SubstMem hp h6 substClausesArrs vs6 ⋆ F hp h6 ⋆ R) mo)
        (fun _ mo hmo => ra_st_hdr_sub hF (by decide) (FullHdr.slice_oom h6)
            (FullHdr.set_oom_toBytes h6 1#64) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hmo
            fun mo' hmo' => head_wp_ret rfl (by
              obtain ⟨hfr_o, hb_o, hlen_o, hinv_o⟩ := ra_set_oom_inv hd6.hb hd6.len hd6.inv 1#64
              have hnol_o := raNoLargePres_trans hd6.nol
                (raNoLargePres_congr_wv_ws (raNoLargePres_refl h6 vs6) rfl rfl rfl)
              exact hQ true (h6.set_oom 1#64) vs6 mo' (DenseHdrFrame.trans hd6.fr hfr_o) hb_o hlen_o
                hinv_o (denseWatchLargeOk_set_oom_congr hd6.wat rfl rfl rfl rfl rfl) hnol_o
                hd6.fuel_eq hd6.alen_eq hd6.fred_eq (hd6.refs_eq.trans ho.refs_eq) hd6.repr_eq
                (fun h => Bool.noConfusion h) (hd6.gu_eq.trans ho.gu_eq) hmo'))
        (fun _ hJo => ra_jnz_eq (fun _ => head_wp_jump rfl rfl (hJo m6 hm6)) fun _ =>
          ra_ld_hdr (by decide) (FullHdr.slice_oom h6) ⟨_, sep_ar (sep_ar hm6)⟩ <|
            ra_jnz_ne (fun _ => head_wp_jump rfl rfl (hJo m6 hm6))
              (fun _ => head_wp_jump rfl rfl (hJb m6 ⟨h6, vs6, hd6, hm6⟩)))
    · refine head_wp_jnz rfl (fun ht =>
        head_wp_jump rfl rfl (hJu un m4 ⟨vs4, hd4,
          fun h => Bool.noConfusion (h.1.symm.trans ht), hm4⟩)) (fun ht => ?_)
      refine ra_jnz_eq (fun hnsz_eq => ?_) (fun _ =>
        head_wp_jump rfl rfl (hJu un m4 ⟨vs4, hd4, fun _ => ⟨rfl, rfl, rfl⟩, hm4⟩))
      have hnsz1 : nsz.toNat = 1 := congrArg BitVec.toNat hnsz_eq
      obtain ⟨hp3_lt4, hlit_lt4, hent_u⟩ := ra_unit_entails ho hd4 hp_ref hng hsz_eq harl3 rfl
        har3_lt (fun j hj => hnsz1 ▸ hcov3 ht j hj)
      have hp3_n : (p + 3#64).toNat = p.toNat + 3 := bv64_add3_toNat (Nat.lt_trans
        (ra_blk_lt (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz3) 3) hp_blk_o)
        (Nat.lt_trans ho.hb.dense.arena_cap_lt (by decide)))
      refine head_wp_add rfl rfl <| ra_ld32_64 hp3_n hp3_lt4 (ra0_ar hm4) ?_
      let ul := vs4.arena[p.toNat + 3]'hp3_lt4
      refine wp_join_state1 (α := BitVec 32) id (fun _ m_b => m4 = m_b)
        (fun _ bit _ hmeq => ?_) (fun _ hJbit => head_wp_and rfl rfl <| ra_jnz_ne
          (fun _ => head_wp_jump rfl rfl (hJbit 2#32 m4 rfl))
          (fun _ => head_wp_jump rfl rfl (hJbit 1#32 m4 rfl)))
      rcases hmeq with rfl; dsimp only [Blocks.get]
      refine wp_join_state1 (α := BitVec 64) id (fun un' m_u => ∃ vs5,
        RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs5 un'.toNat ∧
        RaScanMem0 F hp h0 h_out h4 vs5 R m_u)
        (fun _ un' m_u ⟨vs5, hd5, hm_u⟩ => head_wp_jump rfl rfl <| hJu un' m_u
            ⟨vs5, hd5, fun h => absurd (hnsz1.symm.trans h.2) (by decide), hm_u⟩) (fun _ hJpu => ?_)
      refine head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_zext rfl (by decide) <|
        ra_ld_hdr (by decide) (FullHdr.slice_max_vars h4) (ra0_hdr hm4) <|
        ra_jnz_ult (fun hv_z => ?_) (fun _ => head_wp_jump rfl rfl (hJpu un m4 ⟨vs4, hd4, hm4⟩))
      have hv_tmk : (ul >>> (1 : Nat)).toNat < vs4.tarjan_mark.length :=
        (htmkl3 : vs4.tarjan_mark.length = 2 * h_out.max_vars.toNat).symm ▸
          Nat.lt_of_lt_of_le ((bv32_setWidth64_toNat _).symm ▸ hv_z)
            (Nat.le_mul_of_pos_left _ (by decide))
      refine head_wp_lshr_imm (c := 1) rfl (by decide) <| ra_ld32_u32 hv_tmk (ra0_tmk hm4) <|
        head_wp_and rfl rfl <| ra_jnz_eq (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJpu un m4 ⟨vs4, hd4, hm4⟩))
      refine ra_jnz_ult (fun hun_lt => ?_)
        (fun _ => head_wp_jump rfl rfl (hJpu un m4 ⟨vs4, hd4, hm4⟩))
      have hun_mv : un.toNat < 2 * h4.max_vars.toNat := hucap ▸ hun_lt
      have hun_ws1 : un.toNat < vs4.work_stk1.length := hws1l3.symm ▸ hun_mv
      have hun1 := ra_add1_64 hun_lt
      let tmk_u := vs4.tarjan_mark.set (ul >>> (1 : Nat)).toNat
        ((vs4.tarjan_mark[(ul >>> (1 : Nat)).toNat]'hv_tmk) ||| bit)
      let vs5_u : ArrVals :=
        { vs4 with tarjan_mark := tmk_u,
                   work_stk1 := vs4.work_stk1.set un.toNat (vs4.arena[p.toNat + 3]?.getD 0#32) }
      refine head_wp_lshr_imm (c := 1) rfl (by decide) <| ra0_upd_tmk hm4
        (fun h hk => head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
          head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
          ra_ld32_u32 hv_tmk ⟨_, h⟩ <| head_wp_or rfl rfl <|
          wp_store_array (t := i32) (by decide) (ra_addr4 (bv32_setWidth64_toNat _)) hv_tmk h hk)
        fun _ hm_t => ra0_upd_ws1 hm_t (fun h hk => ra_st32_64 rfl hun_ws1 h hk)
        fun m_u hm_u => head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJpu (un + 1#64) m_u
          ⟨vs5_u, hun1.symm ▸ ra_push_unit_step hd4 hun_mv hlit_lt4 hent_u tmk_u
             (List.length_set.trans htmkl3),
           by dsimp only [vs5_u]; rw [← ra_getD hp3_lt4]; exact hm_u⟩
  · refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJz m4 rfl)) (fun ht => ?_)
    refine ra_jnz_eq (fun hnsz_eq => ?_) (fun _ => head_wp_jump rfl rfl (hJz m4 rfl))
    have hnsz0 : nsz.toNat = 0 := congrArg BitVec.toNat hnsz_eq
    have ⟨hcur_unsat, hf0_unsat⟩ := ra_nsz0_unsat ho.inv.core.witness hp_ref hng
      (harl_o.symm ▸ hp_blk_o) hsz_eq
      (fun j hj => Or.inl ((hcov3 ht j hj).elim id fun ⟨m, hm, _⟩ => False.elim
        (Nat.not_lt_zero m (hnsz0 ▸ hm))))
    refine wp_while_state1 (α := BitVec 64) id (fun zk => un.toNat - zk.toNat)
      (fun zk mz => ∃ tmk', tmk'.length = 2 * h4.max_vars.toNat ∧ zk.toNat ≤ un.toNat ∧
        RaScanMem0 F hp h0 h_out h4 { vs4 with tarjan_mark := tmk' } R mz)
      (fun _ hJzk => head_wp_jump rfl rfl <| hJzk 0#64 m4
        ⟨vs4.tarjan_mark, htmkl3, Nat.zero_le _, ra_tmk_self vs4 ▸ hm4⟩) ?_
    rintro _ zk mz ⟨tmk', htmk'_len, _, hmz⟩ hJzk; dsimp only [Blocks.get]
    refine ra_jnz_ult (fun hzk_lt => ?_) (fun _ => ?_)
    · dsimp only [Arg.val, id] at hzk_lt
      obtain ⟨hzk_ws1, hshr_tmk, _⟩ := ra_nsz0_tmk_step hd4.hb hd4.len hd4.ustk_ok hd4.un_le hzk_lt
        htmk'_len
      have hzk1 := ra_add1_64 hzk_lt
      have htmk_lt : (vs4.work_stk1[zk.toNat]'hzk_ws1 >>> (1 : Nat)).toNat < tmk'.length := by
        rw [bv32_shr1_toNat, ra_getD hzk_ws1]; exact hshr_tmk
      have hmz_ws := ra0_ws1 hmz
      refine ra_ld32_64 rfl hzk_ws1 hmz_ws <| head_wp_lshr_imm (c := 1) rfl (by decide) ?_
      exact ra0_upd_tmk hmz (fun h hk => ra_st32_u32 htmk_lt h hk) fun mz' hmz' =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJzk (zk + 1#64) mz' (hzk1 ▸ ra_sub_succ hzk_lt)
            ⟨_, List.length_set.trans htmk'_len, hzk1 ▸ Nat.succ_le_of_lt hzk_lt, hmz'⟩
    · exact ra_st_hdr_sub hF (by decide) (FullHdr.slice_inconsistent h4)
        (FullHdr.set_inconsistent_toBytes h4 1#64) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (ra_close_mem0 hF ho.fr hheq4 hmz) fun m_ret hm_ret =>
        head_wp_ret rfl (by
          obtain ⟨_, hfr0_inc, hb_inc, hlen_t, hinv_t, hwat_t, hnol_t, hfl_inc, hal_inc, hfrd_inc,
            hrefs_t⟩ := ra_nsz0_fail_done ho hd4 tmk' htmk'_len hcur_unsat
          exact hQ false (h4.set_inconsistent 1#64) { vs4 with tarjan_mark := tmk' } m_ret hfr0_inc
            hb_inc hlen_t hinv_t hwat_t hnol_t hfl_inc hal_inc hfrd_inc hrefs_t hd4.repr_eq
            (fun _ => hf0_unsat) (hd4.gu_eq.trans ho.gu_eq) hm_ret)

/-! ## 3. Full Clause-Rewrite Body (`ra_rewrite_clause`) -/

/-- Soundness proof for `raRewriteAst`. -/
public theorem ra_rewrite_clause {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p un ucap np : BitVec 64} {hdr sz : BitVec 32} {saved : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {R : Mem 64 → Prop} {ml : Mem 64}
    {J : Cont [i64, i64]}
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hucap : ucap.toNat = 2 * h_out.max_vars.toNat)
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hp2_get : vs_out.arena[p.toNat + 2]? = some sz)
    (hsaved : saved = true → sz.toNat ≤ h_out.scratch_cap.toNat)
    (hml_open : RaScanMem0 F hp h0 h_out h_out vs_out R ml)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
      RaNoLargePres h0 h' vs0 vs' →
      h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      vs'.repr = vs0.repr →
      (ok = false → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hNext : ∀ un' : BitVec 64, ∀ h5 vs5 m5,
      RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → J (un', np, ()) m5) :
    wp Γ Q X (raRewriteAst J hp h0.arena h0.repr h0.lit_mark h0.values
      h0.flags h0.level h0.scratch_buf h0.cur_vars
      h0.work_stk1 h0.tarjan_mark p un ucap hdr sz np saved) ml := by
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hp_blk : p.toNat + 3 + sz.toNat ≤ h_out.arena_cap.toNat :=
    hsz_eq.symm ▸ Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 ho.hb.dense.arena_len_le)
  have hcap64 : h_out.arena_cap.toNat < 2 ^ 64 := Nat.lt_trans ho.hb.dense.arena_cap_lt (by decide)
  have hblk64 : p.toNat + 3 + sz.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hp_blk hcap64
  have hrepr_o : ReprEquiv F_cur h_out.cur_vars.toNat vs_out.repr :=
    ho.fr.cur_vars.symm ▸ ho.repr_eq.symm ▸ hrepr0
  dsimp only [raRewriteAst, raRewriteSub]
  refine wp_join_state (ts := [i32, .bool, i32]) (α := BitVec 32 × Bool × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2, ()))
    (fun s m2 => ∃ vs2, RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat s.2.1 s.2.2.toNat ∧
      RaScanMem0 F hp h0 h_out h_out vs2 R m2)
    (fun _ s m2 ⟨vs2, hbrk, hm2⟩ => ?_) (fun _ hJbrk => ?_)
  · -- Loop 3 (`lit_mark` clear) + post-clear (garbage vs in-place shrink)
    rcases s with ⟨_, taut, nsz⟩; dsimp only [Blocks.get]
    refine wp_while_state1 (α := BitVec 32) id (fun k3 => nsz.toNat - k3.toNat)
      (fun k3 m3 => ∃ vs3, RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat k3.toNat ∧
        RaScanMem0 F hp h0 h_out h_out vs3 R m3)
      (fun _ hJc => head_wp_jump rfl rfl <| hJc 0#32 m2 ⟨vs2, ra_clear3_init hbrk, hm2⟩) ?_
    rintro _ k3 m3 ⟨vs3, hc3, hm3⟩ hJc; dsimp only [Blocks.get]
    refine ra_jnz_ult (fun hk3_lt => ?_) (fun hk3_ge => ?_)
    · obtain ⟨hp3k_lt, hl_lt_lm, hc3'⟩ := ra_clear3_step ho.hb hbrk hc3 hk3_lt hp_blk
      have hk3_1 := ra_add1_32 hk3_lt
      have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
      have hl3_eq : vs3.arena[p.toNat + 3 + k3.toNat]'hp3k_lt =
          vs3.arena[p.toNat + 3 + k3.toNat]?.getD 0#32 := ra_getD hp3k_lt
      have hl3_lm : (vs3.arena[p.toNat + 3 + k3.toNat]'hp3k_lt).toNat < vs3.lit_mark.length :=
        hl3_eq.symm ▸ hl_lt_lm
      refine ra_ld32_off3 hp3k_lt (harl3.symm ▸ hcap64) (ra0_ar hm3) ?_
      exact ra0_upd_lm hm3 (fun h hk => ra_st8 hl3_lm h hk) fun m3' hm3' =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJc (k3 + 1#32) m3' (hk3_1 ▸ ra_sub_succ hk3_lt)
            ⟨_, hk3_1.symm ▸ hc3', by rw [← hl3_eq]; exact hm3'⟩
    · have hc3' : RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat nsz.toNat :=
        Nat.le_antisymm hc3.k3_le hk3_ge ▸ hc3
      have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3'.len .arena (by decide)
      have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
      have hp_blk3 : p.toNat + 3 + sz.toNat ≤ vs3.arena.length := harl3.symm ▸ hp_blk
      obtain ⟨hlm3_zero, har3_lt, har3_pw, har3_out, har3_pad, hcov3⟩ :=
        ra_clear3_done hbrk hc3' (Nat.lt_irrefl _)
      refine wp_join_state1 (α := BitVec 64) id (fun un' md => ∃ h5 vs5,
        RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat ∧
        (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) md)
        (fun _ un' md ⟨h5, vs5, hd5, hmd⟩ => head_wp_jump rfl rfl (hNext un' h5 vs5 md hd5 hmd))
        (fun _ hJdone => ?_)
      refine wp_join0 (fun m_g => m3 = m_g)
        (fun _ _ hmeq => by
          rcases hmeq with rfl; dsimp only [Blocks.get]
          exact ra_garb_body hF hAddBin ho hucap hp_ref hng hhdr_eq hsz_eq hsaved hbrk hc3' hm3 hQ
            fun un' h5 vs5 m5 hd5 hm5 => hJdone un' m5 ⟨h5, vs5, hd5, hm5⟩)
        (fun _ hJg => ?_)
      refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJg m3 rfl)) (fun ht => ?_)
      refine ra_jnz_ule (fun _ => head_wp_jump rfl rfl (hJg m3 rfl)) (fun hnsz3 => ?_)
      have hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
          ((List.range nsz.toNat).map fun j => (vs3.arena[p.toNat + 3 + j]?.getD 0#32).toNat)) :=
        ra_cov_entails_slice (harl_o.symm ▸ hp_blk) (ho.inv.core.witness.arena.entails p.toNat
          hp_ref hng) hsz_eq fun j hj => hc3'.ar_eq.symm ▸ hcov3 ht j hj
      refine wp_join0 (fun ms => ∃ vs4, RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs4 un.toNat ∧
        (SubstMem hp h_out substClausesArrs vs4 ⋆ F hp h_out ⋆ R) ms)
        (fun _ ms ⟨vs4, hd4, hms⟩ => head_wp_jump rfl rfl (hJdone un ms ⟨h_out, vs4, hd4, hms⟩))
        (fun _ hJsh => ?_)
      refine ra_jnz_ult (fun hnsz_lt => ?_) (fun hnsz_ge => ?_)
      · have hp2_lt : p.toNat + 2 < vs3.arena.length :=
          ra_blk_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_right _ _)) hp_blk3
        have hp1_lt : p.toNat + 1 < (vs3.arena.set (p.toNat + 2) nsz).length :=
          List.length_set.symm ▸ ra_blk_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3)
            (Nat.le_add_right _ _)) hp_blk3
        have hp2_n : (p + 2#64).toNat = p.toNat + 2 := bv64_add2_toNat (Nat.lt_trans
          (ra_blk_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_right _ _)) hp_blk) hcap64)
        have hp1_n : (p + 1#64).toNat = p.toNat + 1 := bv64_add1_toNat (Nat.lt_trans
          (ra_blk_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_right _ _)) hp_blk) hcap64)
        refine head_wp_add rfl rfl <| ra0_upd_ar hm3 (fun h hk => ra_st32_64 hp2_n hp2_lt h hk)
          fun _ hm4_1 => head_wp_add rfl rfl <| ra0_upd_ar hm4_1
          (fun h hk => ra_st32_64 hp1_n hp1_lt h hk) fun m4a hm4a => ?_
        let ar4a := (vs3.arena.set (p.toNat + 2) nsz).set (p.toNat + 1) 2#32
        refine wp_join0 (fun ms => ∃ vs4,
          RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs4 un.toNat ∧
          (SubstMem hp h_out substClausesArrs vs4 ⋆ F hp h_out ⋆ R) ms)
          (fun _ ms ⟨vs4, hd4, hms⟩ => head_wp_jump rfl rfl (hJsh ms ⟨vs4, hd4, hms⟩))
          (fun _ hJsk => ?_)
        refine head_wp_and rfl rfl <| ra_jnz_eq (fun hshrk_z => ?_) (fun hshrk_ne => ?_)
        · have harl4a : ar4a.length = vs3.arena.length := by
            dsimp only [ar4a]; rw [List.length_set, List.length_set]
          have hp0_lt : p.toNat < ar4a.length := harl4a.symm ▸ Nat.add_zero p.toNat ▸
            ra_blk_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right _ _)) hp_blk3
          have hlast_lt : p.toNat + 3 + sz.toNat - 1 <
              (ar4a.set p.toNat (hdr ||| 0x00800000#32)).length :=
            List.length_set.symm ▸ harl4a.symm ▸ ra_blk_last hp_blk3
          refine ra0_upd_ar hm4a (fun h hk => ra_st32_64_or rfl hp0_lt h hk) fun _ hm4_3 =>
            head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
            head_wp_sub rfl rfl <| ra0_upd_ar hm4_3
            (fun h hk => ra_st32_64 (ra_p3sz_sub1 hblk64) hlast_lt h hk) fun m4b hm4b =>
            head_wp_jump rfl rfl <| hJsk m4b ⟨_, ra_shrink_lt_shrk0_step ho hp_ref hng hsz_eq
              hhdr_eq hnsz3 hnsz_lt hshrk_z hc3' hlm3_zero har3_pad har3_out har3_lt har3_pw hent_n,
              ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) hm4b⟩
        · exact head_wp_jump rfl rfl <| hJsk m4a ⟨_, ra_shrink_lt_shrk1_step ho hp_ref hng hsz_eq
            hhdr_eq hnsz3 hnsz_lt hshrk_ne hc3' hlm3_zero har3_pad har3_out har3_lt har3_pw hent_n,
            ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) hm4a⟩
      · have hnsz_eq : nsz.toNat = sz.toNat := Nat.le_antisymm hbrk.core.nsz_le hnsz_ge
        exact head_wp_jump rfl rfl <| hJsh m3 ⟨vs3, ra_shrink_eq_step ho hp_ref hng hsz_eq hp2_get
          hnsz3 hnsz_eq hc3' hlm3_zero har3_pad har3_out har3_lt har3_pw hent_n,
          ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) hm3⟩
  · -- Loop 2 (`while (k < sz)`)
    refine wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
      (fun s => (s.1, s.2, ())) (fun s => sz.toNat - s.1.toNat)
      (fun s m2 => ∃ vs2, RaLoop2Inv F_cur h_out vs_out vs2 p.toNat sz.toNat s.1.toNat s.2.toNat ∧
        RaScanMem0 F hp h0 h_out h_out vs2 R m2)
      (fun _ hLp => head_wp_jump rfl rfl <| hLp (0#32, 0#32) ml
        ⟨vs_out, ra_loop2_init ho hp_ref hng hsz_eq, hml_open⟩) ?_
    rintro _ ⟨k, nsz⟩ m2 ⟨vs2, hi, hm2⟩ hLp; dsimp only [Blocks.get]
    refine ra_jnz_ult (fun hk_lt => ?_) (fun hk_ge => ?_)
    · have hnsz_k := hi.nsz_k
      obtain ⟨hp3k_lt, _, hl2_rp, hrl2_lt, hrl2_eqv, hneg_lt_lm, hrl2_lt_lm, hrl2_lt_va⟩ :=
        ra_loop2_lit_prep ho.hb hrepr_o hi hk_lt hp_blk
      have hk1 := ra_add1_32 hk_lt
      have hnsz1 := ra_add1_32 (Nat.lt_of_le_of_lt hnsz_k hk_lt)
      have harl2 : vs2.arena.length = h_out.arena_cap.toNat := hi.core.len .arena (by decide)
      let l2 := vs2.arena[p.toNat + 3 + k.toNat]'hp3k_lt
      have hl2_eq : vs2.arena[p.toNat + 3 + k.toNat]?.getD 0#32 = l2 := (ra_getD hp3k_lt).symm
      have hl2_orig : vs2.arena[p.toNat + 3 + k.toNat]? = some l2 :=
        List.getElem?_eq_getElem hp3k_lt
      have hl2_rp' : l2.toNat < vs2.repr.length := hl2_eq ▸ hl2_rp
      let rl2 := vs2.repr[l2.toNat]'hl2_rp'
      have hrl2_eq : vs2.repr[l2.toNat]?.getD 0#32 = rl2 := (ra_getD hl2_rp').symm
      have hrl2_lt' : rl2.toNat < 2 * h_out.cur_vars.toNat := hrl2_eq ▸ hl2_eq ▸ hrl2_lt
      have hrl2_eqv' : LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat :=
        hrl2_eq ▸ hl2_eq ▸ hrl2_eqv
      have hneg_lm' : (rl2 ^^^ 1#32).toNat < vs2.lit_mark.length :=
        (ra_bv32_xor1_toNat rl2).symm ▸ hrl2_eq ▸ hl2_eq ▸ hneg_lt_lm
      have hrl2_lm' : rl2.toNat < vs2.lit_mark.length := hrl2_eq ▸ hl2_eq ▸ hrl2_lt_lm
      have hrl2_va' : rl2.toNat < vs2.values.length := hrl2_eq ▸ hl2_eq ▸ hrl2_lt_va
      refine ra_ld32_off3 hp3k_lt (harl2.symm ▸ hcap64) (ra0_ar hm2) <|
        ra_ld32_u32 hl2_rp' (ra0_rp hm2) <| ra_ld8 hrl2_va' (ra0_va hm2) <|
        ra_i8_cmp0 (fun _ => head_wp_jump rfl rfl <|
          hJbrk (k, true, nsz) m2 ⟨vs2, ⟨hi.core, fun h => Bool.noConfusion h⟩, hm2⟩)
        (fun hnsgt => head_wp_xor rfl rfl <| ra_ld8 hneg_lm' (ra0_lm hm2) <|
          ra_u8_cmp0 (fun _ => head_wp_jump rfl rfl <|
            hJbrk (k, true, nsz) m2 ⟨vs2, ⟨hi.core, fun h => Bool.noConfusion h⟩, hm2⟩)
          (fun hneg_z => ?_))
      have hnsgt' : ¬ BitVec.slt 0#32 (BitVec.signExtend 32 (vs2.values[rl2.toNat]?.getD 0#8)) :=
        fun h => Bool.noConfusion
          ((evalBits_sgt_eq _ _ ▸ hnsgt).symm.trans ((ra_getD hrl2_va') ▸ h))
      have hneg_z8 : vs2.lit_mark[rl2.toNat ^^^ 1]?.getD 0#8 = 0#8 := by
        rw [← ra_bv32_xor1_toNat, ← ra_getD hneg_lm']
        exact ra_bv8_setWidth32_eq_zero (bne_eq_false_iff_eq.mp (evalBits_ne_bne _ _ ▸ hneg_z))
      refine wp_join_state1 (α := BitVec 32) id (fun nsz' m2' => ∃ vs2',
        RaLoop2Inv F_cur h_out vs_out vs2' p.toNat sz.toNat (k.toNat + 1) nsz'.toNat ∧
        RaScanMem0 F hp h0 h_out h_out vs2' R m2')
        (fun _ nsz' m2' ⟨vs2', hi', hm2'⟩ => by
          dsimp only [Blocks.get]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hLp (k + 1#32, nsz') m2' (hk1 ▸ ra_sub_succ hk_lt) ⟨vs2', hk1.symm ▸ hi', hm2'⟩)
        (fun _ hJst => ?_)
      refine ra_i8_cmp0 (fun _ => ra_ld8 hrl2_lm' (ra0_lm hm2) <|
        ra_u8_cmp0 (fun hpos_z => ?_) (fun hpos_nz => ?_)) (fun hne0 => ?_)
      · have hpos_z8 : vs2.lit_mark[rl2.toNat]?.getD 0#8 = 0#8 :=
          (ra_getD hrl2_lm').symm ▸
            ra_bv8_setWidth32_eq_zero (beq_iff_eq.mp (evalBits_eq_beq _ _ ▸ hpos_z))
        have hp3n_lt : p.toNat + 3 + nsz.toNat < vs2.arena.length :=
          harl2.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hnsz_k hk_lt)
            (p.toNat + 3)) hp_blk
        refine ra0_upd_lm hm2 (fun h hk => ra_st8 hrl2_lm' h hk) fun _ hm2_1 =>
          head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          ra0_upd_ar hm2_1 (fun h hk => ra_st32_64
            (bv64_add3_zext_toNat (Nat.lt_trans hp3n_lt (harl2.symm ▸ hcap64))) hp3n_lt h hk)
          fun m2' hm2' => head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJst (nsz + 1#32) m2'
            ⟨_, hnsz1.symm ▸ ra_push_step ho.hb hk_lt hi hp_blk hl2_orig hrl2_lt' hrl2_eqv' hneg_z8
              hpos_z8, hm2'⟩
      · have hpos_nz8 : vs2.lit_mark[rl2.toNat]?.getD 0#8 ≠ 0#8 := fun h =>
          beq_eq_false_iff_ne.mp (evalBits_eq_beq _ _ ▸ hpos_nz)
            (((ra_getD hrl2_lm').trans h) ▸ rfl)
        exact head_wp_jump rfl rfl <| hJst nsz m2 ⟨vs2, ra_loop2_dup_step ho.hb hi hk_lt hrl2_lt'
          hl2_orig hrl2_eqv' hpos_nz8, hm2⟩
      · have hne0' : BitVec.signExtend 32 (vs2.values[rl2.toNat]?.getD 0#8) ≠ 0#32 :=
          (ra_getD hrl2_va').symm ▸ beq_eq_false_iff_ne.mp (evalBits_eq_beq _ _ ▸ hne0)
        exact head_wp_jump rfl rfl <| hJst nsz m2 ⟨vs2, ra_loop2_false_step ho.inv.core.witness
          ho.inv.core.cur_level_zero hi hk_lt hrl2_lt' hl2_orig hrl2_eqv' hnsgt' hne0', hm2⟩
    · have hk_eq : k.toNat = sz.toNat := Nat.le_antisymm hi.k_le hk_ge
      exact head_wp_jump rfl rfl <|
        hJbrk (k, false, nsz) m2 ⟨vs2, ⟨hi.core, fun _ j hj => hi.cov j (hk_eq ▸ hj)⟩, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanInv
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanSteps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Src.Substitute
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Inner Tarjan DFS Loop WP Proof (`Proofs.Substitute.TarjanDfsLoop`)

Modular FrameCalc WP proofs for the inner `while (dsp > 0 && h->inconsistent == 0)` DFS loop
of `kissat_determine_representatives`, factored into neighbor-edge (`tarjan_dfs_nb_wp`),
node-finish/pop (`tarjan_dfs_pop_wp`), and loop (`tarjan_dfs_loop`) theorems so each declaration
stays compact and well within default heartbeat limits (`set_option framecalc.check true`,
zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-- Expanded `10`-array heap footprint of `kissat_determine_representatives`. -/
public abbrev TarjanSccOpen (F : SubstExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h0.flags vs.flags ⋆
  array (t := i32) h0.watch_vec vs.watch_vec ⋆ array (t := i32) h0.repr vs.repr ⋆
  array (t := i32) h0.watch_stk vs.watch_stk ⋆ array (t := i32) h0.shrink_stk vs.shrink_stk ⋆
  array (t := i32) h0.wsort vs.wsort ⋆ array (t := i32) h0.work_stk1 vs.work_stk1 ⋆
  array (t := i32) h0.work_stk2 vs.work_stk2 ⋆ array (t := i32) h0.tarjan_mark vs.tarjan_mark ⋆
  array (t := i32) h0.tarjan_reach vs.tarjan_reach ⋆ F hp h0 ⋆ R

public theorem tarjanScc_mem_open {F : SubstExtraFrame} (hF : TarjanExtraFrameOk F)
    {hp : BitVec 64} {h0 h : FullHdr} (heq : TarjanHdrEq h0 h) {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h tarjanSccArrs vs ⋆ F hp h ⋆ R) m) :
    TarjanSccOpen F hp h0 h vs R m := by
  have hfr := tarjanHdrEq_denseFrame heq
  rw [← hF hp h0 h (by rw [heq]; cases h0; rfl)] at hm
  have h1 : h.flags = h0.flags := congrArg FullHdrCfg.flags hfr.cfg
  have h2 : h.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr.cfg
  have h3 : h.repr = h0.repr := congrArg FullHdrCfg.repr hfr.cfg
  have h4 : h.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr.cfg
  have h5 : h.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr.cfg
  have h6 : h.wsort = h0.wsort := congrArg FullHdrCfg.wsort hfr.cfg
  have h7 : h.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr.cfg
  have h8 : h.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr.cfg
  have h9 : h.tarjan_mark = h0.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hfr.cfg
  have h10 : h.tarjan_reach = h0.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hfr.cfg
  simp only [SubstMem, tarjanSccArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hm
  fperm [TarjanSccOpen] hm

public theorem tarjanScc_mem_close {F : SubstExtraFrame} (hF : TarjanExtraFrameOk F)
    {hp : BitVec 64} {h0 h : FullHdr} (heq : TarjanHdrEq h0 h) {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : TarjanSccOpen F hp h0 h vs R m) :
    (SubstMem hp h tarjanSccArrs vs ⋆ F hp h ⋆ R) m := by
  have hfr := tarjanHdrEq_denseFrame heq
  rw [← hF hp h0 h (by rw [heq]; cases h0; rfl)]
  have h1 : h.flags = h0.flags := congrArg FullHdrCfg.flags hfr.cfg
  have h2 : h.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr.cfg
  have h3 : h.repr = h0.repr := congrArg FullHdrCfg.repr hfr.cfg
  have h4 : h.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr.cfg
  have h5 : h.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr.cfg
  have h6 : h.wsort = h0.wsort := congrArg FullHdrCfg.wsort hfr.cfg
  have h7 : h.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr.cfg
  have h8 : h.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr.cfg
  have h9 : h.tarjan_mark = h0.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hfr.cfg
  have h10 : h.tarjan_reach = h0.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hfr.cfg
  simp only [SubstMem, tarjanSccArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  fperm [TarjanSccOpen] hm

private theorem wp_ld_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (by omega) (by omega); rw [hslice] at hsp
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1
  exact wp_load_of (loadVal_cell64 hm1) hk

private theorem wp_st_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h h' : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {v : Arg Val i64}
    {k : Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : ∀ m', (Eq (h'.At p) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := by omega
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [bytes_slice p h.toBytes off 8 hlen (by omega), sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v (.var (p + BitVec.ofNat 64 off)) k m rfl
    (FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)) (hk _ ?_)
  show (bytes p h'.toBytes ⋆ R) _
  rw [← hupd, bytes_slice_replace p h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) (by omega), sep_assoc]
  exact Mem.storeInt_sep (p + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt

private theorem wp_ld32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i32 → Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i32 (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array (t := i32) hm hi' rfl (by decide)
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk

private theorem wp_st32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i32) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm hi' rfl (by decide)
  rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩

public theorem tarjan_u64_shl1_toNat (x : BitVec 64) (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat := by grind

public theorem tarjan_u64_ushr1_toNat (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem tarjan_u32_ushr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem tarjan_list_set_self {α : Type} {xs : List α} {i : Nat} {v : α}
    (hi : i < xs.length) (hv : xs[i]'hi = v) : xs.set i v = xs := by
  subst hv; exact List.set_getElem_self hi

private structure TarjanDfsPure (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (h0 h : FullHdr) (vs0 vs : ArrVals) (root reached : Nat)
    (rch : BitVec 32) (dsp : BitVec 64) (n : Nat) : Prop where
  base : TarjanLoopBase F_cur h0 h vs0 vs
  dfs : h.inconsistent = 0#64 →
    n = TarjanDfsInv.measure h0 vs0 vs rch.toNat dsp.toNat ∧
    TarjanDfsInv F_cur ar h0 h vs0 vs root (reached + 1) rch.toNat dsp.toNat ∧
    (dsp.toNat = 0 → h.tmp_cnt.toNat = 0)

private structure TarjanNbPure (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (h0 h3 h4 : FullHdr) (vs0 vs3 vs4 : ArrVals) (root reached : Nat)
    (rch rch' : BitVec 32) (dsp : Nat) (dsp' : BitVec 64) : Prop where
  dsp_pos : 0 < dsp'.toNat
  dfs : TarjanDfsInv F_cur ar h0 h4 vs0 vs4 root (reached + 1) rch'.toNat dsp'.toNat
  meas : TarjanDfsInv.measure h0 vs0 vs4 rch'.toNat dsp'.toNat <
    TarjanDfsInv.measure h0 vs0 vs3 rch.toNat dsp

private structure TarjanPopPure (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (h0 h3 h4 : FullHdr) (vs0 vs3 vs4 : ArrVals) (root reached rch dsp : Nat) : Prop where
  base : TarjanLoopBase F_cur h0 h4 vs0 vs4
  dfs : h4.inconsistent = 0#64 →
    TarjanDfsInv F_cur ar h0 h4 vs0 vs4 root (reached + 1) rch (dsp - 1) ∧
    TarjanDfsInv.measure h0 vs0 vs4 rch (dsp - 1) <
      TarjanDfsInv.measure h0 vs0 vs3 rch dsp ∧
    (dsp - 1 = 0 → h4.tmp_cnt.toNat = 0)

private structure TarjanNbCtx (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (h0 h3 : FullHdr) (vs0 vs3 : ArrVals) (root reached : Nat)
    (rch lit pos32 ot : BitVec 32) (dsp : Nat) : Prop where
  wat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
    ar vs0.watch_vec vs0.watch_stk
  hd3 : TarjanDfsInv F_cur ar h0 h3 vs0 vs3 root (reached + 1) rch.toNat dsp
  hlit_get : lit = vs3.work_stk2[dsp - 1]?.getD 0#32
  hpos_get : pos32 = vs3.wsort[dsp - 1]?.getD 0#32
  hp1 : (pos32 + 1#32).toNat = pos32.toNat + 1
  hot_lt : ot.toNat < 2 * h0.cur_vars.toNat
  hbins_ot : ot.toNat ∈ sliceBinsFrom vs0.watch_stk
    (watchOff vs0.watch_vec (lit.toNat ^^^ 1)) (watchSize vs0.watch_vec (lit.toNat ^^^ 1))
  hskip_ok :
    (¬ activeLit h0 vs0 ot.toNat ∨
      (1 ≤ (vs3.tarjan_mark[ot.toNat]?.getD 0#32).toNat ∧
        (vs3.tarjan_reach[lit.toNat]?.getD 0#32).toNat ≤
          (vs3.tarjan_reach[ot.toNat]?.getD 0#32).toNat)) →
    let vs1 : ArrVals := { vs3 with wsort := vs3.wsort.set (dsp - 1) (pos32 + 1#32) }
    TarjanDfsInv F_cur ar h0 h3 vs0 vs1 root (reached + 1) rch.toNat dsp ∧
    TarjanDfsInv.measure h0 vs0 vs1 rch.toNat dsp <
      TarjanDfsInv.measure h0 vs0 vs3 rch.toNat dsp
  hslc_b1 :
    let nl := lit.toNat ^^^ 1
    let off := watchOff vs0.watch_vec nl
    let sz := watchSize vs0.watch_vec nl
    (pos32 + 1#32).toNat ≤ sz ∧
    WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
      nl (off + (pos32 + 1#32).toNat) (sz - (pos32 + 1#32).toNat) ∧
    ∃ sc, sliceBinsFrom vs0.watch_stk off sz =
        sc ++ sliceBinsFrom vs0.watch_stk (off + (pos32 + 1#32).toNat)
          (sz - (pos32 + 1#32).toNat) ∧
      ∀ x ∈ sc, activeLit h0 vs0 x →
        x = ot.toNat ∨
        (1 ≤ (vs3.tarjan_mark[x]?.getD 0#32).toNat ∧
          (onScc h3 vs3 x →
            (vs3.tarjan_reach[lit.toNat]?.getD 0#32).toNat ≤
              (vs3.tarjan_reach[x]?.getD 0#32).toNat))

private structure TarjanPopCtx (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (h0 h3 : FullHdr) (vs0 vs3 : ArrVals) (root reached : Nat)
    (rch lit rlit : BitVec 32) (dsp : Nat) : Prop where
  wat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
    ar vs0.watch_vec vs0.watch_stk
  hd3 : TarjanDfsInv F_cur ar h0 h3 vs0 vs3 root (reached + 1) rch.toNat dsp
  hlit_get : lit = vs3.work_stk2[dsp - 1]?.getD 0#32
  hrlit_eq : rlit = vs3.tarjan_reach[lit.toNat]?.getD 0#32
  hpos_ge : watchSize vs0.watch_vec (lit.toNat ^^^ 1) ≤ (vs3.wsort[dsp - 1]?.getD 0#32).toNat

private theorem tarjan_pop_call_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : SubstExtraFrame} {P_w : List (List Nat) → List (BitVec 32) → List (BitVec 32) → Prop}
    (hF : TarjanExtraFrameOk F)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" (tarjanPopSccSpecWith F P_w))
    {F_cur : List (List Nat)} {ar : List (BitVec 32)} {hp : BitVec 64}
    {h0 h3 : FullHdr} {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {root dsp : BitVec 64} {reached rch lit mr : BitVec 32} {failb : Bool} {k0 : Nat}
    {Jpop : Cont [.bool]} (hb0 : DenseHdrBounds h0)
    (hPw : P_w F_cur vs0.watch_vec vs0.watch_stk)
    (hd3 : TarjanDfsInv F_cur ar h0 h3 vs0 vs3 root.toNat (reached.toNat + 1) rch.toNat dsp.toNat)
    (hdsp_pos : 0 < dsp.toNat) (hrt_lt : root.toNat < 2 * h0.cur_vars.toNat)
    (hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat)
    (hlit_get : lit = vs3.work_stk2[dsp.toNat - 1]?.getD 0#32)
    (hk0_lt : k0 < h3.tmp_cnt.toNat)
    (hk0_bv : vs3.work_stk1[k0]?.getD 0#32 = vs3.work_stk2[dsp.toNat - 1]?.getD 0#32)
    (hk0_uniq : ∀ j, k0 < j → j < h3.tmp_cnt.toNat →
      vs3.work_stk1[j]?.getD 0#32 ≠ vs3.work_stk2[dsp.toNat - 1]?.getD 0#32)
    (hk0_zero : dsp.toNat = 1 → k0 = 0)
    (hk0_eqv : ∀ j, k0 ≤ j → j < h3.tmp_cnt.toNat →
      LitEquiv (cnfOfClauses F_cur) (vs3.work_stk1[j]?.getD 0#32).toNat
        (vs3.work_stk2[dsp.toNat - 1]?.getD 0#32).toNat)
    (hmr_reach : mr ≠ 0xFFFFFFFF#32 →
      (∀ j, k0 ≤ j → j < h3.tmp_cnt.toNat → BinReach (cnfOfClauses F_cur)
        (BitVec.setWidth 32 root).toNat (vs3.work_stk1[j]?.getD 0#32).toNat) ∧
      (∀ l < 2 * h0.cur_vars.toNat,
        mr.toNat ≤ (vs3.tarjan_mark[l]?.getD 0#32).toNat →
        BinReach (cnfOfClauses F_cur) (BitVec.setWidth 32 root).toNat l))
    (hm3 : TarjanSccOpen F hp h0 h3 vs3 R m3)
    (hPopJ : ∀ (b : Bool) mj,
      (∃ h4 vs4, TarjanPopPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch.toNat
          dsp.toNat ∧ TarjanSccOpen F hp h0 h4 vs4 R mj) →
      Jpop (b, ()) mj) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool]) "kissat_tarjan_pop_scc"
      (Arg.var hp, Arg.var (BitVec.setWidth 32 root), Arg.var lit, Arg.var mr, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.jump Jpop (Arg.imm true, ())) (Expr.jump Jpop (Arg.var failb, ()))) m3 := by
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.cur_vars_le
  have hfr3 := tarjanHdrEq_denseFrame hd3.hdr_eq
  have hcv3 : h3.cur_vars = h0.cur_vars := hfr3.cur_vars
  have hmv3 : h3.max_vars = h0.max_vars := tarjanHdrEq_max_vars hd3.hdr_eq
  have hk0_nat : (vs3.work_stk1[k0]?.getD 0#32).toNat = lit.toNat := by rw [hk0_bv, ← hlit_get]
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun _ m4 => ∃ h4 vs4,
      TarjanPopPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch.toNat dsp.toNat ∧
      TarjanSccOpen F hp h0 h4 vs4 R m4,
    X, hPop _ _ _ _ ?_, fun ⟨b', ⟨⟩⟩ m4 hpost => ?_, fun _ _ _ _ h => h⟩
  · refine ⟨F_cur, h3, vs3, k0, R,
      tarjanHdrEq_bounds hd3.hdr_eq hb0, hd3.len_ok,
      by rw [hd3.toBase.2.2.2.1, hd3.toBase.2.2.2.2.1]; exact hPw, hd3.inc0,
      by rw [hcv3, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hrt_lt,
      by rw [hcv3]; exact hlit_lt,
      by rw [hcv3]; have := hd3.top_le; have := hd3.reached_le; omega,
      by rw [hmv3]; exact hd3.rsz_le, hk0_lt,
      by rw [hk0_bv, ← hlit_get], fun j h1 h2 => by rw [hlit_get]; exact hk0_uniq j h1 h2,
      fun j hj => by rw [hcv3]; exact hd3.scc_lt j hj,
      fun j h1 h2 => by rw [hlit_get]; exact hk0_eqv j h1 h2,
      by rw [hcv3]; exact hd3.partial_repr, by rw [hcv3]; exact hd3.units_ok,
      by rw [hcv3]; exact hmr_reach, tarjanScc_mem_close hF hd3.hdr_eq hm3, ?_⟩
    intro b' inc' rsz' repr' trc' units' m4 _ _ hrp' htr' hun' hrsz' hpr' hus' _ hinc_u hinc_eff hm4
    let h4 := ((h3.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz rsz').set_inconsistent inc'
    let vs4 : ArrVals := { vs3 with repr := repr', tarjan_reach := trc', shrink_stk := units' }
    have heq4 : TarjanHdrEq h0 h4 :=
      tarjanHdrEq_set_inconsistent (tarjanHdrEq_set_res_sz
        (tarjanHdrEq_set_tmp_cnt hd3.hdr_eq _) _) _
    have hlen4 : ArrLensOk h4 tarjanSccArrs vs4 :=
      tarjan_arrLensOk_upd hd3.hdr_eq heq4 hd3.len_ok
        (by dsimp only [vs4]; rw [hrp']; exact (hd3.len_ok .repr (by decide)).symm) rfl
        (by dsimp only [vs4]; rw [htr']; exact (hd3.len_ok .tarjan_reach (by decide)).symm)
        rfl rfl rfl
        (by dsimp only [vs4]; rw [hun']; exact (hd3.len_ok .shrink_stk (by decide)).symm)
        rfl rfl rfl
    have hbase4 : TarjanLoopBase F_cur h0 h4 vs0 vs4 :=
      ⟨heq4, hlen4, hd3.flags_eq, hd3.wvec_eq, hd3.wstk_eq, by rw [← hmv3]; exact hrsz',
       by dsimp only [vs4]; rw [← hcv3]; exact hpr', by dsimp only [vs4]; rw [← hcv3]; exact hus',
       hinc_u⟩
    have htop4 : h4.tmp_cnt.toNat = k0 := by
      change (BitVec.ofNat 64 k0).toNat = k0
      have := hd3.top_le; have := hd3.reached_le
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hd4_fn : h4.inconsistent = 0#64 →
        TarjanDfsInv F_cur ar h0 h4 vs0 vs4 root.toNat (reached.toNat + 1) rch.toNat
          (dsp.toNat - 1) ∧
        TarjanDfsInv.measure h0 vs0 vs4 rch.toNat (dsp.toNat - 1) <
          TarjanDfsInv.measure h0 vs0 vs3 rch.toNat dsp.toNat ∧
        (dsp.toNat - 1 = 0 → h4.tmp_cnt.toNat = 0) := fun h40 => by
      obtain ⟨hset, hkeep⟩ := hinc_eff h40
      obtain ⟨hd4, hm4_lt⟩ := tarjan_pop_root_after hd3 hdsp_pos hk0_lt
        (by rw [hk0_nat, ← hlit_get]) heq4 htop4 hlen4 h40 (by rw [← hmv3]; exact hrsz')
        (by dsimp only [vs4]; rw [← hcv3]; exact hpr')
        (by dsimp only [vs4]; rw [← hcv3]; exact hus')
        rfl rfl rfl rfl rfl rfl rfl
        (fun j h1 h2 => (hset j h1 h2).2)
        (fun l hl hall => (hkeep l (by rw [hcv3]; exact hl) hall).2)
      exact ⟨hd4, hm4_lt, fun hz => by rw [htop4]; exact hk0_zero (by omega)⟩
    exact ⟨h4, vs4, ⟨hbase4, hd4_fn⟩, tarjanScc_mem_open hF heq4 hm4⟩
  · dsimp only [wp, vals, Arg.val]
    cases b'
    · exact ⟨(fun h => by cases h), fun _ => hPopJ failb m4 hpost⟩
    · exact ⟨(fun _ => hPopJ true m4 hpost), fun h => by cases h⟩

c0_subexpr! tarjanDfsLoopSub from kissat_determine_representatives_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzT,
   entry, to_jnz, jnzT, to_jnz, jnzT, to_group]
c0_subexpr! tarjanDfsNbSub from tarjanDfsLoopSub at
  [body 0, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF, to_group]
c0_subexpr! tarjanDfsPopSub from tarjanDfsLoopSub at
  [body 0, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_jnz, jnzF, to_group, body 0, to_group]

/-- AST for the binary-neighbor step inside `kissat_determine_representatives`. -/
public noncomputable abbrev tarjanDfsNbAst (hp : BitVec 64) (h0 : FullHdr)
    (Jloop : Cont [i32, i64, Ty.bool, i64]) (rch : BitVec 32) (s_ticks : BitVec 64)
    (failb : Bool) (dsp : BitVec 64) (lit ot : BitVec 32) : Expr Val Cont [i64] :=
  tarjanDfsNbSub hp (h0.cur_vars <<< 1) h0.tarjan_mark h0.tarjan_reach h0.work_stk1
    h0.work_stk2 h0.wsort h0.flags (Jloop, ()) rch failb dsp lit s_ticks ot

private theorem tarjan_dfs_nb_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : SubstExtraFrame} {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {m3a : Mem 64}
    {root dsp s_ticks : BitVec 64} {reached rch lit pos32 ot : BitVec 32} {failb : Bool}
    {Jloop : Cont [i32, i64, Ty.bool, i64]}
    (hb0 : DenseHdrBounds h0) (hnl_eq : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat)
    (hdsp_pos : 0 < dsp.toNat)
    (hctx : TarjanNbCtx F_cur ar h0 h3 vs0 vs3 root.toNat reached.toNat rch lit pos32 ot dsp.toNat)
    (hm3a : TarjanSccOpen F hp h0 h3
      { vs3 with wsort := vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32) } R m3a)
    (hJ3 : ∀ n' ys m', n' < TarjanDfsInv.measure h0 vs0 vs3 rch.toNat dsp.toNat →
      (∃ h4 vs4, TarjanDfsPure F_cur ar h0 h4 vs0 vs4 root.toNat reached.toNat
        ys.1 ys.2.2.2.1 n' ∧ TarjanSccOpen F hp h0 h4 vs4 R m') →
      Jloop ys m') :
    wp Γ Q X (tarjanDfsNbAst hp h0 Jloop rch s_ticks failb dsp lit ot) m3a := by
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx; have hcv_le := hb0.cur_vars_le
  have hmv3 : h3.max_vars = h0.max_vars := tarjanHdrEq_max_vars hctx.hd3.hdr_eq
  have hfl_l : vs3.flags.length = h0.max_vars.toNat := by
    rw [← hmv3]; exact hctx.hd3.len_ok .flags (by decide)
  have htmk_l : vs3.tarjan_mark.length = 2 * h0.max_vars.toNat := by
    rw [← hmv3]; exact hctx.hd3.len_ok .tarjan_mark (by decide)
  have htrc_l : vs3.tarjan_reach.length = 2 * h0.max_vars.toNat := by
    rw [← hmv3]; exact hctx.hd3.len_ok .tarjan_reach (by decide)
  have hscc_l : vs3.work_stk1.length = 2 * h0.max_vars.toNat := by
    rw [← hmv3]; exact hctx.hd3.len_ok .work_stk1 (by decide)
  have hdv_l : vs3.work_stk2.length = 2 * h0.max_vars.toNat := by
    rw [← hmv3]; exact hctx.hd3.len_ok .work_stk2 (by decide)
  have hdp_l : (vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32)).length = 2 * h0.max_vars.toNat := by
    rw [List.length_set, ← hmv3]; exact hctx.hd3.len_ok .wsort (by decide)
  have hot_lt := hctx.hot_lt
  have hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat := by
    have := hctx.hd3.dv_lt (i := dsp.toNat - 1) (by omega); rwa [← hctx.hlit_get] at this
  have htop_le : h3.tmp_cnt.toNat ≤ 2 * h0.cur_vars.toNat :=
    Nat.le_trans hctx.hd3.top_le hctx.hd3.reached_le
  have hdsp_le : dsp.toNat ≤ 2 * h0.cur_vars.toNat := Nat.le_trans hctx.hd3.dsp_le htop_le
  let vs3a : ArrVals := { vs3 with wsort := vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32) }
  unfold tarjanDfsNbAst
  refine wp_join_group (ts := [i32, i64])
    (fun (rch', dsp', ()) mj => ∃ h4 vs4,
      TarjanNbPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch rch' dsp.toNat dsp' ∧
      TarjanSccOpen F hp h0 h4 vs4 R mj) ?_ ?_
  · rintro _ ⟨rch', dsp', ⟨⟩⟩ mj ⟨h4, vs4, hpnb, hmj⟩
    clear hm3a hctx
    rw [Blocks.get_here]; dsimp only
    exact hJ3 _ (rch', s_ticks, failb, dsp', ()) mj hpnb.meas
      ⟨h4, vs4, ⟨hpnb.dfs.toBase, fun _ =>
        ⟨rfl, hpnb.dfs, fun h => absurd h (Nat.ne_of_gt hpnb.dsp_pos)⟩⟩, hmj⟩
  intro Js hJs
  dsimp only [TarjanSccOpen] at hm3a
  c0_hfast_nogrp_nobound
  · refine wp_ld32 (idx := ot.toNat / 2) (by fperm hm3a)
      (by rw [bv32_setWidth64_toNat]; exact tarjan_u32_ushr1_toNat ot) (by omega) ?_
    c0_hfast_nogrp_nobound
    · have hfl_nz : vs3.flags[ot.toNat / 2]'(by omega) &&& 1#32 ≠ 0#32 := by assumption
      have hact_ot : activeLit h0 vs0 ot.toNat := by
        refine ⟨hot_lt, ?_⟩
        rw [← hctx.hd3.flags_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hfl_nz
      have hedge : activeEdge h0 vs0 lit.toNat ot.toNat := by
        have hlit_act : activeLit h0 vs0 lit.toNat :=
          hctx.hd3.tmk_active lit.toNat hlit_lt
            ((hctx.hd3.scc_iff_trc lit.toNat hlit_lt).mp
              (by rw [hctx.hlit_get]; exact hctx.hd3.dv_on_scc (dsp.toNat - 1) (by omega))).1
        exact ⟨hlit_act, hact_ot, hctx.hbins_ot⟩
      refine wp_join_group (ts := [i32, i64])
        (fun (rch', dsp', ()) mj => ∃ h4 vs4,
          TarjanNbPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch rch'
            dsp.toNat dsp' ∧
          TarjanSccOpen F hp h0 h4 vs4 R mj) ?_ ?_
      · rintro _ ⟨rch', dsp', ⟨⟩⟩ mj hpost
        rw [Blocks.get_here]; dsimp only; exact hJs (rch', dsp', ()) mj hpost
      intro Js2 hJs2
      have htmk_ot_lt : ot.toNat < vs3.tarjan_mark.length := by omega
      c0_hfast_nogrp_nobound
      refine wp_ld32 (by fperm hm3a) (bv32_setWidth64_toNat ot) htmk_ot_lt ?_
      c0_hfast_nogrp_nobound
      · have hz : vs3.tarjan_mark[ot.toNat]'htmk_ot_lt = 0#32 := by assumption
        have htmk0 : (vs3.tarjan_mark[ot.toNat]?.getD 0#32).toNat = 0 := by
          rw [List.getElem?_eq_getElem htmk_ot_lt, Option.getD_some, hz]; rfl
        have hr_lt := hctx.hd3.reached_lt_of_unvisited hot_lt htmk0
        have htop_lt : h3.tmp_cnt.toNat < 2 * h0.cur_vars.toNat :=
          Nat.lt_of_le_of_lt hctx.hd3.top_le hr_lt
        have hdsp_lt : dsp.toNat < 2 * h0.cur_vars.toNat :=
          Nat.lt_of_le_of_lt hctx.hd3.dsp_le htop_lt
        have hr1 : (rch + 1#32).toNat = rch.toNat + 1 := bv32_add1_bv_toNat (by omega)
        have hr32 : rch + 1#32 = BitVec.ofNat 32 (rch.toNat + 1) :=
          BitVec.eq_of_toNat_eq (by rw [hr1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        have hdsp1 : (dsp + 1#64).toNat = dsp.toNat + 1 := bv64_add1_toNat (by omega)
        refine wp_st32 (by fperm hm3a) (bv32_setWidth64_toNat ot) htmk_ot_lt
          fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
        refine wp_st32 (by fperm hm1) (bv32_setWidth64_toNat ot) (by omega)
          fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
        refine wp_ld_hdr64 (off := 184) (by decide) (FullHdr.slice_tmp_cnt h3) (by fperm hm2) ?_
        c0_hfast_nogrp_nobound
        refine wp_st32 (by fperm hm2) rfl (by omega) fun m3 hm3 => ?_; c0_hfast_nogrp_nobound
        refine wp_ld_hdr64 (off := 184) (by decide) (FullHdr.slice_tmp_cnt h3) (by fperm hm3) ?_
        c0_hfast_nogrp_nobound
        refine wp_st_hdr64 (off := 184) (by decide) (FullHdr.set_tmp_cnt_toBytes h3 _)
          (by fperm hm3) fun m4 hm4 => ?_; c0_hfast_nogrp_nobound
        refine wp_st32 (by fperm hm4) rfl (by omega) fun m5 hm5 => ?_; c0_hfast_nogrp_nobound
        refine wp_st32 (by fperm hm5) rfl (by omega) fun m6 hm6 => ?_; c0_hfast_nogrp_nobound
        obtain ⟨_, hdisc, hmeas⟩ := tarjan_discover_node hb0 hctx.wat hctx.hd3 hdsp_pos
          (by rw [← hctx.hpos_get]; exact hctx.hp1)
          (by rw [← hctx.hlit_get]; exact hedge) htmk0
          (by rw [← hctx.hlit_get]; exact hctx.hslc_b1)
        refine hJs2 (rch + 1#32, dsp + 1#64, ()) m6 ⟨h3.set_tmp_cnt (h3.tmp_cnt + 1#64), _,
          ⟨by rw [hdsp1]; omega, by simpa only [hr1, hdsp1] using hdisc,
           by simpa only [hr1, hdsp1] using hmeas⟩, ?_⟩
        dsimp only [Arg.val] at hm6
        rw [show rch + 1 = BitVec.ofNat 32 (rch.toNat + 1) from hr32] at hm6
        fperm [TarjanSccOpen] hm6
      · have hnz : vs3.tarjan_mark[ot.toNat]'htmk_ot_lt ≠ 0#32 := by assumption
        have htmk_pos : 1 ≤ (vs3.tarjan_mark[ot.toNat]?.getD 0#32).toNat := by
          rw [List.getElem?_eq_getElem htmk_ot_lt, Option.getD_some]
          exact Nat.pos_of_ne_zero fun h0' => hnz (BitVec.eq_of_toNat_eq (by simpa using h0'))
        refine wp_join0
          (fun mj => ∃ h4 vs4,
            TarjanNbPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch rch
              dsp.toNat dsp ∧
            TarjanSccOpen F hp h0 h4 vs4 R mj) ?_ ?_
        · rintro _ mj hpost
          rw [Blocks.get_here]; dsimp only; exact hJs2 (rch, dsp, ()) mj hpost
        intro Js3 hJs3
        c0_hfast_nogrp_nobound
        refine wp_ld32 (by fperm hm3a) (bv32_setWidth64_toNat ot) (by omega) ?_
        c0_hfast_nogrp_nobound
        refine wp_ld32 (by fperm hm3a) (bv32_setWidth64_toNat lit) (by omega) ?_
        c0_hfast_nogrp_nobound
        · have htrc_lt : (vs3.tarjan_reach[ot.toNat]?.getD 0#32).toNat <
              (vs3.tarjan_reach[lit.toNat]?.getD 0#32).toNat := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
              List.getElem?_eq_getElem (by omega), Option.getD_some]
            assumption
          refine wp_ld32 (by fperm hm3a) (bv32_setWidth64_toNat ot) (by omega) ?_
          fsteps_straight
          refine wp_st32 (by fperm hm3a) (bv32_setWidth64_toNat lit) (by omega)
            fun m4 hm4 => ?_; c0_hfast_nogrp_nobound
          obtain ⟨hbe, hmeas⟩ := tarjan_back_edge hb0 hctx.wat hctx.hd3 hdsp_pos
            (by rw [← hctx.hpos_get]; exact hctx.hp1)
            (by rw [← hctx.hlit_get]; exact hedge) htmk_pos rfl
            (by rw [← hctx.hlit_get]; exact htrc_lt)
            (by rw [← hctx.hlit_get]; exact hctx.hslc_b1)
          refine hJs3 m4 ⟨h3, _, ⟨hdsp_pos, by rw [← hctx.hlit_get] at hbe; exact hbe,
            by rw [← hctx.hlit_get] at hmeas; exact hmeas⟩, ?_⟩
          rw [← Option.getD_some (a := vs3.tarjan_reach[ot.toNat]'(by omega)) (b := 0#32),
            ← List.getElem?_eq_getElem (by omega)] at hm4
          fperm [TarjanSccOpen] hm4
        · have htrc_ge : (vs3.tarjan_reach[lit.toNat]?.getD 0#32).toNat ≤
              (vs3.tarjan_reach[ot.toNat]?.getD 0#32).toNat := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
              List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact Nat.le_of_not_lt (by assumption)
          obtain ⟨hd4, hm4⟩ := hctx.hskip_ok (Or.inr ⟨htmk_pos, htrc_ge⟩)
          exact hJs3 m3a ⟨h3, vs3a, ⟨hdsp_pos, hd4, hm4⟩, hm3a⟩
    · have hfl_z : vs3.flags[ot.toNat / 2]'(by omega) &&& 1#32 = 0#32 := by assumption
      have hna : ¬ activeLit h0 vs0 ot.toNat := fun hact => hact.2 (by
        rw [← hctx.hd3.flags_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hfl_z)
      obtain ⟨hd4, hm4⟩ := hctx.hskip_ok (Or.inl hna)
      exact hJs (rch, dsp, ()) m3a ⟨h3, vs3a, ⟨hdsp_pos, hd4, hm4⟩, hm3a⟩
  · exfalso
    have hge : ¬ ot.toNat % 2 ^ 64 < (h0.cur_vars <<< 1#64).toNat := by assumption
    rw [Nat.mod_eq_of_lt (by have := ot.isLt; omega), hnl_eq] at hge; omega

/-- AST for the node-finish/SCC-pop step inside `kissat_determine_representatives`. -/
public noncomputable abbrev tarjanDfsPopAst (hp : BitVec 64) (h0 : FullHdr)
    (Jloop : Cont [i32, i64, Ty.bool, i64])
    (root : BitVec 64) (reached rch : BitVec 32) (s_ticks : BitVec 64) (failb : Bool)
    (dsp1 : BitVec 64) (lit rlit : BitVec 32) : Expr Val Cont [i64] :=
  tarjanDfsPopSub hp h0.tarjan_mark h0.tarjan_reach h0.work_stk2 root (reached + 1#32)
    (Jloop, ()) rch failb lit rlit s_ticks dsp1

private theorem tarjan_dfs_pop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : SubstExtraFrame} {P_w : List (List Nat) → List (BitVec 32) → List (BitVec 32) → Prop}
    (hF : TarjanExtraFrameOk F)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" (tarjanPopSccSpecWith F P_w))
    {F_cur : List (List Nat)} {ar : List (BitVec 32)} {hp : BitVec 64}
    {h0 h3 : FullHdr} {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {root dsp dsp1 s_ticks : BitVec 64} {reached rch lit rlit : BitVec 32} {failb : Bool}
    {Jloop : Cont [i32, i64, Ty.bool, i64]}
    (hb0 : DenseHdrBounds h0) (hPw : P_w F_cur vs0.watch_vec vs0.watch_stk)
    (hdsp_pos : 0 < dsp.toNat) (hdsp1 : dsp1.toNat = dsp.toNat - 1)
    (hrt_lt : root.toNat < 2 * h0.cur_vars.toNat) (hr1 : (reached + 1#32).toNat = reached.toNat + 1)
    (hctx : TarjanPopCtx F_cur ar h0 h3 vs0 vs3 root.toNat reached.toNat rch lit rlit dsp.toNat)
    (hm3 : TarjanSccOpen F hp h0 h3 vs3 R m3)
    (hJ3 : ∀ n' ys m', n' < TarjanDfsInv.measure h0 vs0 vs3 rch.toNat dsp.toNat →
      (∃ h4 vs4, TarjanDfsPure F_cur ar h0 h4 vs0 vs4 root.toNat reached.toNat
        ys.1 ys.2.2.2.1 n' ∧ TarjanSccOpen F hp h0 h4 vs4 R m') →
      Jloop ys m') :
    wp Γ Q X (tarjanDfsPopAst hp h0 Jloop root reached rch s_ticks failb dsp1 lit rlit) m3 := by
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx; have hcv_le := hb0.cur_vars_le
  have hmv3 : h3.max_vars = h0.max_vars := tarjanHdrEq_max_vars hctx.hd3.hdr_eq
  have htmk_l : vs3.tarjan_mark.length = 2 * h0.max_vars.toNat := by
    rw [← hmv3]; exact hctx.hd3.len_ok .tarjan_mark (by decide)
  have htrc_l : vs3.tarjan_reach.length = 2 * h0.max_vars.toNat := by
    rw [← hmv3]; exact hctx.hd3.len_ok .tarjan_reach (by decide)
  have hdv_l : vs3.work_stk2.length = 2 * h0.max_vars.toNat := by
    rw [← hmv3]; exact hctx.hd3.len_ok .work_stk2 (by decide)
  have hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat := by
    have := hctx.hd3.dv_lt (i := dsp.toNat - 1) (by omega); rwa [← hctx.hlit_get] at this
  unfold tarjanDfsPopAst
  refine wp_join_group (ts := [Ty.bool])
    (fun (_failb', ()) mj => ∃ h4 vs4,
      TarjanPopPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch.toNat dsp.toNat ∧
      TarjanSccOpen F hp h0 h4 vs4 R mj) ?_ ?_
  · rintro _ ⟨failb', ⟨⟩⟩ mj ⟨h4, vs4, hpp, hmj⟩
    clear hm3 hctx
    rw [Blocks.get_here]; dsimp only
    by_cases hinc40 : h4.inconsistent = 0#64
    · obtain ⟨hd4, hm4, htop4⟩ := hpp.dfs hinc40
      exact hJ3 _ (rch, s_ticks, failb', dsp1, ()) mj hm4
        ⟨h4, vs4, ⟨hpp.base, fun _ =>
          ⟨by rw [hdsp1], by rwa [hdsp1], fun h => htop4 (by rwa [hdsp1] at h)⟩⟩, hmj⟩
    · exact hJ3 0 (rch, s_ticks, failb', dsp1, ()) mj (TarjanDfsInv.measure_pos hdsp_pos)
        ⟨h4, vs4, ⟨hpp.base, fun h => absurd h hinc40⟩, hmj⟩
  intro Js hJs
  c0_hfast_nogrp_nobound
  refine wp_ld32 (by fperm [TarjanSccOpen] hm3) (bv32_setWidth64_toNat lit) (by omega) ?_
  c0_hfast_nogrp_nobound
  · have hne : rlit ≠ vs3.tarjan_mark[lit.toNat]'(by omega) := by assumption
    have htrc_self : vs3.tarjan_reach[lit.toNat]'(by omega) = rlit := by
      have := hctx.hrlit_eq; rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      exact this.symm
    have hne_tmk : rlit.toNat ≠ (vs3.tarjan_mark[lit.toNat]?.getD 0#32).toNat := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact fun heq => hne (BitVec.eq_of_toNat_eq heq)
    obtain ⟨hdsp_gt1, hnr⟩ := tarjan_pop_nonroot (rlit := rlit) hb0 hctx.wat hctx.hd3 hdsp_pos
      (by rw [← hctx.hlit_get]; exact hctx.hrlit_eq)
      (by rw [← hctx.hlit_get]; exact hctx.hpos_ge)
      (by rw [← hctx.hlit_get]; exact hne_tmk)
    refine wp_st32 (by fperm [TarjanSccOpen] hm3) (bv32_setWidth64_toNat lit) (by omega)
      fun m3' hm3' => ?_
    dsimp only [Arg.val] at hm3'
    rw [tarjan_list_set_self (by omega) htrc_self] at hm3'
    have hm3'_o : TarjanSccOpen F hp h0 h3 vs3 R m3' := by fperm [TarjanSccOpen] hm3'
    refine wp_join0
      (fun mj => ∃ h4 vs4,
        TarjanPopPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch.toNat dsp.toNat ∧
        TarjanSccOpen F hp h0 h4 vs4 R mj) ?_ ?_
    · rintro _ mj hpost; rw [Blocks.get_here]; dsimp only; exact hJs (failb, ()) mj hpost
    intro Js2 hJs2
    have hdsp2 : (dsp1 - 1#64).toNat = dsp.toNat - 2 := by
      rw [Common.bv64_sub1_toNat (by omega), hdsp1]; omega
    have hdsp_le : dsp.toNat ≤ 2 * h0.cur_vars.toNat :=
      Nat.le_trans hctx.hd3.dsp_le (Nat.le_trans hctx.hd3.top_le hctx.hd3.reached_le)
    c0_hfast_nogrp_nobound
    · refine wp_ld32 (by fperm [TarjanSccOpen] hm3'_o) hdsp2 (by omega) ?_
      let par := vs3.work_stk2[dsp.toNat - 2]'(by omega)
      have hpar_eq : par = vs3.work_stk2[dsp.toNat - 2]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hpar_lt : par.toNat < 2 * h0.cur_vars.toNat := by
        have := hctx.hd3.dv_lt (i := dsp.toNat - 2) (by omega); rwa [← hpar_eq] at this
      refine wp_join0
        (fun mj => ∃ h4 vs4,
          TarjanPopPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch.toNat
            dsp.toNat ∧
          TarjanSccOpen F hp h0 h4 vs4 R mj) ?_ ?_
      · rintro _ mj hpost; rw [Blocks.get_here]; dsimp only; exact hJs2 mj hpost
      intro Js3 hJs3
      c0_hfast_nogrp_nobound
      refine wp_ld32 (by fperm [TarjanSccOpen] hm3'_o) (bv32_setWidth64_toNat par) (by omega) ?_
      c0_hfast_nogrp_nobound
      · have hlt_par : rlit.toNat < (vs3.tarjan_reach[par.toNat]?.getD 0#32).toNat := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; assumption
        refine wp_st32 (by fperm [TarjanSccOpen] hm3'_o) (bv32_setWidth64_toNat par) (by omega)
          fun m4 hm4 => ?_; c0_hfast_nogrp_nobound
        obtain ⟨hd4, hm4_lt⟩ := hnr true
          (fun _ => by rw [← hpar_eq]; exact hlt_par) (fun h => by cases h)
        simp only [↓reduceIte] at hd4 hm4_lt; rw [← hpar_eq] at hd4 hm4_lt
        refine hJs3 m4 ⟨h3, _, ⟨hd4.toBase, fun _ => ⟨hd4, hm4_lt, fun h => by omega⟩⟩, ?_⟩
        fperm [TarjanSccOpen] hm4
      · have hge_par : (vs3.tarjan_reach[par.toNat]?.getD 0#32).toNat ≤ rlit.toNat := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact Nat.le_of_not_lt (by assumption)
        obtain ⟨hd4, hm4_lt⟩ := hnr false
          (fun h => by cases h) (fun _ => by rw [← hpar_eq]; exact hge_par)
        simp only [Bool.false_eq_true, ↓reduceIte] at hd4 hm4_lt
        exact hJs3 m3' ⟨h3, vs3, ⟨hd4.toBase, fun _ => ⟨hd4, hm4_lt, fun h => by omega⟩⟩, hm3'_o⟩
    · exfalso
      have hle0 : ¬ (0#64 : BitVec 64).toNat < dsp1.toNat := by assumption
      change ¬ 0 < dsp1.toNat at hle0; omega
  · have hr_eq_bv : rlit = vs3.tarjan_mark[lit.toNat]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; assumption
    obtain ⟨k0, hk0_lt, hk0_bv, hk0_uniq, hk0_zero, hk0_eqv, hmr_reach⟩ :=
      tarjan_root_call_facts hb0 hctx.wat hctx.hd3 hdsp_pos hrt_lt hr1 hctx.hlit_get
        hctx.hrlit_eq hctx.hpos_ge hr_eq_bv
    refine wp_join_group (ts := [i32])
      (fun (mr, ()) mj =>
        (mr ≠ 0xFFFFFFFF#32 →
          (∀ j, k0 ≤ j → j < h3.tmp_cnt.toNat → BinReach (cnfOfClauses F_cur)
            (BitVec.setWidth 32 root).toNat (vs3.work_stk1[j]?.getD 0#32).toNat) ∧
          (∀ l < 2 * h0.cur_vars.toNat,
            mr.toNat ≤ (vs3.tarjan_mark[l]?.getD 0#32).toNat →
            BinReach (cnfOfClauses F_cur) (BitVec.setWidth 32 root).toNat l)) ∧
        TarjanSccOpen F hp h0 h3 vs3 R mj) ?_ ?_
    · rintro _ ⟨mr, ⟨⟩⟩ mj ⟨hmr, hmj⟩
      rw [Blocks.get_here]; dsimp only
      refine wp_join_group (ts := [Ty.bool])
        (fun (_b, ()) mk => ∃ h4 vs4,
          TarjanPopPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch.toNat
            dsp.toNat ∧
          TarjanSccOpen F hp h0 h4 vs4 R mk) ?_ ?_
      · rintro _ ⟨b, ⟨⟩⟩ mk hpost; rw [Blocks.get_here]; dsimp only; exact hJs (b, ()) mk hpost
      · intro Js3 hJs3
        c0_hfast_nogrp_nobound
        exact tarjan_pop_call_wp hF hPop hb0 hPw hctx.hd3 hdsp_pos hrt_lt hlit_lt
          hctx.hlit_get hk0_lt hk0_bv hk0_uniq hk0_zero hk0_eqv hmr hmj
          (fun b mk h => hJs3 (b, ()) mk h)
    · intro _ hMr
      c0_hfast_nogrp_nobound
      · exact hMr (0xFFFFFFFF#32, ()) m3 ⟨fun h => absurd rfl h, hm3⟩
      · exact hMr (reached + 1#32, ()) m3 ⟨hmr_reach, hm3⟩

/-- Full AST of the inner DFS loop in `kissat_determine_representatives`. -/
public noncomputable abbrev tarjanDfsLoopAst (hp : BitVec 64) (h0 : FullHdr)
    (Jskip : Cont [i32, i64]) (root : BitVec 64) (reached : BitVec 32) (s_ticks : BitVec 64) :
    Expr Val Cont [i64] :=
  tarjanDfsLoopSub hp (h0.cur_vars <<< 1) h0.tarjan_mark h0.tarjan_reach h0.work_stk1
    h0.work_stk2 h0.wsort h0.watch_vec h0.watch_stk h0.flags s_ticks root (Jskip, ())
    (reached + 1#32) (reached + 1#32)

/-- Soundness of the inner Tarjan DFS loop (`while (dsp > 0 && h->inconsistent == 0)`). -/
public theorem tarjan_dfs_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : SubstExtraFrame} {P_w : List (List Nat) → List (BitVec 32) → List (BitVec 32) → Prop}
    (hF : TarjanExtraFrameOk F)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" (tarjanPopSccSpecWith F P_w))
    {F_cur : List (List Nat)} {ar : List (BitVec 32)} {hp : BitVec 64}
    {h0 h_init : FullHdr} {vs0 vs_init : ArrVals} {R : Mem 64 → Prop} {m_init : Mem 64}
    {root s_ticks : BitVec 64} {reached : BitVec 32} {Jskip : Cont [i32, i64]}
    (hb0 : DenseHdrBounds h0) (hPw : P_w F_cur vs0.watch_vec vs0.watch_stk)
    (hwat0 : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hnl_eq : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat)
    (hrt_lt : root.toNat < 2 * h0.cur_vars.toNat)
    (hr1 : (reached + 1#32).toNat = reached.toNat + 1)
    (hd_init : TarjanDfsInv F_cur ar h0 h_init vs0 vs_init root.toNat (reached.toNat + 1)
      (reached.toNat + 1) 1)
    (hm_init : TarjanSccOpen F hp h0 h_init vs_init R m_init)
    (hSkip : ∀ (rch' : BitVec 32) (st' : BitVec 64) mj,
      (∃ h' vs', TarjanLoopBase F_cur h0 h' vs0 vs' ∧
        (h'.inconsistent = 0#64 → h'.tmp_cnt.toNat = 0 ∧
          TarjanDfsInv F_cur ar h0 h' vs0 vs' 0 1 rch'.toNat 0) ∧
        TarjanSccOpen F hp h0 h' vs' R mj) →
      Jskip (rch', st', ()) mj) :
    wp Γ Q X (tarjanDfsLoopAst hp h0 Jskip root reached s_ticks) m_init := by
  have hmx := hb0.max_vars_lt; have hwc := hb0.wcap_lt; unfold dimacsBound at hmx hwc
  have hcv_le := hb0.cur_vars_le; have hwle0 := hb0.wlen_le
  unfold tarjanDfsLoopAst
  refine wp_loop_group (ts := [i32, i64, Ty.bool, i64])
    (fun n (rch, _st, _failb, dsp, ()) m3 => ∃ h3 vs3,
      TarjanDfsPure F_cur ar h0 h3 vs0 vs3 root.toNat reached.toNat rch dsp n ∧
      TarjanSccOpen F hp h0 h3 vs3 R m3) ?_ ?_
  · rintro J3 n ⟨rch, st, failb, dsp, ⟨⟩⟩ m3 hJ3 ⟨h3, vs3, hpd, hm3⟩
    clear hm_init hd_init
    have hmv3 : h3.max_vars = h0.max_vars := tarjanHdrEq_max_vars hpd.base.1
    have hdv_l : vs3.work_stk2.length = 2 * h0.max_vars.toNat := by
      rw [← hmv3]; exact hpd.base.2.1 .work_stk2 (by decide)
    have hdp_l : vs3.wsort.length = 2 * h0.max_vars.toNat := by
      rw [← hmv3]; exact hpd.base.2.1 .wsort (by decide)
    have hwv_l : vs3.watch_vec.length = 4 * h0.max_vars.toNat := by
      rw [← hmv3]; exact hpd.base.2.1 .watch_vec (by decide)
    have hws_l : vs3.watch_stk.length = h0.wcap.toNat := by
      have hwcap3 : h3.wcap = h0.wcap :=
        congrArg FullHdrCfg.wcap (tarjanHdrEq_denseFrame hpd.base.1).cfg
      rw [← hwcap3]; exact hpd.base.2.1 .watch_stk (by decide)
    have htrc_l : vs3.tarjan_reach.length = 2 * h0.max_vars.toNat := by
      rw [← hmv3]; exact hpd.base.2.1 .tarjan_reach (by decide)
    rw [Blocks.get_here]; dsimp only
    c0_hfast_nogrp_nobound
    · have hdsp_pos : 0 < dsp.toNat := by assumption
      refine wp_ld_hdr64 (off := 1024) (by decide) (FullHdr.slice_inconsistent h3)
        (by fperm [TarjanSccOpen] hm3) ?_
      c0_hfast_nogrp_nobound
      · have hinc30 : h3.inconsistent = 0#64 := by assumption
        obtain ⟨rfl, hd3, _⟩ := hpd.dfs hinc30
        have hdsp_sub : (dsp - 1#64).toNat = dsp.toNat - 1 := Common.bv64_sub1_toNat hdsp_pos
        have hdsp_le : dsp.toNat ≤ 2 * h0.cur_vars.toNat :=
          Nat.le_trans hd3.dsp_le (Nat.le_trans hd3.top_le hd3.reached_le)
        have hlt_stk2 : dsp.toNat - 1 < vs3.work_stk2.length := by omega
        refine wp_ld32 (by fperm [TarjanSccOpen] hm3) hdsp_sub hlt_stk2 ?_
        c0_hfast_nogrp_nobound
        let lit := vs3.work_stk2[dsp.toNat - 1]'hlt_stk2
        have hlit_get : lit = vs3.work_stk2[dsp.toNat - 1]?.getD 0#32 := by
          simp only [lit, List.getElem?_eq_getElem hlt_stk2, Option.getD_some]
        have hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat := by
          have := hd3.dv_lt (i := dsp.toNat - 1) (by omega); rwa [← hlit_get] at this
        have hnl_nat : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by rw [BitVec.toNat_xor]; rfl
        have hnl_lt : lit.toNat ^^^ 1 < 2 * h0.cur_vars.toNat := Common.nat_xor1_lt hlit_lt
        have hshl : (BitVec.setWidth 64 (lit ^^^ 1#32) <<< BitVec.signExtend 64 1#32).toNat =
            2 * (lit.toNat ^^^ 1) := by
          rw [show BitVec.signExtend 64 1#32 = 1#64 by decide,
            bv64_shl1_bv_toNat (by rw [bv32_setWidth64_toNat, hnl_nat]; omega),
            bv32_setWidth64_toNat, hnl_nat]
        have hshl1 : ((BitVec.setWidth 64 (lit ^^^ 1#32) <<< BitVec.signExtend 64 1#32) +
            1#64).toNat = 2 * (lit.toNat ^^^ 1) + 1 := by
          rw [bv64_add1_toNat (by rw [hshl]; omega), hshl]
        refine wp_ld32 (by fperm [TarjanSccOpen] hm3) hdsp_sub (by omega) ?_
        c0_hfast_nogrp_nobound
        let pos32 := vs3.wsort[dsp.toNat - 1]'(by omega)
        have hpos_get : pos32 = vs3.wsort[dsp.toNat - 1]?.getD 0#32 := by
          dsimp only [pos32]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        refine wp_ld32 (by fperm [TarjanSccOpen] hm3) hshl (by omega) ?_
        c0_hfast_nogrp_nobound
        refine wp_ld32 (by fperm [TarjanSccOpen] hm3) hshl1 (by omega) ?_
        c0_hfast_nogrp_nobound
        have hoff_eq : (vs3.watch_vec[2 * (lit.toNat ^^^ 1)]'(by omega)).toNat =
            watchOff vs0.watch_vec (lit.toNat ^^^ 1) := by
          unfold watchOff
          rw [← hd3.wvec_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hsz_eq : (vs3.watch_vec[2 * (lit.toNat ^^^ 1) + 1]'(by omega)).toNat =
            watchSize vs0.watch_vec (lit.toNat ^^^ 1) := by
          unfold watchSize
          rw [← hd3.wvec_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hsb : watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
            watchSize vs0.watch_vec (lit.toNat ^^^ 1) ≤ h0.wlen.toNat :=
          hwat0.layout.bounds (lit.toNat ^^^ 1) hnl_lt
        refine wp_join_group (ts := [i64]) (fun _ m => m = m3) ?_ ?_
        · rintro _ ⟨st1, ⟨⟩⟩ m hm_eq
          subst m; rw [Blocks.get_here]; dsimp only
          c0_hfast_nogrp_nobound
          · have hpos_lt : pos32.toNat < watchSize vs0.watch_vec (lit.toNat ^^^ 1) := by
              rw [← hsz_eq]; assumption
            have hidx_lt : watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat <
                vs3.watch_stk.length := by omega
            have hidx_sum : ((vs3.watch_vec[2 * (lit.toNat ^^^ 1)]'(by omega)).setWidth 64 +
                pos32.setWidth 64).toNat =
                  watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat := by
              rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat, hoff_eq,
                Nat.mod_eq_of_lt (by omega)]
            refine wp_ld32 (by fperm [TarjanSccOpen] hm3) hidx_sum hidx_lt ?_
            c0_hfast_nogrp_nobound
            · have hflag0 : (vs0.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
                  pos32.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
                rw [← hd3.wstk_eq, List.getElem?_eq_getElem hidx_lt, Option.getD_some]; assumption
              have hp2 : (pos32 + 2#32).toNat = pos32.toNat + 2 := bv32_add2_toNat (by omega)
              refine wp_st32 (by fperm [TarjanSccOpen] hm3) hdsp_sub (by omega)
                fun m4 hm4 => ?_; c0_hfast_nogrp_nobound
              obtain ⟨hd4, hm4_lt⟩ := tarjan_nb_slice_prep hb0 hd3 hdsp_pos hlit_get
                hpos_get hpos_lt hflag0 hp2
              exact hJ3 _ (rch, st1, failb, dsp, ()) m4 hm4_lt
                ⟨h3, _, ⟨hd4.toBase, fun _ => ⟨rfl, hd4, fun h => by omega⟩⟩,
                  by fperm [TarjanSccOpen] hm4⟩
            · have hflag1 : (vs0.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
                  pos32.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
                rw [← hd3.wstk_eq, List.getElem?_eq_getElem hidx_lt, Option.getD_some]; assumption
              have hp1 : (pos32 + 1#32).toNat = pos32.toNat + 1 := bv32_add1_bv_toNat (by omega)
              obtain ⟨w0, hw0_eq, hot_lt, hbins_ot, hskip_ok, hslc_b1⟩ :=
                tarjan_bin_slice_prep hb0 hd3 hdsp_pos hlit_get hpos_get hpos_lt hflag1 hp1
              have hw0_at : vs3.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
                  pos32.toNat]'hidx_lt = w0 := by
                rw [← hd3.wstk_eq, List.getElem?_eq_getElem hidx_lt] at hw0_eq
                exact Option.some.inj hw0_eq
              refine wp_st32 (by fperm [TarjanSccOpen] hm3) hdsp_sub (by omega)
                fun m3a hm3a => ?_; c0_hfast_nogrp_nobound
              have hm3a_o : TarjanSccOpen F hp h0 h3
                  { vs3 with wsort := vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32) } R m3a := by
                fperm [TarjanSccOpen] hm3a
              rw [hw0_at]
              exact tarjan_dfs_nb_wp (Γ := Γ) (Q := Q) (X := X) (s_ticks := st1)
                (failb := failb) hb0 hnl_eq hdsp_pos
                ⟨hwat0, hd3, hlit_get, hpos_get, hp1, hot_lt, hbins_ot, hskip_ok, hslc_b1⟩
                hm3a_o hJ3
          · have hpos_ge : watchSize vs0.watch_vec (lit.toNat ^^^ 1) ≤
                (vs3.wsort[dsp.toNat - 1]?.getD 0#32).toNat := by
              rw [← hpos_get, ← hsz_eq]; exact Nat.le_of_not_lt (by assumption)
            refine wp_ld32 (by fperm [TarjanSccOpen] hm3) (bv32_setWidth64_toNat lit) (by omega) ?_
            have hrlit_eq : vs3.tarjan_reach[lit.toNat]'(by omega) =
                vs3.tarjan_reach[lit.toNat]?.getD 0#32 := by
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            refine wp_join_group (ts := [i64]) (fun _ m' => m' = m3) ?_ ?_
            · rintro _ ⟨st_d, ⟨⟩⟩ m' hm'_eq
              subst hm'_eq; rw [Blocks.get_here]; dsimp only
              c0_hfast_nogrp_nobound
              exact tarjan_dfs_pop_wp (s_ticks := st1 + 1#64 + st_d) hF hPop hb0 hPw
                hdsp_pos hdsp_sub hrt_lt hr1
                ⟨hwat0, hd3, hlit_get, hrlit_eq, hpos_ge⟩ hm3 hJ3
            · intro _ hJsd
              c0_hfast_nogrp_nobound
              · exact hJsd _ m3 rfl
              · exact hJsd _ m3 rfl
        · intro _ hJst1
          c0_hfast_nogrp_nobound
          · refine wp_join_group (ts := [i64]) (fun _ m => m = m3) ?_ ?_
            · rintro _ ⟨_, ⟨⟩⟩ m hm_eq
              subst m; rw [Blocks.get_here]; dsimp only
              c0_hfast_nogrp_nobound; exact hJst1 _ m3 rfl
            · intro _ hJd
              c0_hfast_nogrp_nobound
              · exact hJd _ m3 rfl
              · exact hJd _ m3 rfl
          · exact hJst1 _ m3 rfl
      · have hne : h3.inconsistent ≠ 0#64 := by assumption
        exact hSkip rch st m3 ⟨h3, vs3, hpd.base, fun h0' => absurd h0' hne, hm3⟩
    · have hdsp0 : dsp.toNat = 0 := by
        have hle : ¬ (0#64 : BitVec 64).toNat < dsp.toNat := by assumption
        change ¬ 0 < dsp.toNat at hle; omega
      refine hSkip rch st m3 ⟨h3, vs3, hpd.base, fun h30 => ?_, hm3⟩
      obtain ⟨_, hd3, htop3⟩ := hpd.dfs h30
      exact ⟨htop3 hdsp0, hd3.reset_empty (htop3 hdsp0)⟩
  · intro _ hJ3
    c0_hfast_nogrp_nobound
    exact hJ3 _ (reached + 1#32, s_ticks, false, 1#64, ()) m_init ⟨h_init, vs_init,
      ⟨hd_init.toBase, fun _ =>
        ⟨rfl, by simpa only [hr1, show (1#64).toNat = 1 from rfl] using hd_init,
         fun h => by simp at h⟩⟩, hm_init⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute

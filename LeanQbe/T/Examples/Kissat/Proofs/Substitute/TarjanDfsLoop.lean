/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanInv
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanSteps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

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

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_mul4_div4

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
  simp only [SubstMem, tarjanSccArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hm
  unfold TarjanSccOpen; framecalc using hm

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
  simp only [SubstMem, tarjanSccArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  unfold TarjanSccOpen at hm; framecalc using hm

public theorem tarjan_u64_shl1_toNat (x : BitVec 64) (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat := by grind

public theorem tarjan_u64_ushr1_toNat (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem tarjan_u32_ushr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem tarjan_u64_sub1_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by grind

private theorem tarjan_list_set_self {α : Type} {xs : List α} {i : Nat} {v : α}
    (hi : i < xs.length) (hv : xs[i]'hi = v) : xs.set i v = xs := by
  subst hv; exact List.set_getElem_self hi

private theorem tarjan_xor1_lt {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have h : (l ^^^ 1) / 2 = l / 2 := by apply Nat.eq_of_testBit_eq; intro k; grind
  omega

private theorem tarjan_zext_mul4_div4 (x : BitVec 32) :
    (BitVec.setWidth 64 x * 4#64).toNat / 4 = x.toNat := by grind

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

/-- AST for the binary-neighbor step inside `kissat_determine_representatives`. -/
public abbrev tarjanDfsNbAst (hp : BitVec 64) (h0 : FullHdr)
    (Jloop : Cont [i32, i64, Ty.bool, i64]) (rch : BitVec 32) (s_ticks : BitVec 64)
    (failb : Bool) (dsp : BitVec 64) (lit ot : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun (_ : Tup Cont [[i32, i64]]) =>
      Blocks.cons
        (fun (p_35 : Tup Val [i32, i64]) =>
          Expr.jump Jloop
            (Arg.var p_35.fst, Arg.var s_ticks, Arg.var failb, Arg.var p_35.snd.fst, ()))
        Blocks.nil)
    fun Js =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ot, ()) } fun p_35 =>
    Expr.let_
      {
        sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
        args := (Arg.var p_35.fst, Arg.var (h0.cur_vars <<< (1 : BitVec 64)), ()) } fun p_36 =>
    Expr.jnz (Arg.var p_36.fst)
      (Expr.let_ {
          sig := [i32, i32], code := OpCode.lshr i32,
          args := (Arg.var ot, Arg.imm 1, ()) } fun p_37 =>
        Expr.let_ {
          sig := [i32], code := OpCode.zext 32 64,
          args := (Arg.var p_37.fst, ()) } fun p_38 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_38.fst, Arg.imm 4, ()) } fun p_39 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h0.flags, Arg.var p_39.fst, ()) } fun p_40 =>
        Expr.load i32 (Arg.var p_40.fst) fun ld_5 =>
        Expr.let_ {
          sig := [i32, i32], code := OpCode.and i32,
          args := (Arg.var ld_5, Arg.imm 1, ()) } fun p_41 =>
        Expr.let_ {
          sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
          args := (Arg.var p_41.fst, Arg.imm 0, ()) } fun p_42 =>
        Expr.jnz (Arg.var p_42.fst)
          (Expr.group
            (fun (_ : Tup Cont [[i32, i64]]) =>
              Blocks.cons
                (fun (q : Tup Val [i32, i64]) =>
                  Expr.jump Js.fst (Arg.var q.fst, Arg.var q.snd.fst, ()))
                Blocks.nil)
            fun Js2 =>
            Expr.let_ {
              sig := [i32], code := OpCode.zext 32 64,
              args := (Arg.var ot, ()) } fun p_43 =>
            Expr.let_ {
              sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_43.fst, Arg.imm 4, ()) } fun p_44 =>
            Expr.let_ {
              sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h0.tarjan_mark, Arg.var p_44.fst, ()) } fun p_45 =>
            Expr.load i32 (Arg.var p_45.fst) fun ld_6 =>
            Expr.let_ {
              sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
              args := (Arg.var ld_6, Arg.imm 0, ()) } fun p_46 =>
            Expr.jnz (Arg.var p_46.fst)
              (Expr.let_ {
                  sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var rch, Arg.imm 1, ()) } fun p_47 =>
                Expr.let_ {
                  sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var ot, ()) } fun p_48 =>
                Expr.let_ {
                  sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_48.fst, Arg.imm 4, ()) } fun p_49 =>
                Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var h0.tarjan_mark, Arg.var p_49.fst, ()) } fun p_50 =>
                Expr.store (t := i32) (Arg.var p_47.fst) (Arg.var p_50.fst)
                  (Expr.let_ {
                    sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var ot, ()) } fun p_51 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_51.fst, Arg.imm 4, ()) } fun p_52 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h0.tarjan_reach, Arg.var p_52.fst, ()) } fun p_53 =>
                  Expr.store (t := i32) (Arg.var p_47.fst) (Arg.var p_53.fst)
                    (Expr.let_ {
                      sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hp, Arg.imm 184, ()) } fun p_54 =>
                    Expr.load i64 (Arg.var p_54.fst) fun ld =>
                    Expr.let_ {
                      sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var ld, Arg.imm 4, ()) } fun p_55 =>
                    Expr.let_ {
                      sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h0.work_stk1, Arg.var p_55.fst, ()) } fun p_56 =>
                    Expr.store (t := i32) (Arg.var ot) (Arg.var p_56.fst)
                      (Expr.let_ {
                        sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 184, ()) } fun p_57 =>
                      Expr.load i64 (Arg.var p_57.fst) fun ld =>
                      Expr.let_ {
                        sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var ld, Arg.imm 1, ()) } fun p_58 =>
                      Expr.let_ {
                        sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 184, ()) } fun p_59 =>
                      Expr.store (t := i64) (Arg.var p_58.fst) (Arg.var p_59.fst)
                        (Expr.let_ {
                          sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var dsp, Arg.imm 4, ()) } fun p_60 =>
                        Expr.let_ {
                          sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var h0.work_stk2, Arg.var p_60.fst, ()) } fun p_61 =>
                        Expr.store (t := i32) (Arg.var ot) (Arg.var p_61.fst)
                          (Expr.let_ {
                            sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var dsp, Arg.imm 4, ()) } fun p_62 =>
                          Expr.let_ {
                            sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var h0.wsort, Arg.var p_62.fst, ()) } fun p_63 =>
                          Expr.store (t := i32) (Arg.imm 0) (Arg.var p_63.fst)
                            (Expr.let_ {
                              sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var dsp, Arg.imm 1, ()) } fun q =>
                            Expr.jump Js2.fst (Arg.var p_47.fst, Arg.var q.fst, ()))))))))
              (Expr.group
                (fun (_ : Tup Cont [[]]) =>
                  Blocks.cons
                    (fun (_ : Tup Val []) =>
                      Expr.jump Js2.fst (Arg.var rch, Arg.var dsp, ()))
                    Blocks.nil)
                fun Js3 =>
                Expr.let_ {
                  sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var ot, ()) } fun q =>
                Expr.let_ {
                  sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var q.fst, Arg.imm 4, ()) } fun q =>
                Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var h0.tarjan_reach, Arg.var q.fst, ()) } fun q =>
                Expr.load i32 (Arg.var q.fst) fun ld_7 =>
                Expr.let_ {
                  sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var lit, ()) } fun q =>
                Expr.let_ {
                  sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var q.fst, Arg.imm 4, ()) } fun q =>
                Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var h0.tarjan_reach, Arg.var q.fst, ()) } fun q =>
                Expr.load i32 (Arg.var q.fst) fun ld_8 =>
                Expr.let_ {
                  sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                  args := (Arg.var ld_7, Arg.var ld_8, ()) } fun q =>
                Expr.jnz (Arg.var q.fst)
                  (Expr.let_ {
                      sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var lit, ()) } fun q =>
                    Expr.let_ {
                      sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var q.fst, Arg.imm 4, ()) } fun q =>
                    Expr.let_ {
                      sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h0.tarjan_reach, Arg.var q.fst, ()) } fun q =>
                    Expr.let_ {
                      sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var ot, ()) } fun p_47 =>
                    Expr.let_ {
                      sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_47.fst, Arg.imm 4, ()) } fun p_48 =>
                    Expr.let_ {
                      sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h0.tarjan_reach, Arg.var p_48.fst, ()) } fun p_49 =>
                    Expr.load i32 (Arg.var p_49.fst) fun ld =>
                    Expr.store (t := i32) (Arg.var ld) (Arg.var q.fst) (Expr.jump Js3.fst ()))
                  (Expr.jump Js3.fst ())))
          (Expr.jump Js.fst (Arg.var rch, Arg.var dsp, ())))
      (Expr.jump Js.fst (Arg.var rch, Arg.var dsp, ()))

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
  have hlit_i : (BitVec.setWidth 64 lit * 4#64).toNat / 4 = lit.toNat := tarjan_zext_mul4_div4 lit
  have hot_i : (BitVec.setWidth 64 ot * 4#64).toNat / 4 = ot.toNat := tarjan_zext_mul4_div4 ot
  have hot_d2 : (BitVec.setWidth 64 (ot >>> 1#32) * 4#64).toNat / 4 = ot.toNat / 2 := by
    rw [tarjan_zext_mul4_div4, tarjan_u32_ushr1_toNat]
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
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hact_ot : activeLit h0 vs0 ot.toNat := by
          refine ⟨hot_lt, ?_⟩
          rw [← hctx.hd3.flags_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hfl_nz : vs3.flags[(ot >>> 1#32).toNat]'(by
              rw [tarjan_u32_ushr1_toNat]; omega) &&& 1#32 ≠ 0#32 := by assumption
          have hcongr := getElem_congr_idx (xs := vs3.flags)
            (by rw [tarjan_u32_ushr1_toNat]; omega) (by omega) (tarjan_u32_ushr1_toNat ot)
          simpa only [hcongr] using hfl_nz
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
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i _ pk_ws pk_ws_h _ pk_tmk pk_tmk_h _ _ _ pk_trc pk_trc_h _ _
              have htmk0 : (vs3.tarjan_mark[ot.toNat]?.getD 0#32).toNat = 0 := by
                rw [List.getElem?_eq_getElem htmk_ot_lt, Option.getD_some]
                have hz : vs3.tarjan_mark[ot.toNat]'htmk_ot_lt = 0#32 := by assumption
                rw [hz]; rfl
              have hr_lt := hctx.hd3.reached_lt_of_unvisited hot_lt htmk0
              have htop_lt : h3.tmp_cnt.toNat < 2 * h0.cur_vars.toNat :=
                Nat.lt_of_le_of_lt hctx.hd3.top_le hr_lt
              have hdsp_lt : dsp.toNat < 2 * h0.cur_vars.toNat :=
                Nat.lt_of_le_of_lt hctx.hd3.dsp_le htop_lt
              have hr1 : (rch + 1#32).toNat = rch.toNat + 1 := bv32_add1_bv_toNat (by omega)
              have hr32 : rch + 1#32 = BitVec.ofNat 32 (rch.toNat + 1) :=
                BitVec.eq_of_toNat_eq (by grind)
              have hdsp1 : (dsp + 1#64).toNat = dsp.toNat + 1 := bv64_add1_toNat (by omega)
              have htc_i : (h3.tmp_cnt * 4#64).toNat / 4 = h3.tmp_cnt.toNat :=
                bv64_mul4_div4 h3.tmp_cnt (by omega)
              have hdsp_i : (dsp * 4#64).toNat / 4 = dsp.toNat := bv64_mul4_div4 dsp (by omega)
              have hpk_ws : pk_ws = vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32) := pk_ws_h
              have hpk_ws_l : pk_ws.length = 2 * h0.max_vars.toNat := by rw [hpk_ws]; exact hdp_l
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ pk_scc pk_scc_h _ _ _ _ _ pk_dv pk_dv_h _ _ _ pk_dp pk_dp_h _ hm4
                  have hpk_tmk : pk_tmk = vs3.tarjan_mark.set ot.toNat
                      (BitVec.ofNat 32 (rch.toNat + 1)) := by rw [pk_tmk_h, hr32]
                  have hpk_trc : pk_trc = vs3.tarjan_reach.set ot.toNat
                      (BitVec.ofNat 32 (rch.toNat + 1)) := by rw [pk_trc_h, hr32]
                  have hpk_scc : pk_scc = vs3.work_stk1.set h3.tmp_cnt.toNat ot := by
                    rw [pk_scc_h, htc_i]
                  have hpk_dv : pk_dv = vs3.work_stk2.set dsp.toNat ot := by rw [pk_dv_h, hdsp_i]
                  have hpk_dp : pk_dp =
                      (vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32)).set dsp.toNat 0#32 := by
                    rw [pk_dp_h, hpk_ws, hdsp_i]
                  subst hpk_ws hpk_tmk hpk_trc hpk_scc hpk_dv hpk_dp
                  clear pk_ws_h pk_tmk_h pk_trc_h pk_scc_h pk_dv_h pk_dp_h hm3a
                  obtain ⟨_, hdisc, hmeas⟩ := tarjan_discover_node hb0 hctx.wat hctx.hd3 hdsp_pos
                    (by rw [← hctx.hpos_get]; exact hctx.hp1)
                    (by rw [← hctx.hlit_get]; exact hedge) htmk0
                    (by rw [← hctx.hlit_get]; exact hctx.hslc_b1)
                  have hr1' : (rch + 1).toNat = rch.toNat + 1 := hr1
                  have hdsp1' : (dsp + 1).toNat = dsp.toNat + 1 := hdsp1
                  exact ⟨h3.set_tmp_cnt (h3.tmp_cnt + 1#64), _,
                    ⟨by rw [hdsp1']; omega, by simpa only [hr1', hdsp1'] using hdisc,
                     by simpa only [hr1', hdsp1'] using hmeas⟩,
                    by framecalc using hm4⟩
          · ftactic =>
              have htmk_pos : 1 ≤ (vs3.tarjan_mark[ot.toNat]?.getD 0#32).toNat := by
                rw [List.getElem?_eq_getElem htmk_ot_lt, Option.getD_some]
                have hnz : vs3.tarjan_mark[ot.toNat]'htmk_ot_lt ≠ 0#32 := by assumption
                exact Nat.pos_of_ne_zero fun h0' => hnz (BitVec.eq_of_toNat_eq (by simpa using h0'))
              refine wp_join0
                (fun mj => ∃ h4 vs4,
                  TarjanNbPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch rch
                    dsp.toNat dsp ∧
                  TarjanSccOpen F hp h0 h4 vs4 R mj) ?_ ?_
              · rintro _ mj hpost
                rw [Blocks.get_here]; dsimp only; exact hJs2 (rch, dsp, ()) mj hpost
              intro Js3 hJs3
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i _ pk_ws pk_ws_h _ pk_trc pk_trc_h _ hm4
                    have htrc_lt : (vs3.tarjan_reach[ot.toNat]?.getD 0#32).toNat <
                        (vs3.tarjan_reach[lit.toNat]?.getD 0#32).toNat := by
                      rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                        List.getElem?_eq_getElem (by omega), Option.getD_some]
                      assumption
                    have hpk_ws : pk_ws = vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32) := pk_ws_h
                    have hpk_trc : pk_trc = vs3.tarjan_reach.set lit.toNat
                        (vs3.tarjan_reach[ot.toNat]?.getD 0#32) := by
                      rw [pk_trc_h, List.getElem?_eq_getElem (by omega), Option.getD_some]
                    subst hpk_ws hpk_trc; clear pk_ws_h pk_trc_h hm3a
                    obtain ⟨hbe, hmeas⟩ := tarjan_back_edge hb0 hctx.wat hctx.hd3 hdsp_pos
                      (by rw [← hctx.hpos_get]; exact hctx.hp1)
                      (by rw [← hctx.hlit_get]; exact hedge) htmk_pos rfl
                      (by rw [← hctx.hlit_get]; exact htrc_lt)
                      (by rw [← hctx.hlit_get]; exact hctx.hslc_b1)
                    exact ⟨h3, _, ⟨hdsp_pos, by rw [← hctx.hlit_get] at hbe; exact hbe,
                      by rw [← hctx.hlit_get] at hmeas; exact hmeas⟩, by framecalc using hm4⟩
                · ftactic =>
                    have htrc_ge : (vs3.tarjan_reach[lit.toNat]?.getD 0#32).toNat ≤
                        (vs3.tarjan_reach[ot.toNat]?.getD 0#32).toNat := by
                      rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                        List.getElem?_eq_getElem (by omega), Option.getD_some]
                      exact Nat.le_of_not_lt (by assumption)
                    obtain ⟨hd4, hm4⟩ := hctx.hskip_ok (Or.inr ⟨htmk_pos, htrc_ge⟩)
                    exact ⟨h3, vs3a, ⟨hdsp_pos, hd4, hm4⟩, hm3a⟩
    · ftactic =>
        have hna : ¬ activeLit h0 vs0 ot.toNat := fun hact => hact.2 (by
          rw [← hctx.hd3.flags_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hfl_z : vs3.flags[(ot >>> 1#32).toNat]'(by
              rw [tarjan_u32_ushr1_toNat]; omega) &&& 1#32 = 0#32 := by assumption
          have hcongr := getElem_congr_idx (xs := vs3.flags)
            (by rw [tarjan_u32_ushr1_toNat]; omega) (by omega) (tarjan_u32_ushr1_toNat ot)
          simpa only [hcongr] using hfl_z)
        obtain ⟨hd4, hm4⟩ := hctx.hskip_ok (Or.inl hna)
        exact ⟨h3, vs3a, ⟨hdsp_pos, hd4, hm4⟩, hm3a⟩

/-- AST for the node-finish/SCC-pop step inside `kissat_determine_representatives`. -/
public abbrev tarjanDfsPopAst (hp : BitVec 64) (h0 : FullHdr)
    (Jloop : Cont [i32, i64, Ty.bool, i64])
    (root : BitVec 64) (reached rch : BitVec 32) (s_ticks : BitVec 64) (failb : Bool)
    (dsp1 : BitVec 64) (lit rlit : BitVec 32) : Expr Val Cont [i64] :=
  Expr.group
    (fun (_ : Tup Cont [[Ty.bool]]) =>
      Blocks.cons
        (fun (p_28 : Tup Val [Ty.bool]) =>
          Expr.jump Jloop
            (Arg.var rch, Arg.var s_ticks, Arg.var p_28.fst, Arg.var dsp1, ()))
        Blocks.nil)
    fun Js =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p_28 =>
    Expr.let_ {
      sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_28.fst, Arg.imm 4, ()) } fun p_29 =>
    Expr.let_ {
      sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var h0.tarjan_mark, Arg.var p_29.fst, ()) } fun p_30 =>
    Expr.load i32 (Arg.var p_30.fst) fun ld_5 =>
    Expr.let_ {
      sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
      args := (Arg.var rlit, Arg.var ld_5, ()) } fun p_31 =>
    Expr.jnz (Arg.var p_31.fst)
      (Expr.let_ {
          sig := [i32], code := OpCode.zext 32 64,
          args := (Arg.var lit, ()) } fun p_32 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_32.fst, Arg.imm 4, ()) } fun p_33 =>
        Expr.let_ {
          sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h0.tarjan_reach, Arg.var p_33.fst, ()) } fun p_34 =>
        Expr.store (t := i32) (Arg.var rlit) (Arg.var p_34.fst)
          (Expr.group
            (fun (_ : Tup Cont [[]]) =>
              Blocks.cons (fun (_ : Tup Val []) => Expr.jump Js.fst (Arg.var failb, ())) Blocks.nil)
            fun Js2 =>
            Expr.let_ {
              sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
              args := (Arg.var dsp1, Arg.imm 0, ()) } fun q =>
            Expr.jnz (Arg.var q.fst)
              (Expr.let_ {
                  sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var dsp1, Arg.imm 1, ()) } fun q =>
                Expr.let_ {
                  sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var q.fst, Arg.imm 4, ()) } fun q =>
                Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var h0.work_stk2, Arg.var q.fst, ()) } fun q =>
                Expr.load i32 (Arg.var q.fst) fun par =>
                Expr.group
                  (fun (_ : Tup Cont [[]]) =>
                    Blocks.cons (fun (_ : Tup Val []) => Expr.jump Js2.fst ()) Blocks.nil)
                  fun Js3 =>
                  Expr.let_ {
                    sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var par, ()) } fun q =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var q.fst, Arg.imm 4, ()) } fun q =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h0.tarjan_reach, Arg.var q.fst, ()) } fun q =>
                  Expr.load i32 (Arg.var q.fst) fun ld_6 =>
                  Expr.let_ {
                    sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                    args := (Arg.var rlit, Arg.var ld_6, ()) } fun q =>
                  Expr.jnz (Arg.var q.fst)
                    (Expr.let_ {
                        sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var par, ()) } fun q =>
                      Expr.let_ {
                        sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var q.fst, Arg.imm 4, ()) } fun q =>
                      Expr.let_ {
                        sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h0.tarjan_reach, Arg.var q.fst, ()) } fun q =>
                      Expr.store (t := i32) (Arg.var rlit) (Arg.var q.fst) (Expr.jump Js3.fst ()))
                    (Expr.jump Js3.fst ()))
              (Expr.jump Js2.fst ())))
      (Expr.group
        (fun (_ : Tup Cont [[i32]]) =>
          Blocks.cons
            (fun (p_32 : Tup Val [i32]) =>
              Expr.group
                (fun (_ : Tup Cont [[Ty.bool]]) =>
                  Blocks.cons
                    (fun (q : Tup Val [Ty.bool]) => Expr.jump Js.fst (Arg.var q.fst, ()))
                    Blocks.nil)
                fun Js3 =>
                Expr.let_ {
                  sig := [i64], code := OpCode.trunc 64 32,
                  args := (Arg.var root, ()) } fun p_33 =>
                Expr.call (as := [i64, i32, i32, i32]) (bs := [Ty.bool]) "kissat_tarjan_pop_scc"
                  (Arg.var hp, Arg.var p_33.fst, Arg.var lit, Arg.var p_32.fst, ()) fun p_34 =>
                Expr.jnz (Arg.var p_34.fst)
                  (Expr.jump Js3.fst (Arg.imm true, ())) (Expr.jump Js3.fst (Arg.var failb, ())))
            Blocks.nil)
        fun Js2 =>
        Expr.jnz (Arg.var failb)
          (Expr.jump Js2.fst (Arg.imm 4294967295, ()))
          (Expr.jump Js2.fst (Arg.var (reached + 1#32), ())))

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
  have hlit_i : (BitVec.setWidth 64 lit * 4#64).toNat / 4 = lit.toNat := tarjan_zext_mul4_div4 lit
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
  dsimp only [TarjanSccOpen] at hm3
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i _ pk_self pk_self_h _ hm3'
        have htrc_self : vs3.tarjan_reach[lit.toNat]'(by omega) = rlit := by
          have := hctx.hrlit_eq; rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
          exact this.symm
        have hpk_self : pk_self = vs3.tarjan_reach := by
          rw [pk_self_h]; exact tarjan_list_set_self (by omega) htrc_self
        subst hpk_self; clear pk_self_h
        have hne_tmk : rlit.toNat ≠ (vs3.tarjan_mark[lit.toNat]?.getD 0#32).toNat := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hne : rlit ≠ vs3.tarjan_mark[lit.toNat]'(by omega) := by assumption
          exact fun heq => hne (BitVec.eq_of_toNat_eq heq)
        obtain ⟨hdsp_gt1, hnr⟩ := tarjan_pop_nonroot (rlit := rlit) hb0 hctx.wat hctx.hd3 hdsp_pos
          (by rw [← hctx.hlit_get]; exact hctx.hrlit_eq)
          (by rw [← hctx.hlit_get]; exact hctx.hpos_ge)
          (by rw [← hctx.hlit_get]; exact hne_tmk)
        refine wp_join0
          (fun mj => ∃ h4 vs4,
            TarjanPopPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch.toNat
              dsp.toNat ∧
            TarjanSccOpen F hp h0 h4 vs4 R mj) ?_ ?_
        · rintro _ mj hpost
          rw [Blocks.get_here]; dsimp only; exact hJs (failb, ()) mj hpost
        intro Js2 hJs2
        have hdsp2 : (dsp1 - 1#64).toNat = dsp.toNat - 2 := by
          rw [tarjan_u64_sub1_toNat (by omega), hdsp1]; omega
        have hdsp_le : dsp.toNat ≤ 2 * h0.cur_vars.toNat :=
          Nat.le_trans hctx.hd3.dsp_le (Nat.le_trans hctx.hd3.top_le hctx.hd3.reached_le)
        sym =>
          fsteps_nogrp
          ftactic =>
            have hd2_mod : (2 ^ 64 - 1 % 2 ^ 64 + dsp1.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                2 ^ 64 / 4 = dsp.toNat - 2 := by
              have := dsp1.isLt; omega
            let par := vs3.work_stk2[dsp.toNat - 2]'(by omega)
            have hpar_eq : par = vs3.work_stk2[dsp.toNat - 2]?.getD 0#32 := by
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hpar_hc : vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64 + dsp1.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hd2_mod]; omega) = par :=
              getElem_congr_idx _ _ hd2_mod
            have hpar_lt : par.toNat < 2 * h0.cur_vars.toNat := by
              have := hctx.hd3.dv_lt (i := dsp.toNat - 2) (by omega); rwa [← hpar_eq] at this
            refine wp_join0
              (fun mj => ∃ h4 vs4,
                TarjanPopPure F_cur ar h0 h3 h4 vs0 vs3 vs4 root.toNat reached.toNat rch.toNat
                  dsp.toNat ∧
                TarjanSccOpen F hp h0 h4 vs4 R mj) ?_ ?_
            · rintro _ mj hpost
              rw [Blocks.get_here]; dsimp only; exact hJs2 mj hpost
            intro Js3 hJs3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i _ pk_par pk_par_h _ hm4
                  have hlt_par : rlit.toNat <
                      (vs3.tarjan_reach[par.toNat]?.getD 0#32).toNat := by
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                    have hlt : rlit.toNat < (vs3.tarjan_reach[(vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64 +
                        dsp1.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                          rw [hd2_mod]; omega)).toNat]'(by
                            rw [hpar_hc]; omega)).toNat := by assumption
                    have hc_p := getElem_congr_idx (xs := vs3.tarjan_reach)
                      (by rw [hpar_hc]; omega) (by omega) (congrArg BitVec.toNat hpar_hc)
                    simpa only [hc_p] using hlt
                  have hpk_par : pk_par = vs3.tarjan_reach.set par.toNat rlit := by
                    have hpar_idx : vs3.work_stk2[((dsp1 - 1#64) * 4#64).toNat / 4]'(by grind) =
                        par :=
                      getElem_congr_idx _ _ (by grind)
                    rw [pk_par_h, hpar_idx]
                  subst hpk_par; clear pk_par_h hm3 hm3'
                  obtain ⟨hd4, hm4_lt⟩ := hnr true
                    (fun _ => by rw [← hpar_eq]; exact hlt_par) (fun h => by cases h)
                  simp only [↓reduceIte] at hd4 hm4_lt
                  rw [← hpar_eq] at hd4 hm4_lt
                  exact ⟨h3, _, ⟨hd4.toBase, fun _ => ⟨hd4, hm4_lt, fun h => by omega⟩⟩,
                    by framecalc using hm4⟩
              · ftactic =>
                  have hge_par : (vs3.tarjan_reach[par.toNat]?.getD 0#32).toNat ≤ rlit.toNat := by
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                    have hnl : ¬ rlit.toNat < (vs3.tarjan_reach[(vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64
                        + dsp1.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                          rw [hd2_mod]; omega)).toNat]'(by
                            rw [hpar_hc]; omega)).toNat := by assumption
                    have hc_p := getElem_congr_idx (xs := vs3.tarjan_reach)
                      (by rw [hpar_hc]; omega) (by omega) (congrArg BitVec.toNat hpar_hc)
                    exact Nat.le_of_not_lt (by simpa only [hc_p] using hnl)
                  obtain ⟨hd4, hm4_lt⟩ := hnr false
                    (fun h => by cases h) (fun _ => by rw [← hpar_eq]; exact hge_par)
                  simp only [Bool.false_eq_true, ↓reduceIte] at hd4 hm4_lt
                  exact ⟨h3, vs3, ⟨hd4.toBase, fun _ => ⟨hd4, hm4_lt, fun h => by omega⟩⟩,
                    by framecalc using hm3'⟩
    · ftactic =>
        have hr_eq_bv : rlit = vs3.tarjan_mark[lit.toNat]?.getD 0#32 := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          assumption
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
          · rintro _ ⟨b, ⟨⟩⟩ mk hpost
            rw [Blocks.get_here]; dsimp only; exact hJs (b, ()) mk hpost
          · intro Js3 hJs3
            sym =>
              fsteps_nogrp
              ftactic =>
                exact tarjan_pop_call_wp hF hPop hb0 hPw hctx.hd3 hdsp_pos hrt_lt hlit_lt
                  hctx.hlit_get hk0_lt hk0_bv hk0_uniq hk0_zero hk0_eqv hmr hmj
                  (fun b mk h => hJs3 (b, ()) mk h)
        · intro _ hMr
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨fun h => absurd rfl h, hm3⟩
            · ftactic => exact ⟨hmr_reach, hm3⟩

/-- Full AST of the inner DFS loop in `kissat_determine_representatives`. -/
public abbrev tarjanDfsLoopAst (hp : BitVec 64) (h0 : FullHdr) (Jskip : Cont [i32, i64])
    (root : BitVec 64) (reached : BitVec 32) (s_ticks : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group
    (fun (Js : Tup Cont [[i32, i64, Ty.bool, i64]]) =>
      Blocks.cons
        (fun (p : Tup Val [i32, i64, Ty.bool, i64]) =>
          Expr.let_ {
            sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
            args := (Arg.var p.snd.snd.snd.fst, Arg.imm 0, ()) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ {
                sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 1024, ()) } fun p_2 =>
              Expr.load i64 (Arg.var p_2.fst) fun ld =>
              Expr.let_ {
                sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 0, ()) } fun p_3 =>
              Expr.jnz (Arg.var p_3.fst)
                (Expr.let_ {
                    sig := [i64, i64], code := OpCode.sub i64,
                    args := (Arg.var p.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_4 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h0.work_stk2, Arg.var p_5.fst, ()) } fun p_6 =>
                  Expr.load i32 (Arg.var p_6.fst) fun ld =>
                  Expr.let_ {
                    sig := [i32, i32], code := OpCode.xor i32,
                    args := (Arg.var ld, Arg.imm 1, ()) } fun p_7 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.sub i64,
                    args := (Arg.var p.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_8 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_8.fst, Arg.imm 4, ()) } fun p_9 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h0.wsort, Arg.var p_9.fst, ()) } fun p_10 =>
                  Expr.load i32 (Arg.var p_10.fst) fun ld_1 =>
                  Expr.let_ {
                    sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_7.fst, ()) } fun p_11 =>
                  Expr.let_ {
                    sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm 1, ()) } fun p_12 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.shl i64,
                    args := (Arg.var p_11.fst, Arg.var p_12.fst, ()) } fun p_13 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_13.fst, Arg.imm 4, ()) } fun p_14 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h0.watch_vec, Arg.var p_14.fst, ()) } fun p_15 =>
                  Expr.load i32 (Arg.var p_15.fst) fun ld_2 =>
                  Expr.let_ {
                    sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var ld_2, ()) } fun p_16 =>
                  Expr.let_ {
                    sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_7.fst, ()) } fun p_17 =>
                  Expr.let_ {
                    sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm 1, ()) } fun p_18 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.shl i64,
                    args := (Arg.var p_17.fst, Arg.var p_18.fst, ()) } fun p_19 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_19.fst, Arg.imm 1, ()) } fun p_20 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_20.fst, Arg.imm 4, ()) } fun p_21 =>
                  Expr.let_ {
                    sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h0.watch_vec, Arg.var p_21.fst, ()) } fun p_22 =>
                  Expr.load i32 (Arg.var p_22.fst) fun ld_3 =>
                  Expr.group
                    (fun (_ : Tup Cont [[i64]]) =>
                      Blocks.cons
                        (fun (p_23 : Tup Val [i64]) =>
                          Expr.let_ {
                            sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                            args := (Arg.var ld_1, Arg.var ld_3, ()) } fun p_24 =>
                          Expr.jnz (Arg.var p_24.fst)
                            (Expr.let_ {
                                sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var ld_1, ()) } fun p_24 =>
                              Expr.let_ {
                                sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_16.fst, Arg.var p_24.fst, ()) } fun p_25 =>
                              Expr.let_ {
                                sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_25.fst, Arg.imm 4, ()) } fun p_26 =>
                              Expr.let_ {
                                sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var h0.watch_stk, Arg.var p_26.fst, ()) } fun p_27 =>
                              Expr.load i32 (Arg.var p_27.fst) fun ld_4 =>
                              Expr.let_ {
                                sig := [i32, i32], code := OpCode.and i32,
                                args := (Arg.var ld_4, Arg.imm 2147483648, ()) } fun p_28 =>
                              Expr.let_ {
                                sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                                args := (Arg.var p_28.fst, Arg.imm 0, ()) } fun p_29 =>
                              Expr.jnz (Arg.var p_29.fst)
                                (Expr.let_ {
                                    sig := [i64, i64], code := OpCode.sub i64,
                                    args := (Arg.var p.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_30 =>
                                  Expr.let_ {
                                    sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_30.fst, Arg.imm 4, ()) } fun p_31 =>
                                  Expr.let_ {
                                    sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var h0.wsort, Arg.var p_31.fst, ()) } fun p_32 =>
                                  Expr.let_ {
                                    sig := [i32, i32], code := OpCode.add i32,
                                    args := (Arg.var ld_1, Arg.imm 2, ()) } fun p_33 =>
                                  Expr.store (t := i32) (Arg.var p_33.fst) (Arg.var p_32.fst)
                                    (Expr.jump Js.fst
                                      (Arg.var p.fst, Arg.var p_23.fst,
                                        Arg.var p.snd.snd.fst, Arg.var p.snd.snd.snd.fst, ())))
                                (Expr.let_ {
                                    sig := [i64, i64], code := OpCode.sub i64,
                                    args := (Arg.var p.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_30 =>
                                  Expr.let_ {
                                    sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_30.fst, Arg.imm 4, ()) } fun p_31 =>
                                  Expr.let_ {
                                    sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var h0.wsort, Arg.var p_31.fst, ()) } fun p_32 =>
                                  Expr.let_ {
                                    sig := [i32, i32], code := OpCode.add i32,
                                    args := (Arg.var ld_1, Arg.imm 1, ()) } fun p_33 =>
                                  Expr.store (t := i32) (Arg.var p_33.fst) (Arg.var p_32.fst)
                                    (Expr.let_ {
                                      sig := [i32, i32], code := OpCode.and i32,
                                      args := (Arg.var ld_4, Arg.imm 2147483647, ()) } fun p_34 =>
                                    tarjanDfsNbAst hp h0 Js.fst p.fst p_23.fst p.snd.snd.fst
                                      p.snd.snd.snd.fst ld p_34.fst)))
                            (Expr.let_ {
                                sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var ld, ()) } fun p_25 =>
                              Expr.let_ {
                                sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_25.fst, Arg.imm 4, ()) } fun p_26 =>
                              Expr.let_ {
                                sig := [i64, i64], code := OpCode.add i64,
                                args :=
                                  (Arg.var h0.tarjan_reach, Arg.var p_26.fst, ()) } fun p_27 =>
                              Expr.load i32 (Arg.var p_27.fst) fun ld_4 =>
                              Expr.let_ {
                                sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_23.fst, Arg.imm 1, ()) } fun p_28 =>
                              Expr.group
                                (fun (_ : Tup Cont [[i64]]) =>
                                  Blocks.cons
                                    (fun (p_29 : Tup Val [i64]) =>
                                      Expr.let_ {
                                        sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p_28.fst, Arg.var p_29.fst, ()) }
                                        fun p_30 =>
                                      Expr.let_ {
                                        sig := [i64, i64], code := OpCode.sub i64,
                                        args := (Arg.var p.snd.snd.snd.fst, Arg.imm 1, ()) }
                                        fun p_31 =>
                                      tarjanDfsPopAst hp h0 Js.fst root reached p.fst p_30.fst
                                        p.snd.snd.fst p_31.fst ld ld_4)
                                    Blocks.nil)
                                (fun Js =>
                                  Expr.let_ {
                                    sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                                    args := (Arg.var ld_3, Arg.imm 0, ()) } fun p =>
                                  Expr.jnz (Arg.var p.fst)
                                    (Expr.let_ {
                                        sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var ld_3, ()) } fun p =>
                                      Expr.let_ {
                                        sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p.fst, Arg.imm 31, ()) } fun p =>
                                      Expr.let_ {
                                        sig := [i32], code := OpCode.sext 32 64,
                                        args := (Arg.imm 5, ()) } fun p_29 =>
                                      Expr.let_ {
                                        sig := [i64, i64], code := OpCode.lshr i64,
                                        args := (Arg.var p.fst, Arg.var p_29.fst, ()) } fun p =>
                                      Expr.jump Js.fst (Arg.var p.fst, ()))
                                    (Expr.jump Js.fst (Arg.imm 0, ())))))
                        Blocks.nil)
                    (fun Js =>
                      Expr.let_ {
                        sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                        args := (Arg.var ld_1, Arg.imm 0, ()) } fun p_23 =>
                      Expr.jnz (Arg.var p_23.fst)
                        (Expr.let_ {
                            sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p =>
                          Expr.group
                            (fun (_ : Tup Cont [[i64]]) =>
                              Blocks.cons
                                (fun (p_24 : Tup Val [i64]) =>
                                  Expr.let_ {
                                    sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p.fst, Arg.var p_24.fst, ()) } fun p =>
                                  Expr.jump Js.fst (Arg.var p.fst, ()))
                                Blocks.nil)
                            (fun Js =>
                              Expr.let_ {
                                sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                                args := (Arg.var ld_3, Arg.imm 0, ()) } fun p =>
                              Expr.jnz (Arg.var p.fst)
                                (Expr.let_ {
                                    sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var ld_3, ()) } fun p =>
                                  Expr.let_ {
                                    sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p.fst, Arg.imm 31, ()) } fun p =>
                                  Expr.let_ {
                                    sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 5, ()) } fun p_24 =>
                                  Expr.let_ {
                                    sig := [i64, i64], code := OpCode.lshr i64,
                                    args := (Arg.var p.fst, Arg.var p_24.fst, ()) } fun p =>
                                  Expr.jump Js.fst (Arg.var p.fst, ()))
                                (Expr.jump Js.fst (Arg.imm 0, ()))))
                        (Expr.jump Js.fst (Arg.var p.snd.fst, ()))))
                (Expr.jump Jskip (Arg.var p.fst, Arg.var p.snd.fst, ())))
            (Expr.jump Jskip (Arg.var p.fst, Arg.var p.snd.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst
      (Arg.var (reached + 1#32), Arg.var s_ticks, Arg.imm false, Arg.imm 1, ())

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
    dsimp only [TarjanSccOpen] at hm3
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hdsp_pos : 0 < dsp.toNat := BitVec.lt_def.mp (by assumption : 0#64 < dsp)
          have hinc30 : h3.inconsistent = 0#64 := by assumption
          obtain ⟨rfl, hd3, _⟩ := hpd.dfs hinc30
          have hdsp_sub : (dsp - 1#64).toNat = dsp.toNat - 1 := tarjan_u64_sub1_toNat hdsp_pos
          have hdsp_le : dsp.toNat ≤ 2 * h0.cur_vars.toNat :=
            Nat.le_trans hd3.dsp_le (Nat.le_trans hd3.top_le hd3.reached_le)
          have hdsp_i : ((dsp - 1#64) * 4#64).toNat / 4 = dsp.toNat - 1 := by
            rw [bv64_mul4_div4 _ (by rw [hdsp_sub]; omega), hdsp_sub]
          have hlt_stk2 : dsp.toNat - 1 < vs3.work_stk2.length := by omega
          let lit := vs3.work_stk2[dsp.toNat - 1]'hlt_stk2
          have hlit_get : lit = vs3.work_stk2[dsp.toNat - 1]?.getD 0#32 := by
            simp only [lit, List.getElem?_eq_getElem hlt_stk2, Option.getD_some]
          have hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat := by
            have := hd3.dv_lt (i := dsp.toNat - 1) (by omega); rwa [← hlit_get] at this
          have hnl_nat : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by
            rw [BitVec.toNat_xor]; rfl
          have hnl_lt : lit.toNat ^^^ 1 < 2 * h0.cur_vars.toNat := tarjan_xor1_lt hlit_lt
          have hshl : (BitVec.setWidth 64 (lit ^^^ 1#32) <<< BitVec.signExtend 64 1#32).toNat =
              2 * (lit.toNat ^^^ 1) := by grind
          have hshl1 : ((BitVec.setWidth 64 (lit ^^^ 1#32) <<< BitVec.signExtend 64 1#32) +
              1#64).toNat = 2 * (lit.toNat ^^^ 1) + 1 := by grind
          have hpos_get : vs3.wsort[dsp.toNat - 1]'(by omega) =
              vs3.wsort[dsp.toNat - 1]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          let pos32 := vs3.wsort[dsp.toNat - 1]'(by omega)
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
          have hdm : (2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              dsp.toNat - 1 := by have := dsp.isLt; omega
          have hlit_dm : vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
              2 ^ 64 / 4]'(by rw [hdm]; omega) = lit := getElem_congr_idx _ _ hdm
          have hpos_dm : vs3.wsort[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
              2 ^ 64 / 4]'(by rw [hdm]; omega) = pos32 := getElem_congr_idx _ _ hdm
          have hlit_i4 : vs3.work_stk2[((dsp - 1#64) * 4#64).toNat / 4]'(by
              rw [hdsp_i]; omega) = lit := getElem_congr_idx _ _ hdsp_i
          have hpos_i4 : vs3.wsort[((dsp - 1#64) * 4#64).toNat / 4]'(by
              rw [hdsp_i]; omega) = pos32 := getElem_congr_idx _ _ hdsp_i
          have hsz_dm : vs3.watch_vec[((BitVec.setWidth 64 (vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64 +
                dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hdm]; omega) ^^^ 1#32) <<<
                BitVec.signExtend 64 1#32) + 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                  rw [hlit_dm, hshl1]; omega) =
              vs3.watch_vec[2 * (lit.toNat ^^^ 1) + 1]'(by omega) :=
            getElem_congr_idx _ _ (by rw [hlit_dm, hshl1]; omega)
          have hoff_dm : vs3.watch_vec[(BitVec.setWidth 64 (vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64 +
                dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hdm]; omega) ^^^ 1#32) <<<
                BitVec.signExtend 64 1#32).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                  rw [hlit_dm, hshl]; omega) =
              vs3.watch_vec[2 * (lit.toNat ^^^ 1)]'(by omega) :=
            getElem_congr_idx _ _ (by rw [hlit_dm, hshl]; omega)
          sym =>
            fsteps_nogrp
            ftactic =>
             refine wp_join_group (ts := [i64]) (fun _ m => m = m3) ?_ ?_
             ·
              rintro _ ⟨st1, ⟨⟩⟩ m hm_eq
              subst hm_eq; rw [Blocks.get_here]; dsimp only
              sym => {
              fsteps_nogrp
              · ftactic =>
                rename_i _ pk_dp pk_dp_h _ hm4
                have hpos_lt : pos32.toNat < watchSize vs0.watch_vec (lit.toNat ^^^ 1) := by
                  rw [← hsz_eq]
                  have hlt : (vs3.wsort[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hdm]; omega)).toNat <
                    (vs3.watch_vec[((BitVec.setWidth 64 (vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64 +
                      dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hdm]; omega) ^^^
                      1#32) <<< BitVec.signExtend 64 1#32) + 1#64).toNat * (4 % 2 ^ 64) %
                      2 ^ 64 / 4]'(by rw [hlit_dm, hshl1]; omega)).toNat := by assumption
                  simpa only [hpos_dm, hsz_dm] using hlt
                have hidx_lt : watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat <
                    vs3.watch_stk.length := by omega
                have hflag0 : (vs0.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
                    pos32.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
                  rw [← hd3.wstk_eq, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
                  have hidx_w : ((vs3.watch_vec[(BitVec.setWidth 64 (vs3.work_stk2[(2 ^ 64 - 1 %
                      2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                        rw [hdm]; omega) ^^^ 1#32) <<< BitVec.signExtend 64 1#32).toNat *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hlit_dm, hshl]; omega)).toNat +
                    (vs3.wsort[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                      2 ^ 64 / 4]'(by rw [hdm]; omega)).toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                      2 ^ 64 / 4 = watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat := by
                    rw [hoff_dm, hpos_dm, hoff_eq]; omega
                  have hz : vs3.watch_stk[((vs3.watch_vec[(BitVec.setWidth 64 (vs3.work_stk2[(2 ^ 64
                      - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                        rw [hdm]; omega) ^^^ 1#32) <<< BitVec.signExtend 64 1#32).toNat *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hlit_dm, hshl]; omega)).toNat +
                    (vs3.wsort[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                      2 ^ 64 / 4]'(by rw [hdm]; omega)).toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                      2 ^ 64 / 4]'(by rw [hidx_w]; exact hidx_lt) &&& 2147483648#32 = 0#32 := by
                    assumption
                  have hw := getElem_congr_idx (xs := vs3.watch_stk)
                    (by rw [hidx_w]; exact hidx_lt) hidx_lt hidx_w
                  simpa only [hw] using hz
                have hp2 : (pos32 + 2#32).toNat = pos32.toNat + 2 := bv32_add2_toNat (by omega)
                obtain ⟨hd4, hm4_lt⟩ := tarjan_nb_slice_prep hb0 hd3 hdsp_pos hlit_get
                  hpos_get hpos_lt hflag0 hp2
                have hpk_dp : pk_dp = vs3.wsort.set (dsp.toNat - 1) (pos32 + 2#32) := by
                  rw [pk_dp_h, hpos_i4, hdsp_i]
                subst hpk_dp; clear pk_dp_h hm3
                exact hJ3 _ (rch, st1, failb, dsp, ()) _ hm4_lt
                  ⟨h3, _, ⟨hd4.toBase, fun _ => ⟨rfl, hd4, fun h => by omega⟩⟩,
                   by framecalc using hm4⟩
              · ftactic =>
                rename_i m3a pk_dp pk_dp_h _ hm3a
                have hpos_lt : pos32.toNat < watchSize vs0.watch_vec (lit.toNat ^^^ 1) := by
                  rw [← hsz_eq]
                  have hlt : (vs3.wsort[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hdm]; omega)).toNat <
                    (vs3.watch_vec[((BitVec.setWidth 64 (vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64 +
                      dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hdm]; omega) ^^^
                      1#32) <<< BitVec.signExtend 64 1#32) + 1#64).toNat * (4 % 2 ^ 64) %
                      2 ^ 64 / 4]'(by rw [hlit_dm, hshl1]; omega)).toNat := by assumption
                  simpa only [hpos_dm, hsz_dm] using hlt
                have hidx_lt : watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat <
                    vs3.watch_stk.length := by omega
                have hidx_w : ((vs3.watch_vec[(BitVec.setWidth 64 (vs3.work_stk2[(2 ^ 64 - 1 %
                    2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                      rw [hdm]; omega) ^^^ 1#32) <<< BitVec.signExtend 64 1#32).toNat *
                    (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hlit_dm, hshl]; omega)).toNat +
                  (vs3.wsort[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                    2 ^ 64 / 4]'(by rw [hdm]; omega)).toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                    2 ^ 64 / 4 = watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat := by
                  rw [hoff_dm, hpos_dm, hoff_eq]; omega
                have hflag1 : (vs0.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
                    pos32.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
                  rw [← hd3.wstk_eq, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
                  have hnz : vs3.watch_stk[((vs3.watch_vec[(BitVec.setWidth 64
                      (vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                        2 ^ 64 / 4]'(by rw [hdm]; omega) ^^^ 1#32) <<<
                      BitVec.signExtend 64 1#32).toNat *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hlit_dm, hshl]; omega)).toNat +
                    (vs3.wsort[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                      2 ^ 64 / 4]'(by rw [hdm]; omega)).toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                      2 ^ 64 / 4]'(by rw [hidx_w]; exact hidx_lt) &&& 2147483648#32 ≠ 0#32 := by
                    assumption
                  have hw := getElem_congr_idx (xs := vs3.watch_stk)
                    (by rw [hidx_w]; exact hidx_lt) hidx_lt hidx_w
                  simpa only [hw] using hnz
                have hp1 : (pos32 + 1#32).toNat = pos32.toNat + 1 := bv32_add1_bv_toNat (by omega)
                obtain ⟨w0, hw0_eq, hot_lt, hbins_ot, hskip_ok, hslc_b1⟩ :=
                  tarjan_bin_slice_prep hb0 hd3 hdsp_pos hlit_get hpos_get hpos_lt hflag1 hp1
                have hpk_dp : pk_dp = vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32) := by
                  rw [pk_dp_h, hpos_i4, hdsp_i]
                subst hpk_dp; clear pk_dp_h hm3
                have hw0_at : vs3.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
                    pos32.toNat]'hidx_lt = w0 := by
                  rw [← hd3.wstk_eq, List.getElem?_eq_getElem hidx_lt] at hw0_eq
                  exact Option.some.inj hw0_eq
                have hshl_1 : (BitVec.setWidth 64 (lit ^^^ 1#32) <<< (1 : Nat)).toNat =
                    2 * (lit.toNat ^^^ 1) := by grind
                have hidx_f : ((BitVec.setWidth 64 (vs3.watch_vec[(BitVec.setWidth 64
                      (vs3.work_stk2[((dsp - 1#64) * 4#64).toNat / 4]'(by
                        rw [hdsp_i]; omega) ^^^ 1#32) <<< (1 : Nat) *
                      4#64).toNat / 4]'(by
                        rw [hlit_i4, bv64_mul4_div4 _ (by rw [hshl_1]; omega), hshl_1]; omega)) +
                    BitVec.setWidth 64 (vs3.wsort[((dsp - 1#64) * 4#64).toNat / 4]'(by
                      rw [hdsp_i]; omega))) * 4#64).toNat / 4 =
                    watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat := by
                  have ho : vs3.watch_vec[(BitVec.setWidth 64
                        (vs3.work_stk2[((dsp - 1#64) * 4#64).toNat / 4]'(by
                          rw [hdsp_i]; omega) ^^^ 1#32) <<< (1 : Nat) *
                        4#64).toNat / 4]'(by
                          rw [hlit_i4, bv64_mul4_div4 _ (by rw [hshl_1]; omega), hshl_1]; omega) =
                      vs3.watch_vec[2 * (lit.toNat ^^^ 1)]'(by omega) :=
                    getElem_congr_idx _ _ (by
                      rw [hlit_i4, bv64_mul4_div4 _ (by rw [hshl_1]; omega), hshl_1])
                  rw [ho, hpos_i4]; grind
                have hw0_get : vs3.watch_stk[((BitVec.setWidth 64 (vs3.watch_vec[(BitVec.setWidth 64
                      (vs3.work_stk2[((dsp - 1#64) * 4#64).toNat / 4]'(by
                        rw [hdsp_i]; omega) ^^^ 1#32) <<< (1 : Nat) *
                      4#64).toNat / 4]'(by
                        rw [hlit_i4, bv64_mul4_div4 _ (by rw [hshl_1]; omega), hshl_1]; omega)) +
                    BitVec.setWidth 64 (vs3.wsort[((dsp - 1#64) * 4#64).toNat / 4]'(by
                      rw [hdsp_i]; omega))) * 4#64).toNat / 4]'(by
                        rw [hidx_f]; exact hidx_lt) = w0 :=
                  (getElem_congr_idx _ hidx_lt hidx_f).trans hw0_at
                have hm3a_o : TarjanSccOpen F hp h0 h3
                    { vs3 with wsort := vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32) } R m3a := by
                  unfold TarjanSccOpen; framecalc using hm3a
                have hNb := tarjan_dfs_nb_wp (Γ := Γ) (Q := Q) (X := X) (s_ticks := st1)
                  (failb := failb) hb0 hnl_eq hdsp_pos
                  ⟨hwat0, hd3, hlit_get, hpos_get, hp1, hot_lt, hbins_ot, hskip_ok, hslc_b1⟩
                  hm3a_o hJ3
                exact (congr (congrArg (fun a b =>
                    wp Γ Q X (tarjanDfsNbAst hp h0 J3 rch st1 failb dsp a b) m3a) hlit_i4)
                  (congrArg (· &&& 0x7FFFFFFF#32) hw0_get)).mpr hNb
              · ftactic =>
                have hpos_ge : watchSize vs0.watch_vec (lit.toNat ^^^ 1) ≤
                    (vs3.wsort[dsp.toNat - 1]?.getD 0#32).toNat := by
                  rw [← hpos_get, ← hsz_eq]
                  have hnl : ¬ (vs3.wsort[(2 ^ 64 - 1 % 2 ^ 64 + dsp.toNat) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hdm]; omega)).toNat <
                    (vs3.watch_vec[((BitVec.setWidth 64 (vs3.work_stk2[(2 ^ 64 - 1 % 2 ^ 64 +
                      dsp.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hdm]; omega) ^^^
                      1#32) <<< BitVec.signExtend 64 1#32) + 1#64).toNat * (4 % 2 ^ 64) %
                      2 ^ 64 / 4]'(by rw [hlit_dm, hshl1]; omega)).toNat := by assumption
                  exact Nat.le_of_not_lt (by simpa only [hpos_dm, hsz_dm] using hnl)
                have hrlit_eq : vs3.tarjan_reach[lit.toNat]'(by omega) =
                    vs3.tarjan_reach[lit.toNat]?.getD 0#32 := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                have htrc_i : vs3.tarjan_reach[(vs3.work_stk2[((dsp - 1#64) * 4#64).toNat / 4]'(by
                    rw [hdsp_i]; omega)).toNat]'(by rw [hlit_i4]; omega) =
                    vs3.tarjan_reach[lit.toNat]'(by omega) :=
                  getElem_congr_idx _ _ (congrArg BitVec.toNat hlit_i4)
                refine wp_join_group (ts := [i64]) (fun _ m' => m' = m) ?_ ?_
                · rintro _ ⟨st_d, ⟨⟩⟩ m' hm'_eq
                  subst hm'_eq; rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [htrc_i, hlit_i4]
                      exact tarjan_dfs_pop_wp (s_ticks := st1 + 1#64 + st_d) hF hPop hb0 hPw
                        hdsp_pos hdsp_sub hrt_lt hr1
                        ⟨hwat0, hd3, hlit_get, hrlit_eq, hpos_ge⟩ hm3 hJ3
                · intro _ _
                  sym =>
                    fsteps_nogrp
                    · ftactic => rfl
                    · ftactic => rfl
              }
             ·
              intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_group (ts := [i64]) (fun _ m => m = m3) ?_ ?_
                    · rintro _ ⟨_, ⟨⟩⟩ m hm_eq
                      subst hm_eq; rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        ftactic => rfl
                    · intro _ _
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic => rfl
                · ftactic => rfl
      · ftactic =>
          have hne : h3.inconsistent ≠ 0#64 := by assumption
          exact ⟨h3, vs3, hpd.base, fun h0' => absurd h0' hne, hm3⟩
      · ftactic =>
          have hdsp0 : dsp.toNat = 0 := by
            have hc : ¬ 0#64 < dsp := by assumption
            have hle := Nat.le_of_not_lt fun h => hc (BitVec.lt_def.mpr h)
            simpa using hle
          refine ⟨h3, vs3, hpd.base, fun h30 => ?_, hm3⟩
          obtain ⟨_, hd3, htop3⟩ := hpd.dfs h30
          exact ⟨htop3 hdsp0, hd3.reset_empty (htop3 hdsp0)⟩
  · intro _ hJ3
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ3 _ (reached + 1#32, s_ticks, false, 1#64, ()) _ ⟨h_init, vs_init,
          ⟨hd_init.toBase, fun _ =>
            ⟨rfl, by simpa only [hr1, show (1#64).toNat = 1 from rfl] using hd_init,
             fun h => by simp at h⟩⟩, hm_init⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute

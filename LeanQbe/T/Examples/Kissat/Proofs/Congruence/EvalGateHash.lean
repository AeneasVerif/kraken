/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_and
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_xor
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Hash-Table Probe, Match & Equivalence-Fold WP (`EvalGateHash`)

Proves `ev_hash_wp` for `evHashExpr` (the 128-probe hash-table lookup, AND/XOR/ITE
structural matching, equivalence folding, and slot insertion block of
`kissat_congruence_eval_gate`). Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private abbrev EvHashP (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64) (tmp0 : List (BitVec 32))
    (lhs' : BitVec 32) (R : Mem 64 → Prop) :
    Tup Val [.bool, i32] → Mem 64 → Prop :=
  fun (matched, mlhs, ()) mm => ∃ hm vs_m, vs_m.tmp_lits = tmp0 ∧
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hm vs0 vs_m ∧
    (matched = true → mlhs.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) lhs'.toNat mlhs.toNat) ∧
    EvHeap hm hp vs_m R mm

private def evHashIteAst {V : Ty → Type} {L : List Ty → Type}
    (ld1 ld3 ld5 : V i64) (ld75 ld67 r85 : V i32) (J89 : L [.bool, i32]) : Expr V L [i64] :=
  evL2 (.and i32) (.var ld75) (.imm 255) fun v91 =>
  evCmp32 .eq (.var v91) (.imm 3) fun v92 => .jnz (.var v92) (
  .let_ ⟨.zext 32 64, (.var ld67, ())⟩ fun (v93, ()) =>
  evL2 (.add i64) (.var v93) (.imm 2) fun v94 => evL2 (.mul i64) (.var v94) (.imm 4) fun v95 =>
  evL2 (.add i64) (.var ld1) (.var v95) fun v96 => .load i32 (.var v96) fun ld97 =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var ld97, ())) fun (r98, ()) =>
  .let_ ⟨.zext 32 64, (.var ld67, ())⟩ fun (v99, ()) =>
  evL2 (.add i64) (.var v99) (.imm 3) fun v100 => evL2 (.mul i64) (.var v100) (.imm 4) fun v101 =>
  evL2 (.add i64) (.var ld1) (.var v101) fun v102 => .load i32 (.var v102) fun ld103 =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var ld103, ())) fun (r104, ()) =>
  .let_ ⟨.zext 32 64, (.var ld67, ())⟩ fun (v105, ()) =>
  evL2 (.add i64) (.var v105) (.imm 4) fun v106 =>
  evL2 (.mul i64) (.var v106) (.imm 4) fun v107 =>
  evL2 (.add i64) (.var ld1) (.var v107) fun v108 => .load i32 (.var v108) fun ld109 =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var ld109, ())) fun (r110, ()) =>
  .group (sig := [[i32, i32, i32]]) (fun (_J111, ()) => .cons (fun (p112, (p113, (p114, ()))) =>
  .group (sig := [[i32, i32, i32]]) (fun (_J115, ()) => .cons (fun (p116, (p117, (p118, ()))) =>
  .group (sig := [[.bool]]) (fun (_J119, ()) => .cons (fun (p120, ()) =>
  .jump J89 (.var p120, (.var p116, ())) ) .nil) fun (J119, ()) => evLdK32 ld5 0 fun ld123 =>
  evCmp32 .eq (.var p112) (.var ld123) fun v124 => .jnz (.var v124) ( evLdK32 ld5 1 fun ld128 =>
  evCmp32 .eq (.var p117) (.var ld128) fun v129 => .jnz (.var v129) ( evLdK32 ld5 2 fun ld133 =>
  evCmp32 .eq (.var p118) (.var ld133) fun v134 => .jnz (.var v134) ( .jump J119 (.imm true, ())
  ) ( .jump J119 (.imm false, ()) ) ) ( .jump J119 (.imm false, ()) ) ) (
  .jump J119 (.imm false, ()) ) ) .nil) fun (J115, ()) =>
  evL2 (.and i32) (.var p113) (.imm 1) fun v116 => evCmp32 .ne (.var v116) (.imm 0) fun v117 =>
  .jnz (.var v117) ( evL2 (.xor i32) (.var r85) (.imm 1) fun v118 =>
  evL2 (.xor i32) (.var p113) (.imm 1) fun v119 =>
  evL2 (.xor i32) (.var p114) (.imm 1) fun v120 =>
  .jump J115 (.var v118, (.var v119, (.var v120, ()))) ) (
  .jump J115 (.var r85, (.var p113, (.var p114, ()))) ) ) .nil) fun (J111, ()) =>
  evL2 (.and i32) (.var r98) (.imm 1) fun v112 => evCmp32 .ne (.var v112) (.imm 0) fun v113 =>
  .jnz (.var v113) ( evL2 (.xor i32) (.var r98) (.imm 1) fun v114 =>
  .jump J111 (.var v114, (.var r110, (.var r104, ()))) ) (
  .jump J111 (.var r98, (.var r104, (.var r110, ()))) ) ) (
  .jump J89 (.imm false, (.var r85, ())) )

private def evHashMatchAst {V : Ty → Type} {L : List Ty → Type}
    (h ld1 ld3 ld5 : V i64) (p40 ld67 p41 ld75 r85 : V i32)
    (J85 : L [.bool, i32]) : Expr V L [i64] :=
  evCmp32 .eq (.var p40) (.imm 0) fun v86 => .jnz (.var v86) (
  .call "kissat_congruence_match_and" (as := [i64, i32, i32]) (bs := [.bool])
    (.var h, (.var ld67, (.var p41, ()))) fun (r87, ()) => .jump J85 (.var r87, (.var r85, ())) ) (
  .group (sig := [[.bool, i32]]) (fun (_J87, ()) => .cons (fun (p88, (p89, ())) =>
  .jump J85 (.var p88, (.var p89, ())) ) .nil) fun (J87, ()) =>
  evCmp32 .eq (.var p40) (.imm 1) fun v88 => .jnz (.var v88) (
  .call "kissat_congruence_match_xor" (as := [i64, i32, i32]) (bs := [i32])
    (.var h, (.var ld67, (.var p41, ()))) fun (r89, ()) =>
  .group (sig := [[.bool, i32]]) (fun (_J90, ()) => .cons (fun (p91, (p92, ())) =>
  .jump J87 (.var p91, (.var p92, ())) ) .nil) fun (J90, ()) =>
  evCmp32 .ne (.var r89) (.imm 4294967295) fun v91 => .jnz (.var v91) (
  .jump J90 (.imm true, (.var r89, ())) ) ( .jump J90 (.imm false, (.var r85, ())) ) ) (
  .group (sig := [[.bool, i32]]) (fun (_J89, ()) => .cons (fun (p90, (p91, ())) =>
  .jump J87 (.var p90, (.var p91, ())) ) .nil) fun (J89, ()) =>
  evCmp32 .eq (.var p40) (.imm 2) fun v90 => .jnz (.var v90)
    (evHashIteAst ld1 ld3 ld5 ld75 ld67 r85 J89)
    ( .jump J89 (.imm false, (.var r85, ())) ) ) )

private def evHashEquivAst {V : Ty → Type} {L : List Ty → Type}
    (h ctrl_off ld3 p60 p61 : V i64) (p62 : V .bool)
    (next_ep p38 p87 : V i32) (p43 : V .bool)
    (J58 : L [.bool, .bool, i64, i64, .bool]) : Expr V L [i64] :=
  .call "kissat_congruence_equiv_fold" (as := [i64, i32, i32, i32]) (bs := [i64])
    (.var h, (.var p38, (.var p87, (.var next_ep, ())))) fun (r88, ()) =>
  evCmp64 .eq (.var r88) (.imm 2) fun v89 => .jnz (.var v89) ( .ret (.imm 2, ()) ) (
  .group (sig := [[.bool]]) (fun (_J90, ()) => .cons (fun (p91, ()) =>
  .jump J58 (.var p91, (.imm false, (.var p60, (.var p61, (.var p62, ()))))) ) .nil)
    fun (J90, ()) =>
  evCmp64 .eq (.var r88) (.imm 1) fun v91 => .jnz (.var v91) (
  evL2 (.lshr i32) (.var p38) (.imm 1) fun v92 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var v92, ()))) fun () =>
  evL2 (.lshr i32) (.var p87) (.imm 1) fun v93 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var v93, ()))) fun () =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var p38, ())) fun (r94, ()) =>
  evL2 (.lshr i32) (.var r94) (.imm 1) fun v95 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var v95, ()))) fun () =>
  .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
    (.var ld3, (.var p87, ())) fun (r96, ()) =>
  evL2 (.lshr i32) (.var r96) (.imm 1) fun v97 =>
  .call "kissat_congruence_enqueue_var" (as := [i64, i64, i32]) (bs := [])
    (.var h, (.var ctrl_off, (.var v97, ()))) fun () =>
  .jump J90 (.imm true, ()) ) ( .jump J90 (.var p43, ()) ) )

private theorem ev_pack_match_and {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' : List (BitVec 32)} {lm' : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congMatchAndArrs ((vs.set .repr repr').set .lit_mark lm') ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ congMatchAndArrs)) vs ⋆ R)) m) :
    EvHeap h hp ((vs.set .repr repr').set .lit_mark lm') R m := by
  have h1 := ev_overlay_heap congMatchAndArrs_sub_evalGate congMatchAndArrs_nodup rfl hm
  dsimp only [EvHeap] at h1 ⊢
  have heq : ArrSet h congEvalGateArrs
      (cgOverlay congMatchAndArrs ((vs.set .repr repr').set .lit_mark lm') vs) =
      ArrSet h congEvalGateArrs ((vs.set .repr repr').set .lit_mark lm') :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ congMatchAndArrs
      · exact cgOverlay_mem ha
      · have hnr : a ≠ .repr := fun he => ha (he ▸ by decide)
        have hnl : a ≠ .lit_mark := fun he => ha (he ▸ by decide)
        rw [cgOverlay_not_mem ha, ArrVals.get_set_ne _ hnl lm', ArrVals.get_set_ne _ hnr repr']
  rwa [heq] at h1

private theorem ev_pack_match_xor {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' mclr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congMatchXorArrs ((vs.set .repr repr').set .min_clr mclr') ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ congMatchXorArrs)) vs ⋆ R)) m) :
    EvHeap h hp ((vs.set .repr repr').set .min_clr mclr') R m := by
  have h1 := ev_overlay_heap congMatchXorArrs_sub_evalGate congMatchXorArrs_nodup rfl hm
  dsimp only [EvHeap] at h1 ⊢
  have heq : ArrSet h congEvalGateArrs
      (cgOverlay congMatchXorArrs ((vs.set .repr repr').set .min_clr mclr') vs) =
      ArrSet h congEvalGateArrs ((vs.set .repr repr').set .min_clr mclr') :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ congMatchXorArrs
      · exact cgOverlay_mem ha
      · have hnr : a ≠ .repr := fun he => ha (he ▸ by decide)
        have hnm : a ≠ .min_clr := fun he => ha (he ▸ by decide)
        rw [cgOverlay_not_mem ha, ArrVals.get_set_ne _ hnm mclr', ArrVals.get_set_ne _ hnr repr']
  rwa [heq] at h1

private theorem ev_scr_ent_lt {scr : List (BitVec 32)} {g_len : Nat} {ent : BitVec 32}
    (k : Nat) (hk : ent.toNat + k < g_len) (hg : g_len ≤ scr.length)
    (_hcap : scr.length < 2 ^ 32) :
    (ent.setWidth 64 + BitVec.ofNat 64 k).toNat < scr.length := by
  bv_omega

private theorem ev_scr_ent_get_self {scr : List (BitVec 32)} {g_len : Nat} {ent v : BitVec 32}
    (k : Nat) (hk : ent.toNat + k < g_len) (hg : g_len ≤ scr.length)
    (hget : scr[ent.toNat + k]? = some v)
    (harr : (ent.setWidth 64 + BitVec.ofNat 64 k).toNat < scr.length)
    (_hcap : scr.length < 2 ^ 32) :
    scr[(ent.setWidth 64 + BitVec.ofNat 64 k).toNat]'harr = v := by
  have h1 : (ent.setWidth 64 + BitVec.ofNat 64 k).toNat = ent.toNat + k := by bv_omega
  rw [← h1, List.getElem?_eq_getElem harr] at hget
  exact Option.some.inj hget

private theorem ev_find_prep {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (array (t := i32) h.repr vs.repr ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m := by
  have hm_rp := ev_carve_single_heap (a := .repr) (by decide) hm
  change (Eq (h.At hp) ⋆ array (t := i32) h.repr vs.repr ⋆
    (ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m at hm_rp
  framecalc using hm_rp

private theorem ev_find_pack {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.repr repr' ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .repr repr') R m :=
  ev_set_single_heap (a := .repr) (by decide) rfl (v := repr') (by
    change (Eq (h.At hp) ⋆ array (t := i32) h.repr ((vs.set .repr repr').get .repr) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m
    rw [show (vs.set .repr repr').get .repr = repr' from ArrVals.get_set_self vs .repr repr']
    framecalc)

private theorem ev_hash_ite_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hm0 : FullHdr} {vs0 vsm0 : ArrVals} {hp : BitVec 64} {m0 : Mem 64}
    {ent lhs' r85 emword elhs : BitVec 32} {tmp0 : List (BitVec 32)}
    {J89 : Cont [.bool, i32]} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hem_tag : emword >>> 28 = 2#32) (he0 : vsm0.scratch_buf[ent.toNat]? = some elhs)
    (he1 : vsm0.scratch_buf[ent.toNat + 1]? = some emword)
    (hg_sc : g_len ≤ hm0.scratch_cap.toNat)
    (hent_gate : CongGateAt maxA F_cur h0.cur_vars.toNat vsm0.scratch_buf g_len ent.toNat)
    (hr85_lt : r85.toNat < 2 * h0.cur_vars.toNat)
    (he85_eqv : LitEquiv (cnfOfClauses F_cur) elhs.toNat r85.toNat)
    (htmp_0 : vsm0.tmp_lits = tmp0)
    (hite_s : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs'.toNat =
      if evalLitVal α (tmp0[0]?.getD 0#32).toNat
      then evalLitVal α (tmp0[1]?.getD 0#32).toNat
      else evalLitVal α (tmp0[2]?.getD 0#32).toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hm0 vs0 vsm0)
    (hm0_mem : EvHeap hm0 hp vsm0 R m0)
    (hJ89 : ∀ xs mj, EvHashP maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 vs0 hp
      tmp0 lhs' R xs mj → J89 xs mj) :
    wp Γ Q X (evHashIteAst hm0.scratch_buf hm0.repr hm0.tmp_lits emword ent r85 J89) m0 := by
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hcv := hok0.1.hdr.cur_vars
  have hcv_le : hm0.cur_vars.toNat ≤ hm0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have hsc_len : vsm0.scratch_buf.length = hm0.scratch_cap.toNat :=
    hok0.1.arr_lens .scratch_buf (by decide)
  have htmp_len : vsm0.tmp_lits.length = hm0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hite_e := ev_gate_tag2_ite (hcv ▸ hent_gate) he0 he1 hem_tag
  have ⟨_, mw, _, hm1, _, hbd, har_str, har_cv_ite, _, _, herhs, _⟩ := hent_gate
  rcases Option.some.inj (hm1.symm.trans he1) with rfl
  have hite_cv : 3 ≤ h0.cur_vars.toNat := by rw [hite_e.1] at har_cv_ite; exact har_cv_ite
  have hgn_bd : ent.toNat + 5 ≤ g_len := by
    rw [hite_e.1] at har_str; omega
  obtain ⟨er0, her0_get, her0_lt⟩ := herhs 0 (by rw [hite_e.1]; decide)
  obtain ⟨er1, her1_get, her1_lt⟩ := herhs 1 (by rw [hite_e.1]; decide)
  obtain ⟨er2, her2_get, her2_lt⟩ := herhs 2 (by rw [hite_e.1]; decide)
  have hg_sc' : g_len ≤ vsm0.scratch_buf.length := by rw [hsc_len]; exact hg_sc
  have he2_arr : ent.toNat + 2 < vsm0.scratch_buf.length := by omega
  have he3_arr : ent.toNat + 3 < vsm0.scratch_buf.length := by omega
  have he4_arr : ent.toNat + 4 < vsm0.scratch_buf.length := by omega
  have h0v : vsm0.scratch_buf[ent.toNat + 2] = er0 :=
    Option.some.inj ((List.getElem?_eq_getElem he2_arr).symm.trans her0_get)
  have h1v : vsm0.scratch_buf[ent.toNat + 3] = er1 :=
    Option.some.inj ((List.getElem?_eq_getElem he3_arr).symm.trans her1_get)
  have h2v : vsm0.scratch_buf[ent.toNat + 4] = er2 :=
    Option.some.inj ((List.getElem?_eq_getElem he4_arr).symm.trans her2_get)
  unfold evHashIteAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hm_scr := ev_carve_single_heap (a := .scratch_buf) (by decide) hm0_mem
        clear hm0_mem
        change (Eq (hm0.At hp) ⋆ array (t := i32) hm0.scratch_buf vsm0.scratch_buf ⋆
          (ArrSet hm0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsm0 ⋆ R)) m0 at hm_scr
        sym =>
          fsteps_nogrp
          ftactic =>
            have hm_p0 := ev_pack_single_heap (a := .scratch_buf) (by decide)
              (by simpa only [arrAtom] using hm_scr)
            clear hm_scr
            c0_hcall hFind
            refine ⟨F_cur, 2 * hm0.cur_vars.toNat, vsm0.repr, _, hok0.1.repr_inv,
              (by rw [h0v]; exact hcv ▸ her0_lt), ev_find_prep hm_p0, ?_⟩
            intro ec repra ma hrla hrepra _ _ hec_eqv hma
            have hma_p := ev_find_pack hma
            have hoka := evCoreOk_repr hok0 (hrla.trans (hok0.1.arr_lens .repr (by decide))) hrepra
            have hm_sc1 := ev_carve_single_heap (a := .scratch_buf) (by decide) hma_p
            clear hma hma_p
            change (Eq (hm0.At hp) ⋆ array (t := i32) hm0.scratch_buf vsm0.scratch_buf ⋆
              (ArrSet hm0 (congEvalGateArrs.filter (· ≠ .scratch_buf))
                (vsm0.set .repr repra) ⋆ R)) ma at hm_sc1
            sym =>
              fsteps_nogrp
              ftactic =>
                have hget1 : (vsm0.set .repr repra).get .scratch_buf = vsm0.scratch_buf :=
                  ArrVals.get_set_ne (a := .repr) (b := .scratch_buf) vsm0 (by decide) repra
                have hm_sc1' : (Eq (hm0.At hp) ⋆ array (t := i32) hm0.scratch_buf
                    ((vsm0.set .repr repra).get .scratch_buf) ⋆
                    (ArrSet hm0 (congEvalGateArrs.filter (· ≠ .scratch_buf))
                      (vsm0.set .repr repra) ⋆ R)) ma := by
                  rwa [hget1]
                have hm_p1 := ev_pack_single_heap (a := .scratch_buf) (by decide) hm_sc1'
                clear hm_sc1 hm_sc1'
                c0_hcall hFind
                refine ⟨F_cur, 2 * hm0.cur_vars.toNat, repra, _, hoka.1.repr_inv,
                  (by rw [h1v]; exact hcv ▸ her1_lt), ev_find_prep hm_p1, ?_⟩
                intro et reprb mb hrlb hreprb _ _ het_eqv hmb
                have hmb_p := ev_find_pack hmb
                have hokb := evCoreOk_repr hoka
                  (hrlb.trans (hoka.1.arr_lens .repr (by decide))) hreprb
                have hm_sc2 := ev_carve_single_heap (a := .scratch_buf) (by decide) hmb_p
                clear hmb hmb_p
                change (Eq (hm0.At hp) ⋆ array (t := i32) hm0.scratch_buf vsm0.scratch_buf ⋆
                  (ArrSet hm0 (congEvalGateArrs.filter (· ≠ .scratch_buf))
                    ((vsm0.set .repr repra).set .repr reprb) ⋆ R)) mb at hm_sc2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hget2 : ((vsm0.set .repr repra).set .repr reprb).get .scratch_buf =
                        vsm0.scratch_buf := by
                      rw [ArrVals.get_set_ne (a := .repr) (b := .scratch_buf) _ (by decide) reprb,
                        ArrVals.get_set_ne (a := .repr) (b := .scratch_buf) _ (by decide) repra]
                      rfl
                    have hm_sc2' : (Eq (hm0.At hp) ⋆ array (t := i32) hm0.scratch_buf
                        (((vsm0.set .repr repra).set .repr reprb).get .scratch_buf) ⋆
                        (ArrSet hm0 (congEvalGateArrs.filter (· ≠ .scratch_buf))
                          ((vsm0.set .repr repra).set .repr reprb) ⋆ R)) mb := by
                      rwa [hget2]
                    have hm_p2 := ev_pack_single_heap (a := .scratch_buf) (by decide) hm_sc2'
                    clear hm_sc2 hm_sc2'
                    c0_hcall hFind
                    refine ⟨F_cur, 2 * hm0.cur_vars.toNat, reprb, _, hokb.1.repr_inv,
                      (by rw [h2v]; exact hcv ▸ her2_lt), ev_find_prep hm_p2, ?_⟩
                    intro ee reprc mc hrlc hreprc _ _ hee_eqv hmc
                    have hmc_p := ev_find_pack hmc
                    have hokc := evCoreOk_repr hokb
                      (hrlc.trans (hokb.1.arr_lens .repr (by decide))) hreprc
                    let vsc := ((vsm0.set .repr repra).set .repr reprb).set .repr reprc
                    have heq_r : ∀ a, a ≠ .repr → vsc a = vsm0 a := fun a ha => by
                      dsimp only [vsc]
                      rw [ArrVals.get_set_ne _ ha reprc, ArrVals.get_set_ne _ ha reprb,
                        ArrVals.get_set_ne _ ha repra]
                    have hokc' : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
                        h0 hm0 vs0 (vsm0.set .repr reprc) :=
                      evCoreOk_repr hok0 (hrlc.trans (hrlb.trans (hrla.trans
                        (hok0.1.arr_lens .repr (by decide))))) hreprc
                    have hmc' : EvHeap hm0 hp (vsm0.set .repr reprc) R mc := by
                      dsimp only [EvHeap] at hmc_p ⊢
                      have h_eq : ArrSet hm0 congEvalGateArrs vsc =
                          ArrSet hm0 congEvalGateArrs (vsm0.set .repr reprc) :=
                        ArrSet.congr_vals fun a _ => by
                          by_cases ha : a = .repr
                          · subst ha; exact rfl
                          · rw [heq_r a ha, ArrVals.get_set_ne _ ha reprc]
                      rwa [h_eq] at hmc_p
                    clear hmc hmc_p hokc
                    have hite_e' : IteGateDef (cnfOfClauses F_cur) r85.toNat ec.toNat et.toNat
                        ee.toNat :=
                      ev_ite_eval_congr hite_e.2 he85_eqv
                        (by rw [her0_get, Option.getD_some, ← h0v]; exact hec_eqv)
                        (by rw [her1_get, Option.getD_some, ← h1v]; exact het_eqv)
                        (by rw [her2_get, Option.getD_some, ← h2v]; exact hee_eqv)
                    have h3_tmp : 3 ≤ tmp0.length := by
                      rw [← htmp_0, htmp_len]; rw [hcv] at hcv_le; omega
                    refine wp_join_group (ts := [i32, i32, i32])
                      (fun (ec1, et1, ee1, ()) m1 => m1 = mc ∧
                        IteGateDef (cnfOfClauses F_cur) r85.toNat ec1.toNat et1.toNat ee1.toNat)
                      (fun _ ⟨ec1, et1, ee1, ⟨⟩⟩ m1 ⟨hm1_eq, hite1⟩ => by
                        subst m1
                        refine wp_join_group (ts := [i32, i32, i32])
                          (fun (ml', et', ee', ()) m2 => m2 = mc ∧
                            ml'.toNat < 2 * h0.cur_vars.toNat ∧
                            IteGateDef (cnfOfClauses F_cur) ml'.toNat ec1.toNat et'.toNat ee'.toNat)
                          (fun _ ⟨ml', et', ee', ⟨⟩⟩ m2 ⟨hm2_eq, hml'_lt, hitef⟩ => by
                            subst m2
                            refine wp_join_group (ts := [.bool])
                              (fun (b, ()) mj => mj = mc ∧
                                (b = true → ml'.toNat < 2 * h0.cur_vars.toNat ∧
                                  LitEquiv (cnfOfClauses F_cur) lhs'.toNat ml'.toNat))
                              (fun _ ⟨b, ⟨⟩⟩ mj ⟨hmj_eq, hm⟩ => by
                                subst mj
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hJ89 (b, ml', ()) mc
                                      ⟨hm0, vsm0.set .repr reprc, htmp_0, hokc', hm, hmc'⟩)
                              (fun _ _ => by
                                have htl_rc : (vsm0.set .repr reprc).tmp_lits = tmp0 := by
                                  rw [← htmp_0]
                                  exact ArrVals.get_set_ne (a := .repr) (b := .tmp_lits) vsm0
                                    (by decide) reprc
                                have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hmc'
                                clear hmc'
                                change (Eq (hm0.At hp) ⋆ array (t := i32) hm0.tmp_lits
                                  (vsm0.set .repr reprc).tmp_lits ⋆
                                  (ArrSet hm0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                                    (vsm0.set .repr reprc) ⋆ R)) mc at hm_tl
                                rw [htl_rc] at hm_tl
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      rename_i hc0 hc1
                                      exact ⟨rfl, fun _ => ⟨hml'_lt, ev_hash_ite_equiv h3_tmp hite_s
                                        hitef (by simpa [htmp_0] using hc0)
                                        (by simpa [htmp_0] using hc1)
                                        (by simpa [htmp_0] using hc)⟩⟩
                                  · ftactic =>
                                      exact ⟨rfl, fun h => False.elim (Bool.noConfusion h)⟩
                                  · ftactic =>
                                      exact ⟨rfl, fun h => False.elim (Bool.noConfusion h)⟩
                                  · ftactic =>
                                      exact ⟨rfl, fun h => False.elim (Bool.noConfusion h)⟩))
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine ⟨rfl, ev_bv32_xor1_lt_cv hr85_lt, ?_⟩
                                  rw [show (1 : BitVec 32) = 1#32 from rfl, cg_bv32_xor1_eq_litNeg]
                                  exact ev_iteGateDef_flip_out hite1
                              · ftactic => exact ⟨rfl, hr85_lt, hite1⟩))
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine ⟨rfl, ?_⟩
                              rw [show (1 : BitVec 32) = 1#32 from rfl, cg_bv32_xor1_eq_litNeg]
                              exact ev_iteGateDef_flip_cond hite_e'
                          · ftactic => exact ⟨rfl, hite_e'⟩)
    · ftactic =>
        exact ⟨hm0, vsm0, htmp_0, hok0, (fun h => False.elim (Bool.noConfusion h)), hm0_mem⟩

private theorem ev_hash_match_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hm0 : FullHdr} {vs0 vsm0 : ArrVals} {hp : BitVec 64} {m0 : Mem 64}
    {ent htag' harity lhs' r85 emword elhs : BitVec 32} {tmp0 : List (BitVec 32)}
    {J85 : Cont [.bool, i32]} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmaxA : maxA ≤ congAndArityMax)
    (hem_cases : (htag' = 0#32 → emword >>> 28 = 0#32 ∨ emword >>> 28 = 3#32) ∧
      (htag' = 1#32 → emword >>> 28 = 1#32) ∧ (htag' = 2#32 → emword >>> 28 = 2#32))
    (he0 : vsm0.scratch_buf[ent.toNat]? = some elhs)
    (he1 : vsm0.scratch_buf[ent.toNat + 1]? = some emword)
    (hg_sc : g_len ≤ hm0.scratch_cap.toNat)
    (hent_gate : CongGateAt maxA F_cur h0.cur_vars.toNat vsm0.scratch_buf g_len ent.toNat)
    (hr85_lt : r85.toNat < 2 * h0.cur_vars.toNat)
    (he85_eqv : LitEquiv (cnfOfClauses F_cur) elhs.toNat r85.toNat)
    (_hlhs'_lt : lhs'.toNat < 2 * h0.cur_vars.toNat)
    (hhar_cv : harity.toNat ≤ h0.cur_vars.toNat)
    (htmp_lt : ∀ k < harity.toNat, (tmp0[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hgat0 : htag' = 0#32 → ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat =
        (List.range harity.toNat).all fun k => evalLitVal α (tmp0[k]?.getD 0#32).toNat)
    (hgat1 : htag' = 1#32 → harity.toNat ≤ 4 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat = xorEvalList α ((tmp0.take harity.toNat).map BitVec.toNat))
    (hgat2 : htag' = 2#32 → harity = 3#32 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat =
        if evalLitVal α (tmp0[0]?.getD 0#32).toNat
        then evalLitVal α (tmp0[1]?.getD 0#32).toNat
        else evalLitVal α (tmp0[2]?.getD 0#32).toNat)
    (htmp_0 : vsm0.tmp_lits = tmp0)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hm0 vs0 vsm0)
    (hm0_mem : EvHeap hm0 hp vsm0 R m0)
    (hJ85 : ∀ xs mj, EvHashP maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 vs0 hp
      tmp0 lhs' R xs mj → J85 xs mj) :
    wp Γ Q X (evHashMatchAst hp hm0.scratch_buf hm0.repr hm0.tmp_lits htag' ent harity emword
      r85 J85) m0 := by
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hcv := hok0.1.hdr.cur_vars
  have hvals := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  unfold evHashMatchAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        have htag0 : htag' = 0#32 := hc
        have hm_sub := ev_carve_heap congMatchAndArrs_sub_evalGate congMatchAndArrs_nodup hm0_mem
        clear hm0_mem
        c0_hcall hAndMatch
        refine ⟨maxA, F_cur, hm0, vsm0, vsm0.scratch_buf, g_len, _, hmaxA,
          hok0.1.core.bounds.max_vars_lt, hok0.1.core.bounds.cur_vars_le, hsc,
          arrLensOk_mono congMatchAndArrs_sub_evalGate hok0.1.arr_lens, hvals, hok0.2.1,
          hok0.1.repr_inv, hg_sc, (fun _ _ => rfl), hcv ▸ hent_gate,
          (by rw [he1, Option.getD_some]; exact hem_cases.1 htag0),
          hcv ▸ hhar_cv, hm_sub, ?_⟩
        intro ok_m repr_m lm_m mm vsm hrl hlm hmk hrepr hok_and hmm
        have hm_pack := ev_pack_match_and hmm
        have hokm := evCoreOk_and_match hok0 (by simpa using hrl) (by simpa using hlm) hmk hrepr
        clear hmm
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ⟨hm0, vsm, htmp_0, hokm, fun h => ?_, hm_pack⟩
            refine ⟨hr85_lt, ?_⟩
            have hand := (hok_and h).2.2
            exact (ev_match_and_equiv (htmp_0 ▸ hgat0 htag0) he0 hand).trans he85_eqv
    · ftactic =>
        refine wp_join_group (EvHashP maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0
            vs0 hp tmp0 lhs' R)
          (fun _ ⟨b, l, ⟨⟩⟩ mf h => by
            sym => fsteps_nogrp; ftactic => exact hJ85 (b, l, ()) mf h)
          (fun _ hJ87 => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have htag1 : htag' = 1#32 := hc
                  obtain ⟨_, hxor_s⟩ := hgat1 htag1
                  have hcv2 : 2 ≤ hm0.cur_vars.toNat := by
                    rcases hent_gate with ⟨_, mw, _, _, _, _, _, har_cv, _, _, _, hs⟩
                    rcases hs with ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ | ⟨_, ha2, _⟩ | ⟨_, ha3, _⟩ <;>
                      (rw [hcv]; omega)
                  have hm_sub := ev_carve_heap congMatchXorArrs_sub_evalGate congMatchXorArrs_nodup
                    hm0_mem
                  clear hm0_mem
                  c0_hcall hXorMatch
                  refine ⟨maxA, F_cur, hm0, vsm0, vsm0.scratch_buf, g_len, _, hmaxA,
                    hok0.1.core.bounds.max_vars_lt, hok0.1.core.bounds.cur_vars_le, hsc,
                    arrLensOk_mono congMatchXorArrs_sub_evalGate hok0.1.arr_lens, hvals,
                    hok0.1.repr_inv, hcv2, hg_sc, (fun _ _ => rfl), hcv ▸ hent_gate,
                    (by rw [he1, Option.getD_some]; exact hem_cases.2.1 htag1), hcv ▸ hhar_cv,
                    (fun k hk => by rw [htmp_0, hcv]; exact htmp_lt k hk), hm_sub, ?_⟩
                  intro ml repr_m mclr_m mm vsm hrl hmc hrepr hok_xor hmm
                  have hm_pack := ev_pack_match_xor hmm
                  have hokm := evCoreOk_xor_match hok0 (by simpa using hrl) (by simpa using hmc)
                    hrepr
                  clear hmm
                  refine wp_join_group (EvHashP maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0
                      scr_in h0 vs0 hp tmp0 lhs' R)
                    (fun _ ⟨b, l, ⟨⟩⟩ mf h => by
                      sym => fsteps_nogrp; ftactic => exact hJ87 (b, l, ()) mf h)
                    (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            obtain ⟨_, _, hml_lt, hml_ev⟩ := hok_xor hc
                            refine ⟨hm0, vsm, htmp_0, hokm, fun _ => ⟨hcv ▸ hml_lt, ?_⟩, hm_pack⟩
                            exact ev_litEquiv_of_eval fun α hα => by
                              rw [hxor_s α hα, hml_ev α hα, htmp_0]
                        · ftactic =>
                            exact ⟨hm0, vsm, htmp_0, hokm, (fun h => by cases h), hm_pack⟩)
              · ftactic =>
                  refine wp_join_group (EvHashP maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0
                      scr_in h0 vs0 hp tmp0 lhs' R)
                    (fun _ ⟨b, l, ⟨⟩⟩ mf h => by
                      sym => fsteps_nogrp; ftactic => exact hJ87 (b, l, ()) mf h)
                    (fun _ hJ89 => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have htag2 : htag' = 2#32 := hc
                            obtain ⟨_, hite_s⟩ := hgat2 htag2
                            exact ev_hash_ite_wp Γ hFind (hem_cases.2.2 htag2) he0 he1 hg_sc
                              hent_gate hr85_lt he85_eqv htmp_0 hite_s hok0
                              hm0_mem hJ89
                        · ftactic =>
                            exact ⟨hm0, vsm0, htmp_0, hok0, (fun h => by cases h), hm0_mem⟩))

private theorem ev_hash_equiv_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hm : FullHdr} {vs0 vsm : ArrVals} {hp ctrl64 slot probes : BitVec 64} {m : Mem 64}
    {seen_self changed' : Bool} {next_ep lhs' mlhs : BitVec 32}
    {J58 : Cont [.bool, .bool, i64, i64, .bool]} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hm vs0 vsm)
    (hlhs'_lt : lhs'.toNat < 2 * h0.cur_vars.toNat)
    (hml_lt : mlhs.toNat < 2 * h0.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) lhs'.toNat mlhs.toNat)
    (hm_mem : EvHeap hm hp vsm R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ58 : ∀ ch' h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → J58 (ch', false, slot, probes, seen_self, ()) m') :
    wp Γ Q X (evHashEquivAst hp ctrl64 hm.repr slot probes seen_self next_ep lhs' mlhs changed'
      J58) m := by
  subst hctrl
  have hm_sub := ev_carve_heap congEquivFoldArrs_sub_evalGate congEquivFoldArrs_nodup hm_mem
  clear hm_mem
  unfold evHashEquivAst
  c0_hcall hEquiv
  refine ⟨F0, F_cur, hm, vsm, _, arrLensOk_mono congEquivFoldArrs_sub_evalGate hok.1.arr_lens,
    hok.1.core, hok.1.repr_inv, hok.1.hdr.cur_vars ▸ hlhs'_lt, hok.1.hdr.cur_vars ▸ hml_lt,
    heqv, hm_sub, ?_⟩
  intro r h' vs_ef m' hcfg hlen_ef hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
    hrepr' _ hr2 hm'
  have hhdr : UnitHdrFrame hm h' := ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩
  have hok' := evCoreOk_equivFold hok hhdr hlen_ef hdc' hrefs' hrepr'
  let vs' := cgOverlay congEquivFoldArrs vs_ef vsm
  have hm_pack := ev_overlay_heap congEquivFoldArrs_sub_evalGate congEquivFoldArrs_nodup hcfg hm'
  clear hm'
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ2 h' vs' m' hok' (hr2 hc) hm_pack
    · ftactic =>
        refine wp_join_group (ts := [.bool])
          (fun (ch', ()) me => ∃ vse,
            EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz scr0 scr_in h0 h' vs0 vse ∧
            EvHeap h' hp vse R me)
          (fun _ ⟨ch', ⟨⟩⟩ me ⟨vse, hoke, hme⟩ => by
            sym => fsteps_nogrp; ftactic => exact hJ58 ch' h' vse me hoke hme)
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hm_enq1 := ev_carve_enq hm_pack
                  clear hm_pack
                  c0_hcall hEnq
                  refine ⟨h', vs', g_len, ht_off, ht_sz, _, hok'.1.core.caps.scratch_cap_lt,
                    arrLensOk_mono congEnqVarArrs_sub_evalGate hok'.1.arr_lens,
                    hok'.2.2.2.2.2.2.2.2.1, hm_enq1, ?_⟩
                  intro sc1 m1 hl1 hq1 hcap1 hlay1 hm1
                  have hok1 := evCoreOk_enq hg_ht hok' hl1 hq1 hcap1 hlay1
                  have hm1_p := ev_pack_enq hm1
                  clear hm1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hm_enq2 := ev_carve_enq hm1_p
                      clear hm1_p
                      c0_hcall hEnq
                      refine ⟨h', vs'.set .scratch_buf sc1, g_len, ht_off, ht_sz, _,
                        hok1.1.core.caps.scratch_cap_lt,
                        arrLensOk_mono congEnqVarArrs_sub_evalGate hok1.1.arr_lens,
                        hok1.2.2.2.2.2.2.2.2.1, hm_enq2, ?_⟩
                      intro sc2 m2 hl2 hq2 hcap2 hlay2 hm2
                      have hok2 := evCoreOk_enq hg_ht hok1 hl2 hq2 hcap2 hlay2
                      have hm2_p := ev_pack_enq hm2
                      clear hm2
                      have hrepr_eq : h'.repr = hm.repr :=
                        show h'.cfg.repr = hm.cfg.repr from congrArg FullHdrCfg.repr hcfg
                      change h'.repr = hm.repr at hrepr_eq
                      rw [← hrepr_eq]
                      c0_hcall hFind
                      refine ⟨F_cur, 2 * h'.cur_vars.toNat,
                        ((vs'.set .scratch_buf sc1).set .scratch_buf sc2).repr, _,
                        hok2.1.repr_inv, hok2.1.hdr.cur_vars ▸ hlhs'_lt, ev_find_prep hm2_p, ?_⟩
                      intro r3 rp3 m3 hrl3 hrepr3 _ _ _ hm3
                      have hok3 := evCoreOk_repr hok2
                        (hrl3.trans (hok2.1.arr_lens .repr (by decide))) hrepr3
                      have hm3_p := ev_find_pack hm3
                      clear hm2_p hm3
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hm_enq3 := ev_carve_enq hm3_p
                          clear hm3_p
                          c0_hcall hEnq
                          refine ⟨h', (((vs'.set .scratch_buf sc1).set .scratch_buf sc2).set .repr
                            rp3), g_len, ht_off, ht_sz, _, hok3.1.core.caps.scratch_cap_lt,
                            arrLensOk_mono congEnqVarArrs_sub_evalGate hok3.1.arr_lens,
                            hok3.2.2.2.2.2.2.2.2.1, hm_enq3, ?_⟩
                          intro sc4 m4 hl4 hq4 hcap4 hlay4 hm4
                          have hok4 := evCoreOk_enq hg_ht hok3 hl4 hq4 hcap4 hlay4
                          have hm4_p := ev_pack_enq hm4
                          clear hm4
                          c0_hcall hFind
                          refine ⟨F_cur, 2 * h'.cur_vars.toNat, _, _, hok4.1.repr_inv,
                            hok4.1.hdr.cur_vars ▸ hml_lt, ev_find_prep hm4_p, ?_⟩
                          intro r5 rp5 m5 hrl5 hrepr5 _ _ _ hm5
                          have hok5 := evCoreOk_repr hok4
                            (hrl5.trans (hok4.1.arr_lens .repr (by decide))) hrepr5
                          have hm5_p := ev_find_pack hm5
                          clear hm4_p hm5
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hm_enq5 := ev_carve_enq hm5_p
                              clear hm5_p
                              c0_hcall hEnq
                              refine ⟨h', _, g_len, ht_off, ht_sz, _,
                                hok5.1.core.caps.scratch_cap_lt,
                                arrLensOk_mono congEnqVarArrs_sub_evalGate hok5.1.arr_lens,
                                hok5.2.2.2.2.2.2.2.2.1, hm_enq5, ?_⟩
                              intro sc6 m6 hl6 hq6 hcap6 hlay6 hm6
                              have hok6 := evCoreOk_enq hg_ht hok5 hl6 hq6 hcap6 hlay6
                              have hm6_p := ev_pack_enq hm6
                              clear hm6
                              sym => fsteps_nogrp; ftactic => exact ⟨_, hok6, hm6_p⟩
              · ftactic => exact ⟨vs', hok', hm_pack⟩)

public theorem ev_hash_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ht_off64 ht_sz64 ctrl64 ht_lim : BitVec 64}
    {m0 : Mem 64} {next_ep p21 gtype lhs' iw htag' harity : BitVec 32}
    {need_hash changed' : Bool} {J44 : Cont [i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmaxA : maxA ≤ congAndArityMax) (hht_pos : 0 < ht_sz) (hg_lt : g.toNat < g_len)
    (hg_ht : g_len ≤ ht_off) (hht_le : ht_off + ht_sz ≤ hi0.scratch_cap.toNat)
    (hht_o : ht_off64.toNat = ht_off) (hht_s : ht_sz64.toNat = ht_sz)
    (hctrl : ctrl64.toNat = ctrl_off)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hgate0 : need_hash = true →
      EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' harity lhs' vsi0.tmp_lits)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ44 : ∀ iw_o ch_o keep_o h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → J44 (iw_o, ch_o, keep_o, ()) m') :
    wp Γ Q X (evHashExpr hp g ht_off64 ht_sz64 ctrl64 (hi0.scratch_buf) (hi0.repr)
      (hi0.tmp_lits) ht_lim next_ep p21 lhs' iw htag' harity need_hash changed' J44) m0 := by
  subst hht_o hht_s hctrl
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hcv := hok0.1.hdr.cur_vars
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have htmp_len0 : vsi0.tmp_lits.length = hi0.max_vars.toNat :=
    hok0.1.arr_lens .tmp_lits (by decide)
  unfold evHashExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnh : need_hash = true := hc
        obtain ⟨hlhs'_lt, hhar_cv, _, _, htmp_lt, _, hgat0, hgat1, hgat2, _⟩ := hgate0 hnh
        have hhar_tmp : harity.toNat ≤ vsi0.tmp_lits.length := by
          rw [htmp_len0]; exact Nat.le_trans (hcv ▸ hhar_cv) hcv_le
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_loop_inv (ts := [i32, i64])
                (fun (ih_v, _hv, ()) mhv => mhv = m0 ∧ ih_v.toNat ≤ harity.toNat)
                (fun (ih_v, _) _ => harity.toNat - ih_v.toNat)
                (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨rfl, Nat.zero_le _⟩)
                (fun _ ⟨ih_v, _hv, ⟨⟩⟩ mhv ⟨hmhv, hih_le⟩ ih_hv => by
                  subst mhv
                  dsimp only [Blocks.get]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hih_lt : ih_v.toNat < harity.toNat := by
                          simpa only [BitVec.ult] using hc
                        have hih_arr : (ih_v.setWidth 64).toNat < vsi0.tmp_lits.length := by
                          bv_omega
                        have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
                        clear hm0
                        change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits vsi0.tmp_lits ⋆
                          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R))
                          m0 at hm_tl
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic =>
                              refine ⟨rfl, ?_⟩
                              have hih1 : (ih_v + 1#32).toNat = ih_v.toNat + 1 := by bv_omega
                              bv_omega
                    · ftactic =>
                        refine wp_loop_break_group (brkTs := [.bool, .bool, i64, i64, .bool])
                          (lpTs := [i64, i64, .bool])
                          (fun (ch_p, keep_p, _, _, _, ()) mp => ∃ hp' vsp,
                            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat ht_off64.toNat
                              ht_sz64.toNat scr0 scr_in h0 hp' vs0 vsp ∧
                            EvHeap hp' hp vsp R mp)
                          (fun remp (slot, probes, _, ()) mp => ∃ hp' vsp,
                            slot.toNat < ht_sz64.toNat ∧ probes.toNat ≤ 128 ∧
                            remp = 128 - probes.toNat ∧ hp'.CfgEq hi0 ∧
                            vsp.tmp_lits = vsi0.tmp_lits ∧
                            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat ht_off64.toNat
                              ht_sz64.toNat scr0 scr_in h0 hp' vs0 vsp ∧
                            EvHeap hp' hp vsp R mp)
                          (fun _ ⟨ch_p, keep_p, _, _, _, ⟨⟩⟩ mp ⟨hp', vsp, hokp, hmp⟩ => by
                            sym =>
                              fsteps_nogrp
                              ftactic => exact hJ44 ih_v ch_p keep_p hp' vsp mp hokp hmp)
                          (fun Bp Lp remp ⟨slot, probes, seen_self, ⟨⟩⟩ mp hBp hLp
                              ⟨hp', vsp, hslot_lt, hpr_le, hrem, hcfgp, htmp_p, hokp, hmp⟩ => by
                            subst hrem
                            have hscrl_p : vsp.scratch_buf.length = hp'.scratch_cap.toNat :=
                              hokp.1.arr_lens .scratch_buf (by decide)
                            have hscp_eq : hp'.scratch_cap = hi0.scratch_cap :=
                              congrArg FullHdrCfg.scratch_cap hcfgp.symm
                            change hp'.scratch_cap = hi0.scratch_cap at hscp_eq
                            have hsc_p_eq : hp'.scratch_buf = hi0.scratch_buf :=
                              congrArg FullHdrCfg.scratch_buf hcfgp.symm
                            change hp'.scratch_buf = hi0.scratch_buf at hsc_p_eq
                            have hrp_p_eq : hp'.repr = hi0.repr :=
                              congrArg FullHdrCfg.repr hcfgp.symm
                            change hp'.repr = hi0.repr at hrp_p_eq
                            have htl_p_eq : hp'.tmp_lits = hi0.tmp_lits :=
                              congrArg FullHdrCfg.tmp_lits hcfgp.symm
                            change hp'.tmp_lits = hi0.tmp_lits at htl_p_eq
                            have hcv_p := hokp.1.hdr.cur_vars
                            have hseq_p := hokp.2.2.2.1
                            have hin_p := hokp.2.2.2.2.1
                            have hht_p := hokp.2.2.2.2.2.2.2.1
                            have hgat_gp : CongGateAt maxA F_cur hp'.cur_vars.toNat
                                vsp.scratch_buf g_len g.toNat :=
                              congGateSeqOk_at_of_inSeq hseq_p hin_p
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hpr_lt : probes.toNat < 128 := by bv_omega
                                  have hhts_n : (ht_off64 + slot).toNat =
                                      ht_off64.toNat + slot.toNat := by bv_omega
                                  have hhts_arr : (ht_off64 + slot).toNat <
                                      vsp.scratch_buf.length := by rw [hscrl_p, hscp_eq]; omega
                                  let ent := vsp.scratch_buf[(ht_off64 + slot).toNat]'hhts_arr
                                  have hent_slot :
                                      vsp.scratch_buf[ht_off64.toNat + slot.toNat]?.getD
                                        0xFFFFFFFF#32 = ent := by
                                    rw [← hhts_n, List.getElem?_eq_getElem hhts_arr,
                                      Option.getD_some]
                                  have hm_scr := ev_carve_single_heap (a := .scratch_buf)
                                    (by decide) hmp
                                  clear hmp
                                  change (Eq (hp'.At hp) ⋆ array (t := i32) hp'.scratch_buf
                                    vsp.scratch_buf ⋆ (ArrSet hp'
                                      (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsp ⋆ R))
                                    mp at hm_scr
                                  rw [hsc_p_eq] at hm_scr
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_join_group (ts := [])
                                          (fun () mins => ∃ h_ins vs_ins,
                                            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat
                                              ht_off64.toNat ht_sz64.toNat scr0 scr_in h0 h_ins
                                              vs0 vs_ins ∧
                                            EvHeap h_ins hp vs_ins R mins)
                                          (fun _ _ mins ⟨h_ins, vs_ins, hokins, hmins⟩ => by
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact ⟨h_ins, vs_ins, hokins, hmins⟩)
                                          (fun _ _ => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hm_p0 := ev_pack_single_heap
                                                    (a := .scratch_buf) (by decide)
                                                    (by rw [← hsc_p_eq] at hm_scr
                                                        simpa only [arrAtom] using hm_scr)
                                                  exact ⟨hp', vsp, hokp, hm_p0⟩
                                              · ftactic =>
                                                  rename_i pk' hpk_eq _ _ m_new hm_new
                                                  have htr : (g.setWidth 32).toNat = g.toNat := by
                                                    bv_omega
                                                  let scr_ins := vsp.scratch_buf.set
                                                    (ht_off64.toNat + slot.toNat) (g.setWidth 32)
                                                  let vs_ins := vsp.set .scratch_buf scr_ins
                                                  let h_ins := hp'.set_res_sz (hp'.res_sz + 1#64)
                                                  have hok_ins := evCoreOk_set_ht hg_ht hslot_lt
                                                    (hscp_eq ▸ hht_le) hokp (htr.symm ▸ hgat_gp)
                                                    (htr.symm ▸ hin_p) (hp'.res_sz + 1#64)
                                                  rw [hpk_eq] at hm_new
                                                  have hm_ins : EvHeap h_ins hp vs_ins R m_new :=
                                                    ev_set_single_heap (a := .scratch_buf)
                                                      (by decide) rfl (v := scr_ins) (by
                                                      change (Eq (h_ins.At hp) ⋆ array (t := i32)
                                                        h_ins.scratch_buf (vs_ins.get .scratch_buf)
                                                        ⋆ (ArrSet hp' (congEvalGateArrs.filter
                                                          (· ≠ .scratch_buf)) vsp ⋆ R)) m_new
                                                      have hsc_ins : h_ins.scratch_buf =
                                                          hi0.scratch_buf := hsc_p_eq
                                                      rw [show vs_ins.get .scratch_buf = scr_ins
                                                        from ArrVals.get_set_self vsp .scratch_buf
                                                          scr_ins, hsc_ins]
                                                      framecalc using hm_new)
                                                  exact ⟨h_ins, vs_ins, hok_ins, hm_ins⟩
                                              · ftactic =>
                                                  have hm_p0 := ev_pack_single_heap
                                                    (a := .scratch_buf) (by decide)
                                                    (by rw [← hsc_p_eq] at hm_scr
                                                        simpa only [arrAtom] using hm_scr)
                                                  exact ⟨hp', vsp, hokp, hm_p0⟩)
                                    · ftactic =>
                                        have hm_p0 := ev_pack_single_heap (a := .scratch_buf)
                                          (by decide) (by rw [← hsc_p_eq] at hm_scr
                                                          simpa only [arrAtom] using hm_scr)
                                        have hslot_n : ((slot + 1#64) &&& (ht_sz64 - 1#64)).toNat <
                                            ht_sz64.toNat := ev_ht_slot_lt hht_pos
                                        have hpr1 : (probes + 1#64).toNat = probes.toNat + 1 := by
                                          bv_omega
                                        exact hLp (128 - (probes + 1#64).toNat)
                                          ((slot + 1#64) &&& (ht_sz64 - 1#64), probes + 1#64, true,
                                            ()) mp (by omega)
                                          ⟨hp', vsp, hslot_n, by omega, rfl, hcfgp, htmp_p, hokp,
                                            hm_p0⟩
                                    · ftactic =>
                                        rename_i hne_empty
                                        have hent_eq : ent ≠ 0xFFFFFFFF#32 := by
                                          simpa only [ent, hhts_n, show (4294967295 : BitVec 32) =
                                            4294967295#32 from rfl] using hne_empty
                                        have hslot_n : ((slot + 1#64) &&& (ht_sz64 - 1#64)).toNat <
                                            ht_sz64.toNat := ev_ht_slot_lt hht_pos
                                        have hpr1 : (probes + 1#64).toNat = probes.toNat + 1 := by
                                          bv_omega
                                        have hent_gate : CongGateAt maxA F_cur hp'.cur_vars.toNat
                                            vsp.scratch_buf g_len ent.toNat := by
                                          rcases hht_p slot.toNat hslot_lt with he | ⟨hg_e, _⟩
                                          · rw [hent_slot] at he; exact absurd he hent_eq
                                          · rwa [hent_slot] at hg_e
                                        have ⟨elhs, emword, he0, he1, helhs_lt, _, _, _, _, _, _,
                                          _⟩ := hent_gate
                                        have hg_sc_p : g_len ≤ vsp.scratch_buf.length := by
                                          rw [hscrl_p, hscp_eq]; omega
                                        have hslot_ent :
                                            vsp.scratch_buf[ht_off64.toNat + slot.toNat]'(
                                              hhts_n ▸ hhts_arr) = ent := by
                                          simp only [ent, hhts_n]
                                        have he0_arr' : ent.toNat < vsp.scratch_buf.length := by
                                          have := (List.getElem?_eq_some_iff.mp he0).1; omega
                                        have he1_arr' : ent.toNat + 1 < vsp.scratch_buf.length := by
                                          have := (List.getElem?_eq_some_iff.mp he1).1; omega
                                        have hst_e0' : vsp.scratch_buf[ent.toNat]'he0_arr' =
                                            elhs :=
                                          Option.some.inj
                                            ((List.getElem?_eq_getElem he0_arr').symm.trans he0)
                                        have hst_e1' : vsp.scratch_buf[ent.toNat + 1]'he1_arr' =
                                            emword :=
                                          Option.some.inj
                                            ((List.getElem?_eq_getElem he1_arr').symm.trans he1)
                                        have hst_e1_norm : ∀ (h1 : ht_off64.toNat + slot.toNat <
                                              vsp.scratch_buf.length)
                                            (h2 : (vsp.scratch_buf[ht_off64.toNat +
                                              slot.toNat]'h1).toNat + 1 < vsp.scratch_buf.length),
                                            vsp.scratch_buf[(vsp.scratch_buf[ht_off64.toNat +
                                              slot.toNat]'h1).toNat + 1]'h2 = emword := by
                                          intro h1 h2
                                          have heq1 : vsp.scratch_buf[ht_off64.toNat +
                                              slot.toNat]'h1 = ent := hslot_ent
                                          simp only [heq1]; exact hst_e1'
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine wp_join_group (ts := [i32])
                                              (fun (eg, ()) meg => meg = mp ∧
                                                eg = if emword >>> 28 = 3#32 then 0#32
                                                     else emword >>> 28)
                                              (fun _ ⟨eg, _⟩ meg ⟨hmeg, heg_eq⟩ => by
                                                subst hmeg heg_eq
                                                refine wp_join_group (ts := [.bool, .bool])
                                                  (fun _ mnxt => ∃ hn vsn, hn.CfgEq hi0 ∧
                                                    vsn.tmp_lits = vsi0.tmp_lits ∧
                                                    EvCoreOk maxA F0 F_cur g_len g.toNat
                                                      ctrl64.toNat ht_off64.toNat ht_sz64.toNat
                                                      scr0 scr_in h0 hn vs0 vsn ∧
                                                    EvHeap hn hp vsn R mnxt)
                                                  (fun _ ⟨_, _, _⟩ mnxt ⟨hn, vsn, hcfgn, htn, hokn,
                                                      hmn⟩ => by
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        exact hLp (128 - (probes + 1#64).toNat)
                                                          ((slot + 1#64) &&& (ht_sz64 - 1#64),
                                                            probes + 1#64, seen_self, ()) mnxt
                                                          (by omega)
                                                          ⟨hn, vsn, hslot_n, by omega, rfl, hcfgn,
                                                            htn, hokn, hmn⟩)
                                                  (fun _ _ => by
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have heg_ht : (if emword >>> 28 = 3#32
                                                              then 0#32 else emword >>> 28) =
                                                              htag' := hc
                                                          have hm_p0 := ev_pack_single_heap
                                                            (a := .scratch_buf) (by decide)
                                                            (by rw [← hsc_p_eq] at hm_scr
                                                                simpa only [arrAtom] using hm_scr)
                                                          clear hm_scr
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              have hfp := ev_find_prep hm_p0
                                                              rw [hrp_p_eq] at hfp
                                                              clear hm_p0
                                                              c0_hcall hFind
                                                              refine ⟨F_cur, 2 * hp'.cur_vars.toNat,
                                                                vsp.repr, _, hokp.1.repr_inv, ?_,
                                                                hfp, ?_⟩
                                                              · simp only [hslot_ent, hst_e0']
                                                                exact hcv_p ▸ helhs_lt
                                                              intro r85 rp85 m85 hrl85 hrepr85 _
                                                                hr85_lt he85_eq hm85
                                                              have hok85 := evCoreOk_repr hokp
                                                                (hrl85.trans (hokp.1.arr_lens .repr
                                                                  (by decide))) hrepr85
                                                              rw [← hrp_p_eq] at hm85
                                                              have hm85_p := ev_find_pack hm85
                                                              clear hm85
                                                              let vs85 := vsp.set .repr rp85
                                                              have he85_eqv : LitEquiv
                                                                  (cnfOfClauses F_cur) elhs.toNat
                                                                  r85.toNat := by
                                                                simpa only [hslot_ent, hst_e0']
                                                                  using he85_eq
                                                              have he0' :
                                                                  vs85.scratch_buf[ent.toNat]? =
                                                                  some elhs := he0
                                                              have he1' :
                                                                  vs85.scratch_buf[ent.toNat + 1]? =
                                                                  some emword := he1
                                                              have htmp85 : vs85.tmp_lits =
                                                                  vsi0.tmp_lits := htmp_p
                                                              refine wp_join_group
                                                                (EvHashP maxA F0 F_cur g_len g.toNat
                                                                  ctrl64.toNat ht_off64.toNat
                                                                  ht_sz64.toNat scr0 scr_in h0 vs0
                                                                  hp vsi0.tmp_lits lhs' R)
                                                                (fun _ ⟨matched, mlhs, ⟨⟩⟩ mm
                                                                    ⟨hm_m, vs_m, htm_m, hokm, heqvm,
                                                                      hmm⟩ => by
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        obtain ⟨hml_lt, hl_eqv⟩ :=
                                                                          heqvm hc
                                                                        have hm_rp :
                                                                            hi0.repr = hm_m.repr :=
                                                                          (congrArg FullHdrCfg.repr
                                                                            (hok0.1.hdr.cfg.symm
                                                                              |>.trans
                                                                              hokm.1.hdr.cfg)).symm
                                                                        change hi0.repr =
                                                                          hm_m.repr at hm_rp
                                                                        rw [hm_rp]
                                                                        exact ev_hash_equiv_wp Γ
                                                                          hFind hEquiv hEnq hg_ht
                                                                          rfl hokm hlhs'_lt hml_lt
                                                                          hl_eqv hmm hQ2
                                                                          fun ch' h' vs' m' hok'
                                                                            hm' =>
                                                                          hBp (ch', false, slot,
                                                                            probes, seen_self, ())
                                                                            m' ⟨h', vs', hok', hm'⟩
                                                                    · ftactic =>
                                                                        exact ⟨hm_m, vs_m,
                                                                          hokm.1.hdr.cfg.symm.trans
                                                                            hok0.1.hdr.cfg,
                                                                          htm_m, hokm, hmm⟩)
                                                                (fun J85 hJ85 => by
                                                                  simp only [hslot_ent, hst_e1']
                                                                  change wp Γ Q X
                                                                    (evHashMatchAst hp
                                                                      hi0.scratch_buf hi0.repr
                                                                      hi0.tmp_lits htag' ent harity
                                                                      emword r85 J85) m85
                                                                  rw [← hsc_p_eq, ← hrp_p_eq,
                                                                    ← htl_p_eq]
                                                                  exact ev_hash_match_wp Γ hFind
                                                                    hAndMatch hXorMatch hmaxA
                                                                    (ev_egtype_cases heg_ht) he0'
                                                                    he1'
                                                                    (hscp_eq ▸ by omega :
                                                                      g_len ≤ hp'.scratch_cap.toNat)
                                                                    (hcv_p ▸ hent_gate)
                                                                    (hcv_p ▸ hr85_lt) he85_eqv
                                                                    hlhs'_lt hhar_cv htmp_lt hgat0
                                                                    hgat1 hgat2 htmp85 hok85 hm85_p
                                                                    hJ85)
                                                      · ftactic =>
                                                          have hm_p0 := ev_pack_single_heap
                                                            (a := .scratch_buf) (by decide)
                                                            (by rw [← hsc_p_eq] at hm_scr
                                                                simpa only [arrAtom] using hm_scr)
                                                          exact ⟨hp', vsp, hcfgp, htmp_p, hokp,
                                                            hm_p0⟩))
                                              (fun _ _ => by
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      rw [hst_e1_norm _ _] at hc
                                                      exact ⟨rfl, by simp [hc]⟩
                                                  · ftactic =>
                                                      have h1 : vsp.scratch_buf[(vsp.scratch_buf[
                                                          ht_off64.toNat + slot.toNat]'(
                                                          hhts_n ▸ hhts_arr)).toNat + 1]'(
                                                          by rw [hslot_ent]; exact he1_arr')
                                                          >>> 28 = emword >>> 28 := by
                                                        rw [hst_e1_norm _ _]
                                                      rw [h1] at hc
                                                      have hne3 : emword >>> 28 ≠ 3#32 := by
                                                        simpa only [show (3 : BitVec 32) = 3#32
                                                          from rfl] using hc
                                                      exact ⟨rfl, by
                                                        rw [h1]; simp only [hne3, ↓reduceIte]⟩)
                              · ftactic => exact ⟨hp', vsp, hokp, hmp⟩)
                          (fun _ _ _ hL => by
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hL (128 - (0#64 : BitVec 64).toNat) _ m0
                                  ⟨hi0, vsi0, ev_ht_slot_lt hht_pos, by decide, rfl, rfl, rfl,
                                    hok0, hm0⟩))
          · ftactic => exact hJ44 iw changed' false hi0 vsi0 m0 hok0 hm0
    · ftactic => exact hJ44 iw changed' false hi0 vsi0 m0 hok0 hm0

end LeanQbe.T.Examples.Kissat.Proofs.Congruence

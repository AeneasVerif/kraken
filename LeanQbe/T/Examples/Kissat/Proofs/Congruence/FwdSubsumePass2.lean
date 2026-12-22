/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases2
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-!
# Forward Subsumption Pass 2 (`Proofs.Congruence.FwdSubsumePass2`)

Direct `O(1)` `FC.Head` WP proofs for `fs_pass2_push`, `fs_pass2_unit`, `fs_pass2_body`, and
`fs_pass2`. Zero `FullMem`, zero `public section`, `<= 450`L/decl.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Small Helper Lemmas -/

public theorem fs_exit_eq {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h' : FullHdr}
    {vs0 vs' : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    {hp : BitVec 64} {r : BitVec 64}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congFwdSubsumeArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (∀ idx, h0.arena_len.toNat ≤ idx → vs'.arena[idx]? = vs0.arena[idx]?) →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m')
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs')
    (htail : FwdArenaTail h0 vs0 vs')
    (hlm : CongLitMarksClear h'.max_vars.toNat vs'.lit_mark)
    (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m') : Q (r, ()) m' :=
  hQ r h' vs' m' hst.hdr.cfg hst.arr_lens hst.core hlm hst.hdr.cur_vars hst.hdr.fuel
    hst.hdr.arena_len hst.hdr.tmp_len hst.hdr.min_clr_len hst.hdr.extend_len
    hst.hdr.delayed_len hst.hdr.d_eq hst.arena_refs htail hst.repr_inv hr huns hm'

public theorem fs_garb_false_of_and {w : BitVec 32} (h : (w &&& 524288#32) = 0#32) :
    ((w &&& 0x00080000#32) != 0#32) = false := by
  rw [show (0x00080000#32 : BitVec 32) = 524288#32 from rfl, h]; decide

public theorem fs_size_cv_le {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (har_len : vs.arena.length = h.arena_cap.toNat)
    (hdc : CongDenseCore F0 F_cur h vs)
    {p : Nat} (hp_ref : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p = false) :
    arenaClauseSize vs.arena p ≤ h.cur_vars.toNat :=
  cg_arenaClauseSize_le_cur_vars hdc.witness.arena
    (Nat.le_trans hdc.bounds.arena_len_le (Nat.le_of_eq har_len.symm)) hdc.nodup hp_ref hng

/-! ## 2. Pass-2 Expressions (`fs_pass2_push_expr`, `fs_pass2_body_expr`, `fs_pass2_expr`) -/

@[expose] public noncomputable def fs_pass2_push_expr {V : Ty → Type} {L : List Ty → Type}
    (hp pW2 : V i64) (msz cref lr : V i32) (cRed canP anyP : V .bool)
    (wstkC : V i64) (Jo2 : L [i64, .bool, .bool]) : Expr V L [i64] :=
  .jnz (.var canP)
    (.let_ ⟨.cmp .ne i32, (.var lr, (.imm 4294967295, ()))⟩ fun pne =>
     .jnz (.var pne.1)
       (.group (sig := [[i32]]) (fun _Jt => .cons (fun pt =>
           .let_ ⟨.or i32, (.imm 536870912, (.var pt.1, ()))⟩ fun w1 =>
           .let_ ⟨.and i32, (.var msz, (.imm 536870911, ()))⟩ fun w2 =>
           .let_ ⟨.or i32, (.var w1.1, (.var w2.1, ()))⟩ fun w0p =>
           .group (sig := [[i64, .bool, .bool]]) (fun _Jw => .cons (fun pw =>
              .jump Jo2 (.var pw.1, (.var pw.2.1, (.var pw.2.2.1, ())))) .nil) fun Jw =>
           .call "kissat_push_watch" (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
             (Arg.var hp, (Arg.var lr, (Arg.var w0p.1, (Arg.var cref, (Arg.imm 2, ())))))
             fun pok =>
           .jnz (.var pok.1)
             (.let_ ⟨.add i64, (.var hp, (.imm 120, ()))⟩ fun pw1 =>
              .load i64 (.var pw1.1) fun wstk' =>
              .let_ ⟨.zext 32 64, (.var lr, ())⟩ fun pr1 =>
              .let_ ⟨.mul i64, (.var pr1.1, (.imm 4, ()))⟩ fun pr2 =>
              .let_ ⟨.add i64, (.var pW2, (.var pr2.1, ()))⟩ fun pr3 =>
              .let_ ⟨.zext 32 64, (.var lr, ())⟩ fun pr4 =>
              .let_ ⟨.mul i64, (.var pr4.1, (.imm 4, ()))⟩ fun pr5 =>
              .let_ ⟨.add i64, (.var pW2, (.var pr5.1, ()))⟩ fun pr6 =>
              .load i32 (.var pr6.1) fun oc =>
              .let_ ⟨.add i32, (.var oc, (.imm 1, ()))⟩ fun oc1 =>
              .store (t := i32) (.var oc1.1) (.var pr3.1)
                (.jump Jw.1 (.var wstk', (.var canP, (.imm true, ())))))
             (.jump Jw.1 (.var wstkC, (.imm false, (.var anyP, ()))))) .nil) fun Jt =>
         .jnz (.var cRed) (.jump Jt.1 (.imm 1073741824, ())) (.jump Jt.1 (.imm 0, ())))
       (.jump Jo2 (.var wstkC, (.var canP, (.var anyP, ())))))
    (.jump Jo2 (.var wstkC, (.var canP, (.var anyP, ()))))

@[expose] public noncomputable def fs_pass2_body_expr {V : Ty → Type} {L : List Ty → Type}
    (hp tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec ncand ci tk2 wstkC cv64 : V i64)
    (canP anyP : V .bool) (Js : L [i64, i64, .bool, .bool, i64]) (Js1 : L []) :
    Expr V L [i64] :=
  let markGarb (cref chdr csz : V i32) (isRed : V .bool) (k : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var cref, ())⟩ fun pm1 =>
    .let_ ⟨.mul i64, (.var pm1.1, (.imm 4, ()))⟩ fun pm2 =>
    .let_ ⟨.add i64, (.var pArena, (.var pm2.1, ()))⟩ fun pm3 =>
    .let_ ⟨.or i32, (.var chdr, (.imm 524288, ()))⟩ fun pm4 =>
    .store (t := i32) (.var pm4.1) (.var pm3.1)
      (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg1 => .load i64 (.var pg1.1) fun ldg =>
       .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
       .let_ ⟨.zext 32 64, (.var csz, ())⟩ fun pg3 =>
       .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
       .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg5 =>
       .store (t := i64) (.var pg4.1) (.var pg5.1) (fs_dec_red_irred_expr hp isRed k))
  .let_ ⟨.cmp .ult i64, (.var ci, (.var ncand, ()))⟩ fun pc1 => .jnz (.var pc1.1)
    (.let_ ⟨.cmp .ult i64, (.var tk2, (.var tl, ()))⟩ fun pc2 => .jnz (.var pc2.1)
       (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pa1 => .load i64 (.var pa1.1) fun ld13 =>
        .let_ ⟨.cmp .eq i64, (.var ld13, (.imm 0, ()))⟩ fun pc3 => .jnz (.var pc3.1)
          (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps1 =>
           .let_ ⟨.shl i64, (.var ci, (.var ps1.1, ()))⟩ fun p46 =>
           .let_ ⟨.add i64, (.var p46.1, (.imm 1, ()))⟩ fun p47 =>
           .let_ ⟨.mul i64, (.var p47.1, (.imm 4, ()))⟩ fun p48 =>
           .let_ ⟨.add i64, (.var pScr, (.var p48.1, ()))⟩ fun p49 =>
             .load i32 (.var p49.1) fun cref =>
           .let_ ⟨.zext 32 64, (.var cref, ())⟩ fun p50 =>
           .let_ ⟨.mul i64, (.var p50.1, (.imm 4, ()))⟩ fun p51 =>
           .let_ ⟨.add i64, (.var pArena, (.var p51.1, ()))⟩ fun p52 =>
             .load i32 (.var p52.1) fun chdr =>
           .let_ ⟨.zext 32 64, (.var cref, ())⟩ fun p53 =>
           .let_ ⟨.add i64, (.var p53.1, (.imm 2, ()))⟩ fun p54 =>
           .let_ ⟨.mul i64, (.var p54.1, (.imm 4, ()))⟩ fun p55 =>
           .let_ ⟨.add i64, (.var pArena, (.var p55.1, ()))⟩ fun p56 =>
             .load i32 (.var p56.1) fun csz =>
           .let_ ⟨.add i64, (.var tk2, (.imm 1, ()))⟩ fun p57 =>
           .group (sig := [[]]) (fun Js2 => .cons (fun _ =>
              .let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
              .jump Js (.var wstkC, (.var p57.1, (.var canP, (.var anyP,
                (.var pci1.1, ())))))) .nil) fun Js2 =>
           .let_ ⟨.and i32, (.var chdr, (.imm 524288, ()))⟩ fun p58 =>
           .let_ ⟨.cmp .ne i32, (.var p58.1, (.imm 0, ()))⟩ fun p59 =>
           .jnz (.var p59.1) (.jump Js2.1 ())
             (.let_ ⟨.cmp .ult i32, (.var csz, (.imm 3, ()))⟩ fun p60 =>
              .jnz (.var p60.1) (.jump Js2.1 ())
                (.let_ ⟨.and i32, (.var chdr, (.imm 4194304, ()))⟩ fun p61 =>
                 .let_ ⟨.cmp .ne i32, (.var p61.1, (.imm 0, ()))⟩ fun p62 =>
                 .group (sig := [[.bool, .bool, .bool, i32, i32]]) (fun _Js3 => .cons (fun p63 =>
                    .group (sig := [[]]) (fun _Js4 => .cons (fun _ =>
                       fs_clear_lm_expr pLitMark pTmp p63.2.2.2.1
                         (markGarb cref chdr csz p62.1
                            (.let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
                             .jump Js (.var wstkC, (.var p57.1, (.var canP, (.var anyP,
                               (.var pci1.1, ())))))))) .nil) fun Js4 =>
                    .jnz (.var p63.1) (.jump Js4.1 ()) (.jnz (.var p63.2.1) (.jump Js4.1 ())
                      (.jnz (.var p63.2.2.1)
                        (fs_clear_lm_expr pLitMark pTmp p63.2.2.2.1
                           (.let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
                            .jump Js (.var wstkC, (.var p57.1, (.var canP, (.var anyP,
                              (.var pci1.1, ())))))))
                        (.let_ ⟨.cmp .eq i32, (.var p63.2.2.2.1, (.imm 0, ()))⟩ fun p64 =>
                         .jnz (.var p64.1)
                           (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pi1 =>
                            .store (t := i64) (.imm 1) (.var pi1.1) (.ret (.imm 20, ())))
                           (.let_ ⟨.cmp .eq i32, (.var p63.2.2.2.1, (.imm 1, ()))⟩ fun p65 =>
                            .jnz (.var p65.1)
                              (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu1 =>
                               .let_ ⟨.mul i64, (.var pu1.1, (.imm 4, ()))⟩ fun pu2 =>
                               .let_ ⟨.add i64, (.var pTmp, (.var pu2.1, ()))⟩ fun pu3 =>
                               .load i32 (.var pu3.1) fun u0 =>
                               .let_ ⟨.zext 32 64, (.var u0, ())⟩ fun pu4 =>
                               .let_ ⟨.add i64, (.var pLitMark, (.var pu4.1, ()))⟩ fun pu5 =>
                               .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun pu6 =>
                               .store (t := i8) (.var pu6.1) (.var pu5.1)
                                 (markGarb cref chdr csz p62.1
                                    (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu7 =>
                                     .let_ ⟨.mul i64, (.var pu7.1, (.imm 4, ()))⟩ fun pu8 =>
                                     .let_ ⟨.add i64, (.var pTmp, (.var pu8.1, ()))⟩ fun pu9 =>
                                     .load i32 (.var pu9.1) fun u0b =>
                                     .call "kissat_assign_unit" (as := [i64, i32]) (bs := [.bool])
                                       (Arg.var hp, (Arg.var u0b, ())) fun pok =>
                                     .jnz (.var pok.1)
                                       (.let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
                                        .jump Js (.var wstkC, (.var p57.1, (.var canP, (.var anyP,
                                          (.var pci1.1, ()))))))
                                       (.ret (.imm 20, ())))))
                              (fs_subsumption_expr pRepr pArena pVals pLitMark pTmp pW2 pWvec
                                 wstkC tl p57.1 p63.2.2.2.1 cref csz p62.1 fun p72 =>
                               fs_clear_lm_expr pLitMark pTmp p63.2.2.2.1
                                 (.group (sig := [[i64, .bool, .bool]]) (fun _Jfin => .cons
                                    (fun pfin =>
                                     .let_ ⟨.add i64, (.var ci, (.imm 1, ()))⟩ fun pci1 =>
                                     .jump Js (.var pfin.1, (.var p72.1, (.var pfin.2.1,
                                       (.var pfin.2.2.1, (.var pci1.1, ())))))) .nil)
                                  fun Jfin =>
                                  .jnz (.var p72.2.2.2.2.1)
                                    (markGarb cref chdr csz p62.1
                                       (.jump Jfin.1 (.var wstkC, (.var canP, (.var anyP, ())))))
                                    (.group (sig := [[i64, .bool, .bool]]) (fun _Jo2 => .cons
                                       (fun po => .jump Jfin.1 (.var po.1, (.var po.2.1,
                                         (.var po.2.2.1, ())))) .nil) fun Jo2 =>
                                     fs_pass2_push_expr hp pW2 p63.2.2.2.1 cref p72.2.2.1 p62.1
                                       canP anyP wstkC Jo2.1)))))))) .nil)
                 fun Js3 => fs_reduce_k_expr pRepr pArena pVals pLitMark pTmp cv64 cref csz Js3.1)))
          (.jump Js1 ())) (.jump Js1 ())) (.jump Js1 ())

@[expose] public noncomputable def fs_pass2_expr {V : Ty → Type} {L : List Ty → Type}
    (hp nlits tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec ncand ticksInit
      wstkInit cv64 iInit : V i64) : Expr V L [i64] :=
  .group (sig := [[i64, i64, .bool, .bool, i64]]) (fun Js => .cons (fun p40 =>
    .group (sig := [[]]) (fun _Js1 => .cons (fun _ =>
       fs_flush_expr hp nlits pW2 pWvec p40.1 iInit p40.2.2.2.1) .nil) fun Js1 =>
    fs_pass2_body_expr hp tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec ncand
      p40.2.2.2.2.1 p40.2.1 p40.1 cv64 p40.2.2.1 p40.2.2.2.1 Js.1 Js1.1) .nil)
  fun Js => .jump Js.1 (.var wstkInit, (.var ticksInit, (.imm true, (.imm false, (.imm 0, ())))))

/-! ## 3. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem fp_zext32 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)
private theorem fp_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem fp_addr4 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem fp_addr4_z (b : BitVec 64) (idx : BitVec 32) :
    b + idx.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  fp_addr4 b _ (fp_zext32 idx)
private theorem fp_addr8_z (b : BitVec 64) (idx : BitVec 32) :
    b + idx.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [fp_zext32, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem fp_cref_bounds {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cref : BitVec 32}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    cref.toNat < vs.arena.length ∧ cref.toNat + 2 < vs.arena.length ∧
    cref.toNat < 0x80000000 ∧ (cref.setWidth 64 + 2#64).toNat = cref.toNat + 2 := by
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hwf := (hst.core.witness.arena.refs_wf cref.toNat hcr_ref).1
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have h2 : cref.toNat + 2 < vs.arena.length := har_len.symm ▸ Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hwf)
    hst.core.bounds.arena_len_le
  have h0 : cref.toNat < vs.arena.length := Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) h2
  have h29 : cref.toNat + 2 < 2 * 2 ^ 28 := Nat.lt_trans (har_len ▸ h2) hac
  refine ⟨h0, h2, Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) (Nat.lt_trans h29 (by decide)), ?_⟩
  rw [fp_add64 (by rw [fp_zext32]; exact Nat.lt_trans h29 (by decide)), fp_zext32]; rfl
private theorem fp_ci_bounds {ci ncand : BitVec 64} {cap len : Nat} (hci : ci.toNat < ncand.toNat)
    (hnc : ncand.toNat ≤ cap / 2) (hcap : cap < dimacsBound) (hlen : len = cap) :
    2 * ci.toNat + 1 < len ∧ (ci <<< (1 : Nat) + 1#64).toNat = 2 * ci.toNat + 1 ∧
    (ci + 1#64).toNat = ci.toNat + 1 := by
  unfold dimacsBound at hcap
  have h2le : 2 * (ci.toNat + 1) ≤ cap :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans hci hnc)) (Nat.mul_div_le cap 2)
  have h21 : 2 * ci.toNat + 1 < cap := by
    rw [Nat.mul_succ] at h2le; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2le
  have h21_64 : 2 * ci.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.lt_trans h21 hcap) (by decide)
  have hsh : (ci <<< (1 : Nat)).toNat = 2 * ci.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self _) h21_64)]
  refine ⟨hlen.symm ▸ h21, ?_, ?_⟩
  · rw [fp_add64 (b := 1#64) (hsh.symm ▸ h21_64), hsh]; rfl
  · rw [fp_add64 (b := 1#64) (Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) 1) h21_64)]; rfl

private theorem fp_cfg_mv {h1 h2 : FullHdr} (hc : h1.CfgEq h2) : h1.max_vars = h2.max_vars :=
  (congrArg FullHdrCfg.max_vars hc).symm

section SepKit
variable {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
private theorem fp_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem fp_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem fp_mid_ld {A B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C) m) (hl : ∀ {m1}, B m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  fp_ld_l hm fun h1 => fp_ld_l (sep_comm A B ▸ h1) hl
private theorem fp_mid_st {A B B' C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C) m) (hs : ∀ {m1}, B m1 → storeOk m1 t a ∧ B' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ B' ⋆ C) (storeMem m t a v) :=
  fp_st_l hm fun h1 =>
    let ⟨hok, h'⟩ := fp_st_l (sep_comm A B ▸ h1) hs; ⟨hok, sep_comm B' A ▸ h'⟩
private theorem fp_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
      (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem fp_hdr_ld_base {val : BitVec 64} {off : Nat} {m0 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : h.At hp = m0) :
    loadVal m0 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m0 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem fp_hdr_st_base {h1 : FullHdr} {v0 v : BitVec 64} {off : Nat} {m0 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h.At hp = m0) : storeOk m0 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m0 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m0 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hu, FC.bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem fp_carve_iff {H A B C R : Mem 64 → Prop} (he : C = (A ⋆ B)) :
    (H ⋆ C ⋆ R) m ↔ (H ⋆ A ⋆ (B ⋆ R)) m := by
  rw [he, ← sep_assoc H A B, sep_assoc (H ⋆ A) B R]
private theorem fp_ld_scr {i : Nat} (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hi : i < vs.scratch_buf.length) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.scratch_buf[i]'hi) :=
  fp_mid_ld hm fun h0 => loadVal_array (by decide) hi (fs_carve_scr h vs ▸ h0)
private theorem fp_ld_arena {i : Nat} (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hi : i < vs.arena.length) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  fp_mid_ld hm fun h0 => loadVal_array (by decide) hi (fs_carve_arena h vs ▸ h0)
private theorem fp_ld_w2 {i : Nat} (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hi : i < vs.work_stk2.length) :
    loadVal m i32 (h.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.work_stk2[i]'hi) :=
  fp_mid_ld hm fun h0 => loadVal_array (by decide) hi (fs_carve_w2 h vs ▸ h0)
private theorem fp_ld_tmp {i : Nat} (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hi : i < vs.tmp_lits.length) :
    loadVal m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.tmp_lits[i]'hi) :=
  fp_mid_ld hm fun h0 =>
    fp_ld_l (fs_carve_clearLm h vs ▸ h0) fun h1 => loadVal_array (by decide) hi h1
private theorem fp_st_w2 {i : Nat} (hi : i < vs.work_stk2.length) (v : BitVec 32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m) :
    storeOk m i32 (h.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) ∧
    (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs (vs.set .work_stk2 (vs.work_stk2.set i v)) ⋆ R)
      (storeMem m i32 (h.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) v) := by
  have h1 := fp_mid_st hm fun h0 => store_array (t := i32) v (by decide) hi (fs_carve_w2 h vs ▸ h0)
  have hrest := ArrSet.congr_vals (h := h) (as := congFwdSubsumeArrs.filter (· ∉ [.work_stk2]))
    (vs := vs) (vs' := vs.set .work_stk2 (vs.work_stk2.set i v)) fun a ha => by
      have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf
      exact ArrVals.get_set_ne vs (a := .work_stk2) (b := a)
        (fun he => hf (by subst he; decide)) _
  have heq : (array (t := i32) h.work_stk2 (vs.work_stk2.set i v) ⋆
      ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vs) =
      ArrSet h congFwdSubsumeArrs (vs.set .work_stk2 (vs.work_stk2.set i v)) := by
    rw [fs_carve_w2, hrest]; rfl
  exact ⟨h1.1, heq ▸ h1.2⟩
private theorem fp_st_arena {i : Nat} (hi : i < vs.arena.length) (v : BitVec 32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m) :
    storeOk m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) ∧
    (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs (vs.set .arena (vs.arena.set i v)) ⋆ R)
      (storeMem m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) v) := by
  have h1 := fp_mid_st hm fun h0 =>
    store_array (t := i32) v (by decide) hi (fs_carve_arena h vs ▸ h0)
  have hrest := ArrSet.congr_vals (h := h) (as := congFwdSubsumeArrs.filter (· ∉ [.arena]))
    (vs := vs) (vs' := vs.set .arena (vs.arena.set i v)) fun a ha => by
      have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf
      exact ArrVals.get_set_ne vs (a := .arena) (b := a)
        (fun he => hf (by subst he; decide)) _
  have heq : (array (t := i32) h.arena (vs.arena.set i v) ⋆
      ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vs) =
      ArrSet h congFwdSubsumeArrs (vs.set .arena (vs.arena.set i v)) := by
    rw [fs_carve_arena, hrest]; rfl
  exact ⟨h1.1, heq ▸ h1.2⟩
private theorem fp_st_lm {i : Nat} (hi : i < vs.lit_mark.length) (v : BitVec 8)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m) :
    storeOk m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
    (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs (vs.set .lit_mark (vs.lit_mark.set i v)) ⋆ R)
      (storeMem m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) v) := by
  have h1 := fp_mid_st hm fun h0 => fp_st_l (fs_carve_clearLm h vs ▸ h0) fun h2 =>
    fp_st_r (t := i8) v (by decide) hi h2
  have hrest := ArrSet.congr_vals (h := h)
    (as := congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark]))
    (vs := vs) (vs' := vs.set .lit_mark (vs.lit_mark.set i v)) fun a ha => by
      have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf
      exact ArrVals.get_set_ne vs (a := .lit_mark) (b := a)
        (fun he => hf (by subst he; decide)) _
  have heq : (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.lit_mark (vs.lit_mark.set i v) ⋆
      ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark])) vs) =
      ArrSet h congFwdSubsumeArrs (vs.set .lit_mark (vs.lit_mark.set i v)) := by
    rw [fs_carve_clearLm, hrest]; rfl
  exact ⟨h1.1, heq ▸ h1.2⟩
end SepKit

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem fp_wp_hdr {h : FullHdr} {hp val : BitVec 64} {P R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ P ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, fp_ld_l hm fun a => fp_ld_l a (fp_hdr_ld_base hoff hs), hk⟩
private theorem fp_wp_st_hdr {h h1 : FullHdr} {hp v0 : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {off : Nat} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hcfg : h.CfgEq h1) (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ m', (Eq (h1.At hp) ⋆ ArrSet h1 congFwdSubsumeArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store v (.var p.1) k) m :=
  head_wp_add rfl rfl <|
    let hr := fp_st_l hm fun a => fp_st_l a (fp_hdr_st_base hoff hs hu)
    ⟨hr.1, hk _ (ArrSet.congr_hdr hcfg ▸ hr.2)⟩
private theorem fp_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (fp_addr4 base idx hn).symm ▸ hl, hk⟩
private theorem fp_wp_ld32_z {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_zext rfl (by decide) <| fp_wp_ld32 (fp_zext32 idx) hl hk
private theorem fp_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e1 m) (hF : va ≠ vb → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem fp_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e1 m) (hF : va = vb → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem fp_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e1 m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
end HeadKit

/-! ## 4. Shared `markGarb`, Push, & Unit WP Helpers -/

private theorem fs_mark_garb_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp : BitVec 64} {cref chdr csz : BitVec 32} {isRed : Bool}
    {k : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr_arr : cref.toNat < vs.arena.length)
    (hchdr : vs.arena[cref.toNat]'hcr_arr = chdr)
    (htail : FwdArenaTail h0 vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ h_d m_d,
      let vsm := vs.set .arena (vs.arena.set cref.toNat (chdr ||| 524288#32))
      h_d.CfgEq h → h_d.arena_len = h.arena_len →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h_d vs0 vsm →
      FwdArenaTail h0 vs0 vsm →
      (Eq (h_d.At hp) ⋆ ArrSet h_d congFwdSubsumeArrs vsm ⋆ R) m_d → wp Γ Q X k m_d) :
    wp Γ Q X
      (.let_ ⟨.zext 32 64, (.var cref, ())⟩ fun pm1 =>
       .let_ ⟨.mul i64, (.var pm1.1, (.imm 4, ()))⟩ fun pm2 =>
       .let_ ⟨.add i64, (.var h.arena, (.var pm2.1, ()))⟩ fun pm3 =>
       .let_ ⟨.or i32, (.var chdr, (.imm 524288, ()))⟩ fun pm4 =>
       .store (t := i32) (.var pm4.1) (.var pm3.1)
         (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg1 => .load i64 (.var pg1.1) fun ldg =>
          .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
          .let_ ⟨.zext 32 64, (.var csz, ())⟩ fun pg3 =>
          .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
          .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg5 =>
          .store (t := i64) (.var pg4.1) (.var pg5.1) (fs_dec_red_irred_expr hp isRed k))) m := by
  let vsm := vs.set .arena (vs.arena.set cref.toNat (chdr ||| 524288#32))
  have hvsm_eq : vs.set .arena (vs.arena.set cref.toNat
      ((vs.arena[cref.toNat]'hcr_arr) ||| 0x00080000#32)) = vsm := by rw [hchdr]
  have hs := fp_st_arena hcr_arr (chdr ||| 524288#32) hm
  have ha := fp_addr4_z h.arena cref
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_or rfl rfl <| ⟨ha.symm ▸ hs.1, ?_⟩
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsm ⋆ R) _ := ha.symm ▸ hs.2
  refine fp_wp_hdr (by decide) h.slice_arena_garbage hm1 <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    fp_wp_st_hdr (by decide) h.slice_arena_garbage
      (h.set_arena_garbage_toBytes (h.arena_garbage + 3#64 + csz.setWidth 64)) rfl hm1 fun m2 hm2 =>
      ?_
  have hstm : CongCoreState F0 F_cur congFwdSubsumeArrs h0
      (h.set_arena_garbage (h.arena_garbage + 3#64 + csz.setWidth 64)) vs0 vsm :=
    hvsm_eq ▸ fs_coreState_markGarb hst hcr_ref hcr_arr (h.arena_garbage + 3#64 + csz.setWidth 64)
  have htailm : FwdArenaTail h0 vs0 vsm :=
    hvsm_eq ▸ fs_arenaTail_markGarb htail hst.hdr.arena_len hst.core.witness.arena hcr_ref hcr_arr
  exact fs_dec_red_irred_wp Γ hstm hm2 fun h_d m_d hcfg_d hal_d _ hst_d hm_d =>
    hk h_d m_d hcfg_d hal_d hst_d htailm hm_d

private theorem fs_pass2_push_wp (Γ : Env) (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mc : Mem 64} {hp : BitVec 64}
    {msz cref lr : Val i32} {cRed canP anyP : Bool} {Jo2 : Cont [i64, .bool, .bool]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hlr_ok : lr = 0xFFFFFFFF#32 ∨ lr.toNat < 2 * h.cur_vars.toNat)
    (hmc : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mc)
    (hJo2 : ∀ (h' : FullHdr) (vs' : ArrVals) (canP' anyP' : Bool) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      vs'.lit_mark = vs.lit_mark → vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jo2 (h'.watch_stk, canP', anyP', ()) m') :
    wp Γ Q X (fs_pass2_push_expr hp h.work_stk2 msz cref lr cRed canP anyP h.watch_stk Jo2) mc := by
  have hcr_lt31 := (fp_cref_bounds hst hcr_ref).2.2.1
  have hcr_ne : cref ≠ 0xFFFFFFFF#32 := fun he => by rw [he] at hcr_lt31; revert hcr_lt31; decide
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hst.core.witness.watches
    unfold ModeWatchesInv at hw; simpa [hst.core.dense_nonzero] using hw
  unfold fs_pass2_push_expr
  refine head_wp_jnz rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl (hJo2 h vs canP anyP mc rfl rfl hst rfl rfl rfl hmc))
  refine fp_jnz_ne (va := lr) (vb := 0xFFFFFFFF#32) rfl rfl (fun hlr_ne => ?_)
    (fun _ => head_wp_jump rfl rfl (hJo2 h vs canP anyP mc rfl rfl hst rfl rfl rfl hmc))
  have hlr_lt : lr.toNat < 2 * h.cur_vars.toNat := hlr_ok.resolve_left hlr_ne
  refine wp_join_group (ts := [i32])
    (fun pt mt => mt = mc ∧ pt.1 = if cRed then 0x40000000#32 else 0#32)
    (fun _ pt mt ⟨hmt, hpt⟩ => by
      subst hmt; rw [Blocks.get_here]
      have hw0 := fs_w0_pack_props cRed msz; rw [← hpt] at hw0
      let w0p := 536870912#32 ||| pt.1 ||| (msz &&& 536870911#32)
      refine head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
        wp_join_group (ts := [i64, .bool, .bool])
          (fun pw mop => ∃ h' vs', pw.1 = h'.watch_stk ∧ h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧
            CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' ∧
            vs'.lit_mark = vs.lit_mark ∧ vs'.arena = vs.arena ∧ vs'.scratch_buf = vs.scratch_buf ∧
            (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) mop)
          (fun _ pw mop ⟨h', vs', hw_eq, hcfg', hal', hst', hlm', har', hsc', hmop⟩ => by
            rw [Blocks.get_here]; exact head_wp_jump rfl rfl
              (hw_eq ▸ hJo2 h' vs' pw.2.1 pw.2.2.1 mop hcfg' hal' hst' hlm' har' hsc' hmop))
          fun Jw hJw => head_wp_call rfl <| hWatchPush _ _ _ _ ?_
      refine ⟨h, vs, _, cg_watchHdrBounds_of_denseHdr hst.core.bounds,
        fun a ha => hst.arr_lens a (watchPushArrs_sub_fwdSubsume ha), hdw.layout,
        fun h1 => absurd h1 (by decide), fun _ => ⟨by simpa [w0p] using hw0.2.1, hcr_ne⟩,
        (fp_carve_iff (fs_carve_watchPush h vs)).mp hmc, ?_⟩
      intro ok wvec' wstk' wsort' wlen' wu' m_wp _h' _vs' hwb' hlen_wp hlay' hoth hok_t hok_f hm_wp
      let h' := pushWatchHdr h wlen' wu'
      let vs' := cgOverlay watchPushArrs
        (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') vs
      have hcfg' : h'.CfgEq h := rfl
      have hst' := fs_coreState_of_pushWatch hst hwb' hlen_wp hlay' hoth
        (fun ht => let ⟨h1, _, h3, h4, h5, h6⟩ := hok_t ht; ⟨h1, h3, h4, h5, h6 rfl⟩)
        (fun hf hl => (hok_f hf).1 hl)
        ⟨by simpa [w0p] using hw0.1, hcr_lt31, hcr_ref, by simpa [w0p] using hw0.2.2⟩
      have hlm' : vs'.lit_mark = vs.lit_mark := cgOverlay_not_mem (a := .lit_mark) (by decide)
      have har' : vs'.arena = vs.arena := cgOverlay_not_mem (a := .arena) (by decide)
      have hsc' : vs'.scratch_buf = vs.scratch_buf :=
        cgOverlay_not_mem (a := .scratch_buf) (by decide)
      have hm_pack : (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m_wp := by
        have hcarve := cgOverlay_arrSet (h := h') (vs_rest := vs)
          (vs_sub := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort')
          watchPushArrs_sub_fwdSubsume congFwdSubsumeArrs_nodup (by decide)
        rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl] at hcarve
        exact (fp_carve_iff hcarve).mpr hm_wp
      refine head_wp_jnz rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl <|
        hJw (h.watch_stk, false, anyP, ()) m_wp ⟨h', vs', rfl, hcfg', rfl, hst', hlm', har', hsc',
          hm_pack⟩)
      have hw2_len' : vs'.work_stk2.length = 2 * h'.max_vars.toNat :=
        hst'.arr_lens .work_stk2 (by decide)
      have hlr_w2 : lr.toNat < vs'.work_stk2.length := hw2_len'.symm ▸
        Nat.lt_of_lt_of_le hlr_lt (Nat.mul_le_mul_left 2 hst.core.bounds.cur_vars_le)
      have hs := fp_st_w2 hlr_w2 ((vs'.work_stk2[lr.toNat]'hlr_w2) + 1#32) hm_pack
      have ha := fp_addr4_z h'.work_stk2 lr
      refine fp_wp_hdr (by decide) h'.slice_watch_stk hm_pack <|
        head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        fp_wp_ld32_z (fp_ld_w2 hm_pack hlr_w2) <| head_wp_add rfl rfl <|
        ⟨ha.symm ▸ hs.1, head_wp_jump rfl rfl ?_⟩
      let w2' := vs'.work_stk2.set lr.toNat ((vs'.work_stk2[lr.toNat]'hlr_w2) + 1#32)
      let vs'' := vs'.set .work_stk2 w2'
      refine hJw (h'.watch_stk, canP, true, ()) _ ⟨h', vs'', rfl, hcfg', rfl,
        fs_coreState_set_arr hst' (a := .work_stk2) (by decide) (List.length_set.trans hw2_len'),
        (ArrVals.get_set_ne vs' (a := .work_stk2) (b := .lit_mark) (by decide) w2').trans hlm',
        (ArrVals.get_set_ne vs' (a := .work_stk2) (b := .arena) (by decide) w2').trans har',
        (ArrVals.get_set_ne vs' (a := .work_stk2) (b := .scratch_buf) (by decide) w2').trans hsc',
        ha.symm ▸ hs.2⟩)
    fun _ hJt => head_wp_jnz (vc := cRed) rfl
      (fun h => head_wp_jump rfl rfl (hJt (1073741824#32, ()) mc ⟨rfl, by rw [h]; rfl⟩))
      (fun h => head_wp_jump rfl rfl (hJt (0#32, ()) mc ⟨rfl, by rw [h]; rfl⟩))

private theorem fs_pass2_unit_wp (Γ : Env) (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mk : Mem 64} {hp : BitVec 64}
    {cref chdr csz : Val i32} {cRed : Bool} {kOk : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hcsz : arenaClauseSize vs.arena cref.toNat = csz.toNat)
    (hcr_arr : cref.toNat < vs.arena.length)
    (hcr_hdr : vs.arena[cref.toNat]'hcr_arr = chdr)
    (htmp0 : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hlm1 : FsMarkOk h.max_vars.toNat h.cur_vars.toNat 1 vs.tmp_lits vs.lit_mark)
    (hsem : FsRedSem F_cur vs.arena vs.tmp_lits cref.toNat csz.toNat 1)
    (htail : FwdArenaTail h0 vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mk)
    (hkOk : ∀ h' vs' m', h'.CfgEq h → h'.arena_len = h.arena_len →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' → CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → wp Γ Q X kOk m')
    (hRet20 : ∀ h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' → CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (20#64, ()) m') :
    wp Γ Q X
      (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu1 =>
       .let_ ⟨.mul i64, (.var pu1.1, (.imm 4, ()))⟩ fun pu2 =>
       .let_ ⟨.add i64, (.var h.tmp_lits, (.var pu2.1, ()))⟩ fun pu3 =>
       .load i32 (.var pu3.1) fun u0 =>
       .let_ ⟨.zext 32 64, (.var u0, ())⟩ fun pu4 =>
       .let_ ⟨.add i64, (.var h.lit_mark, (.var pu4.1, ()))⟩ fun pu5 =>
       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun pu6 =>
       .store (t := i8) (.var pu6.1) (.var pu5.1)
         (.let_ ⟨.zext 32 64, (.var cref, ())⟩ fun pm1 =>
          .let_ ⟨.mul i64, (.var pm1.1, (.imm 4, ()))⟩ fun pm2 =>
          .let_ ⟨.add i64, (.var h.arena, (.var pm2.1, ()))⟩ fun pm3 =>
          .let_ ⟨.or i32, (.var chdr, (.imm 524288, ()))⟩ fun pm4 =>
          .store (t := i32) (.var pm4.1) (.var pm3.1)
            (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg1 =>
             .load i64 (.var pg1.1) fun ldg =>
             .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
             .let_ ⟨.zext 32 64, (.var csz, ())⟩ fun pg3 =>
             .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
             .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg5 =>
             .store (t := i64) (.var pg4.1) (.var pg5.1)
               (fs_dec_red_irred_expr hp cRed
                 (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu7 =>
                  .let_ ⟨.mul i64, (.var pu7.1, (.imm 4, ()))⟩ fun pu8 =>
                  .let_ ⟨.add i64, (.var h.tmp_lits, (.var pu8.1, ()))⟩ fun pu9 =>
                  .load i32 (.var pu9.1) fun u0b =>
                  .call "kissat_assign_unit" (as := [i64, i32]) (bs := [.bool])
                    (Arg.var hp, (Arg.var u0b, ())) fun pok =>
                  .jnz (.var pok.1) kOk (.ret (.imm 20, ()))))))) mk := by
  have hcv_le := hst.core.bounds.cur_vars_le
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hst.arr_lens .tmp_lits (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst.arr_lens .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hcv_pos : 0 < h.cur_vars.toNat := Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt_zero _ (by rw [h0] at htmp0; exact htmp0)
  have h0_tmp : 0 < vs.tmp_lits.length := htmp_len.symm ▸ Nat.lt_of_lt_of_le hcv_pos hcv_le
  let u0 := vs.tmp_lits[0]'h0_tmp
  have hu0_lt : u0.toNat < 2 * h.cur_vars.toNat := by
    simpa [u0, List.getElem?_eq_getElem h0_tmp] using htmp0
  have hu0_lm : u0.toNat < vs.lit_mark.length :=
    hlm_len.symm ▸ Nat.lt_of_lt_of_le hu0_lt (Nat.mul_le_mul_left 2 hcv_le)
  let lm' := vs.lit_mark.set u0.toNat 0#8
  have hclr : CongLitMarksClear h.max_vars.toNat lm' := fsMarkOk_clear_done (msz := 1)
    (tmp := vs.tmp_lits)
    (fs_lm_clear_step (k := 0) (by decide) h0_tmp hu0_lm (fsMarkOk_clear_zero hlm1))
  let vs_cl := vs.set .lit_mark lm'
  have hst_cl : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_cl :=
    fs_coreState_set_arr hst (a := .lit_mark) (by decide) (List.length_set.trans hlm_len)
  have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [u0.toNat]) := by
    have h1 := fs_msz1_entails har_len hst.core hcr_ref hng hcsz hsem
    simpa [u0, List.getElem?_eq_getElem h0_tmp] using h1
  have hs_lm := fp_st_lm hu0_lm 0#8 hm
  have ha_lm := fp_addr8_z h.lit_mark u0
  refine head_wp_sext_lit (by decide) rfl <| fp_wp_ld32 rfl (fp_ld_tmp hm h0_tmp) <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc_lit (by decide) rfl <|
    ⟨ha_lm.symm ▸ hs_lm.1, ?_⟩
  have hm_cl : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs_cl ⋆ R) _ := ha_lm.symm ▸ hs_lm.2
  refine fs_mark_garb_wp Γ hst_cl hcr_ref hcr_arr hcr_hdr htail hm_cl
    fun h_d m_d hcfg_d hal_d hst_d htail_d hm_d => ?_
  let vs_mg := vs_cl.set .arena (vs_cl.arena.set cref.toNat (chdr ||| 524288#32))
  have htmp_d_ptr : h.tmp_lits = h_d.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfg_d
  have hld_u0b : loadVal m_d i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * 0)) = some u0 :=
    htmp_d_ptr ▸ fp_ld_tmp hm_d h0_tmp
  refine head_wp_sext_lit (by decide) rfl <| fp_wp_ld32 rfl hld_u0b <|
    head_wp_call rfl <| hAddUnit _ _ _ _ ?_
  refine ⟨F0, F_cur, h_d, vs_mg,
    ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs_mg ⋆ R,
    cg_assignUnitOk_of_core hst_d.core.bounds
      (fun a ha => hst_d.arr_lens a (assignUnitArrs_sub_fwdSubsume ha)) hst_d.core.witness,
    fun _ => hent_u, (fp_carve_iff (fs_carve_assignUnit h_d vs_mg)).mp hm_d, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs1 m1 _h1 hpost1 hm1
  let h1 := assignUnitHdr h_d te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hst1 := cg_coreState_of_assignUnit hst_d hpost1
  have htail1 : FwdArenaTail h0 vs0 vs1 := fun idx hidx => by
    have har1 : vs1.arena = vs_mg.arena := hpost1.unowned_eq .arena (by decide)
    rw [har1]; exact htail_d idx hidx
  have hlm1' : CongLitMarksClear h1.max_vars.toNat vs1.lit_mark := by
    have hne_lm : vs1.lit_mark = lm' := hpost1.unowned_eq .lit_mark (by decide)
    have hmv_d : h_d.max_vars = h.max_vars := (congrArg FullHdrCfg.max_vars hcfg_d).symm
    change CongLitMarksClear h_d.max_vars.toNat vs1.lit_mark
    rw [hne_lm, hmv_d]; exact hclr
  have hsc1 : vs1.scratch_buf = vs.scratch_buf := hpost1.unowned_eq .scratch_buf (by decide)
  have hm1_pack : (Eq (h1.At hp) ⋆ ArrSet h1 congFwdSubsumeArrs vs1 ⋆ R) m1 := by
    have hrest : ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs_mg =
        ArrSet h1 (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs1 :=
      (ArrSet.congr_vals fun a ha => by
        have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf
        exact (hpost1.unowned_eq a hf).symm).trans (ArrSet.congr_hdr rfl)
    exact (fp_carve_iff (hrest ▸ fs_carve_assignUnit h1 vs1)).mpr hm1
  refine head_wp_jnz rfl (fun _ => hkOk h1 vs1 m1 hcfg_d hal_d hst1 htail1 hlm1' hsc1 hm1_pack)
    fun hok_f => head_wp_ret rfl <| hRet20 h1 vs1 m1 hst1 htail1 hlm1' ?_ hm1_pack
  exact (hpost1.on_false_lt (by
    change u0.toNat < 2 * h_d.cur_vars.toNat
    rw [hst_d.hdr.cur_vars, hst.hdr.cur_vars.symm]; exact hu0_lt) hok_f).1

/-! ## 5. Pass-2 Body & Loop (`fs_pass2_body_wp`, `fs_pass2_wp`) -/

private theorem fs_pass2_body_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64} {hp : BitVec 64}
    {tl ncand ci tk2 : Val i64} {canP anyP : Bool}
    {Js : Cont [i64, i64, .bool, .bool, i64]} {Js1 : Cont []}
    (hnc_le : ncand.toNat ≤ h.scratch_cap.toNat / 2)
    (_hci_le : ci.toNat ≤ ncand.toNat) (_htk2_le : tk2.toNat ≤ tl.toNat)
    (htl_le : tl.toNat ≤ 0x7FFFFFFFFFFFFFFF)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs.scratch_buf ncand.toNat)
    (hm2 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m2)
    (hJs : ∀ (h' : FullHdr) (vs' : ArrVals) (tk' : Val i64) (canP' anyP' : Bool) (ci' : Val i64)
      (m' : Mem 64), h'.CfgEq h → h'.arena_len = h.arena_len → ci.toNat < ncand.toNat →
      ci'.toNat = ci.toNat + 1 → tk'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' → CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Js (h'.watch_stk, tk', canP', anyP', ci', ()) m')
    (hJs1 : Js1 () m2)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' → CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass2_body_expr hp tl h.repr h.arena h.values h.lit_mark h.tmp_lits
      h.scratch_buf h.work_stk2 h.watch_vec ncand ci tk2 h.watch_stk h.cur_vars
      canP anyP Js Js1) m2 := by
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  unfold fs_pass2_body_expr
  refine fp_jnz_ult (va := ci) (vb := ncand) rfl rfl (fun hci_lt => ?_)
    (fun _ => head_wp_jump rfl rfl hJs1)
  refine fp_jnz_ult (va := tk2) (vb := tl) rfl rfl (fun htk2_lt => ?_)
    (fun _ => head_wp_jump rfl rfl hJs1)
  refine fp_wp_hdr (by decide) h.slice_inconsistent hm2 <|
    fp_jnz_eq (va := h.inconsistent) (vb := 0#64) rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl hJs1)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hst.arr_lens .scratch_buf (by decide)
  obtain ⟨hci2_lt, hci21, hci1⟩ :=
    fp_ci_bounds hci_lt hnc_le hst.core.caps.scratch_cap_lt hscr_len
  have htk21 : (tk2 + 1#64).toNat = tk2.toNat + 1 :=
    fp_add64 (b := 1#64) (Nat.lt_of_le_of_lt (Nat.le_trans htk2_lt htl_le) (by decide))
  have htk21_le : (tk2 + 1#64).toNat ≤ tl.toNat := htk21 ▸ htk2_lt
  let cref := vs.scratch_buf[2 * ci.toNat + 1]'hci2_lt
  have hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    have h0 := hpairs ci.toNat hci_lt
    dsimp only at h0
    rw [List.getElem?_eq_getElem hci2_lt, Option.getD_some] at h0
    exact hst.arena_refs.symm ▸ h0
  obtain ⟨hcr_arr, hcr2_arr, _, hcr2_n⟩ := fp_cref_bounds hst hcr_ref
  let chdr := vs.arena[cref.toNat]'hcr_arr
  let csz := vs.arena[cref.toNat + 2]'hcr2_arr
  have hcsz_eq : arenaClauseSize vs.arena cref.toNat = csz.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_arr, Option.getD_some]
  refine head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm (c := 1) rfl rfl <|
    head_wp_add rfl rfl <| fp_wp_ld32 hci21 (fp_ld_scr hm2 hci2_lt) <|
    fp_wp_ld32_z (fp_ld_arena hm2 hcr_arr) <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| fp_wp_ld32 hcr2_n (fp_ld_arena hm2 hcr2_arr) <|
    head_wp_add rfl rfl <| wp_join_group (ts := []) (fun _ msk => msk = m2)
      (fun _ _ msk hmsk => by
        cases hmsk; rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJs h vs (tk2 + 1#64) canP anyP (ci + 1#64) m2 rfl rfl hci_lt hci1 htk21_le hst htail
            hlm hpairs hm2) fun Js2 hJs2 => ?_
  refine head_wp_and rfl rfl <| fp_jnz_ne (va := chdr &&& 524288#32) (vb := 0#32) rfl rfl
    (fun _ => head_wp_jump rfl rfl (hJs2 () m2 rfl))
    fun hgarb0 => fp_jnz_ult (va := csz) (vb := 3#32) rfl rfl
      (fun _ => head_wp_jump rfl rfl (hJs2 () m2 rfl)) fun _ => ?_
  have hng_c : arenaClauseGarb vs.arena cref.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [List.getElem?_eq_getElem hcr_arr, Option.getD_some]; exact fs_garb_false_of_and hgarb0
  refine head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <|
    wp_join_group (ts := [.bool, .bool, .bool, i32, i32])
      (fun p mk => ∃ repr_k tmp_k lm_k,
        let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
        p.2.2.2.1.toNat ≤ h.cur_vars.toNat ∧
        FsMarkOk h.max_vars.toNat h.cur_vars.toNat p.2.2.2.1.toNat tmp_k lm_k ∧
        (p.1 = false → p.2.1 = false → p.2.2.1 = false →
          FsRedSem F_cur vs.arena tmp_k cref.toNat csz.toNat p.2.2.2.1.toNat) ∧
        (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk)
      ?_ (fun _ hJk => fs_reduce_k_wp Γ hFind hst hlm hcr_ref hng_c hcsz_eq hm2
        fun sat taut ovf msz k_r mk h => hJk (sat, taut, ovf, msz, k_r, ()) mk h)
  rintro _ ⟨sat, taut, ovf, msz, _k, ⟨⟩⟩ mk
    ⟨repr_k, tmp_k, lm_k, hstk, hmsz_cv, hmk_ok, hsem_ok, hmk⟩
  rw [Blocks.get_here]
  let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
  have hpairs_k : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vsk.scratch_buf ncand.toNat := hpairs
  refine wp_join_group (ts := []) (fun _ mm => mm = mk ∧ (sat = true ∨ taut = true))
    (fun _ _ mm ⟨hmm, _⟩ => by
      subst hmm; rw [Blocks.get_here]
      refine fs_clear_lm_wp Γ hstk hmk hmsz_cv hmk_ok fun lm' mc hstc hclrc hmc =>
        fs_mark_garb_wp Γ hstc hcr_ref hcr_arr rfl htail hmc
          fun h_d m_d hcfg_d hal_d hst_d htail_d hm_d => head_wp_add rfl rfl <|
          head_wp_jump rfl rfl ?_
      have hmv_d : h_d.max_vars = h.max_vars := (congrArg FullHdrCfg.max_vars hcfg_d).symm
      rw [show h.watch_stk = h_d.watch_stk from congrArg FullHdrCfg.watch_stk hcfg_d]
      exact hJs h_d _ (tk2 + 1#64) canP anyP (ci + 1#64) m_d hcfg_d hal_d hci_lt hci1 htk21_le
        hst_d htail_d (hmv_d ▸ hclrc) hpairs_k hm_d) fun Js4 hJs4 => ?_
  refine head_wp_jnz (vc := sat) rfl
    (fun hsat => head_wp_jump rfl rfl (hJs4 () mk ⟨rfl, Or.inl hsat⟩))
    fun hsat_f => head_wp_jnz (vc := taut) rfl
      (fun htaut => head_wp_jump rfl rfl (hJs4 () mk ⟨rfl, Or.inr htaut⟩))
    fun htaut_f => head_wp_jnz (vc := ovf) rfl
      (fun _ => fs_clear_lm_wp Γ hstk hmk hmsz_cv hmk_ok fun lm' mc hstc hclrc hmc =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJs h (vsk.set .lit_mark lm') (tk2 + 1#64) canP anyP (ci + 1#64) mc rfl rfl hci_lt hci1
            htk21_le hstc htail hclrc hpairs_k hmc)
    fun hovf_f => fp_jnz_eq (va := msz) (vb := 0#32) rfl rfl (fun hmsz0 => ?_) fun _ =>
      fp_jnz_eq (va := msz) (vb := 1#32) rfl rfl (fun hmsz1 => ?_) fun _ => ?_
  · have hmsz0' : msz.toNat = 0 := by rw [hmsz0]; rfl
    have hu_cur : (cnfOfClauses F_cur).Unsat := fs_msz0_unsat (vs := vsk) har_len hstk.core hcr_ref
      hng_c hcsz_eq (hmsz0' ▸ hsem_ok hsat_f htaut_f hovf_f)
    refine fp_wp_st_hdr (by decide) h.slice_inconsistent (h.set_inconsistent_toBytes 1#64) rfl hmk
      fun mi hmi => head_wp_ret rfl <| hQ 20#64 (h.set_inconsistent 1#64) vsk mi
        (fs_coreState_set_inc hstk hu_cur 1#64) htail
        (fun l hl => (hmk_ok.2 l hl).elim id fun ⟨j, hj, _⟩ =>
          absurd (hmsz0' ▸ hj) (Nat.not_lt_zero j))
        (Or.inr rfl) (fun _ => hstk.core.witness.ext_sound.2 hu_cur) hmi
  · have hmsz1' : msz.toNat = 1 := by rw [hmsz1]; rfl
    have htmp0 : (vsk.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
      hmk_ok.1 0 (hmsz1'.symm ▸ Nat.zero_lt_one)
    have hsem1 : FsRedSem F_cur vsk.arena vsk.tmp_lits cref.toNat csz.toNat 1 :=
      hmsz1' ▸ hsem_ok hsat_f htaut_f hovf_f
    refine fs_pass2_unit_wp Γ hAddUnit hstk hcr_ref hng_c hcsz_eq hcr_arr rfl htmp0
      (hmsz1' ▸ hmk_ok) hsem1 htail hmk
      (fun h' vs' m' hcfg' hal' hst' htail' hlm' hsc' hm' => head_wp_add rfl rfl <|
        head_wp_jump rfl rfl <| by
          rw [show h.watch_stk = h'.watch_stk from congrArg FullHdrCfg.watch_stk hcfg']
          exact hJs h' vs' (tk2 + 1#64) canP anyP (ci + 1#64) m' hcfg' hal' hci_lt hci1 htk21_le
            hst' htail' hlm' (hsc'.symm ▸ hpairs) hm')
      fun h' vs' m' hst' htail' hlm' hu hm' =>
        hQ 20#64 h' vs' m' hst' htail' hlm' (Or.inr rfl) (fun _ => hu) hm'
  · refine fs_subsumption_wp Γ hFind hstk (tl := tl) htk21_le hcr_ref hng_c hcsz_eq hmk ?_
    intro tk_k _ lr _ sub_k vs_cl m_cl htkk_le hlr_ok hst_cl hne_cl hm_cl
    have hmk_cl : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat vs_cl.tmp_lits
        vs_cl.lit_mark := by
      have ht : vs_cl.tmp_lits = vsk.tmp_lits := hne_cl .tmp_lits (by decide)
      have hl : vs_cl.lit_mark = vsk.lit_mark := hne_cl .lit_mark (by decide)
      rw [ht, hl]; exact hmk_ok
    refine fs_clear_lm_wp Γ hst_cl hm_cl hmsz_cv hmk_cl fun lm' mc hstc hclrc hmc => ?_
    let vsc := vs_cl.set .lit_mark lm'
    have har_c : vsc.arena = vs.arena := hne_cl .arena (by decide)
    have hsc_c : vsc.scratch_buf = vs.scratch_buf := hne_cl .scratch_buf (by decide)
    have hcr_ref_c : cref.toNat ∈ arenaClauseRefs vsc.arena h.arena_len.toNat := har_c ▸ hcr_ref
    have hcr_arr_c : cref.toNat < vsc.arena.length := har_c ▸ hcr_arr
    refine wp_join_group (ts := [i64, .bool, .bool])
      (fun pfin mfin => ∃ h' vs', pfin.1 = h'.watch_stk ∧ h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧
        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' ∧ FwdArenaTail h0 vs0 vs' ∧
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark ∧ vs'.scratch_buf = vs.scratch_buf ∧
        (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) mfin)
      (fun _ pfin mfin ⟨h', vs', hw_eq, hcfg', hal', hst', htail', hlm', hsc', hmfin⟩ => by
        rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hw_eq ▸
          hJs h' vs' tk_k pfin.2.1 pfin.2.2.1 (ci + 1#64) mfin hcfg' hal' hci_lt hci1 htkk_le hst'
            htail' hlm' (hsc'.symm ▸ hpairs) hmfin) fun Jfin hJfin => ?_
    refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
    · have hchdr_c : vsc.arena[cref.toNat]'hcr_arr_c = chdr := by
        revert hcr_arr_c; rw [har_c]; intro _; rfl
      refine fs_mark_garb_wp Γ hstc hcr_ref_c hcr_arr_c hchdr_c
        (fun idx hidx => by rw [har_c]; exact htail idx hidx) hmc
        fun h_d m_d hcfg_d hal_d hst_d htail_d hm_d => head_wp_jump rfl rfl <|
          hJfin (h.watch_stk, canP, anyP, ()) m_d ⟨h_d, _, congrArg FullHdrCfg.watch_stk hcfg_d,
            hcfg_d, hal_d, hst_d, htail_d, fp_cfg_mv hcfg_d ▸ hclrc, hsc_c, hm_d⟩
    · refine wp_join_group (ts := [i64, .bool, .bool])
        (fun po mo => ∃ h' vs', po.1 = h'.watch_stk ∧ h'.CfgEq h ∧ h'.arena_len = h.arena_len ∧
          CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' ∧ FwdArenaTail h0 vs0 vs' ∧
          CongLitMarksClear h'.max_vars.toNat vs'.lit_mark ∧ vs'.scratch_buf = vs.scratch_buf ∧
          (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) mo)
        (fun _ po mo hpo => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJfin po mo hpo))
        fun _ hJo2 => fs_pass2_push_wp Γ hWatchPush hstc hcr_ref_c hlr_ok hmc
          fun h' vs' canP' anyP' m' hcfg' hal' hst' hlm' har' hsc' hm' =>
            hJo2 (h'.watch_stk, canP', anyP', ()) m' ⟨h', vs', rfl, hcfg', hal', hst',
              fun idx hidx => by rw [har', har_c]; exact htail idx hidx,
              by rw [hlm', fp_cfg_mv hcfg']; exact hclrc, hsc'.trans hsc_c, hm'⟩

public theorem fs_pass2_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 sio : FullHdr} {vs0 vsio : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mio : Mem 64} {hp : BitVec 64}
    {ncand ticksInit iInit : Val i64} {tl : Val i64}
    (_hnc_gt1 : 1 < ncand.toNat) (hnc_le : ncand.toNat ≤ sio.scratch_cap.toNat / 2)
    (htk_le : ticksInit.toNat ≤ tl.toNat) (htl_le : tl.toNat ≤ 0x7FFFFFFFFFFFFFFF)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 sio vs0 vsio)
    (htail : FwdArenaTail h0 vs0 vsio)
    (hlm : CongLitMarksClear sio.max_vars.toNat vsio.lit_mark)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vsio.scratch_buf ncand.toNat)
    (hmio : (Eq (sio.At hp) ⋆ ArrSet sio congFwdSubsumeArrs vsio ⋆ R) mio)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass2_expr hp (sio.cur_vars <<< (1 : Nat)) tl sio.repr sio.arena sio.values
      sio.lit_mark sio.tmp_lits sio.scratch_buf sio.work_stk2 sio.watch_vec ncand ticksInit
      sio.watch_stk sio.cur_vars iInit) mio := by
  unfold fs_pass2_expr
  refine wp_loop_group (ts := [i64, i64, .bool, .bool, i64])
    (fun n p m2 => n = ncand.toNat - p.2.2.2.2.1.toNat ∧ ∃ h2 vs2,
      p.1 = h2.watch_stk ∧ h2.CfgEq sio ∧ h2.arena_len = sio.arena_len ∧
      p.2.2.2.2.1.toNat ≤ ncand.toNat ∧ p.2.1.toNat ≤ tl.toNat ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h2 vs0 vs2 ∧ FwdArenaTail h0 vs0 vs2 ∧
      CongLitMarksClear h2.max_vars.toNat vs2.lit_mark ∧
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs2.scratch_buf ncand.toNat ∧ (Eq (h2.At hp) ⋆ ArrSet h2 congFwdSubsumeArrs vs2 ⋆ R) m2)
    ?_ fun _ hJs => head_wp_jump rfl rfl <| hJs (ncand.toNat - (0#64 : BitVec 64).toNat)
      (sio.watch_stk, ticksInit, true, false, 0#64, ()) mio
      ⟨rfl, sio, vsio, rfl, rfl, rfl, Nat.zero_le _, htk_le, hst, htail, hlm, hpairs, hmio⟩
  rintro _ n ⟨wstk_c, tk2, canP, anyP, ci, ⟨⟩⟩ m2 ihc2
    ⟨hn, h2, vs2, hw_eq, hcfg2, hal2, hci_le, htk2_le, hst2, htail2, hlm2, hpairs2, hm2⟩
  subst hw_eq; rw [Blocks.get_here]
  have hcv2 : h2.cur_vars = sio.cur_vars := hst2.hdr.cur_vars.trans hst.hdr.cur_vars.symm
  have hsc2 : h2.scratch_cap = sio.scratch_cap := (congrArg FullHdrCfg.scratch_cap hcfg2).symm
  refine wp_join_group (ts := [])
    (fun _ mf => ∃ hf vsf, hf.CfgEq h2 ∧ CongCoreState F0 F_cur congFwdSubsumeArrs h0 hf vs0 vsf ∧
      FwdArenaTail h0 vs0 vsf ∧ CongLitMarksClear hf.max_vars.toNat vsf.lit_mark ∧
      (Eq (hf.At hp) ⋆ ArrSet hf congFwdSubsumeArrs vsf ⋆ R) mf)
    (fun _ _ mf ⟨hf, vsf, hcfgf, hstf, htailf, hlmf, hmf⟩ => by
      rw [Blocks.get_here]
      have hcvf : hf.cur_vars = sio.cur_vars := hstf.hdr.cur_vars.trans hst.hdr.cur_vars.symm
      have hcfg_f : hf.CfgEq sio := hcfgf.trans hcfg2
      rw [← hcvf, show sio.work_stk2 = hf.work_stk2 from congrArg FullHdrCfg.work_stk2 hcfg_f,
        show sio.watch_vec = hf.watch_vec from congrArg FullHdrCfg.watch_vec hcfg_f,
        show h2.watch_stk = hf.watch_stk from congrArg FullHdrCfg.watch_stk hcfgf]
      exact fs_flush_wp Γ hDenseProp hstf htailf hlmf hmf hQ) fun _ hJs1 => ?_
  rw [show sio.repr = h2.repr from congrArg FullHdrCfg.repr hcfg2,
    show sio.arena = h2.arena from congrArg FullHdrCfg.arena hcfg2,
    show sio.values = h2.values from congrArg FullHdrCfg.values hcfg2,
    show sio.lit_mark = h2.lit_mark from congrArg FullHdrCfg.lit_mark hcfg2,
    show sio.tmp_lits = h2.tmp_lits from congrArg FullHdrCfg.tmp_lits hcfg2,
    show sio.scratch_buf = h2.scratch_buf from congrArg FullHdrCfg.scratch_buf hcfg2,
    show sio.work_stk2 = h2.work_stk2 from congrArg FullHdrCfg.work_stk2 hcfg2,
    show sio.watch_vec = h2.watch_vec from congrArg FullHdrCfg.watch_vec hcfg2, ← hcv2]
  exact fs_pass2_body_wp Γ hAddUnit hFind hWatchPush (hsc2 ▸ hnc_le) hci_le htk2_le htl_le
    hst2 htail2 hlm2 hpairs2 hm2
    (fun h' vs' tk' canP' anyP' ci' m' hcfg' hal' hci_lt hci1 htk' hst' htail' hlm' hpairs' hm' =>
      ihc2 (ncand.toNat - ci'.toNat) (h'.watch_stk, tk', canP', anyP', ci', ()) m'
        (by rw [hn, hci1]; exact Nat.sub_succ_lt_self ncand.toNat ci.toNat hci_lt)
        ⟨rfl, h', vs', rfl, hcfg'.trans hcfg2, hal'.trans hal2, hci1 ▸ hci_lt, htk', hst', htail',
          hlm', hpairs', hm'⟩)
    (hJs1 () m2 ⟨h2, vs2, rfl, hst2, htail2, hlm2, hm2⟩) hQ

end LeanQbe.T.Examples.Kissat.Proofs.Congruence

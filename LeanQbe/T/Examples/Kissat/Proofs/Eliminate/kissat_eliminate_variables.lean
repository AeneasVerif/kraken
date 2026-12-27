/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarsHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_eliminate_variables`
(`Proofs.Eliminate.kissat_eliminate_variables`)

Pure `O(1)` `FC.Head` WP soundness proof for `kissat_eliminate_variables_wp_framed` (over any
`ElimFrameOk F`) and the canonical `Spec.Eliminate.eliminateVariablesSpec` soundness theorem
`kissat_eliminate_variables_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Collect LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `FullHdr` Micro-Kit -/

private theorem ev_func_wp_congr {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem ev_lr4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (((A ⋆ B) ⋆ C) ⋆ D) m) : (A ⋆ (B ⋆ (C ⋆ D))) m := by
  rw [sep_assoc, sep_assoc] at h; exact h
private theorem ev_rot2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem ev_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem ev_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ev_tr32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) : (x.setWidth 32).toNat = x.toNat :=
  by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem ev_shl1_64 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem ev_add_64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ev_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem ev_addr1 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (1 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt])
private theorem ev_lt29_63 {n : Nat} (h : n < 2 * 2 ^ 28) : n < 2 ^ 63 := Nat.lt_trans h (by decide)
private theorem ev_2lt29_64 {n : Nat} (h : n < 2 * 2 ^ 28) : 2 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem ev_4lt29_64 {n : Nat} (h : n < 2 * 2 ^ 28) : 4 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem ev_bveHeapIdx_lt {h : FullHdr} {hidx : BitVec 32}
    (hh : hidx.toNat = bveHeapIdx h) (h2048 : 2048 ≤ h.scratch_cap.toNat) :
    hidx.toNat < h.scratch_cap.toNat :=
  (elimVars_bveHeapIdx_cases hh).elim
    (fun ⟨heq, h16⟩ => heq.symm ▸ Nat.lt_of_lt_of_le (by decide) h16)
    (fun ⟨heq, _⟩ => heq.symm ▸ Nat.lt_of_lt_of_le (by decide) h2048)

private def EvQPost (F : ElimExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    ElimVarsFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarsArrs vs' →
    CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
    TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
    FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
    (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) → vs'.glue_used[23]? = vs0.glue_used[23]? →
    (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

/-! ## 1. Modular Phase AST Definitions -/

private def evLd64 (hp : Val i64) (off : BitVec 64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm off, ())) fun p => .load i64 (.var p.1) k
private def evSt64 (hp : Val i64) (off : BitVec 64) (v : Arg Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm off, ())) fun p => .store (t := i64) v (.var p.1) k
private def evIdx4 (base : Val i64) (idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
  .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => k p.1
private def evLd32 (base : Val i64) (idx : Arg Val i64)
    (k : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  evIdx4 base idx fun p => .load i32 (.var p) k
private def evSt32 (base : Val i64) (idx : Arg Val i64) (v : Arg Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  evIdx4 base idx fun p => .store (t := i32) v (.var p) k
private def evShl1 (x : Val i64) (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
  .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) fun r => k r.1
private def evJnzCmp (o : CmpOp) {n : Nat} (a b : Arg Val (.bits n))
    (e₁ e₂ : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.1) e₁ e₂

private def evReloadHlenAst (hp scr_p hln_in : BitVec 64) (hidx_el : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
  evLd64 hp 928#64 fun sc => evJnzCmp .uge (.var sc) (.imm 2048#64)
    (.let_ (Op.mk (.zext 32 64) (.var hidx_el, ())) fun z =>
     evLd32 scr_p (.var z.1) fun ld =>
     .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun zh => .jump Js.1 (.var zh.1, ()))
    (.jump Js.1 (.var hln_in, ()))

private def evStoreHlenAst (hp scr_p hval : BitVec 64) (hidx_el : BitVec 32)
    (Jwr : Cont []) : Expr Val Cont [i64] :=
  evLd64 hp 928#64 fun sc => evJnzCmp .uge (.var sc) (.imm 2048#64)
    (.let_ (Op.mk (.zext 32 64) (.var hidx_el, ())) fun z =>
     evIdx4 scr_p (.var z.1) fun dst =>
     .let_ (Op.mk (.trunc 64 32) (.var hval, ())) fun hv =>
     .store (t := i32) (.var hv.1) (.var dst) (.jump Jwr ()))
    (.jump Jwr ())

private def evPostLoopAst (hp res_lim flags_p : BitVec 64)
    (hl : Bool) (hln : BitVec 64) : Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p => .ret (.var p.1, ())) Blocks.nil)
        fun Jr =>
      evLd64 hp 1024#64 fun inc => evJnzCmp .ne (.var inc) (.imm 0#64)
        (.jump Jr.1 (.imm 20#64, ())) (.jump Jr.1 (.imm 1#64, ()))) Blocks.nil) fun Je =>
  evLd64 hp 1024#64 fun inc => evJnzCmp .eq (.var inc) (.imm 0#64)
    (evLd64 hp 776#64 fun cvf =>
     .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pcomp =>
         .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Je.1 ()) Blocks.nil) fun Jc =>
         .jnz (.var pcomp.1)
           (evLd64 hp 1008#64 fun cb =>
            .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jc.1 ()) Blocks.nil)
              fun Jb =>
            evJnzCmp .ult (.var cb) (.imm 16#64)
              (.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pnb1 =>
                  .group (sig := [[i64]]) (fun _ => Blocks.cons (fun pnb2 =>
                      evSt64 hp 1008#64 (.var pnb2.1)
                        (.group (sig := [[i64]]) (fun Jk => Blocks.cons (fun pk =>
                            evJnzCmp .ult (.var pk.1) (.var cvf)
                              (evIdx4 flags_p (.var pk.1) fun dst =>
                               evLd32 flags_p (.var pk.1) fun fv =>
                               .let_ (Op.mk (.or i32) (.var fv, .imm 16#32, ())) fun nv =>
                               .store (t := i32) (.var nv.1) (.var dst)
                                 (.let_ (Op.mk (.add i64) (.var pk.1, .imm 1#64, ())) fun k1 =>
                                  .jump Jk.1 (.var k1.1, ()))) (.jump Jb.1 ())) Blocks.nil)
                          fun Jk => .jump Jk.1 (.imm 0#64, ()))) Blocks.nil) fun J2 =>
                  evJnzCmp .ugt (.var pnb1.1) (.imm 16#64)
                    (.jump J2.1 (.imm 16#64, ())) (.jump J2.1 (.var pnb1.1, ()))) Blocks.nil)
                fun J1 => evJnzCmp .eq (.var cb) (.imm 0#64) (.jump J1.1 (.imm 1#64, ()))
                  (evShl1 cb fun sh => .jump J1.1 (.var sh, ()))) (.jump Jb.1 ()))
           (.group (sig := [[i64]]) (fun Jk => Blocks.cons (fun pk =>
               evJnzCmp .ult (.var pk.1) (.var cvf)
                 (evIdx4 flags_p (.var pk.1) fun dst => evLd32 flags_p (.var pk.1) fun fv =>
                  .let_ (Op.mk (.not i32) (.imm 16#32, ())) fun m16 =>
                  .let_ (Op.mk (.and i32) (.var fv, .var m16.1, ())) fun nv =>
                  .store (t := i32) (.var nv.1) (.var dst)
                    (.let_ (Op.mk (.add i64) (.var pk.1, .imm 1#64, ())) fun k1 =>
                     .jump Jk.1 (.var k1.1, ()))) (.jump Jc.1 ())) Blocks.nil)
             fun Jk => .jump Jk.1 (.imm 0#64, ()))) Blocks.nil) fun Jcomp =>
     .jnz (.var hl) (.jump Jcomp.1 (.imm false, ()))
       (evLd64 hp 1144#64 fun rs => evJnzCmp .ule (.var rs) (.var res_lim)
          (evJnzCmp .eq (.var hln) (.imm 0#64)
             (evLd64 hp 760#64 fun om => evJnzCmp .eq (.var om) (.imm 0#64)
                (evLd64 hp 168#64 fun fu => evJnzCmp .ugt (.var fu) (.imm 0#64)
                   (.jump Jcomp.1 (.imm true, ())) (.jump Jcomp.1 (.imm false, ())))
                (.jump Jcomp.1 (.imm false, ()))) (.jump Jcomp.1 (.imm false, ())))
          (.jump Jcomp.1 (.imm false, ()))))
    (.jump Je.1 ())

private def evPostElimVarAst (hp scr_p : BitVec 64) (hidx_el : BitVec 32)
    (st hli1 b0 : BitVec 64) (hl rei : Bool)
    (JinBr : Cont [.bool, i64, .bool]) (Jin : Cont [i64, .bool]) : Expr Val Cont [i64] :=
  evReloadHlenAst hp scr_p hli1 hidx_el fun p_h =>
    .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        evSt64 hp 1136#64 (.imm 0#64) (.ret (.imm 20#64, ()))) Blocks.nil) fun Jr =>
    evJnzCmp .eq (.var st) (.imm 20#64) (.jump Jr.1 ())
      (evLd64 hp 1024#64 fun inc => evJnzCmp .ne (.var inc) (.imm 0#64) (.jump Jr.1 ())
         (evJnzCmp .eq (.var st) (.imm 2#64)
            (.jump JinBr (.var hl, .var p_h.1, .var rei, ()))
            (.call (as := [i64, .bool]) (bs := [.bool]) "kissat_bve_flush_units_while_connected"
              (.var hp, .imm true, ()) fun pok =>
             .jnz (.var pok.1)
               (evReloadHlenAst hp scr_p p_h.1 hidx_el fun ph2 =>
                  .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pre =>
                      .jump Jin (.var ph2.1, .var pre.1, ())) Blocks.nil) fun Jre =>
                  evLd64 hp 1088#64 fun bc => evJnzCmp .ugt (.var bc) (.var b0)
                    (.jump Jre.1 (.imm true, ())) (.jump Jre.1 (.var rei, ())))
               (evSt64 hp 1136#64 (.imm 0#64) (.ret (.imm 20#64, ()))))))

private def evInBrAst (hp res_lim : BitVec 64) (fc1 hl1 : Bool) (hln1 : BitVec 64) (re1 : Bool)
    (rd : BitVec 64) (JoutBr Jout : Cont [.bool, .bool, i64, i64]) : Expr Val Cont [i64] :=
  evSt64 hp 1136#64 (.imm 0#64)
    (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pfc =>
            .jnz (.var pfc.1) (.jump JoutBr (.var pfc.1, .var hl1, .var hln1, .var rd, ()))
              (.let_ (Op.mk (.add i64) (.var rd, .imm 1#64, ())) fun rd1 =>
               .jump Jout (.var pfc.1, .var hl1, .var hln1, .var rd1.1, ()))) Blocks.nil) fun Jfc =>
        .jnz (.var re1) (.jump Jfc.1 (.imm false, ()))
          (.jnz (.var hl1) (.jump Jfc.1 (.imm false, ()))
             (evLd64 hp 1144#64 fun rs => evJnzCmp .ugt (.var rs) (.var res_lim)
                (.jump Jfc.1 (.imm false, ())) (.jump Jfc.1 (.var fc1, ()))))) Blocks.nil) fun Jc =>
     evLd64 hp 1024#64 fun inc => evJnzCmp .eq (.var inc) (.imm 0#64)
       (.call (as := [i64]) (bs := []) "kissat_flush_large_connected" (.var hp, ()) fun _ =>
        .call (as := [i64]) (bs := []) "kissat_dense_collect" (.var hp, ()) fun _ => .jump Jc.1 ())
       (.jump Jc.1 ()))

private def evOccInitAst (hp wvec wstk nbrs nl : BitVec 64)
    (kRest : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun Jli => Blocks.cons (fun pli =>
      evJnzCmp .ult (.var pli.1) (.var nl)
        (evShl1 pli.1 fun s0 => evLd32 wvec (.var s0) fun lo =>
         .let_ (Op.mk (.zext 32 64) (.var lo, ())) fun poff =>
         evShl1 pli.1 fun s1 => .let_ (Op.mk (.add i64) (.var s1, .imm 1#64, ())) fun s1p =>
         evLd32 wvec (.var s1p.1) fun ls => .let_ (Op.mk (.zext 32 64) (.var ls, ())) fun psz =>
         .let_ (Op.mk (.add i64) (.var poff.1, .var psz.1, ())) fun pend =>
         .group (sig := [[i64, i32]]) (fun Jwp => Blocks.cons (fun pw =>
             evJnzCmp .ult (.var pw.1) (.var pend.1)
               (evLd32 wstk (.var pw.1) fun w0 =>
                .group (sig := [[i64]]) (fun _ => Blocks.cons (fun pwp =>
                    .let_ (Op.mk (.add i32) (.var pw.2.1, .imm 1#32, ())) fun oc1 =>
                    .jump Jwp.1 (.var pwp.1, .var oc1.1, ())) Blocks.nil) fun Jb =>
                .let_ (Op.mk (.and i32) (.var w0, .imm 0x80000000#32, ())) fun pa =>
                evJnzCmp .ne (.var pa.1) (.imm 0#32)
                  (.let_ (Op.mk (.add i64) (.var pw.1, .imm 1#64, ())) fun w1 =>
                   .jump Jb.1 (.var w1.1, ()))
                  (.let_ (Op.mk (.add i64) (.var pw.1, .imm 2#64, ())) fun w2 =>
                   .jump Jb.1 (.var w2.1, ())))
               (evSt32 nbrs (.var pli.1) (.var pw.2.1)
                  (.let_ (Op.mk (.add i64) (.var pli.1, .imm 1#64, ())) fun li1 =>
                   .jump Jli.1 (.var li1.1, ())))) Blocks.nil)
           fun Jwp => .jump Jwp.1 (.var poff.1, .imm 0#32, ()))
        (evSt64 hp 1136#64 (.imm 1#64) kRest)) Blocks.nil)
    fun Jli => .jump Jli.1 (.imm 0#64, ())

private def evMclrInitAst (hp mclr cv0 : BitVec 64)
    (kRest : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun Jmc => Blocks.cons (fun pci =>
      evJnzCmp .ult (.var pci.1) (.var cv0)
        (evSt32 mclr (.var pci.1) (.imm 0#32)
           (.let_ (Op.mk (.add i64) (.var pci.1, .imm 1#64, ())) fun ci1 =>
            .jump Jmc.1 (.var ci1.1, ())))
        (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kRest) Blocks.nil) fun Jsc =>
         evLd64 hp 928#64 fun sc => evJnzCmp .uge (.var sc) (.imm 16384#64)
           (evLd64 hp 920#64 fun sb => .let_ (Op.mk (.zext 32 64) (.imm 4188#32, ())) fun z =>
            evSt32 sb (.var z.1) (.imm 1#32) (.jump Jsc.1 ()))
           (.jump Jsc.1 ()))) Blocks.nil) fun Jmc => .jump Jmc.1 (.imm 0#64, ())

private def evFwdRoundAst (hp res_lim : BitVec 64) (fc hl : Bool) (hln rd : BitVec 64)
    (JoutBr : Cont [.bool, .bool, i64, i64]) (Jfwd : Cont [.bool]) : Expr Val Cont [i64] :=
  evJnzCmp .ugt (.var rd) (.imm 0#64)
    (evLd64 hp 1120#64 fun saved =>
     .call (as := [i64, i64]) (bs := [i64]) "kissat_forward_subsume_during_elimination"
       (.var hp, .var res_lim, ()) fun pfs =>
     evSt64 hp 1120#64 (.var saved)
       (evJnzCmp .eq (.var pfs.1) (.imm 20#64) (.ret (.imm 20#64, ()))
          (evLd64 hp 1024#64 fun inc => evJnzCmp .ne (.var inc) (.imm 0#64) (.ret (.imm 20#64, ()))
             (evLd64 hp 760#64 fun om => evJnzCmp .ne (.var om) (.imm 0#64)
                (.jump JoutBr (.var fc, .var hl, .var hln, .var rd, ()))
                (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var pfs.1, .imm 2#64, ())) fun cf =>
                 .jump Jfwd (.var cf.1, ()))))))
    (.jump Jfwd (.var fc, ()))

private def evWs1InitAst (ws1 mv cv : BitVec 64)
    (kRest : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun Ji => Blocks.cons (fun pi =>
      evJnzCmp .ult (.var pi.1) (.var cv)
        (.let_ (Op.mk (.add i64) (.var mv, .var pi.1, ())) fun idx =>
         evSt32 ws1 (.var idx.1) (.imm 0xFFFFFFFF#32)
           (.let_ (Op.mk (.add i64) (.var pi.1, .imm 1#64, ())) fun i1 =>
            .jump Ji.1 (.var i1.1, ()))) kRest) Blocks.nil) fun Ji => .jump Ji.1 (.imm 0#64, ())

private def evPushIterAst (hp fl vals hlp ii : BitVec 64)
    (Jp : Cont [i64, i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p2 =>
      .let_ (Op.mk (.add i64) (.var ii, .imm 1#64, ())) fun i1 =>
      .jump Jp (.var p2.1, .var i1.1, ())) Blocks.nil) fun Js =>
  evLd32 fl (.var ii) fun fv =>
  .let_ (Op.mk (.or i32) (.imm 1#32, .imm 16#32, ())) fun m1 =>
  .let_ (Op.mk (.and i32) (.var fv, .var m1.1, ())) fun fa =>
  .let_ (Op.mk (.or i32) (.imm 1#32, .imm 16#32, ())) fun m2 =>
  evJnzCmp .eq (.var fa.1) (.var m2.1)
    (evShl1 ii fun i2 => .let_ (Op.mk (.add i64) (.var vals, .var i2, ())) fun vp =>
     .load i8 (.var vp.1) fun vv => .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
     .let_ (Op.mk (.sext 8 32) (.var vv, ())) fun sv =>
     .let_ (Op.mk (.sext 8 32) (.var z8.1, ())) fun sz =>
     evJnzCmp .eq (.var sv.1) (.var sz.1)
       (.let_ (Op.mk (.trunc 64 32) (.var ii, ())) fun i32v =>
        .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
          (.var hp, .var hlp, .var i32v.1, ()) fun p => .jump Js.1 (.var p.1, ()))
       (.jump Js.1 (.var hlp, ()))) (.jump Js.1 (.var hlp, ()))

private def evInLoopAst (hp res_lim fl vals scr : BitVec 64) (hidx_el : BitVec 32)
    (hl : Bool) (hlp : BitVec 64) (JinBr : Cont [.bool, i64, .bool]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, .bool]]) (fun Jin => Blocks.cons (fun p =>
      evJnzCmp .ugt (.var p.1) (.imm 0#64)
        (evLd64 hp 168#64 fun fu => evJnzCmp .ugt (.var fu) (.imm 0#64)
           (evLd64 hp 760#64 fun om => evJnzCmp .eq (.var om) (.imm 0#64)
              (evLd64 hp 1024#64 fun inc => evJnzCmp .eq (.var inc) (.imm 0#64)
                 (evLd64 hp 1144#64 fun rs => evJnzCmp .ugt (.var rs) (.var res_lim)
                    (.jump JinBr (.imm true, .var p.1, .var p.2.1, ()))
                    (.call (as := [i64, i64]) (bs := [i32]) "kissat_elim_heap_pop"
                      (.var hp, .var p.1, ()) fun pv =>
                     .let_ (Op.mk (.sub i64) (.var p.1, .imm 1#64, ())) fun hli1 =>
                     .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                         evLd64 hp 776#64 fun cv1 =>
                         evJnzCmp .eq (.var pv.1) (.imm 0xFFFFFFFF#32)
                           (.jump Jin.1 (.var hli1.1, .var p.2.1, ()))
                           (.let_ (Op.mk (.zext 32 64) (.var pv.1, ())) fun zv =>
                            evJnzCmp .uge (.var zv.1) (.var cv1)
                              (.jump Jin.1 (.var hli1.1, .var p.2.1, ()))
                              (.let_ (Op.mk (.zext 32 64) (.var pv.1, ())) fun zv1 =>
                               evLd32 fl (.var zv1.1) fun fv =>
                               .let_ (Op.mk (.or i32) (.imm 1#32, .imm 16#32, ())) fun m1 =>
                               .let_ (Op.mk (.and i32) (.var fv, .var m1.1, ())) fun fa =>
                               .let_ (Op.mk (.or i32) (.imm 1#32, .imm 16#32, ())) fun m2 =>
                               evJnzCmp .ne (.var fa.1) (.var m2.1)
                                 (.jump Jin.1 (.var hli1.1, .var p.2.1, ()))
                                 (.let_ (Op.mk (.zext 32 64) (.var pv.1, ())) fun zv2 =>
                                  evShl1 zv2.1 fun v2 =>
                                  .let_ (Op.mk (.add i64) (.var vals, .var v2, ())) fun vp =>
                                  .load i8 (.var vp.1) fun vv =>
                                  .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
                                  .let_ (Op.mk (.sext 8 32) (.var vv, ())) fun sv =>
                                  .let_ (Op.mk (.sext 8 32) (.var z8.1, ())) fun sz =>
                                  evJnzCmp .ne (.var sv.1) (.var sz.1)
                                    (.jump Jin.1 (.var hli1.1, .var p.2.1, ()))
                                    (.let_ (Op.mk (.zext 32 64) (.var pv.1, ())) fun zv3 =>
                                     evIdx4 fl (.var zv3.1) fun dst =>
                                     .let_ (Op.mk (.zext 32 64) (.var pv.1, ())) fun zv4 =>
                                     evLd32 fl (.var zv4.1) fun fv2 =>
                                     .let_ (Op.mk (.not i32) (.imm 16#32, ())) fun m16 =>
                                     .let_ (Op.mk (.and i32) (.var fv2, .var m16.1, ())) fun nfv =>
                                     .store (t := i32) (.var nfv.1) (.var dst)
                                       (evLd64 hp 168#64 fun fu1 =>
                                        .let_ (Op.mk (.sub i64) (.var fu1, .imm 1#64, ()))
                                          fun fu2 =>
                                        evSt64 hp 168#64 (.var fu2.1)
                                          (evLd64 hp 1088#64 fun b0 =>
                                           .call (as := [i64, i32]) (bs := [i64])
                                             "kissat_eliminate_variable" (.var hp, .var pv.1, ())
                                             fun pst =>
                                           evPostElimVarAst hp scr hidx_el pst.1 hli1.1 b0 hl
                                             p.2.1 JinBr Jin.1))))))) Blocks.nil) fun Jwr1 =>
                     evStoreHlenAst hp scr hli1.1 hidx_el Jwr1.1))
                 (.jump JinBr (.var hl, .var p.1, .var p.2.1, ())))
              (.jump JinBr (.var hl, .var p.1, .var p.2.1, ())))
           (.jump JinBr (.var hl, .var p.1, .var p.2.1, ())))
        (.jump JinBr (.var hl, .var p.1, .var p.2.1, ()))) Blocks.nil)
    fun Jin => .jump Jin.1 (.var hlp, .imm false, ())

private def evOuterIterAst (hp res_lim fl vals ws1 nbrs mv : BitVec 64)
    (JoutBr Jout : Cont [.bool, .bool, i64, i64])
    (fc hl : Bool) (hln rd : BitVec 64) : Expr Val Cont [i64] :=
  evJnzCmp .ult (.var rd) (.imm 2#64)
    (.jnz (.var hl) (.jump JoutBr (.var fc, .var hl, .var hln, .var rd, ()))
       (evLd64 hp 1144#64 fun rs => evJnzCmp .ule (.var rs) (.var res_lim)
          (evLd64 hp 168#64 fun fu => evJnzCmp .ugt (.var fu) (.imm 0#64)
             (evLd64 hp 760#64 fun om => evJnzCmp .eq (.var om) (.imm 0#64)
                (evLd64 hp 1024#64 fun inc => evJnzCmp .eq (.var inc) (.imm 0#64)
                   (.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pfc1 =>
                        .call (as := [i64, .bool]) (bs := [.bool])
                          "kissat_bve_flush_units_while_connected" (.var hp, .imm false, ())
                          fun pok =>
                        .jnz (.var pok.1)
                          (evLd64 hp 776#64 fun cv =>
                           evWs1InitAst ws1 mv cv
                             (evShl1 cv fun nl => evLd64 hp 104#64 fun wv =>
                              evLd64 hp 120#64 fun ws => evOccInitAst hp wv ws nbrs nl
                                (.group (sig := [[i64, i64]]) (fun Jp => Blocks.cons (fun pp =>
                                    evJnzCmp .ult (.var pp.2.1) (.var cv)
                                      (evPushIterAst hp fl vals pp.1 pp.2.1 Jp.1)
                                      (evLd64 hp 920#64 fun scr =>
                                       .group (sig := [[i32]]) (fun _ => Blocks.cons (fun ph =>
                                           .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                                               .group (sig := [[.bool, i64, .bool]])
                                                 (fun _ => Blocks.cons (fun pb =>
                                                     evInBrAst hp res_lim pfc1.1 pb.1 pb.2.1
                                                       pb.2.2.1 rd JoutBr Jout) Blocks.nil)
                                                 fun JinBr =>
                                               evInLoopAst hp res_lim fl vals scr ph.1 hl pp.1
                                                 JinBr.1) Blocks.nil) fun Jwr0 =>
                                           evStoreHlenAst hp scr pp.1 ph.1 Jwr0.1) Blocks.nil)
                                         fun Jhidx =>
                                       evLd64 hp 928#64 fun sc =>
                                       evJnzCmp .uge (.var sc) (.imm 16384#64)
                                         (.jump Jhidx.1 (.imm 4133#32, ()))
                                         (.jump Jhidx.1 (.imm 1059#32, ())))) Blocks.nil)
                                  fun Jp => .jump Jp.1 (.imm 0#64, .imm 0#64, ()))))
                          (.ret (.imm 20#64, ()))) Blocks.nil) fun Jfwd =>
                    evFwdRoundAst hp res_lim fc hl hln rd JoutBr Jfwd.1)
                   (.jump JoutBr (.var fc, .var hl, .var hln, .var rd, ())))
                (.jump JoutBr (.var fc, .var hl, .var hln, .var rd, ())))
             (.jump JoutBr (.var fc, .var hl, .var hln, .var rd, ())))
          (.jump JoutBr (.var fc, .var hl, .var hln, .var rd, ()))))
    (.jump JoutBr (.var fc, .var hl, .var hln, .var rd, ()))

private def evMainAst (hp res_lim : BitVec 64) : Expr Val Cont [i64] :=
  evLd64 hp 800#64 fun fl => evLd64 hp 64#64 fun vals => evLd64 hp 848#64 fun ws1 =>
  evLd64 hp 856#64 fun nbrs => evLd64 hp 768#64 fun mv => evLd64 hp 240#64 fun mclr =>
  evLd64 hp 776#64 fun cv0 =>
  evMclrInitAst hp mclr cv0
    (evSt64 hp 1144#64 (.imm 0#64)
       (evLd64 hp 1136#64 fun ant =>
        .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var ant, .imm 0#64, ())) fun fc0 =>
        evSt64 hp 1136#64 (.imm 0#64)
          (.group (sig := [[.bool, .bool, i64, i64]]) (fun _ => Blocks.cons (fun pb =>
              evPostLoopAst hp res_lim fl pb.2.1 pb.2.2.1) Blocks.nil) fun JoutBr =>
           .group (sig := [[.bool, .bool, i64, i64]]) (fun Jout => Blocks.cons (fun p =>
               evOuterIterAst hp res_lim fl vals ws1 nbrs mv JoutBr.1 Jout.1
                 p.1 p.2.1 p.2.2.1 p.2.2.2.1) Blocks.nil)
             fun Jout => .jump Jout.1 (.var fc0.1, .imm false, .imm 0#64, .imm 0#64, ()))))

/-! ## 2. Fused `O(1)` Head-Step & Separation Combinators -/

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem ev_ld_hdr {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (evLd64 hp (BitVec.ofNat 64 off) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem ev_st_hdr {hp : BitVec 64} {h h' : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (evSt64 hp (BitVec.ofNat 64 off) v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem ev_ld_hdr_inv {F : ElimExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (evLd64 hp (BitVec.ofNat 64 off) k) m :=
  ev_ld_hdr hoff hslice (ev_lr4 hs.mem) hk
private theorem ev_st_hdr_inv {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h h' : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {off : Nat} {v0 : BitVec 64} {v : Arg Val i64}
    {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent) (hfu : h'.fuel.toNat ≤ h.fuel.toNat)
    (hmcl : h'.min_clr_len = h.min_clr_len) (hdel : h'.delayed_len = h.delayed_len)
    (hel : h'.extend_len = h.extend_len) (htl : h'.tmp_len = h.tmp_len) (hdc : h'.d.cur = h.d.cur)
    (hdv : h'.d.val = h.d.val) (hfr : h'.first_reducible = h.first_reducible)
    (hk : ∀ m', ElimVarsInv F F0 F_cur hp h0 vs0 R h' vs m' → wp Γ Q X k m') :
    wp Γ Q X (evSt64 hp (BitVec.ofNat 64 off) v k) m :=
  ev_st_hdr hoff hslice hupd (ev_lr4 hs.mem) fun m' hm' => hk m' <|
    elimVars_set_scalar hF hs hcfg hcv hal hwl hte hpr hcl hdm hinc hfu hmcl hdel hel htl hdc hdv
      hfr hm'
private theorem ev_ld_s2 {A R : Mem 64 → Prop} {base : BitVec 64} {idx : Arg Val i64} {n : Nat}
    {xs : List (BitVec 32)} {k : Val i32 → Expr Val Cont [i64]} (hn : idx.val.toNat = n)
    (hlt : n < xs.length) (hm : (A ⋆ (array (t := i32) base xs ⋆ R)) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) : wp Γ Q X (evLd32 base idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
    (ev_addr4 hn) hlt (ev_rot2 hm) hk
private theorem ev_st_s2 {A R : Mem 64 → Prop} {base : BitVec 64} {idx : Arg Val i64} {n : Nat}
    {v : Arg Val i32} {xs : List (BitVec 32)} {k : Expr Val Cont [i64]} (hn : idx.val.toNat = n)
    (hlt : n < xs.length) (hm : (A ⋆ (array (t := i32) base xs ⋆ R)) m)
    (hk : ∀ m', (A ⋆ (array (t := i32) base (xs.set n v.val) ⋆ R)) m' → wp Γ Q X k m') :
    wp Γ Q X (evSt32 base idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
    (ev_addr4 hn) hlt (ev_rot2 hm) fun m' hm' => hk m' (ev_rot2 hm')
private theorem ev_ld_s3_32 {A B R : Mem 64 → Prop} {base : BitVec 64} {idx : Arg Val i64}
    {n : Nat} {xs : List (BitVec 32)} {k : Val i32 → Expr Val Cont [i64]} (hn : idx.val.toNat = n)
    (hlt : n < xs.length) (hm : (A ⋆ (B ⋆ (array (t := i32) base xs ⋆ R))) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) : wp Γ Q X (evLd32 base idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
    (ev_addr4 hn) hlt (ev_rot2 (sep_mono_r (fun _ => ev_rot2) hm)) hk
private theorem ev_ld_s3_8 {A B R : Mem 64 → Prop} {base idx : BitVec 64} {n : Nat}
    {xs : List (BitVec 8)} {k : Val i8 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (A ⋆ (B ⋆ (array (t := i8) base xs ⋆ R))) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide)
    (ev_addr1 hn) hlt (ev_rot2 (sep_mono_r (fun _ => ev_rot2) hm)) hk
private theorem ev_st_s4_32 {A B C R : Mem 64 → Prop} {base : BitVec 64} {idx : Arg Val i64}
    {n : Nat} {v : Arg Val i32} {xs : List (BitVec 32)} {k : Expr Val Cont [i64]}
    (hn : idx.val.toNat = n) (hlt : n < xs.length)
    (hm : (A ⋆ (B ⋆ (C ⋆ (array (t := i32) base xs ⋆ R)))) m)
    (hk : ∀ m', (A ⋆ (B ⋆ (C ⋆ (array (t := i32) base (xs.set n v.val) ⋆ R)))) m' → wp Γ Q X k m') :
    wp Γ Q X (evSt32 base idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
    (ev_addr4 hn) hlt (ev_rot2 (sep_mono_r (fun _ => ev_rot2) (sep_mono_r
      (fun _ => sep_mono_r (fun _ => ev_rot2)) hm))) fun m' hm' =>
    hk m' (sep_mono_r (fun _ => sep_mono_r (fun _ => ev_rot2)) (sep_mono_r (fun _ => ev_rot2)
      (ev_rot2 hm')))
private theorem ev_shl1 {x : BitVec 64} {k : Val i64 → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (x <<< (1 : Nat))) m) : wp Γ Q X (evShl1 x k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk
private theorem ev_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (evJnzCmp .ult a b e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ev_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (evJnzCmp .ugt a b e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ev_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (evJnzCmp .ule a b e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem ev_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (evJnzCmp .uge a b e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem ev_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (evJnzCmp .eq a b e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ev_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (evJnzCmp .ne a b e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end HeadKit

/-! ## 3. Factored Phase WP Proofs -/

private theorem elimVars_post_loop_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp res_lim : BitVec 64)
    (h0 hb : FullHdr) (vs0 vsb : ArrVals) (R : Mem 64 → Prop)
    (hl : Bool) (hln : BitVec 64) (mb : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q) (hsb : ElimVarsInv F F0 F_cur hp h0 vs0 R hb vsb mb) :
    wp Γ Q X (evPostLoopAst hp res_lim h0.flags hl hln) mb := by
  unfold evPostLoopAst
  have hcvb : hb.cur_vars = h0.cur_vars := hsb.frame.cur_vars
  have hmvb : hb.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsb.frame.cfg
  have hmv0 : h0.max_vars.toNat < 2 * 2 ^ 28 := hmvb ▸ hsb.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcvb ▸ hmvb ▸ hsb.bounds.cur_vars_le
  have hfl_eq : hb.flags = h0.flags := congrArg FullHdrCfg.flags hsb.frame.cfg
  have hfll0 : vsb.flags.length = h0.max_vars.toNat := hmvb ▸ hsb.lens .flags (by decide)
  refine wp_join_state0 (α := FullHdr × ArrVals)
    (fun s mf => ElimVarsInv F F0 F_cur hp h0 vs0 R s.1 s.2 mf) ?_ ?_
  · rintro _ ⟨hf, vsf⟩ mf hsf; rw [Blocks.get_here]
    refine wp_join_state1 (t := i64) (α := BitVec 64) id
      (fun r m' => mf = m' ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
      (fun _ r _ ⟨hEq, hr, huns⟩ => by
        subst hEq; rw [Blocks.get_here]; exact head_wp_ret rfl (elimVars_finish hQ hsf r hr huns))
      (fun _ hJr => ev_ld_hdr_inv (by decide) hf.slice_inconsistent hsf <| ev_jnz_ne rfl rfl
        (fun hinc => head_wp_jump rfl rfl
          (hJr 20#64 mf ⟨rfl, Or.inr rfl, fun _ => elimVars_unsat_of_inc hsf hinc⟩))
        (fun _ => head_wp_jump rfl rfl (hJr 1#64 mf ⟨rfl, Or.inl rfl, fun h => by cases h⟩)))
  intro _ hJe
  refine ev_ld_hdr_inv (by decide) hb.slice_inconsistent hsb <| ev_jnz_eq rfl rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl (hJe (hb, vsb) mb hsb))
  refine ev_ld_hdr_inv (by decide) hb.slice_cur_vars hsb <|
    wp_join_state1 (t := .bool) (α := Bool) id (fun _ m' => mb = m') ?_ ?_
  · rintro _ comp _ rfl; rw [Blocks.get_here]
    refine wp_join_state0 (α := FullHdr × ArrVals)
      (fun s mf => ElimVarsInv F F0 F_cur hp h0 vs0 R s.1 s.2 mf)
      (fun _ s mf hsf => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJe s mf hsf)) ?_
    intro _ hJc
    refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
    · refine ev_ld_hdr_inv (by decide) hb.slice_elim_bound hsb <| wp_join_state0
        (α := FullHdr × ArrVals) (fun s mf => ElimVarsInv F F0 F_cur hp h0 vs0 R s.1 s.2 mf)
        (fun _ s mf hsf => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJc s mf hsf)) ?_
      intro _ hJb
      refine ev_jnz_ult rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJb (hb, vsb) mb hsb))
      refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ m' => mb = m') ?_
        (fun _ hJ1 => ev_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl (hJ1 1#64 mb rfl))
          (fun _ => ev_shl1 <| head_wp_jump rfl rfl (hJ1 _ mb rfl)))
      rintro _ nb1 _ rfl; rw [Blocks.get_here]
      refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ m' => mb = m') ?_
        (fun _ hJ2 => ev_jnz_ugt rfl rfl (fun _ => head_wp_jump rfl rfl (hJ2 16#64 mb rfl))
          (fun _ => head_wp_jump rfl rfl (hJ2 nb1 mb rfl)))
      rintro _ nb2 _ rfl; rw [Blocks.get_here]
      refine ev_st_hdr_inv (h' := hb.set_elim_bound nb2) hF (by decide) hb.slice_elim_bound
        (hb.set_elim_bound_toBytes nb2) hsb rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
        rfl rfl rfl rfl rfl rfl rfl fun mb3 hsb1 => ?_
      have hm_fl0 := elimVars_carve_fl hsb1
      rw [show (hb.set_elim_bound nb2).flags = h0.flags from hfl_eq] at hm_fl0
      refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32)) (fun s => (s.1, ()))
        (fun s => h0.cur_vars.toNat - s.1.toNat)
        (fun s mL => s.1.toNat ≤ h0.cur_vars.toNat ∧ s.2.length = h0.max_vars.toNat ∧
          (Eq ((hb.set_elim_bound nb2).At hp) ⋆ (array (t := i32) h0.flags s.2 ⋆
            (ArrSet (hb.set_elim_bound nb2) (elimVarsArrs.filter (· ∉ elimFlArrs)) vsb ⋆
              (F hp (hb.set_elim_bound nb2) ⋆ R)))) mL)
        (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, vsb.flags) mb3 ⟨Nat.zero_le _, hfll0, hm_fl0⟩))
        ?_
      rintro _ ⟨ki, fl⟩ mL ⟨hki_le, hfll, hmL⟩ ih; rw [Blocks.get_here]
      refine ev_jnz_ult rfl rfl (fun hki_lt => ?_) (fun _ => head_wp_jump rfl rfl <|
        hJb (hb.set_elim_bound nb2, { vsb with flags := fl }) mL
          (elimVars_update_flags hsb1 (hmvb.symm ▸ hfll) (hfl_eq.symm ▸ hmL)))
      have hki_lt0 : ki.toNat < h0.cur_vars.toNat := hcvb ▸ hki_lt
      have hki_fl : ki.toNat < fl.length := hfll.symm ▸ Nat.lt_of_lt_of_le hki_lt0 hcv0
      have hinc := elimVars_bv_inc hki_lt0 (ev_lt29_63 (Nat.lt_of_le_of_lt hcv0 hmv0))
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| ev_ld_s2 rfl hki_fl hmL <|
        head_wp_or rfl rfl <| wp_store_array (t := i32) (by decide) (ev_addr4 rfl) hki_fl
          (ev_rot2 hmL) fun mL' hmL' => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            ih (ki + 1#64, fl.set ki.toNat _) mL' (hinc.symm ▸ ev_sub_succ hki_lt0)
              ⟨hinc.symm ▸ Nat.succ_le_of_lt hki_lt0, List.length_set.trans hfll, ev_rot2 hmL'⟩
    · have hm_fl0 := elimVars_carve_fl hsb; rw [hfl_eq] at hm_fl0
      refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32)) (fun s => (s.1, ()))
        (fun s => h0.cur_vars.toNat - s.1.toNat)
        (fun s mL => s.1.toNat ≤ h0.cur_vars.toNat ∧ s.2.length = h0.max_vars.toNat ∧
          (Eq (hb.At hp) ⋆ (array (t := i32) h0.flags s.2 ⋆
            (ArrSet hb (elimVarsArrs.filter (· ∉ elimFlArrs)) vsb ⋆ (F hp hb ⋆ R)))) mL)
        (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, vsb.flags) mb ⟨Nat.zero_le _, hfll0, hm_fl0⟩))
        ?_
      rintro _ ⟨ki, fl⟩ mL ⟨hki_le, hfll, hmL⟩ ih; rw [Blocks.get_here]
      refine ev_jnz_ult rfl rfl (fun hki_lt => ?_) (fun _ => head_wp_jump rfl rfl <|
        hJc (hb, { vsb with flags := fl }) mL
          (elimVars_update_flags hsb (hmvb.symm ▸ hfll) (hfl_eq.symm ▸ hmL)))
      have hki_lt0 : ki.toNat < h0.cur_vars.toNat := hcvb ▸ hki_lt
      have hki_fl : ki.toNat < fl.length := hfll.symm ▸ Nat.lt_of_lt_of_le hki_lt0 hcv0
      have hinc := elimVars_bv_inc hki_lt0 (ev_lt29_63 (Nat.lt_of_le_of_lt hcv0 hmv0))
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| ev_ld_s2 rfl hki_fl hmL <|
        head_wp_not_bits rfl <| head_wp_and rfl rfl <| wp_store_array (t := i32) (by decide)
          (ev_addr4 rfl) hki_fl (ev_rot2 hmL) fun mL' hmL' => head_wp_add rfl rfl <|
            head_wp_jump rfl rfl <| ih (ki + 1#64, fl.set ki.toNat _) mL'
              (hinc.symm ▸ ev_sub_succ hki_lt0)
              ⟨hinc.symm ▸ Nat.succ_le_of_lt hki_lt0, List.length_set.trans hfll, ev_rot2 hmL'⟩
  · intro _ hJcomp
    exact head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJcomp false mb rfl)) fun _ =>
      ev_ld_hdr_inv (by decide) hb.slice_res_sz hsb <| ev_jnz_ule rfl rfl (fun _ =>
        ev_jnz_eq rfl rfl (fun _ => ev_ld_hdr_inv (by decide) hb.slice_oom hsb <|
          ev_jnz_eq rfl rfl (fun _ => ev_ld_hdr_inv (by decide) hb.slice_fuel hsb <|
            ev_jnz_ugt rfl rfl (fun _ => head_wp_jump rfl rfl (hJcomp true mb rfl))
              (fun _ => head_wp_jump rfl rfl (hJcomp false mb rfl)))
            (fun _ => head_wp_jump rfl rfl (hJcomp false mb rfl)))
          (fun _ => head_wp_jump rfl rfl (hJcomp false mb rfl)))
        (fun _ => head_wp_jump rfl rfl (hJcomp false mb rfl))

private theorem elimVars_reload_hlen_wp {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp scr_p : BitVec 64} {hidx_el : BitVec 32}
    {h0 h_in : FullHdr} {vs0 vs_in : ArrVals} {R : Mem 64 → Prop} {hln_in : BitVec 64}
    {m_in : Mem 64} {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hs_in : ElimVarsInv F F0 F_cur hp h0 vs0 R h_in vs_in m_in)
    (hscr_in : h_in.scratch_buf = scr_p) (hhidx_in : hidx_el.toNat = bveHeapIdx h_in)
    (hhln_le : hln_in.toNat ≤ h0.cur_vars.toNat)
    (hhi_in : 2048 ≤ h_in.scratch_cap.toNat →
      (vs_in.scratch_buf[bveHeapIdx h_in]?.getD 0#32).toNat ≤ h_in.cur_vars.toNat)
    (hK : ∀ hln', hln'.toNat ≤ h0.cur_vars.toNat → wp Γ Q X (k (hln', ())) m_in) :
    wp Γ Q X (evReloadHlenAst hp scr_p hln_in hidx_el k) m_in := by
  unfold evReloadHlenAst
  refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
    (fun hln' m' => hln'.toNat ≤ h0.cur_vars.toNat ∧ m_in = m')
    (fun _ hln' _ ⟨hh, hEq⟩ => by subst hEq; rw [Blocks.get_here]; exact hK hln' hh) ?_
  intro _ hJ
  have hm_sc := elimVars_carve_scr hs_in; rw [hscr_in] at hm_sc
  have hscl : vs_in.scratch_buf.length = h_in.scratch_cap.toNat :=
    hs_in.lens .scratch_buf (by decide)
  refine ev_ld_hdr (by decide) h_in.slice_scratch_cap hm_sc <| ev_jnz_uge rfl rfl (fun h2048 => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ hln_in m_in ⟨hhln_le, rfl⟩))
  have hlt : hidx_el.toNat < vs_in.scratch_buf.length :=
    hscl.symm ▸ ev_bveHeapIdx_lt hhidx_in h2048
  refine head_wp_zext rfl (by decide) <| ev_ld_s2 (ev_z64 hidx_el) hlt hm_sc <|
    head_wp_zext rfl (by decide) <| head_wp_jump rfl rfl (hJ _ m_in ⟨?_, rfl⟩)
  have hget := hhi_in h2048
  rw [← hhidx_in, List.getElem?_eq_getElem hlt, Option.getD_some, hs_in.frame.cur_vars] at hget
  dsimp only [Arg.val]; rw [ev_z64]; exact hget

private theorem elimVars_store_hlen_wp {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp scr_p hval : BitVec 64} {hidx_el : BitVec 32}
    {h0 hi : FullHdr} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {mp1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jwr : Cont []}
    (hsp1 : ElimVarsInv F F0 F_cur hp h0 vs0 R hi vs1 mp1)
    (hscr : hi.scratch_buf = scr_p) (hhidx : hidx_el.toNat = bveHeapIdx hi)
    (hhval_le : hval.toNat ≤ h0.cur_vars.toNat)
    (hJwr : ∀ vs2 mp2, ElimVarsInv F F0 F_cur hp h0 vs0 R hi vs2 mp2 →
      (2048 ≤ hi.scratch_cap.toNat →
        (vs2.scratch_buf[bveHeapIdx hi]?.getD 0#32).toNat ≤ hi.cur_vars.toNat) → Jwr () mp2) :
    wp Γ Q X (evStoreHlenAst hp scr_p hval hidx_el Jwr) mp1 := by
  unfold evStoreHlenAst
  have hcvi : hi.cur_vars = h0.cur_vars := hsp1.frame.cur_vars
  have hmvi : hi.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsp1.frame.cfg
  have hmv0 : h0.max_vars.toNat < 2 * 2 ^ 28 := hmvi ▸ hsp1.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcvi ▸ hmvi ▸ hsp1.bounds.cur_vars_le
  have hm_sc := elimVars_carve_scr hsp1; rw [hscr] at hm_sc
  have hscl1 : vs1.scratch_buf.length = hi.scratch_cap.toNat := hsp1.lens .scratch_buf (by decide)
  refine ev_ld_hdr (by decide) hi.slice_scratch_cap hm_sc <| ev_jnz_uge rfl rfl (fun h2048 => ?_)
    (fun hlt => head_wp_jump rfl rfl <| hJwr vs1 mp1 hsp1 fun h => absurd h (Nat.not_le.mpr hlt))
  have hlt : hidx_el.toNat < vs1.scratch_buf.length := hscl1.symm ▸ ev_bveHeapIdx_lt hhidx h2048
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_trunc rfl (by decide) <| wp_store_array (t := i32) (by decide)
      (ev_addr4 (ev_z64 hidx_el)) hlt (ev_rot2 hm_sc) fun mp2 hmp2 => head_wp_jump rfl rfl ?_
  refine hJwr _ mp2 (elimVars_update_scr hsp1 (List.length_set.trans hscl1)
    (hscr.symm ▸ ev_rot2 hmp2)) fun _ => ?_
  change ((vs1.scratch_buf.set hidx_el.toNat (hval.setWidth 32))[bveHeapIdx hi]?.getD
    0#32).toNat ≤ _
  rw [← hhidx, List.getElem?_set_self hlt, Option.getD_some,
    ev_tr32 (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hhval_le hcv0) hmv0) (by decide)), hcvi]
  exact hhval_le

private theorem elimVars_post_elimVar_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hFl : Γ.Has "kissat_bve_flush_units_while_connected"
      (bveFlushUnitsWhileConnectedSpecWith F))
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp scr_p : BitVec 64) (hidx_el : BitVec 32)
    (h0 hv_h : FullHdr) (vs0 vsv : ArrVals) (R : Mem 64 → Prop)
    (st hli1 b0 : BitVec 64) (hl rei : Bool) (mv : Mem 64)
    (Q : Post [i64]) (X : XPost) (JinBr : Cont [.bool, i64, .bool]) (Jin : Cont [i64, .bool])
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hInBr : ∀ hln_v, ElimVarsInv F F0 F_cur hp h0 vs0 R hv_h vsv mv →
      JinBr (hl, hln_v, rei, ()) mv)
    (hJin : ∀ hln_v re_e hf_h vsf_v mf_v, hln_v.toNat ≤ h0.cur_vars.toNat →
      hf_h.fuel = hv_h.fuel → ElimVarsInv F F0 F_cur hp h0 vs0 R hf_h vsf_v mf_v →
      Jin (hln_v, re_e, ()) mf_v)
    (hscr_v : hv_h.scratch_buf = scr_p) (hhidx_v : hidx_el.toNat = bveHeapIdx hv_h)
    (hhli1_le : hli1.toNat ≤ h0.cur_vars.toNat)
    (hhi_v : 2048 ≤ hv_h.scratch_cap.toNat →
      (vsv.scratch_buf[bveHeapIdx hv_h]?.getD 0#32).toNat ≤ hv_h.cur_vars.toNat)
    (hunsv : st = 20#64 → F0.Unsat) (hsv : ElimVarsInv F F0 F_cur hp h0 vs0 R hv_h vsv mv) :
    wp Γ Q X (evPostElimVarAst hp scr_p hidx_el st hli1 b0 hl rei JinBr Jin) mv := by
  unfold evPostElimVarAst
  refine elimVars_reload_hlen_wp hsv hscr_v hhidx_v hhli1_le hhi_v fun hln_v hhln_v => ?_
  refine wp_join_state0 (α := Unit) (fun _ m' => mv = m' ∧ F0.Unsat)
    (fun _ _ _ ⟨hEq, huns⟩ => by
      subst hEq; rw [Blocks.get_here]
      exact ev_st_hdr_inv (h' := hv_h.set_ant_sz 0#64) hF (by decide) hv_h.slice_ant_sz
        (hv_h.set_ant_sz_toBytes 0#64) hsv rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
        rfl rfl rfl rfl rfl rfl rfl fun _ hsA =>
        head_wp_ret rfl (elimVars_finish hQ hsA 20#64 (Or.inr rfl) fun _ => huns)) ?_
  intro _ hJuns
  refine ev_jnz_eq rfl rfl (fun h20 => head_wp_jump rfl rfl (hJuns () mv ⟨rfl, hunsv h20⟩)) fun _ =>
    ev_ld_hdr_inv (by decide) hv_h.slice_inconsistent hsv <| ev_jnz_ne rfl rfl
      (fun hinc => head_wp_jump rfl rfl (hJuns () mv ⟨rfl, elimVars_unsat_of_inc hsv hinc⟩))
      fun _ => ev_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl (hInBr hln_v hsv)) fun _ =>
    elimVars_call_flush_connected hFl hsv (fun _ => hhi_v) fun okf hf_h vsf_v mf_v hsf_v hhi_fl
      hunsf hfu_fl => head_wp_jnz rfl (fun _ => ?_) (fun hokf =>
        ev_st_hdr_inv (h' := hf_h.set_ant_sz 0#64) hF (by decide) hf_h.slice_ant_sz
          (hf_h.set_ant_sz_toBytes 0#64) hsf_v rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
          rfl rfl rfl rfl rfl rfl rfl fun _ hsA =>
          head_wp_ret rfl (elimVars_finish hQ hsA 20#64 (Or.inr rfl) fun _ => hunsf hokf))
  have hsc_fl : hf_h.scratch_cap = hv_h.scratch_cap :=
    (congrArg FullHdrCfg.scratch_cap hsf_v.frame.cfg).trans
      (congrArg FullHdrCfg.scratch_cap hsv.frame.cfg).symm
  have hscr_fl : hf_h.scratch_buf = scr_p :=
    (congrArg FullHdrCfg.scratch_buf hsf_v.frame.cfg).trans
      ((congrArg FullHdrCfg.scratch_buf hsv.frame.cfg).symm.trans hscr_v)
  have hhidx_fl : hidx_el.toNat = bveHeapIdx hf_h := by rw [hhidx_v]; unfold bveHeapIdx; rw [hsc_fl]
  refine elimVars_reload_hlen_wp hsf_v hscr_fl hhidx_fl hhln_v (hhi_fl rfl) fun hln_v' hhln_v' => ?_
  refine wp_join_state1 (t := .bool) (α := Bool) id (fun _ m' => mf_v = m')
    (fun _ re_e _ hEq => by
      subst hEq; rw [Blocks.get_here]
      exact head_wp_jump rfl rfl (hJin hln_v' re_e hf_h vsf_v mf_v hhln_v' hfu_fl hsf_v))
    (fun _ hJre => ev_ld_hdr_inv (by decide) hf_h.slice_bve_cnt hsf_v <| ev_jnz_ugt rfl rfl
      (fun _ => head_wp_jump rfl rfl (hJre true mf_v rfl))
      (fun _ => head_wp_jump rfl rfl (hJre rei mf_v rfl)))

private theorem elimVars_inbr_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hFlL : Γ.Has "kissat_flush_large_connected" (flushLargeConnectedSpecWith F))
    (hCol : Γ.Has "kissat_dense_collect" (denseCollectSpecWith F))
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp res_lim : BitVec 64)
    (h0 h3 : FullHdr) (vs0 vs3 : ArrVals) (R : Mem 64 → Prop)
    (fc1 hl1 : Bool) (hln1 : BitVec 64) (re1 : Bool) (rd : BitVec 64) (m3 : Mem 64)
    (Q : Post [i64]) (X : XPost) (JoutBr Jout : Cont [.bool, .bool, i64, i64])
    (hOutBr : ∀ fc2 h4 vs4 m4, ElimVarsInv F F0 F_cur hp h0 vs0 R h4 vs4 m4 →
      JoutBr (fc2, hl1, hln1, rd, ()) m4)
    (hJout : ∀ fc2 h4 vs4 m4, ElimVarsInv F F0 F_cur hp h0 vs0 R h4 vs4 m4 →
      Jout (fc2, hl1, hln1, rd + 1#64, ()) m4)
    (hs3 : ElimVarsInv F F0 F_cur hp h0 vs0 R h3 vs3 m3) :
    wp Γ Q X (evInBrAst hp res_lim fc1 hl1 hln1 re1 rd JoutBr Jout) m3 := by
  unfold evInBrAst
  refine ev_st_hdr_inv (h' := h3.set_ant_sz 0#64) hF (by decide) h3.slice_ant_sz
    (h3.set_ant_sz_toBytes 0#64) hs3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
    rfl rfl rfl rfl rfl rfl rfl fun m3a hs3a => ?_
  refine wp_join_state0 (α := FullHdr × ArrVals)
    (fun s m4 => ElimVarsInv F F0 F_cur hp h0 vs0 R s.1 s.2 m4) ?_
    (fun _ hJc => ev_ld_hdr_inv (by decide) (h3.set_ant_sz 0#64).slice_inconsistent hs3a <|
      ev_jnz_eq rfl rfl
        (fun _ => elimVars_call_flush_and_collect hFlL hCol hs3a fun h4 vs4 m4 hs4 =>
          head_wp_jump rfl rfl (hJc (h4, vs4) m4 hs4))
        (fun _ => head_wp_jump rfl rfl (hJc (h3.set_ant_sz 0#64, vs3) m3a hs3a)))
  rintro _ ⟨h4, vs4⟩ m4 hs4; rw [Blocks.get_here]
  refine wp_join_state1 (t := .bool) (α := Bool) id (fun _ m' => m4 = m')
    (fun _ fc2 _ hEq => by
      subst hEq; rw [Blocks.get_here]
      exact head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hOutBr fc2 h4 vs4 m4 hs4)) fun _ =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJout fc2 h4 vs4 m4 hs4))
    (fun _ hJfc => head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJfc false m4 rfl)) fun _ =>
      head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJfc false m4 rfl)) fun _ =>
        ev_ld_hdr_inv (by decide) h4.slice_res_sz hs4 <| ev_jnz_ugt rfl rfl
          (fun _ => head_wp_jump rfl rfl (hJfc false m4 rfl))
          (fun _ => head_wp_jump rfl rfl (hJfc fc1 m4 rfl)))

private theorem elimVars_occ_init_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 h2 : FullHdr) (vs0 vs2w : ArrVals) (R : Mem 64 → Prop) (mL : Mem 64)
    (Q : Post [i64]) (X : XPost) (kRest : Expr Val Cont [i64])
    (hs2w : ElimVarsInv F F0 F_cur hp h0 vs0 R h2 vs2w mL)
    (hRest : ∀ ws2' mA,
      ElimVarsInv F F0 F_cur hp h0 vs0 R (h2.set_ant_sz 1#64) { vs2w with work_stk2 := ws2' } mA →
      wp Γ Q X kRest mA) :
    wp Γ Q X (evOccInitAst hp h2.watch_vec h2.watch_stk h0.work_stk2 (h2.cur_vars <<< (1 : Nat))
      kRest) mL := by
  unfold evOccInitAst
  have hmv2 : h2.max_vars.toNat < 2 * 2 ^ 28 := hs2w.bounds.max_vars_lt
  have hcv2 : h2.cur_vars.toNat ≤ h2.max_vars.toNat := hs2w.bounds.cur_vars_le
  have hwc2 : h2.wcap.toNat < 2 * 2 ^ 28 := hs2w.bounds.wcap_lt
  have hwl2 : h2.wlen.toNat ≤ h2.wcap.toNat := hs2w.bounds.wlen_le
  have h2cv64 := ev_2lt29_64 (Nat.lt_of_le_of_lt hcv2 hmv2)
  have hnl : (h2.cur_vars <<< (1 : Nat)).toNat = 2 * h2.cur_vars.toNat := ev_shl1_64 h2cv64
  have hwv_l : vs2w.watch_vec.length = 4 * h2.max_vars.toNat := hs2w.lens .watch_vec (by decide)
  have hws_l : vs2w.watch_stk.length = h2.wcap.toNat := hs2w.lens .watch_stk (by decide)
  have hws2_l : vs2w.work_stk2.length = 2 * h2.max_vars.toNat := hs2w.lens .work_stk2 (by decide)
  have hws2_p : h2.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hs2w.frame.cfg
  have hlay : WatchStackLayout h2.cur_vars.toNat h2.wlen.toNat vs2w.watch_vec vs2w.watch_stk := by
    have hmw := hs2w.wit.watches; unfold ModeWatchesInv at hmw
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs2w.dense)] at hmw; exact hmw.1
  have hm0 := elimVars_carve_occ hs2w; rw [hws2_p] at hm0
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32)) (fun s => (s.1, ()))
    (fun s => 2 * h2.cur_vars.toNat - s.1.toNat)
    (fun s mO => s.1.toNat ≤ 2 * h2.cur_vars.toNat ∧ s.2.length = 2 * h2.max_vars.toNat ∧
      (Eq (h2.At hp) ⋆ (array (t := i32) h2.watch_vec vs2w.watch_vec ⋆
        (array (t := i32) h2.watch_stk vs2w.watch_stk ⋆
          (array (t := i32) h0.work_stk2 s.2 ⋆
            (ArrSet h2 (elimVarsArrs.filter (· ∉ elimOccArrs)) vs2w ⋆ (F hp h2 ⋆ R)))))) mO)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, vs2w.work_stk2) mL ⟨Nat.zero_le _, hws2_l, hm0⟩))
    ?_
  rintro _ ⟨li, ws2⟩ mO ⟨hli_le, hws2_len, hmO⟩ ihLi; rw [Blocks.get_here]
  refine ev_jnz_ult rfl rfl (fun hli_lt' => ?_) (fun _ => ?_)
  · have hli_lt : li.toNat < 2 * h2.cur_vars.toNat := hnl ▸ hli_lt'
    have h2li1_lt : 2 * li.toNat + 1 < vs2w.watch_vec.length := by
      have h1 := Nat.mul_le_mul_left 2
        (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hli_lt (Nat.mul_le_mul_left 2 hcv2)))
      rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
      exact hwv_l.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
    have h2li_lt : 2 * li.toNat < vs2w.watch_vec.length := Nat.lt_of_succ_lt h2li1_lt
    have h2li1_64 : 2 * li.toNat + 1 < 2 ^ 64 :=
      Nat.lt_trans (hwv_l ▸ h2li1_lt) (ev_4lt29_64 hmv2)
    have hs0 : (li <<< (1 : Nat)).toNat = 2 * li.toNat := ev_shl1_64 (Nat.lt_of_succ_lt h2li1_64)
    have hs1 : (li <<< (1 : Nat) + 1#64).toNat = 2 * li.toNat + 1 := by
      rw [ev_add_64 (hs0.symm ▸ h2li1_64), hs0]; rfl
    have hbd := hlay.bounds li.toNat hli_lt
    unfold watchOff watchSize at hbd
    rw [List.getElem?_eq_getElem h2li_lt, Option.getD_some,
      List.getElem?_eq_getElem h2li1_lt, Option.getD_some] at hbd
    let woff := (vs2w.watch_vec[2 * li.toNat]'h2li_lt).setWidth 64
    let wsz := (vs2w.watch_vec[2 * li.toNat + 1]'h2li1_lt).setWidth 64
    let wend := woff + wsz
    have hbd_wc : woff.toNat + wsz.toNat ≤ h2.wcap.toNat := by
      rw [ev_z64, ev_z64]; exact Nat.le_trans hbd hwl2
    have hwend_n : wend.toNat = woff.toNat + wsz.toNat :=
      ev_add_64 (Nat.lt_of_le_of_lt hbd_wc (Nat.lt_trans hwc2 (by decide)))
    have hwend_wc : wend.toNat ≤ h2.wcap.toNat := hwend_n.symm ▸ hbd_wc
    refine ev_shl1 <| ev_ld_s2 hs0 h2li_lt hmO <| head_wp_zext rfl (by decide) <|
      ev_shl1 <| head_wp_add rfl rfl <| ev_ld_s2 hs1 h2li1_lt hmO <|
      head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
    refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32) (fun s => (s.1, s.2, ()))
      (fun s => wend.toNat - s.1.toNat) (fun s mW => mO = mW ∧ s.1.toNat ≤ wend.toNat + 1)
      (fun _ hJw => head_wp_jump rfl rfl <| hJw (woff, 0#32) mO
        ⟨rfl, Nat.le_succ_of_le (hwend_n.symm ▸ Nat.le_add_right _ _)⟩) ?_
    rintro _ ⟨w, oc⟩ _ ⟨rfl, hw_le⟩ ihW; rw [Blocks.get_here]
    refine ev_jnz_ult rfl rfl (fun hw_lt => ?_) (fun _ => ?_)
    · have hw_ws : w.toNat < vs2w.watch_stk.length := hws_l.symm ▸ Nat.lt_of_lt_of_le hw_lt hwend_wc
      have hw2_64 : w.toNat + 2 < 2 ^ 64 := Nat.lt_trans
        (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hw_lt hwend_wc) 2)
        (Nat.lt_trans (Nat.add_lt_add_right hwc2 2) (by decide))
      refine ev_ld_s3_32 rfl hw_ws hmO <| wp_join_state1 (t := i64) (α := BitVec 64) id
        (fun w' m' => mO = m' ∧ w.toNat < w'.toNat ∧ w'.toNat ≤ wend.toNat + 1)
        (fun _ w' _ ⟨hEq, hgt, hle⟩ => by
          subst hEq; rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            ihW (w', oc + 1#32) mO (Nat.sub_lt_sub_left hw_lt hgt) ⟨rfl, hle⟩) ?_
      intro _ hJb
      refine head_wp_and rfl rfl <| ev_jnz_ne rfl rfl (fun _ => ?_) (fun _ => ?_)
      · have h1 : (w + 1#64).toNat = w.toNat + 1 :=
          ev_add_64 (Nat.lt_of_succ_lt hw2_64)
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJb (w + 1#64) mO
          ⟨rfl, h1.symm ▸ Nat.lt_succ_self _, h1.symm ▸ Nat.le_succ_of_le (Nat.succ_le_of_lt hw_lt)⟩
      · have h2 : (w + 2#64).toNat = w.toNat + 2 := ev_add_64 hw2_64
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJb (w + 2#64) mO
          ⟨rfl, h2.symm ▸ Nat.lt_add_of_pos_right (by decide),
            h2.symm ▸ Nat.add_le_add_right (Nat.succ_le_of_lt hw_lt) 1⟩
    · have hli_ws2 : li.toNat < ws2.length :=
        hws2_len.symm ▸ Nat.lt_of_lt_of_le hli_lt (Nat.mul_le_mul_left 2 hcv2)
      have hinc := elimVars_bv_inc hli_lt
        (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hcv2 hmv2) (by decide))
          (by decide))
      exact ev_st_s4_32 rfl hli_ws2 hmO fun mO' hmO' => head_wp_add rfl rfl <|
        head_wp_jump rfl rfl <| ihLi (li + 1#64, ws2.set li.toNat oc) mO'
          (hinc.symm ▸ ev_sub_succ hli_lt)
          ⟨hinc.symm ▸ Nat.succ_le_of_lt hli_lt, List.length_set.trans hws2_len, hmO'⟩
  · have hs2o := elimVars_update_ws2 hs2w hws2_len (hws2_p.symm ▸ hmO)
    exact ev_st_hdr_inv (h' := h2.set_ant_sz 1#64) hF (by decide) h2.slice_ant_sz
      (h2.set_ant_sz_toBytes 1#64) hs2o rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
      rfl rfl rfl rfl rfl rfl rfl fun mA hs2a => hRest ws2 mA hs2a

private theorem elimVars_mclr_init_wp (Γ : Env) (F : ElimExtraFrame)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (kRest : Expr Val Cont [i64])
    (hs0 : ElimVarsInv F F0 F_cur hp h0 vs0 R h0 vs0 m)
    (hRest : ∀ vs1 m1, ElimVarsInv F F0 F_cur hp h0 vs0 R h0 vs1 m1 → wp Γ Q X kRest m1) :
    wp Γ Q X (evMclrInitAst hp h0.min_clr h0.cur_vars kRest) m := by
  unfold evMclrInitAst
  have hmv0 : h0.max_vars.toNat < 2 * 2 ^ 28 := hs0.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hs0.bounds.cur_vars_le
  have hm_mc0 := elimVars_carve_mclr hs0
  have hmcl0 : vs0.min_clr.length = h0.max_vars.toNat := hs0.lens .min_clr (by decide)
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32)) (fun s => (s.1, ()))
    (fun s => h0.cur_vars.toNat - s.1.toNat)
    (fun s mL => s.1.toNat ≤ h0.cur_vars.toNat ∧ s.2.length = h0.max_vars.toNat ∧
      (Eq (h0.At hp) ⋆ (array (t := i32) h0.min_clr s.2 ⋆
        (ArrSet h0 (elimVarsArrs.filter (· ∉ elimMclrArrs)) vs0 ⋆ (F hp h0 ⋆ R)))) mL)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, vs0.min_clr) m ⟨Nat.zero_le _, hmcl0, hm_mc0⟩)) ?_
  rintro _ ⟨ci, mc⟩ mL ⟨hci_le, hmcl, hmL⟩ ih; rw [Blocks.get_here]
  refine ev_jnz_ult rfl rfl (fun hci_lt => ?_) (fun _ => ?_)
  · have hci_mc : ci.toNat < mc.length := hmcl.symm ▸ Nat.lt_of_lt_of_le hci_lt hcv0
    have hinc := elimVars_bv_inc hci_lt (ev_lt29_63 (Nat.lt_of_le_of_lt hcv0 hmv0))
    exact ev_st_s2 rfl hci_mc hmL fun mL' hmL' => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ih (ci + 1#64, mc.set ci.toNat 0#32) mL' (hinc.symm ▸ ev_sub_succ hci_lt)
        ⟨hinc.symm ▸ Nat.succ_le_of_lt hci_lt, List.length_set.trans hmcl, hmL'⟩
  · have hs1_mc := elimVars_update_mclr hs0 hmcl hmL
    refine wp_join_state0 (α := ArrVals)
      (fun vs1 m1 => ElimVarsInv F F0 F_cur hp h0 vs0 R h0 vs1 m1)
      (fun _ vs1 m1 hs1 => by rw [Blocks.get_here]; exact hRest vs1 m1 hs1) ?_
    intro _ hJsc
    have hm_sc := elimVars_carve_scr hs1_mc
    have hscl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat :=
      hs1_mc.lens .scratch_buf (by decide)
    refine ev_ld_hdr (by decide) h0.slice_scratch_cap hm_sc <| ev_jnz_uge rfl rfl (fun h16 => ?_)
      (fun _ => head_wp_jump rfl rfl (hJsc _ mL hs1_mc))
    have h4188 : 4188 < vs0.scratch_buf.length :=
      hscl0.symm ▸ Nat.lt_of_lt_of_le (by decide) h16
    exact ev_ld_hdr (by decide) h0.slice_scratch_buf hm_sc <| head_wp_zext rfl (by decide) <|
      ev_st_s2 (ev_z64 4188#32) h4188 hm_sc fun mS hmS => head_wp_jump rfl rfl <|
        hJsc _ mS (elimVars_update_scr hs1_mc (List.length_set.trans hscl0) hmS)

private theorem elimVars_fwd_round_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp res_lim : BitVec 64)
    (h0 hr : FullHdr) (vs0 vsr : ArrVals) (R : Mem 64 → Prop)
    (fc hl : Bool) (hln rd : BitVec 64) (mr : Mem 64)
    (Q : Post [i64]) (X : XPost) (JoutBr : Cont [.bool, .bool, i64, i64]) (Jfwd : Cont [.bool])
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q)
    (hOutBr : ∀ hf' vsf mf, ElimVarsInv F F0 F_cur hp h0 vs0 R hf' vsf mf →
      JoutBr (fc, hl, hln, rd, ()) mf)
    (hJfwd : ∀ fc1 hf vsf mf, ElimVarsInv F F0 F_cur hp h0 vs0 R hf vsf mf → Jfwd (fc1, ()) mf)
    (hsr : ElimVarsInv F F0 F_cur hp h0 vs0 R hr vsr mr) :
    wp Γ Q X (evFwdRoundAst hp res_lim fc hl hln rd JoutBr Jfwd) mr := by
  unfold evFwdRoundAst
  refine ev_jnz_ugt rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJfwd fc hr vsr mr hsr))
  refine ev_ld_hdr_inv (by decide) hr.slice_fwd_sub_cnt hsr <|
    elimVars_call_fwd hFwd hsr fun fs hf vsf mf hsf huns_fs =>
    ev_st_hdr_inv (h' := hf.set_fwd_sub_cnt hr.fwd_sub_cnt) hF (by decide) hf.slice_fwd_sub_cnt
      (hf.set_fwd_sub_cnt_toBytes hr.fwd_sub_cnt) hsf rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl fun mfa hsfa =>
    ev_jnz_eq rfl rfl
      (fun h20 => head_wp_ret rfl (elimVars_finish hQ hsfa 20#64 (Or.inr rfl) fun _ => huns_fs h20))
      fun _ => ev_ld_hdr_inv (by decide)
        (hf.set_fwd_sub_cnt hr.fwd_sub_cnt).slice_inconsistent hsfa <|
      ev_jnz_ne rfl rfl
        (fun hinc => head_wp_ret rfl (elimVars_finish hQ hsfa 20#64 (Or.inr rfl) fun _ =>
          elimVars_unsat_of_inc hsfa hinc)) fun _ =>
      ev_ld_hdr_inv (by decide) (hf.set_fwd_sub_cnt hr.fwd_sub_cnt).slice_oom hsfa <|
      ev_jnz_ne rfl rfl (fun _ => head_wp_jump rfl rfl (hOutBr _ vsf mfa hsfa)) fun _ =>
      head_wp_cmp_eq rfl rfl <| head_wp_jump rfl rfl (hJfwd _ _ vsf mfa hsfa)

private theorem elimVars_ws1_init_wp (Γ : Env) (F : ElimExtraFrame)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 h2 : FullHdr) (vs0 vs2 : ArrVals) (R : Mem 64 → Prop) (m2 : Mem 64)
    (Q : Post [i64]) (X : XPost) (kRest : Expr Val Cont [i64])
    (hs2 : ElimVarsInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hRest : ∀ vs2w mL, ElimVarsInv F F0 F_cur hp h0 vs0 R h2 vs2w mL → wp Γ Q X kRest mL) :
    wp Γ Q X (evWs1InitAst h0.work_stk1 h0.max_vars h2.cur_vars kRest) m2 := by
  unfold evWs1InitAst
  have hcv2 : h2.cur_vars = h0.cur_vars := hs2.frame.cur_vars
  have hmv2 : h2.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hs2.frame.cfg
  have hmv0 : h0.max_vars.toNat < 2 * 2 ^ 28 := hmv2 ▸ hs2.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcv2 ▸ hmv2 ▸ hs2.bounds.cur_vars_le
  have hws1_eq : h2.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hs2.frame.cfg
  have hm_w0 := elimVars_carve_ws1 hs2; rw [hws1_eq] at hm_w0
  have hwsl0 : vs2.work_stk1.length = 2 * h0.max_vars.toNat :=
    hmv2 ▸ hs2.lens .work_stk1 (by decide)
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32)) (fun s => (s.1, ()))
    (fun s => h0.cur_vars.toNat - s.1.toNat)
    (fun s mL => s.1.toNat ≤ h0.cur_vars.toNat ∧ s.2.length = 2 * h0.max_vars.toNat ∧
      (Eq (h2.At hp) ⋆ (array (t := i32) h0.work_stk1 s.2 ⋆
        (ArrSet h2 (elimVarsArrs.filter (· ∉ elimWs1Arrs)) vs2 ⋆ (F hp h2 ⋆ R)))) mL)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, vs2.work_stk1) m2 ⟨Nat.zero_le _, hwsl0, hm_w0⟩))
    ?_
  rintro _ ⟨ii, ws1⟩ mL ⟨hii_le, hwsl, hmL⟩ ih; rw [Blocks.get_here]
  refine ev_jnz_ult rfl rfl (fun hii_lt' => ?_) (fun _ => hRest _ mL <|
    elimVars_update_ws1 hs2 (hmv2.symm ▸ hwsl) (hws1_eq.symm ▸ hmL))
  have hii_lt : ii.toNat < h0.cur_vars.toNat := hcv2 ▸ hii_lt'
  have hidx_lt : h0.max_vars.toNat + ii.toNat < ws1.length := by
    rw [hwsl, Nat.two_mul]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hii_lt hcv0) _
  have hidx_n : (h0.max_vars + ii).toNat = h0.max_vars.toNat + ii.toNat :=
    ev_add_64 (Nat.lt_trans (hwsl ▸ hidx_lt) (ev_2lt29_64 hmv0))
  have hinc := elimVars_bv_inc hii_lt (ev_lt29_63 (Nat.lt_of_le_of_lt hcv0 hmv0))
  exact head_wp_add rfl rfl <| ev_st_s2 hidx_n hidx_lt hmL fun mL' hmL' => head_wp_add rfl rfl <|
    head_wp_jump rfl rfl <| ih (ii + 1#64, ws1.set (h0.max_vars.toNat + ii.toNat) 0xFFFFFFFF#32) mL'
      (hinc.symm ▸ ev_sub_succ hii_lt)
      ⟨hinc.symm ▸ Nat.succ_le_of_lt hii_lt, List.length_set.trans hwsl, hmL'⟩

private theorem elimVars_push_iter_wp (Γ : Env) (F : ElimExtraFrame)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp hlp ii : BitVec 64)
    (h0 h2a : FullHdr) (vs0 vsp : ArrVals) (R : Mem 64 → Prop) (mp : Mem 64)
    (Q : Post [i64]) (X : XPost) (Jp : Cont [i64, i64])
    (hsp : ElimVarsInv F F0 F_cur hp h0 vs0 R h2a vsp mp)
    (hii_lt : ii.toNat < h0.cur_vars.toNat) (hhlp_le : hlp.toNat ≤ h0.cur_vars.toNat)
    (hJp : ∀ hlp' vsp' mp', hlp'.toNat ≤ h0.cur_vars.toNat →
      ElimVarsInv F F0 F_cur hp h0 vs0 R h2a vsp' mp' → Jp (hlp', ii + 1#64, ()) mp') :
    wp Γ Q X (evPushIterAst hp h0.flags h0.values hlp ii Jp) mp := by
  unfold evPushIterAst
  have hmv2 : h2a.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsp.frame.cfg
  have hcv2 : h2a.cur_vars = h0.cur_vars := hsp.frame.cur_vars
  have hmv0 : h0.max_vars.toNat < 2 * 2 ^ 28 := hmv2 ▸ hsp.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcv2 ▸ hmv2 ▸ hsp.bounds.cur_vars_le
  have hmp_fv := elimVars_carve_fv hsp
  rw [show h2a.flags = h0.flags from congrArg FullHdrCfg.flags hsp.frame.cfg,
      show h2a.values = h0.values from congrArg FullHdrCfg.values hsp.frame.cfg] at hmp_fv
  have hfll_p : vsp.flags.length = h0.max_vars.toNat := hmv2 ▸ hsp.lens .flags (by decide)
  have hvall_p : vsp.values.length = 2 * h0.max_vars.toNat := hmv2 ▸ hsp.lens .values (by decide)
  have hii_fl : ii.toNat < vsp.flags.length := hfll_p.symm ▸ Nat.lt_of_lt_of_le hii_lt hcv0
  have h2ii_v : 2 * ii.toNat < vsp.values.length :=
    hvall_p.symm ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hii_lt hcv0) (by decide)
  have h2ii_n : (ii <<< (1 : Nat)).toNat = 2 * ii.toNat :=
    ev_shl1_64 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hii_lt hcv0)
      (by decide)) (ev_2lt29_64 hmv0))
  refine wp_join_state (ts := [i64]) (α := BitVec 64 × ArrVals) (fun s => (s.1, ()))
    (fun s mp' => s.1.toNat ≤ h0.cur_vars.toNat ∧ ElimVarsInv F F0 F_cur hp h0 vs0 R h2a s.2 mp')
    (fun _ s mp' ⟨hhlp', hsp'⟩ => by
      rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJp s.1 s.2 mp' hhlp' hsp'))
    ?_
  intro _ hJs
  exact ev_ld_s2 rfl hii_fl hmp_fv <| head_wp_or rfl rfl <| head_wp_and rfl rfl <|
    head_wp_or rfl rfl <| ev_jnz_eq rfl rfl (fun _ => ev_shl1 <| ev_ld_s3_8 h2ii_n h2ii_v hmp_fv <|
      head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_sext rfl (by decide) <| ev_jnz_eq rfl rfl (fun _ => head_wp_trunc rfl (by decide) <|
        elimVars_call_push hPush hsp (hcv2.symm ▸ hhlp_le) fun hlp' vsp' mp' hhlp' hsp' _ =>
          head_wp_jump rfl rfl (hJs (hlp', vsp') mp' ⟨hcv2 ▸ hhlp', hsp'⟩))
        (fun _ => head_wp_jump rfl rfl (hJs (hlp, vsp) mp ⟨hhlp_le, hsp⟩)))
      (fun _ => head_wp_jump rfl rfl (hJs (hlp, vsp) mp ⟨hhlp_le, hsp⟩))

private theorem elimVars_outer_iter_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (hFl : Γ.Has "kissat_bve_flush_units_while_connected"
      (bveFlushUnitsWhileConnectedSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hPop : Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec)
    (hVar : Γ.Has "kissat_eliminate_variable" (eliminateVariableSpecWith F))
    (hFlL : Γ.Has "kissat_flush_large_connected" (flushLargeConnectedSpecWith F))
    (hCol : Γ.Has "kissat_dense_collect" (denseCollectSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp res_lim hln rd : BitVec 64}
    {fc hl : Bool} {h0 hr : FullHdr} {vs0 vsr : ArrVals} {R : Mem 64 → Prop} {mr : Mem 64}
    {Q : Post [i64]} {X : XPost} {JoutBr Jout : Cont [.bool, .bool, i64, i64]}
    (hsr : ElimVarsInv F F0 F_cur hp h0 vs0 R hr vsr mr)
    (hOutBr : ∀ s : Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals, ∀ m',
      ElimVarsInv F F0 F_cur hp h0 vs0 R s.2.2.2.2.1 s.2.2.2.2.2 m' →
      JoutBr (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()) m')
    (hJout : ∀ s : Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals, ∀ m',
      2 - s.2.2.2.1.toNat < 2 - rd.toNat →
      s.2.2.2.1.toNat ≤ 2 ∧ ElimVarsInv F F0 F_cur hp h0 vs0 R s.2.2.2.2.1 s.2.2.2.2.2 m' →
      Jout (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()) m')
    (hQ : EvQPost F F0 F_cur hp h0 vs0 R Q) :
    wp Γ Q X (evOuterIterAst hp res_lim h0.flags h0.values h0.work_stk1 h0.work_stk2 h0.max_vars
      JoutBr Jout fc hl hln rd) mr := by
  unfold evOuterIterAst
  have hmvr : hr.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsr.frame.cfg
  have hmv0 : h0.max_vars.toNat < 2 * 2 ^ 28 := hmvr ▸ hsr.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
    hsr.frame.cur_vars ▸ hmvr ▸ hsr.bounds.cur_vars_le
  have hbrk : JoutBr (fc, hl, hln, rd, ()) mr := hOutBr (fc, hl, hln, rd, hr, vsr) mr hsr
  refine ev_jnz_ult rfl rfl (fun hrd_lt => ?_) (fun _ => head_wp_jump rfl rfl hbrk)
  refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl hbrk) fun _ =>
    ev_ld_hdr_inv (by decide) hr.slice_res_sz hsr <| ev_jnz_ule rfl rfl (fun _ =>
    ev_ld_hdr_inv (by decide) hr.slice_fuel hsr <| ev_jnz_ugt rfl rfl (fun _ =>
    ev_ld_hdr_inv (by decide) hr.slice_oom hsr <| ev_jnz_eq rfl rfl (fun _ =>
    ev_ld_hdr_inv (by decide) hr.slice_inconsistent hsr <| ev_jnz_eq rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl hbrk)) (fun _ => head_wp_jump rfl rfl hbrk))
      (fun _ => head_wp_jump rfl rfl hbrk)) (fun _ => head_wp_jump rfl rfl hbrk)
  refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals) (fun s => (s.1, ()))
    (fun s mf => ElimVarsInv F F0 F_cur hp h0 vs0 R s.2.1 s.2.2 mf) ?_
    (fun _ hJfwd => elimVars_fwd_round_wp Γ F hF hFwd F0 F_cur hp res_lim h0 hr vs0 vsr R
      fc hl hln rd mr Q X _ _ hQ (fun hf' vsf mf hsfa => hOutBr (fc, hl, hln, rd, hf', vsf) mf hsfa)
      (fun fc1 hf vsf mf hsf => hJfwd (fc1, hf, vsf) mf hsf) hsr)
  rintro _ ⟨fc1, hf, vsf⟩ mf hsf; rw [Blocks.get_here]
  refine elimVars_call_flush_connected hFl hsf (fun hc => by cases hc) fun ok1 h2 vs2 m2 hs2 _
    huns1 _ => head_wp_jnz rfl (fun _ => ?_) (fun hok => head_wp_ret rfl <|
      elimVars_finish hQ hs2 20#64 (Or.inr rfl) fun _ => huns1 hok)
  have hcv2 : h2.cur_vars = h0.cur_vars := hs2.frame.cur_vars
  have hsc2 : h2.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hs2.frame.cfg
  refine ev_ld_hdr_inv (by decide) h2.slice_cur_vars hs2 <|
    elimVars_ws1_init_wp Γ F F0 F_cur hp h0 h2 vs0 vs2 R m2 Q X _ hs2 fun vs2w mL hs2w =>
    ev_shl1 <| ev_ld_hdr_inv (by decide) h2.slice_watch_vec hs2w <|
    ev_ld_hdr_inv (by decide) h2.slice_watch_stk hs2w <|
    elimVars_occ_init_wp Γ F hF F0 F_cur hp h0 h2 vs0 vs2w R mL Q X _ hs2w fun _ws2' mA hs2a => ?_
  let h2a := h2.set_ant_sz 1#64
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × ArrVals)
    (fun s => (s.1, s.2.1, ())) (fun s => h0.cur_vars.toNat - s.2.1.toNat)
    (fun s mp => s.2.1.toNat ≤ h0.cur_vars.toNat ∧ s.1.toNat ≤ h0.cur_vars.toNat ∧
      ElimVarsInv F F0 F_cur hp h0 vs0 R h2a s.2.2 mp)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#64, 0#64, _) mA ⟨Nat.zero_le _, Nat.zero_le _, hs2a⟩)
    ?_
  rintro _ ⟨hlp, ii, vsp⟩ mp ⟨_, hhlp_le, hsp⟩ ihP; rw [Blocks.get_here]
  refine ev_jnz_ult rfl rfl (fun hii_lt' => ?_) (fun _ => ?_)
  · have hii_lt : ii.toNat < h0.cur_vars.toNat := hcv2 ▸ hii_lt'
    have hinc := elimVars_bv_inc hii_lt (ev_lt29_63 (Nat.lt_of_le_of_lt hcv0 hmv0))
    exact elimVars_push_iter_wp Γ F hPush F0 F_cur hp hlp ii h0 h2a vs0 vsp R mp Q X _ hsp
      hii_lt hhlp_le fun hlp' vsp' mp' hhlp' hsp' => ihP (hlp', ii + 1#64, vsp') mp'
        (hinc.symm ▸ ev_sub_succ hii_lt) ⟨hinc.symm ▸ Nat.succ_le_of_lt hii_lt, hhlp', hsp'⟩
  · refine ev_ld_hdr_inv (by decide) h2a.slice_scratch_buf hsp <|
      wp_join_state1 (t := i32) (α := BitVec 32) id
        (fun hidx_el m' => hidx_el.toNat = bveHeapIdx h2 ∧ mp = m') ?_
        (fun _ hJh => ev_ld_hdr_inv (by decide) h2a.slice_scratch_cap hsp <| ev_jnz_uge rfl rfl
          (fun h16 => head_wp_jump rfl rfl <| hJh 4133#32 mp ⟨by
            change 16384 ≤ h2.scratch_cap.toNat at h16
            unfold bveHeapIdx; simp only [h16, ↓reduceIte]; rfl, rfl⟩)
          (fun hlt => head_wp_jump rfl rfl <| hJh 1059#32 mp ⟨by
            change h2.scratch_cap.toNat < 16384 at hlt
            unfold bveHeapIdx; simp only [Nat.not_le.mpr hlt, ↓reduceIte]; rfl, rfl⟩))
    rintro _ hidx_el _ ⟨hhidx_eq, rfl⟩; rw [Blocks.get_here]; dsimp only [id]
    refine wp_join_state0 (α := ArrVals)
      (fun vsp0 mp0 => ElimVarsInv F F0 F_cur hp h0 vs0 R h2a vsp0 mp0) ?_
      (fun _ hJw => elimVars_store_hlen_wp hsp rfl hhidx_eq hhlp_le fun vsp' mp' hsp' _ =>
        hJw vsp' mp' hsp')
    rintro _ vsp0 mp0 hsp0; rw [Blocks.get_here]
    refine wp_join_state (ts := [.bool, i64, .bool])
      (α := Bool × BitVec 64 × Bool × FullHdr × ArrVals) (fun s => (s.1, s.2.1, s.2.2.1, ()))
      (fun s m3 => ElimVarsInv F F0 F_cur hp h0 vs0 R s.2.2.2.1 s.2.2.2.2 m3) ?_ ?_
    · rintro _ ⟨hl1, hln1, re1, h3, vs3⟩ m3 hs3; rw [Blocks.get_here]
      refine elimVars_inbr_wp Γ F hF hFlL hCol F0 F_cur hp res_lim h0 h3 vs0 vs3 R fc1 hl1 hln1
        re1 rd m3 Q X _ _ (fun fc2 h4 vs4 m4 hs4 => hOutBr (fc2, hl1, hln1, rd, h4, vs4) m4 hs4)
        (fun fc2 h4 vs4 m4 hs4 => ?_) hs3
      have hrd_inc := elimVars_bv_inc hrd_lt (by decide)
      exact hJout (fc2, hl1, hln1, rd + 1#64, h4, vs4) m4 (hrd_inc.symm ▸ ev_sub_succ hrd_lt)
        ⟨hrd_inc.symm ▸ Nat.succ_le_of_lt hrd_lt, hs4⟩
    intro _ hInBr
    unfold evInLoopAst
    refine wp_while_state (ts := [i64, .bool]) (α := BitVec 64 × Bool × FullHdr × ArrVals)
      (fun s => (s.1, s.2.1, ()))
      (fun s => s.2.2.1.fuel.toNat * (h0.cur_vars.toNat + 1) + s.1.toNat)
      (fun s mi => s.1.toNat ≤ h0.cur_vars.toNat ∧
        ElimVarsInv F F0 F_cur hp h0 vs0 R s.2.2.1 s.2.2.2 mi)
      (fun _ hJin => head_wp_jump rfl rfl <| hJin (hlp, false, h2a, vsp0) mp0 ⟨hhlp_le, hsp0⟩) ?_
    rintro _ ⟨hli, rei, hi, vsi⟩ mi ⟨hhli_le, hsi⟩ ihIn; rw [Blocks.get_here]
    have hcvi : hi.cur_vars = h0.cur_vars := hsi.frame.cur_vars
    have hmvi : hi.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsi.frame.cfg
    have hsci : hi.scratch_cap = h2.scratch_cap :=
      (congrArg FullHdrCfg.scratch_cap hsi.frame.cfg).trans hsc2.symm
    have hscr_i : hi.scratch_buf = h2.scratch_buf :=
      (congrArg FullHdrCfg.scratch_buf hsi.frame.cfg).trans
        (congrArg FullHdrCfg.scratch_buf hs2.frame.cfg).symm
    have hhidx_i : hidx_el.toNat = bveHeapIdx hi := by rw [hhidx_eq]; unfold bveHeapIdx; rw [hsci]
    have hbr_i : _ := hInBr (hl, hli, rei, hi, vsi) mi hsi
    refine ev_jnz_ugt rfl rfl (fun hhli_pos => ?_) (fun _ => head_wp_jump rfl rfl hbr_i)
    refine ev_ld_hdr_inv (by decide) hi.slice_fuel hsi <| ev_jnz_ugt rfl rfl (fun hfu_pos =>
      ev_ld_hdr_inv (by decide) hi.slice_oom hsi <| ev_jnz_eq rfl rfl (fun _ =>
      ev_ld_hdr_inv (by decide) hi.slice_inconsistent hsi <| ev_jnz_eq rfl rfl (fun _ =>
      ev_ld_hdr_inv (by decide) hi.slice_res_sz hsi <| ev_jnz_ugt rfl rfl
        (fun _ => head_wp_jump rfl rfl (hInBr (true, hli, rei, hi, vsi) mi hsi)) fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl hbr_i)) (fun _ => head_wp_jump rfl rfl hbr_i))
        (fun _ => head_wp_jump rfl rfl hbr_i)
    have hhli_dec := elimVars_bv_dec hhli_pos
    have hhli1_le : (hli - 1#64).toNat ≤ h0.cur_vars.toNat :=
      hhli_dec.symm ▸ Nat.le_trans (Nat.sub_le _ 1) hhli_le
    refine elimVars_call_pop hPop hsi fun v vsp1 mp1 hsp1 => head_wp_sub rfl rfl <|
      wp_join_state0 (α := ArrVals) (fun vsp2 mp2 =>
        ElimVarsInv F F0 F_cur hp h0 vs0 R hi vsp2 mp2 ∧
        (2048 ≤ hi.scratch_cap.toNat →
          (vsp2.scratch_buf[bveHeapIdx hi]?.getD 0#32).toNat ≤ hi.cur_vars.toNat)) ?_
      (fun _ hJw => elimVars_store_hlen_wp hsp1 hscr_i hhidx_i hhli1_le
        fun vsp2 mp2 hsp2 hhi2 => hJw vsp2 mp2 ⟨hsp2, hhi2⟩)
    rintro _ vsp2 mp2 ⟨hsp2, hhi2⟩; rw [Blocks.get_here]
    have hfl_i : hi.flags = h0.flags := congrArg FullHdrCfg.flags hsi.frame.cfg
    have hval_i : hi.values = h0.values := congrArg FullHdrCfg.values hsi.frame.cfg
    have hmp2_fv := elimVars_carve_fv hsp2; rw [hfl_i, hval_i] at hmp2_fv
    have hfll2 : vsp2.flags.length = h0.max_vars.toNat := hmvi ▸ hsp2.lens .flags (by decide)
    have hvall2 : vsp2.values.length = 2 * h0.max_vars.toNat := hmvi ▸ hsp2.lens .values (by decide)
    have hcont : _ := ihIn (hli - 1#64, rei, hi, vsp2) mp2
      (Nat.add_lt_add_left (hhli_dec.symm ▸ Nat.sub_lt hhli_pos (by decide)) _) ⟨hhli1_le, hsp2⟩
    refine ev_ld_hdr (by decide) hi.slice_cur_vars hmp2_fv <| ev_jnz_eq rfl rfl
      (fun _ => head_wp_jump rfl rfl hcont) fun _ => head_wp_zext rfl (by decide) <|
      ev_jnz_uge rfl rfl (fun _ => head_wp_jump rfl rfl hcont) fun hv_lt' => ?_
    have hv_lt : v.toNat < hi.cur_vars.toNat := ev_z64 v ▸ hv_lt'
    have hv_lt0 : v.toNat < h0.cur_vars.toNat := hcvi ▸ hv_lt
    have hv_fl : v.toNat < vsp2.flags.length := hfll2.symm ▸ Nat.lt_of_lt_of_le hv_lt0 hcv0
    have h2v_lt : 2 * v.toNat < vsp2.values.length :=
      hvall2.symm ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hv_lt0 hcv0) (by decide)
    have h2v_n : (v.setWidth 64 <<< (1 : Nat)).toNat = 2 * v.toNat := by
      rw [ev_shl1_64 (by rw [ev_z64]; exact Nat.lt_trans (hvall2 ▸ h2v_lt) (ev_2lt29_64 hmv0)),
        ev_z64]
    refine head_wp_zext rfl (by decide) <| ev_ld_s2 (ev_z64 v) hv_fl hmp2_fv <|
      head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <| ev_jnz_ne rfl rfl
        (fun _ => head_wp_jump rfl rfl hcont) fun _ => head_wp_zext rfl (by decide) <| ev_shl1 <|
      ev_ld_s3_8 h2v_n h2v_lt hmp2_fv <| head_wp_trunc rfl (by decide) <|
      head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <| ev_jnz_ne rfl rfl
        (fun _ => head_wp_jump rfl rfl hcont) fun hval_raw => ?_
    have hval0_v : vsp2.values[2 * v.toNat]?.getD 0#8 = 0#8 := by
      rw [List.getElem?_eq_getElem h2v_lt, Option.getD_some]
      exact elimVars_bv8_eq_zero_of_sext32 (by dsimp only [Arg.val] at hval_raw; exact hval_raw)
    have hfu_dec : (hi.fuel - 1#64).toNat = hi.fuel.toNat - 1 := elimVars_bv_dec hfu_pos
    refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_zext rfl (by decide) <| ev_ld_s2 (ev_z64 v) hv_fl hmp2_fv <|
      head_wp_not_bits rfl <| head_wp_and rfl rfl <| wp_store_array (t := i32) (by decide)
        (ev_addr4 (ev_z64 v)) hv_fl (ev_rot2 hmp2_fv) fun mpf0 hmpf0 => ?_
    have hmpf1 := ev_rot2 hmpf0
    refine ev_ld_hdr (by decide) hi.slice_fuel hmpf1 <| head_wp_sub rfl rfl <|
      ev_st_hdr (h' := hi.set_fuel (hi.fuel - 1#64)) (by decide) hi.slice_fuel
        (hi.set_fuel_toBytes (hi.fuel - 1#64)) hmpf1 fun mpf hmpf => ?_
    have hspf := elimVars_update_flags_fuel hF hsp2 (hmvi.symm ▸ List.length_set.trans hfll2)
      (hfu_dec.symm ▸ Nat.sub_le _ 1) (hfl_i.symm ▸ hval_i.symm ▸ hmpf)
    refine ev_ld_hdr_inv (by decide) (hi.set_fuel (hi.fuel - 1#64)).slice_bve_cnt hspf <|
      elimVars_call_elimVar hVar hspf hv_lt hval0_v hhi2 fun st hv_h vsv mv hsv hhi_v hunsv
        hfu_v => ?_
    have hsc_v : hv_h.scratch_cap = hi.scratch_cap :=
      (congrArg FullHdrCfg.scratch_cap hsv.frame.cfg).trans
        (congrArg FullHdrCfg.scratch_cap hsi.frame.cfg).symm
    have hscr_v : hv_h.scratch_buf = h2.scratch_buf :=
      (congrArg FullHdrCfg.scratch_buf hsv.frame.cfg).trans
        (congrArg FullHdrCfg.scratch_buf hs2.frame.cfg).symm
    have hhidx_v : hidx_el.toNat = bveHeapIdx hv_h := by rw [hhidx_i]; unfold bveHeapIdx; rw [hsc_v]
    refine elimVars_post_elimVar_wp Γ F hF hFl F0 F_cur hp h2.scratch_buf hidx_el h0 hv_h vs0 vsv R
      st _ _ hl rei mv Q X _ _ hQ (fun hln_v hsv' => hInBr (hl, hln_v, rei, hv_h, vsv) mv hsv')
      (fun hln_v re_e hf_h vsf_v mf_v hhln_v hfu_fl hsf_v => ?_) hscr_v hhidx_v hhli1_le hhi_v
      hunsv hsv
    have hfu_le' : hf_h.fuel.toNat + 1 ≤ hi.fuel.toNat := by
      change hv_h.fuel.toNat ≤ (hi.fuel - 1#64).toNat at hfu_v
      rw [hfu_dec] at hfu_v; rw [hfu_fl]
      exact Nat.add_le_of_le_sub hfu_pos hfu_v
    exact ihIn (hln_v, re_e, hf_h, vsf_v) mf_v (elimVars_lex_dec hfu_le' hhln_v) ⟨hhln_v, hsf_v⟩

/-! ## 4. Framed & Public WP Soundness Theorems -/

private theorem kissat_eliminate_variables_wp_framed (Γ : Env) (F : ElimExtraFrame)
    (hF : ElimFrameOk F)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (hFl : Γ.Has "kissat_bve_flush_units_while_connected"
      (bveFlushUnitsWhileConnectedSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hPop : Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec)
    (hVar : Γ.Has "kissat_eliminate_variable" (eliminateVariableSpecWith F))
    (hFlL : Γ.Has "kissat_flush_large_connected" (flushLargeConnectedSpecWith F))
    (hCol : Γ.Has "kissat_dense_collect" (denseCollectSpecWith F)) :
    ∀ a m Q X, eliminateVariablesSpecWith F a m Q X →
      Func.wp Γ kissat_eliminate_variables_body a m Q X := by
  rintro ⟨hp, res_lim, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hl0, hw0, hlm0, htmk0, hnd0, hll0, hfrok0, hcl0, hdm0, hm0,
      hQ⟩
  have hs0 : ElimVarsInv F F0 F_cur hp h0 vs0 R h0 vs0 m :=
    ⟨ElimVarsFrame.refl hcap0.elim.extend_len_le hcap0.elim.tmp_len_le hcl0,
     hb0, hcap0, hl0, hw0, hlm0, htmk0, hnd0, hll0, hfrok0, hdm0, rfl, hm0⟩
  refine ev_func_wp_congr (e := evMainAst hp res_lim) rfl ?_
  unfold evMainAst
  refine ev_ld_hdr_inv (by decide) h0.slice_flags hs0 <|
    ev_ld_hdr_inv (by decide) h0.slice_values hs0 <|
    ev_ld_hdr_inv (by decide) h0.slice_work_stk1 hs0 <|
    ev_ld_hdr_inv (by decide) h0.slice_work_stk2 hs0 <|
    ev_ld_hdr_inv (by decide) h0.slice_max_vars hs0 <|
    ev_ld_hdr_inv (by decide) h0.slice_min_clr hs0 <|
    ev_ld_hdr_inv (by decide) h0.slice_cur_vars hs0 <|
    elimVars_mclr_init_wp Γ F F0 F_cur hp h0 vs0 R m Q X _ hs0 fun vs1 m1 hs1 => ?_
  refine ev_st_hdr_inv (h' := h0.set_res_sz 0#64) hF (by decide) h0.slice_res_sz
    (h0.set_res_sz_toBytes 0#64) hs1 rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
    rfl rfl rfl rfl rfl rfl rfl fun m1r hs1r =>
    ev_ld_hdr_inv (by decide) (h0.set_res_sz 0#64).slice_ant_sz hs1r <| head_wp_cmp_ne rfl rfl <|
    ev_st_hdr_inv (h' := (h0.set_res_sz 0#64).set_ant_sz 0#64) hF (by decide)
      (h0.set_res_sz 0#64).slice_ant_sz ((h0.set_res_sz 0#64).set_ant_sz_toBytes 0#64) hs1r rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl fun m1a hs1a => ?_
  refine wp_join_state (ts := [.bool, .bool, i64, i64])
    (α := Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
    (fun s mb => ElimVarsInv F F0 F_cur hp h0 vs0 R s.2.2.2.2.1 s.2.2.2.2.2 mb)
    (fun _ s mb hsb => by
      rw [Blocks.get_here]
      exact elimVars_post_loop_wp Γ F hF F0 F_cur hp res_lim h0 s.2.2.2.2.1 vs0 s.2.2.2.2.2 R
        s.2.1 s.2.2.1 mb Q X hQ hsb) ?_
  intro _ hOutBr
  refine wp_while_state (ts := [.bool, .bool, i64, i64])
    (α := Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ())) (fun s => 2 - s.2.2.2.1.toNat)
    (fun s mr => s.2.2.2.1.toNat ≤ 2 ∧
      ElimVarsInv F F0 F_cur hp h0 vs0 R s.2.2.2.2.1 s.2.2.2.2.2 mr)
    (fun _ hJout => head_wp_jump rfl rfl <|
      hJout (_, false, 0#64, 0#64, (h0.set_res_sz 0#64).set_ant_sz 0#64, vs1) m1a
        ⟨Nat.zero_le 2, hs1a⟩)
    ?_
  rintro _ ⟨fc, hl, hln, rd, hr, vsr⟩ mr ⟨_, hsr⟩ hJout; rw [Blocks.get_here]
  exact elimVars_outer_iter_wp hF hFwd hFl hPush hPop hVar hFlL hCol hsr hOutBr hJout hQ

/-- Canonical WP soundness proof for `kissat_eliminate_variables`. -/
public theorem kissat_eliminate_variables_wp (Γ : Env)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination" forwardSubsumeDuringEliminationSpec)
    (hFl : Γ.Has "kissat_bve_flush_units_while_connected" bveFlushUnitsWhileConnectedSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hPop : Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec)
    (hVar : Γ.Has "kissat_eliminate_variable" eliminateVariableSpec)
    (hFlL : Γ.Has "kissat_flush_large_connected" flushLargeConnectedSpec)
    (hCol : Γ.Has "kissat_dense_collect" denseCollectSpec) :
    ∀ a m Q X, eliminateVariablesSpec a m Q X →
      Func.wp Γ kissat_eliminate_variables_body a m Q X := by
  rintro ⟨hp, res_lim, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hll, hfrok, hcl, hdm, hm, hQ⟩
  exact kissat_eliminate_variables_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (forwardSubsumeDuringEliminationSpecWith_emp_of_spec hFwd)
    (bveFlushUnitsWhileConnectedSpecWith_emp_of_spec hFl) hPush hPop
    (eliminateVariableSpecWith_emp_of_spec hVar)
    (flushLargeConnectedSpecWith_emp_of_spec hFlL)
    (denseCollectSpecWith_emp_of_spec hCol)
    (hp, res_lim, ()) m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hll, hfrok, hcl, hdm,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hll' hfrok' hr huns hgu23' hm' =>
        hQ r h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hll' hfrok' hr huns hgu23'
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate

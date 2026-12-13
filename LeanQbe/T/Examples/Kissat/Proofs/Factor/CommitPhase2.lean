/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitAllocHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_allocate_clause
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Spec.Clause

/-! ## Phase 2A and Phase 2B Helpers -/

@[expose] public noncomputable def binPushStep1Expr {rs : List Ty}
    (hp : Val i64) (l tag : Val i32) (defr_in : Val Ty.bool) (wl_prev : Val i64)
    (cont : Val Ty.bool → Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  .call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
    (Arg.var hp, Arg.var l, Arg.var tag, Arg.imm 0#32, Arg.imm 1#32, ()) fun r =>
  .group (sig := [[Ty.bool]]) (fun _J => .cons (fun d => cont r.1 d.1) .nil)
    (fun J => cwFld hp 0x38#64 fun wl1 => cwB (.cmp .ult i64) (.var wl1) (.var wl_prev) fun c1 =>
      .jnz (.var c1) (.jump J.1 (.imm true, ())) (.jump J.1 (.var defr_in, ())))

private theorem bin_push_step1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp wl_prev : Val i64} {l other tag : Val i32}
    {defr_in : Val Ty.bool} {R : Mem 64 → Prop} (hPushArr : Γ.Has "kissat_push_watch"
      (pushWatchArrSpec factorCommitArrs))
    (hcState : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (hl : l.toNat < 2 * h.cur_vars.toNat) (hother : other.toNat < 2 * h.cur_vars.toNat)
    (htag : tag = (other &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [l.toNat, other.toNat]))
    (cont : Val Ty.bool → Val Ty.bool → Expr Val Cont rs)
    (hcont : ∀ (r d' : Val Ty.bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CommitState F0 F_cur h0 vs0 h' vs' → h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len → h'.res_sz = h.res_sz → vs'.arena = vs.arena →
      vs'.scratch_buf = vs.scratch_buf → h'.flags = h.flags →
      CommitMem hp h' h' vs' vs' R m' → wp Γ Q X (cont r d') m') :
    wp Γ Q X (binPushStep1Expr hp l tag defr_in wl_prev cont) m := by
  have hlt := commit_lt_two_pow_31_sub_1 hcState.bounds hother
  have ht := bv32_lit_bin_tag_props hlt; have hmod2 : (0x7FFFFFFF : Nat) = 2 ^ 31 - 1 := rfl
  have hmask : other &&& 0x7FFFFFFF#32 = other := BitVec.eq_of_toNat_eq (by
    have h1 : (other &&& 0x7FFFFFFF#32).toNat = other.toNat &&& 0x7FFFFFFF := rfl
    rw [h1, hmod2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)])
  unfold binPushStep1Expr
  refine FC.Head.head_wp_call (vs := (hp, l, tag, 0#32, 1#32, ())) rfl (hPushArr _ _ _ _ ?_)
  refine ⟨h, vs, R, by decide, by decide, watchHdrBounds_of_factor hcState.bounds,
    hcState.lens, hcState.wit.watches.layout, fun _ => by rw [htag, hmask]; exact ht.2.1,
    fun h2 => absurd h2 (by decide), commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm, ?_⟩
  intro r wvec wstk wsort wlen wu m1 h1 vs1 hwb hlens hlay hoth hok hfail hm1; clear hm
  have hc1 : CommitState F0 F_cur h0 vs0 h1 vs1 := by
    cases r with
    | false => exact commitState_push_fail hcState hwb hlens hlay hoth (hfail rfl).1
    | true =>
      rcases hok rfl with ⟨_, _, hws, hpk, hnew, _⟩
      exact commitState_push_bin hcState hwb hlens hlay hl hoth hws hpk hnew
        (by rw [htag, hmask]; exact ht.1) (by rw [htag, hmask]; exact ht.2.1)
        (by rw [htag, hmask, ht.2.2]; exact hother) (by rw [htag, hmask, ht.2.2]; exact hent)
  have hfl1 : h1.flags = h.flags :=
    (hdr_rel_ptrs hc1.rel).2.2.2.2.2.2.1.trans (hdr_rel_ptrs hcState.rel).2.2.2.2.2.2.1.symm
  have hm1' := commitMem_of_arrSet hm1
  clear hwb hlens hlay hoth hok hfail hm1 hcState hlt ht hmod2 hmask
  refine wp_join_state1 (t := Ty.bool) (fun x => x) (fun _ m2 => m2 = m1) ?_ ?_
  · intro _ d' m2 hm2; subst m2; rw [Blocks.get_here]; dsimp only
    exact hcont r d' h1 vs1 m1 hc1 rfl rfl rfl rfl rfl hfl1 hm1'
  · intro J hJ; sym => fsteps_nogrp <;> ftactic => rfl

@[expose] public noncomputable def mark1ArgExpr {rs : List Ty} (xor1 : Bool)
    (fl_lit1 : Val i32) (k : Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  if xor1 then cwB (.xor i32) (.var fl_lit1) (.imm 1#32) k else k fl_lit1

private theorem mark_added_commit_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {lit : Val i32} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hMarkArr : Γ.Has "kissat_mark_added_literal" markAddedLiteralCommitSpec)
    (hc : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (hlit : lit.toNat / 2 < h.cur_vars.toNat)
    (hk : ∀ vs' m', CommitState F0 F_cur h0 vs0 h vs' → vs'.arena = vs.arena →
      vs'.tmp_lits = vs.tmp_lits → vs'.scratch_buf = vs.scratch_buf →
      CommitMem hp h h vs' vs' R m' → wp Γ Q X k m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
      (Arg.var hp, Arg.var lit, ()) fun _ => k) m := by
  refine FC.Head.head_wp_call (vs := (hp, lit, ())) rfl (hMarkArr _ _ _ _ ?_)
  refine ⟨h, vs, R, hc.bounds, hc.lens, commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm, ?_⟩
  rw [ite_eq_right (Nat.not_le_of_gt hlit)]
  intro m'; dsimp only; intro hm'
  have hgu_len : vs.glue_used.length = 64 := hc.lens .glue_used (by decide)
  let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
  have hgu_len' :
      (if (vs.flags[lit.toNat / 2]?.getD 0#32 &&& fbit) = 0#32 then
        Limits.extSet64List vs.glue_used 24 (Limits.extGet64Val vs.glue_used 24 + 1#64)
      else vs.glue_used).length = vs.glue_used.length := by
    by_cases h0 : (vs.flags[lit.toNat / 2]?.getD 0#32 &&& fbit) = 0#32
    · simp only [h0, ↓reduceIte, Limits.extSet64List, List.length_set, hgu_len]
    · simp only [h0, ↓reduceIte]
  have hgu23 :
      (if (vs.flags[lit.toNat / 2]?.getD 0#32 &&& fbit) = 0#32 then
        Limits.extSet64List vs.glue_used 24 (Limits.extGet64Val vs.glue_used 24 + 1#64)
      else vs.glue_used)[23]? = vs.glue_used[23]? := by
    by_cases h0 : (vs.flags[lit.toNat / 2]?.getD 0#32 &&& fbit) = 0#32
    · simp only [h0, ↓reduceIte, Limits.extSet64List]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    · simp only [h0, ↓reduceIte]
  have hc1 := commitState_set_flags (xs := vs.flags.set (lit.toNat / 2)
    (vs.flags[lit.toNat / 2]?.getD 0#32 ||| 8#32 ||| fbit)) hc (List.length_set ..)
  have hc2 := commitState_set_glue_used hc1 (by simpa [arrset_simp] using hgu_len')
    (by simpa [arrset_simp] using hgu23)
  exact hk _ m' hc2 rfl rfl rfl (commitMem_of_arrSet hm')

@[expose] public noncomputable def binPushFlagsMarkExpr {rs : List Ty}
    (hp fl_ptr : Val i64) (fl_lit1 l2 : Val i32) (xor1 : Bool) (j10 : Cont [i64]) :
    Expr Val Cont rs :=
  cwB (.lshr i32) (.var fl_lit1) (.imm 1#32) fun v1 => cwZIdx32Ptr fl_ptr v1 fun ad1 =>
  cwB (.lshr i32) (.var fl_lit1) (.imm 1#32) fun v1b => cwZIdx32 fl_ptr v1b fun fl1 =>
  cwB (.or i32) (.var fl1) (.imm 0x10#32) fun fl1b => .store (.var fl1b) (.var ad1)
  (cwB (.lshr i32) (.var l2) (.imm 1#32) fun v2 => cwZIdx32Ptr fl_ptr v2 fun ad2 =>
   cwB (.lshr i32) (.var l2) (.imm 1#32) fun v2b => cwZIdx32 fl_ptr v2b fun fl2 =>
   cwB (.or i32) (.var fl2) (.imm 0x10#32) fun fl2b => .store (.var fl2b) (.var ad2)
   (mark1ArgExpr xor1 fl_lit1 fun m1 =>
    .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
      (Arg.var hp, Arg.var m1, ()) fun _ =>
    .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
      (Arg.var hp, Arg.var l2, ()) fun _ =>
    cwFld hp 0x1f8#64 fun nbv => cwB (.add i64) (.var nbv) (.imm 1#64) fun nbv2 =>
    cwSetFld hp 0x1f8#64 (.var nbv2) (.jump j10 (.imm 1#64, ()))) )

private theorem bin_push_two_flags_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {fl_ptr : Val i64} {fl : List (BitVec 32)} {fl_lit1 l2 : Val i32}
    {R_fl : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hv1_lt : (fl_lit1 >>> 1#32).toNat < fl.length)
    (hv2_lt : (l2 >>> 1#32).toNat < fl.length)
    (hm : (array (t := i32) fl_ptr fl ⋆ R_fl) m)
    (hk : ∀ (fl' : List (BitVec 32)) (m' : Mem 64), fl'.length = fl.length →
      (array (t := i32) fl_ptr fl' ⋆ R_fl) m' → wp Γ Q X k m') :
    wp Γ Q X (cwB (.lshr i32) (.var fl_lit1) (.imm 1#32) fun v1 => cwZIdx32Ptr fl_ptr v1 fun ad1 =>
      cwB (.lshr i32) (.var fl_lit1) (.imm 1#32) fun v1b => cwZIdx32 fl_ptr v1b fun fl1 =>
      cwB (.or i32) (.var fl1) (.imm 0x10#32) fun fl1b => .store (.var fl1b) (.var ad1)
      (cwB (.lshr i32) (.var l2) (.imm 1#32) fun v2 => cwZIdx32Ptr fl_ptr v2 fun ad2 =>
       cwB (.lshr i32) (.var l2) (.imm 1#32) fun v2b => cwZIdx32 fl_ptr v2b fun fl2 =>
       cwB (.or i32) (.var fl2) (.imm 0x10#32) fun fl2b => .store (.var fl2b) (.var ad2) k)) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hk _ _ ?_ (by framecalc)
      omega

private theorem bin_push_inc_nb_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {hp : Val i64} {h2 : FullHdr} {R_nb : Mem 64 → Prop} (J10 : Cont [i64])
    (hm : (Eq (h2.At hp) ⋆ R_nb) m)
    (hJ10 : ∀ m', (Eq ((h2.set_num_binary (h2.num_binary + 1#64)).At hp) ⋆ R_nb) m' →
      J10 (1#64, ()) m') :
    wp Γ Q X (cwFld hp 0x1f8#64 fun nbv => cwB (.add i64) (.var nbv) (.imm 1#64) fun nbv2 =>
      cwSetFld hp 0x1f8#64 (.var nbv2) (.jump J10 (.imm 1#64, ()))) m := by
  sym =>
    fsteps_nogrp
    ftactic => framecalc

private theorem bin_push_flags_mark_ok {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {hp : Val i64} {fl_lit1 l2 : Val i32}
    {xor1 : Bool} {cv al rsz : Val i64} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    (J10 : Cont [i64]) (hMarkArr : Γ.Has "kissat_mark_added_literal" markAddedLiteralCommitSpec)
    (hc2 : CommitState F0 F_cur h0 vs0 h2 vs2)
    (hcv2 : h2.cur_vars = cv) (hal2 : h2.arena_len = al) (hrsz2 : h2.res_sz = rsz)
    (har2 : vs2.arena = ar) (hsb2 : vs2.scratch_buf = sb)
    (hm2 : CommitMem hp h2 h2 vs2 vs2 R m)
    (hfl1_lt : (fl_lit1 >>> 1#32).toNat < h2.cur_vars.toNat)
    (hl2_lt : l2.toNat < 2 * h2.cur_vars.toNat)
    (hm1_lt : (if xor1 then (fl_lit1 ^^^ 1#32).toNat else fl_lit1.toNat) / 2 < h2.cur_vars.toNat)
    (hJ10 : ∀ (h3 : FullHdr) (vs3 : ArrVals) (m3 : Mem 64),
      CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h3 vs3 m3 → J10 (1#64, ()) m3) :
    wp Γ Q X (binPushFlagsMarkExpr hp h2.flags fl_lit1 l2 xor1 J10) m := by
  unfold binPushFlagsMarkExpr mark1ArgExpr
  have hfl_len : vs2.flags.length = h2.max_vars.toNat := hc2.lens .flags (by decide)
  have hcv_le := hc2.bounds.toDenseHdrBounds.cur_vars_le
  have hv1_lt : (fl_lit1 >>> 1#32).toNat < vs2.flags.length := by omega
  have hv2_lt : (l2 >>> 1#32).toNat < vs2.flags.length := by rw [bv32_var_toNat]; omega
  dsimp only [CommitMem] at hm2
  refine bin_push_two_flags_wp hv1_lt hv2_lt (by framecalc using hm2) fun pk2 m2 hlen2 hm2' => ?_
  let vs3 := vs2.set .flags pk2
  have hc3 := commitState_set_flags hc2 hlen2
  have hm3 : CommitMem hp h2 h2 vs3 vs3 R m2 :=
    commitMem_set_flags_mem (by framecalc using hm2')
  have stepMark1 : ∀ (m1v : Val i32) (m_in : Mem 64),
      m1v.toNat / 2 < h2.cur_vars.toNat → CommitMem hp h2 h2 vs3 vs3 R m_in →
      wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
        (Arg.var hp, Arg.var m1v, ()) fun _ =>
        .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
          (Arg.var hp, Arg.var l2, ()) fun _ =>
        cwFld hp 0x1f8#64 fun nbv => cwB (.add i64) (.var nbv) (.imm 1#64) fun nbv2 =>
        cwSetFld hp 0x1f8#64 (.var nbv2)
          (.jump (ts := [i64]) J10 (Arg.imm 1#64, ()))) m_in := by
    intro m1v m_in hm1v hm_in
    refine mark_added_commit_step hMarkArr hc3 hm_in hm1v
      fun vs4 m4 hc4 har4 _ hsb4 hm4 => ?_
    refine mark_added_commit_step hMarkArr hc4 hm4 (by omega)
      fun vs5 m5 hc5 har5 _ hsb5 hm5 => ?_
    dsimp only [CommitMem] at hm5
    refine bin_push_inc_nb_wp J10 (by framecalc using hm5) fun m6 hm6 =>
      hJ10 (h2.set_num_binary (h2.num_binary + 1#64)) vs5 m6
        ⟨commitState_set_num_binary hc5 (h2.num_binary + 1#64), hcv2, hal2, hrsz2,
          har5.trans (har4.trans har2), hsb5.trans (hsb4.trans hsb2),
          commitMem_set_hdr rfl (by dsimp only [CommitMem]; framecalc using hm6)⟩
  cases xor1
  · exact stepMark1 fl_lit1 m2 hm1_lt hm3
  · sym => fsteps_nogrp; ftactic => exact stepMark1 (fl_lit1 ^^^ 1#32) m2 hm1_lt hm3

@[expose] public noncomputable def binPushTailExpr {rs : List Ty}
    (hp fl_ptr : Val i64) (fl_lit1 l2 : Val i32) (xor1 : Bool) (r1 q1 q2 : Val Ty.bool)
    (cont : Val Ty.bool → Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i64]]) (fun _J10 => .cons (fun res => cont q1 res.1) .nil)
    (fun J10 => .group (sig := [[]]) (fun _J11 => .cons (fun _ =>
        cwSetFld hp 0x2f8#64 (.imm (t := i64) 1#64) (.jump J10.1 (.imm 2#64, ()))) .nil)
      (fun J11 => .jnz (.var r1) (.jnz (.var q2)
        (binPushFlagsMarkExpr hp fl_ptr fl_lit1 l2 xor1 J10.1) (.jump J11.1 ())) (.jump J11.1 ())))

private theorem bin_push_tail {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {hp cv al rsz fl_ptr : Val i64} {ar sb : List (BitVec 32)}
    {fl_lit1 l2 : Val i32} {xor1 : Bool} {r1 q1 q2 : Val Ty.bool} {R : Mem 64 → Prop}
    (hMarkArr : Γ.Has "kissat_mark_added_literal" markAddedLiteralCommitSpec)
    (hc2 : CommitState F0 F_cur h0 vs0 h2 vs2)
    (hcv2 : h2.cur_vars = cv) (hal2 : h2.arena_len = al) (hrsz2 : h2.res_sz = rsz)
    (har2 : vs2.arena = ar) (hsb2 : vs2.scratch_buf = sb) (hfl2 : h2.flags = fl_ptr)
    (hm2 : CommitMem hp h2 h2 vs2 vs2 R m)
    (hfl1_lt : (fl_lit1 >>> 1#32).toNat < cv.toNat) (hl2 : l2.toNat < 2 * cv.toNat)
    (hm1_lt : (if xor1 then (fl_lit1 ^^^ 1#32).toNat else fl_lit1.toNat) / 2 < cv.toNat)
    (cont : Val Ty.bool → Val i64 → Expr Val Cont rs)
    (hcont : ∀ (res' : Val i64) (h3 : FullHdr) (vs3 : ArrVals) (m3 : Mem 64),
      CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h3 vs3 m3 →
      wp Γ Q X (cont q1 res') m3) :
    wp Γ Q X (binPushTailExpr hp fl_ptr fl_lit1 l2 xor1 r1 q1 q2 cont) m := by
  unfold binPushTailExpr
  refine wp_join_state1 (t := i64) (fun st : BitVec 64 × FullHdr × ArrVals => st.1)
    (fun (_, h3, vs3) m3 => CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h3 vs3 m3) ?_ ?_
  · intro _ ⟨res', h3, vs3⟩ m3 pkg; rw [Blocks.get_here]; dsimp only; exact hcont res' h3 vs3 m3 pkg
  · intro J10 hJ10
    refine wp_join_state0 (α := Unit) (fun _ m3 => m3 = m) ?_ ?_
    · intro _ _ m3 hm3; subst m3; rw [Blocks.get_here]; try dsimp only
      sym => fsteps_nogrp; ftactic =>
          refine hJ10 (2#64, _, _) _ ⟨commitState_set_oom hc2 1#64, hcv2, hal2, hrsz2, har2,
            hsb2, commitMem_set_hdr rfl ?_⟩
          dsimp only [CommitMem]; framecalc
    · intro J11 hJ11
      rw [wp_jnz]
      refine ⟨fun _ => ?_, fun _ => by sym => fsteps_nogrp; ftactic => exact hJ11 () m rfl⟩
      rw [wp_jnz]
      refine ⟨fun _ => ?_, fun _ => by sym => fsteps_nogrp; ftactic => exact hJ11 () m rfl⟩
      rw [← hfl2]
      exact bin_push_flags_mark_ok J10 hMarkArr hc2 hcv2 hal2 hrsz2 har2 hsb2 hm2
        (by rw [hcv2]; exact hfl1_lt) (by rw [hcv2]; exact hl2) (by rw [hcv2]; exact hm1_lt)
        fun h3 vs3 m3 pkg => hJ10 (1#64, h3, vs3) m3 pkg

@[expose] public noncomputable def binPushMidExpr {rs : List Ty}
    (hp fl_ptr : Val i64) (fl_lit1 tag1 l2 : Val i32) (xor1 : Bool) (r1 d3 : Val Ty.bool)
    (cont : Val Ty.bool → Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[Ty.bool, Ty.bool]])
    (fun _J9 => .cons
      (fun q => binPushTailExpr hp fl_ptr fl_lit1 l2 xor1 r1 q.1 q.2.1 cont) .nil)
    (fun J9 => .jnz (.var r1) (cwFld hp 0x38#64 fun wl1 =>
       binPushStep1Expr hp l2 tag1 d3 wl1 (fun r2 d4 => .jump J9.1 (.var d4, .var r2, ())))
      (.jump J9.1 (.var d3, .imm false, ())))

@[expose] public noncomputable def binCommitExpr {rs : List Ty}
    (hp fl_ptr : Val i64) (fl_lit1 l1 l2 : Val i32) (xor1 : Bool) (defr_b : Val Ty.bool)
    (cont : Val Ty.bool → Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.and i32) (.var l2) (.imm 0x7FFFFFFF#32) fun a1 =>
  cwB (.or i32) (.var a1) (.imm 0x80000000#32) fun tag2 =>
  cwB (.and i32) (.var l1) (.imm 0x7FFFFFFF#32) fun a2 =>
  cwB (.or i32) (.var a2) (.imm 0x80000000#32) fun tag1 =>
  cwFld hp 0x38#64 fun wl0 => binPushStep1Expr hp l1 tag2 defr_b wl0
    (fun r1 d3 => binPushMidExpr hp fl_ptr fl_lit1 tag1 l2 xor1 r1 d3 cont)

private theorem bin_commit_clause {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : Val i64} {fl_lit1 l1 l2 : Val i32}
    {xor1 : Bool} {defr_b : Val Ty.bool} {R : Mem 64 → Prop}
    (hMarkArr : Γ.Has "kissat_mark_added_literal" markAddedLiteralCommitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) (hcState : CommitState F0 F_cur h0 vs0 h vs)
    (hm : CommitMem hp h h vs vs R m) (hl1 : l1.toNat < 2 * h.cur_vars.toNat)
    (hl2 : l2.toNat < 2 * h.cur_vars.toNat)
    (hfl1_lt : (fl_lit1 >>> 1#32).toNat < h.cur_vars.toNat)
    (hm1_lt : (if xor1 then (fl_lit1 ^^^ 1#32).toNat else fl_lit1.toNat) / 2 < h.cur_vars.toNat)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [l1.toNat, l2.toNat]))
    (cont : Val Ty.bool → Val i64 → Expr Val Cont rs)
    (hcont : ∀ (defr' : Val Ty.bool) (res' : Val i64) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64), CommitState F0 F_cur h0 vs0 h' vs' →
      h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len → h'.res_sz = h.res_sz →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      CommitMem hp h' h' vs' vs' R m' → wp Γ Q X (cont defr' res') m') :
    wp Γ Q X (binCommitExpr hp h.flags fl_lit1 l1 l2 xor1 defr_b cont) m := by
  unfold binCommitExpr
  have hPushArr := pushWatchArr_of_spec factorCommitArrs hPush; clear hPush
  have hmr := hdr_rel_ptrs hcState.rel
  dsimp only [CommitMem] at hm
  sym => fsteps_nogrp; ftactic =>
    refine bin_push_step1 hPushArr hcState (by dsimp only [CommitMem]; framecalc using hm)
      hl1 hl2 rfl hent
      (fun r1 d3 => binPushMidExpr hp h.flags fl_lit1
        ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) l2 xor1 r1 d3 cont) ?_
    intro r1 d3 h1 vs1 m1 hc1 hcv1 hal1 hrsz1 har1 hsb1 hfl1 hm1; clear hm
    unfold binPushMidExpr
    refine wp_join_bpkg (F0 := F0) (F_cur := F_cur) (h0 := h0) (vs0 := vs0) (hp := hp)
      (cv := h.cur_vars) (al := h.arena_len) (rsz := h.res_sz) (fl := h.flags)
      (ar := vs.arena) (sb := vs.scratch_buf) (R := R) ?_ ?_
    · intro d4 r2 h2 vs2 m2 hfl2 pkg
      exact bin_push_tail hMarkArr pkg.st pkg.hcv pkg.hal pkg.hrsz pkg.har pkg.hsb hfl2 pkg.mem
        hfl1_lt hl2 hm1_lt cont
        fun res' h3 vs3 m3 p3 => hcont d4 res' h3 vs3 m3 p3.st p3.hcv p3.hal p3.hrsz p3.har
          p3.hsb p3.mem
    · intro J9 hJ9
      sym =>
        fsteps_nogrp
        · ftactic =>
            sym => fsteps_nogrp; ftactic =>
                refine bin_push_step1 hPushArr hc1 hm1 (by rw [hcv1]; exact hl2)
                  (by rw [hcv1]; exact hl1) rfl (Clause.entails_swap2 hent)
                  (fun r2 d4 => .jump (ts := [Ty.bool, Ty.bool]) J9
                    (Arg.var d4, Arg.var r2, ())) ?_
                intro r2 d4 h2 vs2 m2 hc2 hcv2 hal2 hrsz2 har2 hsb2 hfl2 hm2
                exact hJ9 d4 r2 h2 vs2 m2 (hfl2.trans hfl1)
                  ⟨hc2, hcv2.trans hcv1, hal2.trans hal1, hrsz2.trans hrsz1,
                    har2.trans har1, hsb2.trans hsb1, hm2⟩
        · ftactic =>
            exact hJ9 d3 false h1 vs1 m1 hfl1
              ⟨hc1, hcv1, hal1, hrsz1, har1, hsb1, hm1⟩

@[expose] public noncomputable def phase2aTupExpr {rs : List Ty}
    (hp : Val i64) (h1 : FullHdr) (bk1 fvLit0 : Val i32) (defr0 : Val Ty.bool)
    (cont : Tup Val [i32, Ty.bool, Ty.bool] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i32, Ty.bool, Ty.bool]])
    (fun _J5 => .cons cont .nil) (fun J5 =>
      .group (sig := [[i32, Ty.bool]])
        (fun Js => .cons (fun st => cwB (.cmp .ult i32) (.var st.1) (.var bk1) fun c =>
          .jnz (.var c)
            (cwB (.sub i32) (.var bk1) (.imm 1#32) fun bk =>
             cwB (.sub i32) (.var bk) (.var st.1) fun off =>
             cwZIdx32 h1.scratch_buf off fun f_lit => .group (sig := [[Ty.bool]])
               (fun _J7 => .cons (fun defr1 =>
                 binCommitExpr hp h1.flags fvLit0 fvLit0 f_lit false defr1.1 (fun d res =>
                   checkFailRetExpr res hp (.jump J5.1 (.var st.1, .var d, .imm false, ()))
                     (cwB (.add i32) (.var st.1) (.imm 1#32) fun idx' =>
                      .jump Js.1 (.var idx', .var d, ())))) .nil)
               (fun J7 => binPrecheckExpr hp h1.watch_vec fvLit0 f_lit st.2.1
                 (fun d => .jump J7.1 (.var d, ()))))
            (.jump J5.1 (.var st.1, .var st.2.1, .imm true, ()))) .nil)
        (fun Js => .jump Js.1 (.imm 0#32, .var defr0, ())))

public theorem phase2a_tup {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0_cnf : Std.Internal.Sat.CNF Nat} {F0_cur F1_cur : List (List Nat)}
    {h0 h1 h_p : FullHdr} {vs0 vs1 : ArrVals} {hp : Val i64}
    {bk1 fvLit0 : Val i32} {defr0 : Val Ty.bool} {bk bump : Nat} {R : Mem 64 → Prop}
    (hMark : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hm0 : FactorBvaMatrixInv F0_cur h0 vs0 (bk + 1) bump)
    (hbk1 : bk1.toNat = bk + 1) (hfv_lit : fvLit0.toNat = 2 * h0.cur_vars.toNat)
    (hcv1 : h1.cur_vars.toNat = h0.cur_vars.toNat + 1) (hsb1 : vs1.scratch_buf = vs0.scratch_buf)
    (hc1 : CommitState F0_cnf F1_cur h0 vs0 h1 vs1) (hm1 : CommitMem hp h1 h1 vs1 vs1 R m)
    (hent : ∀ t ≤ bk, (Ref.cnfOfClauses F1_cur).EntailsClause
      (Ref.cnfClause [2 * h0.cur_vars.toNat, (vs0.scratch_buf[t]?.getD 0#32).toNat]))
    (hp_wv : h_p.watch_vec = h1.watch_vec) (hp_fl : h_p.flags = h1.flags)
    (hp_sb : h_p.scratch_buf = h1.scratch_buf)
    (cont : Tup Val [i32, Ty.bool, Ty.bool] → Expr Val Cont rs)
    (hcont : ∀ (idx' : Val i32) (defr' ok' : Val Ty.bool) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64), CommitState F0_cnf F1_cur h0 vs0 h' vs' → h'.cur_vars = h1.cur_vars →
      h'.arena_len = h1.arena_len → h'.res_sz = h1.res_sz → vs'.arena = vs1.arena →
      vs'.scratch_buf = vs0.scratch_buf → CommitMem hp h' h' vs' vs' R m' →
      wp Γ Q X (cont (idx', defr', ok', ())) m') :
    wp Γ Q X (phase2aTupExpr hp h_p bk1 fvLit0 defr0 cont) m := by
  unfold phase2aTupExpr
  have hMarkArr := markAddedLiteralCommit_of_spec hMark; clear hMark
  have h1r := hdr_rel_ptrs hc1.rel
  have hbk_lt : bk < factorStepsCap h0.scratch_cap.toNat := hm0.2.2.1
  have hsc4 : 4 * factorStepsCap h0.scratch_cap.toNat ≤ h0.scratch_cap.toNat :=
    Nat.le_trans hm0.2.2.2.1 hm0.2.2.2.2.1
  refine wp_while_break_state
    (fun st : BitVec 32 × Bool × Bool × FullHdr × ArrVals => (st.1, st.2.1, st.2.2.1, ()))
    (fun (_, _, _, h', vs') m' => CommitPkg F0_cnf F1_cur h0 vs0 hp h1.cur_vars h1.arena_len
      h1.res_sz vs1.arena vs0.scratch_buf R h' vs' m')
    (fun st : BitVec 32 × Bool × FullHdr × ArrVals => (st.1, st.2.1, ()))
    (fun st => (bk + 1) - st.1.toNat) (fun (idx, _, h', vs') m' => idx.toNat ≤ bk + 1 ∧
      CommitPkg F0_cnf F1_cur h0 vs0 hp h1.cur_vars h1.arena_len h1.res_sz vs1.arena
        vs0.scratch_buf R h' vs' m') ?_ ?_ ?_
  · intro _ ⟨idx', d', ok', h', vs'⟩ m' ⟨hc', hcv', hal', hrsz', har', hsb', hm'⟩
    rw [Blocks.get_here]; dsimp only
    exact hcont idx' d' ok' h' vs' m' hc' hcv' hal' hrsz' har' hsb' hm'
  · intro B L ⟨idx, defr, h', vs'⟩ m' hB hL ⟨hidx_le, hc', hcv', hal', hrsz', har', hsb', hm'⟩
    rw [Blocks.get_here]; dsimp only; have h'r := hdr_rel_ptrs hc'.rel
    have hsb_len : vs'.scratch_buf.length = h0.scratch_cap.toNat := by
      have hl : vs'.scratch_buf.length = h'.scratch_cap.toNat := hc'.lens .scratch_buf (by decide)
      rw [hl, commitHdrRel_scratch_cap hc'.rel]
    have hsb_ptr : h_p.scratch_buf = h'.scratch_buf :=
      hp_sb.trans (h1r.2.2.2.2.2.2.2.2.trans h'r.2.2.2.2.2.2.2.2.symm)
    have hwv_ptr : h_p.watch_vec = h'.watch_vec := hp_wv.trans (h1r.2.1.trans h'r.2.1.symm)
    have hfl_ptr : h_p.flags = h'.flags :=
      hp_fl.trans (h1r.2.2.2.2.2.2.1.trans h'r.2.2.2.2.2.2.1.symm)
    rw [hsb_ptr]
    refine wp_ult32_jnz idx bk1 _ _ (fun hult => ?_)
      (fun _ => hB (idx, defr, true, h', vs') m' ⟨hc', hcv', hal', hrsz', har', hsb', hm'⟩)
    have hlt_nat : idx.toNat < bk + 1 := by omega
    refine phase2a_load_flit _ hm' (by omega) hbk1 hlt_nat ?_
    have hf_lt0 : (vs'.scratch_buf[bk - idx.toNat]?.getD 0#32).toNat <
        2 * h0.cur_vars.toNat := by
      rw [hsb']; exact (hm0.2.2.2.2.2 (bk - idx.toNat) (by omega)).1
    have hf_lt : (vs'.scratch_buf[bk - idx.toNat]?.getD 0#32).toNat <
        2 * h'.cur_vars.toNat := by rw [hcv', hcv1]; omega
    have hfv_lt : fvLit0.toNat < 2 * h'.cur_vars.toNat := by rw [hcv', hcv1]; omega
    have hfv1_lt' : (fvLit0 >>> 1#32).toNat < h'.cur_vars.toNat := by
      rw [bv32_var_toNat, hcv', hcv1]; omega
    refine wp_join_state1 (t := Ty.bool) (fun x => x) (fun _ m2 => m2 = m') ?_ ?_
    · intro _ defr1 m2 hm2; subst m2; rw [Blocks.get_here]; dsimp only
      have hent_cl := hent (bk - idx.toNat) (by omega); rw [← hsb', ← hfv_lit] at hent_cl
      rw [hfl_ptr]
      refine bin_commit_clause hMarkArr hPush hc' hm' hfv_lt hf_lt hfv1_lt'
        (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) hent_cl _
        fun d res h2 vs2 m2 hc2 hcv2 hal2 hrsz2 har2 hsb2 hm2 => ?_
      have hcv2' := hcv2.trans hcv'; have hal2' := hal2.trans hal'
      have hrsz2' := hrsz2.trans hrsz'; have har2' := har2.trans har'
      have hsb2' := hsb2.trans hsb'
      clear hc' hcv' hal' hrsz' har' hsb' hm'
      refine check_fail_ret_step hm2 (hB (idx, d, false, h2, vs2) m2
        ⟨hc2, hcv2', hal2', hrsz2', har2', hsb2', hm2⟩) ?_
      have hinc : (idx + 1#32).toNat = idx.toNat + 1 := by
        rw [BitVec.toNat_add]; change (idx.toNat + 1) % 2 ^ 32 = idx.toNat + 1
        rw [Nat.mod_eq_of_lt (by have := bk1.isLt; omega)]
      exact wp_add32_jump idx 1#32 L (fun idx' => (Arg.var idx', Arg.var d, ()))
        (hL (idx + 1#32, d, h2, vs2) m2 (by dsimp only; rw [hinc]; omega)
          ⟨by rw [hinc]; omega, hc2, hcv2', hal2', hrsz2', har2', hsb2', hm2⟩)
    · intro J7 hJ7
      have hwv_len : vs'.watch_vec.length = 4 * h'.max_vars.toNat :=
        hc'.lens .watch_vec (by decide)
      have hcv_le := hc'.bounds.toDenseHdrBounds.cur_vars_le; rw [hwv_ptr]
      have hm_as := arrSet_carve_sep (by decide : [.watch_vec] ⊆ factorCommitArrs) (by decide)
        (by decide) (commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm')
      simp only [ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp, arrset_simp] at hm_as
      exact bin_watch_precheck (h := h') (wv := vs'.watch_vec)
        (fun b => .jump (ts := [Ty.bool]) J7 (Arg.var b, ())) hm_as
        (by omega) (by omega) (fun defr1 => hJ7 defr1 m' rfl)
  · intro B L hB hL
    exact hL (0#32, defr0, h1, vs1) m ⟨Nat.zero_le _, hc1, rfl, rfl, rfl, rfl, hsb1, hm1⟩

@[expose] public noncomputable def largeRollbackExpr {rs : List Ty}
    (hp tl_p ar_p : Val i64) (j new_len : Val i32) (ncr gd : Val i64) (defr' : Val Ty.bool)
    (j12 : Cont [Ty.bool, Ty.bool, i64, i32]) : Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun J15 => .cons (fun k =>
    cwB (.cmp .ult i32) (.var k.1) (.var j) fun clt => .jnz (.var clt)
      (cwZIdx32 tl_p k.1 fun lit => cwU (.trunc 64 32) (.var ncr) fun cr32 =>
       .call (as := [i64, i32, i32]) (bs := []) "kissat_factor_unwatch_large"
         (.var hp, .var lit, .var cr32, ()) fun _ =>
       cwB (.add i32) (.var k.1) (.imm 1#32) fun k1 => .jump J15.1 (.var k1, ()))
      (cwIdx32Ptr ar_p ncr fun p1 => cwIdx32 ar_p ncr fun w =>
       cwB (.or i32) (.var w) (.imm 0x80000#32) fun wg => .store (.var wg) (.var p1)
         (cwB (.add i64) (.var gd) (.imm 3#64) fun g3 =>
          cwU (.zext 32 64) (.var new_len) fun zl => cwB (.add i64) (.var g3) (.var zl) fun gd1 =>
          cwSetFld hp 0x2f8#64 (.imm (t := i64) 1#64)
            (.jump j12 (.var defr', .imm false, .var gd1, .var j, ()))))) .nil)
    fun J15 => .jump J15.1 (.imm 0#32, ())

private theorem large_rollback {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {hp cv rsz ncr gd : Val i64} {j new_len : Val i32} {defr' : Val Ty.bool}
    {R : Mem 64 → Prop} (j12 : Cont [Ty.bool, Ty.bool, i64, i32])
    (hUwArr : Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec factorCommitArrs))
    (hc : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (hcv : h.cur_vars = cv) (hrsz : h.res_sz = rsz)
    (hpfx : ∀ i, i < h0.arena_len.toNat → vs.arena[i]? = vs0.arena[i]?)
    (hsb : vs.scratch_buf = vs0.scratch_buf) (hncr_al : h0.arena_len.toNat ≤ ncr.toNat)
    (hncr_lt : ncr.toNat < h.arena_len.toNat) (hj_le : j.toNat ≤ new_len.toNat)
    (hncr_ref : ncr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hnl_len : new_len.toNat ≤ vs.tmp_lits.length)
    (htl_lt : ∀ k < j.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * cv.toNat)
    (hJ12 : ∀ (gd' : Val i64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      Commit2bPkg F0 F_cur h0 vs0 hp cv rsz R h' vs' m' → j12 (defr', false, gd', j, ()) m') :
    wp Γ Q X (largeRollbackExpr hp h.tmp_lits h.arena j new_len ncr gd defr' j12) m := by
  unfold largeRollbackExpr
  have hr0 := hdr_rel_ptrs hc.rel
  refine wp_while_state (fun st : BitVec 32 × FullHdr × ArrVals => (st.1, ()))
    (fun st => j.toNat - st.1.toNat) (fun (k, h', vs') m' => k.toNat ≤ j.toNat ∧
      CommitState F0 F_cur h0 vs0 h' vs' ∧ h'.cur_vars = cv ∧ h'.arena_len = h.arena_len ∧
      h'.res_sz = rsz ∧ vs'.arena = vs.arena ∧ vs'.tmp_lits = vs.tmp_lits ∧
      vs'.scratch_buf = vs0.scratch_buf ∧ CommitMem hp h' h' vs' vs' R m')
    (fun J15 hJ15 => hJ15 (0#32, h, vs) m
      ⟨Nat.zero_le _, hc, hcv, rfl, hrsz, rfl, rfl, hsb, hm⟩) ?_
  intro L ⟨k, h', vs'⟩ m' ⟨hk_le, hc', hcv', hal', hrsz', har', htl', hsb', hm'⟩ hL
  rw [Blocks.get_here]; dsimp only
  have h'r := hdr_rel_ptrs hc'.rel
  have har_len' : vs'.arena.length = h'.arena_cap.toNat := hc'.lens .arena (by decide)
  have hal_cap' := hc'.bounds.toDenseHdrBounds.arena_len_le
  have hcap_lt' := hc'.bounds.arena_cap_lt
  have hdb : 2 * Ref.dimacsBound ≤ 2 ^ 31 := by decide
  have hal_eq' : h'.arena_len.toNat = h.arena_len.toNat := congrArg BitVec.toNat hal'
  have htl_len' : vs'.tmp_lits.length = vs.tmp_lits.length := congrArg List.length htl'
  have hncr_u32 : ncr.toNat < 2 ^ 31 := by omega
  have har_p : h.arena = h'.arena := hr0.2.2.1.trans h'r.2.2.1.symm
  have htl_p : h.tmp_lits = h'.tmp_lits := hr0.2.2.2.2.1.trans h'r.2.2.2.2.1.symm
  refine wp_ult32_jnz k j _ _ (fun hlt => ?_) (fun hlt => ?_)
  · have hkl : k.toNat < vs'.tmp_lits.length := by omega
    have hlit_lt : vs'.tmp_lits[k.toNat].toNat < 2 * h'.cur_vars.toNat := by
      have h1 := htl_lt k.toNat hlt; rw [← htl', List.getElem?_eq_getElem hkl,
        Option.getD_some] at h1; rw [hcv']; exact h1
    have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
      rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 32 = k.toNat + 1
      have := j.isLt; omega
    rw [htl_p]; dsimp only [CommitMem] at hm'; sym => fsteps_nogrp; ftactic =>
      refine FC.Head.head_wp_call
        (vs := (hp, vs'.tmp_lits[k.toNat], BitVec.setWidth 32 ncr, ())) rfl
        (hUwArr _ _ _ _ ?_)
      refine ⟨h', vs', R, by decide, by decide, watchHdrBounds_of_factor hc'.bounds,
        hc'.lens, hc'.wit.watches.layout, commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm', ?_⟩
      intro wvec' wstk' wu' m2 _ _ hlens2 hlay2 _ _ hfw2 hm2
      have hc2 := commitState_unwatch hc' hlens2 (hfw2 F_cur h'.arena_len.toNat vs'.arena)
      sym => fsteps_nogrp; ftactic =>
        exact hL (k + 1#32, _, _) m2 (by dsimp only; rw [hk1]; omega)
          ⟨by rw [hk1]; omega, hc2, hcv', hal', hrsz', har', htl', hsb', commitMem_of_arrSet hm2⟩
  · have har_bd : ncr.toNat < vs'.arena.length := by omega
    have hcr_ref' : ncr.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat := by
      rw [hal', har']; exact hncr_ref
    have hcr_eq : vs'.arena[ncr.toNat] ||| 0x80000#32 =
        arenaHdr vs'.arena ncr.toNat ||| 524288#32 := by
      unfold arenaHdr; rw [List.getElem?_eq_getElem har_bd, Option.getD_some]
    rw [har_p]; dsimp only [CommitMem] at hm'; sym => fsteps_nogrp; ftactic =>
      have hc2 := (commitState_mark_garb hc' hcr_ref' h'.arena_garbage).1
      have hpfx2 : ∀ i, i < h0.arena_len.toNat →
          (vs'.arena.set ncr.toNat (arenaHdr vs'.arena ncr.toNat ||| 524288#32))[i]? =
          vs0.arena[i]? := by
        refine arena_prefix_eq_set_ge ?_ hncr_al
        intro i hi; rw [har']; exact hpfx i hi
      refine hJ12 _ _ _ _ ⟨commitState_set_oom hc2 1#64, hcv', hrsz', hpfx2, hsb', ?_⟩
      refine commitMem_set_hdr rfl ?_
      dsimp only [CommitMem, ArrVals.set]; rw [← hcr_eq]; framecalc

@[expose] public noncomputable def largePushLoopExpr {rs : List Ty}
    (hp tl_p ar_p fl_p : Val i64) (ncr gd id : Val i64) (new_len : Val i32)
    (d1 ok_in : Val Ty.bool) (j8 : Cont [Ty.bool, Ty.bool, i64, i64]) : Expr Val Cont rs :=
  .group (sig := [[Ty.bool, Ty.bool, i64, i32]]) (fun _J12 => .cons (fun r =>
    .group (sig := [[i64]]) (fun _J13 => .cons (fun nid =>
      .jump j8 (.var r.1, .var r.2.1, .var r.2.2.1, .var nid.1, ())) .nil)
      fun J13 => .jnz (.var r.2.1) (cwB (.add i64) (.var id) (.imm 1#64) fun id1 =>
        .jump J13.1 (.var id1, ())) (.jump J13.1 (.var id, ()))) .nil)
    (fun J12 => .group (sig := [[Ty.bool, i32]]) (fun J13 => .cons (fun st =>
      cwB (.cmp .ult i32) (.var st.2.1) (.var new_len) fun clt => .jnz (.var clt)
        (cwFld hp 0x38#64 fun wl0 => cwZIdx32 tl_p st.2.1 fun lit =>
         cwU (.trunc 64 32) (.var ncr) fun cr32 =>
         .call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
           (.var hp, .var lit, .var cr32, .imm 0#32, .imm 1#32, ()) fun r =>
         .group (sig := [[Ty.bool]]) (fun _J14 => .cons (fun d => .jnz (.var r.1)
           (cwZIdx32 tl_p st.2.1 fun la => cwB (.lshr i32) (.var la) (.imm 1#32) fun v155 =>
            cwZIdx32Ptr fl_p v155 fun fp1 => cwZIdx32 fl_p v155 fun f0 =>
            cwB (.or i32) (.var f0) (.imm 0x10#32) fun f1 => .store (.var f1) (.var fp1)
            (cwZIdx32 tl_p st.2.1 fun lb =>
             .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
               (.var hp, .var lb, ()) fun _ =>
             cwB (.add i32) (.var st.2.1) (.imm 1#32) fun j1 =>
             .jump J13.1 (.var d.1, .var j1, ())))
           (largeRollbackExpr hp tl_p ar_p st.2.1 new_len ncr gd d.1 J12.1)) .nil)
           (fun J14 => cwFld hp 0x38#64 fun wl1 => cwB (.cmp .ult i64) (.var wl1) (.var wl0)
             fun cu => .jnz (.var cu) (.jump J14.1 (.imm true, ()))
               (.jump J14.1 (.var st.1, ()))))
        (.jump J12.1 (.var st.1, .var ok_in, .var gd, .var st.2.1, ()))) .nil)
      fun J13 => .jump J13.1 (.var d1, .imm 0#32, ()))

private theorem large_push_flag_finish {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : Val i64} {R : Mem 64 → Prop}
    {P : Mem 64 → Prop} {m' : Mem 64} {fl' : List (BitVec 32)}
    (hc : CommitState F0 F_cur h0 vs0 h vs)
    (hlen : fl'.length = vs.flags.length)
    (hm' : CommitMem hp h h vs (vs.set .flags fl') R m')
    (hk : ∀ vs', CommitState F0 F_cur h0 vs0 h vs' → vs'.arena = vs.arena →
      vs'.tmp_lits = vs.tmp_lits → vs'.scratch_buf = vs.scratch_buf →
      CommitMem hp h h vs' vs' R m' → P m') : P m' :=
  hk (vs.set .flags fl') (commitState_set_flags hc hlen) rfl rfl rfl
    (commitMem_of_arrSet (commitMem_to_arrSet (vs_rest := vs) (vs := vs.set .flags fl') rfl
      (fun a _ ha => ArrVals.get_set_ne_get vs (fun heq : a = .flags => ha (by subst heq; decide))
        fl') hm'))

private theorem large_push_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {hp cv rsz ncr gd id : Val i64} {new_len : Val i32} {d1 ok_in : Val Ty.bool}
    {R : Mem 64 → Prop} (j8 : Cont [Ty.bool, Ty.bool, i64, i64])
    (hMarkArr : Γ.Has "kissat_mark_added_literal" markAddedLiteralCommitSpec)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchArrSpec factorCommitArrs))
    (hUwArr : Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec factorCommitArrs))
    (hc : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (hcv : h.cur_vars = cv) (hrsz : h.res_sz = rsz)
    (hpfx : ∀ i, i < h0.arena_len.toNat → vs.arena[i]? = vs0.arena[i]?)
    (hsb : vs.scratch_buf = vs0.scratch_buf) (hncr_al : h0.arena_len.toNat ≤ ncr.toNat)
    (hncr_lt : ncr.toNat < h.arena_len.toNat)
    (hncr_ref : ncr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hnl_len : new_len.toNat ≤ vs.tmp_lits.length)
    (htl_lt : ∀ k < new_len.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * cv.toNat)
    (hJ8 : ∀ (defr' ok' : Val Ty.bool) (gd' id' : Val i64) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64), Commit2bPkg F0 F_cur h0 vs0 hp cv rsz R h' vs' m' →
      j8 (defr', ok', gd', id', ()) m') :
    wp Γ Q X (largePushLoopExpr hp h.tmp_lits h.arena h.flags ncr gd id new_len d1 ok_in j8) m := by
  unfold largePushLoopExpr
  have hr0 := hdr_rel_ptrs hc.rel
  refine wp_join_state (ts := [Ty.bool, Ty.bool, i64, i32])
    (fun st : Bool × Bool × BitVec 64 × BitVec 32 × FullHdr × ArrVals =>
      (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
    (fun (_, _, _, _, h', vs') m' => Commit2bPkg F0 F_cur h0 vs0 hp cv rsz R h' vs' m') ?_ ?_
  · intro _ ⟨defr', ok', gd', _, h', vs'⟩ m' pkg; rw [Blocks.get_here]; dsimp only
    refine wp_join_state1 (t := i64) (fun x => x) (fun _ m2 => m2 = m') ?_ ?_
    · intro _ nid m2 hm2; subst m2; rw [Blocks.get_here]; dsimp only
      exact hJ8 defr' ok' gd' nid h' vs' m' pkg
    · intro J13 hJ13; sym => fsteps_nogrp <;> ftactic => rfl
  · intro J12 hJ12
    refine wp_while_state (fun st : Bool × BitVec 32 × FullHdr × ArrVals => (st.1, st.2.1, ()))
      (fun st => new_len.toNat - st.2.1.toNat)
      (fun (d', j, h', vs') m' => j.toNat ≤ new_len.toNat ∧ h'.arena_len = h.arena_len ∧
        ncr.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
        vs'.tmp_lits = vs.tmp_lits ∧ Commit2bPkg F0 F_cur h0 vs0 hp cv rsz R h' vs' m')
      (fun J13 hJ13 => hJ13 (d1, 0#32, h, vs) m
        ⟨Nat.zero_le _, rfl, hncr_ref, rfl, hc, hcv, hrsz, hpfx, hsb, hm⟩) ?_
    intro L ⟨d', j, h', vs'⟩ m' ⟨hj_le, hal', hcr_ref', htl', hc', hcv', hrsz', hpfx', hsb', hm'⟩
      hL
    rw [Blocks.get_here]; dsimp only
    have h'r := hdr_rel_ptrs hc'.rel
    by_cases hj : j.toNat < new_len.toNat
    · have htl_len1 : vs'.tmp_lits.length = vs.tmp_lits.length := congrArg List.length htl'
      have hj_tl : j.toNat < vs'.tmp_lits.length := by omega
      have hlit_lt : (vs'.tmp_lits[j.toNat]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat := by
        rw [htl', hcv']; exact htl_lt j.toNat hj
      have hlit_lt' : vs'.tmp_lits[j.toNat].toNat < 2 * h'.cur_vars.toNat := by
        rwa [List.getElem?_eq_getElem hj_tl, Option.getD_some] at hlit_lt
      have hcap_lt' := hc'.bounds.arena_cap_lt
      have hal_cap' := hc'.bounds.toDenseHdrBounds.arena_len_le
      have hal_eq' : h'.arena_len.toNat = h.arena_len.toNat := congrArg BitVec.toNat hal'
      have hdb : 2 * Ref.dimacsBound ≤ 2 ^ 31 := by decide
      have hcr_u32 : ncr.toNat < 2 ^ 31 := by omega
      have hcr_toNat : (BitVec.setWidth 32 ncr).toNat = ncr.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have hcr_ne : BitVec.setWidth 32 ncr ≠ 0xffffffff#32 := by
        intro hq; have := congrArg BitVec.toNat hq
        rw [hcr_toNat] at this; change ncr.toNat = 4294967295 at this; omega
      have hcr_hi : (BitVec.setWidth 32 ncr &&& 0x80000000#32) = 0#32 :=
        bv32_msb_zero (by rw [hcr_toNat]; exact hcr_u32)
      have htl_p : h.tmp_lits = h'.tmp_lits := hr0.2.2.2.2.1.trans h'r.2.2.2.2.1.symm
      rw [htl_p]; sym => fsteps_nogrp; ftactic =>
        refine FC.Head.head_wp_call
          (vs := (hp, vs'.tmp_lits[j.toNat], BitVec.setWidth 32 ncr, 0#32, 1#32, ()))
          rfl (hPush _ _ _ _ ?_)
        refine ⟨h', vs', R, by decide, by decide, watchHdrBounds_of_factor hc'.bounds,
          hc'.lens, hc'.wit.watches.layout, fun _ => hcr_ne, fun h2 => absurd h2 (by decide),
          commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm', ?_⟩
        intro r wvec wstk wsort wlen wu m1 h1 vs1 hwb1 hlens1 hlay1 hoth hok hfail hm1; clear hm'
        have hc1 : CommitState F0 F_cur h0 vs0 h1 vs1 := by
          cases r with
          | false => exact commitState_push_fail hc' hwb1 hlens1 hlay1 hoth (hfail rfl).1
          | true =>
            rcases hok rfl with ⟨_, _, hws, hpk, hnew, _⟩
            exact commitState_push_occ hc' hwb1 hlens1 hlay1 hlit_lt' hoth hws hpk hnew
              hcr_hi (by rw [hcr_toNat]; exact hcr_u32) (by rw [hcr_toNat]; exact hcr_ref')
        have hm1' := commitMem_of_arrSet hm1; have h1r := hdr_rel_ptrs hc1.rel
        have htl1 : vs1.tmp_lits = vs'.tmp_lits := rfl
        have har1 : vs1.arena = vs'.arena := rfl
        have hsb1 : vs1.scratch_buf = vs'.scratch_buf := rfl
        have hcv1' : h1.cur_vars = h'.cur_vars := rfl
        have hal1 : h1.arena_len = h'.arena_len := rfl
        have hrsz1' : h1.res_sz = h'.res_sz := rfl
        have hpfx1 : ∀ i, i < h0.arena_len.toNat → vs1.arena[i]? = vs0.arena[i]? := by
          intro i hi; rw [har1]; exact hpfx' i hi
        clear hwb1 hlens1 hlay1 hoth hok hfail hm1
        refine wp_join_state1 (t := Ty.bool) (fun x => x) (fun _ m2 => m2 = m1) ?_ ?_
        · intro _ d_new m2 hm2; subst m2; rw [Blocks.get_here]; dsimp only
          cases r with
          | false =>
            have har_p1 : h.arena = h1.arena := hr0.2.2.1.trans h1r.2.2.1.symm
            have htl_p1 : h'.tmp_lits = h1.tmp_lits := h'r.2.2.2.2.1.trans h1r.2.2.2.2.1.symm
            rw [har_p1, htl_p1]; sym => fsteps_nogrp; ftactic =>
              refine large_rollback J12 hUwArr hc1 hm1' (hcv1'.trans hcv') (hrsz1'.trans hrsz')
                hpfx1 (hsb1.trans hsb') hncr_al (by rw [hal1, hal_eq']; exact hncr_lt)
                (Nat.le_of_lt hj) (by rw [hal1, har1]; exact hcr_ref')
                (by rw [htl1, htl']; exact hnl_len)
                (fun k hk => by rw [htl1, htl']; exact htl_lt k (by omega))
                (fun gd' h2 vs2 m2 pkg2 => hJ12 (d_new, false, gd', j, h2, vs2) m2 pkg2)
          | true =>
            have hfl_len : vs1.flags.length = h1.max_vars.toNat := hc1.lens .flags (by decide)
            have hcv_le1 := hc1.bounds.toDenseHdrBounds.cur_vars_le
            have hcv1_nat : h1.cur_vars.toNat = cv.toNat := by rw [hcv1', hcv']
            have htlj := htl_lt j.toNat hj
            have hv_lt : (vs1.tmp_lits[j.toNat]?.getD 0#32 >>> 1#32).toNat < vs1.flags.length := by
              rw [htl1, htl', bv32_var_toNat, hfl_len]; omega
            have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
              rw [BitVec.toNat_add]; change (j.toNat + 1) % 2 ^ 32 = j.toNat + 1
              have := new_len.isLt; omega
            have hj_tl1 : j.toNat < vs1.tmp_lits.length := by rw [htl1]; exact hj_tl
            have htl_p1 : h'.tmp_lits = h1.tmp_lits := h'r.2.2.2.2.1.trans h1r.2.2.2.2.1.symm
            have hfl_p1 : h.flags = h1.flags := hr0.2.2.2.2.2.2.1.trans h1r.2.2.2.2.2.2.1.symm
            dsimp only [CommitMem] at hm1'; rw [htl_p1, hfl_p1]
            sym => fsteps_nogrp; ftactic =>
              refine large_push_flag_finish (hp := hp) (R := R) hc1 (by assumption)
                (by dsimp only [CommitMem, ArrVals.set]; framecalc)
                fun vs2 hc2 har2 htl2 hsb2 hm2 => ?_
              have hj_tl2 : j.toNat < vs2.tmp_lits.length := by rw [htl2]; exact hj_tl1
              have hlit2_lt : vs1.tmp_lits[j.toNat].toNat / 2 < h1.cur_vars.toNat := by
                have hget : vs1.tmp_lits[j.toNat]? = vs'.tmp_lits[j.toNat]? :=
                  congrArg (·[j.toNat]?) htl1
                rw [List.getElem?_eq_getElem hj_tl1, List.getElem?_eq_getElem hj_tl] at hget
                injection hget with hget
                rw [List.getElem?_eq_getElem hj_tl, Option.getD_some] at hlit_lt
                rw [hget, hcv1']; omega
              sym => fsteps_nogrp; ftactic =>
                refine mark_added_commit_step hMarkArr hc2 hm2 hlit2_lt
                  fun vs3 m3 hc3 har3 htl3 hsb3 hm3 => ?_
                sym => fsteps_nogrp; ftactic =>
                  exact hL (d_new, j + 1#32, h1, vs3) m3 (by dsimp only; rw [hj1]; omega)
                    ⟨by rw [hj1]; omega, hal1.trans hal',
                      by rw [har3, har2, hal1, har1]; exact hcr_ref',
                      htl3.trans (htl2.trans (htl1.trans htl')), hc3, hcv1'.trans hcv',
                      hrsz1'.trans hrsz',
                      by intro i hi; rw [har3, har2]; exact hpfx1 i hi,
                      hsb3.trans (hsb2.trans (hsb1.trans hsb')), hm3⟩
        · intro J14 hJ14; sym => fsteps_nogrp <;> ftactic => rfl
    · sym => fsteps_nogrp; ftactic =>
        exact hJ12 (d', ok_in, gd, j, h', vs') m' ⟨hc', hcv', hrsz', hpfx', hsb', hm'⟩

@[expose] public noncomputable def phase2bTupExpr {rs : List Ty}
    (hp : Val i64) (h : FullHdr) (mn qoff bk2 fvLit0 : Val i32) (defr0 ok0 : Val Ty.bool)
    (cont : Tup Val [i32, Ty.bool, Ty.bool, i64, i64] → Expr Val Cont rs) :
    Expr Val Cont rs :=
  .group (sig := [[i32, Ty.bool, Ty.bool, i64, i64]])
    (fun _J6 => .cons cont .nil)
    fun J6 => .group (sig := [[i32, Ty.bool, Ty.bool, i64, i64]]) (fun J7 => .cons (fun b =>
      let idx := b.1; let defr := b.2.1; let ok := b.2.2.1; let gd := b.2.2.2.1
      let id := b.2.2.2.2.1
      cwB (.cmp .ult i32) (.var idx) (.var bk2) fun clt => .jnz (.var clt) (.jnz (.var ok)
        (cwB (.add i32) (.var qoff) (.var idx) fun qi => cwZIdx32 h.scratch_buf qi fun x =>
         .group (sig := [[Ty.bool, Ty.bool, i64, i64]]) (fun _J8 => .cons (fun r =>
           cwB (.add i32) (.var idx) (.imm 1#32) fun idx1 =>
           .jump J7.1 (.var idx1, .var r.1, .var r.2.1, .var r.2.2.1, .var r.2.2.2.1, ())) .nil)
           fun J8 => cwB (.and i32) (.var x) (.imm 0x80000000#32) fun msk =>
             cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun is_bin => .jnz (.var is_bin)
               (cwB (.and i32) (.var x) (.imm 0x7fffffff#32) fun lit2 =>
                cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun fv1 =>
                .group (sig := [[Ty.bool]]) (fun _J9 => .cons (fun d1 =>
                  binCommitExpr hp h.flags fvLit0 fv1 lit2 true d1.1 fun d2 res =>
                  checkFailRetExpr res hp
                    (.jump J6.1 (.var idx, .var d2, .imm false, .var gd, .var id, ()))
                    (.jump J8.1 (.var d2, .var ok, .var gd, .var id, ()))) .nil)
                  fun J9 => binPrecheckExpr hp h.watch_vec fv1 lit2 defr
                    (fun dr => .jump J9.1 (.var dr, ())))
               (cwU (.zext 32 64) (.var x) fun c64 => cwB (.add i64) (.var c64) (.imm 2#64)
                fun c2 => cwIdx32 h.arena c2 fun len => cwZIdx32 h.scratch_buf mn fun f_bk =>
                largePrecheckExpr hp h.watch_vec h.arena fvLit0 x len f_bk defr fun d1 =>
                largeTmpCopyExpr h.arena h.tmp_lits fvLit0 x len f_bk fun new_len =>
                .call (as := [i64, i32, i32, Ty.bool]) (bs := [i64]) "kissat_allocate_clause"
                  (.var hp, .var new_len, .imm 0#32, .imm false, ()) fun ncr =>
                cwB (.cmp .eq i64) (.var ncr.1) (.imm 0xffffffff#64) fun coom =>
                .jnz (.var coom) (cwSetFld hp 0x2f8#64 (.imm (t := i64) 1#64)
                    (.jump J6.1 (.var idx, .var d1, .imm false, .var gd, .var id, ())))
                  (largeArenaCopyExpr h.arena h.tmp_lits ncr.1 new_len
                    (largePushLoopExpr hp h.tmp_lits h.arena h.flags ncr.1 gd id new_len d1 ok
                      J8.1))))
        (.jump J6.1 (.var idx, .var defr, .var ok, .var gd, .var id, ())))
        (.jump J6.1 (.var idx, .var defr, .var ok, .var gd, .var id, ()))) .nil)
      fun J7 => .jump J7.1 (.imm 0#32, .var defr0, .var ok0, .imm 0#64, .imm 0#64, ())

private theorem phase2b_large_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m' : Mem 64} {F0_cnf : Std.Internal.Sat.CNF Nat} {F0_cur F1_cur : List (List Nat)}
    {h0 h1 h' : FullHdr} {vs0 vs' : ArrVals} {hp gd id : Val i64}
    {fvLit0 x len f_bk idx : Val i32} {defr ok : Val Ty.bool} {bk bump : Nat}
    {R : Mem 64 → Prop}
    (hMarkArr : Γ.Has "kissat_mark_added_literal" markAddedLiteralCommitSpec)
    (hPushArr : Γ.Has "kissat_push_watch" (pushWatchArrSpec factorCommitArrs))
    (hAllocArr : Γ.Has "kissat_allocate_clause" allocClauseCommitSpec)
    (hUwArr : Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec factorCommitArrs))
    (J6 : Cont [i32, Ty.bool, Ty.bool, i64, i64])
    (J8 : Cont [Ty.bool, Ty.bool, i64, i64])
    (hJ6 : ∀ (st : BitVec 32 × Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals)
      (m2 : Mem 64), Commit2bPkg F0_cnf F1_cur h0 vs0 hp h1.cur_vars (BitVec.ofNat 64 bk) R
        st.2.2.2.2.2.1 st.2.2.2.2.2.2 m2 →
      J6 (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, ()) m2)
    (hJ8 : ∀ (st : Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals) (m2 : Mem 64),
      Commit2bPkg F0_cnf F1_cur h0 vs0 hp h1.cur_vars (BitVec.ofNat 64 bk) R
        st.2.2.2.2.1 st.2.2.2.2.2 m2 →
      J8 (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()) m2)
    (hc' : CommitState F0_cnf F1_cur h0 vs0 h' vs') (hm' : CommitMem hp h' h' vs' vs' R m')
    (hcv' : h'.cur_vars = h1.cur_vars) (hcv1 : h1.cur_vars.toNat = h0.cur_vars.toNat + 1)
    (hrsz' : h'.res_sz = BitVec.ofNat 64 bk)
    (hpfx' : ∀ i, i < h0.arena_len.toNat → vs'.arena[i]? = vs0.arena[i]?)
    (hsb' : vs'.scratch_buf = vs0.scratch_buf)
    (hfv_lit : (fvLit0 : Val i32).toNat = 2 * h0.cur_vars.toNat)
    (hfv1_lt : (fvLit0 ^^^ 1#32).toNat < 2 * h'.cur_vars.toNat)
    (hlen_eq : len = vs'.arena[x.toNat + 2]?.getD 0#32)
    (hfbk_eq : f_bk = vs0.scratch_buf[bk]?.getD 0#32)
    (_hm0 : FactorBvaMatrixInv F0_cur h0 vs0 (bk + 1) bump)
    (hcr_bd : x.toNat + 3 + arenaClauseSize vs'.arena x.toNat ≤ vs'.arena.length)
    (hlen3 : 3 ≤ arenaClauseSize vs'.arena x.toNat)
    (hlen_tl : arenaClauseSize vs'.arena x.toNat < vs'.tmp_lits.length)
    (hcr_lits : ∀ j < arenaClauseSize vs'.arena x.toNat,
      (vs'.arena[x.toNat + 3 + j]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat)
    (hlits_eq : arenaClauseLits vs'.arena x.toNat = arenaClauseLits vs0.arena x.toNat)
    {res : List Nat}
    (hres_lt : ∀ l ∈ res, l < 2 * h0.cur_vars.toNat)
    (hres_nd : (List.map (· / 2) res).Nodup)
    (hfbk_lt : f_bk.toNat < 2 * h0.cur_vars.toNat)
    (hperm1 : res.Perm (List.filter (· != f_bk.toNat) (arenaClauseLits vs0.arena x.toNat)))
    (hperm2 : (arenaClauseLits vs0.arena x.toNat).Perm (f_bk.toNat :: res))
    (hent_cl : (Ref.cnfOfClauses F1_cur).EntailsClause
      (Ref.cnfClause ((2 * h0.cur_vars.toNat + 1) :: res))) :
    wp Γ Q X (largePrecheckExpr hp h'.watch_vec h'.arena fvLit0 x len f_bk defr fun d1 =>
      largeTmpCopyExpr h'.arena h'.tmp_lits fvLit0 x len f_bk fun new_len =>
      .call (as := [i64, i32, i32, Ty.bool]) (bs := [i64]) "kissat_allocate_clause"
        (.var hp, .var new_len, .imm 0#32, .imm false, ()) fun ncr =>
      cwB (.cmp .eq i64) (.var ncr.1) (.imm 0xffffffff#64) fun coom =>
      .jnz (.var coom) (cwSetFld hp 0x2f8#64 (.imm (t := i64) 1#64)
          (.jump J6 (.var idx, .var d1, .imm false, .var gd, .var id, ())))
        (largeArenaCopyExpr h'.arena h'.tmp_lits ncr.1 new_len
          (largePushLoopExpr hp h'.tmp_lits h'.arena h'.flags ncr.1 gd id new_len d1 ok J8)))
      m' := by
  subst hlen_eq; subst hfbk_eq
  have har_l' : vs'.arena.length = h'.arena_cap.toNat := hc'.lens .arena (by decide)
  have htl_len' : vs'.tmp_lits.length = h'.max_vars.toNat := hc'.lens .tmp_lits (by decide)
  have hcv_le' := hc'.bounds.toDenseHdrBounds.cur_vars_le
  have hmv_lt' := hc'.bounds.toDenseHdrBounds.max_vars_lt
  have hcap_lt' := hc'.bounds.arena_cap_lt
  have hal_cap' := hc'.bounds.toDenseHdrBounds.arena_len_le
  have hdb : 2 * Ref.dimacsBound ≤ 2 ^ 31 := by decide
  have hcv_nat' : h'.cur_vars.toNat = h0.cur_vars.toNat + 1 := by rw [hcv', hcv1]
  have hfv1_nat : (fvLit0 ^^^ 1#32).toNat = 2 * h0.cur_vars.toNat + 1 :=
    bv32_even_xor_1 hfv_lit
  have hlen_bv : (vs'.arena[x.toNat + 2]?.getD 0#32).toNat =
      arenaClauseSize vs'.arena x.toNat := rfl
  refine large_watch_precheck (commitMem_lwp hm') hfv1_lt hcv_le'
    (hc'.lens .watch_vec (by decide)) hcr_bd hcr_lits fun d1 => ?_
  refine large_tmp_copy (commitMem_ltc hm') hcr_bd hlen_tl
    (by omega) fun new_len tl' m2 htl'_len hnl_eq hnl_bd htake hm2 => ?_
  have htd := tmp_done_props (F1 := F1_cur) (ar := vs'.arena) (ar0 := vs0.arena)
    (cv0 := h0.cur_vars.toNat) (fvLit1 := 2 * h0.cur_vars.toNat + 1) (tmp := tl')
    (cref := x.toNat) (f_bk := (vs0.scratch_buf[bk]?.getD 0#32).toNat) hres_lt hres_nd
    hent_cl hperm1 hperm2 rfl (by omega)
    hfbk_lt rfl hlits_eq hcr_bd hlen3
    (by rw [BitVec.ofNat_toNat]; exact hnl_eq) hnl_bd
    (by rw [BitVec.ofNat_toNat, ← hfv1_nat, BitVec.ofNat_toNat]; exact htake)
  rcases htd with ⟨hnl_eq_len, htl_lits_lt, htl_nd, htl_ent, _⟩
  let vs_tl := vs'.set .tmp_lits tl'
  have hc_tl := commitState_set_tmp_lits hc' htl'_len
  have hm_tl := commitMem_tl_to_arrSet hm2
  refine FC.Head.head_wp_call (vs := (hp, new_len, 0#32, false, ())) rfl
    (hAllocArr _ _ _ _ ⟨h', vs_tl, R, hc_tl.bounds, hc_tl.lens, hm_tl, ?_⟩)
  by_cases h_oom : h'.arena_cap.toNat - h'.arena_len.toNat < 3 + new_len.toNat
  · simp only [h_oom, ↓reduceIte]
    refine phase2b_oom_jnz 0xffffffff#64 _ _ (fun _ => ?_) (fun h => absurd rfl h)
    have hmc := commitMem_of_arrSet hm_tl; clear hm2 hm_tl; dsimp only [CommitMem] at hmc
    sym => fsteps_nogrp; ftactic =>
      refine hJ6 (idx, d1, false, gd, id, h'.set_oom 1#64, vs_tl) _
        ⟨commitState_set_oom hc_tl 1#64, hcv', hrsz', hpfx', hsb', commitMem_set_hdr rfl ?_⟩
      dsimp only [CommitMem]; framecalc
  · simp only [h_oom, ↓reduceIte]; intro m2' hm2'
    have hal_lt : h'.arena_len.toNat + 3 + new_len.toNat ≤ h'.arena_cap.toNat := by omega
    have hne_oom : h'.arena_len ≠ 0xffffffff#64 := by
      intro hq; have := congrArg BitVec.toNat hq
      change h'.arena_len.toNat = 4294967295 at this; omega
    refine phase2b_oom_jnz h'.arena_len _ _ (fun h => absurd h hne_oom) (fun _ => ?_)
    have hah : Arena.arenaHdrWord 0#32 false = 0#32 := by decide
    rw [hah] at hm2'
    have hm2'' := commitMem_alloc_to_lac hm2'
    let h_al := h'.set_arena_len (h'.arena_len + 3#64 + BitVec.setWidth 64 new_len)
    let ar1 := ((vs_tl.arena.set h'.arena_len.toNat 0#32).set
      (h'.arena_len.toNat + 1) 2#32).set (h'.arena_len.toNat + 2) new_len
    refine large_arena_copy (ar1 := ar1) hm2'' rfl
      (by dsimp only [ar1, vs_tl, ArrVals.set]; simp only [List.length_set]; rw [har_l']; omega)
      (by omega) hnl_bd (fun _ _ => rfl) fun ar' m3 har'_len hpfx_a hcp_a hm3 => ?_
    have hnl_ofNat : BitVec.ofNat 32 new_len.toNat = new_len := by simp
    have had := arenaCopy_done (ar0 := vs'.arena) (a := h'.arena_len.toNat)
      (len := new_len.toNat) (al0 := h'.arena_len.toNat)
      (by dsimp only [ar1, vs_tl, ArrVals.set]; rw [hnl_ofNat])
      (by rw [har_l']; omega) new_len.isLt (Nat.le_refl _) hpfx_a
    have hlen_lt64 : h'.arena_len.toNat + 3 < 2 ^ 64 := by omega
    have hlen2_lt64 : h'.arena_len.toNat + 3 + new_len.toNat < 2 ^ 64 := by omega
    have hal'_toNat : (h'.arena_len + 3#64 + BitVec.setWidth 64 new_len).toNat =
        h'.arena_len.toNat + 3 + new_len.toNat := by
      have h3_64 : (3#64 : BitVec 64).toNat = 3 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, h3_64,
        Nat.mod_eq_of_lt (Nat.lt_trans new_len.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
      rw [Nat.mod_eq_of_lt hlen_lt64, Nat.mod_eq_of_lt hlen2_lt64]
    have har'_len' : ar'.length = vs_tl.arena.length := by rw [har'_len]; simp [ar1]
    have htl_lits_lt' : ∀ l ∈ List.map BitVec.toNat (List.take new_len.toNat
        vs_tl.tmp_lits), l < 2 * h'.cur_vars.toNat := by
      intro l hl; rw [hcv', hcv1]; exact htl_lits_lt l hl
    have hcp_a' : ∀ i < new_len.toNat,
        ar'[h'.arena_len.toNat + 3 + i]? = vs_tl.tmp_lits[i]? := fun i hi => hcp_a i hi
    have hsrch_a : (ar'[h'.arena_len.toNat + 1]?.getD 0#32).toNat = 2 := by
      rw [hpfx_a (h'.arena_len.toNat + 1) (by omega)]
      dsimp only [ar1, vs_tl, ArrVals.set]
      rw [List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by simp only [List.length_set]; rw [har_l']; omega)]
      decide
    have hca := commitState_append_clause hc_tl (by omega) (by rw [hal'_toNat]; exact hal_lt)
      hal'_toNat har'_len' hnl_bd htl_lits_lt' htl_nd htl_ent had.1 had.2.1 had.2.2.1 hsrch_a
      had.2.2.2.1 hcp_a'
    have hncr_al : h0.arena_len.toNat ≤ h'.arena_len.toNat := hc'.al_le
    have hpfx_al : ∀ i, i < h0.arena_len.toNat → ar'[i]? = vs0.arena[i]? := by
      intro i hi; rw [had.2.2.2.2 i (by omega)]; exact hpfx' i hi
    have hm3' := commitMem_set_arena_mem (h_al := h_al) (h := h') rfl hm3
    have h_ar_eq : h'.arena = h_al.arena := rfl
    have h_tl_eq : h'.tmp_lits = h_al.tmp_lits := rfl
    have h_fl_eq : h'.flags = h_al.flags := rfl
    have hcv_al : h_al.cur_vars = h1.cur_vars := hcv'
    have hrsz_al : h_al.res_sz = BitVec.ofNat 64 bk := hrsz'
    have hncr_lt : h'.arena_len.toNat < h_al.arena_len.toNat := by
      dsimp only [h_al, FullHdr.set_arena_len]; rw [hal'_toNat]; omega
    have hca_st : CommitState F0_cnf F1_cur h0 vs0 h_al (vs_tl.set .arena ar') := hca.1
    rw [h_tl_eq, h_ar_eq, h_fl_eq]
    refine large_push_loop (h := h_al) (vs := vs_tl.set .arena ar') (cv := h1.cur_vars)
      (rsz := BitVec.ofNat 64 bk) (ncr := h'.arena_len)
      J8 hMarkArr hPushArr hUwArr hca_st hm3' hcv_al hrsz_al hpfx_al hsb'
      hncr_al hncr_lt hca.2.1 hnl_bd
      (fun k hk => by
        have hk_len : k < tl'.length := Nat.lt_of_lt_of_le hk hnl_bd
        have hk_take : k < (List.take new_len.toNat tl').length := by
          rw [List.length_take]; omega
        have hmem : (List.take new_len.toNat tl')[k] ∈ List.take new_len.toNat tl' :=
          List.getElem_mem hk_take
        rw [List.getElem_take] at hmem
        have hlt := htl_lits_lt' _ (List.mem_map_of_mem hmem)
        change (tl'[k]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat
        rw [List.getElem?_eq_getElem hk_len, Option.getD_some, ← hcv']
        exact hlt)
      fun defr' ok' gd' id' h2 vs2 m4 pkg2 => hJ8 (defr', ok', gd', id', h2, vs2) m4 pkg2

public theorem phase2b_tup {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0_cnf : Std.Internal.Sat.CNF Nat} {F0_cur F1_cur : List (List Nat)} {h0 h1 h_p : FullHdr}
    {vs0 vs1 : ArrVals} {hp : Val i64} {mn qoff bk2 fvLit0 : Val i32}
    {defr0 ok0 : Val Ty.bool} {bk bump : Nat} {R : Mem 64 → Prop}
    (hMark : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hAlloc : Γ.Has "kissat_allocate_clause" Arena.allocClauseSpec)
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec)
    (hm0 : FactorBvaMatrixInv F0_cur h0 vs0 (bk + 1) bump)
    (hF1 : F1_cur = bvaExtendFormula F0_cur (2 * h0.cur_vars.toNat + 1)
      (bvaFactors vs0.scratch_buf bk) (bvaQuotients hm0))
    (hAr0 : ArenaClausesInv F0_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hNd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (h0_ar : h0.arena_len.toNat ≤ vs0.arena.length)
    (hmn : mn.toNat = bk)
    (hqoff : qoff.toNat = (vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + bk]?.getD
      0#32).toNat)
    (hbk2 : bk2.toNat = (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD
      0#32).toNat)
    (hfv_lit : fvLit0.toNat = 2 * h0.cur_vars.toNat)
    (hcv1 : h1.cur_vars.toNat = h0.cur_vars.toNat + 1) (_hal1 : h1.arena_len = h0.arena_len)
    (hrsz1 : h1.res_sz = BitVec.ofNat 64 bk) (har1 : vs1.arena = vs0.arena)
    (hsb1 : vs1.scratch_buf = vs0.scratch_buf)
    (hc1 : CommitState F0_cnf F1_cur h0 vs0 h1 vs1) (hm1 : CommitMem hp h1 h1 vs1 vs1 R m)
    (hent_q : ∀ (q : Nat) (hq : q < (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat +
        bk]?.getD 0#32).toNat), (Ref.cnfOfClauses F1_cur).EntailsClause
      (Ref.cnfClause ((2 * h0.cur_vars.toNat + 1) ::
        (bvaQuotients hm0)[q]'(by rw [bvaQuotients_length]; exact hq))))
    (hp_wv : h_p.watch_vec = h1.watch_vec) (hp_ar : h_p.arena = h1.arena)
    (hp_tl : h_p.tmp_lits = h1.tmp_lits) (hp_fl : h_p.flags = h1.flags)
    (hp_sb : h_p.scratch_buf = h1.scratch_buf)
    (cont : Tup Val [i32, Ty.bool, Ty.bool, i64, i64] → Expr Val Cont rs)
    (hcont : ∀ (idx : Val i32) (defr' ok' : Val Ty.bool) (gd' id' : Val i64) (h' : FullHdr)
      (vs' : ArrVals) (m' : Mem 64), Commit2bPkg F0_cnf F1_cur h0 vs0 hp h1.cur_vars
      (BitVec.ofNat 64 bk) R h' vs' m' →
      wp Γ Q X (cont (idx, defr', ok', gd', id', ())) m') :
    wp Γ Q X (phase2bTupExpr hp h_p mn qoff bk2 fvLit0 defr0 ok0 cont) m := by
  unfold phase2bTupExpr
  have hMarkArr := markAddedLiteralCommit_of_spec hMark; clear hMark
  have hPushArr := pushWatchArr_of_spec factorCommitArrs hPush
  have hAllocArr := allocClauseCommit_of_spec hAlloc
  have hUwArr := factorUnwatchLargeArr_of_spec factorCommitArrs hUnwatch
  have h1r := hdr_rel_ptrs hc1.rel
  have hbk_lt : bk < factorStepsCap h0.scratch_cap.toNat := hm0.2.2.1
  have hqoff_le : qoff.toNat + bk2.toNat ≤ vs0.scratch_buf.length := by
    have hs1 := (hm0.2.2.2.2.2 bk (by omega)).2.2.2.1
    have hs2 : bump ≤ h0.scratch_cap.toNat := hm0.2.2.2.2.1
    have hsl : vs1.scratch_buf.length = h1.scratch_cap.toNat := hc1.lens .scratch_buf (by decide)
    rw [hsb1, commitHdrRel_scratch_cap hc1.rel] at hsl; omega
  refine wp_join_state (ts := [i32, Ty.bool, Ty.bool, i64, i64])
    (fun st : BitVec 32 × Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
      (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, ()))
    (fun (_, _, _, _, _, h', vs') m' =>
      Commit2bPkg F0_cnf F1_cur h0 vs0 hp h1.cur_vars (BitVec.ofNat 64 bk) R h' vs' m') ?_ ?_
  · intro _ ⟨idx, d', ok', gd', id', h', vs'⟩ m' pkg; rw [Blocks.get_here]; dsimp only
    exact hcont idx d' ok' gd' id' h' vs' m' pkg
  · intro J6 hJ6
    refine wp_while_state (fun st : BitVec 32 × Bool × Bool × BitVec 64 × BitVec 64 ×
        FullHdr × ArrVals => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, ()))
      (fun st => bk2.toNat - st.1.toNat) (fun (idx, _, _, _, _, h', vs') m' =>
        idx.toNat ≤ bk2.toNat ∧
        Commit2bPkg F0_cnf F1_cur h0 vs0 hp h1.cur_vars (BitVec.ofNat 64 bk) R h' vs' m')
      (fun J7 hJ7 => hJ7 (0#32, defr0, ok0, 0#64, 0#64, h1, vs1) m
        ⟨Nat.zero_le _, hc1, rfl, hrsz1, fun _ _ => by rw [har1], hsb1, hm1⟩) ?_
    intro L ⟨idx, defr, ok, gd, id, h', vs'⟩ m' ⟨hidx_le, hc', hcv', hrsz', hpfx', hsb', hm'⟩ hL
    rw [Blocks.get_here]; dsimp only
    have h'r := hdr_rel_ptrs hc'.rel
    refine wp_ult32_jnz idx bk2 _ _ (fun hult => ?_)
      (fun _ => hJ6 (idx, defr, ok, gd, id, h', vs') m' ⟨hc', hcv', hrsz', hpfx', hsb', hm'⟩)
    have hlt_nat : idx.toNat < bk2.toNat := by omega
    rw [wp_jnz]; refine ⟨fun _ => ?_, fun _ =>
      hJ6 (idx, defr, ok, gd, id, h', vs') m' ⟨hc', hcv', hrsz', hpfx', hsb', hm'⟩⟩
    have hqi : (qoff + idx).toNat = qoff.toNat + idx.toNat := by
      rw [BitVec.toNat_add]; change (qoff.toNat + idx.toNat) % 2 ^ 32 = qoff.toNat + idx.toNat
      have hsc_lt := hc'.bounds.scratch_cap_lt
      have hdb : 2 * Ref.dimacsBound ≤ 2 ^ 31 := by decide
      have hsl : vs'.scratch_buf.length = h'.scratch_cap.toNat := hc'.lens .scratch_buf (by decide)
      have hsb_len := congrArg List.length hsb'
      omega
    have hqi_len : qoff.toNat + idx.toNat < vs'.scratch_buf.length := by rw [hsb']; omega
    have hsb_p : h_p.scratch_buf = h'.scratch_buf :=
      hp_sb.trans (h1r.2.2.2.2.2.2.2.2.trans h'r.2.2.2.2.2.2.2.2.symm)
    have hwv_p : h_p.watch_vec = h'.watch_vec := hp_wv.trans (h1r.2.1.trans h'r.2.1.symm)
    have hfl_p : h_p.flags = h'.flags :=
      hp_fl.trans (h1r.2.2.2.2.2.2.1.trans h'r.2.2.2.2.2.2.1.symm)
    have har_p : h_p.arena = h'.arena := hp_ar.trans (h1r.2.2.1.trans h'r.2.2.1.symm)
    have htl_p : h_p.tmp_lits = h'.tmp_lits :=
      hp_tl.trans (h1r.2.2.2.2.1.trans h'r.2.2.2.2.1.symm)
    have hhm' := hm'; dsimp only [CommitMem] at hhm'
    rw [hsb_p]
    refine phase2b_load_sb _ hm' hqi hqi_len ?_
    refine wp_join_state (ts := [Ty.bool, Ty.bool, i64, i64])
      (fun st : Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
        (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
      (fun (_, _, _, _, h2, vs2) m2 => Commit2bPkg F0_cnf F1_cur h0 vs0 hp h1.cur_vars
        (BitVec.ofNat 64 bk) R h2 vs2 m2) ?_ ?_
    · intro _ ⟨d', ok', gd', id', h2, vs2⟩ m2 pkg2
      rw [Blocks.get_here]; dsimp only
      have hinc : (idx + 1#32).toNat = idx.toNat + 1 := by
        rw [BitVec.toNat_add]; change (idx.toNat + 1) % 2 ^ 32 = idx.toNat + 1
        rw [Nat.mod_eq_of_lt (by have := bk2.isLt; omega)]
      exact wp_add32_jump idx 1#32 L (fun idx' => (Arg.var idx', Arg.var d', Arg.var ok',
          Arg.var gd', Arg.var id', ()))
        (hL (idx + 1#32, d', ok', gd', id', h2, vs2) m2 (by dsimp only; rw [hinc]; omega)
          ⟨by rw [hinc]; omega, pkg2⟩)
    · intro J8 hJ8
      rw [hsb']
      have hfv1_nat : (fvLit0 ^^^ 1#32).toNat = 2 * h0.cur_vars.toNat + 1 :=
        bv32_even_xor_1 hfv_lit
      have hfv1_lt : (fvLit0 ^^^ 1#32).toNat < 2 * h'.cur_vars.toNat := by rw [hcv', hcv1]; omega
      refine wp_hi_bit_jnz _ _ _ (fun hbin => ?_) (fun hbin_f => ?_)
      · have hbin_ok := commit_bvaExtend_bin_quot hm0 (by rw [← hbk2]; exact hlt_nat)
          (by rw [← hqoff]; exact hbin)
        have hfv_lt' : fvLit0.toNat < 2 * h'.cur_vars.toNat := by rw [hcv', hcv1]; omega
        have hlit2_lt : (vs0.scratch_buf[qoff.toNat + idx.toNat]?.getD 0#32 &&&
            0x7fffffff#32).toNat < 2 * h'.cur_vars.toNat := by
          rw [← hqoff] at hbin_ok; rw [hcv', hcv1]; have := hbin_ok.1; omega
        have hent_bin : (Ref.cnfOfClauses F1_cur).EntailsClause (Ref.cnfClause
            [(fvLit0 ^^^ 1#32).toNat,
              (vs0.scratch_buf[qoff.toNat + idx.toNat]?.getD 0#32 &&& 0x7fffffff#32).toNat]) := by
          have h2 := hbin_ok.2; rw [← hqoff] at h2; rw [hF1, hfv1_nat]; exact h2
        have hfl1_lt' : (fvLit0 >>> 1#32).toNat < h'.cur_vars.toNat := by
          rw [bv32_var_toNat, hcv', hcv1]; omega
        refine phase2b_bin_prefix _ _ _ ?_
        refine wp_join_state1 (t := Ty.bool) (fun d => d) (fun _ m2 => m2 = m') ?_ ?_
        · intro _ d1 m2 hm2; subst m2; rw [Blocks.get_here]; dsimp only
          rw [hfl_p]
          refine bin_commit_clause hMarkArr hPush hc' hm' hfv1_lt hlit2_lt hfl1_lt'
            (by rw [hfv1_nat, hcv', hcv1]; simp only [↓reduceIte]; omega) hent_bin _
            fun d2 res h2 vs2 m2 hc2 hcv2 hal2 hrsz2 har2 hsb2 hm2 => ?_
          have hcv2' := hcv2.trans hcv'
          have hrsz2' := hrsz2.trans hrsz'
          have hpfx2 : ∀ i, i < h0.arena_len.toNat → vs2.arena[i]? = vs0.arena[i]? := by
            intro i hi; rw [har2]; exact hpfx' i hi
          exact check_fail_ret_step hm2
            (hJ6 (idx, d2, false, gd, id, h2, vs2) m2 ⟨hc2, hcv2', hrsz2', hpfx2,
              hsb2.trans hsb', hm2⟩)
            (hJ8 (d2, ok, gd, id, h2, vs2) m2 ⟨hc2, hcv2', hrsz2', hpfx2,
              hsb2.trans hsb', hm2⟩)
        · intro J9 hJ9
          have hwv_len : vs'.watch_vec.length = 4 * h'.max_vars.toNat :=
            hc'.lens .watch_vec (by decide)
          have hcv_le := hc'.bounds.toDenseHdrBounds.cur_vars_le; rw [hwv_p]
          have hm_as := arrSet_carve_sep (by decide : [.watch_vec] ⊆ factorCommitArrs) (by decide)
            (by decide) (commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm')
          simp only [ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp, arrset_simp] at hm_as
          exact bin_watch_precheck (h := h') (wv := vs'.watch_vec)
            (fun dr => .jump (ts := [Ty.bool]) J9 (Arg.var dr, ())) hm_as
            (by omega) (by omega) (fun dr => hJ9 dr m' rfl)
      · let x := vs0.scratch_buf[qoff.toNat + idx.toNat]?.getD 0#32
        have hent_q' : ∀ k (hk : k < (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat +
            bk]?.getD 0#32).toNat), (Ref.cnfOfClauses F1_cur).EntailsClause
            (Ref.cnfClause ((2 * h0.cur_vars.toNat + 1) ::
              (bvaQuotients hm0)[k]'(by rw [bvaQuotients_length]; exact hk))) :=
          fun k hk => hent_q k hk
        have hlg := bva_large_entry_props hm0 hAr0 hc'.wit.arena h0_ar
          (hc'.lens .arena (by decide) ▸ hc'.bounds.toDenseHdrBounds.arena_len_le) hc'.al_le
          hc'.cv_le hpfx' hc'.refs_mono hent_q' (by rw [← hbk2]; exact hlt_nat)
          (by rw [← hqoff]; exact hbin_f)
        dsimp only at hlg; rw [← hqoff] at hlg
        rcases hlg with ⟨hcr_ref, hlen3, hlen5, hcr_bd, hlen_eq, hlits_eq, hres_lt, hres_nd,
          hfbk_lt, hperm1, hperm2, hent_cl, hcr_lits⟩
        have har_l' : vs'.arena.length = h'.arena_cap.toNat := hc'.lens .arena (by decide)
        have hdb : 2 * Ref.dimacsBound ≤ 2 ^ 31 := by decide
        have hcap_lt' := hc'.bounds.arena_cap_lt
        have hcr_al_lt : x.toNat + 2 < vs'.arena.length := by dsimp only [x]; omega
        have hmn_lt : mn.toNat < vs'.scratch_buf.length := by
          have hsl := hc'.lens .scratch_buf (by decide)
          dsimp only [expectedArrLen, ArrVals.get] at hsl
          have hsc_eq : h'.scratch_cap.toNat = h0.scratch_cap.toNat :=
            congrArg BitVec.toNat (commitHdrRel_scratch_cap hc'.rel)
          have h4 : 4 * factorStepsCap h0.scratch_cap.toNat ≤ bump := hm0.2.2.2.1
          have h5 : bump ≤ h0.scratch_cap.toNat := hm0.2.2.2.2.1
          have hsc_le : factorStepsCap h0.scratch_cap.toNat ≤ h0.scratch_cap.toNat := by omega
          have hlt_sc : mn.toNat < h0.scratch_cap.toNat := by
            rw [hmn]; exact Nat.lt_of_lt_of_le hbk_lt hsc_le
          rw [← hsc_eq, ← hsl] at hlt_sc
          exact hlt_sc
        have hx_u64 : x.toNat + 2 < 2 ^ 64 :=
          Nat.lt_trans (Nat.add_lt_add_right x.isLt 2) (by decide)
        have hlen_c2 : (BitVec.setWidth 64 x + 2#64).toNat = x.toNat + 2 := by
          rw [BitVec.toNat_add, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
          change (x.toNat + 2) % 2 ^ 64 = x.toNat + 2
          exact Nat.mod_eq_of_lt hx_u64
        have htl_len' : vs'.tmp_lits.length = h'.max_vars.toNat := hc'.lens .tmp_lits (by decide)
        rcases (hm0.2.2.2.2.2 bk (Nat.lt_succ_self bk)).2.2.2.2.2 idx.toNat
          (by rw [← hbk2]; exact hlt_nat) with ⟨_, _, _, hf_ok, _⟩
        dsimp only [FactorRowEntryOk] at hf_ok
        have hne_f : ¬(vs0.scratch_buf[qoff.toNat + idx.toNat]?.getD 0#32 &&&
            0x80000000#32 ≠ 0#32) := fun h => h hbin_f
        rw [← hqoff] at hf_ok; simp only [hne_f, ↓reduceIte] at hf_ok
        have hnd_cr : (List.map (fun y => y / 2) (arenaClauseLits vs'.arena x.toNat)).Nodup := by
          rw [hlits_eq]; exact hNd0 x.toNat hf_ok.1 hf_ok.2.1
        have hvars_lt : ∀ y ∈ List.map (fun z => z / 2) (arenaClauseLits vs'.arena x.toNat),
            y < h0.cur_vars.toNat := by
          intro y hy; rcases List.mem_map.1 hy with ⟨z, hz, rfl⟩
          rw [hlits_eq] at hz
          rcases List.mem_cons.mp (hperm2.mem_iff.1 hz) with heq | hzr
          · rw [heq]; omega
          · have := hres_lt z hzr; omega
        have hcv_le' := hc'.bounds.toDenseHdrBounds.cur_vars_le
        have hcv_nat' : h'.cur_vars.toNat = h0.cur_vars.toNat + 1 := by rw [hcv', hcv1]
        have hlen_tl : arenaClauseSize vs'.arena x.toNat < vs'.tmp_lits.length := by
          have h1l := arenaClauseLits_length rfl hcr_bd
          have h2l := list_nodup_lt_length_le h0.cur_vars.toNat _ hnd_cr hvars_lt
          simp only [List.length_map] at h2l
          exact Nat.lt_of_le_of_lt (h1l ▸ h2l) (by omega)
        rw [har_p, hwv_p, htl_p, hfl_p]
        refine phase2b_load_large _ hm' hlen_c2 hcr_al_lt hmn_lt ?_
        have hfbk_eq : vs'.scratch_buf[mn.toNat]?.getD 0#32 = vs0.scratch_buf[bk]?.getD 0#32 := by
          rw [hsb', hmn]
        exact phase2b_large_step hMarkArr hPushArr hAllocArr hUwArr J6 J8 hJ6 hJ8
          hc' hm' hcv' hcv1 hrsz' hpfx' hsb' hfv_lit hfv1_lt rfl hfbk_eq hm0 hcr_bd hlen3 hlen_tl
          hcr_lits hlits_eq hres_lt hres_nd (by rw [hfbk_eq]; exact hfbk_lt)
          (by rw [hfbk_eq]; exact hperm1) (by rw [hfbk_eq]; exact hperm2) hent_cl

end LeanQbe.T.Examples.Kissat.Proofs.Factor

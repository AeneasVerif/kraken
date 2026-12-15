module

public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitMatrixHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitWatchHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitAllocHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitPhase2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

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

/-! ## Phase 3 & Phase 4 and Epilogue -/

private noncomputable def phase4FlagExpr {rs : List Ty} (fl_p : Val i64) (lit : Val i32)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.lshr i32) (.var lit) (.imm 1#32) fun v1 => cwZIdx32Ptr fl_p v1 fun p =>
  cwB (.lshr i32) (.var lit) (.imm 1#32) fun v2 => cwZIdx32 fl_p v2 fun fl =>
  cwB (.or i32) (.var fl) (.imm 0x10#32) fun fl1 => .store (.var fl1) (.var p) k

private noncomputable def phase4BinDelExpr {rs : List Ty} (hp fl_p : Val i64) (v124 v132 : Val i32)
    (b126 : Val i64) (j10 : Cont [i64]) : Expr Val Cont rs :=
  cwB (.and i32) (.var v132) (.imm 0x7fffffff#32) fun v135 =>
  cwB (.or i32) (.var v135) (.imm 0x80000000#32) fun v136 =>
  .call (as := [i64, i32, i32]) (bs := []) "kissat_factor_unwatch_large"
    (.var hp, .var v124, .var v136, ()) fun _ =>
  cwB (.or i32) (.var v124) (.imm 0x80000000#32) fun v137 =>
  .call (as := [i64, i32, i32]) (bs := []) "kissat_factor_unwatch_large"
    (.var hp, .var v135, .var v137, ()) fun _ =>
  phase4FlagExpr fl_p v124 (phase4FlagExpr fl_p v135
    (.group (sig := [[]]) (fun _J13 => .cons (fun _ => .jump j10 (.var b126, ())) .nil)
      (fun J13 => cwFld hp 0x1f8#64 fun v163 =>
        cwB (.cmp .ugt i64) (.var v163) (.imm 0#64) fun v164 => .jnz (.var v164)
          (cwFld hp 0x1f8#64 fun v166 =>
           cwB (.sub i64) (.var v166) (.imm 1#64) fun v167 =>
           cwSetFld hp 0x1f8#64 (.var v167) (.jump J13.1 ()))
          (.jump J13.1 ()))))

private noncomputable def phase4LargeDelExpr {rs : List Ty} (hp fl_p ar_p : Val i64)
    (v132 : Val i32) (b126 : Val i64) (j10 : Cont [i64]) : Expr Val Cont rs :=
  cwU (.zext 32 64) (.var v132) fun v135 =>
  cwB (.add i64) (.var v135) (.imm 2#64) fun v136 =>
  cwIdx32 ar_p v136 fun v139 =>
  phase4UnwatchExpr hp fl_p ar_p v132 v139
    (.group (sig := [[i64]]) (fun _J12 => .cons (fun b => .jump j10 (.var b.1, ())) .nil)
      (fun J12 => cwZIdx32 ar_p v132 fun w0 => cwB (.and i32) (.var w0) (.imm 0x80000#32)
        fun m0 => cwB (.cmp .eq i32) (.var m0) (.imm 0#32) fun ceq => .jnz (.var ceq)
        (cwZIdx32Ptr ar_p v132 fun v144 => cwZIdx32 ar_p v132 fun v148 =>
         cwB (.or i32) (.var v148) (.imm 0x80000#32) fun v149 => .store (.var v149) (.var v144)
         (.group (sig := [[]]) (fun _J13 => .cons (fun _ =>
            cwB (.add i64) (.var b126) (.imm 3#64) fun v150 =>
            cwU (.zext 32 64) (.var v139) fun v151 =>
            cwB (.add i64) (.var v150) (.var v151) fun v152 =>
            .jump J12.1 (.var v152, ())) .nil)
           (fun J13 => cwFld hp 0x1e8#64 fun ni0 =>
             cwB (.cmp .ugt i64) (.var ni0) (.imm 0#64) fun cni => .jnz (.var cni)
               (cwFld hp 0x1e8#64 fun ni1 => cwB (.sub i64) (.var ni1) (.imm 1#64) fun ni2 =>
                cwSetFld hp 0x1e8#64 (.var ni2) (.jump J13.1 ()))
               (.jump J13.1 ()))))
        (.jump J12.1 (.var b126, ()))))

private noncomputable def phase4OuterExpr {rs : List Ty} (hp _ws_p fl_p ar_p sb_p : Val i64)
    (sc bk32 bk2 idx : Val i32) (_defr _ok : Val Ty.bool) (gd _id : Val i64)
    (onDone : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.add i32) (.var bk32) (.imm 1#32) fun v110 =>
  .group (sig := [[i32, i64, i32]]) (fun J8 => .cons (fun b111 =>
    cwB (.cmp .ugt i32) (.var b111.2.2.1) (.imm 0#32) fun v114 => .jnz (.var v114)
      (cwB (.sub i32) (.var b111.2.2.1) (.imm 1#32) fun v115 =>
       cwB (.add i32) (.var sc) (.var v115) fun v116 => cwZIdx32 sb_p v116 fun v120 =>
       cwZIdx32 sb_p v115 fun v124 =>
       .group (sig := [[i32, i64]]) (fun J9 => .cons (fun b125 =>
         cwB (.cmp .ult i32) (.var b125.1) (.var bk2) fun v127 => .jnz (.var v127)
           (cwB (.add i32) (.var v120) (.var b125.1) fun v128 => cwZIdx32 sb_p v128 fun v132 =>
            .group (sig := [[i64]]) (fun _J10 => .cons (fun b133 =>
              cwB (.add i32) (.var b125.1) (.imm 1#32) fun v134 =>
              .jump J9.1 (.var v134, .var b133.1, ())) .nil)
              (fun J10 => cwB (.and i32) (.var v132) (.imm 0x80000000#32) fun v133 =>
                cwB (.cmp .ne i32) (.var v133) (.imm 0#32) fun v134 =>
                .jnz (.var v134) (phase4BinDelExpr hp fl_p v124 v132 b125.2.1 J10.1)
                  (phase4LargeDelExpr hp fl_p ar_p v132 b125.2.1 J10.1)))
           (.jump J8.1 (.var b125.1, .var b125.2.1, .var v115, ()))) .nil)
         fun J9 => .jump J9.1 (.imm 0#32, .var b111.2.1, ()))
      (onDone b111.2.1)) .nil) fun J8 => .jump J8.1 (.var idx, .var gd, .var v110, ())

private noncomputable def phase34Expr (hp ws_p fl_p ar_p sb_p rep_p : Val i64)
    (sc bk32 bk2 fvLit0 bk1 idx : Val i32) (defr ok : Val Ty.bool) (gd id : Val i64) :
    Expr Val Cont [Ty.bool] :=
  .jnz (.var ok)
    (phase3Expr sb_p sc bk32 bk2
      (phase4OuterExpr hp ws_p fl_p ar_p sb_p sc bk32 bk2 idx defr ok gd id fun gdEnd =>
        epilogueCommonExpr hp ws_p defr gdEnd id
          (cwZIdx32Ptr rep_p fvLit0 fun v117 => .store (.var bk1) (.var v117)
           (cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun v118 =>
            cwZIdx32Ptr rep_p v118 fun v121 => .store (.var bk2) (.var v121)
            (cwFld hp 0x450#64 fun v123 => cwB (.add i64) (.var v123) (.imm 1#64) fun v124 =>
             cwSetFld hp 0x450#64 (.var v124) (.ret (.imm true, ())))))))
    (epilogueCommonExpr hp ws_p defr gd id (.ret (.imm false, ())))

private theorem phase4_mg_fin {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {P : Prop} {m : Mem 64}
    (hk : CommitMem hp (h.set_arena_garbage h.arena_garbage)
      (h.set_arena_garbage h.arena_garbage) (vs.set .arena ar') (vs.set .arena ar') R m → P)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena ar' ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h commitRestArrs vs ⋆ R)) m) : P := by
  have heq : h.set_arena_garbage h.arena_garbage = h := by cases h; rfl
  rw [← heq] at hm
  exact hk (commitMem_mark_garb hm)

private theorem phase4_flag_finish {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : Val i64} {bk bk2_nat : Nat}
    {R : Mem 64 → Prop} {P : Prop} {m m' : Mem 64} {fl' : List (BitVec 32)}
    (pkg : Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs m)
    (hk : ∀ vs', Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs' m' →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf → vs'.repr = vs.repr → P)
    (hlen : fl'.length = vs.flags.length)
    (hm' : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h commitRestArrs vs ⋆ R)) m') : P :=
  hk (vs.set .flags fl') ⟨commitState_set_flags pkg.st hlen, pkg.hcv,
    factorBvaCommittedOk_of_pres pkg.comm rfl rfl rfl rfl rfl rfl rfl, pkg.hqn,
    commitMem_set_flags_mem hm'⟩ rfl rfl rfl

private theorem phase4_flag_carve {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {fl_p : Val i64} {fl : List (BitVec 32)} {lit : Val i32}
    {R_fl : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hv_lt : (lit >>> 1#32).toNat < fl.length)
    (hm : (array (t := i32) fl_p fl ⋆ R_fl) m)
    (hk : ∀ (fl' : List (BitVec 32)) (m' : Mem 64), fl'.length = fl.length →
      (array (t := i32) fl_p fl' ⋆ R_fl) m' → wp Γ Q X k m') :
    wp Γ Q X (phase4FlagExpr fl_p lit k) m := by
  unfold phase4FlagExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m' pk _ hpk hm'
      exact hk pk m' hpk hm'

private theorem phase4_flag_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {lit : Val i32} {bk bk2_nat : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (pkg : Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs m)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hk : ∀ vs' m', Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs' m' →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      vs'.repr = vs.repr → wp Γ Q X k m') :
    wp Γ Q X (phase4FlagExpr h.flags lit k) m := by
  have hfl_len : vs.flags.length = h.max_vars.toNat := pkg.st.lens .flags (by decide)
  have hcv_le := pkg.st.bounds.toDenseHdrBounds.cur_vars_le
  have hv_lt : (lit >>> 1#32).toNat < vs.flags.length := by rw [bv32_var_toNat]; omega
  have hm := pkg.mem; dsimp only [CommitMem] at hm
  refine phase4_flag_carve hv_lt (fperm% hm) fun fl' m' hlen hm' =>
    phase4_flag_finish pkg (fun vs' pkg' ha hsb hrep => hk vs' m' pkg' ha hsb hrep)
      hlen (fperm% hm')

private theorem phase4_unwatch_one {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {lit cref : Val i32} {bk bk2_nat : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hUwArr : Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec factorCommitArrs))
    (pkg : Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs m)
    (hk : ∀ h' vs' m', h'.cur_vars = h.cur_vars → h'.wsort = h.wsort → h'.flags = h.flags →
      h'.arena = h.arena → h'.repr = h.repr → h'.scratch_buf = h.scratch_buf →
      h'.scratch_cap = h.scratch_cap → vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      vs'.repr = vs.repr → Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h' vs' m' →
      wp Γ Q X k m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_factor_unwatch_large"
      (.var hp, .var lit, .var cref, ()) fun _ => k) m := by
  have hm_a := commitMem_to_arrSet rfl (fun _ _ _ => rfl) pkg.mem
  refine FC.Head.head_wp_call (vs := (hp, lit, cref, ())) rfl (hUwArr _ _ _ _ ?_)
  refine ⟨h, vs, R, by decide, by decide, watchHdrBounds_of_factor pkg.st.bounds, pkg.st.lens,
    pkg.st.wit.watches.layout, hm_a, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hl' _ _ _ hfw' hm'
  have st' := commitState_unwatch pkg.st hl' fun hw => hfw' F_cur h.arena_len.toNat vs.arena hw
  have hcfg : h'.CfgEq h := by cases h; rfl
  have hrel := hdr_rel_ptrs (commitHdrRel_set_wusable (commitHdrRel_refl h) wu')
  have hcomm' := factorBvaCommittedOk_of_pres pkg.comm rfl rfl rfl rfl rfl rfl rfl
  exact hk h' vs' m' rfl rfl hrel.2.2.2.2.2.2.1 hrel.2.2.1 hrel.2.2.2.2.2.2.2.1
    hrel.2.2.2.2.2.2.2.2 rfl rfl rfl rfl ⟨st', pkg.hcv, hcomm', pkg.hqn, commitMem_of_arrSet hm'⟩

private theorem phase4_bin_del {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {v124 v132 : Val i32} {b126 : Val i64}
    {bk bk2_nat : Nat} {R : Mem 64 → Prop} (J10 : Cont [i64])
    (hUwArr : Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec factorCommitArrs))
    (pkg : Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs m)
    (hv124 : v124.toNat < 2 * h.cur_vars.toNat)
    (hbin : (v132 &&& 0x80000000#32) ≠ 0#32)
    (hro : FactorRowRefOk h.cur_vars.toNat h.max_vars.toNat h.arena_len.toNat vs.arena v132)
    (hJ10 : ∀ h' vs' m', Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h' vs' m' →
      vs'.scratch_buf = vs.scratch_buf → J10 (b126, ()) m') :
    wp Γ Q X (phase4BinDelExpr hp h.flags v124 v132 b126 J10) m := by
  unfold phase4BinDelExpr
  have hlit2 : (v132 &&& 0x7fffffff#32).toNat < 2 * h.cur_vars.toNat := by
    unfold FactorRowRefOk at hro; simpa [hbin] using hro
  sym => fsteps_nogrp; ftactic =>
      refine phase4_unwatch_one hUwArr pkg
        fun h1 vs1 m1 hcv1 hws1 hfl1 har1 hrep1 hsb1 hsc1 hvs_a1 hvs_sb1 hvs_r1 pkg1 => ?_
      sym => fsteps_nogrp; ftactic =>
          refine phase4_unwatch_one hUwArr pkg1
            fun h2 vs2 m2 hcv2 hws2 hfl2 har2 hrep2 hsb2 hsc2 hvs_a2 hvs_sb2 hvs_r2 pkg2 => ?_
          rw [← hfl1, ← hfl2]
          refine phase4_flag_step pkg2 (by rw [hcv2, hcv1]; exact hv124)
            fun vs3 m3 pkg3 hvs_a3 hvs_sb3 hvs_r3 => ?_
          refine phase4_flag_step pkg3 (by rw [hcv2, hcv1]; exact hlit2)
            fun vs4 m4 pkg4 hvs_a4 hvs_sb4 hvs_r4 => ?_
          have hsb4 : vs4.scratch_buf = vs.scratch_buf := by
            rw [hvs_sb4, hvs_sb3, hvs_sb2, hvs_sb1]
          refine wp_join_state0 (α := FullHdr) (fun h5 m5 =>
            Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h5 vs4 m5) ?_ ?_
          · intro _ h5 m5 pkg5; rw [Blocks.get_here]; try dsimp only
            exact hJ10 h5 vs4 m5 pkg5 hsb4
          · intro J13 hJ13; have hm4 := pkg4.mem; dsimp only [CommitMem] at hm4
            sym =>
              fsteps_nogrp
              · ftactic =>
                  let h5 := h2.set_num_binary (h2.num_binary - 1#64)
                  refine epilogue_hdr_fin (h' := h5) rfl (fun hm5 =>
                    hJ13 h5 _ ⟨commitState_set_num_binary pkg4.st _, pkg4.hcv,
                      factorBvaCommittedOk_of_pres pkg4.comm rfl rfl rfl rfl rfl rfl rfl,
                      pkg4.hqn, hm5⟩) (by
                    dsimp only [CommitMem, h5]
                    rw [ArrSet.congr_hdr (h := h2.set_num_binary (h2.num_binary - 1#64))
                      (h' := h2) rfl]
                    fperm)
              · ftactic => exact hJ13 h2 m4 pkg4

private theorem phase4_large_del {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {v132 : Val i32} {b126 : Val i64}
    {bk bk2_nat : Nat} {R : Mem 64 → Prop} (J10 : Cont [i64])
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec)
    (pkg : Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs m)
    (hnb : (v132 &&& 0x80000000#32) = 0#32)
    (hro : FactorRowRefOk h.cur_vars.toNat h.max_vars.toNat h.arena_len.toNat vs.arena v132)
    (hJ10 : ∀ h' vs' m' gd', Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h' vs' m' →
      vs'.scratch_buf = vs.scratch_buf → J10 (gd', ()) m') :
    wp Γ Q X (phase4LargeDelExpr hp h.flags h.arena v132 b126 J10) m := by
  unfold phase4LargeDelExpr
  rcases factorRowRefOk_large_props pkg.st hro hnb with ⟨hcref, hcr_bd, hc2_lt, hlits⟩
  have hm := pkg.mem; dsimp only [CommitMem] at hm
  have hc2_eq : (BitVec.setWidth 64 v132 + 2#64).toNat = v132.toNat + 2 := by
    have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, h2,
      Nat.mod_eq_of_lt (Nat.lt_trans v132.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right v132.isLt 2) (by decide))
  sym => fsteps_nogrp; ftactic =>
      have hm_a := commitMem_to_arrSet rfl (fun _ _ _ => rfl) pkg.mem
      have hc2_len : arenaClauseSize vs.arena v132.toNat = vs.arena[v132.toNat + 2].toNat := by
        dsimp only [arenaClauseSize]; rw [List.getElem?_eq_getElem hc2_lt, Option.getD_some]
      refine phase4_unwatch_large pkg.st hm_a hUnwatch (cref := v132)
        (len := vs.arena[v132.toNat + 2]) (by rw [← hc2_len]; exact hcr_bd)
        (by rw [← hc2_len]; exact hlits) fun h1 vs1 m1 st1 hwu h1a h1r h1sb hm1 => ?_
      rcases hwu with ⟨wu', rfl⟩
      have h1fl : (h.set_wusable wu').flags = h.flags := by cases h; rfl
      have h1ar : (h.set_wusable wu').arena = h.arena := by cases h; rfl
      have hcr_bd1 : v132.toNat < vs1.arena.length := by rw [h1a]; omega
      have hcomm1 : FactorBvaCommittedOk (h.set_wusable wu') vs1 bk :=
        factorBvaCommittedOk_of_pres pkg.comm rfl rfl rfl rfl rfl h1sb h1a
      have hm1' := commitMem_of_arrSet hm1
      clear hm hm_a hm1
      refine wp_join_state1 (t := i64) (fun st : BitVec 64 × FullHdr × ArrVals => st.1)
        (fun (_, h', vs') m' => vs'.scratch_buf = vs.scratch_buf ∧
          Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h' vs' m') ?_ ?_
      · intro _ ⟨gd', h', vs'⟩ m' ⟨hsb', pkg'⟩; rw [Blocks.get_here]; dsimp only
        exact hJ10 h' vs' m' gd' pkg' hsb'
      · intro J12 hJ12
        dsimp only [CommitMem] at hm1'; rw [h1ar] at hm1'
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m2 ar' har' hlen' hm_ar'
              have hal1_len : (h.set_wusable wu').arena_len.toNat ≤ vs1.arena.length := by
                have hal1_a := st1.bounds.toDenseHdrBounds.arena_len_le
                have hal1_b : vs1.arena.length = (h.set_wusable wu').arena_cap.toNat :=
                  st1.lens .arena (by decide)
                omega
              have hcmg := commitState_mark_garb st1 (h1a.symm ▸ hcref)
                (h.set_wusable wu').arena_garbage
              have hcomm2 := factorBvaCommittedOk_markGarb st1.wit.arena hal1_len (h1a.symm ▸ hcref)
                hcmg.2 hcomm1 (h.set_wusable wu').arena_garbage
              have hsb2 : (vs1.set .arena ar').scratch_buf = vs.scratch_buf := h1sb
              have h524 : (0x80000#32 : BitVec 32) = 524288#32 := by decide
              have har_get : vs1.arena[v132.toNat]?.getD 0#32 = vs1.arena[v132.toNat] := by
                rw [List.getElem?_eq_getElem hcr_bd1, Option.getD_some]
              have har_eq : ar' = vs1.arena.set v132.toNat
                  (arenaHdr vs1.arena v132.toNat ||| 524288#32) := by
                rw [har', h524]; unfold arenaHdr; rw [har_get]
              refine phase4_mg_fin (m := m2) (h := h.set_wusable wu') (vs := vs1) (ar' := ar')
                (fun hm2 => ?_) (by rw [h1ar]; fperm hm_ar')
              rw [har_eq] at hm2 hsb2
              have hst_mg : CommitState F0 F_cur h0 vs0 (h.set_wusable wu')
                  (vs1.set .arena (vs1.arena.set v132.toNat
                    (arenaHdr vs1.arena v132.toNat ||| 524288#32))) := by
                simpa only [FullHdr.set_arena_garbage] using hcmg.1
              refine wp_join_state0 (α := FullHdr) (fun h2 m2 =>
                Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h2
                  (vs1.set .arena (vs1.arena.set v132.toNat
                    (arenaHdr vs1.arena v132.toNat ||| 524288#32))) m2) ?_ ?_
              · intro _ h2 m2 pkg2; rw [Blocks.get_here]; try dsimp only
                sym => fsteps_nogrp; ftactic => exact hJ12 (_, h2, _) m2 ⟨hsb2, pkg2⟩
              · intro J13 hJ13; dsimp only [CommitMem] at hm2
                have hgab : (h.set_wusable wu').set_arena_garbage
                    (h.set_wusable wu').arena_garbage = h.set_wusable wu' := by cases h; rfl
                rw [hgab] at hm2
                clear hm_ar' hm1'
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let h2 := (h.set_wusable wu').set_num_irred
                        ((h.set_wusable wu').num_irred - 1#64)
                      refine epilogue_hdr_fin (h' := h2) rfl (fun hm3 =>
                        hJ13 h2 _ ⟨commitState_set_num_irred hst_mg _, pkg.hcv,
                          factorBvaCommittedOk_of_pres hcomm2 rfl rfl rfl rfl rfl rfl rfl,
                          fun r hr => by rw [hsb2]; exact pkg.hqn r hr, hm3⟩)
                        (by
                          dsimp only [CommitMem, h2]
                          rw [ArrSet.congr_hdr (h := (h.set_wusable wu').set_num_irred
                            ((h.set_wusable wu').num_irred - 1#64)) (h' := h.set_wusable wu') rfl]
                          rename_i pk_h _ hm'; rw [pk_h] at hm'; fperm hm')
                  · ftactic =>
                      exact hJ13 _ m2 ⟨hst_mg, pkg.hcv, hcomm2,
                        fun r hr => by rw [hsb2]; exact pkg.hqn r hr, hm2⟩
          · ftactic =>
              exact hJ12 (b126, h.set_wusable wu', vs1) m1
                ⟨h1sb, st1, pkg.hcv, hcomm1, fun r hr => by rw [h1sb]; exact pkg.hqn r hr, hm1'⟩

private theorem phase3_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F0_cur F1_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {sc bk32 bk2 : Val i32} {bk bump : Nat}
    {R : Mem 64 → Prop} {cont : Expr Val Cont rs}
    (hm0 : FactorBvaMatrixInv F0_cur h0 vs0 (bk + 1) bump)
    (hlay0 : FactorBvaLayout h0 vs0 (bk + 1))
    (hAr0 : ArenaClausesInv F0_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hNd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (h0_ar : h0.arena_len.toNat ≤ vs0.arena.length)
    (hsc_eq : sc = BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat))
    (hbk_eq : bk32 = BitVec.ofNat 32 bk)
    (hbk2_eq : bk2 = vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32)
    (st : CommitState F0 F1_cur h0 vs0 h vs)
    (hcv : h.cur_vars.toNat = h0.cur_vars.toNat + 1)
    (hrsz : h.res_sz = BitVec.ofNat 64 bk)
    (hpfx : ∀ i < h0.arena_len.toNat, vs.arena[i]? = vs0.arena[i]?)
    (hsb : vs.scratch_buf = vs0.scratch_buf)
    (hm : CommitMem hp h h vs vs R m)
    (hcont : ∀ vs' m', Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R h vs' m' →
      vs'.arena = vs.arena → wp Γ Q X cont m') :
    wp Γ Q X (phase3Expr h.scratch_buf sc bk32 bk2 cont) m := by
  have hsc_lt : factorStepsCap h0.scratch_cap.toNat < 2 ^ 32 := by
    have h4 := hm0.2.2.2.1; have hb := hm0.2.2.2.2.1
    have hlt := st.bounds.scratch_cap_lt; have hsc0 := commitHdrRel_scratch_cap st.rel
    simp only [Ref.dimacsBound] at hlt; rw [hsc0] at hlt; omega
  have hsc_toNat : sc.toNat = factorStepsCap h0.scratch_cap.toNat := by
    rw [hsc_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsc_lt]
  have hbk_lt32 : bk < 2 ^ 32 := Nat.lt_trans hm0.2.2.1 hsc_lt
  have hbk_toNat : bk32.toNat = bk := by
    rw [hbk_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbk_lt32]
  have hscap_eq : h.scratch_cap.toNat = h0.scratch_cap.toNat :=
    congrArg BitVec.toNat (commitHdrRel_scratch_cap st.rel)
  have hscap_lt32 : h0.scratch_cap.toNat < 2 ^ 32 := by
    have hlt := st.bounds.scratch_cap_lt; simp only [Ref.dimacsBound] at hlt; rw [hscap_eq] at hlt
    omega
  have hsb0_len : vs0.scratch_buf.length = h0.scratch_cap.toNat := by
    have hsl := st.lens .scratch_buf (by decide)
    dsimp only [expectedArrLen, ArrVals.get] at hsl; rw [hsb, hscap_eq] at hsl; exact hsl
  have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
    have hal_a := st.bounds.toDenseHdrBounds.arena_len_le
    have hal_b : vs.arena.length = h.arena_cap.toNat := st.lens .arena (by decide)
    omega
  have hal_props : ∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      r ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        arenaClauseSize vs.arena r = arenaClauseSize vs0.arena r ∧
        arenaClauseLits vs.arena r = arenaClauseLits vs0.arena r := fun r hr => by
    have hp := arenaClauseProps_of_prefix_eq hAr0 hr h0_ar (Nat.le_trans st.al_le hal_len) hpfx
    exact ⟨st.refs_mono r hr, hp.1, hp.2⟩
  have hinv0 := phase3Inv_of_bvaMatrix hm0 hlay0 hAr0 hNd0 h0_ar hsb0_len hm0.2.2.1
    st.cv_le st.bounds.toDenseHdrBounds.cur_vars_le hal_props
  dsimp only at hinv0
  have hbk2_n : (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat =
      bk2.toNat := by rw [hbk2_eq]
  rw [hbk2_n, ← hsc_toNat, ← hbk_toNat, ← hsb] at hinv0
  have hm_sb := hm; dsimp only [CommitMem] at hm_sb
  have hm_sb' : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ (Eq (h.At hp) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      ArrSet h commitRestArrs vs ⋆ R)) m := fperm% hm_sb
  refine phase3 hm_sb' hinv0 hscap_lt32 fun sb' m' hinv' hm' => ?_
  have hsb'_len : sb'.length = vs.scratch_buf.length := by
    have ha := hinv'.sb_len; have hsl : vs.scratch_buf.length = h.scratch_cap.toNat :=
      st.lens .scratch_buf (by decide)
    omega
  have st' := commitState_set_scratch_buf st hsb'_len
  have hinv_c := hinv'
  rw [hsc_toNat, hbk_toNat, ← hscap_eq] at hinv_c
  have hpc := phase3Inv_to_committed (vs := vs.set .scratch_buf sb') hinv_c hrsz
  exact hcont (vs.set .scratch_buf sb') m'
    ⟨st', hcv, hpc.1, fun r hr => by rw [← hscap_eq]; exact hpc.2 r hr,
      commitMem_set_sb_mem hm'⟩ rfl

private theorem phase4_inner_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F1_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {sc bk2 r1 v120 v124 : Val i32} {gd : Val i64}
    {bk : Nat} {R : Mem 64 → Prop} (J8 : Cont [i32, i64, i32])
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec)
    (hsc_toNat : sc.toNat = factorStepsCap h0.scratch_cap.toNat)
    (hr1_le : r1.toNat ≤ bk)
    (hv120 : v120 = vs.scratch_buf[sc.toNat + r1.toNat]?.getD 0#32)
    (hv124 : v124 = vs.scratch_buf[r1.toNat]?.getD 0#32)
    (pkg : Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R h vs m)
    (hJ8 : ∀ q' gd' h' vs' m', Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R h' vs' m' →
      vs'.scratch_buf = vs.scratch_buf → J8 (q', gd', r1, ()) m') :
    wp Γ Q X (.group (sig := [[i32, i64]]) (fun J9 => .cons (fun b125 =>
      cwB (.cmp .ult i32) (.var b125.1) (.var bk2) fun v127 => .jnz (.var v127)
        (cwB (.add i32) (.var v120) (.var b125.1) fun v128 => cwZIdx32 h.scratch_buf v128
          fun v132 =>
         .group (sig := [[i64]]) (fun _J10 => .cons (fun b133 =>
           cwB (.add i32) (.var b125.1) (.imm 1#32) fun v134 =>
           .jump J9.1 (.var v134, .var b133.1, ())) .nil)
           (fun J10 => cwB (.and i32) (.var v132) (.imm 0x80000000#32) fun v133 =>
             cwB (.cmp .ne i32) (.var v133) (.imm 0#32) fun v134 =>
             .jnz (.var v134) (phase4BinDelExpr hp h.flags v124 v132 b125.2.1 J10.1)
               (phase4LargeDelExpr hp h.flags h.arena v132 b125.2.1 J10.1)))
        (.jump J8 (.var b125.1, .var b125.2.1, .var r1, ()))) .nil)
      fun J9 => .jump J9.1 (.imm 0#32, .var gd, ())) m := by
  have hUwArr := factorUnwatchLargeArr_of_spec factorCommitArrs hUnwatch
  have hr0 := hdr_rel_ptrs pkg.st.rel
  refine wp_while_state (fun st : BitVec 32 × BitVec 64 × FullHdr × ArrVals =>
      (st.1, st.2.1, ())) (fun st => bk2.toNat - st.1.toNat) (fun (q, _, h1, vs1) m1 =>
      q.toNat ≤ bk2.toNat ∧ vs1.scratch_buf = vs.scratch_buf ∧
      Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R h1 vs1 m1)
    (fun J9 hJ9 => hJ9 (0#32, gd, h, vs) m ⟨Nat.zero_le _, rfl, pkg⟩) ?_
  intro L ⟨q, gd1, h1, vs1⟩ m1 ⟨hq_le, hsb1, pkg1⟩ hL
  rw [Blocks.get_here]; try dsimp only
  refine wp_ult32_jnz q bk2 _ _ (fun hlt => ?_) (fun _ =>
    hJ8 q gd1 h1 vs1 m1 pkg1 hsb1)
  have hlt_n : q.toNat < bk2.toNat := by omega
  have h1r := hdr_rel_ptrs pkg1.st.rel
  have h1fl : h.flags = h1.flags := hr0.2.2.2.2.2.2.1.trans h1r.2.2.2.2.2.2.1.symm
  have h1ar : h.arena = h1.arena := hr0.2.2.1.trans h1r.2.2.1.symm
  have h1sb : h.scratch_buf = h1.scratch_buf :=
    hr0.2.2.2.2.2.2.2.2.trans h1r.2.2.2.2.2.2.2.2.symm
  have h1sc_eq : factorStepsCap h1.scratch_cap.toNat = factorStepsCap h0.scratch_cap.toNat := by
    rw [commitHdrRel_scratch_cap pkg1.st.rel]
  have hcom := pkg1.comm.2.2 r1.toNat hr1_le
  have hq_eq : (vs1.scratch_buf[2 * factorStepsCap h1.scratch_cap.toNat + r1.toNat]?.getD
      0#32).toNat = bk2.toNat := by
    have hqn_r := pkg1.hqn r1.toNat hr1_le; rw [h1sc_eq]
    exact hqn_r
  have hro_eq : (vs1.scratch_buf[factorStepsCap h1.scratch_cap.toNat + r1.toNat]?.getD 0#32) =
      v120 := by rw [h1sc_eq, ← hsc_toNat, hsb1, ← hv120]
  have hv124_eq : vs1.scratch_buf[r1.toNat]?.getD 0#32 = v124 := by rw [hsb1, ← hv124]
  have hv124_lt : v124.toNat < 2 * h1.cur_vars.toNat := by rw [← hv124_eq]; exact hcom.1
  have hro_bd : v120.toNat + bk2.toNat ≤ h1.scratch_cap.toNat := by
    have := hcom.2.1; rw [hro_eq, hq_eq] at this; exact this
  have hscap_lt : h1.scratch_cap.toNat < 2 ^ 32 := by
    have hlt' := pkg1.st.bounds.scratch_cap_lt; simp only [Ref.dimacsBound] at hlt'; omega
  have hqi : (v120 + q).toNat = v120.toNat + q.toNat := by
    rw [BitVec.toNat_add]; change (v120.toNat + q.toNat) % 2 ^ 32 = v120.toNat + q.toNat
    exact Nat.mod_eq_of_lt (by omega)
  have hsb1_len : vs1.scratch_buf.length = h1.scratch_cap.toNat :=
    pkg1.st.lens .scratch_buf (by decide)
  have hqi_len : (v120 + q).toNat < vs1.scratch_buf.length := by rw [hsb1_len]; omega
  let v132 := vs1.scratch_buf[(v120 + q).toNat]?.getD 0#32
  have hro_v132 : FactorRowRefOk h1.cur_vars.toNat h1.max_vars.toNat h1.arena_len.toNat
      vs1.arena v132 := by
    have := hcom.2.2 q.toNat (by rw [hq_eq]; exact hlt_n)
    rw [hro_eq, ← hqi] at this; exact this
  have hm1 := pkg1.mem; dsimp only [CommitMem] at hm1
  rw [h1sb]
  sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (t := i64) (fun st : BitVec 64 × FullHdr × ArrVals => st.1)
        (fun (_, h2, vs2) m2 => vs2.scratch_buf = vs.scratch_buf ∧
          Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R h2 vs2 m2) ?_ ?_
      · intro _ ⟨gd2, h2, vs2⟩ m2 ⟨hsb2, pkg2⟩; rw [Blocks.get_here]; try dsimp only
        have hinc : (q + 1#32).toNat = q.toNat + 1 := by
          rw [BitVec.toNat_add]; change (q.toNat + 1) % 2 ^ 32 = q.toNat + 1
          exact Nat.mod_eq_of_lt (by have := bk2.isLt; omega)
        have hq_le' : (q + 1#32).toNat ≤ bk2.toNat := by rw [hinc]; omega
        have hlt' : bk2.toNat - (q + 1#32).toNat < bk2.toNat - q.toNat := by
          rw [hinc]; omega
        refine wp_add32_jump (ts := [i32, i64]) q 1#32 L
          (fun q' => (Arg.var q', Arg.var gd2, ())) ?_
        exact hL (q + 1#32, gd2, h2, vs2) m2 hlt' ⟨hq_le', hsb2, pkg2⟩
      · intro J10 hJ10
        have hv132_eq : vs1.scratch_buf[v120.toNat + q.toNat] = v132 := by
          show vs1.scratch_buf[v120.toNat + q.toNat] = vs1.scratch_buf[(v120 + q).toNat]?.getD 0#32
          rw [hqi, List.getElem?_eq_getElem (by rw [← hqi]; exact hqi_len), Option.getD_some]
        rw [hv132_eq]
        refine wp_hi_bit_jnz v132 _ _ (fun hbin => ?_) (fun hnb => ?_)
        · rw [h1fl]
          exact phase4_bin_del J10 hUwArr pkg1 hv124_lt hbin hro_v132
            fun h2 vs2 m2 pkg2 hsb2 => hJ10 (gd1, h2, vs2) m2 ⟨hsb1 ▸ hsb2, pkg2⟩
        · rw [h1fl, h1ar]
          exact phase4_large_del J10 hUnwatch pkg1 hnb hro_v132
            fun h2 vs2 m2 gd2 pkg2 hsb2 => hJ10 (gd2, h2, vs2) m2 ⟨hsb1 ▸ hsb2, pkg2⟩

private theorem phase34 {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F0_cur F1_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp ws_p fl_p ar_p sb_p rep_p : Val i64}
    {sc bk32 bk2 fvLit0 bk1 idx : Val i32} {defr ok : Val Ty.bool} {gd id : Val i64}
    {bk bump : Nat} {R : Mem 64 → Prop}
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec)
    (hm0 : FactorBvaMatrixInv F0_cur h0 vs0 (bk + 1) bump)
    (hlay0 : FactorBvaLayout h0 vs0 (bk + 1))
    (hAr0 : ArenaClausesInv F0_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hNd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (h0_ar : h0.arena_len.toNat ≤ vs0.arena.length)
    (hws : ws_p = h0.wsort) (hfl : fl_p = h0.flags) (har : ar_p = h0.arena)
    (hsb_p : sb_p = h0.scratch_buf) (hrep : rep_p = h0.repr)
    (hsc_eq : sc = BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat))
    (hbk_eq : bk32 = BitVec.ofNat 32 bk)
    (hbk2_eq : bk2 = vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32)
    (_hbk1_eq : bk1 = bk32 + 1#32) (hfv_lit : fvLit0.toNat = 2 * h0.cur_vars.toNat)
    (st : CommitState F0 F1_cur h0 vs0 h vs)
    (hcv : h.cur_vars.toNat = h0.cur_vars.toNat + 1)
    (hrsz : h.res_sz = BitVec.ofNat 64 bk)
    (hpfx : ∀ i < h0.arena_len.toNat, vs.arena[i]? = vs0.arena[i]?)
    (hsb : vs.scratch_buf = vs0.scratch_buf)
    (hm : CommitMem hp h h vs vs R m)
    (hQ : ∀ (ok' : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorCommitHdr h0 cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
        inc' oom' bva' rsz';
      FactorHdrBounds h' → ArrLensOk h' factorCommitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → h'.dense_mode ≠ 0#64 →
      h0.cur_vars.toNat ≤ h'.cur_vars.toNat → h0.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h0.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (ok' = true → h'.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧
        FactorBvaCommittedOk h' vs' bk32.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (ok', ()) m') :
    wp Γ Q X (phase34Expr hp ws_p fl_p ar_p sb_p rep_p sc bk32 bk2 fvLit0 bk1 idx defr ok gd id)
      m := by
  have hr0 := hdr_rel_ptrs st.rel
  unfold phase34Expr; rw [wp_jnz]; refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [hsb_p, hr0.2.2.2.2.2.2.2.2.symm]
    refine phase3_step hm0 hlay0 hAr0 hNd0 h0_ar hsc_eq hbk_eq hbk2_eq st hcv hrsz hpfx hsb hm
      fun vs_p3 m_p3 pkg_p3 _ => ?_
    unfold phase4OuterExpr
    have h4 := hm0.2.2.2.1; have hb := hm0.2.2.2.2.1
    have hlt0 : h0.scratch_cap.toNat < 2 * 268435456 := by
      have hlt := st.bounds.scratch_cap_lt; have hsc0 := commitHdrRel_scratch_cap st.rel
      simp only [Ref.dimacsBound] at hlt; rw [hsc0] at hlt; exact hlt
    have hsc_lt : factorStepsCap h0.scratch_cap.toNat < 2 ^ 32 := by omega
    have hsc_toNat : sc.toNat = factorStepsCap h0.scratch_cap.toNat := by
      rw [hsc_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsc_lt]
    have hbk_lt := hm0.2.2.1
    have hbk_lt32 : bk < 2 ^ 32 := Nat.lt_trans hbk_lt hsc_lt
    have hbk_toNat : bk32.toNat = bk := by
      rw [hbk_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbk_lt32]
    have h1_32 : (1#32 : BitVec 32).toNat = 1 := rfl
    have hbk1_toNat : (bk32 + 1#32).toNat = bk + 1 := by
      rw [BitVec.toNat_add, hbk_toNat, h1_32]; exact Nat.mod_eq_of_lt (by omega)
    have hm_a := pkg_p3.mem
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_state (fun st : BitVec 32 × BitVec 64 × BitVec 32 × FullHdr × ArrVals =>
          (st.1, st.2.1, st.2.2.1, ())) (fun st => st.2.2.1.toNat) (fun (_, _, cur, h1, vs1) m1 =>
          cur.toNat ≤ bk + 1 ∧ Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R h1 vs1 m1)
        (fun J8 hJ8 => hJ8 (idx, gd, bk32 + 1#32, h, vs_p3) m_p3
          ⟨by rw [hbk1_toNat]; exact Nat.le_refl _, pkg_p3⟩) ?_
      intro L8 ⟨_, gd1, cur, h1, vs1⟩ m1 ⟨hcur_le, pkg1⟩ hL8
      rw [Blocks.get_here]; try dsimp only
      have h1r := hdr_rel_ptrs pkg1.st.rel
      have h1sb : sb_p = h1.scratch_buf := hsb_p.trans h1r.2.2.2.2.2.2.2.2.symm
      have h1fl : fl_p = h1.flags := hfl.trans h1r.2.2.2.2.2.2.1.symm
      have h1ar : ar_p = h1.arena := har.trans h1r.2.2.1.symm
      by_cases hcur_pos : 0 < cur.toNat
      · have hugt : (0#32 : BitVec 32) < cur := by simp [BitVec.lt_def]; exact hcur_pos
        have hr1_toNat : (cur - 1#32).toNat = cur.toNat - 1 := by
          rw [BitVec.toNat_sub]; simp; omega
        have hr1_le : (cur - 1#32).toNat ≤ bk := by omega
        have h1sc_eq : h1.scratch_cap.toNat = h0.scratch_cap.toNat :=
          congrArg BitVec.toNat (commitHdrRel_scratch_cap pkg1.st.rel)
        have h1sb_len : vs1.scratch_buf.length = h1.scratch_cap.toNat :=
          pkg1.st.lens .scratch_buf (by decide)
        have hro_lt_sc : (sc + (cur - 1#32)).toNat = sc.toNat + (cur - 1#32).toNat := by
          rw [BitVec.toNat_add, hsc_toNat]
          exact Nat.mod_eq_of_lt (by omega)
        have hro_len : (sc + (cur - 1#32)).toNat < vs1.scratch_buf.length := by
          rw [h1sb_len, hro_lt_sc, hsc_toNat, h1sc_eq]; omega
        have hr1_len : (cur - 1#32).toNat < vs1.scratch_buf.length := by
          rw [h1sb_len, h1sc_eq]; omega
        have h1sb' : h.scratch_buf = h1.scratch_buf :=
          hr0.2.2.2.2.2.2.2.2.trans h1r.2.2.2.2.2.2.2.2.symm
        have hm1d := pkg1.mem; dsimp only [CommitMem] at hm1d
        try simp only [h1sb']
        sym => fsteps_nogrp; ftactic =>
            rw [h1fl, h1ar]
            refine phase4_inner_loop L8 hUnwatch hsc_toNat hr1_le
              (by dsimp only
                  rw [List.getElem?_eq_getElem (by rw [← hro_lt_sc]; exact hro_len),
                    Option.getD_some]
                  simp only [hr1_toNat])
              (by dsimp only
                  rw [List.getElem?_eq_getElem hr1_len, Option.getD_some]
                  simp only [hr1_toNat])
              pkg1 fun q' gd' h2 vs2 m2 pkg2 _ =>
              hL8 (q', gd', cur - 1#32, h2, vs2) m2 (by dsimp only; rw [hr1_toNat]; omega)
                ⟨by rw [hr1_toNat]; omega, pkg2⟩
      · have hc0 : cur.ult 0#32 = false := by simp [BitVec.ult]
        have hcz : (0#32 < cur) = false := by simp [BitVec.lt_def]; omega
        sym => fsteps_nogrp; ftactic =>
            have h1ws : ws_p = h1.wsort := hws.trans h1r.2.2.2.2.2.1.symm
            refine epilogue_common_step h1ws hFill pkg1.st pkg1.mem
              fun h2 vs2 m2 st2 hmv2 hcv2 hal2 hsc2 hrsz2 hrep2 ha2 hsb2 _hm2_rep hm2 => ?_
            have h2comm : FactorBvaCommittedOk h2 vs2 bk :=
              factorBvaCommittedOk_of_pres pkg1.comm hmv2 hcv2 hal2 hsc2 hrsz2 hsb2 ha2
            have h2cv : h2.cur_vars.toNat = h0.cur_vars.toNat + 1 := by rw [hcv2, pkg1.hcv]
            simp only [hrep.trans h1r.2.2.2.2.2.2.2.1.symm, ← hrep2]
            exact epilogue_ret_true st2 hm2 h2comm h2cv hbk_toNat hfv_lit hQ
  · refine epilogue_common_step (ws_p := ws_p)
      (hws.trans hr0.2.2.2.2.2.1.symm) hFill st hm
      fun h1 vs1 m1 st1 _ _ _ _ _ _ _ _ _ hm1 => ?_
    rw [wp_ret]
    exact commitState_to_Q st1 false (fun h => absurd h Bool.false_ne_true)
      (commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm1) hQ

private theorem arrSet_commitRest_set_repr_wsort (h : FullHdr) (vs : ArrVals)
    (rp ws : List (BitVec 32)) :
    ArrSet h commitRestArrs ((vs.set .repr rp).set .wsort ws) =
      ArrSet h commitRestArrs vs := by
  simp only [commitRestArrs, factorCommitArrs, commitActiveArrs, List.filter]; rfl

private noncomputable def commitInitAndStoresExpr (hp ws_p : Val i64)
    (cont : Val i64 → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  cwFld hp 776#64 fun fv64 => cwU (.trunc 64 32) (.var fv64) fun fv =>
  cwFld hp 776#64 fun cv64 => cwB (.add i64) (.var cv64) (.imm 1#64) fun cv1 =>
  cwSetFld hp 776#64 (.var cv1)
    (.call (as := [i64, i32]) (bs := []) "kissat_init_fresh_variable"
      (.var hp, .var fv, ()) fun _ =>
    cwFld hp 816#64 fun deg =>
    cwB (.shl i32) (.var fv) (.imm 1#32) fun f0 =>
    cwZIdx32Ptr deg f0 fun p0 => .store (.imm (t := i32) 0#32) (.var p0)
    (cwB (.shl i32) (.var fv) (.imm 1#32) fun f1 =>
     cwB (.or i32) (.var f1) (.imm 1#32) fun f1o =>
     cwZIdx32Ptr deg f1o fun p1 => .store (.imm (t := i32) 0#32) (.var p1)
     (cwB (.shl i32) (.var fv) (.imm 1#32) fun f2 =>
      cwZIdx32Ptr ws_p f2 fun p2 => .store (.imm (t := i32) 0#32) (.var p2)
      (cwB (.shl i32) (.var fv) (.imm 1#32) fun f3 =>
       cwB (.or i32) (.var f3) (.imm 1#32) fun f3o =>
       cwZIdx32Ptr ws_p f3o fun p3 => .store (.imm (t := i32) 0#32) (.var p3)
       (.let_ { sig := [i32, i32], code := .shl i32, args := (.var fv, .imm 1#32, ()) }
         fun p => cwFld hp 136#64 fun tmp => cwFld hp 64#64 fun vals =>
         cwFld hp 120#64 fun wstk => cont deg p tmp vals wstk)))))

private theorem commit_init_hdr_carve {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {m5 : Mem 64} {hp : Val i64} {h1 : FullHdr} {R_hdr : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont [Ty.bool]}
    (hm : (Eq (h1.At hp) ⋆ R_hdr) m5)
    (hk : ∀ m5', (Eq ((h1.set_cur_vars (h1.cur_vars + 1#64)).At hp) ⋆ R_hdr) m5' →
      wp Γ Q X (k (BitVec.setWidth 32 h1.cur_vars)) m5') :
    wp Γ Q X (cwFld hp 776#64 fun fv64 => cwU (.trunc 64 32) (.var fv64) fun fv =>
      cwFld hp 776#64 fun cv64 => cwB (.add i64) (.var cv64) (.imm 1#64) fun cv1 =>
      cwSetFld hp 776#64 (.var cv1) (k fv)) m5 := by
  sym => fsteps_nogrp; ftactic => refine hk _ ?_; fperm

private theorem commit_init_stores_carve {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {m6 : Mem 64} {hp ws_p : Val i64} {h2 : FullHdr} {fv : Val i32} {cv0 : Nat}
    {rep ws : List (BitVec 32)} {R_rw : Mem 64 → Prop}
    {cont : Val i64 → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Expr Val Cont [Ty.bool]}
    (heven : (fv <<< (1 : Nat)).toNat = 2 * cv0)
    (hodd : ((fv <<< (1 : Nat)) ||| 1#32).toNat = 2 * cv0 + 1)
    (hrep : 2 * cv0 + 1 < rep.length) (hws : 2 * cv0 + 1 < ws.length)
    (hm : (Eq (h2.At hp) ⋆ array (t := i32) h2.repr rep ⋆ array (t := i32) ws_p ws ⋆ R_rw) m6)
    (hk : ∀ (rep' ws' : List (BitVec 32)) (m7 : Mem 64),
      rep' = (rep.set (2 * cv0) 0#32).set (2 * cv0 + 1) 0#32 →
      ws' = (ws.set (2 * cv0) 0#32).set (2 * cv0 + 1) 0#32 →
      (Eq (h2.At hp) ⋆ array (t := i32) h2.repr rep' ⋆ array (t := i32) ws_p ws' ⋆ R_rw) m7 →
      wp Γ Q X (cont h2.repr (fv <<< 1#32, ()) h2.tmp_lits h2.values h2.watch_stk) m7) :
    wp Γ Q X (cwFld hp 816#64 fun deg =>
      cwB (.shl i32) (.var fv) (.imm 1#32) fun f0 =>
      cwZIdx32Ptr deg f0 fun p0 => .store (.imm (t := i32) 0#32) (.var p0)
      (cwB (.shl i32) (.var fv) (.imm 1#32) fun f1 =>
       cwB (.or i32) (.var f1) (.imm 1#32) fun f1o =>
       cwZIdx32Ptr deg f1o fun p1 => .store (.imm (t := i32) 0#32) (.var p1)
       (cwB (.shl i32) (.var fv) (.imm 1#32) fun f2 =>
        cwZIdx32Ptr ws_p f2 fun p2 => .store (.imm (t := i32) 0#32) (.var p2)
        (cwB (.shl i32) (.var fv) (.imm 1#32) fun f3 =>
         cwB (.or i32) (.var f3) (.imm 1#32) fun f3o =>
         cwZIdx32Ptr ws_p f3o fun p3 => .store (.imm (t := i32) 0#32) (.var p3)
         (.let_ { sig := [i32, i32], code := .shl i32, args := (.var fv, .imm 1#32, ()) }
           fun p => cwFld hp 136#64 fun tmp => cwFld hp 64#64 fun vals =>
           cwFld hp 120#64 fun wstk => cont deg p tmp vals wstk))))) m6 := by
  have he64 : (BitVec.setWidth 64 (fv <<< (1 : Nat))).toNat = 2 * cv0 := by
    rw [BitVec.toNat_setWidth, heven, Nat.mod_eq_of_lt (by have := fv.isLt; omega)]
  have ho64 : (BitVec.setWidth 64 ((fv <<< (1 : Nat)) ||| 1#32)).toNat = 2 * cv0 + 1 := by
    rw [BitVec.toNat_setWidth, hodd, Nat.mod_eq_of_lt (by have := fv.isLt; omega)]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pk3 hpk3 _ _ _ pk2 hpk2 _ _ _ pk1 hpk1 _ _ m7 pk0 hpk0 _ hm7
      have hev_mod : 2 * fv.toNat % 2 ^ 32 = 2 * cv0 := by
        simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at heven; omega
      exact hk pk2 pk0 m7 (by rw [hpk2, hpk3, hev_mod, hodd])
        (by rw [hpk0, hpk1, hev_mod, hodd]) (fperm% hm7)

private theorem commit_init_and_stores_step {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {m5 : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur F1_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {hp ws_p : Val i64} {R : Mem 64 → Prop}
    (hInitFresh : Γ.Has "kissat_init_fresh_variable" Internal.kissatInitFreshVariableSpec)
    (hc1 : CommitState F0 F_cur h0 vs0 h1 vs1) (hcv1 : h1.cur_vars = h0.cur_vars)
    (hcv_lt0 : h0.cur_vars.toNat < h0.max_vars.toNat) (hws_eq : h0.wsort = ws_p)
    (hext : Ref.ExtUnsatSound F0 (h0.cur_vars.toNat + 1) F1_cur)
    (hent : (Ref.cnfOfClauses F1_cur).Entails (Ref.cnfOfClauses F_cur))
    (hm5 : CommitMem hp h1 h1 vs1 vs1 R m5)
    (cont : Val i64 → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Expr Val Cont [Ty.bool])
    (hcont : ∀ (fvLit : Val i32) (h2 : FullHdr) (vs3 : ArrVals) (m3 : Mem 64),
      CommitState F0 F1_cur h0 vs0 h2 vs3 → fvLit.toNat = 2 * h0.cur_vars.toNat →
      h2.cur_vars.toNat = h0.cur_vars.toNat + 1 → h2.arena_len = h1.arena_len →
      h2.res_sz = h1.res_sz → vs3.arena = vs1.arena → vs3.scratch_buf = vs1.scratch_buf →
      CommitMem hp h2 h2 vs3 vs3 R m3 →
      wp Γ Q X (cont h0.repr (fvLit, ()) h0.tmp_lits h0.values h0.watch_stk) m3) :
    wp Γ Q X (commitInitAndStoresExpr hp ws_p cont) m5 := by
  unfold commitInitAndStoresExpr
  have h1r := hdr_rel_ptrs hc1.rel
  dsimp only [CommitMem] at hm5
  have hcv_lt1 : h1.cur_vars.toNat < h1.max_vars.toNat := by
    rw [hcv1, commitHdrRel_max_vars hc1.rel]; exact hcv_lt0
  have hmv_lt1 := factorHdrBounds_max_vars_lt32 hc1.bounds
  have hcv_lt32 : h1.cur_vars.toNat < 2 ^ 32 := by omega
  have hfv_toNat : (BitVec.setWidth 32 h1.cur_vars).toNat = h0.cur_vars.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hcv_lt32, hcv1]
  have hcv1_lt64 : h0.cur_vars.toNat + 1 < 2 ^ 64 := by omega
  have hcv1_toNat : (h1.cur_vars + 1#64).toNat = h0.cur_vars.toNat + 1 := by
    have h1_64 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1_64, hcv1]; exact Nat.mod_eq_of_lt hcv1_lt64
  refine commit_init_hdr_carve (fperm% hm5) fun m5' hm5' => ?_
  let h1c := h1.set_cur_vars (h1.cur_vars + 1#64)
  have hb1c : FactorHdrBounds h1c :=
    factorHdrBounds_set_cur_vars_le hc1.bounds
      (by change h1.cur_vars.toNat ≤ (h1.cur_vars + 1#64).toNat
          rw [hcv1_toNat, hcv1]; omega)
      (by change (h1.cur_vars + 1#64).toNat ≤ h1.max_vars.toNat
          rw [hcv1_toNat]; rw [hcv1] at hcv_lt1; exact hcv_lt1)
  have hlen1c : ArrLensOk h1c factorCommitArrs vs1 :=
    arrLensOk_of_commitRel (commitHdrRel_set_cur_vars (commitHdrRel_refl h1) _)
      hc1.lens (fun _ _ => rfl)
  clear hm5
  have hInitArr := initFreshVarCommit_of_spec hInitFresh
  refine FC.Head.head_wp_call
    (vs := (hp, BitVec.setWidth 32 h1.cur_vars, ())) rfl (hInitArr _ _ _ _ ?_)
  refine ⟨h1c, vs1, R, hb1c, ?_, hlen1c, ?_, ?_⟩
  · change (BitVec.setWidth 32 h1.cur_vars).toNat < (h1.cur_vars + 1#64).toNat
    rw [hfv_toNat, hcv1_toNat]; omega
  · refine commitMem_to_arrSet rfl (fun _ _ _ => rfl)
      (commitMem_set_hdr (h' := h1c) (h := h1) rfl ?_)
    dsimp only [CommitMem]; fperm hm5'
  · intro unass' hl' qf' ql' vs2 m6 h2 hlens2 hpres2 hv0 hv1 hvo hm0_v hmo
      _hlvn hlvo _hrsnn hrso hwv0 hwvo hgu23 hm6
    clear hm5'
    have hfv_eq : (BitVec.setWidth 32 h1.cur_vars).toNat = h1.cur_vars.toNat :=
      hfv_toNat.trans (congrArg BitVec.toNat hcv1.symm)
    simp only [hfv_eq] at hv0 hv1 hvo hm0_v hmo hlvo hrso hwv0 hwvo
    have hc_if := commitState_init_fresh hc1 hcv_lt1 hlens2
      (fun a ha hno => hpres2 a ha hno) hv0 hv1 hvo hm0_v hmo hlvo hrso
      hwv0 hwvo hgu23 (by rw [hcv1]; exact hext) hent
    have h2r := hdr_rel_ptrs hc_if.rel
    have hrep_len : vs2.repr.length = 2 * h2.max_vars.toNat :=
      hc_if.lens .repr (by decide)
    have hws2_len : vs2.wsort.length = 2 * h2.max_vars.toNat :=
      hc_if.lens .wsort (by decide)
    have hm6c := commitMem_of_arrSet hm6; clear hm6
    dsimp only [CommitMem] at hm6c
    have hfv_lt31 : (BitVec.setWidth 32 h1.cur_vars).toNat < 2 ^ 31 := by
      have hm1b : h1.max_vars.toNat < 2 * 268435456 := by
        have := hb1c.toDenseHdrBounds.max_vars_lt
        simp only [Ref.dimacsBound] at this; exact this
      rw [hfv_toNat]; rw [hcv1] at hcv_lt1; omega
    have heven32 : (BitVec.setWidth 32 h1.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
      (bv32_shl1_toNat hfv_lt31).trans (congrArg (2 * ·) hfv_toNat)
    have hodd32 : (BitVec.setWidth 32 h1.cur_vars <<< (1 : Nat) ||| 1#32).toNat =
        2 * h0.cur_vars.toNat + 1 :=
      (bv32_shl1_or1_toNat hfv_lt31).trans (congrArg (fun x => 2 * x + 1) hfv_toNat)
    have hcv0_lt : h0.cur_vars.toNat < h2.max_vars.toNat := by
      rw [← hcv1]; exact hcv_lt1
    have hm_ws : h2.wsort = ws_p := h2r.2.2.2.2.2.1.trans hws_eq
    rw [hm_ws] at hm6c
    refine commit_init_stores_carve (rep := vs2.repr) (ws := vs2.wsort) heven32 hodd32
      (by omega) (by omega) (fperm% hm6c)
      fun repr' wsort' m7 hrep_eq hws_eq' hm7 => ?_
    rw [h2r.1, h2r.2.2.2.1, h2r.2.2.2.2.1, h2r.2.2.2.2.2.2.2.1] at hm7 ⊢
    let vs3 := (vs2.set .repr repr').set .wsort wsort'
    have hc3 := commitState_set_wsort (xs := wsort')
      (commitState_set_repr (xs := repr') hc_if
        (by rw [hrep_eq, List.length_set, List.length_set]))
      (by dsimp only [ArrVals.set]; rw [hws_eq', List.length_set, List.length_set])
    refine hcont _ h2 vs3 m7 hc3 ?_ hcv1_toNat rfl rfl
      (hpres2 .arena (by decide) (by decide))
      (hpres2 .scratch_buf (by decide) (by decide)) ?_
    · change ((BitVec.setWidth 32 h1.cur_vars) <<< 1#32).toNat = 2 * h0.cur_vars.toNat
      rw [bv32_shl1_toNat hfv_lt31, hfv_toNat]
    · dsimp only [CommitMem, vs3]
      rw [arrSet_commitRest_set_repr_wsort]
      dsimp only [ArrVals.set]
      rw [h2r.1, h2r.2.2.2.1, h2r.2.2.2.2.1, h2r.2.2.2.2.2.2.2.1, hm_ws]; fperm hm7

private noncomputable def phase1ReserveExpr (hp ws_p wat : Val i64)
    (cont : Arg Val Ty.bool → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .group (sig := [[]]) (fun _Js5 => .cons (fun _ => .group (sig := [[Ty.bool]])
    (fun _Js6 => .cons (fun defr => .group (sig := [[]]) (fun _Js7 => .cons (fun _ =>
      .group (sig := [[]]) (fun _Js8 => .cons (fun _ => .ret (.imm false, ())) .nil)
        (fun Js8 => .jnz (.var defr.1)
          (cwFld hp 0x308#64 fun cv =>
           .call (as := [i64, i64, i64]) (bs := []) "kissat_fill_u64"
             (.var ws_p, .var cv, .imm 0#64, ()) fun _ => .jump Js8.1 ())
          (.jump Js8.1 ()))) .nil) (fun Js7 =>
      cwFld hp 0x28#64 fun wc => cwFld hp 0x38#64 fun wl =>
      cwB (.cmp .ult i64) (.var wc) (.var wl) fun p3 => .jnz (.var p3) (.jump Js7.1 ())
        (cwFld hp 0x28#64 fun wc2 => cwFld hp 0x38#64 fun wl2 =>
         cwB (.sub i64) (.var wc2) (.var wl2) fun p6 =>
         cwB (.cmp .ult i64) (.var p6) (.var wat) fun p7 =>
         .jnz (.var p7) (.jump Js7.1 ()) (cont (.var defr.1))))) .nil)
    (fun Js6 => cwFld hp 0x1d0#64 fun wu =>
      cwB (.cmp .ugt i64) (.var wu) (.imm 0#64) fun p2 => .jnz (.var p2)
        (.call (as := [i64]) (bs := []) "kissat_defrag_vectors"
           (.var hp, ()) fun _ => .jump Js6.1 (.imm true, ()))
        (.jump Js6.1 (.imm false, ())))) .nil) (fun Js5 =>
    cwFld hp 0x28#64 fun wc => cwFld hp 0x38#64 fun wl =>
    cwB (.cmp .ult i64) (.var wc) (.var wl) fun p3 => .jnz (.var p3) (.jump Js5.1 ())
      (cwFld hp 0x28#64 fun wc2 => cwFld hp 0x38#64 fun wl2 =>
       cwB (.sub i64) (.var wc2) (.var wl2) fun p6 =>
       cwB (.cmp .ult i64) (.var p6) (.var wat) fun p7 =>
       .jnz (.var p7) (.jump Js5.1 ()) (cont (.imm false))))

private noncomputable def commitPhase1CheckExpr (hp : Val i64) (h0 : FullHdr) (aw wat : Val i64)
    (cont : Tup Val [Ty.bool] → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  cwFld hp 776#64 fun cv => cwFld hp 768#64 fun mv =>
  cwB (.cmp .uge i64) (.var cv) (.var mv) fun p0 =>
  .jnz (.var p0) (.ret (.imm false, ()))
    (cwFld hp 32#64 fun ac => cwFld hp 48#64 fun al =>
     cwB (.cmp .ult i64) (.var ac) (.var al) fun p1 =>
     .jnz (.var p1) (.ret (.imm false, ()))
       (cwFld hp 32#64 fun ac2 => cwFld hp 48#64 fun al2 =>
        cwB (.sub i64) (.var ac2) (.var al2) fun diff =>
        cwB (.cmp .ult i64) (.var diff) (.var aw) fun p2 =>
        .jnz (.var p2) (.ret (.imm false, ()))
          (.group (sig := [[Ty.bool]]) (fun _J4 => .cons cont .nil)
            fun J4 => phase1ReserveExpr hp h0.wsort wat
              (fun d => .jump (ts := [Ty.bool]) J4.1 (d, ())))))

private theorem commit_phase1_check_carve {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m4 : Mem 64}
    {h0 : FullHdr} {hp aw wat : Val i64} {R_hdr : Mem 64 → Prop}
    {cont : Tup Val [Ty.bool] → Expr Val Cont [Ty.bool]}
    (hm_hdr : (Eq (h0.At hp) ⋆ R_hdr) m4)
    (hFail : Q (false, ()) m4)
    (hOk : h0.cur_vars.toNat < h0.max_vars.toNat →
      wp Γ Q X (.group (sig := [[Ty.bool]]) (fun _J4 => .cons cont .nil)
        fun J4 => phase1ReserveExpr hp h0.wsort wat
          (fun d => .jump (ts := [Ty.bool]) J4.1 (d, ()))) m4) :
    wp Γ Q X (commitPhase1CheckExpr hp h0 aw wat cont) m4 := by
  unfold commitPhase1CheckExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      apply hOk
      have hc1 : ¬h0.max_vars.toNat ≤ h0.cur_vars.toNat := by assumption
      omega

private theorem commit_phase1_check_step {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m4 : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 vs_w4 : ArrVals}
    {hp aw wat : Val i64} {R : Mem 64 → Prop}
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hc_w4 : CommitState F0 F_cur h0 vs0 h0 vs_w4)
    (hm_w4 : CommitMem hp h0 h0 vs_w4 vs_w4 R m4)
    (hQ_fail : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CommitState F0 F_cur h0 vs0 h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (false, ()) m')
    (cont : Tup Val [Ty.bool] → Expr Val Cont [Ty.bool])
    (hcont : ∀ (defr : Val Ty.bool) (h1 : FullHdr) (vs1 : ArrVals) (m5 : Mem 64),
      CommitState F0 F_cur h0 vs0 h1 vs1 → h1.cur_vars = h0.cur_vars →
      h1.arena_len = h0.arena_len → h1.res_sz = h0.res_sz → vs1.arena = vs_w4.arena →
      vs1.scratch_buf = vs_w4.scratch_buf → CommitMem hp h1 h1 vs1 vs1 R m5 →
      h0.cur_vars.toNat < h0.max_vars.toNat → wp Γ Q X (cont (defr, ())) m5) :
    wp Γ Q X (commitPhase1CheckExpr hp h0 aw wat cont) m4 := by
  have hm_hdr : (Eq (h0.At hp) ⋆ (array (t := i8) h0.values vs_w4.values ⋆
      array (t := i32) h0.watch_vec vs_w4.watch_vec ⋆ array (t := i32) h0.arena vs_w4.arena ⋆
      array (t := i32) h0.watch_stk vs_w4.watch_stk ⋆ array (t := i32) h0.tmp_lits vs_w4.tmp_lits ⋆
      array (t := i32) h0.wsort vs_w4.wsort ⋆ array (t := i32) h0.flags vs_w4.flags ⋆
      array (t := i32) h0.repr vs_w4.repr ⋆ array (t := i32) h0.scratch_buf vs_w4.scratch_buf ⋆
      ArrSet h0 commitRestArrs vs_w4 ⋆ R)) m4 := by
    have hm_u := hm_w4; dsimp only [CommitMem] at hm_u; fperm hm_u
  have hm_fail := commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm_w4
  refine commit_phase1_check_carve hm_hdr (hQ_fail h0 vs_w4 m4 hc_w4 hm_fail) fun hcv_lt0 => ?_
  refine wp_join_state1 (t := Ty.bool)
    (fun st : Bool × FullHdr × ArrVals => st.1)
    (fun (_, h1, vs1) m5 =>
      CommitState F0 F_cur h0 vs0 h1 vs1 ∧ h1.cur_vars = h0.cur_vars ∧
      h1.arena_len = h0.arena_len ∧ h1.res_sz = h0.res_sz ∧
      vs1.arena = vs_w4.arena ∧ vs1.scratch_buf = vs_w4.scratch_buf ∧
      CommitMem hp h1 h1 vs1 vs1 R m5) ?_ ?_
  · intro J4 ⟨defr, h1, vs1⟩ m5 ⟨hc1, hcv1, hal1, hrsz1, har1, hsb1, hm5⟩
    rw [Blocks.get_here]; dsimp only
    exact hcont defr h1 vs1 m5 hc1 hcv1 hal1 hrsz1 har1 hsb1 hm5 hcv_lt0
  · intro J4 hJ4
    unfold phase1ReserveExpr
    exact phase1_reserve hFill hDefrag hc_w4 hm_w4
      (fun d => .jump (ts := [Ty.bool]) J4 (d, ()))
      (fun a defr h1 vs1 m5 ha hc1 hcv1 hal1 hrsz1 har1 hsb1 hm5 => by
        rcases ha with rfl | ⟨rfl, rfl⟩
        · exact hJ4 (defr, h1, vs1) m5 ⟨hc1, hcv1, hal1, hrsz1, har1, hsb1, hm5⟩
        · exact hJ4 (false, h1, vs1) m5 ⟨hc1, hcv1, hal1, hrsz1, har1, hsb1, hm5⟩)
      hQ_fail

private noncomputable def pass1AExpr {rs : List Ty} (sb_p wsort_p : Val i64) (mn32 : Val i32)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (fun Js => .cons (ts := [i32]) (fun p =>
    cwB (.cmp .ult i32) (.var p.1) (.var mn32) fun c =>
    .jnz (.var c)
      (cwZIdx32 sb_p p.1 fun ld => caIncWsort wsort_p ld
        (cwB (.add i32) (.var p.1) (.imm 1#32) fun p12 =>
          .jump Js.1 (.var p12, ())))
      cont) .nil) fun Js => .jump Js.1 (.imm 0#32, ())

private noncomputable def pass1BExpr {rs : List Ty} (best_k ro_best qn_best : Val i32)
    (ar_p sb_p wsort_p : Val i64)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (fun Js => .cons (ts := [i64, i32]) (fun p =>
    cwB (.cmp .ult i32) (.var p.2.1) (.var qn_best) fun c =>
    .jnz (.var c)
      (cwB (.add i32) (.var ro_best) (.var p.2.1) fun si => cwZIdx32 sb_p si fun ld =>
       .group (fun _Js2 => .cons (ts := [i64]) (fun p6 =>
         cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p7 =>
         .jump Js.1 (.var p6.1, .var p7, ())) .nil) fun Js2 =>
       cwB (.and i32) (.var ld) (.imm 2147483648#32) fun msk =>
       cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun cbin =>
       .jnz (.var cbin)
         (cwB (.and i32) (.var ld) (.imm 2147483647#32) fun lit =>
          caIncWsort wsort_p lit (.jump Js2.1 (.var p.1, ())))
         (cwU (.zext 32 64) (.var ld) fun zl => cwB (.add i64) (.var zl) (.imm 2#64) fun csi =>
          cwIdx32 ar_p csi fun csz => cwB (.add i64) (.var p.1) (.imm 3#64) fun aw3 =>
          cwU (.zext 32 64) (.var csz) fun zc => cwB (.add i64) (.var aw3) (.var zc) fun awn =>
          cwZIdx32 sb_p best_k fun flit =>
          caPass1BInner ar_p wsort_p ld flit csz (.jump Js2.1 (.var awn, ()))))
      (cont p)) .nil) fun Js => .jump Js.1 (.imm 16#64, .imm 0#32, ())

private noncomputable def pass2AExpr {rs : List Ty} (sb_p wsort_p wv_p : Val i64)
    (mn32 : Val i32) (wat0 : Val i64)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (fun Js => .cons (ts := [i64, i32]) (fun p =>
    cwB (.cmp .ult i32) (.var p.2.1) (.var mn32) fun c =>
    .jnz (.var c)
      (cwZIdx32 sb_p p.2.1 fun ld => cwZIdx32 wsort_p ld fun ld2 =>
       .group (fun _Js2 => .cons (ts := [i64]) (fun p8 =>
         cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p9 =>
         .jump Js.1 (.var p8.1, .var p9, ())) .nil) fun Js2 =>
       caWatAdd wsort_p wv_p ld ld2 p.1 Js2.1)
      (cont p)) .nil) fun Js => .jump Js.1 (.var wat0, .imm 0#32, ())

private noncomputable def pass2BExpr {rs : List Ty} (best_k ro_best qn_best : Val i32)
    (ar_p sb_p wsort_p wv_p wat0 : Val i64)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (fun Js => .cons (ts := [i64, i32]) (fun p =>
    cwB (.cmp .ult i32) (.var p.2.1) (.var qn_best) fun c =>
    .jnz (.var c)
      (cwB (.add i32) (.var ro_best) (.var p.2.1) fun si => cwZIdx32 sb_p si fun ld =>
       .group (fun _Js2 => .cons (ts := [i64]) (fun p6 =>
         cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p7 =>
         .jump Js.1 (.var p6.1, .var p7, ())) .nil) fun Js2 =>
       cwB (.and i32) (.var ld) (.imm 2147483648#32) fun msk =>
       cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun cbin =>
       .jnz (.var cbin)
         (cwB (.and i32) (.var ld) (.imm 2147483647#32) fun lit =>
          cwZIdx32 wsort_p lit fun ld2 =>
          .group (fun _Js3 => .cons (ts := [i64]) (fun p14 =>
            .jump Js2.1 (.var p14.1, ())) .nil) fun Js3 =>
          caWatAdd wsort_p wv_p lit ld2 p.1 Js3.1)
         (cwU (.zext 32 64) (.var ld) fun zl => cwB (.add i64) (.var zl) (.imm 2#64) fun csi =>
          cwIdx32 ar_p csi fun csz => cwZIdx32 sb_p best_k fun flit =>
          caPass2BInner ar_p wsort_p wv_p ld flit csz p.1 fun w =>
          .jump Js2.1 (.var w, ())))
      (cont p)) .nil) fun Js => .jump Js.1 (.var wat0, .imm 0#32, ())

private noncomputable def commitPassesExpr (best_k bk1 ro_best qn_best : Val i32)
    (ar_p sb_p wsort_p wv_p wat0 : Val i64)
    (cont : Tup Val [i64, i32] → Tup Val [i64, i32] → Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  pass1AExpr sb_p wsort_p bk1
    (pass1BExpr best_k ro_best qn_best ar_p sb_p wsort_p fun p1b =>
      pass2AExpr sb_p wsort_p wv_p bk1 wat0 fun p2a =>
        pass2BExpr best_k ro_best qn_best ar_p sb_p wsort_p wv_p p2a.1 fun p2b =>
          cont p1b p2b)

private theorem commit_passes_step {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m0 : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {bump : Nat} {R : Mem 64 → Prop}
    {hp : BitVec 64} {best_k ro_val qn_val : Val i32} {wat0 : Val i64}
    (hm0 : FactorBvaMatrixInv F_cur h0 vs0 (best_k.toNat + 1) bump)
    (hc0 : CommitState F0 F_cur h0 vs0 h0 vs0)
    (hmn32_toNat : (best_k + 1#32).toNat = best_k.toNat + 1)
    (hro_eq : ro_val =
      vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32)
    (hqn_eq : qn_val =
      vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32)
    (hm0_mem : CommitMem hp h0 h0 vs0 vs0 R m0)
    (cont : Tup Val [i64, i32] → Tup Val [i64, i32] → Expr Val Cont [Ty.bool])
    (hcont : ∀ (aw wat2 : Val i64) (wsort4 : List (BitVec 32)) (m4 : Mem 64),
      CommitState F0 F_cur h0 vs0 h0 (vs0.set .wsort wsort4) →
      CommitMem hp h0 h0 (vs0.set .wsort wsort4) (vs0.set .wsort wsort4) R m4 →
      wp Γ Q X (cont (aw, qn_val, ()) (wat2, qn_val, ())) m4) :
    wp Γ Q X
      (commitPassesExpr best_k (best_k + 1#32) ro_val qn_val h0.arena h0.scratch_buf
        h0.wsort h0.watch_vec wat0 cont)
      m0 := by
  unfold commitPassesExpr pass1AExpr pass1BExpr pass2AExpr pass2BExpr
  obtain ⟨hsb_lt32, hbk1_sb, hsb_p1, hroqn_sb, hbin_b, hlg_b⟩ :=
    commit_pass_bounds hc0.bounds hc0.lens hc0.wit hm0
  have hcm0 := hm0_mem
  dsimp only [CommitMem] at hcm0
  refine commitPass1A (m := m0) h0.scratch_buf h0.wsort (best_k + 1#32) vs0.scratch_buf
    vs0.wsort _ _ (fperm% hcm0) (by rw [hmn32_toNat]; exact hbk1_sb)
    (fun i hi => by rw [hmn32_toNat] at hi; exact (hsb_p1 i hi).1)
    fun wsort1 m1 hw1_len hm1 => ?_
  clear hcm0 hm0_mem
  refine commitPass1B (m := m1) best_k ro_val qn_val h0.arena h0.scratch_buf h0.wsort
    vs0.arena vs0.scratch_buf wsort1 _ _ (fperm% hm1) (by omega) hsb_lt32
    (by rw [hro_eq, hqn_eq]; exact hroqn_sb)
    (fun q hq hbin => by
      rw [hro_eq] at hbin ⊢; rw [hqn_eq] at hq
      rw [hw1_len]; exact (hbin_b q hq hbin).1)
    (fun q hq hlg => by
      rw [hro_eq] at hlg ⊢; rw [hqn_eq] at hq
      rcases hlg_b q hq hlg with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun k hk => by rw [hw1_len]; exact (h3 k hk).1⟩)
    fun aw wsort2 m2 hw2_len hm2 => ?_
  clear hm1
  refine commitPass2A (m := m2) h0.scratch_buf h0.wsort h0.watch_vec (best_k + 1#32)
    wat0 vs0.scratch_buf wsort2 vs0.watch_vec _ _ (fperm% hm2)
    (by rw [hmn32_toNat]; exact hbk1_sb)
    (fun i hi => by rw [hmn32_toNat] at hi; rw [hw2_len, hw1_len]; exact (hsb_p1 i hi).1)
    (fun i hi => by rw [hmn32_toNat] at hi; exact (hsb_p1 i hi).2)
    fun wat1 wsort3 m3 hw3_len hm3 => ?_
  clear hm2
  refine commitPass2B (m := m3) best_k ro_val qn_val h0.arena h0.scratch_buf h0.wsort
    h0.watch_vec wat1 vs0.arena vs0.scratch_buf wsort3 vs0.watch_vec _ _
    (fperm% hm3) (by omega) hsb_lt32
    (by rw [hro_eq, hqn_eq]; exact hroqn_sb)
    (fun q hq hbin => by
      rw [hro_eq] at hbin ⊢; rw [hqn_eq] at hq
      rw [hw3_len, hw2_len, hw1_len]; exact hbin_b q hq hbin)
    (fun q hq hlg => by
      rw [hro_eq] at hlg ⊢; rw [hqn_eq] at hq
      rcases hlg_b q hq hlg with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun k hk => by rw [hw3_len, hw2_len, hw1_len]; exact h3 k hk⟩)
    fun wat2 wsort4 m4 hw4_len hm4 => ?_
  clear hm3
  let vs_w4 := vs0.set .wsort wsort4
  have hw4 : wsort4.length = vs0.wsort.length := by omega
  have hc_w4 : CommitState F0 F_cur h0 vs0 h0 vs_w4 :=
    commitState_set_wsort hc0 hw4
  have hm_w4 : CommitMem hp h0 h0 vs_w4 vs_w4 R m4 := by
    dsimp only [CommitMem, vs_w4]
    rw [ArrSet.set_of_not_mem (as := commitRestArrs) (vs := vs0) (a := .wsort) (by decide) wsort4]
    dsimp only [ArrVals.set]; fperm hm4
  clear hm4
  exact hcont aw wat2 wsort4 m4 hc_w4 hm_w4

private noncomputable def mkCommitHdr (h : FullHdr)
    (ar_p sb_p ws_p fl_p wv_p rep_p tmp_p val_p wstk_p : Val i64) : FullHdr :=
  { h with
    arena := ar_p, scratch_buf := sb_p, wsort := ws_p, flags := fl_p,
    watch_vec := wv_p, repr := rep_p, tmp_lits := tmp_p, values := val_p, watch_stk := wstk_p }

private noncomputable def commitPreambleExpr (hp : Val i64) (best_k : Val i32)
    (cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i32] → Tup Val [i32] → Val i32 → Val i32 → Tup Val [i64] →
      Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  cwFld hp 760#64 fun oom =>
  cwB (.cmp .ne i64) (.var oom) (.imm 0#64) fun coom =>
  .jnz (.var coom) (.ret (.imm false, ()))
    (cwFld hp 928#64 fun scap =>
     .call (as := [i64]) (bs := [i32]) "kissat_factor_steps_cap" (.var scap, ()) fun sc =>
     cwB (.cmp .eq i32) (.var sc.1) (.imm 0#32) fun c0 =>
     .jnz (.var c0) (.ret (.imm false, ()))
       (cwB (.cmp .uge i32) (.var best_k) (.var sc.1) fun c1 =>
        .jnz (.var c1) (.ret (.imm false, ()))
          (cwFld hp 112#64 fun ar_p => cwFld hp 920#64 fun sb_p =>
           cwFld hp 408#64 fun ws_p => cwFld hp 800#64 fun fl_p =>
           cwFld hp 104#64 fun wv_p =>
           .let_ { sig := [i32, i32], code := .add i32,
                   args := (.var best_k, .imm 1#32, ()) } fun bk1 =>
           cwB (.add i32) (.var sc.1) (.var best_k) fun roi =>
           cwZIdx32 sb_p roi fun ro =>
           cwB (.mul i32) (.imm 2#32) (.var sc.1) fun sc2 =>
           cwB (.add i32) (.var sc2) (.var best_k) fun qni =>
           cwZIdx32 sb_p qni fun qn =>
           cwU (.zext 32 64) (.var bk1.1) fun z1 =>
           cwU (.zext 32 64) (.var qn) fun z2 =>
           cwB (.add i64) (.var z1) (.var z2) fun s1 =>
           cwB (.add i64) (.var s1) (.imm 8#64) fun s2 =>
           cwU (.sext 32 64) (.imm 3#32) fun sh =>
           .let_ { sig := [i64, i64], code := .shl i64, args := (.var s2, .var sh, ()) }
             fun wat0 =>
           cont ar_p sb_p ws_p fl_p wv_p sc bk1 ro qn wat0)))

private noncomputable def commitPreExpr (h_base : FullHdr) (hp : Val i64) (best_k : Val i32)
    (cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i32] → Tup Val [i32] → Val i32 → Val i32 →
      Val i64 → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Tup Val [Ty.bool] →
      Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  commitPreambleExpr hp best_k (fun ar_p sb_p ws_p fl_p wv_p sc bk1 ro qn wat0 =>
    commitPassesExpr best_k bk1.1 ro qn ar_p sb_p ws_p wv_p wat0.1 (fun p1b p2b =>
      commitPhase1CheckExpr hp
        (mkCommitHdr h_base ar_p sb_p ws_p fl_p wv_p h_base.repr h_base.tmp_lits
          h_base.values h_base.watch_stk)
        p1b.1 p2b.1 (fun defr =>
        commitInitAndStoresExpr hp ws_p (fun rep_p fvLit tmp_p val_p wstk_p =>
          cont ar_p sb_p ws_p fl_p wv_p sc bk1 ro qn rep_p fvLit tmp_p val_p wstk_p defr))))

private theorem commit_preamble_carve {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {hp : Val i64} {best_k : Val i32} {h0 : FullHdr} {sb : List (BitVec 32)}
    {R_pre : Mem 64 → Prop}
    {cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i32] → Tup Val [i32] → Val i32 → Val i32 → Tup Val [i64] →
      Expr Val Cont [Ty.bool]}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hsc_pos : 0 < factorStepsCap h0.scratch_cap.toNat)
    (hsc_le : factorStepsCap h0.scratch_cap.toNat ≤ 4096)
    (hbk_lt : best_k.toNat < factorStepsCap h0.scratch_cap.toNat)
    (hsb_ro : factorStepsCap h0.scratch_cap.toNat + best_k.toNat < sb.length)
    (hsb_qn : 2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat < sb.length)
    (hm_pre : (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf sb ⋆ R_pre) m)
    (hFail : Q (false, ()) m)
    (hOk : ∀ (ro_val qn_val : Val i32) (wat0 : Tup Val [i64]),
      ro_val = sb[factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32 →
      qn_val = sb[2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32 →
      wp Γ Q X (cont h0.arena h0.scratch_buf h0.wsort h0.flags h0.watch_vec
        (BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat), ())
        (best_k + 1#32, ()) ro_val qn_val wat0) m) :
    wp Γ Q X (commitPreambleExpr hp best_k cont) m := by
  have hsc_lt32 : factorStepsCap h0.scratch_cap.toNat < 2 ^ 32 := by omega
  have hsc_bv : (BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat)).toNat =
      factorStepsCap h0.scratch_cap.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsc_lt32]
  unfold commitPreambleExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine FC.Head.head_wp_call (vs := (h0.scratch_cap, ())) rfl (hCap _ _ _ _ ?_)
      dsimp only [factorStepsCapSpec]
      let sc := BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat)
      have hsc_ne0 : sc ≠ 0#32 := by
        intro hq; have := congrArg BitVec.toNat hq; rw [hsc_bv] at this
        have h0_32 : (0#32 : BitVec 32).toNat = 0 := rfl; rw [h0_32] at this; omega
      have hro_idx_toNat : (BitVec.setWidth 64 (sc + best_k)).toNat =
          factorStepsCap h0.scratch_cap.toNat + best_k.toNat := by
        have hadd : (sc + best_k).toNat = factorStepsCap h0.scratch_cap.toNat + best_k.toNat := by
          rw [BitVec.toNat_add, hsc_bv]; exact Nat.mod_eq_of_lt (by omega)
        rw [BitVec.toNat_setWidth, hadd]; exact Nat.mod_eq_of_lt (by omega)
      have hqn_idx_toNat : (BitVec.setWidth 64 (2#32 * sc + best_k)).toNat =
          2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat := by
        have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
        have hmul : (2#32 * sc).toNat = 2 * factorStepsCap h0.scratch_cap.toNat := by
          rw [BitVec.toNat_mul, h2, hsc_bv]; exact Nat.mod_eq_of_lt (by omega)
        have hadd : (2#32 * sc + best_k).toNat =
            2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat := by
          rw [BitVec.toNat_add, hmul]; exact Nat.mod_eq_of_lt (by omega)
        rw [BitVec.toNat_setWidth, hadd]; exact Nat.mod_eq_of_lt (by omega)
      have hro_lt : (BitVec.setWidth 64 (sc + best_k)).toNat < sb.length := by
        rw [hro_idx_toNat]; exact hsb_ro
      have hqn_lt : (BitVec.setWidth 64 (2#32 * sc + best_k)).toNat < sb.length := by
        rw [hqn_idx_toNat]; exact hsb_qn
      sym =>
        fsteps_nogrp
        ftactic =>
          refine hOk _ _ _ ?_ ?_
          · simp only [List.getElem?_eq_getElem hsb_ro, Option.getD_some]
          · simp only [List.getElem?_eq_getElem hsb_qn, Option.getD_some]

private theorem commit_pre_step {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {bump : Nat} {R : Mem 64 → Prop} {hp : Val i64} {best_k : Val i32}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hInitFresh : Γ.Has "kissat_init_fresh_variable" Internal.kissatInitFreshVariableSpec)
    (hbd0 : FactorHdrBounds h0) (hlen0 : ArrLensOk h0 factorCommitArrs vs0)
    (hwit0 : FactorWitnessInv F0 F_cur h0 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hmrk0 : MrkZero h0 vs0) (hdm0 : h0.dense_mode ≠ 0#64)
    (hm0 : FactorBvaMatrixInv F_cur h0 vs0 (best_k.toNat + 1) bump)
    (hbk_lt : best_k.toNat < factorStepsCap h0.scratch_cap.toNat)
    (hm : (Eq (h0.toBytes.At hp) ⋆ ArrSet h0 factorCommitArrs vs0 ⋆ R) m)
    (hQ : ∀ (ok : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorCommitHdr h0 cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
        inc' oom' bva' rsz';
      FactorHdrBounds h' → ArrLensOk h' factorCommitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → h'.dense_mode ≠ 0#64 →
      h0.cur_vars.toNat ≤ h'.cur_vars.toNat → h0.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h0.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (ok = true → h'.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧
        FactorBvaCommittedOk h' vs' best_k.toNat) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (ok, ()) m')
    (cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i32] → Tup Val [i32] → Val i32 → Val i32 →
      Val i64 → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Tup Val [Ty.bool] →
      Expr Val Cont [Ty.bool])
    (hcont : ∀ (defr : Val Ty.bool) (fvLit ro_val qn_val : Val i32) (h2 : FullHdr)
        (vs2 : ArrVals) (m3 : Mem 64),
      ro_val = vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32 →
      qn_val = vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32 →
      CommitState F0 (bvaExtendFormula F_cur (2 * h0.cur_vars.toNat + 1)
        (bvaFactors vs0.scratch_buf best_k.toNat) (bvaQuotients hm0)) h0 vs0 h2 vs2 →
      fvLit.toNat = 2 * h0.cur_vars.toNat → h2.cur_vars.toNat = h0.cur_vars.toNat + 1 →
      h2.arena_len = h0.arena_len → h2.res_sz = h0.res_sz →
      vs2.arena = vs0.arena → vs2.scratch_buf = vs0.scratch_buf →
      CommitMem hp h2 h2 vs2 vs2 R m3 →
      (∀ t ≤ best_k.toNat,
        (Ref.cnfOfClauses (bvaExtendFormula F_cur (2 * h0.cur_vars.toNat + 1)
          (bvaFactors vs0.scratch_buf best_k.toNat) (bvaQuotients hm0))).EntailsClause
          (Ref.cnfClause [2 * h0.cur_vars.toNat, (vs0.scratch_buf[t]?.getD 0#32).toNat])) →
      (∀ q (hq : q < (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat +
          best_k.toNat]?.getD 0#32).toNat),
        (Ref.cnfOfClauses (bvaExtendFormula F_cur (2 * h0.cur_vars.toNat + 1)
          (bvaFactors vs0.scratch_buf best_k.toNat) (bvaQuotients hm0))).EntailsClause
          (Ref.cnfClause ((2 * h0.cur_vars.toNat + 1) ::
            (bvaQuotients hm0)[q]'(by rw [bvaQuotients_length]; exact hq)))) →
      wp Γ Q X
        (cont h0.arena h0.scratch_buf h0.wsort h0.flags h0.watch_vec
          (BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat), ()) (best_k + 1#32, ())
          ro_val qn_val h0.repr (fvLit, ()) h0.tmp_lits h0.values h0.watch_stk (defr, ()))
        m3) :
    wp Γ Q X (commitPreExpr h0 hp best_k cont) m := by
  let bk := best_k.toNat
  have hc0 : CommitState F0 F_cur h0 vs0 h0 vs0 :=
    ⟨commitHdrRel_refl h0, hbd0, hlen0, hwit0, hnd0, hmrk0, hdm0,
     Nat.le_refl _, Nat.le_refl _, fun _ hr => hr, Nat.le_refl _, rfl⟩
  have hsc_pos := hm0.1
  have hsc_le := factorStepsCap_le h0.scratch_cap.toNat
  have hsc_lt32 : factorStepsCap h0.scratch_cap.toNat < 2 ^ 32 := by omega
  have hsc_bv : (BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat)).toNat =
      factorStepsCap h0.scratch_cap.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsc_lt32]
  have hmn32_lt : bk + 1 < 2 ^ 32 := by have := hm0.2.2.1; omega
  have hmn32_toNat : (best_k + 1#32).toNat = bk + 1 := by
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt hmn32_lt
  have hsb_len : vs0.scratch_buf.length = h0.scratch_cap.toNat :=
    hlen0 .scratch_buf (by decide)
  have hcm0 := commitMem_of_arrSet hm
  have hm_pre : (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
      (array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.watch_vec vs0.watch_vec ⋆
      array (t := i32) h0.arena vs0.arena ⋆ array (t := i32) h0.watch_stk vs0.watch_stk ⋆
      array (t := i32) h0.tmp_lits vs0.tmp_lits ⋆ array (t := i32) h0.wsort vs0.wsort ⋆
      array (t := i32) h0.flags vs0.flags ⋆ array (t := i32) h0.repr vs0.repr ⋆
      ArrSet h0 commitRestArrs vs0 ⋆ R)) m := by
    have hcm0_u := hcm0; dsimp only [CommitMem] at hcm0_u; fperm hcm0_u
  unfold commitPreExpr
  refine commit_preamble_carve hCap hsc_pos hsc_le hbk_lt
    (by have := hm0.2.2.2.1; have := hm0.2.2.2.2.1; omega)
    (by have := hm0.2.2.2.1; have := hm0.2.2.2.2.1; omega) hm_pre
    (commitState_to_Q hc0 false (fun h => absurd h Bool.false_ne_true) hm hQ) ?_
  intro ro_val qn_val wat0 hro_eq hqn_eq
  dsimp only [mkCommitHdr]
  refine commit_passes_step hm0 hc0 hmn32_toNat hro_eq hqn_eq hcm0 _ ?_
  intro aw wat2 _wsort4 m4 hc_w4 hm_w4
  refine commit_phase1_check_step (aw := aw) (wat := wat2) hFill hDefrag hc_w4 hm_w4
    (fun h' vs' m' hc' hm' => commitState_to_Q hc' false
      (fun h => absurd h Bool.false_ne_true) hm' hQ) _ ?_
  intro defr h1 vs1 m5 hc1 hcv1 hal1 hrsz1 har1 hsb1 hm5 hcv_lt0
  obtain ⟨hext_bva, hent_bva, hent_2a, hent_2b⟩ := commit_bvaExtend_ok hc0.wit hm0
  refine commit_init_and_stores_step hInitFresh hc1 hcv1 hcv_lt0 rfl
    hext_bva hent_bva hm5 _ ?_
  intro fvLit h2 vs2 m3 hc2 hfv_lit hcv2 hal2 hrsz2 har2 hsb2 hm3
  exact hcont defr fvLit ro_val qn_val h2 vs2 m3 hro_eq hqn_eq hc2 hfv_lit hcv2
    (hal2.trans hal1) (hrsz2.trans hrsz1) (har2.trans har1) (hsb2.trans hsb1)
    hm3 hent_2a hent_2b

/-- FrameCalc WP soundness proof for `kissat_factor_commit`. -/
public theorem kissat_factor_commit_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hInitFresh : Γ.Has "kissat_init_fresh_variable" Internal.kissatInitFreshVariableSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hAlloc : Γ.Has "kissat_allocate_clause" Arena.allocClauseSpec)
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec) :
    ∀ a m Q X, factorCommitSpec a m Q X →
      Func.wp Γ Src.Factor.kissat_factor_commit_body a m Q X := by
  rintro ⟨hp, best_k, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, bump, R, hbd0, hlen0, hwit0, hnd0, hmrk0, hdm0, _h1bk, hbk_lt, hm0,
     hlay0, hrsz0, hm, hQ⟩
  let bk := best_k.toNat
  have hbk_eq : best_k = BitVec.ofNat 32 bk := by simp [bk]
  have hsc_le := factorStepsCap_le h0.scratch_cap.toNat
  have hmn32_lt : bk + 1 < 2 ^ 32 := by have := hm0.2.2.1; omega
  have hmn32_toNat : (best_k + 1#32).toNat = bk + 1 := by
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt hmn32_lt
  have har_len : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  unfold Func.wp Src.Factor.kissat_factor_commit_body; dsimp only
  refine commit_pre_step hCap hFill hDefrag hInitFresh hbd0 hlen0 hwit0 hnd0 hmrk0 hdm0
    hm0 hbk_lt hm hQ _ ?_
  intro defr fvLit ro_val qn_val h2 vs2 m3 hro_eq hqn_eq hc2 hfv_lit hcv2 hal2 hrsz2 har2 hsb2
    hm3 hent_2a hent_2b
  have h2r := hdr_rel_ptrs hc2.rel
  refine phase2a_tup (rs := [Ty.bool]) (Q := Q) (X := X) (R := R)
    (hp := hp) (h_p := h0) (bk1 := best_k + 1#32) (fvLit0 := fvLit) (defr0 := defr)
    hMark hPush hm0 hmn32_toNat hfv_lit hcv2 hsb2 hc2 hm3 hent_2a
    h2r.2.1.symm h2r.2.2.2.2.2.2.1.symm
    h2r.2.2.2.2.2.2.2.2.symm _ ?_
  intro _idx2a defr' ok' h3 vs3 m3' st3 hcv3 hal3 hrsz3 har3 hsb3 hm3'
  dsimp only
  have h3r := hdr_rel_ptrs st3.rel
  refine phase2b_tup (rs := [Ty.bool]) (Q := Q) (X := X) (R := R)
    (hp := hp) (h_p := h0) (mn := best_k) (qoff := ro_val) (bk2 := qn_val)
    (fvLit0 := fvLit) hMark hPush hAlloc hUnwatch hm0 rfl hwit0.arena hnd0
    (by rw [har_len]; exact hbd0.arena_len_le) rfl (by rw [hro_eq])
    (by rw [hqn_eq]) hfv_lit (by rw [hcv3, hcv2]) (hal3.trans hal2) (by rw [hrsz3, hrsz2, hrsz0])
    (har3.trans har2) hsb3 st3 hm3' hent_2b h3r.2.1.symm
    h3r.2.2.1.symm h3r.2.2.2.2.1.symm h3r.2.2.2.2.2.2.1.symm
    h3r.2.2.2.2.2.2.2.2.symm _ ?_
  intro idx defr'' ok'' gd' id' h4 vs4 m4 pkg
  dsimp only
  exact phase34 hFill hUnwatch hm0 hlay0 hwit0.arena hnd0
    (by rw [har_len]; exact hbd0.arena_len_le) rfl rfl rfl rfl rfl rfl hbk_eq
    hqn_eq rfl hfv_lit pkg.st (by rw [pkg.hcv, hcv3, hcv2]) pkg.hrsz pkg.hpfx
    pkg.hsb pkg.mem hQ

end LeanQbe.T.Examples.Kissat.Proofs.Factor

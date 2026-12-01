/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.RoundtripHelpers
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_forward_dense_roundtrip`
(`Proofs.Forward.kissat_forward_dense_roundtrip`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Forward

private def rtOddAddr {V : Ty → Type} {K : List Ty → Type}
    (pscr idx : V i64) (k : V i64 → Expr V K []) : Expr V K [] :=
  Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1, ()) =>
  Expr.let_ (Op.mk (.shl i64) (Arg.var idx, Arg.var c1, ())) (fun (s, ()) =>
  Expr.let_ (Op.mk (.add i64) (Arg.var s, Arg.imm 1, ())) (fun (sp, ()) =>
  Expr.let_ (Op.mk (.mul i64) (Arg.var sp, Arg.imm 4, ())) (fun (o, ()) =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pscr, Arg.var o, ())) (fun (a, ()) => k a)))))

private def rtInsertSortExpr {V : Ty → Type} {K : List Ty → Type}
    (pscr rs rn : V i64) (Jout : K []) : Expr V K [] :=
  Expr.group (sig := [[i64]]) (fun Jii =>
    Blocks.cons (fun (ii, ()) =>
      Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var ii, Arg.var rn, ())) (fun (bi, ()) =>
      Expr.jnz (Arg.var bi)
        (Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var ii, ())) (fun (rsi, ()) =>
        rtOddAddr pscr rsi (fun a0 =>
        Expr.load i32 (Arg.var a0) (fun key =>
        Expr.group (sig := [[i64]]) (fun Jjj =>
          Blocks.cons (fun (jj, ()) =>
            Expr.group (sig := [[]]) (fun _ =>
              Blocks.cons (fun _ =>
                Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var jj, ())) (fun (rsj, ()) =>
                rtOddAddr pscr rsj (fun a1 =>
                Expr.store (Arg.var key) (Arg.var a1)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var ii, Arg.imm 1, ())) (fun (ii1, ()) =>
                  Expr.jump Jii.fst (Arg.var ii1, ())))))) Blocks.nil)
              (fun Jexit =>
              Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var jj, Arg.imm 0, ()))
                (fun (b0, ()) =>
              Expr.jnz (Arg.var b0)
                (Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var jj, ())) (fun (rsj, ()) =>
                Expr.let_ (Op.mk (.sub i64) (Arg.var rsj, Arg.imm 1, ())) (fun (rsjm1, ()) =>
                rtOddAddr pscr rsjm1 (fun ap =>
                Expr.load i32 (Arg.var ap) (fun pv =>
                Expr.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (Arg.var pv, Arg.var key, ()))
                  (fun (bgt, ()) =>
                Expr.jnz (Arg.var bgt)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var jj, ())) (fun (rsj3, ()) =>
                  rtOddAddr pscr rsj3 (fun ac =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var jj, ())) (fun (rsj2, ()) =>
                  Expr.let_ (Op.mk (.sub i64) (Arg.var rsj2, Arg.imm 1, ())) (fun (rsjm2, ()) =>
                  rtOddAddr pscr rsjm2 (fun ap2 =>
                  Expr.load i32 (Arg.var ap2) (fun pv2 =>
                  Expr.store (Arg.var pv2) (Arg.var ac)
                    (Expr.let_ (Op.mk (.sub i64) (Arg.var jj, Arg.imm 1, ())) (fun (jj1, ()) =>
                    Expr.jump Jjj.fst (Arg.var jj1, ()))))))))))
                  (Expr.jump Jexit.fst ())))))))
                (Expr.jump Jexit.fst ()))))
          Blocks.nil) (fun Jjj => Expr.jump Jjj.fst (Arg.var ii, ()))))))
        (Expr.jump Jout ())))
    Blocks.nil) (fun Jii => Expr.jump Jii.fst (Arg.imm 1, ()))

private theorem rt_insert_sort_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {cv scap nb : Nat} {rl : BitVec 32}
    {pscr rs re : Val i64} {scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Jout : Cont []}
    (hscap_lt : scap < dimacsBound) (hrs_lt : rs.toNat < re.toNat)
    (hre_le : re.toNat ≤ nb) (hrn1 : 1 < (re - rs).toNat)
    (hrun0 : RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl scr0)
    (hm0 : (array (t := i32) pscr scr0 ⋆ R) m0)
    (hJout : ∀ scrF mF,
      BinPairsOk F_cur cv scap nb scrF → (array (t := i32) pscr scrF ⋆ R) mF → Jout () mF) :
    wp Γ Q X (rtInsertSortExpr pscr rs (re - rs) Jout) m0 := by
  unfold dimacsBound at hscap_lt
  have hnb2 : 2 * nb ≤ scap := hrun0.1.2.1
  have hrn_eq : (re - rs).toNat = re.toNat - rs.toNat := by bv_omega
  unfold rtInsertSortExpr rtOddAddr
  refine wp_loop_inv (ts := [i64])
    (fun (ii, ()) mI => 1 ≤ ii.toNat ∧ ii.toNat ≤ (re - rs).toNat ∧ ∃ scrI,
      RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl scrI ∧
      (array (t := i32) pscr scrI ⋆ R) mI)
    (fun (ii, ()) _ => (re - rs).toNat - ii.toNat) ?_ ?_
  · intro _ hLoopI
    sym =>
      fsteps_nogrp
      ftactic =>
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        exact ⟨by change (1#64 : BitVec 64).toNat ≤ (re - rs).toNat; omega, scr0, hrun0, hm0⟩
  · rintro _ ⟨ii, ⟨⟩⟩ mI ⟨hii_ge, hii_le, scrI, hrunI, hmI⟩ hLoopI
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hii_lt : ii.toNat < (re - rs).toNat := by assumption
          have hkey_bd : 2 * (rs.toNat + ii.toNat) + 1 < scrI.length := by
            have := hrunI.1.1; omega
          have hkey_ok := runSliceOk_get hrunI hre_le (x := rs.toNat + ii.toNat)
            (by omega) (by omega) hkey_bd
          have hii1 : (ii + 1).toNat = ii.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [i64])
                (fun (jj, ()) mJ => jj.toNat ≤ ii.toNat ∧ ∃ scrJ,
                  RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl scrJ ∧
                  (array (t := i32) pscr scrJ ⋆ R) mJ)
                (fun (jj, ()) _ => jj.toNat) ?_ ?_
              · intro _ hLoopJ
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨Nat.le_refl _, scrI, hrunI, hmI⟩
              · rintro _ ⟨jj, ⟨⟩⟩ mJ ⟨hjj_le, scrJ, hrunJ, hmJ⟩ hLoopJ
                rw [Blocks.get_here]; dsimp only
                refine wp_join_group (ts := [])
                  (fun () mE => ∃ scrE, RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl scrE ∧
                    (array (t := i32) pscr scrE ⋆ R) mE) ?_ ?_
                · rintro _ ⟨⟩ mE ⟨scrE, hrunE, hmE⟩
                  rw [Blocks.get_here]
                  have hst_bd : 2 * (rs.toNat + jj.toNat) + 1 < scrE.length := by
                    have := hrunE.1.1; omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change (re - rs).toNat - (ii + 1).toNat < (re - rs).toNat - ii.toNat; omega
                    · ftactic =>
                        refine (fun {s1} (h1 : s1 = scrE.set (2 * rs.toNat + 2 * jj.toNat + 1)
                            (scrI[2 * rs.toNat + 2 * ii.toNat + 1]'(by omega))) => ?_)
                          (by assumption)
                        subst h1
                        have hset : scrE.set (2 * rs.toNat + 2 * jj.toNat + 1)
                            (scrI[2 * rs.toNat + 2 * ii.toNat + 1]'(by omega)) =
                            scrE.set (2 * (rs.toNat + jj.toNat) + 1)
                              (scrI[2 * (rs.toNat + ii.toNat) + 1]'hkey_bd) := by
                          congr 1
                          · omega
                          · congr 1; omega
                        have hrunE' : RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl
                            (scrE.set (2 * rs.toNat + 2 * jj.toNat + 1)
                              (scrI[2 * rs.toNat + 2 * ii.toNat + 1]'(by omega))) := by
                          rw [hset]
                          exact runSliceOk_set_odd hrunE (x := rs.toNat + jj.toNat)
                            (by omega) (by omega) hkey_ok
                        exact ⟨by omega, by omega, _, hrunE', by framecalc⟩
                · intro _ hExit
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjj_pos : 0 < jj.toNat := by
                          have h0 : (0 : BitVec 64) < jj := by assumption
                          have := BitVec.lt_def.mp h0; omega
                        have hprev_bd : 2 * (rs.toNat + jj.toNat - 1) + 1 < scrJ.length := by
                          have := hrunJ.1.1; omega
                        have hcur_bd : 2 * (rs.toNat + jj.toNat) + 1 < scrJ.length := by
                          have := hrunJ.1.1; omega
                        have hjjm1 : (jj - 1).toNat = jj.toNat - 1 := by bv_omega
                        have hprev_ok := runSliceOk_get hrunJ hre_le
                          (x := rs.toNat + jj.toNat - 1) (by omega) (by omega) hprev_bd
                        sym =>
                          fsteps_nogrp
                          · ftactic => change (jj - 1).toNat < jj.toNat; omega
                          · ftactic =>
                              refine (fun {s1} (h1 : s1 = scrJ.set (2 * rs.toNat + 2 * jj.toNat + 1)
                                  (scrJ[2 * rs.toNat + 2 * jj.toNat - 1]'(by omega))) => ?_)
                                (by assumption)
                              subst h1
                              have hset : scrJ.set (2 * rs.toNat + 2 * jj.toNat + 1)
                                  (scrJ[2 * rs.toNat + 2 * jj.toNat - 1]'(by omega)) =
                                  scrJ.set (2 * (rs.toNat + jj.toNat) + 1)
                                    (scrJ[2 * (rs.toNat + jj.toNat - 1) + 1]'hprev_bd) := by
                                congr 1
                                · omega
                                · congr 1; omega
                              have hrun' : RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl
                                  (scrJ.set (2 * rs.toNat + 2 * jj.toNat + 1)
                                    (scrJ[2 * rs.toNat + 2 * jj.toNat - 1]'(by omega))) := by
                                rw [hset]
                                exact runSliceOk_set_odd hrunJ (x := rs.toNat + jj.toNat)
                                  (by omega) (by omega) hprev_ok
                              exact ⟨by omega, _, hrun', by framecalc⟩
                          · ftactic => exact ⟨scrJ, hrunJ, hmJ⟩
                    · ftactic => exact ⟨scrJ, hrunJ, hmJ⟩
      · ftactic => exact hJout scrI mI hrunI.1 hmI

private def rtHeapSortExpr {V : Ty → Type} {K : List Ty → Type}
    (pscr rs ii0 rn : V i64) (Jout : K []) : Expr V K [] :=
  Expr.group (sig := [[i64, i64]]) (fun Jh =>
    Blocks.cons (fun st =>
      let ii := st.1; let he := st.2.1;
      Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var he, Arg.imm 1, ())) (fun (bh, ()) =>
      Expr.jnz (Arg.var bh)
        (Expr.group (sig := [[i64, i64, i64]]) (fun _ =>
          Blocks.cons (fun st0 =>
            let ii' := st0.1; let he' := st0.2.1; let root0 := st0.2.2.1;
            Expr.group (sig := [[i64]]) (fun _ =>
              Blocks.cons (fun _ =>
                Expr.jump Jh.fst (Arg.var ii', Arg.var he', ())) Blocks.nil)
              (fun Jbrk =>
              Expr.group (sig := [[i64]]) (fun Jsd =>
                Blocks.cons (fun (root, ()) =>
                  Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1, ()) =>
                  Expr.let_ (Op.mk (.shl i64) (Arg.var root, Arg.var c1, ())) (fun (r2, ()) =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var r2, Arg.imm 1, ())) (fun (ch0, ()) =>
                  Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var ch0, Arg.var he', ()))
                    (fun (bc, ()) =>
                  Expr.jnz (Arg.var bc)
                    (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1b, ()) =>
                    Expr.let_ (Op.mk (.shl i64) (Arg.var root, Arg.var c1b, ())) (fun (r2b, ()) =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var r2b, Arg.imm 1, ())) (fun (ch, ()) =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var ch, ())) (fun (rsch, ()) =>
                    rtOddAddr pscr rsch (fun ac2 =>
                    Expr.load i32 (Arg.var ac2) (fun cv2 =>
                    Expr.group (sig := [[i64, i32]]) (fun _ =>
                      Blocks.cons (fun stc =>
                        let ch1 := stc.1; let cv2' := stc.2.1;
                        Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var root, ()))
                          (fun (rsrt, ()) =>
                        rtOddAddr pscr rsrt (fun arv =>
                        Expr.load i32 (Arg.var arv) (fun rv =>
                        Expr.let_ (Op.mk (.cmp .ult i32 .bool rfl) (Arg.var rv, Arg.var cv2', ()))
                          (fun (blt, ()) =>
                        Expr.jnz (Arg.var blt)
                          (Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var root, ()))
                            (fun (rsrt2, ()) =>
                          rtOddAddr pscr rsrt2 (fun art2 =>
                          Expr.store (Arg.var cv2') (Arg.var art2)
                            (Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var ch1, ()))
                              (fun (rsch2, ()) =>
                            rtOddAddr pscr rsch2 (fun ach2 =>
                            Expr.store (Arg.var rv) (Arg.var ach2)
                              (Expr.jump Jsd.fst (Arg.var ch1, ()))))))))
                          (Expr.jump Jbrk.fst (Arg.var root, ()))))))) Blocks.nil)
                      (fun Jch =>
                      Expr.let_ (Op.mk (.add i64) (Arg.var ch, Arg.imm 1, ())) (fun (chp1, ()) =>
                      Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var chp1, Arg.var he', ()))
                        (fun (bch1, ()) =>
                      Expr.jnz (Arg.var bch1)
                        (Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var ch, ()))
                          (fun (rsch3, ()) =>
                        Expr.let_ (Op.mk (.add i64) (Arg.var rsch3, Arg.imm 1, ()))
                          (fun (rsch3p, ()) =>
                        rtOddAddr pscr rsch3p (fun ac3 =>
                        Expr.load i32 (Arg.var ac3) (fun cv3 =>
                        Expr.group (sig := [[i64, i32]]) (fun _ =>
                          Blocks.cons (fun stc2 =>
                            Expr.jump Jch.fst (Arg.var stc2.1, Arg.var stc2.2.1, ())) Blocks.nil)
                          (fun Jch2 =>
                          Expr.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (Arg.var cv3, Arg.var cv2, ()))
                            (fun (bgt3, ()) =>
                          Expr.jnz (Arg.var bgt3)
                            (Expr.let_ (Op.mk (.add i64) (Arg.var ch, Arg.imm 1, ()))
                              (fun (ch2, ()) =>
                            Expr.jump Jch2.fst (Arg.var ch2, Arg.var cv3, ())))
                            (Expr.jump Jch2.fst (Arg.var ch, Arg.var cv2, ())))))))))
                        (Expr.jump Jch.fst (Arg.var ch, Arg.var cv2, ()))))))))))))
                    (Expr.jump Jbrk.fst (Arg.var root, ())))))))
                Blocks.nil) (fun Jsd => Expr.jump Jsd.fst (Arg.var root0, ())))) Blocks.nil)
          (fun JsInit =>
          Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ii, Arg.imm 0, ())) (fun (bi, ()) =>
          Expr.jnz (Arg.var bi)
            (Expr.let_ (Op.mk (.sub i64) (Arg.var ii, Arg.imm 1, ())) (fun (ii1, ()) =>
            Expr.jump JsInit.fst (Arg.var ii1, Arg.var he, Arg.var ii1, ())))
            (Expr.let_ (Op.mk (.sub i64) (Arg.var he, Arg.imm 1, ())) (fun (he1, ()) =>
            rtOddAddr pscr rs (fun atv =>
            Expr.load i32 (Arg.var atv) (fun tv =>
            rtOddAddr pscr rs (fun ars2 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var he1, ())) (fun (rshe, ()) =>
            rtOddAddr pscr rshe (fun ahe =>
            Expr.load i32 (Arg.var ahe) (fun hv =>
            Expr.store (Arg.var hv) (Arg.var ars2)
              (Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.var he1, ())) (fun (rshe2, ()) =>
              rtOddAddr pscr rshe2 (fun ahe2 =>
              Expr.store (Arg.var tv) (Arg.var ahe2)
                (Expr.jump JsInit.fst (Arg.var ii, Arg.var he1, Arg.imm 0, ()))))))))))))))))
        (Expr.jump Jout ())))
    Blocks.nil) (fun Jh => Expr.jump Jh.fst (Arg.var ii0, Arg.var rn, ()))

private theorem rt_heap_sort_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {cv scap nb : Nat} {rl : BitVec 32}
    {pscr rs re ii0 : Val i64} {scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Jout : Cont []}
    (hscap_lt : scap < dimacsBound) (hrs_lt : rs.toNat < re.toNat)
    (hre_le : re.toNat ≤ nb) (hrn1 : 1 < (re - rs).toNat)
    (hii0 : ii0.toNat = (re - rs).toNat / 2)
    (hrun0 : RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl scr0)
    (hm0 : (array (t := i32) pscr scr0 ⋆ R) m0)
    (hJout : ∀ scrF mF,
      BinPairsOk F_cur cv scap nb scrF → (array (t := i32) pscr scrF ⋆ R) mF → Jout () mF) :
    wp Γ Q X (rtHeapSortExpr pscr rs ii0 (re - rs) Jout) m0 := by
  unfold dimacsBound at hscap_lt
  have hnb2 : 2 * nb ≤ scap := hrun0.1.2.1
  have hrn_eq : (re - rs).toNat = re.toNat - rs.toNat := by bv_omega
  unfold rtHeapSortExpr rtOddAddr
  refine wp_loop_inv (ts := [i64, i64])
    (fun (ii, he, ()) mH => ii.toNat ≤ he.toNat ∧ 1 ≤ he.toNat ∧ he.toNat ≤ (re - rs).toNat ∧
      ∃ scrH, RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl scrH ∧
      (array (t := i32) pscr scrH ⋆ R) mH)
    (fun (ii, he, ()) _ => ii.toNat + he.toNat) ?_ ?_
  · intro _ hLoopH
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨by omega, by omega, Nat.le_refl _, scr0, hrun0, hm0⟩
  · rintro _ ⟨ii, he, ⟨⟩⟩ mH ⟨hii_he, hhe_ge, hhe_le, scrH, hrunH, hmH⟩ hLoopH
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hhe_gt1 : 1 < he.toNat := by
            have h1 : (1#64 : BitVec 64).toNat < he.toNat := by assumption
            have h1_eq : (1#64 : BitVec 64).toNat = 1 := rfl
            omega
          refine wp_join_group (ts := [i64, i64, i64])
            (fun (ii', he', root0, ()) mS0 => ii'.toNat ≤ he'.toNat ∧ 1 ≤ he'.toNat ∧
              he'.toNat ≤ (re - rs).toNat ∧ root0.toNat < he'.toNat ∧
              ii'.toNat + he'.toNat < ii.toNat + he.toNat ∧ ∃ scrS0,
              RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl scrS0 ∧
              (array (t := i32) pscr scrS0 ⋆ R) mS0) ?_ ?_
          · rintro _ ⟨ii', he', root0, ⟨⟩⟩ mS0
              ⟨hii'_he', hhe'_ge, hhe'_le, hrt0_lt, hdec, scrS0, hrunS0, hmS0⟩
            rw [Blocks.get_here]; dsimp only
            refine wp_join_group (ts := [i64])
              (fun _ mSF => ∃ scrSF, RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl scrSF ∧
                (array (t := i32) pscr scrSF ⋆ R) mSF) ?_ ?_
            · rintro _ ⟨_, ⟨⟩⟩ mSF ⟨scrSF, hrunSF, hmSF⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic => change ii'.toNat + he'.toNat < ii.toNat + he.toNat; omega
                · ftactic => exact ⟨hii'_he', hhe'_ge, hhe'_le, scrSF, hrunSF, hmSF⟩
            · intro _ hJbrk
              refine wp_loop_inv (ts := [i64])
                (fun (root, ()) mSD => root.toNat < he'.toNat ∧ ∃ scrSD,
                  RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl scrSD ∧
                  (array (t := i32) pscr scrSD ⋆ R) mSD)
                (fun (root, ()) _ => he'.toNat - root.toNat) ?_ ?_
              · intro _ hLoopSD
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨hrt0_lt, scrS0, hrunS0, hmS0⟩
              · rintro _ ⟨root, ⟨⟩⟩ mSD ⟨hrt_lt, scrSD, hrunSD, hmSD⟩ hLoopSD
                rw [Blocks.get_here]; dsimp only
                have hch0_n : ((root <<< (1#64 : BitVec 64)) + 1#64).toNat =
                    2 * root.toNat + 1 := by
                  have := bv64_shl1_bv_toNat (x := root) (by omega); bv_omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hch0_lt : 2 * root.toNat + 1 < he'.toNat := by
                        have hlt : ((root <<< (1#64 : BitVec 64)) + 1#64).toNat < he'.toNat := by
                          assumption
                        omega
                      have hcv2_bd : 2 * (rs.toNat + (2 * root.toNat + 1)) + 1 < scrSD.length := by
                        have := hrunSD.1.1; omega
                      have hcv2_ok := runSliceOk_get hrunSD hre_le
                        (x := rs.toNat + (2 * root.toNat + 1)) (by omega) (by omega) hcv2_bd
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i64, i32])
                            (fun (ch, cv2, ()) mCh => mSD = mCh ∧ root.toNat < ch.toNat ∧
                              ch.toNat < he'.toNat ∧ RunPairOk F_cur cv rl cv2) ?_ ?_
                          · rintro _ ⟨ch, cv2, ⟨⟩⟩ mCh ⟨rfl, hch_gt, hch_lt, hcv2_p⟩
                            rw [Blocks.get_here]; dsimp only
                            have hrv_bd : 2 * (rs.toNat + root.toNat) + 1 < scrSD.length := by
                              have := hrunSD.1.1; omega
                            have hrv_ok := runSliceOk_get hrunSD hre_le
                              (x := rs.toNat + root.toNat) (by omega) (by omega) hrv_bd
                            have hch_bd : 2 * (rs.toNat + ch.toNat) + 1 < scrSD.length := by
                              have := hrunSD.1.1; omega
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  change he'.toNat - ch.toNat < he'.toNat - root.toNat; omega
                              · ftactic =>
                                  refine (fun {s1 s2}
                                      (h1 : s1 = scrSD.set (2 * rs.toNat + 2 * root.toNat + 1) cv2)
                                      (h2 : s2 = s1.set (2 * rs.toNat + 2 * ch.toNat + 1)
                                        (scrSD[2 * rs.toNat + 2 * root.toNat + 1]'(by omega))) =>
                                      ?_)
                                    (by assumption) (by assumption)
                                  subst h1 h2
                                  have hset : (scrSD.set (2 * rs.toNat + 2 * root.toNat + 1)
                                      cv2).set (2 * rs.toNat + 2 * ch.toNat + 1)
                                      (scrSD[2 * rs.toNat + 2 * root.toNat + 1]'(by omega)) =
                                      (scrSD.set (2 * (rs.toNat + root.toNat) + 1) cv2).set
                                        (2 * (rs.toNat + ch.toNat) + 1)
                                        (scrSD[2 * (rs.toNat + root.toNat) + 1]'hrv_bd) := by
                                    congr 1
                                    · congr 1; omega
                                    · omega
                                    · congr 1; omega
                                  have hrun1 := runSliceOk_set_odd hrunSD
                                    (x := rs.toNat + root.toNat) (by omega) (by omega) hcv2_p
                                  have hrun2 : RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl
                                      ((scrSD.set (2 * rs.toNat + 2 * root.toNat + 1) cv2).set
                                        (2 * rs.toNat + 2 * ch.toNat + 1)
                                        (scrSD[2 * rs.toNat + 2 * root.toNat + 1]'(by omega))) := by
                                    rw [hset]
                                    exact runSliceOk_set_odd hrun1 (x := rs.toNat + ch.toNat)
                                      (by omega) (by omega) hrv_ok
                                  exact ⟨hch_lt, _, hrun2, by framecalc⟩
                              · ftactic => exact ⟨scrSD, hrunSD, hmSD⟩
                          · intro _ hJch
                            have hcv2_ok' : RunPairOk F_cur cv rl
                                (scrSD[2 * rs.toNat + 4 * root.toNat + 3]'(by omega)) := by
                              have hi : 2 * rs.toNat + 4 * root.toNat + 3 =
                                  2 * (rs.toNat + (2 * root.toNat + 1)) + 1 := by omega
                              simpa only [hi] using hcv2_ok
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hshl1 : (root <<< (1#64 : BitVec 64)).toNat =
                                      2 * root.toNat := bv64_shl1_bv_toNat (by omega)
                                  have h1_eq : (1#64 : BitVec 64).toNat = 1 := rfl
                                  have hch1_n : ((root <<< (1#64 : BitVec 64)) + 1#64 + 1#64).toNat
                                      = 2 * root.toNat + 2 := by bv_omega
                                  have hch1_lt : 2 * root.toNat + 2 < he'.toNat := by
                                    have hlt : ((root <<< (1#64 : BitVec 64)).toNat +
                                        (1#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) %
                                        2 ^ 64 < he'.toNat := by assumption
                                    rw [hshl1, h1_eq] at hlt; omega
                                  have hcv3_bd :
                                      2 * (rs.toNat + (2 * root.toNat + 2)) + 1 < scrSD.length := by
                                    have := hrunSD.1.1; omega
                                  have hcv3_ok := runSliceOk_get hrunSD hre_le
                                    (x := rs.toNat + (2 * root.toNat + 2)) (by omega) (by omega)
                                    hcv3_bd
                                  have hcv3_ok' : RunPairOk F_cur cv rl
                                      (scrSD[2 * rs.toNat + 4 * root.toNat + 5]'(by omega)) := by
                                    have hi : 2 * rs.toNat + 4 * root.toNat + 5 =
                                        2 * (rs.toNat + (2 * root.toNat + 2)) + 1 := by omega
                                    simpa only [hi] using hcv3_ok
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_group (ts := [i64, i32])
                                        (fun (ch, cv2, ()) mCh2 => mSD = mCh2 ∧
                                          root.toNat < ch.toNat ∧ ch.toNat < he'.toNat ∧
                                          RunPairOk F_cur cv rl cv2) ?_ ?_
                                      · rintro _ ⟨ch, cv2, ⟨⟩⟩ mCh2 h
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact h
                                      · intro _ hJch2
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine ⟨rfl, ?_, ?_, hcv3_ok'⟩
                                              · change root.toNat <
                                                  (root <<< (1#64 : BitVec 64) + 1#64 + 1#64).toNat
                                                omega
                                              · change (root <<< (1#64 : BitVec 64) + 1#64 +
                                                  1#64).toNat < he'.toNat
                                                omega
                                          · ftactic =>
                                              refine ⟨rfl, ?_, ?_, hcv2_ok'⟩
                                              · change root.toNat <
                                                  (root <<< (1#64 : BitVec 64) + 1#64).toNat
                                                omega
                                              · change (root <<< (1#64 : BitVec 64) + 1#64).toNat <
                                                  he'.toNat
                                                omega
                              · ftactic =>
                                  refine ⟨rfl, ?_, ?_, hcv2_ok'⟩
                                  · change root.toNat <
                                      (root <<< (1#64 : BitVec 64) + 1#64).toNat
                                    omega
                                  · change (root <<< (1#64 : BitVec 64) + 1#64).toNat < he'.toNat
                                    omega
                  · ftactic => exact ⟨scrSD, hrunSD, hmSD⟩
          · intro _ hJsInit
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hii_pos : 0 < ii.toNat := by
                    have h0 : (0#64 : BitVec 64).toNat < ii.toNat := by assumption
                    omega
                  have hiim1 : (ii - 1).toNat = ii.toNat - 1 := by bv_omega
                  exact ⟨by omega, hhe_ge, hhe_le, by omega, by omega, scrH, hrunH, hmH⟩
              · ftactic =>
                  have hii_z : ii.toNat = 0 := by
                    have h0 : ¬ ((0#64 : BitVec 64).toNat < ii.toNat) := by assumption
                    have h0_eq : (0#64 : BitVec 64).toNat = 0 := rfl
                    omega
                  have hhem1 : (he - 1).toNat = he.toNat - 1 := by bv_omega
                  have htv_bd : 2 * rs.toNat + 1 < scrH.length := by have := hrunH.1.1; omega
                  have hhe_bd : 2 * (rs.toNat + (he.toNat - 1)) + 1 < scrH.length := by
                    have := hrunH.1.1; omega
                  have htv_ok := runSliceOk_get hrunH hre_le (x := rs.toNat)
                    (by omega) (by omega) htv_bd
                  have hhv_ok := runSliceOk_get hrunH hre_le (x := rs.toNat + (he.toNat - 1))
                    (by omega) (by omega) hhe_bd
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine (fun {s1 s2}
                          (h1 : s1 = scrH.set (2 * rs.toNat + 1)
                            (scrH[2 * rs.toNat + 2 * he.toNat - 1]'(by omega)))
                          (h2 : s2 = s1.set (2 * rs.toNat + 2 * he.toNat - 1)
                            (scrH[2 * rs.toNat + 1]'htv_bd)) => ?_)
                        (by assumption) (by assumption)
                      subst h1 h2
                      have hset : ((scrH.set (2 * rs.toNat + 1)
                          (scrH[2 * rs.toNat + 2 * he.toNat - 1]'(by omega))).set
                          (2 * rs.toNat + 2 * he.toNat - 1) (scrH[2 * rs.toNat + 1]'htv_bd)) =
                          ((scrH.set (2 * rs.toNat + 1)
                            (scrH[2 * (rs.toNat + (he.toNat - 1)) + 1]'hhe_bd)).set
                            (2 * (rs.toNat + (he.toNat - 1)) + 1)
                            (scrH[2 * rs.toNat + 1]'htv_bd)) := by
                        congr 1
                        · congr 1; congr 1; omega
                        · omega
                      have hrun1 := runSliceOk_set_odd hrunH (x := rs.toNat)
                        (by omega) (by omega) hhv_ok
                      have hrun2 : RunSliceOk F_cur cv scap nb rs.toNat re.toNat rl
                          ((scrH.set (2 * rs.toNat + 1)
                            (scrH[2 * rs.toNat + 2 * he.toNat - 1]'(by omega))).set
                            (2 * rs.toNat + 2 * he.toNat - 1) (scrH[2 * rs.toNat + 1]'htv_bd)) := by
                        rw [hset]
                        exact runSliceOk_set_odd hrun1 (x := rs.toNat + (he.toNat - 1))
                          (by omega) (by omega) htv_ok
                      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
                      exact ⟨by omega, by omega, by omega,
                        by change (0#64 : BitVec 64).toNat < _; omega, by omega, _, hrun2,
                        by framecalc⟩
      · ftactic => exact hJout scrH mH hrunH.1 hmH

private def rtSortAndEmitExpr {V : Ty → Type} {K : List Ty → Type}
    (hp pwvec pwstk pscr nlits nb : V i64) : Expr V K [] :=
  Expr.group (sig := [[i64]]) (fun Jrs =>
    Blocks.cons (fun (rs, ()) =>
      Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var rs, Arg.var nb, ())) (fun (brs, ()) =>
      Expr.jnz (Arg.var brs)
        (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1, ()) =>
        Expr.let_ (Op.mk (.shl i64) (Arg.var rs, Arg.var c1, ())) (fun (rs2, ()) =>
        Expr.let_ (Op.mk (.mul i64) (Arg.var rs2, Arg.imm 4, ())) (fun (ors, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pscr, Arg.var ors, ())) (fun (ars, ()) =>
        Expr.load i32 (Arg.var ars) (fun rl =>
        Expr.let_ (Op.mk (.add i64) (Arg.var rs, Arg.imm 1, ())) (fun (re0, ()) =>
        Expr.group (sig := [[i64]]) (fun Jre =>
          Blocks.cons (fun (re, ()) =>
            Expr.group (sig := [[]]) (fun _ =>
              Blocks.cons (fun _ =>
                Expr.let_ (Op.mk (.sub i64) (Arg.var re, Arg.var rs, ())) (fun (rn, ()) =>
                Expr.group (sig := [[]]) (fun _ =>
                  Blocks.cons (fun _ => Expr.jump Jrs.fst (Arg.var re, ())) Blocks.nil)
                  (fun JsRn =>
                  Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var rn, Arg.imm 1, ()))
                    (fun (brn, ()) =>
                  Expr.jnz (Arg.var brn)
                    (Expr.group (sig := [[]]) (fun _ =>
                      Blocks.cons (fun _ => Expr.jump JsRn.fst ()) Blocks.nil)
                      (fun JsAlgo =>
                      Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var rn, Arg.imm 32, ()))
                        (fun (b32, ()) =>
                      Expr.jnz (Arg.var b32)
                        (rtInsertSortExpr pscr rs rn JsAlgo.fst)
                        (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1s, ()) =>
                        Expr.let_ (Op.mk (.lshr i64) (Arg.var rn, Arg.var c1s, ()))
                          (fun (ii0, ()) =>
                        rtHeapSortExpr pscr rs ii0 rn JsAlgo.fst))))))
                    (Expr.jump JsRn.fst ()))))) Blocks.nil)
              (fun Jexit =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var re, Arg.var nb, ()))
                (fun (bre, ()) =>
              Expr.jnz (Arg.var bre)
                (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1e, ()) =>
                Expr.let_ (Op.mk (.shl i64) (Arg.var re, Arg.var c1e, ())) (fun (re2, ()) =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var re2, Arg.imm 4, ())) (fun (ore, ()) =>
                Expr.let_ (Op.mk (.add i64) (Arg.var pscr, Arg.var ore, ())) (fun (are, ()) =>
                Expr.load i32 (Arg.var are) (fun re_l =>
                Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var re_l, Arg.var rl, ()))
                  (fun (beq, ()) =>
                Expr.jnz (Arg.var beq)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var re, Arg.imm 1, ())) (fun (re1, ()) =>
                  Expr.jump Jre.fst (Arg.var re1, ())))
                  (Expr.jump Jexit.fst ()))))))))
                (Expr.jump Jexit.fst ()))))
          Blocks.nil) (fun Jre => Expr.jump Jre.fst (Arg.var re0, ())))))))))
        (rtEmitExpr hp pwvec pwstk pscr nlits nb)))
    Blocks.nil) (fun Jrs => Expr.jump Jrs.fst (Arg.imm 0, ()))

private theorem rt_sort_and_emit_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post []} {X : XPost}
    (hF : FwdFrameOk F) (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    {hp nlits nb : Val i64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {vals lm : List (BitVec 8)} {lvl ar wvec1 wstk1 wsort1 scr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {wlen1 wu1 : BitVec 64} {m0 : Mem 64}
    (hnlits : nlits.toNat = 2 * h.cur_vars.toNat) (hwcap : 0 < h.wcap.toNat)
    (hok1 : DenseRoundtripOk (rtHdr h h.oom wlen1 wu1 h.num_binary) vals lvl lm wvec1 wstk1
      wsort1 scr0)
    (hlm : LitMarksClear h.max_vars.toNat lm)
    (hbp0 : BinPairsOk F_cur h.cur_vars.toNat h.scratch_cap.toNat nb.toNat scr0)
    (hm0 : (Eq ((rtHdr h h.oom wlen1 wu1 h.num_binary).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i8) h.lit_mark lm ⋆
      array (t := i32) h.watch_vec wvec1 ⋆ array (t := i32) h.watch_stk wstk1 ⋆
      array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.scratch_buf scr0 ⋆
      F hp (rtHdr h h.oom wlen1 wu1 h.num_binary) ⋆ R) m0)
    (hQ : ∀ (oom' wlen' wusable' nb' : BitVec 64) (lm' : List (BitVec 8))
        (wvec' wstk' wsort' scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := rtHdr h oom' wlen' wusable' nb'
      DenseRoundtripOk h' vals lvl lm' wvec' wstk' wsort' scr' →
      LitMarksClear h.max_vars.toNat lm' →
      ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk' →
      (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.watch_vec wvec' ⋆
        array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ F hp h' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (rtSortAndEmitExpr hp h.watch_vec h.watch_stk h.scratch_buf nlits nb) m0 := by
  have hsc : h.scratch_cap.toNat < dimacsBound := hok1.scratch_cap_lt
  unfold dimacsBound at hsc
  have hnb2 : 2 * nb.toNat ≤ h.scratch_cap.toNat := hbp0.2.1
  let Rf := Eq ((rtHdr h h.oom wlen1 wu1 h.num_binary).At hp) ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.level lvl ⋆ array (t := i8) h.lit_mark lm ⋆
    array (t := i32) h.watch_vec wvec1 ⋆ array (t := i32) h.watch_stk wstk1 ⋆
    array (t := i32) h.wsort wsort1 ⋆ F hp (rtHdr h h.oom wlen1 wu1 h.num_binary) ⋆ R
  unfold rtSortAndEmitExpr
  refine wp_loop_inv (ts := [i64])
    (fun (rs, ()) mR => rs.toNat ≤ nb.toNat ∧ ∃ scrR,
      BinPairsOk F_cur h.cur_vars.toNat h.scratch_cap.toNat nb.toNat scrR ∧
      (array (t := i32) h.scratch_buf scrR ⋆ Rf) mR)
    (fun (rs, ()) _ => nb.toNat - rs.toNat) ?_ ?_
  · intro _ hLoopR
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨Nat.zero_le _, scr0, hbp0, by dsimp only [Rf, rtHdr]; framecalc⟩
  · rintro _ ⟨rs, ⟨⟩⟩ mR ⟨hrs_le, scrR, hbpR, hmR⟩ hLoopR
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hrs_lt : rs.toNat < nb.toNat := by assumption
          have h2rs_lt : 2 * rs.toNat < scrR.length := by have := hbpR.1; omega
          have hrs1 : (rs + 1).toNat = rs.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            ftactic =>
              let rl := scrR[2 * rs.toNat]'h2rs_lt
              refine wp_loop_inv (ts := [i64])
                (fun (re, ()) mE => mR = mE ∧ rs.toNat < re.toNat ∧ re.toNat ≤ nb.toNat ∧
                  RunSliceOk F_cur h.cur_vars.toNat h.scratch_cap.toNat nb.toNat rs.toNat
                    re.toNat rl scrR)
                (fun (re, ()) _ => nb.toNat - re.toNat) ?_ ?_
              · intro _ hLoopE
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨rfl, by omega, by omega, hbpR, fun k hk1 hk2 => ?_⟩
                    have hkr : k = rs.toNat := by omega
                    subst hkr; exact List.getElem?_eq_getElem h2rs_lt
              · rintro _ ⟨re, ⟨⟩⟩ mE ⟨rfl, hre_gt, hre_le, hrunE⟩ hLoopE
                rw [Blocks.get_here]; dsimp only
                refine wp_join_group (ts := []) (fun () mJ2 => mR = mJ2) ?_ ?_
                · rintro _ ⟨⟩ mJ2 rfl
                  rw [Blocks.get_here]
                  have hrn : (re - rs).toNat = re.toNat - rs.toNat := by bv_omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [])
                        (fun () mS => ∃ scrS,
                          BinPairsOk F_cur h.cur_vars.toNat h.scratch_cap.toNat nb.toNat scrS ∧
                          (array (t := i32) h.scratch_buf scrS ⋆ Rf) mS) ?_ ?_
                      · rintro _ ⟨⟩ mS ⟨scrS, hbpS, hmS⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          · ftactic => change nb.toNat - re.toNat < nb.toNat - rs.toNat; omega
                          · ftactic => exact ⟨hre_le, scrS, hbpS, hmS⟩
                      · intro _ hJsRn
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hrn1 : 1 < (re - rs).toNat := by
                                have h1 : (1#64 : BitVec 64).toNat < (re - rs).toNat := by
                                  assumption
                                have h1_eq : (1#64 : BitVec 64).toNat = 1 := rfl
                                omega
                              refine wp_join_group (ts := [])
                                (fun () mS => ∃ scrS,
                                  BinPairsOk F_cur h.cur_vars.toNat h.scratch_cap.toNat nb.toNat
                                    scrS ∧
                                  (array (t := i32) h.scratch_buf scrS ⋆ Rf) mS) ?_ ?_
                              · rintro _ ⟨⟩ mS ⟨scrS, hbpS, hmS⟩
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨scrS, hbpS, hmS⟩
                              · intro _ hJsAlgo
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact rt_insert_sort_wp hok1.scratch_cap_lt hre_gt hre_le
                                        hrn1 hrunE hmR
                                        (fun scrF mF hbpF hmF => hJsAlgo () mF ⟨scrF, hbpF, hmF⟩)
                                  · ftactic =>
                                      have hshr : ((re - rs) >>> (1 : Nat)).toNat =
                                          (re - rs).toNat / 2 := by
                                        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                                          Nat.pow_one]
                                      exact rt_heap_sort_wp hok1.scratch_cap_lt hre_gt hre_le hrn1
                                        hshr hrunE hmR
                                        (fun scrF mF hbpF hmF => hJsAlgo () mF ⟨scrF, hbpF, hmF⟩)
                          · ftactic => exact ⟨scrR, hbpR, hmR⟩
                · intro _ hJs2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hre_lt : re.toNat < nb.toNat := by assumption
                        have h2re_lt : 2 * re.toNat < scrR.length := by have := hbpR.1; omega
                        have hre1 : (re + 1).toNat = re.toNat + 1 := by bv_omega
                        sym =>
                          fsteps_nogrp
                          · ftactic => change nb.toNat - (re + 1).toNat < nb.toNat - re.toNat; omega
                          · ftactic =>
                              have heq : scrR[2 * re.toNat]'h2re_lt = rl := by assumption
                              refine ⟨rfl, by omega, by omega, hbpR, fun k hk1 hk2 => ?_⟩
                              by_cases hke : k = re.toNat
                              · subst hke; rw [List.getElem?_eq_getElem h2re_lt, heq]
                              · exact hrunE.2 k hk1 (by omega)
                          · ftactic => rfl
                    · ftactic => rfl
      · ftactic =>
          exact rt_emit_wp hF hPush hnlits hwcap { hok1 with scr_len := hbpR.1 } hlm hbpR
            (by dsimp only [Rf, rtHdr] at hmR ⊢; framecalc) hQ

/-- `F`-framed WP soundness proof for `kissat_forward_dense_roundtrip`. -/
public theorem kissat_forward_dense_roundtrip_wp_framed (Γ : Env) (F : FwdExtraFrame)
    (hF : FwdFrameOk F)
    (hFlush : Γ.Has "kissat_forward_flush_large" (forwardFlushLargeSpecWith F))
    (hFlushBin : Γ.Has "kissat_flush_binary_watches" (flushBinaryWatchesSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F)) :
    ∀ a m Q X, forwardDenseRoundtripSpecWith F a m Q X →
      Func.wp Γ kissat_forward_dense_roundtrip_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, alen, ar, vals, lvl, lm0, wvec0, wstk0, wsort0, scr0, R,
    hok0, hlm0, hmw0, hm0, hQ⟩
  have hmx := hok0.max_vars_lt; have hwc := hok0.wcap_lt; have hsc := hok0.scratch_cap_lt
  have hcv_le := hok0.cur_vars_le
  unfold dimacsBound at hmx hwc hsc
  have hself : (((h.set_oom h.oom).set_wlen h.wlen).set_wusable h.wusable).set_num_binary
      h.num_binary = h := rtHdr_self h
  unfold Func.wp kissat_forward_dense_roundtrip_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ h.oom h.wlen h.wusable h.num_binary lm0 wvec0 wstk0 wsort0 scr0 m0
          (by rw [hself]; exact hok0) hlm0 hmw0 (by rw [hself]; exact hm0)
    · ftactic =>
        refine wp_call_of_spec _ _ (hFlush (hp, ()) m0 _ X ?_)
        refine ⟨h, wvec0, wstk0, wsort0,
          array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
            array (t := i8) h.lit_mark lm0 ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R,
          rt_ok_to_flushLargeOk hok0, modeWatchesInv_layout hmw0, ?_, ?_⟩
        · framecalc
        · intro wlen1 wu1 wvec1 wstk1 wsort1 m1
          dsimp only; intro hfl1 hlay1 hmode1 hm1
          have hok1 := rt_ok_after_flush hok0 hfl1
          have hmw1 := hmode1 F_cur alen ar hmw0
          have hh1 : (((h.set_oom h.oom).set_wlen wlen1).set_wusable wu1).set_num_binary
              h.num_binary = (h.set_wlen wlen1).set_wusable wu1 := by cases h; rfl
          have hret1 : ∀ lm1' scr1' m1',
              DenseRoundtripOk (rtHdr h h.oom wlen1 wu1 h.num_binary) vals lvl lm1' wvec1 wstk1
                wsort1 scr1' →
              LitMarksClear h.max_vars.toNat lm1' →
              (Eq ((rtHdr h h.oom wlen1 wu1 h.num_binary).At hp) ⋆ array (t := i8) h.values vals ⋆
                array (t := i32) h.level lvl ⋆ array (t := i8) h.lit_mark lm1' ⋆
                array (t := i32) h.watch_vec wvec1 ⋆ array (t := i32) h.watch_stk wstk1 ⋆
                array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.scratch_buf scr1' ⋆
                F hp (rtHdr h h.oom wlen1 wu1 h.num_binary) ⋆ R) m1' →
              Q () m1' := fun lm1' scr1' m1' h1 h2 h3 =>
            hQ h.oom wlen1 wu1 h.num_binary lm1' wvec1 wstk1 wsort1 scr1' m1' h1 h2 hmw1 h3
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hret1 lm0 scr0 m1 (by rw [hh1]; exact hok1) hlm0
                  (by rw [hh1]; framecalc)
            · ftactic =>
                exact hret1 lm0 scr0 m1 (by rw [hh1]; exact hok1) hlm0
                  (by rw [hh1]; framecalc)
            · ftactic =>
                have hwcap_pos : 0 < h.wcap.toNat := by
                  have hne : h.wcap ≠ 0#64 := by assumption
                  have := Nat.eq_zero_or_pos h.wcap.toNat
                  rcases this with hz | hpos
                  · exfalso; apply hne; exact BitVec.eq_of_toNat_eq hz
                  · exact hpos
                have hnlits : (h.cur_vars <<< (1#64 : BitVec 64)).toNat = 2 * h.cur_vars.toNat :=
                  bv64_shl1_bv_toNat (by omega)
                have hscap : (h.scratch_cap >>> (1 : Nat)).toNat = h.scratch_cap.toNat / 2 := by
                  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                have hm1' : (Eq ((rtHdr h h.oom wlen1 wu1 h.num_binary).At hp) ⋆
                    array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
                    array (t := i8) h.lit_mark lm0 ⋆ array (t := i32) h.watch_vec wvec1 ⋆
                    array (t := i32) h.watch_stk wstk1 ⋆ array (t := i32) h.wsort wsort1 ⋆
                    array (t := i32) h.scratch_buf scr0 ⋆
                    F hp (rtHdr h h.oom wlen1 wu1 h.num_binary) ⋆ R) m1 := by
                  dsimp only [rtHdr]; rw [hh1]; framecalc
                refine wp_loop_inv (ts := [i64, .bool, i64])
                  (fun (nb, _, l, ()) mL => l.toNat ≤ 2 * h.cur_vars.toNat ∧ ∃ lmL scrL,
                    lmL.length = 2 * h.max_vars.toNat ∧ LitMarksClear h.max_vars.toNat lmL ∧
                    BinPairsOk F_cur h.cur_vars.toNat h.scratch_cap.toNat nb.toNat scrL ∧
                    (Eq ((rtHdr h h.oom wlen1 wu1 h.num_binary).At hp) ⋆
                      array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
                      array (t := i8) h.lit_mark lmL ⋆ array (t := i32) h.watch_vec wvec1 ⋆
                      array (t := i32) h.watch_stk wstk1 ⋆ array (t := i32) h.wsort wsort1 ⋆
                      array (t := i32) h.scratch_buf scrL ⋆
                      F hp (rtHdr h h.oom wlen1 wu1 h.num_binary) ⋆ R) mL)
                  (fun (_, _, l, ()) _ => 2 * h.cur_vars.toNat - l.toNat) ?_ ?_
                · intro _ hLoop
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨Nat.zero_le _, lm0, scr0, hok0.lm_len, hlm0,
                        binPairsOk_empty hok0.scr_len, hm1'⟩
                · rintro _ ⟨nb, ov, l, ⟨⟩⟩ mL ⟨hl_le, lmL, scrL, hlmL, hclrL, hbpL, hmL⟩ hLoop
                  rw [Blocks.get_here]; dsimp only
                  refine wp_join_group (ts := []) (fun () mJ => mL = mJ) ?_ ?_
                  · rintro _ ⟨⟩ mJ rfl
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_call_of_spec _ _ (hFlushBin (hp, ()) mL _ X ?_)
                          refine ⟨rtHdr h h.oom wlen1 wu1 h.num_binary, F_cur, alen, ar, vals, lvl,
                            wvec1, wstk1, wsort1,
                            array (t := i8) h.lit_mark lmL ⋆ array (t := i32) h.scratch_buf scrL ⋆
                              R,
                            hok0.max_vars_lt, hok0.wcap_lt, hok0.cur_vars_le, hfl1.wlen_le,
                            hok0.vals_len, hok0.lvl_len, hfl1.wvec_len, hfl1.wstk_len,
                            hfl1.wsort_len, hmw1, ?_, ?_⟩
                          · dsimp only [rtHdr]; framecalc
                          · intro wlen2 wu2 nb2 wvec2 wstk2 wsort2 m2
                            dsimp only; intro hwl2 hwv2 hws2 hso2 hmw2 hm2
                            have hh2 := rtHdr_set_wlen_wu_nb h h.oom wlen1 wu1 h.num_binary
                              wlen2 wu2 nb2
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine hQ h.oom wlen2 wu2 nb2 lmL wvec2 wstk2 wsort2 scrL m2
                                  { hok0 with
                                    wlen_le := hwl2, lm_len := hlmL, wvec_len := hwv2,
                                    wstk_len := hws2, wsort_len := hso2, scr_len := hbpL.1 }
                                  hclrL hmw2 ?_
                                rw [hh2] at hm2; framecalc
                      · ftactic =>
                          have hokL : DenseRoundtripOk (rtHdr h h.oom wlen1 wu1 h.num_binary) vals
                              lvl lmL wvec1 wstk1 wsort1 scrL :=
                            { (by dsimp only [rtHdr]; rw [hh1]; exact hok1 :
                                DenseRoundtripOk (rtHdr h h.oom wlen1 wu1 h.num_binary)
                                  vals lvl lm0 wvec1 wstk1 wsort1 scr0) with
                              lm_len := hlmL, scr_len := hbpL.1 }
                          exact rt_sort_and_emit_wp hF hPush hnlits hwcap_pos hokL hclrL hbpL hmL hQ
                  · intro _ hJs1
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic =>
                          have hovF : ov = false := by cases ov <;> simp_all
                          subst hovF
                          have hl_lt : l.toNat < 2 * h.cur_vars.toNat := by
                            have hlt : l.toNat < (h.cur_vars <<< (1#64 : BitVec 64)).toNat := by
                              assumption
                            rw [bv64_shl1_bv_toNat (by omega)] at hlt; exact hlt
                          have hwv1 : wvec1.length = 4 * h.max_vars.toNat := hfl1.wvec_len
                          have h0_lt : 2 * l.toNat < wvec1.length := by omega
                          have h1_lt : 2 * l.toNat + 1 < wvec1.length := by omega
                          have hl1 : (l + 1).toNat = l.toNat + 1 := by bv_omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              let offv := (wvec1[2 * l.toNat]'h0_lt).setWidth 64
                              let szv := (wvec1[2 * l.toNat + 1]'h1_lt).setWidth 64
                              have hoff_eq : offv.toNat = watchOff wvec1 l.toNat := by
                                dsimp only [offv]; unfold watchOff
                                rw [Dense.bv32_setWidth64_toNat, List.getElem?_eq_getElem h0_lt,
                                  Option.getD_some]
                              have hsz_eq : szv.toNat = watchSize wvec1 l.toNat := by
                                dsimp only [szv]; unfold watchSize
                                rw [Dense.bv32_setWidth64_toNat, List.getElem?_eq_getElem h1_lt,
                                  Option.getD_some]
                              have hws_bd : offv.toNat + szv.toNat ≤ wstk1.length := by
                                have := hlay1.bounds l.toNat hl_lt
                                have hwl1 : wlen1.toNat ≤ h.wcap.toNat := hfl1.wlen_le
                                have hws1 : wstk1.length = h.wcap.toNat := hfl1.wstk_len
                                omega
                              have hws_lt : wstk1.length < 2 * dimacsBound := by
                                rw [hfl1.wstk_len]; exact hok0.wcap_lt
                              have hslice := rtModeSliceOk_of_mode hmw1 hl_lt
                              rw [← hoff_eq, ← hsz_eq] at hslice
                              refine wp_join_group (ts := [i64, .bool])
                                (fun (nb2, _, ()) m2 => ∃ lm2 scr2,
                                  lm2.length = 2 * h.max_vars.toNat ∧
                                  LitMarksClear h.max_vars.toNat lm2 ∧
                                  BinPairsOk F_cur h.cur_vars.toNat h.scratch_cap.toNat nb2.toNat
                                    scr2 ∧
                                  (Eq ((rtHdr h h.oom wlen1 wu1 h.num_binary).At hp) ⋆
                                    array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
                                    array (t := i8) h.lit_mark lm2 ⋆
                                    array (t := i32) h.watch_vec wvec1 ⋆
                                    array (t := i32) h.watch_stk wstk1 ⋆
                                    array (t := i32) h.wsort wsort1 ⋆
                                    array (t := i32) h.scratch_buf scr2 ⋆
                                    F hp (rtHdr h h.oom wlen1 wu1 h.num_binary) ⋆ R) m2) ?_ ?_
                              · rintro _ ⟨nb2, ov2, ⟨⟩⟩ m2 ⟨lm2, scr2, hlm2, hclr2, hbp2, hm2⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      change 2 * h.cur_vars.toNat - (l + 1).toNat <
                                        2 * h.cur_vars.toNat - l.toNat; omega
                                  · ftactic => exact ⟨by omega, lm2, scr2, hlm2, hclr2, hbp2, hm2⟩
                              · intro _ hJs2
                                have hl_vl : l.toNat < vals.length := by
                                  have := hok0.vals_len; omega
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine wp_join_group (ts := [i64, .bool, i64])
                                        (fun (nbA, ovA, _, ()) mA => ∃ lmA scrA,
                                          lmA.length = 2 * h.max_vars.toNat ∧
                                          BinPairsOk F_cur h.cur_vars.toNat h.scratch_cap.toNat
                                            nbA.toNat scrA ∧
                                          (∀ x < 2 * h.cur_vars.toNat, lmA[x]? ≠ some 0#8 →
                                            RTSliceContainsBin wstk1 offv.toNat szv.toNat x) ∧
                                          (∀ x, 2 * h.cur_vars.toNat ≤ x →
                                            x < 2 * h.max_vars.toNat →
                                            lmA[x]?.getD 0#8 = 0#8) ∧
                                          (Eq ((rtHdr h h.oom wlen1 wu1 h.num_binary).At hp) ⋆
                                            array (t := i8) h.values vals ⋆
                                            array (t := i32) h.level lvl ⋆
                                            array (t := i8) h.lit_mark lmA ⋆
                                            array (t := i32) h.watch_vec wvec1 ⋆
                                            array (t := i32) h.watch_stk wstk1 ⋆
                                            array (t := i32) h.wsort wsort1 ⋆
                                            array (t := i32) h.scratch_buf scrA ⋆
                                            F hp (rtHdr h h.oom wlen1 wu1 h.num_binary) ⋆ R) mA)
                                        ?_ ?_
                                      · rintro _ ⟨nbA, ovA, _, ⟨⟩⟩ mA
                                          ⟨lmA, scrA, hlmA, hbpA, hdirtyA, hhiA, hmA⟩
                                        rw [Blocks.get_here]; dsimp only
                                        refine rt_clear_lm_wp hcv_le hnlits hlmA hws_bd hws_lt
                                          hslice hdirtyA hhiA
                                          (R := Eq ((rtHdr h h.oom wlen1 wu1 h.num_binary).At hp) ⋆
                                            array (t := i8) h.values vals ⋆
                                            array (t := i32) h.level lvl ⋆
                                            array (t := i32) h.watch_vec wvec1 ⋆
                                            array (t := i32) h.wsort wsort1 ⋆
                                            array (t := i32) h.scratch_buf scrA ⋆
                                            F hp (rtHdr h h.oom wlen1 wu1 h.num_binary) ⋆ R)
                                          (by dsimp only [rtHdr]; framecalc) ?_
                                        intro lmF mF hlmF hclrF hmF
                                        exact hJs2 (nbA, ovA, ()) mF
                                          ⟨lmF, scrA, hlmF, hclrF, hbpA,
                                            by dsimp only [rtHdr] at hmF ⊢; framecalc⟩
                                      · intro _ hJa2
                                        refine rt_scan_slice_wp hcv_le hok0.max_vars_lt hnlits
                                          hscap hok0.scratch_cap_lt hl_lt hok0.vals_len hlmL
                                          hws_bd hws_lt hslice hclrL hbpL
                                          (R := Eq ((rtHdr h h.oom wlen1 wu1 h.num_binary).At hp) ⋆
                                            array (t := i32) h.level lvl ⋆
                                            array (t := i32) h.watch_vec wvec1 ⋆
                                            array (t := i32) h.wsort wsort1 ⋆
                                            F hp (rtHdr h h.oom wlen1 wu1 h.num_binary) ⋆ R)
                                          (by dsimp only [rtHdr]; framecalc) ?_
                                        intro nb' ov' pfin lm' scr' m' hlm' hbp' hdirty' hhi' hm'
                                        exact hJa2 (nb', ov', pfin, ()) m'
                                          ⟨lm', scr', hlm', hbp', hdirty', hhi',
                                            by dsimp only [rtHdr] at hm' ⊢; framecalc⟩
                                  · ftactic => exact ⟨lmL, scrL, hlmL, hclrL, hbpL, hmL⟩
                      · ftactic => rfl

/-- Canonical empty-frame WP soundness proof for `kissat_forward_dense_roundtrip`. -/
public theorem kissat_forward_dense_roundtrip_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_forward_flush_large" forwardFlushLargeSpec)
    (hFlushBin : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, forwardDenseRoundtripSpec a m Q X →
      Func.wp Γ kissat_forward_dense_roundtrip_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F_cur, alen, ar, vals, lvl, lm, wvec, wstk, wsort, scr, R,
    hok, hlm, hmw, hm, hQ⟩
  exact kissat_forward_dense_roundtrip_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (forwardFlushLargeSpecWith_emp_of_spec hFlush) hFlushBin hPush
    (hp, ()) m Q X
    ⟨h, F_cur, alen, ar, vals, lvl, lm, wvec, wstk, wsort, scr, R, hok, hlm, hmw,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun oom' wl' wu' nb' lm' wvec' wstk' wsort' scr' m' hok' hlm' hmw' hm' =>
        hQ oom' wl' wu' nb' lm' wvec' wstk' wsort' scr' m' hok' hlm' hmw'
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward

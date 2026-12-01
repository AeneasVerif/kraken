/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bDefCore
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.ControlComb

/-!
# Post-Init Kitten Watch / Solve / Core WP Proofs (`Proofs.Definition.M7bDefK6`)

Zero `Src.*`, zero `Proof.*`, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

private theorem m7b_solve_and_core_wp
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hE : DefEntryOps Entry) (hPost : DefUnitPostOps Post) (hF : DefUnitFrameOps F)
    {Γ : Env}
    (hΓ_s : Γ.Has "kissat_def_kitten_solve_fallback" defKittenSolveFallbackSpec)
    (hΓ_c : Γ.Has "kissat_def_kitten_core_fallback" defKittenCoreFallbackSpec)
    (hΓ_cu : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F))
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : LeanQbe.T.Post []} {X : XPost}
    {v np nn pl nl nc : BitVec 32}
    {tmp exp tmk scrPre sl : List (BitVec 32)} {m_w : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hv : DefValsOk F_cur h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (hcap : m7DefMinCap ≤ h0.scratch_cap.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hent_p : ∀ i < np.toNat, Entry F_cur h0 vs0 pl.toNat (vs0.scratch_buf[0 + i]?.getD 0#32))
    (hent_n : ∀ j < nn.toNat,
      Entry F_cur h0 vs0 nl.toNat (vs0.scratch_buf[512 + j]?.getD 0#32))
    (hnc : nc.toNat ≤ 128) (hsl_orig : sl[khOrigNc]? = some nc)
    (hk6_w : K6BufOk sl)
    (hs_w : M7bSlabInv Post F F_cur hp h0 vs0 R h0.fuel tmp exp tmk scrPre sl m_w)
    (hQ : ∀ h' vs' m',
      Post F_cur (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
      Q () m') :
    let scr := h0.scratch_buf
    let k := scr + 4384#64
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_def_kitten_solve_fallback"
        (Arg.var hp, Arg.var k, Arg.imm 512, ()) fun c220 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64) (Arg.var c220.1, Arg.imm 20, ())) fun p221 =>
      Expr.jnz (Arg.var p221.1) (
      Expr.ret ()) (
      Expr.call (as := [i64]) (bs := []) "kissat_def_kitten_core_fallback" (Arg.var k, ())
        fun _c222 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 2, ())) fun p223 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p223.1, Arg.imm 4, ())) fun p224 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p224.1, ())) fun p225 =>
      Expr.load i32 (Arg.var p225.1) fun ld226 =>
      Expr.group (sig := [[i32, .bool, .bool, .bool]]) (fun J227 => Blocks.cons (fun q228 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q228.1, Arg.var ld226, ())) fun p229 =>
      Expr.jnz (Arg.var p229.1) (
      Expr.group (sig := [[.bool, .bool, .bool]]) (fun _J230 => Blocks.cons (fun q231 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q228.1, Arg.imm 1, ())) fun p232 =>
      Expr.jump (J227).1 (Arg.var p232.1, Arg.var q231.1, Arg.var ((q231).2).1,
        Arg.var (((q231).2).2).1, ())) (Blocks.nil)) fun J233 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2144, Arg.var q228.1, ())) fun p234 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p234.1, ())) fun p235 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p235.1, Arg.imm 4, ())) fun p236 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p236.1, ())) fun p237 =>
      Expr.load i32 (Arg.var p237.1) fun ld238 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld238, Arg.imm 2147483648, ())) fun p239 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32) (Arg.var p239.1, Arg.imm 0, ())) fun p240 =>
      Expr.jnz (Arg.var p240.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2400, Arg.var q228.1, ())) fun p241 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p241.1, ())) fun p242 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p242.1, Arg.imm 4, ())) fun p243 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p243.1, ())) fun p244 =>
      Expr.load i32 (Arg.var p244.1) fun ld245 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld245, Arg.imm 1023, ())) fun p246 =>
      Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld245, Arg.imm 10, ())) fun p247 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var p247.1, Arg.imm 0, ())) fun p248 =>
      Expr.group (sig := [[i32]]) (fun _J249 => Blocks.cons (fun q250 =>
      Expr.group (sig := [[.bool, .bool]]) (fun _J251 => Blocks.cons (fun q252 =>
      Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p246.1, Arg.imm 5, ())) fun p253 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q250.1, Arg.var p253.1, ())) fun p254 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p254.1, ())) fun p255 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p255.1, Arg.imm 4, ())) fun p256 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p256.1, ())) fun p257 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p254.1, ())) fun p258 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p258.1, Arg.imm 4, ())) fun p259 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p259.1, ())) fun p260 =>
      Expr.load i32 (Arg.var p260.1) fun ld261 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p246.1, Arg.imm 31, ())) fun p262 =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.imm 1, Arg.var p262.1, ())) fun p263 =>
      Expr.let_ (Op.mk (OpCode.or i32) (Arg.var ld261, Arg.var p263.1, ())) fun p264 =>
      Expr.store (t := i32) (Arg.var p264.1) (Arg.var p257.1) (
      Expr.jump (J233).1 (Arg.imm true, Arg.var q252.1,
        Arg.var ((q252).2).1, ()))) (Blocks.nil)) fun J265 =>
      Expr.jnz (Arg.var p248.1) (
      Expr.jump (J265).1 (Arg.imm true, Arg.var ((((q228).2).2).2).1, ())) (
      Expr.jump (J265).1 (Arg.var (((q228).2).2).1, Arg.imm true, ()))) (Blocks.nil)) fun J266 =>
      Expr.jnz (Arg.var p248.1) (
      Expr.jump (J266).1 (Arg.imm 1024, ())) (
      Expr.jump (J266).1 (Arg.imm 1040, ()))) (
      Expr.jump (J233).1 (Arg.var ((q228).2).1, Arg.var (((q228).2).2).1,
        Arg.var ((((q228).2).2).2).1, ()))) (
      Expr.group (sig := [[]]) (fun _J267 => Blocks.cons (fun _ =>
        Expr.ret ()) (Blocks.nil)) fun J269 =>
      Expr.jnz (Arg.var ((q228).2).1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p270 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p270.1, Arg.imm 4, ())) fun p271 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p271.1, ())) fun p272 =>
      Expr.store (t := i32) (Arg.imm 1) (Arg.var p272.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p273 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p273.1, Arg.imm 4, ())) fun p274 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p274.1, ())) fun p275 =>
      Expr.store (t := i32) (Arg.imm 1) (Arg.var p275.1) (
      Expr.group (sig := [[]]) (fun _J276 => Blocks.cons (fun _ =>
        Expr.jump (J269).1 ()) (Blocks.nil)) fun J278 =>
      Expr.group (sig := [[]]) (fun _J279 => Blocks.cons (fun _ =>
        Expr.group (sig := [[]]) (fun _J281 => Blocks.cons (fun _ =>
          Expr.jump (J278).1 ()) (Blocks.nil)) fun J283 =>
        Expr.jnz (Arg.var (((q228).2).2).1) (
        Expr.jnz (Arg.var ((((q228).2).2).2).1) (
        Expr.jump (J283).1 ()) (
        Expr.group (sig := [[]]) (fun _J284 => Blocks.cons (fun _ =>
          Expr.jump (J283).1 ()) (Blocks.nil)) fun J286 =>
        Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
          (Arg.var hp, Arg.var v, Arg.var pl, Arg.imm 0, Arg.var np, Arg.imm 1024, ())
          fun c287 =>
        Expr.jnz (Arg.var c287.1) (
        Expr.jump (J286).1 ()) (
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p288 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p288.1, Arg.imm 4, ())) fun p289 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p289.1, ())) fun p290 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var p290.1) (
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p291 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p291.1, Arg.imm 4, ())) fun p292 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p292.1, ())) fun p293 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var p293.1) (
        Expr.jump (J286).1 ()))))) (
        Expr.jump (J283).1 ())) (Blocks.nil)) fun J294 =>
      Expr.jnz (Arg.var (((q228).2).2).1) (
      Expr.jump (J294).1 ()) (
      Expr.jnz (Arg.var ((((q228).2).2).2).1) (
      Expr.group (sig := [[]]) (fun _J295 => Blocks.cons (fun _ =>
        Expr.jump (J278).1 ()) (Blocks.nil)) fun J297 =>
      Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
        (Arg.var hp, Arg.var v, Arg.var nl, Arg.imm 512, Arg.var nn, Arg.imm 1040, ()) fun c298 =>
      Expr.jnz (Arg.var c298.1) (
      Expr.jump (J297).1 ()) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p299 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p299.1, Arg.imm 4, ())) fun p300 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p300.1, ())) fun p301 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p301.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p302 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p302.1, Arg.imm 4, ())) fun p303 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p303.1, ())) fun p304 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p304.1) (
      Expr.jump (J297).1 ())))) (
      Expr.jump (J294).1 ()))))) (
      Expr.jump (J269).1 ()))) (Blocks.nil)) fun J305 =>
      Expr.jump (J305).1 (Arg.imm 0, Arg.imm false, Arg.imm false,
        Arg.imm false, ()))) m_w := by
  intro scr k
  have hs_w' := hs_w
  rcases hs_w' with ⟨_, _, hpre_len0, hfull_len0, htmp_len0, hexp_len0, htmk_len0,
    htmk_z0, _, _, hm_w⟩
  have hhdr0 : h0.set_fuel h0.fuel = h0 := by cases h0; rfl
  rw [hhdr0, m7bHdrAt_eq_dimacs_array64] at hm_w
  refine wp_call_of_spec _ _ (hΓ_s (hp, k, 512#32, ()) _ _ X ?_)
  let vsMidSl : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scrPre ++ sl }
  refine ⟨m7bHdrWords h0, sl,
    Eq (h0.d.At hp) ⋆ array (t := i32) scr scrPre ⋆
      ArrSet h0 (defUnitArrs.filter (· ≠ .scratch_buf)) vsMidSl ⋆ F hp h0 vsMidSl ⋆ R,
    m7bHdrWords_len h0, hk6_w, by dsimp only [scr, k, vsMidSl]; framecalc, ?_⟩
  intro r fuel' sl_s m_s hfuel' hk6_s hsl_s _ _ hsl_s_orig _ hm_s
  rw [m7bHdrWords_fuel] at hfuel'
  have hs_s : M7bSlabInv Post F F_cur hp h0 vs0 R fuel' tmp exp tmk scrPre sl_s m_s :=
    m7bSlabInv_solve hPost hF hl ⟨m_w, hs_w⟩ hfuel' hk6_s hsl_s (by
      have hm_re0 :
          (Eq ((h0.set_fuel fuel').At hp) ⋆ array (t := i32) scr scrPre ⋆
            array (t := i32) k sl_s ⋆
            ArrSet (h0.set_fuel h0.fuel) (defUnitArrs.filter (· ≠ .scratch_buf)) vsMidSl ⋆
            F hp (h0.set_fuel h0.fuel) vsMidSl ⋆ R) m_s := by
        rw [hhdr0, m7bHdrAt_set_fuel]; dsimp only [scr, k]; framecalc
      exact hm_re0)
  have hsl_s2 : sl_s[khOrigNc]? = some nc := hsl_s_orig.trans hsl_orig
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hs_s' := hs_s
        rcases hs_s' with ⟨_, _, _, _, _, _, _, _, hpost_s, hpres_s, _⟩
        have hpres_s' : ∀ i < 1024,
            ({ vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                        scratch_buf := scrPre ++ sl_s } : ArrVals).scratch_buf[i]? =
              vs0.scratch_buf[i]? := hpres_s
        have hm7neg : m7NegOff = 512 := rfl
        exact hQ (h0.set_fuel fuel')
          { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                     scratch_buf := scrPre ++ sl_s } m_s
          hpost_s htmk_z0
          (fun i hi => hpres_s' i (by omega))
          (fun j hj => hpres_s' (m7NegOff + j) (by omega))
          (m7bSlabInv_to_defUnit hs_s)
    · ftactic =>
        refine wp_call_of_spec _ _ (hΓ_c (k, ()) _ _ X ?_)
        refine ⟨sl_s,
          Eq ((h0.set_fuel fuel').At hp) ⋆ array (t := i32) scr scrPre ⋆
            ArrSet (h0.set_fuel fuel') (defUnitArrs.filter (· ≠ .scratch_buf)) vsMidSl ⋆
            F hp (h0.set_fuel fuel') vsMidSl ⋆ R,
          hk6_s, ?_, ?_⟩
        · have hs_s' := hs_s
          rcases hs_s' with ⟨_, _, _, _, _, _, _, _, _, _, hm_s'⟩
          have hcongr_c :
              ArrSet (h0.set_fuel fuel') (defUnitArrs.filter (· ≠ .scratch_buf))
                { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                           scratch_buf := scrPre ++ sl_s } =
                ArrSet (h0.set_fuel fuel') (defUnitArrs.filter (· ≠ .scratch_buf)) vsMidSl :=
            ArrSet.congr_vals (fun a ha => by
              have hna : a ≠ .scratch_buf := by
                simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
              cases a <;> first | exact absurd rfl hna | rfl)
          have hF_c : ∀ m1,
              F hp (h0.set_fuel fuel')
                { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                           scratch_buf := scrPre ++ sl_s } m1 →
              F hp (h0.set_fuel fuel') vsMidSl m1 := fun m1 hm1 => by
            have hcap_eq : (h0.set_fuel fuel').scratch_cap = h0.scratch_cap := by cases h0; rfl
            have hmv_eq : (h0.set_fuel fuel').max_vars = h0.max_vars := by cases h0; rfl
            have hlen_sl : (scrPre ++ sl).length = (h0.set_fuel fuel').scratch_cap.toNat := by
              rw [hcap_eq]; exact hfull_len0
            have hF_step := hF.pres_workScr (hp := hp) (h := h0.set_fuel fuel')
              (vs := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                                scratch_buf := scrPre ++ sl_s })
              (fuel' := fuel') (tmp' := tmp) (wsort' := exp) (tmk' := tmk)
              (gu' := vs0.glue_used) (scr' := scrPre ++ sl)
              (by cases h0; exact Nat.le_refl _) (by rw [hmv_eq]; exact htmp_len0)
              (by rw [hmv_eq]; exact hexp_len0) (by rw [hmv_eq]; exact htmk_len0)
              (hl .glue_used (by decide)) hlen_sl hm1
            have hset_idem : (h0.set_fuel fuel').set_fuel fuel' = h0.set_fuel fuel' := by
              cases h0; rfl
            rwa [hset_idem] at hF_step
          rw [hcongr_c] at hm_s'
          have hm_c0 := m7b_frame_step_slab rfl (by cases h0; rfl) hF_c hm_s'
          rw [show (h0.set_fuel fuel').scratch_buf = scr by cases h0; rfl] at hm_c0
          framecalc
        intro sl_c m_c hsl_c hpres_c hmeta_c hm_c
        have hk6_c := du_k6BufOk_of_core hk6_s hsl_c hpres_c hmeta_c
        have hsl_c2 : sl_c[khOrigNc]? = some nc := by
          rw [hpres_c khOrigNc (by have := hk6_s.1; unfold khOrigNc; omega)
            (Or.inl (by unfold khOrigNc; decide)), hsl_s2]
        have hlen_full_s : (scrPre ++ sl_s).length = h0.scratch_cap.toNat := by
          rw [List.length_append, hsl_s, ← List.length_append, hfull_len0]
        have hm_c1 :
            (Eq ((h0.set_fuel fuel').At hp) ⋆ array (t := i32) scr scrPre ⋆
              array (t := i32) k sl_c ⋆
              ArrSet (h0.set_fuel fuel') (defUnitArrs.filter (· ≠ .scratch_buf))
                { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                           scratch_buf := scrPre ++ sl_s } ⋆
              F hp (h0.set_fuel fuel')
                { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                           scratch_buf := scrPre ++ sl_s } ⋆ R) m_c := by
          have hcongr_c :
              ArrSet (h0.set_fuel fuel') (defUnitArrs.filter (· ≠ .scratch_buf))
                { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                           scratch_buf := scrPre ++ sl_s } =
                ArrSet (h0.set_fuel fuel') (defUnitArrs.filter (· ≠ .scratch_buf)) vsMidSl :=
            ArrSet.congr_vals (fun a ha => by
              have hna : a ≠ .scratch_buf := by
                simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
              cases a <;> first | exact absurd rfl hna | rfl)
          have hF_c : ∀ m1,
              F hp (h0.set_fuel fuel') vsMidSl m1 →
              F hp (h0.set_fuel fuel')
                { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                           scratch_buf := scrPre ++ sl_s } m1 := fun m1 hm1 => by
            have hcap_eq : (h0.set_fuel fuel').scratch_cap = h0.scratch_cap := by cases h0; rfl
            have hmv_eq : (h0.set_fuel fuel').max_vars = h0.max_vars := by cases h0; rfl
            have hF_step := hF.pres_workScr (hp := hp) (h := h0.set_fuel fuel') (vs := vsMidSl)
              (fuel' := fuel') (tmp' := tmp) (wsort' := exp) (tmk' := tmk)
              (gu' := vs0.glue_used) (scr' := scrPre ++ sl_s)
              (by cases h0; exact Nat.le_refl _) (by rw [hmv_eq]; exact htmp_len0)
              (by rw [hmv_eq]; exact hexp_len0) (by rw [hmv_eq]; exact htmk_len0)
              (hl .glue_used (by decide)) (by rw [hcap_eq]; exact hlen_full_s) hm1
            have hset_idem : (h0.set_fuel fuel').set_fuel fuel' = h0.set_fuel fuel' := by
              cases h0; rfl
            rwa [hset_idem] at hF_step
          rw [hcongr_c]
          have hm_c_re :
              (Eq ((h0.set_fuel fuel').At hp) ⋆
                array (t := i32) (h0.set_fuel fuel').scratch_buf scrPre ⋆
                array (t := i32) ((h0.set_fuel fuel').scratch_buf + 4384#64) sl_c ⋆
                ArrSet (h0.set_fuel fuel') (defUnitArrs.filter (· ≠ .scratch_buf)) vsMidSl ⋆
                F hp (h0.set_fuel fuel') vsMidSl ⋆ R) m_c := by
            have hsb : (h0.set_fuel fuel').scratch_buf = h0.scratch_buf := by cases h0; rfl
            rw [hsb]; framecalc
          have hm_c' := m7b_frame_step_slab rfl (by cases h0; rfl) hF_c hm_c_re
          rw [show (h0.set_fuel fuel').scratch_buf = scr by cases h0; rfl] at hm_c'
          exact hm_c'
        have hs_c : M7bSlabInv Post F F_cur hp h0 vs0 R fuel' tmp exp tmk scrPre sl_c m_c :=
          m7bSlabInv_update_slab hPost hF hl ⟨m_s, hs_s⟩ hk6_c hsl_c hm_c1
        have h2_lt : 2 < sl_c.length := by have := hk6_c.1; omega
        rw [(FC.array_isArray i32 4 rfl).split_mul k sl_c 2 h2_lt,
          show BitVec.ofNat 64 (4 * 2) = 8#64 from rfl, cell_i32_eq_bytes] at hm_c1
        clear hm_c
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [← cell_i32_eq_bytes, ← show BitVec.ofNat 64 (4 * 2) = 8#64 from rfl,
              ← (FC.array_isArray i32 4 rfl).split_mul k sl_c 2 h2_lt] at hm_c1
            have hld_nc : sl_c[2] = nc := by
              unfold khOrigNc at hsl_c2
              rw [List.getElem?_eq_getElem h2_lt, Option.some.injEq] at hsl_c2
              exact hsl_c2
            simp only [hld_nc]
            exact m7b_mark_core_loop_wp hE hPost hF hΓ_cu hb hl hv hcap
              hpl_lt hnl_lt hnp hnn hent_p hent_n hnc hsl_c2 hpre_len0 hs_c hQ

public theorem m7b_k6_run_wp
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hE : DefEntryOps Entry) (hPost : DefUnitPostOps Post) (hF : DefUnitFrameOps F)
    (Γ : Env) (hΓ_w : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec)
    (hΓ_s : Γ.Has "kissat_def_kitten_solve_fallback" defKittenSolveFallbackSpec)
    (hΓ_c : Γ.Has "kissat_def_kitten_core_fallback" defKittenCoreFallbackSpec)
    (hΓ_cu : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F))
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : LeanQbe.T.Post []} {X : XPost}
    {v np nn pl nl nc : BitVec 32}
    {tmp exp tmk scrPre slab : List (BitVec 32)} {m : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hv : DefValsOk F_cur h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (hcap : m7DefMinCap ≤ h0.scratch_cap.toNat)
    (hv_lt : v.toNat < h0.cur_vars.toNat) (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hpl : pl = BitVec.ofNat 32 (2 * v.toNat)) (hnl : nl = BitVec.ofNat 32 (2 * v.toNat + 1))
    (hpos : ∀ i < np.toNat, Entry F_cur h0 vs0 (2 * v.toNat) (vs0.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      Entry F_cur h0 vs0 (2 * v.toNat + 1) (vs0.scratch_buf[m7NegOff + j]?.getD 0#32))
    (hnc : nc.toNat ≤ 128)
    (hs_orig : slab[khOrigNc]? = some nc)
    (hs_nc : slab[khNc]? = some nc)
    (hs : M7bSlabInv Post F F_cur hp h0 vs0 R h0.fuel tmp exp tmk scrPre slab m)
    (hQ : ∀ h' vs' m',
      Post F_cur (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
      Q () m') :
    wp Γ Q X
      (m7bK6RunAst (L := Cont)
        hp v np nn h0.scratch_buf (h0.scratch_buf + 4384#64) nc pl nl) m := by
  have hs0 := hs
  rcases hs with ⟨_, hk60, hpre_len0, hfull_len0, htmp_len0, hexp_len0, htmk_len0,
    htmk_z0, _, _, hm0⟩
  have hhdr0 : h0.set_fuel h0.fuel = h0 := by cases h0; rfl
  let vsMid0 : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scrPre ++ slab }
  let scr := h0.scratch_buf
  let k := scr + 4384#64
  have hm7neg : m7NegOff = 512 := rfl
  have hm7def : m7DefMinCap = 8192 := rfl
  have hcv_lt : h0.cur_vars.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hb.cur_vars_le hb.max_vars_lt
  have hd : dimacsBound = 2 ^ 28 := rfl
  have hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat := by
    rw [hpl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat := by
    rw [hnl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hpl_eq : pl.toNat = 2 * v.toNat := by
    rw [hpl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnl_eq : nl.toNat = 2 * v.toNat + 1 := by
    rw [hnl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hent_p : ∀ i < np.toNat,
      Entry F_cur h0 vs0 pl.toNat (vs0.scratch_buf[0 + i]?.getD 0#32) := fun i hi => by
    rw [hpl_eq, Nat.zero_add]; exact hpos i hi
  have hent_n : ∀ j < nn.toNat,
      Entry F_cur h0 vs0 nl.toNat (vs0.scratch_buf[512 + j]?.getD 0#32) := fun j hj => by
    rw [hnl_eq]; exact hneg j hj
  let WatchInv : (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop := fun (ci, sl) m' =>
    ci.toNat ≤ nc.toNat ∧ sl.length = slab.length ∧ K6BufOk sl ∧
    sl[khOrigNc]? = some nc ∧ sl[khNc]? = some nc ∧
    (Eq (h0.At hp) ⋆ array (t := i32) scr scrPre ⋆ array (t := i32) k sl ⋆
      ArrSet h0 (defUnitArrs.filter (· ≠ .scratch_buf)) vsMid0 ⋆ F hp h0 vsMid0 ⋆ R) m'
  unfold m7bK6RunAst
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := BitVec 32 × List (BitVec 32))
        (fun st => (st.1, ())) (fun st => nc.toNat - st.1.toNat) WatchInv ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [hhdr0] at hm0
            exact hJ (0#32, slab) m ⟨Nat.zero_le _, rfl, hk60, hs_orig, hs_nc, hm0⟩
      · rintro J ⟨ci, sl⟩ m_w ⟨hci_le, hsl_len, hk6_w, hsl_orig, hsl_nc, hm_w⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hci_lt : ci.toNat < nc.toNat := by bv_omega
              have hk6_bd : 2912 + (sl[khAcap]?.getD 0#32).toNat ≤ sl.length := hk6_w.1
              have hsl_lt : sl.length < 2 ^ 28 := hk6_w.2.1
              have hmeta_idx : 2144 + ci.toNat < sl.length := by omega
              rw [(FC.array_isArray i32 4 rfl).split_mul k sl (2144 + ci.toNat) hmeta_idx,
                du_core_add_const_ptr 2144 ci (by omega), cell_i32_eq_bytes] at hm_w
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [← cell_i32_eq_bytes, ← du_core_add_const_ptr 2144 ci (by omega),
                    ← (FC.array_isArray i32 4 rfl).split_mul k sl (2144 + ci.toNat)
                      hmeta_idx] at hm_w
                  refine wp_join0 (fun m_j => ∃ sl', WatchInv (ci + 1#32, sl') m_j) ?_ ?_
                  · intro _ m_j ⟨sl', hw_j⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hLoop (ci + 1#32, sl') m_j (by bv_omega) hw_j
                  · intro J_next hJ_next
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hsz_ge :
                              2 ≤ ((sl[2144 + ci.toNat]?.getD 0#32) &&& 65535#32).toNat := by
                            rw [List.getElem?_eq_getElem hmeta_idx, Option.getD_some]
                            exact ‹_›
                          have hci_nc : ci.toNat < (sl[khNc]?.getD 0#32).toNat := by
                            rw [hsl_nc, Option.getD_some]; exact hci_lt
                          have hoff_bd :
                              (sl[1888 + ci.toNat]?.getD 0#32).toNat +
                                ((sl[2144 + ci.toNat]?.getD 0#32) &&& 0xFFFF#32).toNat ≤
                                (sl[khAcap]?.getD 0#32).toNat :=
                            (hk6_w.2.2.2.2 ci.toNat hci_nc).1
                          have hoff_idx : 1888 + ci.toNat < sl.length := by omega
                          rw [(FC.array_isArray i32 4 rfl).split_mul k sl (1888 + ci.toNat)
                            hoff_idx, du_core_add_const_ptr 1888 ci (by omega),
                            cell_i32_eq_bytes] at hm_w
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rw [← cell_i32_eq_bytes, ← du_core_add_const_ptr 1888 ci (by omega),
                                ← (FC.array_isArray i32 4 rfl).split_mul k sl (1888 + ci.toNat)
                                  hoff_idx] at hm_w
                              have h1888_idx : (1888#32 + ci).toNat = 1888 + ci.toNat := by
                                rw [BitVec.toNat_add,
                                  show (1888#32 : BitVec 32).toNat = 1888 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              have h1888_get :
                                  sl[(1888#32 + ci).toNat] = sl[1888 + ci.toNat]?.getD 0#32 := by
                                simp only [h1888_idx]
                                rw [List.getElem?_eq_getElem hoff_idx, Option.getD_some]
                              rw [h1888_get]
                              let off := sl[1888 + ci.toNat]?.getD 0#32
                              have hoff_lt : off.toNat < 2 ^ 28 := by dsimp only [off]; omega
                              have h2912_0 : 2912 + off.toNat < sl.length := by
                                dsimp only [off]; omega
                              have h2912_1 : 2913 + off.toNat < sl.length := by
                                dsimp only [off]; omega
                              have hptr218 :
                                  BitVec.ofNat 64 (4 * (2913 + off.toNat)) =
                                    BitVec.setWidth 64 (2912#32 + off + 1#32) * 4#64 := by
                                apply BitVec.eq_of_toNat_eq
                                have hs1 : (2912#32 + off + 1#32).toNat = 2913 + off.toNat := by
                                  rw [BitVec.toNat_add, BitVec.toNat_add,
                                    show (2912#32 : BitVec 32).toNat = 2912 from rfl,
                                    show (1#32 : BitVec 32).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                  omega
                                have hsw := du_bv32_setWidth64_toNat (2912#32 + off + 1#32)
                                have hmul :
                                    (BitVec.setWidth 64 (2912#32 + off + 1#32) * 4#64).toNat =
                                      4 * (2913 + off.toNat) := by
                                  rw [BitVec.toNat_mul, hsw, hs1,
                                    show (4#64 : BitVec 64).toNat = 4 from rfl,
                                    Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
                                rw [hmul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                              rw [(FC.array_isArray i32 4 rfl).split_mul k sl (2912 + off.toNat)
                                h2912_0, du_core_add_const_ptr 2912 off (by omega),
                                cell_i32_eq_bytes] at hm_w
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [← cell_i32_eq_bytes, ← du_core_add_const_ptr 2912 off
                                    (by omega), ← (FC.array_isArray i32 4 rfl).split_mul k sl
                                    (2912 + off.toNat) h2912_0] at hm_w
                                  rw [(FC.array_isArray i32 4 rfl).split_mul k sl
                                    (2913 + off.toNat) h2912_1, hptr218, cell_i32_eq_bytes] at hm_w
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rw [← cell_i32_eq_bytes, ← hptr218,
                                        ← (FC.array_isArray i32 4 rfl).split_mul k sl
                                          (2913 + off.toNat) h2912_1] at hm_w
                                      have hci_next : (ci + 1#32).toNat ≤ nc.toNat := by
                                        rw [BitVec.toNat_add,
                                          show (1#32 : BitVec 32).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by omega)]
                                        omega
                                      have harg2 : sl[2912 + off.toNat] =
                                          sl[2912 + off.toNat]?.getD 0#32 := by
                                        rw [List.getElem?_eq_getElem h2912_0, Option.getD_some]
                                      have harg3 :
                                          (List.drop (2912 + off.toNat + 1) sl)[0 / 4]'(by
                                            rw [List.length_drop]; omega) =
                                            sl[2913 + off.toNat]?.getD 0#32 := by
                                        rw [← Option.some.injEq, ← List.getElem?_eq_getElem,
                                          List.getElem?_drop, Nat.zero_div,
                                          show 2912 + off.toNat + 1 + 0 = 2913 + off.toNat from
                                            by omega,
                                          List.getElem?_eq_getElem h2912_1, Option.getD_some]
                                      have harg4 : sl[2144 + ci.toNat] &&& 65535 =
                                          sl[2144 + ci.toNat]?.getD 0#32 &&& 65535#32 := by
                                        rw [List.getElem?_eq_getElem hmeta_idx, Option.getD_some]
                                        rfl
                                      dsimp only
                                      rw [harg2, harg3, harg4]
                                      refine wp_call_of_spec _ _
                                        (hΓ_w (k, ci, sl[2912 + off.toNat]?.getD 0#32,
                                          sl[2913 + off.toNat]?.getD 0#32,
                                          sl[2144 + ci.toNat]?.getD 0#32 &&& 65535#32, ())
                                          _ _ X ?_)
                                      refine ⟨sl,
                                        Eq (h0.At hp) ⋆ array (t := i32) scr scrPre ⋆
                                          ArrSet h0 (defUnitArrs.filter (· ≠ .scratch_buf))
                                            vsMid0 ⋆ F hp h0 vsMid0 ⋆ R,
                                        by unfold k6Fixed; omega,
                                        by dsimp only [k, scr]; framecalc, ?_⟩
                                      intro sl' m_w' hsl'_len hpres_w' hm_w'
                                      have hk6_w' := du_k6BufOk_of_watch hk6_w hsl'_len hpres_w'
                                      have hk2_w' : sl'[khOrigNc]? = some nc := by
                                        rw [hpres_w' khOrigNc (by unfold khOrigNc; omega)
                                          (Or.inl (by unfold khOrigNc; decide)), hsl_orig]
                                      have hk1_w' : sl'[khNc]? = some nc := by
                                        rw [hpres_w' khNc (by unfold khNc; omega)
                                          (Or.inl (by unfold khNc; decide)), hsl_nc]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact ⟨sl', hci_next, hsl'_len.trans hsl_len, hk6_w',
                                            hk2_w', hk1_w', by framecalc⟩
                      · ftactic =>
                          have hci_next : (ci + 1#32).toNat ≤ nc.toNat := by
                            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                            omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ⟨sl, hci_next, hsl_len, hk6_w, hsl_orig, hsl_nc, hm_w⟩
          · ftactic =>
              have _hci_eq : ci.toNat = nc.toNat := by bv_omega
              have hs_w : M7bSlabInv Post F F_cur hp h0 vs0 R h0.fuel tmp exp tmk scrPre sl m_w :=
                m7bSlabInv_update_slab hPost hF hl ⟨m, hs0⟩ hk6_w hsl_len (by
                  change (Eq ((h0.set_fuel h0.fuel).At hp) ⋆ array (t := i32) scr scrPre ⋆
                    array (t := i32) k sl ⋆
                    ArrSet h0 (defUnitArrs.filter (· ≠ .scratch_buf)) vsMid0 ⋆
                    F hp h0 vsMid0 ⋆ R) m_w
                  rw [hhdr0]; exact hm_w)
              exact m7b_solve_and_core_wp hE hPost hF hΓ_s hΓ_c hΓ_cu hb hl hv hcap
                hpl_lt hnl_lt hnp hnn hent_p hent_n hnc hsl_orig hk6_w hs_w hQ

end LeanQbe.T.Examples.Kissat.Proofs.Definition

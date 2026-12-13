module

public import LeanQbe.T.Examples.Kissat.PlainSearchLemmas1
import LeanQbe.T.Examples.Kissat.PlainStepTactics
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Examples.Kissat.PlainHeurLemmas1

/-!
# Kissat `D-Plain` Lucky-Assignment `Func.wp` Proofs (`Stage 3`)

Proves parametric `(Γ : Env)` `Func.wp` contracts for the Stage-3 lucky-assignment functions
in `LeanQbe/T/Examples/Kissat/Plain.lean` matching `plainSpecTable`:
1. `plain_lucky_scan_wp` (`plainLuckyScanSpec`)
2. `plain_lucky_wp` (`plainLuckySpec`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Plain

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open Kraken.Bedrock2.Test

section LuckyProofs

open PlainTopTactics
open scoped PlainTopTactics

local syntax (name := tacOm) "om" : tactic
@[local tactic tacOm]
private meta def elabOm : Lean.Elab.Tactic.Tactic := fun _ => PlainHeurTactics.phRunOmega

@[local tactic LeanQbe.T.C0Step.tacticC0_bound]
private meta def elabBound : Lean.Elab.Tactic.Tactic := fun _ => PlainHeurTactics.phRunBound

@[local tactic LeanQbe.T.C0Step.tacticC0_steps]
private meta def elabSteps : Lean.Elab.Tactic.Tactic := fun _ => PlainHeurTactics.phRunSteps

@[local tactic PlainTopTactics.tacPLets]
private meta def elabPLets : Lean.Elab.Tactic.Tactic := fun _ => PlainHeurTactics.phRunPureLets

local syntax (name := tacC0Call) (priority := high) "c0_call" term : tactic
@[local tactic tacC0Call]
private meta def elabCall : Lean.Elab.Tactic.Tactic
  | `(tactic| c0_call $h:term) => PlainHeurTactics.phRunCall h
  | _ => Lean.Elab.throwUnsupportedSyntax

/-! ## 1. `plain_lucky_scan_wp` -/

private theorem plainState_eq_of_luckyScan {s s' : PlainState} {pb : BitVec 64}
    (hd1 : s'.d_cur = s.d_cur) (hd2 : s'.d_val = s.d_val) (hpr : s'.probing = pb) :
    { s with
      vals := s'.vals, lvl := s'.lvl, rsns := s'.rsns, trl := s'.trl, trail_pos := s'.trail_pos,
      trail_end := s'.trail_end, propagated := s'.propagated, cur_level := s'.cur_level,
      tmp_cnt := s'.tmp_cnt, tmp_len := s'.tmp_len, mrk := s'.mrk, tmp := s'.tmp,
      wvec := s'.wvec, arena := s'.arena, arena_len := s'.arena_len, wstk := s'.wstk,
      wlen := s'.wlen, wusable := s'.wusable, arena_garbage := s'.arena_garbage,
      first_reducible := s'.first_reducible, num_irred := s'.num_irred,
      num_redundant := s'.num_redundant, num_binary := s'.num_binary,
      unflushed := s'.unflushed, probing := pb, fuel := s'.fuel, confl_type := s'.confl_type,
      confl_ref := s'.confl_ref, confl_lit0 := s'.confl_lit0, confl_lit1 := s'.confl_lit1,
      oom := s'.oom, min_stk := s'.min_stk, min_clr := s'.min_clr,
      min_clr_len := s'.min_clr_len, min_clr_full := s'.min_clr_full, heur := s'.heur } = s' := by
  cases s; cases s'; dsimp only at hd1 hd2 hpr; subst hd1 hd2 hpr; rfl

private theorem luckyScan_ret {c : PlainCfg} {F0 : CNF Nat} {s s' : PlainState}
    {pb : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]} {r : BitVec 64} {m' : Mem 64}
    (hQ : ∀ r vals' lvl' rsns' trl' tp' te' prop' cl' tc' tl' mrk' tmp' wvec' arena' alen' wstk'
      wlen' wu' ag' fred' ni' nr' nb' unfl' fuel' ctype' cref' c0' c1' oom' mstk' mclr' mcl'
      mcf' heur' m',
      let s' : PlainState := { s with
        vals := vals', lvl := lvl', rsns := rsns', trl := trl', trail_pos := tp',
        trail_end := te', propagated := prop', cur_level := cl', tmp_cnt := tc', tmp_len := tl',
        mrk := mrk', tmp := tmp', wvec := wvec', arena := arena', arena_len := alen',
        wstk := wstk', wlen := wlen', wusable := wu', arena_garbage := ag',
        first_reducible := fred', num_irred := ni', num_redundant := nr', num_binary := nb',
        unflushed := unfl', probing := pb, fuel := fuel', confl_type := ctype', confl_ref := cref',
        confl_lit0 := c0', confl_lit1 := c1', oom := oom', min_stk := mstk', min_clr := mclr',
        min_clr_len := mcl', min_clr_full := mcf', heur := heur' }
      s'.LengthsOk c → (r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) → (r = 10#64 → PlainInv c F0 s') →
      (r = 0#64 → PlainInv c F0 s') → (PlainMem c s' ⋆ R) m' → Q (r, ()) m')
    (hd1 : s'.d_cur = s.d_cur) (hd2 : s'.d_val = s.d_val) (hpr : s'.probing = pb)
    (hlen' : s'.LengthsOk c) (hdom : r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64)
    (h20 : r = 20#64 → F0.Unsat) (h10 : r = 10#64 → PlainInv c F0 s')
    (h0 : r = 0#64 → PlainInv c F0 s') (hm' : (PlainMem c s' ⋆ R) m') : Q (r, ()) m' := by
  have heq := plainState_eq_of_luckyScan hd1 hd2 hpr
  exact hQ r s'.vals s'.lvl s'.rsns s'.trl s'.trail_pos s'.trail_end s'.propagated s'.cur_level
    s'.tmp_cnt s'.tmp_len s'.mrk s'.tmp s'.wvec s'.arena s'.arena_len s'.wstk s'.wlen
    s'.wusable s'.arena_garbage s'.first_reducible s'.num_irred s'.num_redundant s'.num_binary
    s'.unflushed s'.fuel s'.confl_type s'.confl_ref s'.confl_lit0 s'.confl_lit1 s'.oom
    s'.min_stk s'.min_clr s'.min_clr_len s'.min_clr_full s'.heur m'
    (heq.symm ▸ hlen') hdom h20 (fun h => heq.symm ▸ h10 h) (fun h => heq.symm ▸ h0 h)
    (heq.symm ▸ hm')

/-- After assigning unassigned `lit` at `sL.cur_level + 1`, propagating to `sP`, and backtracking
to `sL.cur_level`, the flipped literal `lit ^^^ 1#32` is unassigned in `sB`. -/
private theorem lucky_flip_unassigned {c : PlainCfg} {F0 : CNF Nat} {sL sA sP sB : PlainState}
    {lit : BitVec 32}
    (hcoreL : PlainCoreInv c F0 sL) (hcoreB : PlainCoreInv c F0 sB)
    (hlit : lit.toNat < 2 * c.mv) (hunL : sL.vals[lit.toNat]?.getD 0#8 = 0#8)
    (hA_te : sA.trail_end = sL.trail_end + 1) (hA_cl : sA.cur_level = sL.cur_level + 1)
    (hA_trl : sA.trl = sL.trl.set sL.trail_end lit)
    (hA_lvl : sA.lvl = sL.lvl.set (lit.toNat / 2) (BitVec.ofNat 32 (sL.cur_level + 1)))
    (_hP_te : sA.trail_end ≤ sP.trail_end)
    (hP_trl : ∀ i < sA.trail_end, sP.trl[i]? = sA.trl[i]?)
    (hP_lvl_old : ∀ i < sA.trail_end,
      sP.lvl[(sA.trl[i]?.getD 0#32).toNat / 2]? = sA.lvl[(sA.trl[i]?.getD 0#32).toNat / 2]?)
    (hP_lvl_new : ∀ i, sA.trail_end ≤ i → i < sP.trail_end →
      (sP.lvl[(sP.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = sA.cur_level)
    (hB_trl : sB.trl = sP.trl) (hB_te : sB.trail_end ≤ sP.trail_end)
    (hiff : ∀ i < sP.trail_end,
      ((sP.lvl[(sP.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ sL.cur_level ↔
        i < sB.trail_end)) :
    sB.vals[(lit ^^^ 1#32).toNat]?.getD 0#8 = 0#8 := by
  have hmv := c.hmv; unfold dimacsBound at hmv
  have hte_lt : sL.trail_end < c.mv := hcoreL.trail_end_lt_of_unassigned hlit hunL
  have hcl_le : sL.cur_level ≤ sL.trail_end := hcoreL.cur_level_le
  have hcl1_lt : sL.cur_level + 1 < 2 ^ 32 := by om
  have hxor : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by
    rw [BitVec.toNat_xor]; rfl
  have hnlit_lt : (lit ^^^ 1#32).toNat < 2 * c.mv := by
    rw [hxor]; exact litNeg_lt_two_mul hlit
  have hnvar : (lit ^^^ 1#32).toNat / 2 = lit.toNat / 2 := by
    rw [hxor]; exact litVar_litNeg lit.toNat
  rw [hcoreB.vals_zero_iff hnlit_lt, hnvar]
  intro i hi
  have hli : (sP.lvl[(sP.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ sL.cur_level :=
    (hiff i (by om)).mpr hi
  have hi_lt_sL : i < sL.trail_end := by
    cases Nat.lt_or_ge i sL.trail_end with
    | inl hlt => exact hlt
    | inr hge =>
      by_cases he : i = sL.trail_end
      · subst he
        have ht_at : sA.trl[sL.trail_end]? = some lit := by
          rw [hA_trl, List.getElem?_set_self (by rw [hcoreL.lengths.trl_len]; om)]
        have htp : sP.trl[sL.trail_end]? = some lit := (hP_trl sL.trail_end (by om)).trans ht_at
        have hlp : sP.lvl[lit.toNat / 2]? = sA.lvl[lit.toNat / 2]? := by
          have h := hP_lvl_old sL.trail_end (by om)
          simpa [ht_at] using h
        have hla : sA.lvl[lit.toNat / 2]? = some (BitVec.ofNat 32 (sL.cur_level + 1)) := by
          rw [hA_lvl, List.getElem?_set_self (by rw [hcoreL.lengths.lvl_len]; om)]
        rw [htp] at hli; simp only [Option.getD_some, hlp, hla, bv32_ofNat_toNat hcl1_lt] at hli
        om
      · have hgeA : sA.trail_end ≤ i := by om
        have hnew := hP_lvl_new i hgeA (by om)
        om
  have ht_eq : sB.trl[i]? = sL.trl[i]? := by
    rw [hB_trl, hP_trl i (by om), hA_trl, List.getElem?_set_ne (by om)]
  rw [ht_eq]
  exact (hcoreL.vals_zero_iff hlit).mp hunL i hi_lt_sL

public theorem plain_lucky_scan_wp (Γ : Env)
    (hBt : ∀ args m Q X, plainBacktrackSpec args m Q X →
      Γ "plain_backtrack" [i64, i64] [] args m Q X)
    (hAssign : ∀ args m Q X, plainAssignSpec args m Q X →
      Γ "plain_assign" [i64, i32, i32] [] args m Q X)
    (hProp : ∀ args m Q X, plainPropagateSpec args m Q X →
      Γ "plain_propagate" [i64] [i64] args m Q X)
    (hAnalyze : ∀ args m Q X, plainAnalyzeSpec args m Q X →
      Γ "plain_analyze" [i64] [i64] args m Q X) :
    ∀ args m Q X, plainLuckyScanSpec args m Q X →
      Func.wp Γ plain_lucky_scan_body args m Q X := by
  rintro ⟨h, pos_mode, fwd, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hinv, hm, hQ⟩
  have hmv := c.hmv; unfold dimacsBound at hmv
  p_load (load_arena_mv hm); p_load (load_arena_values hm); p_lets
  refine wp_loop_inv
    (fun (iv, ()) ml => ∃ sL : PlainState,
      sL.d_cur = s.d_cur ∧ sL.d_val = s.d_val ∧ sL.probing = s.probing ∧
      iv.toNat ≤ c.mv ∧ PlainInv c F0 sL ∧ (PlainMem c sL ⋆ R) ml)
    (fun (iv, ()) _ => c.mv - iv.toNat) ?_ ?_
  · intro J hJ; p_lets
    exact hJ (0#64, ()) m ⟨s, rfl, rfl, rfl, Nat.zero_le _, hinv, hm⟩
  · rintro J ⟨iv, ⟨⟩⟩ ml ⟨sL, hd1, hd2, hpr, hile, hinvL, hml⟩ ih
    p_jnz
    refine ⟨fun hilt_b => ?_, fun _ => by
      p_lets
      exact luckyScan_ret hQ hd1 hd2 hpr hinvL.core.lengths (Or.inr (Or.inr (Or.inl rfl)))
        (fun h => by cases h) (fun _ => hinvL) (fun h => by cases h) hml⟩
    have hilt : iv.toNat < c.mv := by
      change iv.ult (BitVec.ofNat 64 c.mv) = true at hilt_b
      simp only [BitVec.ult, decide_eq_true_eq] at hilt_b; om
    have hi1 : (iv + 1#64).toNat = iv.toNat + 1 := by om
    -- v = fwd ? i : (mv - 1ULL - i)
    p_lets
    refine wp_join_group (fun (vv, ()) m_v => m_v = ml ∧ vv.toNat < c.mv) ?_ ?_
    · rintro _ ⟨vv, ⟨⟩⟩ m_v ⟨hm_v, hvlt⟩; subst m_v; p_lets
      -- if (vals[v << 1] == 0) { ... } i = i + 1ULL;
      refine wp_join_group
        (fun (() : Tup Val []) m_if => ∃ sN : PlainState,
          sN.d_cur = s.d_cur ∧ sN.d_val = s.d_val ∧ sN.probing = s.probing ∧
          PlainInv c F0 sN ∧ (PlainMem c sN ⋆ R) m_if)
        (fun _ ⟨⟩ m_if ⟨sN, hd1N, hd2N, hprN, hinvN, hmN⟩ => by
          p_lets
          exact ih (iv + 1#64, ()) m_if (by dsimp; om) ⟨sN, hd1N, hd2N, hprN, by om, hinvN, hmN⟩)
        (fun Jif hJif => by
          have h2v : (vv <<< 1).toNat = 2 * vv.toNat := bv64_shl1_toNat (by om)
          have hvl : sL.vals.length = 2 * c.mv := hinvL.core.lengths.vals_len
          p_load (c0_load_arena_vals (i := vv <<< 1) (by om) hml); p_jnz
          refine ⟨fun hz => ?_,
            fun _ => by p_lets; exact hJif () ml ⟨sL, hd1, hd2, hpr, hinvL, hml⟩⟩
          have hun : sL.vals[2 * vv.toNat]?.getD 0#8 = 0#8 := by
            rw [List.getElem?_eq_getElem (by om), Option.getD_some]
            simpa [h2v] using bv8_sext32_eq_zero hz
          p_load (load_arena_fuel hml); p_jnz
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · -- fuel == 0ULL
            p_lets; c0_call hBt
            refine ⟨c, sL, R, rfl, hinvL.core.lengths, hinvL.core.trail_lits_lt, hml, ?_⟩
            intro valsB lvlB rsnsB teB propB heurB mB sB hlenB _ _ _ _ _ hmB
            p_lets
            exact luckyScan_ret hQ (s' := sB) hd1 hd2 hpr hlenB (Or.inr (Or.inl rfl))
              (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hmB
          · -- fuel != 0ULL
            p_load (load_arena_fuel hml)
            obtain ⟨hok_f, hml1⟩ := store_arena_fuel (sL.fuel - 1) hml
            p_raw_store; refine ⟨hok_f, ?_⟩
            let sF : PlainState := { sL with fuel := sL.fuel - 1 }
            have hcoreF : PlainCoreInv c F0 sF := plainCoreInv_with_fuel hinvL.core (sL.fuel - 1)
            change (PlainMem c sF ⋆ R) _ at hml1
            generalize hmF_eq : storeMem ml i64 (c.hdr + 168) (sL.fuel - 1) = mF at hml1 ⊢
            -- lit = pos_mode ? (u32)(v << 1) : ((u32)(v << 1) | 1u)
            p_lets
            refine wp_join_group
              (fun (lit, ()) m_l => m_l = mF ∧ lit.toNat < 2 * c.mv ∧ lit.toNat / 2 = vv.toNat)
              ?_ ?_
            · rintro _ ⟨lit, ⟨⟩⟩ m_l ⟨hm_l, hlit_lt, hlit_v⟩; subst m_l
              have hun_lit : sL.vals[lit.toNat]?.getD 0#8 = 0#8 := by
                rw [hinvL.core.vals_zero_iff hlit_lt, hlit_v]
                have h0' := (hinvL.core.vals_zero_iff
                  (by om : 2 * vv.toNat < 2 * c.mv)).mp hun
                simpa using h0'
              have hte_lt : sL.trail_end < c.mv :=
                hinvL.core.trail_end_lt_of_unassigned hlit_lt hun_lit
              have hcl_le : sL.cur_level ≤ sL.trail_end := hinvL.core.cur_level_le
              p_load (load_arena_cur_level hml1)
              dsimp only [sF]; p_lets
              rw [show BitVec.ofNat 64 sL.cur_level + 1 = BitVec.ofNat 64 (sL.cur_level + 1) from by
                rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add_ofNat]]
              obtain ⟨hok_cl, hml2⟩ := store_arena_cur_level (sL.cur_level + 1) (by om) hml1
              p_raw_store; refine ⟨hok_cl, ?_⟩
              let s_pre : PlainState := { sF with cur_level := sL.cur_level + 1 }
              change (PlainMem c s_pre ⋆ R) _ at hml2
              p_lets; c0_call hAssign
              refine ⟨c, s_pre, R, rfl, { hcoreF.lengths with }, by dsimp [s_pre]; om, hml2, ?_⟩
              have hnot_oob : ¬ (c.mv ≤ lit.toNat / 2 ∨ c.mv ≤ s_pre.trail_end) := by
                dsimp [s_pre, sF]; om
              simp only [hnot_oob, ↓reduceIte]
              intro phases' mA hph' _ hmA
              have hcl_ne0 : s_pre.cur_level ≠ 0 := by dsimp [s_pre]; om
              simp only [hcl_ne0, ↓reduceIte] at hmA
              have hcoreA := decide_assign_preserves_core hcoreF hlit_lt hph' hun_lit
              let sA : PlainState := { s_pre with
                vals := (s_pre.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
                lvl := s_pre.lvl.set (lit.toNat / 2) (BitVec.ofNat 32 s_pre.cur_level)
                rsns := s_pre.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
                trl := s_pre.trl.set s_pre.trail_end lit
                trail_pos := s_pre.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s_pre.trail_end)
                trail_end := s_pre.trail_end + 1
                heur := { s_pre.heur with phases := phases' } }
              change PlainCoreInv c F0 sA at hcoreA
              change (PlainMem c sA ⋆ R) mA at hmA
              p_lets; c0_call hProp
              refine ⟨c, F0, sA, R, rfl, hcoreA, hmA, ?_⟩
              intro pr valsP lvlP rsnsP trlP tpP teP propP unflP wvecP arenaP wstkP wlenP wuP
                fuelP ctypeP crefP c0P c1P oomP heurP mP sP hcoreP hteA_le _ _ htrlP hlvlP_old
                hlvlP_new _ _ hpr1 _ _ hmP
              p_jnz
              refine ⟨fun _ => ?_, fun _ => ?_⟩
              · -- pr == 2ULL
                p_lets; c0_call hBt
                refine ⟨c, sP, R, rfl, hcoreP.lengths, hcoreP.trail_lits_lt, hmP, ?_⟩
                intro valsB lvlB rsnsB teB propB heurB mB sB hlenB _ _ _ _ _ hmB
                p_lets
                exact luckyScan_ret hQ (s' := sB) hd1 hd2 hpr hlenB (Or.inr (Or.inl rfl))
                  (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hmB
              · p_lets
                refine wp_join_group
                  (fun (() : Tup Val []) m_r => ∃ sN : PlainState,
                    sN.d_cur = s.d_cur ∧ sN.d_val = s.d_val ∧ sN.probing = s.probing ∧
                    PlainInv c F0 sN ∧ (PlainMem c sN ⋆ R) m_r)
                  (fun _ ⟨⟩ m_r hN => by p_lets; exact hJif () m_r hN)
                  (fun J1 hJ1 => by
                    p_jnz
                    refine ⟨fun hpr1_eq => ?_, fun _ => by
                      p_lets; exact hJ1 () mP ⟨sP, hd1, hd2, hpr, ⟨hcoreP, hinvL.marks⟩, hmP⟩⟩
                    obtain ⟨_, _, hconflP⟩ := hpr1 hpr1_eq
                    p_lets
                    refine wp_join_group
                      (fun (() : Tup Val []) m_c => ∃ sN : PlainState,
                        sN.d_cur = s.d_cur ∧ sN.d_val = s.d_val ∧ sN.probing = s.probing ∧
                        PlainInv c F0 sN ∧ (PlainMem c sN ⋆ R) m_c)
                      (fun _ ⟨⟩ m_c hN => by p_lets; exact hJ1 () m_c hN)
                      (fun J2 hJ2 => by
                        p_load (load_arena_cur_level hmP)
                        have hclP : sP.cur_level = sL.cur_level + 1 := rfl
                        p_jnz; rw [hclP, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                          bv_ult_eq (by om) (by om)]
                        simp only [decide_eq_true_eq, decide_eq_false_iff_not]
                        refine ⟨fun hcl_gt1 => ?_, fun hcl_le1 => ?_⟩
                        · -- h->cur_level > 1ULL: backtrack to cur_level - 1 and try lit ^ 1
                          p_load (load_arena_cur_level hmP)
                          have hsub_cl :
                              BitVec.ofNat 64 sP.cur_level - 1#64 =
                                BitVec.ofNat 64 sL.cur_level := by
                            rw [hclP, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                              bv_sub_ofNat (by om) (by om)]
                            simp
                          p_lets; c0_call hBt
                          refine ⟨c, sP, R, rfl, hcoreP.lengths, hcoreP.trail_lits_lt, hmP, ?_⟩
                          intro valsB lvlB rsnsB teB propB heurB mB sB _ hteB_le _ _ _ hcoreB_fn hmB
                          have hbt_arg :
                              (BitVec.ofNat 64 sP.cur_level - 1#64).toNat = sL.cur_level := by
                            rw [hsub_cl, bv64_ofNat_toNat (by om)]
                          obtain ⟨hcoreB, hiffB⟩ :=
                            hcoreB_fn F0 hcoreP (by rw [hbt_arg, hclP]; om)
                          rw [hbt_arg] at hiffB
                          have hun_flip : sB.vals[(lit ^^^ 1#32).toNat]?.getD 0#8 = 0#8 :=
                            lucky_flip_unassigned (sA := sA) (sP := sP) hinvL.core hcoreB hlit_lt
                              hun_lit rfl rfl rfl rfl hteA_le htrlP hlvlP_old hlvlP_new rfl hteB_le
                              hiffB
                          p_load (load_arena_fuel hmB); p_jnz
                          refine ⟨fun _ => ?_, fun _ => ?_⟩
                          · -- fuel == 0ULL
                            p_lets; c0_call hBt
                            refine ⟨c, sB, R, rfl, hcoreB.lengths, hcoreB.trail_lits_lt, hmB, ?_⟩
                            intro valsB2 lvlB2 rsnsB2 teB2 propB2 heurB2 mB2 sB2 hlenB2 _ _ _ _ _
                              hmB2
                            p_lets
                            exact luckyScan_ret hQ (s' := sB2) hd1 hd2 hpr hlenB2
                              (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun h => by cases h)
                              (fun h => by cases h) hmB2
                          · -- fuel != 0ULL: assign lit ^ 1 and propagate
                            have hfl_lt : (lit ^^^ 1).toNat < 2 * c.mv := by
                              rw [BitVec.toNat_xor]; exact litNeg_lt_two_mul hlit_lt
                            have hun_flip1 : sB.vals[(lit ^^^ 1).toNat]?.getD 0#8 = 0#8 := hun_flip
                            have hteB_lt : sB.trail_end < c.mv :=
                              hcoreB.trail_end_lt_of_unassigned hfl_lt hun_flip1
                            have hclB_le : sB.cur_level ≤ sB.trail_end := hcoreB.cur_level_le
                            p_load (load_arena_fuel hmB)
                            obtain ⟨hok_f2, hmB1⟩ := store_arena_fuel (sB.fuel - 1#64) hmB
                            p_raw_store; refine ⟨hok_f2, ?_⟩
                            p_load (load_arena_cur_level hmB1)
                            have hclB_add : BitVec.ofNat 64 sB.cur_level + 1#64 =
                                BitVec.ofNat 64 (sB.cur_level + 1) := by
                              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                                bv_add_ofNat]
                            dsimp only; p_lets; rw [hclB_add]
                            obtain ⟨hok_cl2, hmB2⟩ :=
                              store_arena_cur_level (sB.cur_level + 1) (by om) hmB1
                            p_raw_store; refine ⟨hok_cl2, ?_⟩
                            let sB_pre : PlainState :=
                              { sB with fuel := sB.fuel - 1#64, cur_level := sB.cur_level + 1 }
                            change (PlainMem c sB_pre ⋆ R) _ at hmB2
                            p_lets; c0_call hAssign
                            refine ⟨c, sB_pre, R, rfl, { hcoreB.lengths with },
                              by dsimp [sB_pre]; om, hmB2, ?_⟩
                            have hnot_oob2 :
                                ¬ (c.mv ≤ (lit ^^^ 1).toNat / 2 ∨ c.mv ≤ sB_pre.trail_end) := by
                              dsimp only [sB_pre]; om
                            simp only [hnot_oob2, ↓reduceIte]
                            intro phases2 mA2 hph2 _ hmA2
                            have hcl2_ne0 : sB_pre.cur_level ≠ 0 := by dsimp [sB_pre]; om
                            simp only [hcl2_ne0, ↓reduceIte] at hmA2
                            have hcoreA2 := decide_assign_preserves_core
                              (plainCoreInv_with_fuel hcoreB (sB.fuel - 1#64)) hfl_lt hph2 hun_flip1
                            p_lets; c0_call hProp
                            refine ⟨c, F0, _, R, rfl, hcoreA2, hmA2, ?_⟩
                            intro pr2 valsP2 lvlP2 rsnsP2 trlP2 tpP2 teP2 propP2 unflP2 wvecP2
                              arenaP2 wstkP2 wlenP2 wuP2 fuelP2 ctypeP2 crefP2 c0P2 c1P2 oomP2
                              heurP2 mP2 sP2 hcoreP2 _ _ _ _ _ _ _ _ _ _ _ hmP2
                            p_jnz
                            refine ⟨fun _ => ?_, fun _ => ?_⟩
                            · -- pr2 == 2ULL
                              p_lets; c0_call hBt
                              refine ⟨c, sP2, R, rfl, hcoreP2.lengths, hcoreP2.trail_lits_lt,
                                hmP2, ?_⟩
                              intro valsB3 lvlB3 rsnsB3 teB3 propB3 heurB3 mB3 sB3 hlenB3 _ _ _ _ _
                                hmB3
                              p_lets
                              exact luckyScan_ret hQ (s' := sB3) hd1 hd2 hpr hlenB3
                                (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun h => by cases h)
                                (fun h => by cases h) hmB3
                            · p_jnz
                              refine ⟨fun _ => ?_, fun _ => by
                                p_lets
                                exact hJ2 () mP2 ⟨sP2, hd1, hd2, hpr, ⟨hcoreP2, hinvL.marks⟩, hmP2⟩⟩
                              -- pr2 == 1ULL -> backtrack to 0 and return 0ULL
                              p_lets; c0_call hBt
                              refine ⟨c, sP2, R, rfl, hcoreP2.lengths, hcoreP2.trail_lits_lt,
                                hmP2, ?_⟩
                              intro valsB3 lvlB3 rsnsB3 teB3 propB3 heurB3 mB3 sB3 hlenB3 _ _ _ _
                                hcoreB3_fn hmB3
                              have hcoreB3 := (hcoreB3_fn F0 hcoreP2 (Nat.zero_le _)).1
                              p_lets
                              exact luckyScan_ret hQ (s' := sB3) hd1 hd2 hpr hlenB3 (Or.inl rfl)
                                (fun h => by cases h) (fun h => by cases h)
                                (fun _ => ⟨hcoreB3, hinvL.marks⟩) hmB3
                        · -- h->cur_level <= 1ULL (sP.cur_level = 1): analyze + level-0 prop
                          p_lets; c0_call hAnalyze
                          refine ⟨c, F0, sP, R, rfl, ⟨hcoreP, hinvL.marks⟩,
                            analyze_confl_of_prop hconflP, hmP, ?_⟩
                          intro ast valsAn lvlAn rsnsAn trlAn tpAn teAn propAn clAn fuelAn tcAn tlAn
                            mrkAn tmpAn wvecAn arenaAn alenAn wstkAn wlenAn wuAn agAn fredAn niAn
                            nrAn nbAn unflAn ctypeAn crefAn c0An c1An oomAn mstkAn mclrAn mclAn
                            mcfAn heurAn mAn sAn hlenAn _ _ htrlAn hast20 hast1 hmAn
                          p_jnz
                          refine ⟨fun ha20 => ?_, fun _ => ?_⟩
                          · p_lets
                            exact luckyScan_ret hQ (s' := sAn) hd1 hd2 hpr hlenAn
                              (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hast20 ha20)
                              (fun h => by cases h) (fun h => by cases h) hmAn
                          · p_jnz
                            refine ⟨fun _ => ?_, fun ha1 => ?_⟩
                            · -- ast != 1ULL -> backtrack to 0 and return 2ULL
                              p_lets; c0_call hBt
                              refine ⟨c, sAn, R, rfl, hlenAn, htrlAn, hmAn, ?_⟩
                              intro valsB2 lvlB2 rsnsB2 teB2 propB2 heurB2 mB2 sB2 hlenB2 _ _ _ _ _
                                hmB2
                              p_lets
                              exact luckyScan_ret hQ (s' := sB2) hd1 hd2 hpr hlenB2
                                (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun h => by cases h)
                                (fun h => by cases h) hmB2
                            · -- ast == 1ULL -> clAn < sP.cur_level = 1, so clAn = 0
                              obtain ⟨hinvAn, hclAn_lt⟩ := hast1 ha1
                              have hclAn0 : sAn.cur_level = 0 := by dsimp [sAn]; om
                              p_lets; c0_call hProp
                              refine ⟨c, F0, sAn, R, rfl, hinvAn.core, hmAn, ?_⟩
                              intro pr3 valsP3 lvlP3 rsnsP3 trlP3 tpP3 teP3 propP3 unflP3 wvecP3
                                arenaP3 wstkP3 wlenP3 wuP3 fuelP3 ctypeP3 crefP3 c0P3 c1P3 oomP3
                                heurP3 mP3 sP3 hcoreP3 _ _ _ _ _ _ _ _ hpr3_1 _ _ hmP3
                              p_jnz
                              refine ⟨fun hpr3_1eq => ?_, fun _ => ?_⟩
                              · obtain ⟨_, _, hconfl3⟩ := hpr3_1 hpr3_1eq
                                have huns := level0_unsat_of_prop_conflict hcoreP3 hclAn0 hconfl3
                                p_lets
                                exact luckyScan_ret hQ (s' := sP3) hd1 hd2 hpr hcoreP3.lengths
                                  (Or.inr (Or.inr (Or.inr rfl))) (fun _ => huns)
                                  (fun h => by cases h) (fun h => by cases h) hmP3
                              · p_jnz
                                refine ⟨fun _ => ?_, fun _ => by
                                  p_lets
                                  exact hJ2 () mP3
                                    ⟨sP3, hd1, hd2, hpr, ⟨hcoreP3, hinvAn.marks⟩, hmP3⟩⟩
                                p_lets; c0_call hBt
                                refine ⟨c, sP3, R, rfl, hcoreP3.lengths, hcoreP3.trail_lits_lt,
                                  hmP3, ?_⟩
                                intro valsB3 lvlB3 rsnsB3 teB3 propB3 heurB3 mB3 sB3 hlenB3 _ _ _ _
                                  _ hmB3
                                p_lets
                                exact luckyScan_ret hQ (s' := sB3) hd1 hd2 hpr hlenB3
                                  (Or.inr (Or.inl rfl)) (fun h => by cases h)
                                  (fun h => by cases h) (fun h => by cases h) hmB3))
            · intro Jl hJl; p_jnz
              refine ⟨fun _ => by
                  p_lets; exact hJl _ mF ⟨rfl,
                    by rw [bv32_lit_even_toNat (by om)]; om,
                    by rw [bv32_lit_even_toNat (by om)]; om⟩,
                fun _ => by
                  p_lets; exact hJl _ mF ⟨rfl,
                    by rw [bv32_lit_odd_toNat (by om)]; om,
                    by rw [bv32_lit_odd_toNat (by om)]; om⟩⟩)
    · intro Jv hJv; p_jnz
      refine ⟨fun _ => by p_lets; exact hJv (iv, ()) ml ⟨rfl, hilt⟩, fun _ => ?_⟩
      have hrev : (BitVec.ofNat 64 c.mv - 1 - iv).toNat = c.mv - 1 - iv.toNat := by om
      p_lets; exact hJv (BitVec.ofNat 64 c.mv - 1 - iv, ()) ml ⟨rfl, by om⟩

/-! ## 2. `plain_lucky_wp` -/

private theorem bv64_add_const_toNat {x : BitVec 64} {k : Nat} (hk : k < 2 ^ 64)
    (h : x.toNat + k < 2 ^ 64) : (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  rw [BitVec.toNat_add, bv64_ofNat_toNat hk, Nat.mod_eq_of_lt h]

private theorem bv32_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; om)]

private theorem bv64_trunc32_toNat {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

private theorem bv64_ult_ofNat_true {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : x.ult (BitVec.ofNat 64 n) = true) : x.toNat < n := by
  simp only [BitVec.ult, decide_eq_true_eq, bv64_ofNat_toNat hn] at h; exact h

/-- State bundle matching the postcondition fields of `plainLuckyScanSpec` / `plainLuckySpec`
while `probing = 1#64`. -/
private def LuckyState (c : PlainCfg) (F0 : CNF Nat) (s : PlainState)
    (R : Mem 64 → Prop) (r : BitVec 64) (m : Mem 64) : Prop :=
  ∃ s' : PlainState, s'.d_cur = s.d_cur ∧ s'.d_val = s.d_val ∧ s'.probing = 1#64 ∧
    s'.LengthsOk c ∧ (r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64) ∧
    (r = 20#64 → F0.Unsat) ∧ (r = 10#64 → PlainInv c F0 s') ∧
    (r = 0#64 → PlainInv c F0 s') ∧ (PlainMem c s' ⋆ R) m

/-- Step helper for `WatchSliceOk`: splits on binary vs large watch entry. -/
private theorem watchSlice_step {c : PlainCfg} {F0 : CNF Nat} {s : PlainState}
    {lit p rem : Nat} (h : WatchSliceOk c F0 s lit p rem) (hpos : 0 < rem) :
    ∃ w0 : BitVec 32, s.wstk[p]? = some w0 ∧
      (((w0 &&& 0x80000000#32) ≠ 0#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * c.mv ∧
          WatchSliceOk c F0 s lit (p + 1) (rem - 1)) ∨
       ((w0 &&& 0x80000000#32) = 0#32 ∧ 2 ≤ rem ∧
          WatchSliceOk c F0 s lit (p + 2) (rem - 2))) := by
  cases h with
  | empty => om
  | @bin _ r' w0 hp hflag hlt _ hrest =>
    exact ⟨w0, hp, Or.inl ⟨hflag, hlt, by simpa using hrest⟩⟩
  | @large _ r' w0 _ hp _ hflag _ _ hrest =>
    exact ⟨w0, hp, Or.inr ⟨hflag, by om, by simpa using hrest⟩⟩

/-- Shared watch-vector pair extraction (`wvec[lit << 1]` and `wvec[(lit << 1) + 1]`) for both
negative and positive watch scans in `plain_lucky_wp`. -/
private theorem lucky_wvec_pair_facts {c : PlainCfg} {F0 : CNF Nat} {s : PlainState}
    {R : Mem 64 → Prop} {m0 : Mem 64} {litBv : BitVec 32} {litNat : Nat}
    (hinv : PlainInv c F0 s) (hm0 : (PlainMem c { s with probing := 1#64 } ⋆ R) m0)
    (hlit_lt : litNat < 2 * c.mv) (hlit_eq : litBv.toNat = litNat) :
    ∃ (offBv szBv : BitVec 32),
      loadVal m0 i32 (c.pWvec + (litBv.setWidth 64 <<< 1) * 4) = some offBv ∧
      loadVal m0 i32 (c.pWvec + ((litBv.setWidth 64 <<< 1) + 1#64) * 4) = some szBv ∧
      (offBv.setWidth 64).toNat ≤ watchOff s litNat + watchSize s litNat ∧
      (offBv.setWidth 64 + szBv.setWidth 64).toNat = watchOff s litNat + watchSize s litNat ∧
      watchOff s litNat + watchSize s litNat ≤ s.wlen ∧
      WatchSliceOk c F0 s litNat (offBv.setWidth 64).toNat
        (watchOff s litNat + watchSize s litNat - (offBv.setWidth 64).toNat) := by
  have hmv := c.hmv; have hwc := c.hwcap; unfold dimacsBound at hmv hwc
  have hlen := hinv.core.lengths
  have hwlen_lt : s.wlen < 2 ^ 30 := by have := hlen.wlen_le; om
  let s0 : PlainState := { s with probing := 1#64 }
  have hwvl0 : s0.wvec.length = 4 * c.mv := hlen.wvec_len
  have hwvl : s.wvec.length = 4 * c.mv := hlen.wvec_len
  have hw0 : (litBv.setWidth 64 <<< 1).toNat = 2 * litNat := by
    rw [bv64_shl1_toNat (by rw [bv32_zext64_toNat]; om), bv32_zext64_toNat, hlit_eq]
  have hw1 : ((litBv.setWidth 64 <<< 1) + 1#64).toNat = 2 * litNat + 1 := by
    rw [bv64_add_const_toNat (k := 1) (by decide) (by om), hw0]
  have hbnd := hinv.core.watches.bounds litNat hlit_lt
  have hsl := hinv.core.watches.slices litNat hlit_lt
  have hld0 := c0_load_arena_wvec (s := s0) (i := litBv.setWidth 64 <<< 1) (by om) hm0
  have hld1 := c0_load_arena_wvec (s := s0) (i := (litBv.setWidth 64 <<< 1) + 1#64) (by om) hm0
  have hoff : (s0.wvec[(litBv.setWidth 64 <<< 1).toNat]'(by om)).toNat = watchOff s litNat := by
    unfold watchOff
    have h1 : s0.wvec[(litBv.setWidth 64 <<< 1).toNat]'(by om) = s.wvec[2 * litNat]'(by om) := by
      simp [s0, hw0]
    rw [h1, List.getElem?_eq_getElem (by om)]; rfl
  have hsz : (s0.wvec[((litBv.setWidth 64 <<< 1) + 1#64).toNat]'(by om)).toNat =
      watchSize s litNat := by
    unfold watchSize
    have h1 : s0.wvec[((litBv.setWidth 64 <<< 1) + 1#64).toNat]'(by om) =
        s.wvec[2 * litNat + 1]'(by om) := by simp [s0, hw1]
    rw [h1, List.getElem?_eq_getElem (by om)]; rfl
  refine ⟨_, _, hld0, hld1, by rw [bv32_zext64_toNat, hoff]; om, ?_, by om, ?_⟩
  · rw [BitVec.toNat_add, bv32_zext64_toNat, bv32_zext64_toNat, hoff, hsz,
      Nat.mod_eq_of_lt (by om)]
  · rw [bv32_zext64_toNat, hoff]; simpa [Nat.add_sub_cancel_left] using hsl

/-- Shared one-entry watch-slice step (`wstk[off]` + binary `vals[other]` load) for both negative
and positive watch scans in `plain_lucky_wp`. -/
private theorem lucky_watch_entry_facts {c : PlainCfg} {F0 : CNF Nat} {s : PlainState}
    {R : Mem 64 → Prop} {m0 : Mem 64} {litNat endW : Nat} {off endBv : BitVec 64}
    (hlen : s.LengthsOk c) (hwend : endW ≤ s.wlen) (hend_eq : endBv.toNat = endW)
    (hm0 : (PlainMem c { s with probing := 1#64 } ⋆ R) m0)
    (hsl : WatchSliceOk c F0 s litNat off.toNat (endW - off.toNat))
    (hoff_lt : off.ult endBv = true) :
    ∃ w0 : BitVec 32,
      loadVal m0 i32 (c.pWstk + off * 4) = some w0 ∧
      (((w0 &&& 0x80000000#32) ≠ 0#32 ∧
        ∃ vo : BitVec 8,
          loadVal m0 i8 (c.pVals + (w0 &&& 0x7FFFFFFF#32).setWidth 64) = some vo ∧
          (off + 1#64).toNat ≤ endW ∧ off.toNat < (off + 1#64).toNat ∧
          WatchSliceOk c F0 s litNat (off + 1#64).toNat (endW - (off + 1#64).toNat)) ∨
       ((w0 &&& 0x80000000#32) = 0#32 ∧
        (off + 2#64).toNat ≤ endW ∧ off.toNat < (off + 2#64).toNat ∧
        WatchSliceOk c F0 s litNat (off + 2#64).toNat (endW - (off + 2#64).toNat))) := by
  have hmv := c.hmv; have hwc := c.hwcap; unfold dimacsBound at hmv hwc
  have hwcap_le : s.wlen ≤ c.wcap := hlen.wlen_le
  let s0 : PlainState := { s with probing := 1#64 }
  have hwsl0 : s0.wstk.length = c.wcap := hlen.wstk_len_arr
  have hwsl : s.wstk.length = c.wcap := hlen.wstk_len_arr
  have hvl0 : s0.vals.length = 2 * c.mv := hlen.vals_len
  have hlt : off.toNat < endW := by simp only [BitVec.ult, decide_eq_true_eq] at hoff_lt; om
  obtain ⟨w0, hw0_get, hw0_cases⟩ := watchSlice_step hsl (by om)
  have hw0_eq : s0.wstk[off.toNat]'(by om) = w0 := by
    have := List.getElem?_eq_getElem (l := s.wstk) (i := off.toNat) (by om)
    rw [this] at hw0_get; exact Option.some.inj hw0_get
  have hld_w := c0_load_arena_wstk (s := s0) (i := off) (by om) hm0
  rw [hw0_eq] at hld_w
  refine ⟨w0, hld_w, ?_⟩
  rcases hw0_cases with ⟨hbin, hot_lt, hrest⟩ | ⟨hlrg, h2le, hrest⟩
  · have hot_w : ((w0 &&& 0x7FFFFFFF#32).setWidth 64).toNat < s0.vals.length := by
      rw [bv32_zext64_toNat]; om
    have hoff1 : (off + 1#64).toNat = off.toNat + 1 :=
      bv64_add_const_toNat (k := 1) (by decide) (by om)
    exact Or.inl ⟨hbin, _, c0_load_arena_vals (s := s0)
      (i := (w0 &&& 0x7FFFFFFF#32).setWidth 64) hot_w hm0,
      by om, by om, by simpa [hoff1, Nat.sub_sub] using hrest⟩
  · have hoff2 : (off + 2#64).toNat = off.toNat + 2 :=
      bv64_add_const_toNat (k := 2) (by decide) (by om)
    exact Or.inr ⟨hlrg, by om, by om, by simpa [hoff2, Nat.sub_sub] using hrest⟩

/-- Shared arena clause header extraction for Loop 1 of `plain_lucky_wp`. -/
private theorem lucky_arena_hdr_facts {c : PlainCfg} {F0 : CNF Nat} {s : PlainState}
    {R : Mem 64 → Prop} {m0 : Mem 64} {pv : BitVec 64}
    (hinv : PlainInv c F0 s) (hm0 : (PlainMem c { s with probing := 1#64 } ⋆ R) m0)
    (hp_mem : pv.toNat = s.arena_len ∨ pv.toNat ∈ arenaClauseRefs s)
    (hplt_b : pv.ult (BitVec.ofNat 64 s.arena_len) = true) :
    let s0 : PlainState := { s with probing := 1#64 }
    let nxtBv := (BitVec.ofNat 32 (arenaNextOff s0.arena s0.arena_len
      (pv.setWidth 32).toNat)).setWidth 64
    ∃ (hdrW szW : BitVec 32),
      pv.toNat ∈ arenaClauseRefs s ∧
      loadVal m0 i32 (c.pArena + pv * 4) = some hdrW ∧
      loadVal m0 i32 (c.pArena + (pv + 2#64) * 4) = some szW ∧
      nxtBv.toNat = arenaNextOff s.arena s.arena_len pv.toNat ∧
      pv.toNat < arenaNextOff s.arena s.arena_len pv.toNat ∧
      arenaNextOff s.arena s.arena_len pv.toNat ≤ s.arena_len ∧
      (arenaNextOff s.arena s.arena_len pv.toNat = s.arena_len ∨
        arenaNextOff s.arena s.arena_len pv.toNat ∈ arenaClauseRefs s) ∧
      ((hdrW &&& 0x00080000#32 = 0#32) → arenaClauseGarb s pv.toNat = false) ∧
      szW.toNat = arenaClauseSize s pv.toNat := by
  intro s0 nxtBv
  have har := c.harena; unfold dimacsBound at har
  have hlen := hinv.core.lengths
  have halen_lt : s.arena_len < 2 ^ 30 := by have := hlen.arena_len_le; om
  have hplt : pv.toNat < s.arena_len := bv64_ult_ofNat_true (by om) hplt_b
  have hpref : pv.toNat ∈ arenaClauseRefs s := hp_mem.elim (fun _ => by om) id
  have hwf := hinv.core.arena.refs_wf pv.toNat hpref
  have harl0 : s0.arena.length = c.arena_cap := hlen.arena_len_arr
  have harl : s.arena.length = c.arena_cap := hlen.arena_len_arr
  have hcap : s.arena_len ≤ c.arena_cap := hlen.arena_len_le
  have hp2 : (pv + 2#64).toNat = pv.toNat + 2 :=
    bv64_add_const_toNat (k := 2) (by decide) (by om)
  have hpt32 : (pv.setWidth 32).toNat = pv.toNat := bv64_trunc32_toNat (by om)
  have hnxt_eq : nxtBv.toNat = arenaNextOff s.arena s.arena_len pv.toNat := by
    dsimp only [nxtBv]; rw [bv32_zext64_toNat, hpt32]; dsimp only [s0]
    rw [bv32_ofNat_toNat (by have := hwf.2.2.2.1; om)]
  refine ⟨_, _, hpref,
    c0_load_arena_arena (s := s0) (i := pv) (by om) hm0,
    c0_load_arena_arena (s := s0) (i := pv + 2#64) (by om) hm0,
    hnxt_eq, (arenaNextOff_bounds hwf.1).1, hwf.2.2.2.1,
    if hlt : arenaNextOff s.arena s.arena_len pv.toNat < s.arena_len then
      Or.inr (arenaClauseRefs_next hinv.core.arena hpref hlt)
    else Or.inl (by om),
    fun hg => ?_, ?_⟩
  · unfold arenaClauseGarb arenaHdr
    rw [List.getElem?_eq_getElem (by om), Option.getD_some]; simpa [s0] using hg
  · unfold arenaClauseSize
    have h1 : s0.arena[(pv + 2#64).toNat]'(by om) = s.arena[pv.toNat + 2]'(by om) := by
      simp [s0, hp2]
    rw [h1, List.getElem?_eq_getElem (by om)]; rfl

public theorem plain_lucky_wp (Γ : Env)
    (hNext : ∀ args m Q X, plainArenaNextSpec args m Q X →
      Γ "plain_arena_next" [i64, i32] [i32] args m Q X)
    (hBt : ∀ args m Q X, plainBacktrackSpec args m Q X →
      Γ "plain_backtrack" [i64, i64] [] args m Q X)
    (hAssign : ∀ args m Q X, plainAssignSpec args m Q X →
      Γ "plain_assign" [i64, i32, i32] [] args m Q X)
    (hProp : ∀ args m Q X, plainPropagateSpec args m Q X →
      Γ "plain_propagate" [i64] [i64] args m Q X)
    (hScan : ∀ args m Q X, plainLuckyScanSpec args m Q X →
      Γ "plain_lucky_scan" [i64, .bool, .bool] [i64] args m Q X) :
    ∀ args m Q X, plainLuckySpec args m Q X →
      Func.wp Γ plain_lucky_body args m Q X := by
  rintro ⟨h, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hinv, hm, hQ⟩
  have hmv := c.hmv; have har := c.harena; have hwc := c.hwcap
  unfold dimacsBound at hmv har hwc
  have hlen := hinv.core.lengths
  have halen_lt : s.arena_len < 2 ^ 30 := by have := hlen.arena_len_le; om
  have hwlen_lt : s.wlen < 2 ^ 30 := by have := hlen.wlen_le; om
  let s0 : PlainState := { s with probing := 1#64 }
  have hinv0 : PlainInv c F0 s0 := plainInv_with_probing hinv 1#64
  have hlen0 : s0.LengthsOk c := hinv0.core.lengths
  p_load (load_arena_mv hm); p_load (load_arena_values hm); p_load (load_arena_arena_ptr hm)
  p_load (load_arena_watch_vec hm); p_load (load_arena_watch_stk hm); p_load (load_arena_len hm)
  obtain ⟨hok_pr, hm0⟩ := store_arena_probing 1#64 hm
  p_raw_store; refine ⟨hok_pr, ?_⟩
  change (PlainMem c s0 ⋆ R) _ at hm0
  generalize hm0_eq : storeMem m i64 (c.hdr + 520) 1#64 = m0 at hm0 ⊢
  p_lets
  -- Loop 1: scan arena clauses (`while (p < alen && (!has_all_neg || !has_all_pos))`)
  refine wp_loop_inv
    (fun ((_hn, _hp, pv, ()) : Tup Val [.bool, .bool, i64]) ml =>
      ml = m0 ∧ (pv.toNat = s.arena_len ∨ pv.toNat ∈ arenaClauseRefs s))
    (fun ((_hn, _hp, pv, ()) : Tup Val [.bool, .bool, i64]) _ => s.arena_len - pv.toNat) ?_ ?_
  · intro J1 hJ1; c0_steps
    have h0_mem : (0#64 : BitVec 64).toNat = s.arena_len ∨
        (0#64 : BitVec 64).toNat ∈ arenaClauseRefs s := by
      rcases hinv.core.arena.len_ok with hz | h3
      · exact Or.inl (by simp [hz])
      · right; unfold arenaClauseRefs
        cases halen : s.arena_len with
        | zero => om
        | succ f => unfold arenaScanRefs; simp [← halen, h3]
    exact hJ1 (false, false, 0#64, ()) m0 ⟨rfl, h0_mem⟩
  · rintro J1 ⟨hn1, hp1, pv, ⟨⟩⟩ ml ⟨hml, hp_mem⟩ ih1; subst ml; p_lets
    -- Exit join of Loop 1 -> Loop 2
    refine wp_join_group (fun () mb => mb = m0) ?_ ?_
    · rintro _ ⟨⟩ mb hmb; subst mb; p_lets
      -- Loop 2: scan binary watch lists (`while (v < mv && (!has_all_neg || !has_all_pos))`)
      refine wp_loop_inv
        (fun ((_hn2, _hp2, vv, ()) : Tup Val [.bool, .bool, i64]) ml2 =>
          ml2 = m0 ∧ vv.toNat ≤ c.mv)
        (fun ((_hn2, _hp2, vv, ()) : Tup Val [.bool, .bool, i64]) _ => c.mv - vv.toNat) ?_ ?_
      · intro J2 hJ2; c0_steps; exact hJ2 (hn1, hp1, 0#64, ()) m0 ⟨rfl, Nat.zero_le _⟩
      · rintro J2 ⟨hn2, hp2, vv, ⟨⟩⟩ ml2 ⟨hml2, hvle⟩ ih2; subst ml2; p_lets
        -- Exit join of Loop 2 -> Loop 3 / 4x `plain_lucky_scan`
        refine wp_join_group (fun () mb2 => mb2 = m0) ?_ ?_
        · rintro _ ⟨⟩ mb2 hmb2; subst mb2; p_lets
          -- Join for `if (!has_all_neg || !has_all_pos)` -> Loop 3
          refine wp_join_group (fun () m3 => m3 = m0) ?_ ?_
          · rintro _ ⟨⟩ m3 hm3; subst m3; p_lets
            -- Loop 3: assign remaining variables to uniform polarity
            refine wp_loop_inv
              (fun (vv3, ()) ml3 =>
                ∃ sL : PlainState, sL.d_cur = s.d_cur ∧ sL.d_val = s.d_val ∧ sL.probing = 1#64 ∧
                  vv3.toNat ≤ c.mv ∧ PlainInv c F0 sL ∧ (PlainMem c sL ⋆ R) ml3)
              (fun (vv3, ()) _ => c.mv - vv3.toNat) ?_ ?_
            · intro J3 hJ3; c0_steps
              exact hJ3 (0#64, ()) m0 ⟨s0, rfl, rfl, rfl, Nat.zero_le _, hinv0, hm0⟩
            · rintro J3 ⟨vv3, ⟨⟩⟩ ml3 ⟨sL, hd1, hd2, hpr, hvle3, hinvL, hml3⟩ ih3
              p_jnz
              refine ⟨fun hvlt_b => ?_, fun _ => ?_⟩
              · have hvlt3 : vv3.toNat < c.mv := by
                  change vv3.ult (BitVec.ofNat 64 c.mv) = true at hvlt_b
                  simp only [BitVec.ult, decide_eq_true_eq] at hvlt_b; om
                have h2v : (vv3 <<< 1).toNat = 2 * vv3.toNat := bv64_shl1_toNat (by om)
                have hvl : sL.vals.length = 2 * c.mv := hinvL.core.lengths.vals_len
                have hv1 : (vv3 + 1#64).toNat = vv3.toNat + 1 := by om
                p_lets
                refine wp_join_group
                  (fun (() : Tup Val []) ml3' =>
                    ∃ sL' : PlainState, sL'.d_cur = s.d_cur ∧ sL'.d_val = s.d_val ∧
                      sL'.probing = 1#64 ∧ PlainInv c F0 sL' ∧ (PlainMem c sL' ⋆ R) ml3')
                  (fun _ ⟨⟩ ml3' ⟨sL', hd1', hd2', hpr', hinv', hml'⟩ => by
                    p_lets
                    exact ih3 (vv3 + 1#64, ()) ml3' (by dsimp; om)
                      ⟨sL', hd1', hd2', hpr', by om, hinv', hml'⟩)
                  (fun Jif hJif => by
                    p_load (c0_load_arena_vals (i := vv3 <<< 1) (by om) hml3); p_jnz
                    refine ⟨fun hz => ?_, fun _ => by
                      p_lets; exact hJif () ml3 ⟨sL, hd1, hd2, hpr, hinvL, hml3⟩⟩
                    have hun : sL.vals[2 * vv3.toNat]?.getD 0#8 = 0#8 := by
                      rw [List.getElem?_eq_getElem (by om), Option.getD_some]
                      simpa [h2v] using bv8_sext32_eq_zero hz
                    p_load (load_arena_fuel hml3); p_jnz
                    refine ⟨fun _ => ?_, fun _ => ?_⟩
                    · p_lets; c0_call hBt
                      refine ⟨c, sL, R, rfl, hinvL.core.lengths, hinvL.core.trail_lits_lt, hml3, ?_⟩
                      intro valsB lvlB rsnsB teB propB heurB mB sB hlenB _ _ _ _ _ hmB
                      p_store (store_arena_probing 0#64 hmB) => hmB'; p_lets
                      exact luckyScan_ret hQ (s' := { sB with probing := 0#64 }) hd1 hd2 rfl
                        { hlenB with } (Or.inr (Or.inl rfl)) (fun h => by cases h)
                        (fun h => by cases h) (fun h => by cases h) hmB'
                    · have hte_lt : sL.trail_end < c.mv :=
                        hinvL.core.trail_end_lt_of_unassigned (by om) hun
                      have hcl_le : sL.cur_level ≤ sL.trail_end := hinvL.core.cur_level_le
                      p_load (load_arena_fuel hml3)
                      obtain ⟨hok_f, hml1⟩ := store_arena_fuel (sL.fuel - 1) hml3
                      p_raw_store; refine ⟨hok_f, ?_⟩; p_load (load_arena_cur_level hml1)
                      p_lets
                      rw [show BitVec.ofNat 64 sL.cur_level + 1 =
                          BitVec.ofNat 64 (sL.cur_level + 1) from by
                        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add_ofNat]]
                      obtain ⟨hok_cl, hml2⟩ := store_arena_cur_level (sL.cur_level + 1) (by om) hml1
                      p_raw_store; refine ⟨hok_cl, ?_⟩
                      let s_pre : PlainState :=
                        { sL with fuel := sL.fuel - 1, cur_level := sL.cur_level + 1 }
                      change (PlainMem c s_pre ⋆ R) _ at hml2
                      p_lets
                      refine wp_join_group
                        (fun (lit, ()) m_lit =>
                          m_lit = storeMem (storeMem ml3 i64 (c.hdr + 168) (sL.fuel - 1))
                            i64 (c.hdr + 160) (BitVec.ofNat 64 (sL.cur_level + 1)) ∧
                          lit.toNat < 2 * c.mv ∧ lit.toNat / 2 = vv3.toNat) ?_ ?_
                      · rintro _ ⟨lit, ⟨⟩⟩ m_lit ⟨hm_lit, hlit_lt, hlit_v⟩; subst m_lit
                        have hun_lit : sL.vals[lit.toNat]?.getD 0#8 = 0#8 := by
                          rw [hinvL.core.vals_zero_iff hlit_lt, hlit_v]
                          have h0' := (hinvL.core.vals_zero_iff
                            (by om : 2 * vv3.toNat < 2 * c.mv)).mp hun
                          simpa using h0'
                        p_lets; c0_call hAssign
                        refine ⟨c, s_pre, R, rfl, { hinvL.core.lengths with },
                          by dsimp [s_pre]; om, hml2, ?_⟩
                        have hnot_oob : ¬ (c.mv ≤ lit.toNat / 2 ∨ c.mv ≤ s_pre.trail_end) := by
                          dsimp [s_pre]; om
                        simp only [hnot_oob, ↓reduceIte]
                        intro phases' mA hph' _ hmA
                        have hcl_ne0 : s_pre.cur_level ≠ 0 := by dsimp [s_pre]; om
                        simp only [hcl_ne0, ↓reduceIte] at hmA
                        have hcoreA := decide_assign_preserves_core
                          (plainCoreInv_with_fuel hinvL.core (sL.fuel - 1)) hlit_lt hph' hun_lit
                        p_lets; c0_call hProp
                        refine ⟨c, F0, _, R, rfl, hcoreA, hmA, ?_⟩
                        intro pr valsP lvlP rsnsP trlP tpP teP propP unflP wvecP arenaP wstkP wlenP
                          wuP fuelP ctypeP crefP c0P c1P oomP heurP mP sP hcoreP _ _ _ _ _ _ _ _ _ _
                          _ hmP
                        c0_steps
                        · c0_call hBt
                          refine ⟨c, sP, R, rfl, hcoreP.lengths, hcoreP.trail_lits_lt, hmP, ?_⟩
                          intro valsB lvlB rsnsB teB propB heurB mB sB hlenB _ _ _ _ hcoreB_fn hmB
                          have hcoreB := (hcoreB_fn F0 hcoreP (Nat.zero_le _)).1
                          p_store (store_arena_probing 0#64 hmB) => hmB'; p_lets
                          exact luckyScan_ret hQ (s' := { sB with probing := 0#64 }) hd1 hd2 rfl
                            { hlenB with } (Or.inl rfl) (fun h => by cases h)
                            (fun h => by cases h)
                            (fun _ => ⟨plainCoreInv_with_probing hcoreB 0#64, hinvL.marks⟩) hmB'
                        · exact hJif () mP ⟨sP, hd1, hd2, hpr, ⟨hcoreP, hinvL.marks⟩, hmP⟩
                      · intro Jl hJl; c0_steps
                        · exact hJl _ _ ⟨rfl, by rw [bv32_lit_even_toNat (by om)]; om,
                            by rw [bv32_lit_even_toNat (by om)]; om⟩
                        · exact hJl _ _ ⟨rfl, by rw [bv32_lit_odd_toNat (by om)]; om,
                            by rw [bv32_lit_odd_toNat (by om)]; om⟩)
              · p_store (store_arena_probing 0#64 hml3) => hml'; p_lets
                exact luckyScan_ret hQ (s' := { sL with probing := 0#64 }) hd1 hd2 rfl
                  { hinvL.core.lengths with } (Or.inr (Or.inr (Or.inl rfl)))
                  (fun h => by cases h) (fun _ => plainInv_with_probing hinvL 0#64)
                  (fun h => by cases h) hml'
          · intro J3 hJ3; c0_steps
            · -- Both `has_all_neg` and `has_all_pos`: 4x `plain_lucky_scan`
              c0_call hScan; refine ⟨c, F0, s0, R, rfl, hinv0, hm0, ?_⟩
              intro r1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 s1
                hlen1 hdom1 h20_1 h10_1 h0_1 hm1
              have hL1 : LuckyState c F0 s R r1 m1 :=
                ⟨s1, rfl, rfl, rfl, hlen1, hdom1, h20_1, h10_1, h0_1, hm1⟩
              refine wp_join_group (fun (r, ()) m' => LuckyState c F0 s R r m') ?_ ?_
              · rintro _ ⟨r2, ⟨⟩⟩ m2 hL2; p_lets
                refine wp_join_group (fun (r, ()) m' => LuckyState c F0 s R r m') ?_ ?_
                · rintro _ ⟨r3, ⟨⟩⟩ m3 hL3; p_lets
                  refine wp_join_group (fun (r, ()) m' => LuckyState c F0 s R r m') ?_ ?_
                  · rintro _ ⟨r4, ⟨⟩⟩ m4 ⟨s4, hd1, hd2, _, hlen4, hdom4, h20_4, h10_4, h0_4, hm4⟩
                    p_store (store_arena_probing 0#64 hm4) => hm4'; p_lets
                    exact luckyScan_ret hQ (s' := { s4 with probing := 0#64 }) hd1 hd2 rfl
                      { hlen4 with } hdom4 h20_4
                      (fun h => plainInv_with_probing (h10_4 h) 0#64)
                      (fun h => plainInv_with_probing (h0_4 h) 0#64) hm4'
                  · intro Jc3 hJc3; c0_steps
                    · subst r3
                      obtain ⟨s3, hd1, hd2, hpr, _, _, _, _, h0_3, hm3⟩ := hL3
                      c0_call hScan; refine ⟨c, F0, s3, R, rfl, h0_3 rfl, hm3, ?_⟩
                      intro r4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        m4 s4 hlen4 hdom4 h20_4 h10_4 h0_4 hm4; p_lets
                      exact hJc3 (r4, ()) m4
                        ⟨s4, hd1, hd2, hpr, hlen4, hdom4, h20_4, h10_4, h0_4, hm4⟩
                    · exact hJc3 (r3, ()) m3 hL3
                · intro Jc2 hJc2; c0_steps
                  · subst r2
                    obtain ⟨s2, hd1, hd2, hpr, _, _, _, _, h0_2, hm2⟩ := hL2
                    c0_call hScan; refine ⟨c, F0, s2, R, rfl, h0_2 rfl, hm2, ?_⟩
                    intro r3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                      m3 s3 hlen3 hdom3 h20_3 h10_3 h0_3 hm3; p_lets
                    exact hJc2 (r3, ()) m3
                      ⟨s3, hd1, hd2, hpr, hlen3, hdom3, h20_3, h10_3, h0_3, hm3⟩
                  · exact hJc2 (r2, ()) m2 hL2
              · intro Jc1 hJc1; c0_steps
                · subst r1
                  obtain ⟨s1', hd1, hd2, hpr, _, _, _, _, h0_1', hm1'⟩ := hL1
                  c0_call hScan; refine ⟨c, F0, s1', R, rfl, h0_1' rfl, hm1', ?_⟩
                  intro r2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m2
                    s2 hlen2 hdom2 h20_2 h10_2 h0_2 hm2; p_lets
                  exact hJc1 (r2, ()) m2
                    ⟨s2, hd1, hd2, hpr, hlen2, hdom2, h20_2, h10_2, h0_2, hm2⟩
                · exact hJc1 (r1, ()) m1 hL1
            · exact hJ3 () m0 rfl
            · exact hJ3 () m0 rfl
        · intro B2 hB2; p_jnz
          refine ⟨fun hvlt_b => ?_, fun _ => by p_lets; exact hB2 () m0 rfl⟩
          -- `v < mv`: join for `(!hn2 || !hp2)`
          p_lets
          refine wp_join_group (fun () m_b => m_b = m0) ?_ ?_
          · rintro _ ⟨⟩ m_b hm_b; subst m_b
            have hvlt : vv.toNat < c.mv := by
              change vv.ult (BitVec.ofNat 64 c.mv) = true at hvlt_b
              simp only [BitVec.ult, decide_eq_true_eq] at hvlt_b; om
            have h2v : (vv <<< 1).toNat = 2 * vv.toNat := bv64_shl1_toNat (by om)
            have hv1 : (vv + 1#64).toNat = vv.toNat + 1 := by om
            p_lets
            refine wp_join_group
              (fun ((_hn', _hp', ()) : Tup Val [.bool, .bool]) m_if => m_if = m0) ?_ ?_
            · rintro _ ⟨hn', hp', ⟨⟩⟩ m_if hm_if; subst m_if; p_lets
              exact ih2 (hn', hp', vv + 1#64, ()) m0 (by dsimp only; om) ⟨rfl, by om⟩
            · intro Jv hJv
              have hvl0 : s0.vals.length = 2 * c.mv := hlen0.vals_len
              p_load (c0_load_arena_vals (i := vv <<< 1) (by om) hm0); p_jnz
              refine ⟨fun _ => ?_, fun _ => by p_lets; exact hJv (hn2, hp2, ()) m0 rfl⟩
              have hnl_nat : (((vv <<< 1) ||| 1#64).setWidth 32).toNat = 2 * vv.toNat + 1 := by
                rw [BitVec.setWidth_or]; exact bv32_lit_odd_toNat (v := vv) (by om)
              obtain ⟨offN, szN, hldN0, hldN1, hinitN, hendN_bv, hendN_le, hnsl⟩ :=
                lucky_wvec_pair_facts hinv hm0 (by om) hnl_nat
              let endN := watchOff s (2 * vv.toNat + 1) + watchSize s (2 * vv.toNat + 1)
              p_load hldN0; p_load hldN1; p_lets
              refine wp_loop_inv
                (fun ((_hn_a, off_a, ()) : Tup Val [.bool, i64]) m_a =>
                  m_a = m0 ∧ off_a.toNat ≤ endN ∧
                  WatchSliceOk c F0 s (2 * vv.toNat + 1) off_a.toNat (endN - off_a.toNat))
                (fun ((_hn_a, off_a, ()) : Tup Val [.bool, i64]) _ => endN - off_a.toNat) ?_ ?_
              · intro Ja hJa; p_lets; exact hJa _ m0 ⟨rfl, hinitN, hnsl⟩
              · rintro Ja ⟨hn_a, off_a, ⟨⟩⟩ m_a ⟨hm_a, hle_a, hsl_a⟩ ih_a; subst m_a; p_lets
                refine wp_join_group (fun (() : Tup Val []) m_ea => m_ea = m0) ?_ ?_
                · rintro _ ⟨⟩ m_ea hm_ea; subst m_ea
                  obtain ⟨offP, szP, hldP0, hldP1, hinitP, hendP_bv, hendP_le, hpsl⟩ :=
                    lucky_wvec_pair_facts hinv hm0 (by om)
                      (bv32_lit_even_toNat (v := vv) (by om))
                  let endP := watchOff s (2 * vv.toNat) + watchSize s (2 * vv.toNat)
                  p_load hldP0; p_load hldP1; p_lets
                  refine wp_loop_inv
                    (fun ((_hp_b, off_b, ()) : Tup Val [.bool, i64]) m_b =>
                      m_b = m0 ∧ off_b.toNat ≤ endP ∧
                      WatchSliceOk c F0 s (2 * vv.toNat) off_b.toNat (endP - off_b.toNat))
                    (fun ((_hp_b, off_b, ()) : Tup Val [.bool, i64]) _ =>
                      endP - off_b.toNat) ?_ ?_
                  · intro Jb hJb; p_lets; exact hJb _ m0 ⟨rfl, hinitP, hpsl⟩
                  · rintro Jb ⟨hp_b, off_b, ⟨⟩⟩ m_b ⟨hm_b, hle_b, hsl_b⟩ ih_b; subst m_b
                    p_jnz
                    refine ⟨fun hoff_lt => by
                        p_jnz
                        refine ⟨fun _ => by p_lets; exact hJv (hn_a, hp_b, ()) m0 rfl, fun _ => ?_⟩
                        obtain ⟨w0, hld_w, hw0_cases⟩ :=
                          lucky_watch_entry_facts hlen hendP_le hendP_bv hm0 hsl_b hoff_lt
                        p_load hld_w; p_lets
                        refine wp_join_group
                          (fun ((_hp', off', ()) : Tup Val [.bool, i64]) m_w =>
                            m_w = m0 ∧ off'.toNat ≤ endP ∧ off_b.toNat < off'.toNat ∧
                            WatchSliceOk c F0 s (2 * vv.toNat) off'.toNat (endP - off'.toNat))
                          (fun _ ⟨hp', off', ⟨⟩⟩ m_w ⟨hm_w, hle', hgt', hsl'⟩ => by
                            subst m_w; p_lets
                            exact ih_b (hp', off', ()) m0 (by dsimp only; om) ⟨rfl, hle', hsl'⟩)
                          (fun Jw hJw => by
                            p_jnz
                            rcases hw0_cases with
                              ⟨hbin, _, hld_vo, hle1, hlt1, hrest⟩ | ⟨hlrg, hle2, hlt2, hrest⟩
                            · refine ⟨fun _ => ?_, fun h => absurd h hbin⟩
                              p_lets
                              refine wp_join_group
                                (fun ((_hp', ()) : Tup Val [.bool]) m_i => m_i = m0)
                                (fun _ ⟨hp', ⟨⟩⟩ m_i hm_i => by
                                  subst m_i; p_lets
                                  exact hJw (hp', off_b + 1#64, ()) m0 ⟨rfl, hle1, hlt1, hrest⟩)
                                (fun Ji hJi => by
                                  p_jnz
                                  refine ⟨fun _ => ?_,
                                    fun _ => by p_lets; exact hJi (hp_b, ()) m0 rfl⟩
                                  p_load hld_vo; p_jnz
                                  exact ⟨fun _ => by p_lets; exact hJi (true, ()) m0 rfl,
                                    fun _ => by p_lets; exact hJi (hp_b, ()) m0 rfl⟩)
                            · refine ⟨fun h => absurd hlrg h, fun _ => ?_⟩
                              p_lets
                              exact hJw (hp_b, off_b + 2#64, ()) m0 ⟨rfl, hle2, hlt2, hrest⟩),
                      fun _ => by p_lets; exact hJv (hn_a, hp_b, ()) m0 rfl⟩
                · intro Ba hBa; p_jnz
                  refine ⟨fun hoff_lt => by
                      p_jnz
                      refine ⟨fun _ => by p_lets; exact hBa () m0 rfl, fun _ => ?_⟩
                      obtain ⟨w0, hld_w, hw0_cases⟩ :=
                        lucky_watch_entry_facts hlen hendN_le hendN_bv hm0 hsl_a hoff_lt
                      p_load hld_w; p_lets
                      refine wp_join_group
                        (fun ((_hn', off', ()) : Tup Val [.bool, i64]) m_w =>
                          m_w = m0 ∧ off'.toNat ≤ endN ∧ off_a.toNat < off'.toNat ∧
                          WatchSliceOk c F0 s (2 * vv.toNat + 1) off'.toNat (endN - off'.toNat))
                        (fun _ ⟨hn', off', ⟨⟩⟩ m_w ⟨hm_w, hle', hgt', hsl'⟩ => by
                          subst m_w; p_lets
                          exact ih_a (hn', off', ()) m0 (by dsimp only; om) ⟨rfl, hle', hsl'⟩)
                        (fun Jw hJw => by
                          p_jnz
                          rcases hw0_cases with
                            ⟨hbin, _, hld_vo, hle1, hlt1, hrest⟩ | ⟨hlrg, hle2, hlt2, hrest⟩
                          · refine ⟨fun _ => ?_, fun h => absurd h hbin⟩
                            p_lets
                            refine wp_join_group
                              (fun ((_hn', ()) : Tup Val [.bool]) m_i => m_i = m0)
                              (fun _ ⟨hn', ⟨⟩⟩ m_i hm_i => by
                                subst m_i; p_lets
                                exact hJw (hn', off_a + 1#64, ()) m0 ⟨rfl, hle1, hlt1, hrest⟩)
                              (fun Ji hJi => by
                                p_jnz
                                refine ⟨fun _ => ?_,
                                  fun _ => by p_lets; exact hJi (hn_a, ()) m0 rfl⟩
                                p_load hld_vo; p_jnz
                                exact ⟨fun _ => by p_lets; exact hJi (true, ()) m0 rfl,
                                  fun _ => by p_lets; exact hJi (hn_a, ()) m0 rfl⟩)
                          · refine ⟨fun h => absurd hlrg h, fun _ => ?_⟩
                            p_lets; exact hJw (hn_a, off_a + 2#64, ()) m0 ⟨rfl, hle2, hlt2, hrest⟩),
                    fun _ => by p_lets; exact hBa () m0 rfl⟩
          · intro Jb2 hJb2; p_jnz
            exact ⟨fun _ => by
                p_jnz
                exact ⟨fun _ => by p_lets; exact hB2 () m0 rfl,
                  fun _ => by p_lets; exact hJb2 () m0 rfl⟩,
              fun _ => by p_lets; exact hJb2 () m0 rfl⟩
    · intro B1 hB1; p_jnz
      refine ⟨fun hplt_b => ?_, fun _ => by p_lets; exact hB1 () m0 rfl⟩
      -- `p < alen`: join for `(!hn1 || !hp1)`
      p_lets
      refine wp_join_group (fun () m_b => m_b = m0) ?_ ?_
      · rintro _ ⟨⟩ m_b hm_b; subst m_b
        obtain ⟨hdrW, szW, hpref, hld_hdr, hld_sz, hnxt_eq, hnxt_gt, hnxt_le, hnxt_mem,
            hgarb_fn, hsz_eq⟩ := lucky_arena_hdr_facts hinv hm0 hp_mem hplt_b
        have hwf := hinv.core.arena.refs_wf pv.toNat hpref
        have harl : s.arena.length = c.arena_cap := hlen.arena_len_arr
        have harl0 : s0.arena.length = c.arena_cap := hlen0.arena_len_arr
        have hcap : s.arena_len ≤ c.arena_cap := hlen.arena_len_le
        p_load hld_hdr; p_load hld_sz; p_lets
        c0_call hNext; refine ⟨c, s0, R, rfl, hlen0, hm0, ?_⟩
        p_lets
        refine wp_join_group
          (fun ((_hn', _hp', ()) : Tup Val [.bool, .bool]) m_if => m_if = m0) ?_ ?_
        · rintro _ ⟨hn', hp', ⟨⟩⟩ m_if hm_if; subst m_if; p_lets
          exact ih1 (hn', hp', _, ()) m0 (by dsimp only; rw [hnxt_eq]; om)
            ⟨rfl, by rwa [hnxt_eq]⟩
        · intro Jc hJc; p_jnz
          refine ⟨fun hgarb_b => ?_, fun _ => by p_lets; exact hJc (hn1, hp1, ()) m0 rfl⟩
          p_jnz; refine ⟨fun _ => ?_, fun _ => by p_lets; exact hJc (hn1, hp1, ()) m0 rfl⟩
          p_jnz; refine ⟨fun _ => ?_, fun _ => by p_lets; exact hJc (hn1, hp1, ()) m0 rfl⟩
          have hgarb : arenaClauseGarb s pv.toNat = false := hgarb_fn hgarb_b
          p_lets
          refine wp_loop_inv
            (fun ((_ap, _an, kv, ()) : Tup Val [.bool, .bool, i32]) mk =>
              mk = m0 ∧ kv.toNat ≤ arenaClauseSize s pv.toNat)
            (fun ((_ap, _an, kv, ()) : Tup Val [.bool, .bool, i32]) _ =>
              arenaClauseSize s pv.toNat - kv.toNat) ?_ ?_
          · intro Jk hJk; p_lets; exact hJk (false, false, 0#32, ()) m0 ⟨rfl, Nat.zero_le _⟩
          · rintro Jk ⟨ap, an, kv, ⟨⟩⟩ mk ⟨hmk, hkle⟩ ihk; subst mk; p_jnz
            refine ⟨fun hklt_b => ?_, fun _ => ?_⟩
            · have hklt : kv.toNat < arenaClauseSize s pv.toNat := by
                simp only [BitVec.ult, decide_eq_true_eq] at hklt_b; om
              have hidx : (pv + 3 + kv.setWidth 64).toNat = pv.toNat + 3 + kv.toNat := by
                have hp3 : (pv + 3).toNat = pv.toNat + 3 :=
                  bv64_add_const_toNat (k := 3) (by decide) (by om)
                rw [BitVec.toNat_add, hp3, bv32_zext64_toNat,
                  Nat.mod_eq_of_lt (by have := hwf.2.2.1; om)]
              have hl_mem : (s0.arena[(pv + 3 + kv.setWidth 64).toNat]'(by om)).toNat ∈
                  arenaClauseLits s pv.toNat := by
                rw [mem_arenaClauseLits_iff (by om)]
                exact ⟨kv.toNat, hklt, by simp only [s0, hidx]⟩
              have hl_lt : (s0.arena[(pv + 3 + kv.setWidth 64).toNat]'(by om)).toNat <
                  2 * c.mv := hinv.core.arena.lits_lt pv.toNat hpref hgarb _ hl_mem
              have hvl : s0.vals.length = 2 * c.mv := hlen0.vals_len
              have hk1 : (kv + 1#32).toNat = kv.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by have := hwf.2.2.1; om)]
              p_load (c0_load_arena_arena (i := pv + 3 + kv.setWidth 64) (by om) hm0)
              generalize hlv : s0.arena[(pv + 3 + kv.setWidth 64).toNat]'(by om) = lv at hl_lt ⊢
              p_lets
              refine wp_join_group
                (fun ((_ap', _an', ()) : Tup Val [.bool, .bool]) m_k => m_k = m0)
                (fun _ ⟨ap', an', ⟨⟩⟩ m_k hm_k => by
                  subst m_k; p_lets
                  exact ihk (ap', an', kv + 1#32, ()) m0
                    (by show arenaClauseSize s pv.toNat - (kv + 1#32).toNat <
                          arenaClauseSize s pv.toNat - kv.toNat; om)
                    ⟨rfl, by om⟩)
                (fun Jik hJik => by
                  p_load (c0_load_arena_vals (i := lv.setWidth 64)
                    (by rw [bv32_zext64_toNat]; om) hm0); p_jnz
                  refine ⟨fun _ => ?_, fun _ => by p_lets; exact hJik (ap, an, ()) m0 rfl⟩
                  p_lets
                  refine wp_join_group
                    (fun ((_ap', _an', ()) : Tup Val [.bool, .bool]) m_j => m_j = m0)
                    (fun _ ⟨ap', an', ⟨⟩⟩ m_j hm_j => by
                      subst m_j; p_lets; exact hJik (ap', an', ()) m0 rfl)
                    (fun Jj hJj => by
                      p_jnz
                      exact ⟨fun _ => by p_lets; exact hJj (true, an, ()) m0 rfl,
                        fun _ => by p_lets; exact hJj (ap, true, ()) m0 rfl⟩))
            · p_lets
              refine wp_join_group (fun ((_hn', ()) : Tup Val [.bool]) m_p => m_p = m0)
                (fun _ ⟨hn', ⟨⟩⟩ m_p hm_p => by
                  subst m_p; p_lets
                  refine wp_join_group (fun ((_hp', ()) : Tup Val [.bool]) m_q => m_q = m0)
                    (fun _ ⟨hp', ⟨⟩⟩ m_q hm_q => by
                      subst m_q; p_lets; exact hJc (hn', hp', ()) m0 rfl)
                    (fun Jq hJq => by
                      p_jnz
                      exact ⟨fun _ => by p_lets; exact hJq (hp1, ()) m0 rfl,
                        fun _ => by p_lets; exact hJq (true, ()) m0 rfl⟩))
                (fun Jp hJp => by
                  p_jnz
                  exact ⟨fun _ => by p_lets; exact hJp (hn1, ()) m0 rfl,
                    fun _ => by p_lets; exact hJp (true, ()) m0 rfl⟩)
      · intro Jb1 hJb1; p_jnz
        exact ⟨fun _ => by
            p_jnz
            exact ⟨fun _ => by p_lets; exact hB1 () m0 rfl,
              fun _ => by p_lets; exact hJb1 () m0 rfl⟩,
          fun _ => by p_lets; exact hJb1 () m0 rfl⟩

end LuckyProofs

end LeanQbe.T.Examples.Kissat.Plain

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_shuffle_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Init
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K3Shrink
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K3Shuffle
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kitten_shuffle_clauses` (`Proofs.Kitten.kitten_shuffle_clauses`)

Proves `Func.wp Γ kitten_shuffle_clauses_body` against `kittenShuffleClausesSpec` under canonical
`set_option framecalc.check true` (`0` `Proof.*` imports, `0` `public section`, `<= 100` cols).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 6. Watch-List Collection, Watch Loop, Queue Loop & Entry Point -/

private theorem k3sh_wchain_head {wn : List (BitVec 32)} {w0 : BitVec 32} {ws : List Nat}
    (hc : KittenWChain wn w0 ws) :
    w0 = (if h : 0 < ws.length then BitVec.ofNat 32 (ws[0]'h) else 0xFFFFFFFF#32) := by
  cases hc <;> simp

private theorem k3sh_wchain_next {wn : List (BitVec 32)} :
    ∀ {w0 : BitVec 32} {ws : List Nat}, KittenWChain wn w0 ws →
      ∀ t (ht : t < ws.length),
        wn[ws[t]'ht]? =
          some (if h : t + 1 < ws.length then BitVec.ofNat 32 (ws[t + 1]'h) else 0xFFFFFFFF#32)
  | _, _, .cons hw hc', 0, _ => by
    rw [List.getElem_cons_zero, List.getElem?_eq_getElem hw, k3sh_wchain_head hc']
    cases ‹List Nat› with
    | nil => simp
    | cons _ _ => simp
  | _, _, .cons _ hc', t + 1, ht => by
    simpa using k3sh_wchain_next hc' t (by simp at ht; omega)

private theorem k3sh_pull4 (A0 A1 A2 A3 A4 R : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) = (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R))))) := by
  ac_rfl

private theorem k3sh_collect_if_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {alen room w0 lit : BitVec 32} {rng0 : BitVec 64}
    {J : Cont [i64, i32]} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (halen : alen = ks0.alen) (hroom : room = ks0.acap - ks0.alen)
    (hlit : lit.toNat < 2 * ks0.nv.toNat)
    (hw0 : w0 = ks0.whead[lit.toNat]?.getD 0xFFFFFFFF#32)
    (hm0 : K3ShuffleMem E kPtr ks0 Rtail m0)
    (hJ : ∀ (rng' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = ks0.nassump →
      ks'.nv = ks0.nv → ks'.nc = ks0.nc → ks'.acap = ks0.acap → ks'.alen = ks0.alen →
      ks'.hdrTail = ks0.hdrTail →
      K3ShuffleMem E kPtr ks' Rtail m' → J (rng', lit + 1, ()) m') :
    wp Γ Q X
      (k3shCollectIfExpr (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena)) alen room w0 lit rng0 J) m0 := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  obtain ⟨chains, _, _, _, _, hwc, _⟩ := hinv0.watches
  let ws := chains[lit.toNat]?.getD []
  have hchain : KittenWChain ks0.wnext (ks0.whead[lit.toNat]?.getD 0xFFFFFFFF#32) ws :=
    (hwc lit.toNat hlit).1
  have hw_bnd : ∀ w ∈ ws, w < 2 * E.maxCl := fun w hw => by
    rw [← hsh0.wnext_len]; exact k1_wchain_lt_length hchain w hw
  have hroom_toNat : room.toNat = E.acap - ks0.alen.toNat := by
    have hle := hcl0.alen_le
    rw [hroom, hcl0.acap_eq, BitVec.toNat_sub_of_le (by
      change ks0.alen.toNat ≤ (BitVec.ofNat 32 E.acap).toNat
      unfold dimacsBound at hac_b
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hle)]
    unfold dimacsBound at hac_b
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let wOf : Nat → BitVec 32 := fun cnt =>
    if h : cnt < ws.length then BitVec.ofNat 32 (ws[cnt]'h) else 0xFFFFFFFF#32
  refine wp_while_state (ts := [i32, i32]) (α := Nat × List (BitVec 32))
    (fun p => (wOf p.1, BitVec.ofNat 32 p.1, ()))
    (fun p => ws.length - p.1)
    (fun p mp => p.1 ≤ ws.length ∧ p.1 ≤ room.toNat ∧ p.2.length = E.acap ∧
      (∀ j < ks0.alen.toNat, p.2[j]? = ks0.arena[j]?) ∧
      (∀ t, t < p.1 → p.2[alen.toNat + t]? = some (BitVec.ofNat 32 (ws[t]?.getD 0))) ∧
      K3ShuffleMem E kPtr { ks0 with arena := p.2 } Rtail mp) ?_ ?_
  · intro Jc hJc
    have h0 : wOf 0 = w0 := by
      rw [hw0, k3sh_wchain_head hchain]
    exact wp_jump_state
      (proj := fun p : Nat × List (BitVec 32) => (wOf p.1, BitVec.ofNat 32 p.1, ()))
      (0, ks0.arena) (by dsimp only; rw [h0]; rfl)
      (hJc (0, ks0.arena) m0 ⟨Nat.zero_le _, Nat.zero_le _, hsh0.arena_len,
        fun _ _ => rfl, fun _ ht => absurd ht (Nat.not_lt_zero _), hm0⟩)
  · rintro Jc ⟨cnt, ar⟩ mc ⟨hcnt_ws, hcnt_rm, har_len, har_old, har_ws, hmc⟩ ihc
    dsimp only at hcnt_ws hcnt_rm har_len har_old har_ws hmc ihc ⊢
    rw [Blocks.get_here]
    have hcnt_b : cnt < 2 ^ 32 := by unfold dimacsBound at hac_b; omega
    have hbcnt : (BitVec.ofNat 32 cnt).toNat = cnt := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt_b]
    refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ ms => ms = mc) ?_ ?_
    · rintro _J2 ⟨⟩ m2 hm2_eq
      rw [Blocks.get_here]
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × KittenState)
        (fun s => (s.1, ()))
        (fun s ms => KittenInv E.cap P s.2 ∧ s.2.max_v = E.mv32 ∧
          s.2.nassump = ks0.nassump ∧ s.2.nv = ks0.nv ∧ s.2.nc = ks0.nc ∧
          s.2.acap = ks0.acap ∧ s.2.alen = ks0.alen ∧ s.2.hdrTail = ks0.hdrTail ∧
          K3ShuffleMem E kPtr s.2 Rtail ms) ?_ ?_
      · rintro _J3 ⟨rng', ks'⟩ m3 ⟨hinv', hmv', hna', hnv', hnc', hac', hal', hht', hm3⟩
        rw [Blocks.get_here, wp_let_add_eq]
        simp only [Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
        rw [wp_jump]
        exact hJ rng' ks' m3 hinv' hmv' hna' hnv' hnc' hac' hal' hht' hm3
      · intro J3 hJ3
        have hJ3_hold : Unit → _ := fun () => hJ3
        clear hJ3
        rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
        simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
        refine ⟨fun heq_bv => ?_, fun _ => by
          rw [wp_jump]
          have hinv' := kittenInv_arena_above hinv0 (har_len.trans hsh0.arena_len.symm) har_old
          exact hJ3_hold () (rng0, { ks0 with arena := ar }) m2
            ⟨hinv', hmv0, rfl, rfl, rfl, rfl, rfl, rfl, hm2_eq ▸ hmc⟩⟩
        rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
        simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
        refine ⟨fun hgt_bv => ?_, fun _ => by
          rw [wp_jump]
          have hinv' := kittenInv_arena_above hinv0 (har_len.trans hsh0.arena_len.symm) har_old
          exact hJ3_hold () (rng0, { ks0 with arena := ar }) m2
            ⟨hinv', hmv0, rfl, rfl, rfl, rfl, rfl, rfl, hm2_eq ▸ hmc⟩⟩
        have hw_eq : wOf cnt = 0xFFFFFFFF#32 :=
          of_decide_eq_true (by simp at heq_bv; exact heq_bv)
        have hcnt_gt1 : 1 < cnt := by
          rw [BitVec.ult_iff_toNat_lt, show (1 : BitVec 32).toNat = 1 from rfl, hbcnt] at hgt_bv
          exact hgt_bv
        have hcnt_eq : ws.length = cnt := by
          by_cases hceq : ws.length = cnt
          · exact hceq
          · have hlt : cnt < ws.length := by omega
            have hw_lt : ws[cnt]'hlt < 2 * E.maxCl := hw_bnd _ (List.getElem_mem hlt)
            have hne_neg : BitVec.ofNat 32 (ws[cnt]'hlt) ≠ 0xFFFFFFFF#32 := by
              intro h
              have ht := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
              rw [show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at ht
              omega
            simp only [wOf, hlt, ↓reduceDIte] at hw_eq
            exact absurd hw_eq hne_neg
        have hfit : alen.toNat + (BitVec.ofNat 32 cnt).toNat ≤ E.acap := by
          rw [hbcnt, halen]; omega
        exact k3sh_fy_loop_wp hE hinv0 hmv0 halen hlit (by rw [hbcnt]; omega)
          (by rw [hbcnt]; exact hcnt_eq) hfit har_len har_old
          (fun t ht => by
            have ht' : t < cnt := by rw [hbcnt] at ht; exact ht
            have hw := har_ws t ht'
            rw [List.getElem?_eq_getElem (l := ws) (by omega), Option.getD_some] at hw
            exact hw)
          hchain (hm2_eq ▸ hmc)
          (fun rng' ks' m' a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
            hJ3_hold () (rng', ks') m' ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩)
    · intro J2 hJ2
      have hJ2_hold : Unit → _ := fun () => hJ2
      clear hJ2
      rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
      simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
      refine ⟨fun hne_bv => ?_, fun _ => by rw [wp_jump]; exact hJ2_hold () () mc rfl⟩
      rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
      simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
      refine ⟨fun hult_bv => ?_, fun _ => by rw [wp_jump]; exact hJ2_hold () () mc rfl⟩
      have hJ_hold : Unit → _ := fun () => ihc
      clear ihc
      rw [BitVec.ult_iff_toNat_lt, hbcnt] at hult_bv
      have hcnt_lt : cnt < ws.length := by
        by_cases hlt : cnt < ws.length
        · exact hlt
        · have hw_neg : wOf cnt = 0xFFFFFFFF#32 := by simp [wOf, hlt]
          simp [hw_neg] at hne_bv
      have hwn_lt : ws[cnt]'hcnt_lt < 2 * E.maxCl := hw_bnd _ (List.getElem_mem hcnt_lt)
      have hw_nat : (wOf cnt).toNat = ws[cnt]'hcnt_lt := by
        simp only [wOf, hcnt_lt, ↓reduceDIte]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hw_shl : (wOf cnt <<< (1 : Nat)).toNat = 2 * ws[cnt]'hcnt_lt := by
        rw [BitVec.toNat_shiftLeft, hw_nat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
        omega
      have har_add : (alen + BitVec.ofNat 32 cnt).toNat = alen.toNat + cnt := by
        unfold dimacsBound at hac_b
        rw [BitVec.toNat_add, hbcnt, Nat.mod_eq_of_lt (by rw [halen]; omega)]
      have hwl_len : (kittenInterleave ks0.wnext ks0.wblit).length = 4 * E.maxCl := by
        rw [kittenInterleave_length (hsh0.wnext_len.trans hsh0.wblit_len.symm), hsh0.wnext_len]
        omega
      have hwn_ex : (kittenInterleave ks0.wnext ks0.wblit)[2 * ws[cnt]'hcnt_lt]'(by
          rw [hwl_len]; omega) = wOf (cnt + 1) := by
        rw [kittenInterleave_getElem_even (hsh0.wnext_len.trans hsh0.wblit_len.symm)
          (by rw [hsh0.wnext_len]; exact hwn_lt)]
        have hn := k3sh_wchain_next hchain cnt hcnt_lt
        rw [List.getElem?_eq_getElem (by rw [hsh0.wnext_len]; exact hwn_lt),
          Option.some.injEq] at hn
        exact hn
      have hm_aw := sep_cast hmc (k3sh_pull_arena_wlink _ _ _ _ _ _ _ _ _ _)
      clear hmc
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i pk0 hpk0 _ hm_st
          rw [hpk0, har_add] at hm_st
          change Jc ((kittenInterleave ks0.wnext ks0.wblit)[(wOf cnt <<< (1 : Nat)).toNat],
            BitVec.ofNat 32 cnt + 1, ()) _
          simp only [hw_shl, hwn_ex]
          have hm_back := sep_cast hm_st (k3sh_sep_arena_wlink_out _ _ _ _ _ _ _ _ _ _)
          have hadd_cnt : BitVec.ofNat 32 cnt + 1 = BitVec.ofNat 32 (cnt + 1) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show (1 : BitVec 32).toNat = 1 from rfl]
            unfold dimacsBound at hac_b
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          rw [hadd_cnt]
          refine hJ_hold () (cnt + 1, ar.set (alen.toNat + cnt) (wOf cnt)) _
            (by change ws.length - (cnt + 1) < ws.length - cnt; omega)
            ⟨Nat.succ_le_of_lt hcnt_lt, by omega, by simp [har_len], fun j hj => ?_,
              fun t ht => ?_, ?_⟩
          · rw [List.getElem?_set_ne (by rw [halen]; omega)]
            exact har_old j hj
          · by_cases htc : t = cnt
            · subst htc
              rw [List.getElem?_set_self (by rw [har_len, halen]; omega),
                List.getElem?_eq_getElem hcnt_lt, Option.getD_some]
              simp only [wOf, hcnt_lt, ↓reduceDIte]
            · rw [List.getElem?_set_ne (by omega)]
              exact har_ws t (by omega)
          · exact hm_back

private theorem k3sh_watches_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {alen room nl : BitVec 32} {rng0 : BitVec 64}
    {rest : Val i64 → Expr Val Cont []} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (halen : alen = ks0.alen) (hroom : room = ks0.acap - ks0.alen)
    (hnl : nl = 2#32 * ks0.nv)
    (hm0 : K3ShuffleMem E kPtr ks0 Rtail m0)
    (hRest : ∀ (rng : BitVec 64) (ks : KittenState) (m : Mem 64),
      KittenInv E.cap P ks → ks.max_v = E.mv32 → ks.nassump = ks0.nassump →
      ks.nv = ks0.nv → ks.nc = ks0.nc → ks.acap = ks0.acap → ks.alen = ks0.alen →
      ks.hdrTail = ks0.hdrTail →
      K3ShuffleMem E kPtr ks Rtail m → wp Γ Q X (rest rng) m) :
    wp Γ Q X
      (k3shWatchesLoopExpr (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena)) alen room nl rng0 rest) m0 := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have heff_b := kittenSub_effV_bounds hE
  have hnl_toNat : nl.toNat = 2 * ks0.nv.toNat := by
    have := hcl0.nv_le
    rw [hnl, BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × Nat × KittenState)
    (fun p => (p.1, BitVec.ofNat 32 p.2.1, ()))
    (fun p => nl.toNat - p.2.1)
    (fun p mp => p.2.1 ≤ nl.toNat ∧ KittenInv E.cap P p.2.2 ∧ p.2.2.max_v = E.mv32 ∧
      p.2.2.nassump = ks0.nassump ∧ p.2.2.nv = ks0.nv ∧ p.2.2.nc = ks0.nc ∧
      p.2.2.acap = ks0.acap ∧ p.2.2.alen = ks0.alen ∧ p.2.2.hdrTail = ks0.hdrTail ∧
      K3ShuffleMem E kPtr p.2.2 Rtail mp) ?_ ?_
  · intro Jc hJc
    exact wp_jump_state
      (proj := fun p : BitVec 64 × Nat × KittenState => (p.1, BitVec.ofNat 32 p.2.1, ()))
      (rng0, 0, ks0) (by simp)
      (hJc (rng0, 0, ks0) m0 ⟨Nat.zero_le _, hinv0, hmv0, rfl, rfl, rfl, rfl, rfl, rfl, hm0⟩)
  · rintro Jc ⟨rng, lit, ks⟩ mc
      ⟨hlit_le, hinv, hmv, hna, hnv, hnc, hac, hal, hht, hmc⟩ ihc
    dsimp only at hlit_le hinv hmv hna hnv hnc hac hal hht hmc ihc ⊢
    rw [Blocks.get_here]
    have hlit_b : lit < 2 ^ 32 := by have := nl.isLt; omega
    have hblit : (BitVec.ofNat 32 lit).toNat = lit := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlit_b]
    rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
    simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
    refine ⟨fun hlt_bv => ?_, fun _ =>
      hRest rng ks mc hinv hmv hna hnv hnc hac hal hht hmc⟩
    rw [BitVec.ult_iff_toNat_lt, hblit] at hlt_bv
    have hJ_hold : Unit → _ := fun () => ihc
    clear ihc
    have hsh := kittenInv_shapes_at hE hinv hmv
    have hcl := kittenInv_clauses_at hE hinv hmv
    have hwh_lt : (BitVec.ofNat 32 lit).toNat < ks.whead.length := by
      rw [hsh.whead_len, hblit]; have := hcl.nv_le; rw [hnv] at this; omega
    have hm_w := sep_cast hmc (k3sh_pull4 _ _ _ _ _ _)
    clear hmc
    sym =>
      fsteps_nogrp
      ftactic =>
        have hm_back := sep_cast hm_w (k3sh_sep_whead_out _ _ _ _ _ _ _ _ _ _)
        refine k3sh_collect_if_wp hE hinv hmv (hal.trans (halen.symm)).symm
          (by rw [hac, hal]; exact hroom) (by rw [hblit, hnv, ← hnl_toNat]; exact hlt_bv)
          (by rw [List.getElem?_eq_getElem hwh_lt, Option.getD_some]) hm_back
          (fun rng' ks' m' a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_)
        have hadd_l : BitVec.ofNat 32 lit + 1 = BitVec.ofNat 32 (lit + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (1 : BitVec 32).toNat = 1 from rfl]
          have := nl.isLt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [hadd_l]
        exact hJ_hold () (rng', lit + 1, ks') m'
          (by change nl.toNat - (lit + 1) < nl.toNat - lit; omega)
          ⟨Nat.succ_le_of_lt hlt_bv, a1, a2, a3.trans hna, a4.trans hnv, a5.trans hnc,
            a6.trans hac, a7.trans hal, a8.trans hht, a9⟩

private theorem k3sh_pull12 (A0 A1 A2 R : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) = (A1 ⋆ (A2 ⋆ (A0 ⋆ R))) := by ac_rfl

private theorem k3sh_sep12_out (A1 A2 A0 R : Mem 64 → Prop) :
    (A1 ⋆ (A2 ⋆ (A0 ⋆ R))) = (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) := by ac_rfl

private theorem k3sh_pull3_hdr (A0 A1 A2 A3 R : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R)))) = (A0 ⋆ (A3 ⋆ (A1 ⋆ (A2 ⋆ R)))) := by ac_rfl

private theorem k3sh_sep3_hdr_out (A0 A3 A1 A2 R : Mem 64 → Prop) :
    (A0 ⋆ (A3 ⋆ (A1 ⋆ (A2 ⋆ R)))) = (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R)))) := by ac_rfl

private theorem k3sh_qlink_next_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState} {c val nv : BitVec 32}
    {J : Cont []} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : K3ShuffleMem E kPtr ks Rtail m0)
    (hht : ks.hdrTail.length = 7) (hqn : ks.qnext.length = E.effV)
    (hnv_eff : nv.toNat ≤ E.effV)
    (hJ : ∀ (qf' : BitVec 32) (qn' : List (BitVec 32)) (m' : Mem 64),
      qn'.length = E.effV →
      K3ShuffleMem E kPtr { ks with qfirst := qf', qnext := qn' } Rtail m' → J () m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var c, Arg.var nv, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var c, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQNext)), Arg.var p.fst, ()) } fun p =>
        Expr.store (t := i32) (Arg.var val) (Arg.var p.fst) (Expr.jump J ()))
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 7, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
        Expr.store (t := i32) (Arg.var val) (Arg.var p.fst) (Expr.jump J ()))) m0 := by
  rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
  simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
  refine ⟨fun hlt => ?_, fun _ => ?_⟩
  · rw [BitVec.ult_iff_toNat_lt] at hlt
    have hc_lt : c.toNat < ks.qnext.length := by rw [hqn]; omega
    unfold K3ShuffleMem at hm0
    have hm_qn := sep_cast hm0 k1f_pull2
    clear hm0
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i _ hpk _ hm_st
        rw [hpk] at hm_st
        have hm_back := sep_cast hm_st (k3sh_sep_qnext_out _ _ _ _ _ _ _ _ _ _)
        exact hJ ks.qfirst (ks.qnext.set c.toNat val) _ (by simp [hqn]) hm_back
  · have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hht
    unfold K3ShuffleMem at hm0
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i _ hpk _ hm_st
        rw [hpk, k3sh_hdr_set_qfirst] at hm_st
        exact hJ val ks.qnext _ hqn hm_st

private theorem k3sh_qlink_prev_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState} {c val nv : BitVec 32}
    {J : Cont []} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : K3ShuffleMem E kPtr ks Rtail m0)
    (hht : ks.hdrTail.length = 7) (hqp : ks.qprev.length = E.effV)
    (hnv_eff : nv.toNat ≤ E.effV)
    (hJ : ∀ (ql' : BitVec 32) (qp' : List (BitVec 32)) (m' : Mem 64),
      qp'.length = E.effV →
      K3ShuffleMem E kPtr { ks with qlast := ql', qprev := qp' } Rtail m' → J () m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var c, Arg.var nv, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var c, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)), Arg.var p.fst, ()) } fun p =>
        Expr.store (t := i32) (Arg.var val) (Arg.var p.fst) (Expr.jump J ()))
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 8, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
        Expr.store (t := i32) (Arg.var val) (Arg.var p.fst) (Expr.jump J ()))) m0 := by
  rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
  simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
  refine ⟨fun hlt => ?_, fun _ => ?_⟩
  · rw [BitVec.ult_iff_toNat_lt] at hlt
    have hc_lt : c.toNat < ks.qprev.length := by rw [hqp]; omega
    unfold K3ShuffleMem at hm0
    have hm_qp := sep_cast hm0 k1f_pull1
    clear hm0
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i _ hpk _ hm_st
        rw [hpk] at hm_st
        have hm_back := sep_cast hm_st (k3sh_sep_qprev_out _ _ _ _ _ _ _ _ _ _)
        exact hJ ks.qlast (ks.qprev.set c.toNat val) _ (by simp [hqp]) hm_back
  · have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hht
    unfold K3ShuffleMem at hm0
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i _ hpk _ hm_st
        rw [hpk, k3sh_hdr_set_qlast] at hm_st
        exact hJ val ks.qprev _ hqp hm_st

private theorem k3sh_qtail_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState} {idx qs : BitVec 32}
    {rng1 : BitVec 64} {J : Cont [i64, i32]} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : K3ShuffleMem E kPtr ks Rtail m0)
    (hht : ks.hdrTail.length = 7) (hidx_qst : idx.toNat < ks.qstampArr.length)
    (hJ : ∀ (m' : Mem 64),
      K3ShuffleMem E kPtr
        { ks with
          qlast := idx, qstamp := ks.qstamp + 1,
          qstampArr := ks.qstampArr.set idx.toNat (ks.qstamp + 1) } Rtail m' →
      J (rng1, qs + 1, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 8, ()) } fun p_99 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_99.fst, Arg.imm 4, ()) } fun p_100 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_100.fst, ()) } fun p_101 =>
      Expr.store (t := i32) (Arg.var idx) (Arg.var p_101.fst) (
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 10, ()) } fun p_102 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_102.fst, Arg.imm 4, ()) } fun p_103 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_103.fst, ()) } fun p_104 =>
      Expr.load i32 (Arg.var p_104.fst) fun ld =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var ld, Arg.imm 1, ()) }
        fun p_105 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 10, ()) } fun p_106 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_106.fst, Arg.imm 4, ()) } fun p_107 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_107.fst, ()) } fun p_108 =>
      Expr.store (Arg.var p_105.fst) (Arg.var p_108.fst) (
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p_109 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_109.fst, Arg.imm 4, ()) } fun p_110 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)), Arg.var p_110.fst, ()) }
        fun p_111 =>
      Expr.store (Arg.var p_105.fst) (Arg.var p_111.fst) (
      Expr.let_
        { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var qs, Arg.imm 1, ()) }
        fun p =>
      Expr.jump J (Arg.var rng1, Arg.var p.fst, ()))))) m0 := by
  unfold K3ShuffleMem at hm0
  have hm_q3 := sep_cast hm0 (k3sh_pull3_hdr _ _ _ _ _)
  clear hm0
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hht
  have hkh_idx : (kittenHdrWords { ks with qlast := idx }).length = 32 :=
    kittenHdrWords_length hht
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pk0 hpk0 _ _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ hm_end
      simp only [hpk2, hpk1, hpk0, show 32 / 4 = 8 from rfl, show 40 / 4 = 10 from rfl,
        k3sh_hdr_set_qlast, show (kittenHdrWords { ks with qlast := idx })[10] = ks.qstamp from rfl,
        k3sh_hdr_set_qstamp] at hm_end
      have hm_out := sep_cast hm_end (k3sh_sep3_hdr_out _ _ _ _ _)
      exact hm_out

private theorem k3sh_queue_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {nv : BitVec 32} {seed : BitVec 64}
    {rest : Val i64 → Expr Val Cont []} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hnv0 : nv = ks0.nv)
    (hm0 : K3ShuffleMem E kPtr ks0 Rtail m0)
    (hRest : ∀ (rng : BitVec 64) (ks : KittenState) (m : Mem 64),
      KittenInv E.cap P ks → ks.max_v = E.mv32 → ks.nassump = ks0.nassump →
      ks.nv = ks0.nv → ks.nc = ks0.nc → ks.acap = ks0.acap → ks.alen = ks0.alen →
      ks.hdrTail = ks0.hdrTail →
      K3ShuffleMem E kPtr ks Rtail m → wp Γ Q X (rest rng) m) :
    wp Γ Q X
      (k3shQueueLoopExpr kPtr (kPtr + BitVec.ofNat 64 (4 * E.oQPrev))
        (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp))
        nv seed rest) m0 := by
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have heff_b := kittenSub_effV_bounds hE
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × Nat × KittenState)
    (fun p => (p.1, BitVec.ofNat 32 p.2.1, ()))
    (fun p => ks0.nv.toNat - p.2.1)
    (fun p mp => p.2.1 ≤ ks0.nv.toNat ∧ KittenInv E.cap P p.2.2 ∧ p.2.2.max_v = E.mv32 ∧
      p.2.2.nassump = ks0.nassump ∧ p.2.2.nv = ks0.nv ∧ p.2.2.nc = ks0.nc ∧
      p.2.2.acap = ks0.acap ∧ p.2.2.alen = ks0.alen ∧ p.2.2.hdrTail = ks0.hdrTail ∧
      K3ShuffleMem E kPtr p.2.2 Rtail mp) ?_ ?_
  · intro Jc hJc
    exact wp_jump_state
      (proj := fun p : BitVec 64 × Nat × KittenState => (p.1, BitVec.ofNat 32 p.2.1, ()))
      (seed, 0, ks0) (by simp)
      (hJc (seed, 0, ks0) m0 ⟨Nat.zero_le _, hinv0, hmv0, rfl, rfl, rfl, rfl, rfl, rfl, hm0⟩)
  · rintro Jc ⟨rng, qs, ks⟩ mc
      ⟨hqs_le, hinv, hmv, hna, hnv, hnc, hac, hal, hht, hmc⟩ ihc
    dsimp only at hqs_le hinv hmv hna hnv hnc hac hal hht hmc ihc ⊢
    rw [Blocks.get_here]
    have hqs_b : qs < 2 ^ 32 := by have := ks0.nv.isLt; omega
    have hbqs : (BitVec.ofNat 32 qs).toNat = qs := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqs_b]
    rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
    simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
    refine ⟨fun hlt_bv => ?_, fun _ =>
      hRest rng ks mc hinv hmv hna hnv hnc hac hal hht hmc⟩
    rw [BitVec.ult_iff_toNat_lt, hbqs, hnv0] at hlt_bv
    have hJ_hold : Unit → _ := fun () => ihc
    clear ihc
    have hsh := kittenInv_shapes_at hE hinv hmv
    have hcl := kittenInv_clauses_at hE hinv hmv
    have hnv_pos : 0 < nv.toNat := by rw [hnv0]; omega
    have hnv_eff : nv.toNat ≤ E.effV := by rw [hnv0, ← hnv]; exact hcl.nv_le
    refine k3sh_wp_rng_step rng nv
      (k3shQueueBodyExpr kPtr (kPtr + BitVec.ofNat 64 (4 * E.oQPrev))
        (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp))
        nv (BitVec.ofNat 32 qs) Jc) ?_
    dsimp only [k3shQueueBodyExpr]
    let rng1 := rng * 6364136223846793005#64 + 1442695040888963407#64
    let idx := ((BitVec.setWidth 64 nv * (rng1 >>> (32 : Nat))) >>> (32 : Nat)).setWidth 32
    have hidx_lt : idx.toNat < nv.toNat := k3_rng_idx_lt hnv_pos rng1
    have hidx_eff : idx.toNat < E.effV := by omega
    have hidx_qp : idx.toNat < ks.qprev.length := by rw [hsh.qprev_len]; exact hidx_eff
    have hidx_qn : idx.toNat < ks.qnext.length := by rw [hsh.qnext_len]; exact hidx_eff
    have hm12 := sep_cast hmc (k3sh_pull12 _ _ _ _)
    clear hmc
    sym =>
      fsteps_nogrp
      ftactic =>
        have hm0' : K3ShuffleMem E kPtr ks Rtail _ := sep_cast hm12 (k3sh_sep12_out _ _ _ _)
        let pv := ks.qprev[idx.toNat]'hidx_qp
        let nx := ks.qnext[idx.toNat]'hidx_qn
        refine wp_join_state (ts := []) (α := BitVec 32 × List (BitVec 32)) (fun _ => ())
          (fun p ms => p.2.length = E.effV ∧
            K3ShuffleMem E kPtr { ks with qfirst := p.1, qnext := p.2 } Rtail ms) ?_ ?_
        · rintro _J1 ⟨qf1, qn1⟩ m1 ⟨hqn1, hm1⟩
          dsimp only at hqn1 hm1
          rw [Blocks.get_here]
          refine wp_join_state (ts := []) (α := BitVec 32 × List (BitVec 32)) (fun _ => ())
            (fun p ms => p.2.length = E.effV ∧
              K3ShuffleMem E kPtr
                { ks with qfirst := qf1, qlast := p.1, qprev := p.2, qnext := qn1 } Rtail ms)
            ?_ ?_
          · rintro _J2 ⟨ql2, qp2⟩ m2 ⟨hqp2, hm2⟩
            dsimp only at hqp2 hm2
            rw [Blocks.get_here]
            unfold K3ShuffleMem at hm2
            have hkh2 : (kittenHdrWords
                { ks with qfirst := qf1, qlast := ql2, qprev := qp2, qnext := qn1 }).length =
                32 := kittenHdrWords_length hsh.hdrTail_len
            have h2_8 : (kittenHdrWords
                { ks with qfirst := qf1, qlast := ql2, qprev := qp2, qnext := qn1 })[8] =
                ql2 := rfl
            have hidx_qp2 : idx.toNat < qp2.length := by rw [hqp2]; exact hidx_eff
            have hidx_qn2 : idx.toNat < qn1.length := by rw [hqn1]; exact hidx_eff
            have hm2_12 := sep_cast hm2 (k3sh_pull12 _ _ _ _)
            clear hm2 hm1 hm0'
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i pk0 hpk0 _ _ _ pk1 hpk1 _ hm_st2
                rw [hpk1, hpk0, h2_8] at hm_st2
                let qp3 := qp2.set idx.toNat ql2
                let qn3 := qn1.set idx.toNat 0xFFFFFFFF#32
                have hqp3 : qp3.length = E.effV := by dsimp [qp3]; simp [hqp2]
                have hqn3 : qn3.length = E.effV := by dsimp [qn3]; simp [hqn1]
                have hm_st2' : K3ShuffleMem E kPtr
                    { ks with
                      qfirst := qf1, qlast := ql2,
                      qprev := qp3, qnext := qn3 }
                    Rtail _ :=
                  sep_cast hm_st2 (k3sh_sep12_out _ _ _ _)
                refine wp_join_state (ts := []) (α := BitVec 32 × List (BitVec 32))
                  (fun _ => ())
                  (fun p ms => p.2.length = E.effV ∧
                    K3ShuffleMem E kPtr
                      { ks with qfirst := p.1, qlast := ql2, qprev := qp3, qnext := p.2 }
                      Rtail ms) ?_ ?_
                · rintro _J3 ⟨qf4, qn4⟩ m4 ⟨hqn4, hm4⟩
                  dsimp only at hqn4 hm4
                  rw [Blocks.get_here]
                  have hidx_qst4 : idx.toNat < ks.qstampArr.length := by
                    rw [hsh.qstampArr_len]; exact hidx_eff
                  refine k3sh_qtail_step_wp hm4 hsh.hdrTail_len hidx_qst4 fun m5 hm5 => ?_
                  have hinv' : KittenInv E.cap P
                      { ks with
                        qfirst := qf4, qlast := idx, qprev := qp3, qnext := qn4,
                        qstamp := ks.qstamp + 1,
                        qstampArr := ks.qstampArr.set idx.toNat (ks.qstamp + 1) } :=
                    k3_queue_preserves_inv hE hinv hmv hqp3 hqn4 (by simp [hsh.qstampArr_len])
                  have hadd_qs : BitVec.ofNat 32 qs + 1 = BitVec.ofNat 32 (qs + 1) := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                      show (1 : BitVec 32).toNat = 1 from rfl]
                    have := hcl.nv_le
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega)]
                  rw [hadd_qs]
                  exact hJ_hold () (rng1, qs + 1, _) m5
                    (by change ks0.nv.toNat - (qs + 1) < ks0.nv.toNat - qs; omega)
                    ⟨by dsimp only; omega, hinv', hmv, hna, hnv, hnc, hac, hal, hht, hm5⟩
                · intro J3 hJ3
                  exact k3sh_qlink_next_wp
                    (ks := { ks with qfirst := qf1, qlast := ql2, qprev := qp3, qnext := qn3 })
                    hm_st2' hsh.hdrTail_len hqn3 hnv_eff
                    (fun qf4 qn4 m4 hqn4 hm4 => hJ3 (qf4, qn4) m4 ⟨hqn4, hm4⟩)
          · intro J2 hJ2
            exact k3sh_qlink_prev_wp hm1 hsh.hdrTail_len hsh.qprev_len hnv_eff
              (fun ql2 qp2 m2 hqp2 hm2 => hJ2 (ql2, qp2) m2 ⟨hqp2, hm2⟩)
        · intro J1 hJ1
          exact k3sh_qlink_next_wp hm0' hsh.hdrTail_len hsh.qnext_len hnv_eff
            (fun qf1 qn1 m1 hqn1 hm1 => hJ1 (qf1, qn1) m1 ⟨hqn1, hm1⟩)

public theorem kitten_shuffle_clauses_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, kittenShuffleClausesSpec args m Q X →
      Func.wp Γ kitten_shuffle_clauses_body args m Q X := by
  rintro ⟨hp, seed, ⟨⟩⟩ m0 Q X ⟨P, h, scr, R, hpre, hm0, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks0 := kittenStateOfScratch L scr
  let E := kittenSubOf L ks0.max_v.toNat
  let kPtr := L.kPtr h.scratch_buf
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hinv : KittenInv E.cap P ks0 := by rw [hEcap]; exact hpre.inv
  have hmv : ks0.max_v = E.mv32 := by
    apply BitVec.eq_of_toNat_eq; rw [kittenSub_mv32_toNat hE]
    exact (kittenSubOf_effV hpre.inv.heff).symm
  have hmv_eq : BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
      L.mv32 := kittenHdr_mv32_eq hpre.scr_ge
  let Rtail := Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)
  have hm1 : K3ShuffleMem E kPtr ks0 Rtail m0 := k3sh_mem_in hpre hm0
  dsimp only [Func.wp, kitten_shuffle_clauses_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hz : BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
                0#32 := by assumption
            rw [hmv_eq] at hz
            have h0 := congrArg BitVec.toNat hz
            rw [kittenLayout_mv32_toNat hL, show (0#32 : BitVec 32).toNat = 0 from rfl] at h0
            have := hL.1; omega
        · ftactic =>
            rw [hmv_eq]
            sym =>
              ftactic =>
                rw [k1_flip_kPtr_eq_c0 L hL h.scratch_buf]
                rw [show L.kPtr h.scratch_buf = kPtr from rfl]
                clear hm0
                have hsh := kittenInv_shapes_at hE hinv hmv
                have hcl := kittenInv_clauses_at hE hinv hmv
                have hkh0 : (kittenHdrWords ks0).length = 32 :=
                  kittenHdrWords_length hsh.hdrTail_len
                have h21 : (kittenHdrWords ks0)[21] = E.mv32 := by rw [← hmv]; rfl
                have h23 : (kittenHdrWords ks0)[23] = E.mc32 := hcl.max_cl_eq
                have h0 : (kittenHdrWords ks0)[0] = ks0.nv := rfl
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact k3sh_post_finish hpre hQ ks0 _ hinv hmv hpre.nassump_zero
                        rfl rfl rfl hm1
                  · ftactic =>
                      dsimp only
                      simp only [h21, h23, h0, k1_ptr_qprev kPtr hE, k1_ptr_qnext kPtr hE,
                        k1_ptr_qstamp kPtr hE, k1_ptr_whead kPtr hE, k1_ptr_wlink_step kPtr hE,
                        k1_ptr_cloff_step kPtr hE, k1_ptr_clsz_step kPtr hE,
                        k1_ptr_units_step kPtr hE, k1_ptr_arena_step kPtr hE]
                      simp only [k1_ptr_wtail_step kPtr hE]
                      let restW : Val i64 → Expr Val Cont [] := fun rngW =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
                          fun p_87 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_87.fst, Arg.imm 4, ()) } fun p_88 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var kPtr, Arg.var p_88.fst, ()) } fun p_89 =>
                        Expr.load i32 (Arg.var p_89.fst) fun ld =>
                        k3shUnitsLoopExpr (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ld rngW
                      let restQ : Val i64 → Expr Val Cont [] := fun rngQ =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 9, ()) }
                          fun p_2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_2.fst, Arg.imm 4, ()) } fun p_3 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var kPtr, Arg.var p_3.fst, ()) } fun p_4 =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 8, ()) }
                          fun p_5 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_5.fst, Arg.imm 4, ()) } fun p_6 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var kPtr, Arg.var p_6.fst, ()) } fun p_7 =>
                        Expr.load i32 (Arg.var p_7.fst) fun ld =>
                        Expr.store (Arg.var ld) (Arg.var p_4.fst) (
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) }
                          fun p_8 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_8.fst, Arg.imm 4, ()) } fun p_9 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var kPtr, Arg.var p_9.fst, ()) } fun p_10 =>
                        Expr.load i32 (Arg.var p_10.fst) fun ld =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 14, ()) }
                          fun p_11 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_11.fst, Arg.imm 4, ()) } fun p_12 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var kPtr, Arg.var p_12.fst, ()) } fun p_13 =>
                        Expr.load i32 (Arg.var p_13.fst) fun ld_1 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.sub i32,
                            args := (Arg.var ld_1, Arg.var ld, ()) } fun p_14 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.shl i32,
                            args := (Arg.var ks0.nv, Arg.imm 1, ()) } fun p_15 =>
                        k3shWatchesLoopExpr
                          (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
                          (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                          (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
                          (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                          ld p_14.fst p_15.fst rngQ restW)
                      change wp Γ Q X
                        (k3shQueueLoopExpr kPtr (kPtr + BitVec.ofNat 64 (4 * E.oQPrev))
                          (kPtr + BitVec.ofNat 64 (4 * E.oQNext))
                          (kPtr + BitVec.ofNat 64 (4 * E.oQStamp))
                          ks0.nv seed restQ) m0
                      refine k3sh_queue_loop_wp hE hinv hmv rfl hm1 ?_
                      intro rng1 ks1 m1 hinv1 hmv1 hna1 hnv1 hnc1 hac1 hal1 hht1 hm_q
                      dsimp only [restQ]
                      have hsh1 := kittenInv_shapes_at hE hinv1 hmv1
                      have hkh1 : (kittenHdrWords ks1).length = 32 :=
                        kittenHdrWords_length hsh1.hdrTail_len
                      have h1_8 : (kittenHdrWords ks1)[8] = ks1.qlast := rfl
                      have hinv1' : KittenInv E.cap P { ks1 with qsearch := ks1.qlast } :=
                        k3_queue_preserves_inv hE hinv1 hmv1 hsh1.qprev_len hsh1.qnext_len
                          hsh1.qstampArr_len
                      unfold K3ShuffleMem at hm_q
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i pk_qs hpk_qs _ hm_qs
                          have hkh2 :
                              (kittenHdrWords { ks1 with qsearch := ks1.qlast }).length = 32 :=
                            kittenHdrWords_length hsh1.hdrTail_len
                          have h13 : pk_qs[52 / 4] = ks1.alen := by
                            simp only [hpk_qs, show 52 / 4 = 13 from rfl, show 36 / 4 = 9 from rfl]
                            rw [List.getElem_set_ne (by decide)]; rfl
                          have h14 : pk_qs[56 / 4] = ks1.acap := by
                            simp only [hpk_qs, show 56 / 4 = 14 from rfl, show 36 / 4 = 9 from rfl]
                            rw [List.getElem_set_ne (by decide)]; rfl
                          rw [hpk_qs, h1_8, k3sh_hdr_set_qsearch] at hm_qs
                          simp only [h13, h14]
                          have heff_b := kittenSub_effV_bounds hE
                          have hcl1 := kittenInv_clauses_at hE hinv1 hmv1
                          have hnv_le0 : ks0.nv.toNat ≤ E.effV := by rw [← hnv1]; exact hcl1.nv_le
                          have hshl1 : (ks0.nv <<< (1 : Nat)) = 2#32 * ks0.nv := by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul,
                              show (2#32 : BitVec 32).toNat = 2 from rfl, Nat.shiftLeft_eq,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                            omega
                          rw [hshl1]
                          refine k3sh_watches_loop_wp hE hinv1' hmv1 rfl rfl
                            (congrArg (2#32 * ·) hnv1.symm) hm_qs
                            (fun rng2 ks3 m3 hinv3 hmv3 hna3 hnv3 hnc3 hac3 hal3 hht3 hm_w => ?_)
                          have hsh3 := kittenInv_shapes_at hE hinv3 hmv3
                          have hkh3 : (kittenHdrWords ks3).length = 32 :=
                            kittenHdrWords_length hsh3.hdrTail_len
                          have h3_29 : (kittenHdrWords ks3)[29] = ks3.hdrTail[4]?.getD 0#32 :=
                            Option.some.inj
                              ((List.getElem?_eq_getElem (by rw [hkh3]; decide)).symm.trans
                                (k3sh_hdr_29 ks3 hsh3.hdrTail_len))
                          dsimp only [restW]
                          unfold K3ShuffleMem at hm_w
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have h116 :
                                  (kittenHdrWords ks3)[116 / 4] = ks3.hdrTail[4]?.getD 0#32 :=
                                h3_29
                              rw [h116]
                              refine k3sh_units_loop_wp hE hinv3 hmv3 hm_w
                                (fun ks4 m4 hinv4 hmv4 hna4 hnv4 hnc4 hac4 _ hm_u => ?_)
                              exact k3sh_post_finish hpre hQ ks4 _ hinv4 hmv4
                                (by rw [hna4, hna3, hna1]; exact hpre.nassump_zero)
                                (hnv4.trans (hnv3.trans hnv1))
                                (hnc4.trans (hnc3.trans hnc1))
                                (hac4.trans (hac3.trans hac1)) hm_u

end LeanQbe.T.Examples.Kissat.Proofs.Kitten

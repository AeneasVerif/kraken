/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_init
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Init
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kitten_init` (`Proofs.Kitten.kitten_init`)

Exports:
1. `kitten_init_full_wp`: full-strength `FullMem`-free contract with `KittenInitFullPost`.
2. `kitten_init_wp`: public `Spec.Kitten.kittenInitSpec` contract derived directly from
   `kitten_init_full_wp` by splitting `kittenWorkMem`.

Zero `Proof.*` imports; zero `public section`; `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem k2i_sep_work_in (H G S R1 R2 R3 R : Mem 64 → Prop) :
    ((H ⋆ (R1 ⋆ G ⋆ R2 ⋆ S ⋆ R3) ⋆ R) =
      (H ⋆ G ⋆ S ⋆ (R1 ⋆ R2 ⋆ R3 ⋆ R))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem k2i_sep_scr_to_front (H G A K R : Mem 64 → Prop) :
    ((H ⋆ G ⋆ (A ⋆ K) ⋆ R) = (K ⋆ (H ⋆ G ⋆ A ⋆ R))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem k2i_hdr_hp_sep (H A1 A2 A3 A4 A5 A6 A7 A8 A9 K HP G S R : Mem 64 → Prop) :
    (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆
      (K ⋆ (HP ⋆ (G ⋆ (S ⋆ R)))))))))))))) =
    (H ⋆ (HP ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆
      (A9 ⋆ (K ⋆ (G ⋆ (S ⋆ R)))))))))))))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem k2i_with_rest {A R : Mem 64 → Prop} {m : Mem 64} {G : Prop}
    (hm : (A ⋆ R) m)
    (h : ∀ Rest : Mem 64 → Prop, (A ⋆ Rest) m →
      (∀ B m', (B ⋆ Rest) m' → (B ⋆ R) m') → G) : G :=
  h R hm (fun _ _ hB => hB)

private def k2iHdrState (E : KittenSub) (ks0 : KittenState) (nv : BitVec 32) : KittenState :=
  { ks0 with
    nv := nv, nc := 0#32, lvl := 0#32, prop := 0#32, trl_end := 0#32, unass := nv,
    incons := 0#32, qfirst := if nv = 0#32 then 0xFFFFFFFF#32 else 0#32,
    qlast := if nv = 0#32 then 0xFFFFFFFF#32 else nv - 1#32,
    qsearch := if nv = 0#32 then 0xFFFFFFFF#32 else nv - 1#32,
    qstamp := if nv = 0#32 then 0#32 else nv,
    ticks := 0#32, tick_lim := 16384#32, alen := 0#32, acap := BitVec.ofNat 32 E.acap,
    nassump := 0#32, nkl := 0#32, nana := 0#32, status := 0#32, phase := 0#32,
    openCnt := 0#32, max_v := E.mv32, max_orig := BitVec.ofNat 32 E.maxOrig,
    max_cl := E.mc32, neq := 0#32,
    hdrTail := [0#32, 0xFFFFFFFF#32, 0#32, 0#32, 0#32, 0#32, 0#32] }

private def k2iHdrMid (E : KittenSub) (nv : BitVec 32) : List (BitVec 32) :=
  [ nv, 0#32, 0#32, 0#32, 0#32, nv, 0#32,
    0#32, 0#32, 0#32, 0#32, 0#32, 16384#32,
    0#32, BitVec.ofNat 32 E.acap, 0#32, 0#32, 0#32, 0#32, 0#32,
    0#32, E.mv32, BitVec.ofNat 32 E.maxOrig, E.mc32, 0#32,
    0#32, 0xFFFFFFFF#32, 0#32, 0#32, 0#32, 0#32, 0#32 ]

private theorem k2i_hdr_mid_eq {E : KittenSub} {cap : BitVec 64} {nv : BitVec 32}
    (hmax_orig : E.cap.mv32 * 3#32 = BitVec.ofNat 32 E.maxOrig)
    (hacap_eq :
      ((cap - ((((((1280#32 + (E.cap.mv32 <<< (1#32 : BitVec 32))) + 32#32) +
        15#32 * E.mv32) + (E.mv32 >>> (1#32 : BitVec 32))) + 6#32 * E.mc32).setWidth 64)).setWidth
        32) = BitVec.ofNat 32 E.acap) :
    ((((((((List.replicate 32 0#32).set (0 / 4) nv).set (20 / 4) nv).set (48 / 4) 16384#32).set
      (104 / 4) 0xFFFFFFFF#32).set (84 / 4) E.mv32).set (88 / 4) (E.cap.mv32 * 3#32)).set
      (92 / 4) E.mc32).set (56 / 4)
      ((cap - ((((((1280#32 + (E.cap.mv32 <<< (1#32 : BitVec 32))) + 32#32) +
        15#32 * E.mv32) + (E.mv32 >>> (1#32 : BitVec 32))) + 6#32 * E.mc32).setWidth 64)).setWidth
        32) = k2iHdrMid E nv := by
  rw [hmax_orig, hacap_eq]; rfl

private theorem k2i_hdr_mid_nv0 {E : KittenSub} {ks0 : KittenState} {nv : BitVec 32}
    (hnv0 : nv = 0#32) :
    (((k2iHdrMid E nv).set (28 / 4) 0xFFFFFFFF#32).set (32 / 4) 0xFFFFFFFF#32).set (36 / 4)
      0xFFFFFFFF#32 = kittenHdrWords (k2iHdrState E ks0 nv) := by
  subst hnv0; rfl

private theorem k2i_hdr_mid_nvnz {E : KittenSub} {ks0 : KittenState} {nv : BitVec 32}
    (hnv_nz : nv ≠ 0#32) :
    ((((k2iHdrMid E nv).set (28 / 4) 0#32).set (32 / 4) (nv - 1#32)).set (36 / 4)
      (nv - 1#32)).set (40 / 4) nv = kittenHdrWords (k2iHdrState E ks0 nv) := by
  simp [k2iHdrMid, k2iHdrState, kittenHdrWords, hnv_nz]

private def K2InitVarsPost (E : KittenSub) (kPtr : BitVec 64) (ks0 ksHdr : KittenState)
    (lim0 : BitVec 32) (R_tail : Mem 64 → Prop) (m2 : Mem 64) : Prop :=
  ∃ lvl' rsn' qprev' qnext' qst' flags' : List (BitVec 32),
    lvl'.length = E.effV ∧ rsn'.length = E.effV ∧
    qprev'.length = E.effV ∧ qnext'.length = E.effV ∧
    qst'.length = E.effV ∧ flags'.length = E.effV ∧
    (∀ v < lim0.toNat, lvl'[v]? = some 0#32) ∧
    (∀ v, lim0.toNat ≤ v → v < E.effV → lvl'[v]? = ks0.lvlArr[v]?) ∧
    (∀ v < lim0.toNat, rsn'[v]? = some 0xFFFFFFFF#32) ∧
    (∀ v, lim0.toNat ≤ v → v < E.effV → rsn'[v]? = ks0.rsn[v]?) ∧
    (∀ v < lim0.toNat, flags'[v]? = some 0#32) ∧
    (∀ v, lim0.toNat ≤ v → v < E.effV → flags'[v]? = ks0.flags[v]?) ∧
    K2InitMem E kPtr (kittenHdrWords ksHdr) lvl' rsn' qprev' qnext' qst' flags'
      ks0.vals ks0.whead ks0.wtail R_tail m2

private theorem k2i_zero_hdr_eq {hdr0 : List (BitVec 32)}
    (hlen : hdr0.length = 32) (hzero : ∀ j < 32, hdr0[j]? = some (0 : BitVec 32)) :
    hdr0 = List.replicate 32 0#32 := by
  apply List.ext_getElem?; intro j
  by_cases hj : j < 32
  · rw [hzero j hj, List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

private theorem k2i_finish_pack {h : FullHdr} {hp : BitVec 64} {E : KittenSub}
    {ks0_raw ks0 : KittenState} {nv prev_mv hw lim0 : BitVec 32}
    {gu scr lvl' rsn' qprev' qnext' qst' flags' wh' wt' : List (BitVec 32)}
    {vals' : List (BitVec 8)} {R : Mem 64 → Prop} {m_w : Mem 64} {Q : Post []}
    (hE : E.Valid) (hEcap : E.cap = kittenLayoutOfCap h.scratch_cap.toNat)
    (hge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hscr_len : scr.length = h.scratch_cap.toNat) (hsh0 : ks0.ShapesOk E)
    (hprev_raw : ks0_raw.max_v = prev_mv) (hprev_eq : prev_mv = E.mv32 → ks0 = ks0_raw)
    (hnv_mv : nv.toNat ≤ E.effV)
    (hlim_eq : lim0 = if nv = E.mv32 ∧ prev_mv = E.mv32 ∧ hw.ult E.mv32 then hw else nv)
    (hhwm0 : KittenHwmClean E.cap (gu[33]?.getD 0#32) ks0_raw)
    (hhw_eq : gu[33]?.getD 0#32 = hw)
    (hll : lvl'.length = E.effV) (hrl : rsn'.length = E.effV)
    (hpl : qprev'.length = E.effV) (hnl : qnext'.length = E.effV)
    (hql : qst'.length = E.effV) (hfl : flags'.length = E.effV)
    (hvl : vals'.length = 2 * E.effV) (hwl : wh'.length = 2 * E.effV)
    (hwtl : wt'.length = 2 * E.effV)
    (hlvl_p : ∀ v < lim0.toNat, lvl'[v]? = some 0#32)
    (hlvl_t : ∀ v, lim0.toNat ≤ v → v < E.effV → lvl'[v]? = ks0.lvlArr[v]?)
    (hrsn_p : ∀ v < lim0.toNat, rsn'[v]? = some 0xFFFFFFFF#32)
    (hrsn_t : ∀ v, lim0.toNat ≤ v → v < E.effV → rsn'[v]? = ks0.rsn[v]?)
    (hfl_p : ∀ v < lim0.toNat, flags'[v]? = some 0#32)
    (hfl_t : ∀ v, lim0.toNat ≤ v → v < E.effV → flags'[v]? = ks0.flags[v]?)
    (hval_p : ∀ l < 2 * lim0.toNat, vals'[l]? = some 0#8)
    (hval_t : ∀ l, 2 * lim0.toNat ≤ l → l < 2 * E.effV → vals'[l]? = ks0.vals[l]?)
    (hwh_p : ∀ l < 2 * lim0.toNat, wh'[l]? = some 0xFFFFFFFF#32)
    (hwh_t : ∀ l, 2 * lim0.toNat ≤ l → l < 2 * E.effV → wh'[l]? = ks0.whead[l]?)
    (hwt_p : ∀ l < 2 * lim0.toNat, wt'[l]? = some 0xFFFFFFFF#32)
    (hwt_t : ∀ l, 2 * lim0.toNat ≤ l → l < 2 * E.effV → wt'[l]? = ks0.wtail[l]?)
    (hm_w : K2InitMem E (E.cap.kPtr h.scratch_buf) (kittenHdrWords (k2iHdrState E ks0 nv))
      lvl' rsn' qprev' qnext' qst' flags' vals' wh' wt'
      (kittenInitRest E (E.cap.kPtr h.scratch_buf) ks0 ⋆
        (Eq (h.At hp) ⋆ (array (t := i32) h.glue_used gu ⋆
          (array (t := i32) h.scratch_buf (scr.take E.cap.k6Base) ⋆ R)))) m_w)
    (hcont : ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      KittenInitFullPost h nv gu scr gu' scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m') :
    let ks' : KittenState :=
      { k2iHdrState E ks0 nv with
        lvlArr := lvl', rsn := rsn', qprev := qprev', qnext := qnext',
        qstampArr := qst', flags := flags', vals := vals', whead := wh', wtail := wt' }
    let scr' := scr.take E.cap.k6Base ++ kittenToSlab ks'
    (array (t := i32) h.glue_used gu ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R)) m_w ∧
    ∀ (gu' : List (BitVec 32)) (mF : Mem 64),
      gu'.length = 64 → (∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?) →
      gu'[5]? = some 0#32 →
      gu'[33]? = some (if nv = E.mv32 then 0#32 else if prev_mv ≠ E.mv32 then 0xFFFFFFFF#32
        else if hw.ult nv then nv else hw) →
      (array (t := i32) h.glue_used gu' ⋆
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R)) mF → Q () mF := by
  intro ks' scr'
  have hsh' : ks'.ShapesOk E :=
    { hsh0 with
      hdrTail_len := rfl, lvlArr_len := hll, rsn_len := hrl
      qprev_len := hpl, qnext_len := hnl, qstampArr_len := hql, flags_len := hfl
      vals_len := hvl, whead_len := hwl, wtail_len := hwtl }
  have ⟨hinvF, hsyncF, hhwmF⟩ :=
    k2i_finish_inv_hwm hE hsh0 hsh' hprev_raw hprev_eq hnv_mv hlim_eq (hhw_eq ▸ hhwm0)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hlvl_p hlvl_t hrsn_p hrsn_t hfl_p hfl_t hval_p hval_t hwh_p hwh_t hwt_p hwt_t
  have hL_scr : E.cap.scrLen = h.scratch_cap.toNat := by
    rw [hEcap]; exact kittenLayoutOfCap_scrLen hge
  have hkb_le : E.cap.k6Base ≤ scr.length := by
    rw [hscr_len, ← hL_scr]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take E.cap.k6Base).length = E.cap.k6Base := List.length_take_of_le hkb_le
  have hm_pack :
      (array (t := i32) h.glue_used gu ⋆
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R)) m_w := by
    have hm_k : (kittenMem E (E.cap.kPtr h.scratch_buf) ks' ⋆
        (array (t := i32) h.scratch_buf (scr.take E.cap.k6Base) ⋆
          (array (t := i32) h.glue_used gu ⋆ (Eq (h.At hp) ⋆ R)))) m_w := by
      rw [kittenMem_eq_init]
      exact sep_cast hm_w (by dsimp only [K2InitMem, ks', k2iHdrState, kittenInitRest]; ac_rfl)
    have hjoin := kitten_append_eq_array_scratch (p := h.scratch_buf) hE htk_len hsh'
    have hm_j : (array (t := i32) h.glue_used gu ⋆ (Eq (h.At hp) ⋆
        (array (t := i32) h.scratch_buf (scr.take E.cap.k6Base) ⋆
          kittenMem E (E.cap.kPtr h.scratch_buf) ks') ⋆ R)) m_w := sep_cast hm_k (by ac_rfl)
    rwa [hjoin] at hm_j
  exact ⟨hm_pack, fun gu' mF hlen_g hoth h5z h33e hmF =>
    hcont gu' scr' mF
      (k2i_build_full_post hE hEcap hge hscr_len hsh' hinvF hsyncF hhwmF
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlen_g hoth h5z h33e)
      (sep_cast hmF (by ac_rfl))⟩

private theorem k2i_mv_mc_phase {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {L : KittenLayout} {nv : BitVec 32} {cont : Tup Val [i32] → Tup Val [i32] → Expr Val Cont []}
    (hL : L.Valid) (hnv_le : nv.toNat ≤ L.maxV)
    (hcont : ∀ (E : KittenSub), E.cap = L → E.Valid → nv.toNat ≤ E.effV →
      wp Γ Q X (cont (E.mv32, ()) (E.mc32, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p_3 =>
              Expr.group (sig := [[]])
                (fun _ =>
                  Blocks.cons
                    (fun _ =>
                      Expr.group (sig := [[i32]])
                        (fun _ =>
                          Blocks.cons
                            (fun p_5 =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.shl i32,
                                  args := (Arg.var p_5.fst, Arg.imm 3, ()) }
                                fun p_6 =>
                                Expr.let_
                                  { sig := [i32, i32], code := OpCode.shl i32,
                                    args := (Arg.var L.mv32, Arg.imm 2, ()) }
                                  fun p_7 =>
                                  Expr.group (sig := [[i32]])
                                    (fun _ => Blocks.cons (fun p_8 => cont p_5 p_8) Blocks.nil)
                                    fun Js =>
                                    Expr.let_
                                      { sig := [i32, i32],
                                        code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                                        args := (Arg.var p_6.fst, Arg.var p_7.fst, ()) }
                                      fun p =>
                                      Expr.jnz (Arg.var p.fst)
                                        (Expr.jump Js.fst (Arg.var p_7.fst, ()))
                                        (Expr.jump Js.fst (Arg.var p_6.fst, ())))
                            Blocks.nil)
                        fun Js =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                            args := (Arg.var p_3.fst, Arg.var L.mv32, ()) }
                          fun p_5 =>
                          Expr.jnz (Arg.var p_5.fst)
                            (Expr.jump Js.fst (Arg.var L.mv32, ()))
                            (Expr.jump Js.fst (Arg.var p_3.fst, ())))
                    Blocks.nil)
                fun Js_1 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                    args := (Arg.var p_3.fst, Arg.var nv, ()) }
                  fun p_4 =>
                  Expr.jnz (Arg.var p_4.fst)
                    (Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                        args := (Arg.var p_3.fst, Arg.var L.mv32, ()) }
                      fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.let_
                          { sig := [i32, i32], code := OpCode.shl i32,
                            args := (Arg.var p_3.fst, Arg.imm 1, ()) }
                          fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                        (Expr.jump Js_1.fst ()))
                    (Expr.jump Js_1.fst ()))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 256, ())) m := by
  have hmv_cap_toNat : L.mv32.toNat = L.maxV := kittenLayout_mv32_toNat hL
  have hL_max : 512 ≤ L.maxV ∧ L.maxV ≤ 8192 := ⟨hL.1, hL.2.1⟩
  refine wp_while_state (ts := [i32]) (α := BitVec 32) (fun mv => (mv, ()))
    (fun mv => 2 * L.maxV - mv.toNat)
    (fun mv m' => 256 ≤ mv.toNat ∧ mv.toNat < 2 * L.maxV ∧ mv.toNat % 2 = 0 ∧ m = m') ?_ ?_
  · intro Jw hJw
    exact wp_jump_state (proj := fun mv : BitVec 32 => (mv, ())) 256#32 rfl
      (hJw 256#32 m ⟨by decide, by simp; omega, by decide, rfl⟩)
  · rintro Jw mv0 m0 ⟨hlo0, hhi0, hev0, rfl⟩ ih_mv
    rw [Blocks.get_here]
    refine wp_join0 (fun m' => nv.toNat ≤ mv0.toNat ∧ m = m') ?_ ?_
    · rintro _ m1 ⟨hge_nv0, rfl⟩
      rw [Blocks.get_here]
      refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
        (fun mv m' => 256 ≤ mv.toNat ∧ mv.toNat ≤ L.maxV ∧ mv.toNat % 2 = 0 ∧
          nv.toNat ≤ mv.toNat ∧ m = m') ?_ ?_
      · rintro _ mv m2 ⟨hmv_lo, hmv_hi, hmv_ev, hnv_mv, rfl⟩
        rw [Blocks.get_here]
        let E : KittenSub := ⟨L, mv.toNat⟩
        have hE : E.Valid := ⟨hL, hmv_lo, hmv_hi, hmv_ev⟩
        have hE_mv32 : mv = E.mv32 := BitVec.eq_of_toNat_eq (by rw [kittenSub_mv32_toNat hE])
        rw [hE_mv32]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
              (fun mc m' => mc = E.mc32 ∧ m = m') ?_ ?_
            · rintro _ _ m3 ⟨rfl, rfl⟩
              rw [Blocks.get_here]
              exact hcont E rfl hE hnv_mv
            · intro Jmc hJmc
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨k2i_mc_clamp_gt hE (by assumption), rfl⟩
                · ftactic => exact ⟨k2i_mc_clamp_le hE (by assumption), rfl⟩
      · intro Jmv hJmv
        sym =>
          fsteps_nogrp
          · ftactic =>
              change 256 ≤ L.mv32.toNat ∧ L.mv32.toNat ≤ L.maxV ∧
                L.mv32.toNat % 2 = 0 ∧ nv.toNat ≤ L.mv32.toNat ∧ m = m
              rw [hmv_cap_toNat]
              exact ⟨by omega, Nat.le_refl _, hL.2.2.2.2.1, hnv_le, rfl⟩
          · ftactic =>
              have hle_cap : ¬ L.mv32.toNat < mv0.toNat := by assumption
              exact ⟨hlo0, by rw [hmv_cap_toNat] at hle_cap; omega, hev0, hge_nv0, rfl⟩
    · intro Js hJs
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt_cap : mv0.toNat < L.mv32.toNat := by assumption
            rw [hmv_cap_toNat] at hlt_cap
            have hshl := k2i_shl1_bv32 mv0 (by omega)
            change 2 * L.maxV - (mv0 <<< (1#32 : BitVec 32)).toNat < 2 * L.maxV - mv0.toNat
            omega
        · ftactic =>
            have hlt_cap : mv0.toNat < L.mv32.toNat := by assumption
            rw [hmv_cap_toNat] at hlt_cap
            have hshl := k2i_shl1_bv32 mv0 (by omega)
            change 256 ≤ (mv0 <<< (1#32 : BitVec 32)).toNat ∧
              (mv0 <<< (1#32 : BitVec 32)).toNat < 2 * L.maxV ∧
              (mv0 <<< (1#32 : BitVec 32)).toNat % 2 = 0 ∧ m = m
            exact ⟨by omega, by omega, by omega, rfl⟩
        · ftactic => exact ⟨by rw [hmv_cap_toNat] at *; omega, rfl⟩

private def k2iHwmUpdateExpr (guPtr : BitVec 64) (nv mv prev_mv hw : BitVec 32) :
    Expr Val Cont [] :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 5, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var guPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
  (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.ret ()) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
        args := (Arg.var nv, Arg.var mv, ()) }
      fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 33, ()) }
          fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var guPtr, Arg.var p.fst, ()) }
              fun p => Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst) (Expr.jump Js.fst ()))
        (Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil) fun Js =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
              args := (Arg.var prev_mv, Arg.var mv, ()) }
            fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 33, ()) }
                fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) }
                  fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var guPtr, Arg.var p.fst, ()) }
                    fun p =>
                    Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
                      (Expr.jump Js.fst ()))
              (Expr.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil) fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                    args := (Arg.var hw, Arg.var nv, ()) }
                  fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.let_
                      { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 33, ()) }
                      fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var guPtr, Arg.var p.fst, ()) }
                          fun p =>
                          Expr.store (t := i32) (Arg.var nv) (Arg.var p.fst)
                            (Expr.jump Js.fst ()))
                    (Expr.jump Js.fst ()))))

private theorem k2i_hwm_update_phase {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {guPtr : BitVec 64} {gu : List (BitVec 32)} {nv mv prev_mv hw : BitVec 32}
    {Rest : Mem 64 → Prop}
    (hgu_len : gu.length = 64) (hhw : gu[33]'(by omega) = hw)
    (hm : (array (t := i32) guPtr gu ⋆ Rest) m)
    (hgo : ∀ (gu' : List (BitVec 32)) (mF : Mem 64),
      gu'.length = 64 → (∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?) →
      gu'[5]? = some 0#32 →
      gu'[33]? = some (if nv = mv then 0#32 else if prev_mv ≠ mv then 0xFFFFFFFF#32
        else if hw.ult nv then nv else hw) →
      (array (t := i32) guPtr gu' ⋆ Rest) mF → Q () mF) :
    wp Γ Q X (k2iHwmUpdateExpr guPtr nv mv prev_mv hw) m := by
  dsimp only [k2iHwmUpdateExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ p5 p5_h _ hm5; rw [p5_h] at hm5
      let gu1 := gu.set 5 0#32
      have hgu1_len : gu1.length = 64 := by simp [gu1, hgu_len]
      have hgu1_5 : gu1[5]? = some 0#32 := List.getElem?_set_self (by omega)
      have hgu1_33 : gu1[33]? = some hw := by
        rw [List.getElem?_set_ne (by decide), List.getElem?_eq_getElem (by omega), hhw]
      have hgu1_set : ∀ x : BitVec 32, (gu1.set 33 x)[33]? = some x :=
        fun x => List.getElem?_set_self (by omega)
      have hgu1_set5 : ∀ x : BitVec 32, (gu1.set 33 x)[5]? = some 0#32 := fun x => by
        rw [List.getElem?_set_ne (by decide)]; exact hgu1_5
      have hgu1_oth : ∀ x : BitVec 32, ∀ i < 64, i ≠ 5 → i ≠ 33 → (gu1.set 33 x)[i]? = gu[i]? :=
        fun x i _ h5 h33 => by
          rw [List.getElem?_set_ne (Ne.symm h33), List.getElem?_set_ne (Ne.symm h5)]
      refine wp_unroll_group fun _ _ => ?_
      sym =>
        fsteps_nogrp
        · ftactic =>
            have h1 : nv = mv := by assumption
            rename_i _ pa pa_h _ hmF; rw [pa_h] at hmF
            exact hgo (gu1.set 33 0#32) _ (by simp [hgu1_len]) (hgu1_oth 0#32)
              (hgu1_set5 0#32) (by rw [hgu1_set]; simp [h1]) hmF
        · ftactic =>
            have h1 : nv ≠ mv := by assumption
            refine wp_unroll_group fun _ _ => ?_
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have h2 : prev_mv ≠ mv := by assumption
                  rename_i _ pa pa_h _ hmF; rw [pa_h] at hmF
                  exact hgo (gu1.set 33 0xFFFFFFFF#32) _ (by simp [hgu1_len])
                    (hgu1_oth 0xFFFFFFFF#32) (hgu1_set5 0xFFFFFFFF#32)
                    (by rw [hgu1_set]; simp [h1, h2]) hmF
              · ftactic =>
                  have h2 : prev_mv = mv := by assumption
                  refine wp_unroll_group fun _ _ => ?_
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have h3 : hw.ult nv = true := decide_eq_true (by assumption)
                        rename_i _ pa pa_h _ hmF; rw [pa_h] at hmF
                        exact hgo (gu1.set 33 nv) _ (by simp [hgu1_len]) (hgu1_oth nv)
                          (hgu1_set5 nv) (by rw [hgu1_set]; simp [h1, h2, h3]) hmF
                    · ftactic =>
                        have h3 : hw.ult nv = false := Bool.eq_false_iff.mpr fun hc =>
                          (by assumption : ¬ hw.toNat < nv.toNat) (decide_eq_true_iff.mp hc)
                        exact hgo gu1 _ hgu1_len
                          (fun _ _ h5 _ => List.getElem?_set_ne (Ne.symm h5)) hgu1_5
                          (by rw [hgu1_33]; simp [h1, h2, h3]) hm5

private theorem k2i_vals_whead_hwm_phase {Γ : Env} {Q : Post []} {X : XPost} {m2 : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {E : KittenSub} {ks0_raw ks0 : KittenState}
    {nv prev_mv hw lim0 : BitVec 32}
    {gu scr lvl' rsn' qprev' qnext' qst' flags' : List (BitVec 32)} {R : Mem 64 → Prop}
    (hE : E.Valid) (hEcap : E.cap = kittenLayoutOfCap h.scratch_cap.toNat)
    (hge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hgu_len : gu.length = 64) (hscr_len : scr.length = h.scratch_cap.toNat)
    (hsh0 : ks0.ShapesOk E) (hprev_raw : ks0_raw.max_v = prev_mv)
    (hprev_eq : prev_mv = E.mv32 → ks0 = ks0_raw)
    (hnv_mv : nv.toNat ≤ E.effV) (hlim_le : lim0.toNat ≤ E.effV)
    (hlim_eq : lim0 = if nv = E.mv32 ∧ prev_mv = E.mv32 ∧ hw.ult E.mv32 then hw else nv)
    (hhwm0 : KittenHwmClean E.cap (gu[33]?.getD 0#32) ks0_raw)
    (hhw : gu[33]'(by omega) = hw)
    (hll : lvl'.length = E.effV) (hrl : rsn'.length = E.effV)
    (hpl : qprev'.length = E.effV) (hnl : qnext'.length = E.effV)
    (hql : qst'.length = E.effV) (hfl : flags'.length = E.effV)
    (hlvl_p : ∀ v < lim0.toNat, lvl'[v]? = some 0#32)
    (hlvl_t : ∀ v, lim0.toNat ≤ v → v < E.effV → lvl'[v]? = ks0.lvlArr[v]?)
    (hrsn_p : ∀ v < lim0.toNat, rsn'[v]? = some 0xFFFFFFFF#32)
    (hrsn_t : ∀ v, lim0.toNat ≤ v → v < E.effV → rsn'[v]? = ks0.rsn[v]?)
    (hfl_p : ∀ v < lim0.toNat, flags'[v]? = some 0#32)
    (hfl_t : ∀ v, lim0.toNat ≤ v → v < E.effV → flags'[v]? = ks0.flags[v]?)
    (hm2 : K2InitMem E (E.cap.kPtr h.scratch_buf) (kittenHdrWords (k2iHdrState E ks0 nv))
      lvl' rsn' qprev' qnext' qst' flags' ks0.vals ks0.whead ks0.wtail
      (kittenInitRest E (E.cap.kPtr h.scratch_buf) ks0 ⋆
        (Eq (h.At hp) ⋆ (array (t := i32) h.glue_used gu ⋆
          (array (t := i32) h.scratch_buf (scr.take E.cap.k6Base) ⋆ R)))) m2)
    (hcont : ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      KittenInitFullPost h nv gu scr gu' scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m') :
    let kPtr := E.cap.kPtr h.scratch_buf
    let nl := lim0 <<< (1#32 : BitVec 32)
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var nl, ()) }
                fun c =>
                Expr.jnz (Arg.var c.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                    fun e =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                          Arg.var e.fst, ()) }
                      fun a =>
                      Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                        fun v =>
                        Expr.store (t := i8) (Arg.var v.fst) (Arg.var a.fst)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var p.fst, Arg.imm 1, ()) }
                            fun n => Expr.jump Js.fst (Arg.var n.fst, ())))
                  (Expr.group (sig := [[i32]])
                    (fun Js =>
                      Blocks.cons
                        (fun p =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                              args := (Arg.var p.fst, Arg.var nl, ()) }
                            fun c =>
                            Expr.jnz (Arg.var c.fst)
                              (Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var p.fst, ()) }
                                fun e =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var e.fst, Arg.imm 4, ()) }
                                  fun o =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)),
                                        Arg.var o.fst, ()) }
                                    fun a =>
                                    Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var a.fst)
                                      (Expr.let_
                                        { sig := [i32, i32], code := OpCode.add i32,
                                          args := (Arg.var p.fst, Arg.imm 1, ()) }
                                        fun n => Expr.jump Js.fst (Arg.var n.fst, ())))
                              (Expr.group (sig := [[i32]])
                                (fun Js =>
                                  Blocks.cons
                                    (fun p =>
                                      Expr.let_
                                        { sig := [i32, i32],
                                          code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                          args := (Arg.var p.fst, Arg.var nl, ()) }
                                        fun c =>
                                        Expr.jnz (Arg.var c.fst)
                                          (Expr.let_
                                            { sig := [i32], code := OpCode.zext 32 64,
                                              args := (Arg.var p.fst, ()) }
                                            fun e2 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.mul i64,
                                                args := (Arg.var e2.fst, Arg.imm 4, ()) }
                                              fun o2 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args :=
                                                    (Arg.var
                                                      (kPtr + BitVec.ofNat 64 (4 * E.oWTail)),
                                                      Arg.var o2.fst, ()) }
                                                fun a2 =>
                                                Expr.store (t := i32) (Arg.imm 4294967295)
                                                  (Arg.var a2.fst)
                                                  (Expr.let_
                                                    { sig := [i32, i32], code := OpCode.add i32,
                                                      args := (Arg.var p.fst, Arg.imm 1, ()) }
                                                    fun n => Expr.jump Js.fst (Arg.var n.fst, ())))
                                          (k2iHwmUpdateExpr h.glue_used nv E.mv32 prev_mv hw))
                                    Blocks.nil)
                                fun Js => Expr.jump Js.fst (Arg.imm 0, ())))
                        Blocks.nil)
                    fun Js => Expr.jump Js.fst (Arg.imm 0, ())))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m2 := by
  intro kPtr nl
  have hev := kittenSub_effV_bounds hE
  have hlim2 : nl.toNat = 2 * lim0.toNat := k2i_shl1_bv32 lim0 (by omega)
  dsimp only [K2InitMem] at hm2
  rw [k2i_pull7] at hm2
  refine k2i_fill_i8_zero_loop (lim := nl)
    (by rw [hlim2, hsh0.vals_len]; omega) (by rw [hlim2]; omega) hm2 ?_
  intro vals' m_v hvl hval_p hval_t hm_v
  rw [hsh0.vals_len] at hvl
  rw [hlim2] at hval_p
  rw [hlim2, hsh0.vals_len] at hval_t
  rw [← k2i_pull7, k2i_pull8] at hm_v
  refine k2i_fill_i32_loop (limArg := Arg.var nl) (valArg := Arg.imm 4294967295#32)
    (by dsimp only [Arg.val]; rw [hlim2, hsh0.whead_len]; omega)
    (by dsimp only [Arg.val]; rw [hlim2]; omega) hm_v ?_
  intro wh' m_wh hwl hwh_p hwh_t hm_wh
  dsimp only [Arg.val] at hwh_p hwh_t
  rw [hsh0.whead_len] at hwl
  rw [hlim2] at hwh_p
  rw [hlim2, hsh0.whead_len] at hwh_t
  rw [← k2i_pull8, k2i_pull9] at hm_wh
  refine k2i_fill_i32_loop (limArg := Arg.var nl) (valArg := Arg.imm 4294967295#32)
    (by dsimp only [Arg.val]; rw [hlim2, hsh0.wtail_len]; omega)
    (by dsimp only [Arg.val]; rw [hlim2]; omega) hm_wh ?_
  intro wt' m_w hwtl hwt_p hwt_t hm_w
  dsimp only [Arg.val] at hwt_p hwt_t
  rw [hsh0.wtail_len] at hwtl
  rw [hlim2] at hwt_p
  rw [hlim2, hsh0.wtail_len] at hwt_t
  rw [← k2i_pull9] at hm_w
  have hgu33_get : gu[33]?.getD 0#32 = hw := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hhw]
  obtain ⟨hm_pack, hgo⟩ := k2i_finish_pack (ks0_raw := ks0_raw) hE hEcap hge hscr_len hsh0
    hprev_raw hprev_eq hnv_mv hlim_eq hhwm0 hgu33_get hll hrl hpl hnl hql hfl hvl hwl hwtl
    hlvl_p hlvl_t hrsn_p hrsn_t hfl_p hfl_t hval_p hval_t hwh_p hwh_t hwt_p hwt_t hm_w hcont
  exact k2i_hwm_update_phase hgu_len hhw hm_pack hgo

private def k2iStoreIdx (kPtr : BitVec 64) (idx : BitVec 32)
    (v : Arg Val i32) (cont : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm idx, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
        fun p => Expr.store (t := i32) v (Arg.var p.fst) cont

private def k2iStoreSub1 (kPtr : BitVec 64) (idx nv : BitVec 32)
    (cont : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm idx, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
        fun a =>
        Expr.let_ { sig := [i32, i32], code := OpCode.sub i32, args := (Arg.var nv, Arg.imm 1, ()) }
          fun v => Expr.store (t := i32) (Arg.var v.fst) (Arg.var a.fst) cont

private theorem k2i_qhdr_branch_phase {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {E : KittenSub} {ks0 : KittenState} {kPtr : BitVec 64} {nv : BitVec 32}
    {Rest : Mem 64 → Prop} {Jsc : Cont []}
    (hm : (array (t := i32) kPtr (k2iHdrMid E nv) ⋆ Rest) m)
    (hJsc : ∀ m1, (array (t := i32) kPtr (kittenHdrWords (k2iHdrState E ks0 nv)) ⋆ Rest) m1 →
      Jsc () m1) :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var nv, Arg.imm 0, ()) }
        fun c =>
        Expr.jnz (Arg.var c.fst)
          (k2iStoreIdx kPtr 7 (Arg.imm 4294967295)
            (k2iStoreIdx kPtr 8 (Arg.imm 4294967295)
              (k2iStoreIdx kPtr 9 (Arg.imm 4294967295) (Expr.jump Jsc ()))))
          (k2iStoreIdx kPtr 7 (Arg.imm 0)
            (k2iStoreSub1 kPtr 8 nv
              (k2iStoreSub1 kPtr 9 nv
                (k2iStoreIdx kPtr 10 (Arg.var nv) (Expr.jump Jsc ())))))) m := by
  dsimp only [k2iStoreIdx, k2iStoreSub1]
  have hmid_len : (k2iHdrMid E nv).length = 32 := rfl
  generalize hmid_eq : k2iHdrMid E nv = mid at hm hmid_len
  generalize hPsc : (array (t := i32) kPtr (kittenHdrWords (k2iHdrState E ks0 nv)) ⋆ Rest) = Psc
    at hJsc
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnv0 : nv = 0#32 := by assumption
        rename_i
          _ q0 q0_h _ _
          _ q1 q1_h _ _
          _ q2 q2_h _ hm_f
        rw [q2_h, q1_h, q0_h, ← hmid_eq, k2i_hdr_mid_nv0 hnv0] at hm_f
        rw [← hPsc]; exact hm_f
    · ftactic =>
        have hnv_nz : nv ≠ 0#32 := by assumption
        rename_i
          _ q0 q0_h _ _
          _ q1 q1_h _ _
          _ q2 q2_h _ _
          _ q3 q3_h _ hm_f
        rw [q3_h, q2_h, q1_h, q0_h, ← hmid_eq, k2i_hdr_mid_nvnz hnv_nz] at hm_f
        rw [← hPsc]; exact hm_f

/-- Full-strength `FullMem`-free `Func.wp` proof for `kitten_init`. -/
public theorem kitten_init_full_wp (Γ : Env) (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ (hp : BitVec 64) (nv : BitVec 32) (h : FullHdr) (gu scr : List (BitVec 32))
      (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost),
      gu.length = 64 → scr.length = h.scratch_cap.toNat → h.scratch_cap.toNat < dimacsBound →
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m →
      (h.scratch_cap.toNat < kittenMinScr ∨ kittenMaxVars h.scratch_cap.toNat < nv.toNat →
        Q () m) →
      (kittenMinScr ≤ h.scratch_cap.toNat → nv.toNat ≤ kittenMaxVars h.scratch_cap.toNat →
        KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu[33]?.getD 0#32)
          (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
        ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
          KittenInitFullPost h nv gu scr gu' scr' →
          (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
            array (t := i32) h.scratch_buf scr' ⋆ R) m' →
          Q () m') →
      Func.wp Γ kitten_init_body (hp, nv, ()) m Q X := by
  intro hp nv h gu scr R m Q X hgu_len hscr_len hscr_lt hm hbad hok
  unfold Func.wp kitten_init_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV; dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            left; exact Nat.lt_of_not_ge fun hmin => by
              have := k2i_maxV_pos hmin; have := k2i_maxV_le h.scratch_cap.toNat
              have hz : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = 0#32 :=
                by assumption
              bv_omega
        · ftactic => right; have := k2i_maxV_le h.scratch_cap.toNat; bv_omega
        · ftactic =>
            have hmv_nz :
                (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
              assumption
            have hm_pos : kittenMaxVars h.scratch_cap.toNat ≠ 0 := fun h0 =>
              hmv_nz (BitVec.eq_of_toNat_eq (by simp [h0]))
            have hge := k2i_minScr_of_maxV_pos hm_pos
            have hm_le := k2i_maxV_le h.scratch_cap.toNat
            have hnv_le : nv.toNat ≤ kittenMaxVars h.scratch_cap.toNat := by bv_omega
            obtain ⟨hhwm0, hcont⟩ := hok hge hnv_le
            let L := kittenLayoutOfCap h.scratch_cap.toNat
            have hL : L.Valid := kittenLayoutOfCap_valid hge hscr_lt
            have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hge
            rw [kittenHdr_mv32_eq hge]
            refine k2i_mv_mc_phase hL hnv_le fun E hEcap hE hnv_mv => ?_
            dsimp only
            have hEcapL : E.cap = L := hEcap
            have hmv_toNat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
            have hscr_lenL : scr.length = E.cap.scrLen := by rw [hEcapL, hL_scr]; exact hscr_len
            let ks0_raw := kittenStateOfScratch L scr
            let ks0 := KittenState.ofSlabAt E (scr.drop L.k6Base)
            have hsh0 : ks0.ShapesOk E := kittenShapesOk_ofSlabAt_eq hE (by
              rw [List.length_drop, hscr_lenL, hEcapL]
              unfold KittenLayout.scrLen KittenLayout.slabLen; omega)
            have hkh0 : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
            have hprev_eq : ks0.max_v = E.mv32 → ks0 = ks0_raw := fun hpm => by
              dsimp only [ks0, ks0_raw, kittenStateOfScratch, KittenState.ofSlab, kittenSubOfSlab]
              have h21 : ((scr.drop L.k6Base)[21]?.getD 0#32).toNat = E.effV := by
                change ks0.max_v.toNat = E.effV; rw [hpm, hmv_toNat]
              rw [h21, ← hEcapL, kittenSubOf_eq hE]
            let prev_mv := ks0.max_v; let hw := gu[33]'(by omega)
            let lim0 := if nv = E.mv32 ∧ prev_mv = E.mv32 ∧ hw.ult E.mv32 then hw else nv
            let kPtr := L.kPtr h.scratch_buf
            let R_tail : Mem 64 → Prop :=
              kittenInitRest E kPtr ks0 ⋆
                (Eq (h.At hp) ⋆ (array (t := i32) h.glue_used gu ⋆
                  (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)))
            have hmSplit : K2InitMem E kPtr (kittenHdrWords ks0) ks0.lvlArr ks0.rsn ks0.qprev
                ks0.qnext ks0.qstampArr ks0.flags ks0.vals ks0.whead ks0.wtail R_tail m := by
              have hs := array_scratch_eq_kittenAt (E := E) (p := h.scratch_buf) hE hscr_lenL
              rw [hEcapL] at hs
              rw [hs, k2i_sep_scr_to_front, kittenMem_eq_init] at hm
              simpa only [K2InitMem, R_tail, sep_assoc] using hm
            clear hm
            dsimp only [K2InitMem, R_tail] at hmSplit
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [k1_flip_kPtr_eq_c0 L hL h.scratch_buf]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                      (fun lim m' => lim = lim0 ∧ m' = m) ?_ ?_
                    · rintro _ _ m' ⟨rfl, rfl⟩
                      rw [Blocks.get_here]; dsimp only
                      refine k2i_fill_i32_loop (limArg := Arg.imm 32) (valArg := Arg.imm 0)
                        (by rw [hkh0]; decide) (by decide) hmSplit ?_
                      intro hdr0 m_hdr hhdr0_len hhdr0_zero _ hm_hdr
                      rw [k2i_zero_hdr_eq (hhdr0_len.trans hkh0) hhdr0_zero] at hm_hdr
                      let ksHdr := k2iHdrState E ks0 nv
                      have hmax_orig := k2i_max_orig_eq hE
                      have hacap_eq := k2i_acap_eq hE (by rw [hEcap]; exact hL_scr)
                      let RestHdr : Mem 64 → Prop :=
                        array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks0.lvlArr ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks0.rsn ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks0.qprev ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks0.qnext ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks0.qstampArr ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks0.flags ⋆
                        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks0.vals ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks0.whead ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks0.wtail ⋆
                        (kittenInitRest E kPtr ks0 ⋆
                          (array (t := i32) h.glue_used gu ⋆
                            (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)))))))))))
                      rw [k2i_hdr_hp_sep] at hm_hdr
                      have hm_hdr0 : (array (t := i32) kPtr (List.replicate 32 0#32) ⋆
                          (Eq (h.toBytes.At hp) ⋆ RestHdr)) m_hdr := hm_hdr
                      clear hm_hdr hmSplit
                      generalize hR0 : RestHdr = R0 at hm_hdr0
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i
                            _ p0 p0_h _ _
                            _ p1 p1_h _ _
                            _ p2 p2_h _ _
                            _ p3 p3_h _ _
                            _ p4 p4_h _ _
                            _ p5 p5_h _ _
                            _ p6 p6_h _ _
                            m_mid p7 p7_h _ hm_mid
                          rw [p7_h, p6_h, p5_h, p4_h, p3_h, p2_h, p1_h, p0_h] at hm_mid
                          have hm_mid' : (array (t := i32) kPtr (k2iHdrMid E nv) ⋆
                              (Eq (h.toBytes.At hp) ⋆ R0)) m_mid := by
                            have hme := k2i_hdr_mid_eq (nv := nv) hmax_orig hacap_eq
                            rw [hEcap] at hme
                            rw [← hme]; exact hm_mid
                          clear hm_mid hm_hdr0
                          refine wp_join0 (fun m1 =>
                            (array (t := i32) kPtr (kittenHdrWords ksHdr) ⋆
                              (Eq (h.toBytes.At hp) ⋆ R0)) m1) ?_ ?_
                          · intro Jsc m1 hm1
                            rw [Blocks.get_here]
                            subst hR0
                            dsimp only [RestHdr] at hm1
                            rw [← k2i_hdr_hp_sep] at hm1
                            have hm1 : K2InitMem E kPtr (kittenHdrWords ksHdr) ks0.lvlArr ks0.rsn
                                ks0.qprev ks0.qnext ks0.qstampArr ks0.flags ks0.vals ks0.whead
                                ks0.wtail R_tail m1 := hm1
                            have hlim_le : lim0.toNat ≤ E.effV := by
                              dsimp only [lim0]; split
                              · rename_i hc; rw [← hmv_toNat]
                                exact Nat.le_of_lt (decide_eq_true_iff.mp hc.2.2)
                              · exact hnv_mv
                            have hev := kittenSub_effV_bounds hE
                            have hptr_lv : kPtr + BitVec.ofNat 64 32 * 4 =
                                kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl
                            generalize hM1 : K2InitMem E kPtr (kittenHdrWords ksHdr) ks0.lvlArr
                              ks0.rsn ks0.qprev ks0.qnext ks0.qstampArr ks0.flags ks0.vals
                              ks0.whead ks0.wtail R_tail = M1 at hm1
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                subst hM1
                                rw [hptr_lv, k1_ptr_rsn kPtr hE, k1_ptr_qprev kPtr hE,
                                  k1_ptr_qnext kPtr hE, k1_ptr_qstamp kPtr hE,
                                  k1_ptr_flags kPtr hE]
                                dsimp only
                                refine wp_join_group (fun _ m2 =>
                                  K2InitVarsPost E kPtr ks0 ksHdr lim0 R_tail m2) ?_ ?_
                                · rintro _ _ m2 ⟨lvl', rsn', qprev', qnext', qst', flags',
                                    hll, hrl, hpl, hnl, hql, hfl, hlvl_p, hlvl_t, hrsn_p, hrsn_t,
                                    hfl_p, hfl_t, hm2⟩
                                  rw [Blocks.get_here]
                                  generalize hM2 : K2InitMem E kPtr (kittenHdrWords ksHdr) lvl'
                                    rsn' qprev' qnext' qst' flags' ks0.vals ks0.whead ks0.wtail
                                    R_tail = M2 at hm2
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      subst hM2
                                      rw [k1_ptr_vals kPtr hE, k1_ptr_whead kPtr hE,
                                        k2i_ptr_wtail_of_whead kPtr hE]
                                      dsimp only
                                      have hm2' : K2InitMem E (E.cap.kPtr h.scratch_buf)
                                          (kittenHdrWords (k2iHdrState E ks0 nv)) lvl' rsn' qprev'
                                          qnext' qst' flags' ks0.vals ks0.whead ks0.wtail
                                          (kittenInitRest E (E.cap.kPtr h.scratch_buf) ks0 ⋆
                                            (Eq (h.At hp) ⋆ (array (t := i32) h.glue_used gu ⋆
                                              (array (t := i32) h.scratch_buf
                                                (scr.take E.cap.k6Base) ⋆ R)))) m2 := by
                                        rwa [hEcap]
                                      have hres := k2i_vals_whead_hwm_phase (Γ := Γ) (X := X)
                                        (ks0_raw := ks0_raw) hE hEcap hge hgu_len hscr_len hsh0
                                        rfl hprev_eq hnv_mv hlim_le rfl (by rwa [hEcap]) rfl
                                        hll hrl hpl hnl hql hfl hlvl_p hlvl_t hrsn_p hrsn_t
                                        hfl_p hfl_t hm2' hcont
                                      dsimp only [k2iHwmUpdateExpr] at hres
                                      rw [hEcap] at hres
                                      exact hres
                                · intro Jv hJv
                                  generalize hM1' : K2InitMem E kPtr (kittenHdrWords ksHdr)
                                    ks0.lvlArr ks0.rsn ks0.qprev ks0.qnext ks0.qstampArr
                                    ks0.flags ks0.vals ks0.whead ks0.wtail R_tail = M1' at hm1
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        subst hM1'
                                        have hpos_lim : 0 < lim0.toNat := by
                                          have hc : (0#32 : BitVec 32).toNat < lim0.toNat := by
                                            assumption
                                          simpa using hc
                                        rw [k2i_pull1] at hm1
                                        refine k2i_fill_i32_loop (limArg := Arg.var lim0)
                                          (valArg := Arg.imm 0)
                                          (by dsimp only [Arg.val]; rw [hsh0.lvlArr_len]; omega)
                                          (by dsimp only [Arg.val]; omega) hm1 ?_
                                        intro lvl' m_l hll hlvl_p hlvl_t hm_l
                                        dsimp only [Arg.val] at hlvl_p hlvl_t
                                        rw [hsh0.lvlArr_len] at hll hlvl_t
                                        rw [← k2i_pull1, k2i_pull2] at hm_l
                                        refine k2i_fill_i32_loop (limArg := Arg.var lim0)
                                          (valArg := Arg.imm 0xFFFFFFFF#32)
                                          (by dsimp only [Arg.val]; rw [hsh0.rsn_len]; omega)
                                          (by dsimp only [Arg.val]; omega) hm_l ?_
                                        intro rsn' m_r hrl hrsn_p hrsn_t hm_r
                                        dsimp only [Arg.val] at hrsn_p hrsn_t
                                        rw [hsh0.rsn_len] at hrl hrsn_t
                                        rw [← k2i_pull2, k2i_pull6] at hm_r
                                        refine k2i_fill_i32_loop (limArg := Arg.var lim0)
                                          (valArg := Arg.imm 0)
                                          (by dsimp only [Arg.val]; rw [hsh0.flags_len]; omega)
                                          (by dsimp only [Arg.val]; omega) hm_r ?_
                                        intro flags' m_f hfl hfl_p hfl_t hm_f
                                        dsimp only [Arg.val] at hfl_p hfl_t
                                        rw [hsh0.flags_len] at hfl hfl_t
                                        rw [← k2i_pull6, k2i_pull5] at hm_f
                                        refine k2i_ramp_i32_loop (i0 := 0#32) (lim := lim0)
                                          (op := OpCode.add i32) (rhs := 1#32) (Or.inl rfl)
                                          (by simp) (by rw [hsh0.qstampArr_len]; omega)
                                          (by omega) hm_f ?_
                                        intro qst' m_q hql hm_q
                                        rw [hsh0.qstampArr_len] at hql
                                        rw [← k2i_pull5, k2i_pull3] at hm_q
                                        have hqp0_len : 0 < ks0.qprev.length := by
                                          rw [hsh0.qprev_len]; omega
                                        refine k2i_with_rest hm_q fun RestQP hm_qs hbackQP => ?_
                                        clear hm_q
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i _ pa pa_h _ hm_p1; rw [pa_h] at hm_p1
                                            have hm_p1 := hbackQP _ _ hm_p1
                                            clear hm_qs hbackQP
                                            refine k2i_ramp_i32_loop (i0 := 1#32) (lim := lim0)
                                              (op := OpCode.sub i32) (rhs := 1#32) (Or.inr rfl)
                                              (by simp; omega) (by simp [hsh0.qprev_len]; omega)
                                              (by omega) hm_p1 ?_
                                            intro qprev' m_p hpl hm_p
                                            simp only [List.length_set, hsh0.qprev_len] at hpl
                                            rw [← k2i_pull3, k2i_pull4] at hm_p
                                            refine k2i_ramp_i32_loop (i0 := 0#32) (lim := lim0)
                                              (op := OpCode.add i32) (rhs := 1#32) (Or.inl rfl)
                                              (by simp) (by rw [hsh0.qnext_len]; omega)
                                              (by omega) hm_p ?_
                                            intro qnext' m_n hnl hm_n
                                            rw [hsh0.qnext_len] at hnl
                                            refine k2i_with_rest hm_n fun RestQN hm_ns hbackQN => ?_
                                            clear hm_n hm_p hm_p1 hm_f hm_r hm_l
                                            refine wp_unroll_group fun _ _ => ?_
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hnv1_lt :
                                                      (nv - 1#32).toNat < qnext'.length := by
                                                    have hc : (nv - 1#32).toNat < lim0.toNat := by
                                                      assumption
                                                    omega
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      rename_i _ pa pa_h _ hm_n1
                                                      rw [pa_h] at hm_n1
                                                      have hm_n1 := hbackQN _ _ hm_n1
                                                      rw [← k2i_pull4] at hm_n1
                                                      exact ⟨lvl', rsn', qprev',
                                                        qnext'.set (nv - 1#32).toNat 0xFFFFFFFF#32,
                                                        qst', flags', hll, hrl, hpl, by simp [hnl],
                                                        hql, hfl, hlvl_p, hlvl_t, hrsn_p, hrsn_t,
                                                        hfl_p, hfl_t, hm_n1⟩
                                              all_goals ftactic =>
                                                have hm_n := hbackQN _ _ hm_ns
                                                rw [← k2i_pull4] at hm_n
                                                exact ⟨lvl', rsn', qprev', qnext', qst', flags',
                                                  hll, hrl, hpl, hnl, hql, hfl, hlvl_p, hlvl_t,
                                                  hrsn_p, hrsn_t, hfl_p, hfl_t, hm_n⟩
                                    · ftactic =>
                                        subst hM1'
                                        have hlim0 : lim0 = 0#32 := BitVec.eq_of_toNat_eq (by
                                          have hc : ¬ (0#32 : BitVec 32).toNat < lim0.toNat := by
                                            assumption
                                          simp at hc; exact hc)
                                        exact ⟨ks0.lvlArr, ks0.rsn, ks0.qprev, ks0.qnext,
                                          ks0.qstampArr, ks0.flags, hsh0.lvlArr_len, hsh0.rsn_len,
                                          hsh0.qprev_len, hsh0.qnext_len, hsh0.qstampArr_len,
                                          hsh0.flags_len,
                                          fun _ hv => by rw [hlim0] at hv; simp at hv,
                                          fun _ _ _ => rfl,
                                          fun _ hv => by rw [hlim0] at hv; simp at hv,
                                          fun _ _ _ => rfl,
                                          fun _ hv => by rw [hlim0] at hv; simp at hv,
                                          fun _ _ _ => rfl, hm1⟩
                          · intro Jsc hJsc
                            exact k2i_qhdr_branch_phase hm_mid' (fun m1 hm1 => hJsc m1 hm1)
                    · intro Jlim hJlim; clear hmSplit
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h1 : nv = E.mv32 := by assumption
                            have h2 : prev_mv = E.mv32 := by assumption
                            have h3 : hw.ult E.mv32 = true := decide_eq_true (by assumption)
                            exact ⟨by dsimp only [lim0]; simp [h1, h2, h3]; rfl, rfl⟩
                        · ftactic =>
                            have h1 : nv = E.mv32 := by assumption
                            have h2 : prev_mv = E.mv32 := by assumption
                            have h3 : hw.ult E.mv32 = false := Bool.eq_false_iff.mpr fun hc =>
                              (by assumption : ¬ hw.toNat < E.mv32.toNat)
                                (decide_eq_true_iff.mp hc)
                            exact ⟨by dsimp only [lim0]; simp [h1, h2, h3], rfl⟩
                        · ftactic =>
                            have h2 : prev_mv ≠ E.mv32 := by assumption
                            exact ⟨by dsimp only [lim0]; simp [h2], rfl⟩
                        · ftactic =>
                            have h1 : nv ≠ E.mv32 := by assumption
                            exact ⟨by dsimp only [lim0]; simp [h1], rfl⟩

/-- Public `Spec.Kitten.kittenInitSpec` `Func.wp` proof derived from `kitten_init_full_wp`. -/
public theorem kitten_init_wp (Γ : Env) (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, kittenInitSpec args m Q X → Func.wp Γ kitten_init_body args m Q X := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨h, avail, maxV, gu, scr, R, hhdr, hnv_le, hgu_len, hscr_len, hhwm0,
    hm, hQ⟩
  let R' : Mem 64 → Prop :=
    region (hp + 1152#64) (h.glue_used.toNat - (hp.toNat + 1152)) ⋆
    region (h.glue_used + 256#64) (h.scratch_buf.toNat - (h.glue_used.toNat + 256)) ⋆
    region (h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
      ((hp.toNat + avail) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)) ⋆ R
  have hm' :
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ array (t := i32) h.scratch_buf scr ⋆ R')
        m := by
    unfold kittenWorkMem at hm
    rwa [k2i_sep_work_in] at hm
  refine kitten_init_full_wp Γ hMaxV hp nv h gu scr R' m Q X hgu_len hscr_len hhdr.scratch_cap_lt
    hm' ?_ ?_
  · intro hbad
    exfalso; rcases hbad with h1 | h2
    · exact Nat.not_lt_of_ge hhdr.scr_ge h1
    · rw [← hhdr.maxV_eq] at h2; omega
  · intro _ _
    refine ⟨hhwm0, fun gu' scr' m' hpost hm1 => ?_⟩
    have hlive : ∀ P : (Nat → Bool) → Prop,
        KittenLive P h hp avail maxV nv.toNat gu' scr' := fun P =>
      { hdrOk := hhdr
        nv_le := hnv_le
        gu_len := hpost.gu_len
        scr_len := hpost.scr_len
        inv := hpost.inv P
        trailSynced := hpost.sync
        lvl_zero := hpost.lvl_eq
        nv_eq := by rw [hpost.nv_eq]; exact BitVec.eq_of_toNat_eq (by simp)
        nassump_zero := hpost.nassump_eq
        hwmClean := hpost.hwmClean }
    exact hQ gu' scr' m' hlive (by unfold kittenWorkMem; rwa [k2i_sep_work_in])

/-- Public `Spec.Kitten.kittenInitFullSpec` `Func.wp` proof derived from `kitten_init_full_wp`. -/
public theorem kitten_init_full_wp_spec (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, kittenInitFullSpec args m Q X → Func.wp Γ kitten_init_body args m Q X := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨h, gu, scr, R, hgu, hscr, hlt, hge, hnv, hhwm, hm, hQ⟩
  refine kitten_init_full_wp Γ hMaxV hp nv h gu scr R m Q X hgu hscr hlt hm
    (fun hbad => False.elim <| by rcases hbad with h1 | h2 <;> omega)
    (fun _ _ => ⟨hhwm, hQ⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Kitten

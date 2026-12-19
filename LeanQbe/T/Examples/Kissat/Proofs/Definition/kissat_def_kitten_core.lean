/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa2CorePhases
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Examples.Kissat.Proofs.Definition.RegBounds
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_core`
(`Proofs.Definition.kissat_def_kitten_core`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 0. Pure `Nat`, `BitVec` & Separation Micro-Kit -/

private theorem kc_dtrue {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem kc_ld_hdr_scr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hk : wp Γ Q X (k h.scratch_buf) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 920#64, ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes 920 8 (hbl.symm ▸ (by decide)) (hbl.symm ▸ (by decide))
    rw [FullHdr.slice_scratch_buf h] at hsp
    have hm1 : (bytes hp h.toBytes ⋆ (array (t := i32) h.scratch_buf scr ⋆ R)) m :=
      sep_assoc (Eq (h.At hp)) _ R ▸ hm
    rw [hsp, sep_assoc] at hm1
    exact wp_load_cell64 hm1 hk

private theorem kc_hdr_eq {scr0 scr : List (BitVec 32)} {mv nc acap i : Nat}
    (hfit : 4224 + 47 * mv + acap ≤ scr0.length) (hik : FidCoreInv scr0 mv nc scr)
    (hi : decide (i < 4224) = true) : scr[i]? = scr0[i]? :=
  hik.2.2.1 i (k_hdr_lt hfit hi) (Or.inl (k_hdr_lt_kbase (kc_dtrue hi)))

private theorem kc_mv_eq {scr0 scr : List (BitVec 32)} {mv nc acap : Nat}
    (hmv : (scr0[fkhMaxV]?.getD 0#32).toNat = mv) (hfit : 4224 + 47 * mv + acap ≤ scr0.length)
    (hik : FidCoreInv scr0 mv nc scr) : (scr[fkhMaxV]?.getD 0#32).toNat = mv := by
  rw [kc_hdr_eq hfit hik rfl, hmv]

private theorem kc_core_set_flags {scr0 scr : List (BitVec 32)} {mv nc acap u c : Nat}
    {val : BitVec 32} (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hfit : 4224 + 47 * mv + acap ≤ scr0.length) (hik : FidCoreInv scr0 mv nc scr) (hu : u < mv) :
    dk6IsCore (scr.set (4224 + 6 * mv + u) val) c ↔ dk6IsCore scr c := by
  have hmv := kc_mv_eq hmv_n hfit hik
  have hmv' : ((scr.set (4224 + 6 * mv + u) val)[fkhMaxV]?.getD 0#32).toNat = mv := by
    rw [List.getElem?_set_ne (k_hdr_ne_add rfl), hmv]
  dsimp only [dk6IsCore, dk6Meta]
  rw [hmv', hmv, List.getElem?_set_ne (k_reg_ne_lo 6 1 33 (k_mul1 hu) rfl)]

private theorem kc_ar_add_lt {mv off k sz acap len : Nat}
    (hk : k < sz) (hbnd : off + sz ≤ acap) (hfit : 4224 + 47 * mv + acap ≤ len) :
    4224 + 47 * mv + off + k < len :=
  k_ar2_lt_len (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hbnd) hfit

private theorem kc_shl2_eq {mv : BitVec 32} (hmv : mv.toNat ≤ 8192) :
    (mv <<< (2 : Nat)).toNat = 4 * mv.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hmv) (by decide))]

private theorem kc_sub_step {k n : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)

private theorem kc_meta_clear_clean {scr0 scr : List (BitVec 32)} {mv nc acap i : Nat}
    {val : BitVec 32} (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv_le : (scr0[fkhNv]?.getD 0#32).toNat ≤ mv) (hfit : 4224 + 47 * mv + acap ≤ scr0.length)
    (hik : FidCoreInv scr0 mv nc scr) (hcl : DefK6FlagsClean scr) :
    DefK6FlagsClean (scr.set (4224 + 33 * mv + i) val) := by
  have hmv_l : (scr[fkhMaxV]?.getD 0#32).toNat = mv := kc_mv_eq hmv_n hfit hik
  have hnv_l : (scr[fkhNv]?.getD 0#32).toNat ≤ mv := by rw [kc_hdr_eq hfit hik rfl]; exact hnv_le
  exact dk6_flagsClean_congr (List.getElem?_set_ne (k_hdr_ne_add rfl))
    (List.getElem?_set_ne (k_hdr_ne_add rfl))
    (fun v hv => by
      have hne : 4224 + 33 * mv + i ≠ 4224 + 6 * (scr[fkhMaxV]?.getD 0#32).toNat + v := by
        rw [hmv_l]
        exact k_reg_ne_hi 6 1 33 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_l)) rfl
      rw [List.getElem?_set_ne hne])
    hcl

private theorem kc_meta_or_core {scr0 scr : List (BitVec 32)} {mv nc acap inc : Nat}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hfit : 4224 + 47 * mv + acap ≤ scr0.length) (hik : FidCoreInv scr0 mv nc scr)
    (hlt : 4224 + 33 * mv + inc < scr.length) :
    dk6IsCore (scr.set (4224 + 33 * mv + inc)
      (scr[4224 + 33 * mv + inc]'hlt ||| 2147483648#32)) inc := by
  have hmv_a := kc_mv_eq hmv_n hfit hik
  have hmv_s : ((scr.set (4224 + 33 * mv + inc)
      (scr[4224 + 33 * mv + inc]'hlt ||| 2147483648#32))[fkhMaxV]?.getD 0#32).toNat = mv := by
    rw [List.getElem?_set_ne (k_hdr_ne_add rfl), hmv_a]
  dsimp only [dk6IsCore, dk6Meta]
  rw [hmv_s, List.getElem?_set_self hlt, Option.getD_some]
  exact bv32_or_core_ne0 _

private theorem kc_off_sz_lt_u32 {mv off sz acap len : Nat} (hbnd : off + sz ≤ acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) (hlt : len < 2 ^ 30) : off + sz < 2 ^ 32 :=
  n_le_u32 (Nat.le_trans hbnd (Nat.le_trans (Nat.le_add_left _ _) hfit)) hlt

/-! ## 1. Phase 2b Inner Literal-Marking Loop -/

private def CoreIncInv (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr0 scrb : List (BitVec 32)) (mv nc nv off_i k : BitVec 32)
    (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  FidCoreInv scr0 mv.toNat nc.toNat scr ∧
  (∀ c < nc.toNat, dk6IsCore scr c ↔ dk6IsCore scrb c) ∧
  (∀ j < k.toNat,
    let lv := (scr0[4224 + 47 * mv.toNat + off_i.toNat + j]?.getD 0#32).toNat / 2
    lv < nv.toNat → (scr[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m

/-- Inner literal-marking loop for the `inc` clause in Phase 2b. -/
private noncomputable def coreIncMarkExpr (pScr : BitVec 64)
    (mv nv off_i sz_i : BitVec 32) (Jm : Cont []) : Expr Val Cont [] :=
  let o_flags : BitVec 32 := 4224 + 6 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js_5 =>
    Blocks.cons (fun p_76 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_76.fst, Arg.var sz_i, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var off_i, ()) } fun pa =>
         fa2ScrOffPtr pScr pa.fst p_76.fst fun pa2 =>
         Expr.load i32 (Arg.var pa2) fun ld_17 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld_17, Arg.imm 1, ()) } fun p =>
         Expr.group (sig := [[]]) (fun _ =>
           Blocks.cons (fun _ =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p_76.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_5.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var p.fst, Arg.var nv, ()) } fun p_77 =>
         Expr.jnz (Arg.var p_77.fst)
           (fa2ScrOffPtr pScr o_flags p.fst fun p_82 =>
            fa2ScrOffPtr pScr o_flags p.fst fun p_83 =>
            Expr.load i32 (Arg.var p_83) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                        args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
            Expr.store (Arg.var p.fst) (Arg.var p_82) (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (Expr.jump Jm ())) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm 0, ())

private theorem core_inc_mark_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrb : List (BitVec 32)} {mv nc nv acap off_i sz_i : BitVec 32}
    {Jm : Cont []} {mb : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hszi_le : sz_i.toNat ≤ 65535) (hbnd : off_i.toNat + sz_i.toNat ≤ acap.toNat)
    (hikb : FidCoreInv scr0 mv.toNat nc.toNat scrb)
    (hmb : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
    (hJm : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scr' →
      (∀ c < nc.toNat, dk6IsCore scr' c ↔ dk6IsCore scrb c) →
      (∀ k < sz_i.toNat,
        let lv := (scr0[4224 + 47 * mv.toNat + off_i.toNat + k]?.getD 0#32).toNat / 2
        lv < nv.toNat → (scr'[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Jm () m') :
    wp Γ Q X (coreIncMarkExpr h.scratch_buf mv nv off_i sz_i Jm) mb := by
  dsimp only [coreIncMarkExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => sz_i.toNat - st.1.toNat)
    (fun st mj => st.1.toNat ≤ sz_i.toNat ∧
      CoreIncInv h hp R scr0 scrb mv nc nv off_i st.1 st.2 mj)
    (fun _ hLj => head_wp_jump rfl rfl (hLj (0#32, scrb) mb ⟨Nat.zero_le _, hikb,
      fun _ _ => Iff.rfl, fun _ h => absurd h (Nat.not_lt_zero _), hmb⟩)) ?_
  rintro _ ⟨k, scrk⟩ mk ⟨hk_le, hikk, hcore_k, hmk_k, hmk⟩ hLj
  dsimp only at hk_le hikk hcore_k hmk_k hmk hLj
  rw [Blocks.get_here]; dsimp only
  have hlk : scrk.length = scr0.length := hikk.2.1
  refine scr_jnz_ult (fun hk_lt => ?_) (fun hk_ge =>
    head_wp_jump rfl rfl (hJm scrk mk hikk hcore_k
      (fun j hj => hmk_k j (Nat.lt_of_lt_of_le hj hk_ge)) hmk))
  have hk1 : (k + 1#32).toNat = k.toNat + 1 :=
    scr_bv32_add1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt)
      (Nat.lt_of_le_of_lt hszi_le (by decide)))
  have har_lt0 : 4224 + 47 * mv.toNat + off_i.toNat + k.toNat < scr0.length :=
    kc_ar_add_lt hk_lt hbnd hfit
  have har_lt : 4224 + 47 * mv.toNat + off_i.toNat + k.toNat < scrk.length := hlk.symm ▸ har_lt0
  refine scr_add2_load_wp (scr_off_k_add2 47 (n_lt_u32 har_lt0 hlt_cap)) har_lt hmk ?_
  refine head_wp_lshr_imm (va := scrk[4224 + 47 * mv.toNat + off_i.toNat + k.toNat]'har_lt)
    (c := 1) rfl rfl ?_; dsimp only
  generalize hlv_def : scrk[4224 + 47 * mv.toNat + off_i.toNat + k.toNat]'har_lt >>> 1 = lv_bv
  have hlv_eq : lv_bv.toNat =
      (scr0[4224 + 47 * mv.toNat + off_i.toNat + k.toNat]?.getD 0#32).toNat / 2 := by
    rw [← hlv_def, scr_bv32_lshr1_nat]
    have har := hikk.2.2.1 _ har_lt0
      (Or.inr (Or.inr (Nat.le_trans (k_reg_ge_base 37 47 rfl) (Nat.le_add_right _ _))))
    rw [← har, List.getElem?_eq_getElem har_lt, Option.getD_some]
  refine wp_join0 (fun ms => ∃ scrs, CoreIncInv h hp R scr0 scrb mv nc nv off_i (k + 1#32) scrs ms)
    (fun _ ms ⟨scrs, hinv_s⟩ => by
      rw [Blocks.get_here]
      refine head_wp_add rfl rfl ?_
      exact head_wp_jump rfl rfl (hLj (k + 1#32, scrs) ms
        (by dsimp only; rw [hk1]; exact kc_sub_step hk_lt)
        ⟨by dsimp only; rw [hk1]; exact Nat.succ_le_of_lt hk_lt, hinv_s⟩))
    (fun _ hJs => ?_)
  refine scr_jnz_ult (fun hlv_lt => ?_) (fun hlv_ge => head_wp_jump rfl rfl (hJs mk ⟨scrk,
    hikk, hcore_k, fun j hj h1 => by
      rw [hk1] at hj
      by_cases hjk : j < k.toNat
      · exact hmk_k j hjk h1
      · have hjeq : j = k.toNat := n_eq_of_lt_succ hj hjk
        subst hjeq; rw [← hlv_eq] at h1
        exact absurd h1 (Nat.not_lt.mpr hlv_ge), hmk⟩))
  have hlv_mv : lv_bv.toNat < mv.toNat := Nat.lt_of_lt_of_le hlv_lt hnv_le
  have hfl_lt0 : 4224 + 6 * mv.toNat + lv_bv.toNat < scr0.length :=
    k_reg_lt_len 6 1 (k_mul1 hlv_mv) hfit rfl
  have hfl_lt : 4224 + 6 * mv.toNat + lv_bv.toNat < scrk.length := hlk.symm ▸ hfl_lt0
  refine scr_off_or_store_wp (scr_off_k_add_lt 6 hfl_lt0 hlt_cap) hfl_lt hmk fun m' hm' =>
    head_wp_jump rfl rfl (hJs m' ⟨_, fidCoreInv_set_flags hmv_n hikk hlv_mv _,
      fun c hc => (kc_core_set_flags hmv_n hfit hikk hlv_mv).trans (hcore_k c hc), ?_, hm'⟩)
  intro j hj; dsimp only; intro h1
  rw [hk1] at hj
  by_cases hjk : j < k.toNat
  · by_cases hsame :
        (scr0[4224 + 47 * mv.toNat + off_i.toNat + j]?.getD 0#32).toNat / 2 = lv_bv.toNat
    · rw [hsame, List.getElem?_set_self hfl_lt, Option.getD_some]; exact bv32_or_bit1_ne0 _
    · rw [List.getElem?_set_ne (k_reg_same_ne (Ne.symm hsame))]; exact hmk_k j hjk h1
  · have hjeq : j = k.toNat := n_eq_of_lt_succ hj hjk
    subst hjeq; rw [← hlv_eq, List.getElem?_set_self hfl_lt, Option.getD_some]
    exact bv32_or_bit1_ne0 _

private theorem core_base_trace_sem {scr0 scrm : List (BitVec 32)} {mv nv inc : BitVec 32}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hnv_n : (scr0[fkhNv]?.getD 0#32).toNat = nv.toNat)
    (hinc_eq : scr0[fkhIncons]?.getD 0xFFFFFFFF#32 = inc)
    (hinv0 : DefK6Inv scr0) (hinc_ne : scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hinc_core : dk6IsCore scrm inc.toNat)
    (hmark : ∀ k < dk6Sz scr0 inc.toNat,
      let lv := dk6Lit scr0 inc.toNat k / 2
      lv < nv.toNat → (scrm[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) :
    CoreTraceSem scr0 scrm (scr0[fkhTrlEnd]?.getD 0#32).toNat := by
  intro β hβ
  have ⟨hinc_lt, hall⟩ := hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hinc_ne
  rw [hinc_eq] at hinc_lt hall
  obtain ⟨k, hk, hev⟩ := hβ inc.toNat hinc_lt hinc_core
  obtain ⟨j, hj_te, htj, hlv0⟩ := hall k hk
  have hlit_lt := (hinv0.2.1.2.2.1 inc.toNat hinc_lt).2.1 k hk
  rw [hnv_n] at hlit_lt
  have hdiv : (dk6Lit scr0 inc.toNat k ^^^ 1) / 2 = dk6Lit scr0 inc.toNat k / 2 :=
    fa1_nat_xor1_div2 _
  refine ⟨j, hj_te, ?_, ?_, ?_⟩
  · rw [htj, hdiv]; exact hlv0
  · rw [htj, hdiv, hmv_n]; exact hmark k hk (n_div2_lt hlit_lt)
  · rw [htj, fa1_nat_xor1_inv]; exact hev

private def CorePhase2Post (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr0 : List (BitVec 32)) (mv nc : BitVec 32)
    (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  FidCoreInv scr0 mv.toNat nc.toNat scr ∧
  (DefK6Inv scr0 → DefK6FlagsClean scr) ∧
  (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    ∀ β : Nat → Bool, (∀ c < nc.toNat, dk6IsCore scr c → dk6Sat β scr0 c) → False) ∧
  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m

/-! ## 2. Main Proof: `kissat_def_kitten_core_wp` -/

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_core`. -/
public theorem kissat_def_kitten_core_wp (_Γ : Env) :
    ∀ a m Q X, defKittenCoreSpec a m Q X →
      Func.wp _Γ kissat_def_kitten_core_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, scr0, R, hok0, hm0, hQ⟩
  have hlt_cap := fidK6BufOk_len_lt hok0
  have hmv_lo0 := fidK6BufOk_mv_lo hok0
  have hmv_hi0 := fidK6BufOk_mv_hi hok0
  have hfit0 := fidK6BufOk_fit hok0
  have hmin0 := fidK6BufOk_min_len hok0
  have hnc_le0 := fidK6BufOk_nc_le hok0
  have h4214 : 4214 < scr0.length := Nat.lt_of_lt_of_le (by decide) hmin0
  have h4193 : 4193 < scr0.length := Nat.lt_of_lt_of_le (by decide) hmin0
  have h4192 : 4192 < scr0.length := Nat.lt_of_lt_of_le (by decide) hmin0
  have h4207 : 4207 < scr0.length := Nat.lt_of_lt_of_le (by decide) hmin0
  have hbad_nv : (scr0[fkhMaxV]?.getD 0#32).toNat < (scr0[fkhNv]?.getD 0#32).toNat → Q () m0 :=
    fun hbad => hQ scr0 m0 rfl (fun _ _ _ => rfl) hok0
      (fun hinv0 => absurd hinv0.2.1.1 (Nat.not_le_of_gt hbad)) hm0
  dsimp only [Func.wp, kissat_def_kitten_core_body, Prod.fst, Prod.snd]
  refine kc_ld_hdr_scr hm0 <|
    scr_imm_load_wp (n := 4214) rfl h4214 hm0 <|
    scr_imm_load_wp (n := 4193) rfl h4193 hm0 <|
    scr_imm_load_wp (n := 4192) rfl h4192 hm0 <|
    scr_imm_load_wp (n := 4207) rfl h4207 hm0 ?_
  generalize hmv_def : scr0[4214]'h4214 = mv
  generalize hnc_def : scr0[4193]'h4193 = nc
  generalize hnv_def : scr0[4192]'h4192 = nv
  generalize hac_def : scr0[4207]'h4207 = acap
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv := (fa2_list_getElem?_getD_eq h4214).trans hmv_def
  have hnc_eq : scr0[fkhNc]?.getD 0#32 = nc := (fa2_list_getElem?_getD_eq h4193).trans hnc_def
  have hnv_eq : scr0[fkhNv]?.getD 0#32 = nv := (fa2_list_getElem?_getD_eq h4192).trans hnv_def
  have hac_eq : scr0[fkhAcap]?.getD 0#32 = acap := (fa2_list_getElem?_getD_eq h4207).trans hac_def
  have hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat := congrArg BitVec.toNat hmv_eq
  have hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat := congrArg BitVec.toNat hnc_eq
  have hnv_n : (scr0[fkhNv]?.getD 0#32).toNat = nv.toNat := congrArg BitVec.toNat hnv_eq
  have hac_n : (scr0[fkhAcap]?.getD 0#32).toNat = acap.toNat := congrArg BitVec.toNat hac_eq
  have hmv_lo' : 256 ≤ mv.toNat := hmv_n ▸ hmv_lo0
  have hmv_hi' : mv.toNat ≤ 8192 := hmv_n ▸ hmv_hi0
  have hnc_le : nc.toNat ≤ 4 * mv.toNat := hnc_n ▸ hmv_n ▸ hnc_le0
  have hfit' : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length := hmv_n ▸ hac_n ▸ hfit0
  refine scr_jnz_ult_imm (fun hlt => absurd hlt (Nat.not_lt.mpr hmv_lo')) fun _ =>
    scr_jnz_ugt_imm (fun hgt => absurd hgt (Nat.not_lt.mpr hmv_hi')) fun _ =>
    head_wp_shl_imm (c := 2) rfl rfl <|
    scr_jnz_ugt (fun hgt => absurd (kc_shl2_eq hmv_hi' ▸ hgt) (Nat.not_lt.mpr hnc_le)) fun _ =>
    scr_jnz_ugt (fun hgt => head_wp_ret rfl (hbad_nv (hmv_n.symm ▸ hnv_n.symm ▸ hgt)))
      fun hnv_le => ?_
  have hnv_le0 : (scr0[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := hnv_n.symm ▸ hnv_le
  refine head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
  -- Phase 1: clear `KM_CORE` bit on all `nc` clauses
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
    (fun st => nc.toNat - st.1.toNat)
    (fun st ml => st.1.toNat ≤ nc.toNat ∧ FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧
      (DefK6Inv scr0 → DefK6FlagsClean st.2) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) ml)
    (fun _ hL1 => head_wp_jump rfl rfl (hL1 (0#32, scr0) m0 ⟨Nat.zero_le _,
      fidCoreInv_refl hok0 _ _, fun hinv0 => hinv0.2.2.2.2.2, hm0⟩)) ?_
  rintro _ ⟨i, scrl⟩ ml ⟨hi_le, hikl, hclean_l, hml⟩ hL1
  dsimp only at hi_le hikl hclean_l hml hL1
  rw [Blocks.get_here]; dsimp only
  have hll : scrl.length = scr0.length := hikl.2.1
  refine scr_jnz_ult (fun hi_lt => ?_) fun _ => ?_
  · have hi_4mv : i.toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hi_lt hnc_le
    have hi1 : (i + 1#32).toNat = i.toNat + 1 :=
      scr_bv32_add1 (n_succ_lt_u32 4 hi_4mv hmv_hi' rfl)
    have hmi_lt0 : 4224 + 33 * mv.toNat + i.toNat < scr0.length :=
      k_reg_lt_len 33 4 hi_4mv hfit' rfl
    have hmi_lt : 4224 + 33 * mv.toNat + i.toNat < scrl.length := hll.symm ▸ hmi_lt0
    refine scr_off_andnot_store_wp (scr_off_k_add_lt 33 hmi_lt0 hlt_cap) hmi_lt hml
      fun m' hm' => head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
    have hstep := core_step_meta_clear hmv_n hnc_le hikl hi_lt rfl hmi_lt rfl
      (sep_assoc (Eq (h.At hp)) _ R ▸ hm')
    exact hL1 (i + 1#32, _) m' (by dsimp only; rw [hi1]; exact kc_sub_step hi_lt)
      ⟨by dsimp only; rw [hi1]; exact Nat.succ_le_of_lt hi_lt, hstep.1,
        fun hinv0 => kc_meta_clear_clean hmv_n hnv_le0 hfit' hikl (hclean_l hinv0), hstep.2⟩
  -- Phase 2: mark inconsistent clause & trace trail
  have h4199l : 4199 < scrl.length := hll.symm ▸ k_hdr_lt hfit' rfl
  refine scr_imm_load_wp (n := 4199) rfl h4199l hml ?_
  generalize hinc_def : scrl[4199]'h4199l = inc
  refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
    (fun st m2 => CorePhase2Post h hp R scr0 mv nc st.2 m2) ?_ ?_
  · rintro _ ⟨_, scr2⟩ m2 ⟨hik2, hcl2, hunsat2, hm2⟩
    dsimp only at hik2 hcl2 hunsat2 hm2
    rw [Blocks.get_here]
    -- Phase 3: Fixpoint core closure loop
    refine wp_while_state (ts := [i32, .bool]) (α := BitVec 32 × Bool × List (BitVec 32))
      (fun st => (st.1, st.2.1, ()))
      (fun st => if st.2.1 then nc.toNat - st.1.toNat else 0)
      (fun st mp => st.1.toNat ≤ nc.toNat ∧ FidCoreInv scr0 mv.toNat nc.toNat st.2.2 ∧
        (DefK6Inv scr0 → DefK6FlagsClean st.2.2) ∧
        (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
          (∀ β : Nat → Bool, (∀ c < nc.toNat, dk6IsCore st.2.2 c → dk6Sat β scr0 c) → False) ∧
          (0 < st.1.toNat → CorePhase3Sem scr0 st.2.2 0)) ∧
        (st.1.toNat = 0 → st.2.1 = true) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2.2 ⋆ R) mp)
      (fun _ hLp => head_wp_jump rfl rfl (hLp (0#32, true, scr2) m2 ⟨Nat.zero_le _, hik2, hcl2,
        fun hi hinc => ⟨hunsat2 hi hinc, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩,
        fun _ => rfl, hm2⟩)) ?_
    rintro _ ⟨pass, chg, scrp⟩ mp ⟨hpass_le, hikp, hclp, hsemp, hp0, hmp⟩ hLp
    dsimp only at hpass_le hikp hclp hsemp hp0 hmp hLp
    rw [Blocks.get_here]; dsimp only
    have hfin : (chg = false ∨ nc.toNat ≤ pass.toNat) → Q () mp := fun hexit =>
      hQ scrp mp hikp.2.1 (fun idx hi hor => by
        rw [hmv_n] at hor; exact hikp.2.2.1 idx hi hor) hikp.1 (fun hinv0 => by
          have ⟨hinvp, horigp⟩ :=
            dk6_core_inv_of_fidCoreInv hmv_n hnc_n hikp hinv0 (hclp hinv0)
          refine ⟨hinvp, horigp, fun hinc => ?_⟩
          have hinc_lt := (hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hinc).1
          rw [hnc_n] at hinc_lt
          have hp_pos : 0 < pass.toNat := Nat.pos_of_ne_zero fun h0 => by
            rcases hexit with hc0 | hge
            · exact absurd (hp0 h0) (hc0 ▸ by decide)
            · exact absurd (h0 ▸ hge)
                (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hinc_lt))
          exact dk6_core_unsat_of_phase3 hmv_n hnc_n hikp hinv0 ((hsemp hinv0 hinc).2 hp_pos)) hmp
    refine head_wp_jnz rfl (fun hchg_t => ?_) (fun hchg_f => head_wp_ret rfl (hfin (Or.inl hchg_f)))
    refine scr_jnz_ult (fun hpass_lt => ?_)
      (fun hpass_ge => head_wp_ret rfl (hfin (Or.inr hpass_ge)))
    have hp1 : (pass + 1#32).toNat = pass.toNat + 1 :=
      scr_bv32_add1 (n_succ_lt_u32 4 (Nat.lt_of_lt_of_le hpass_lt hnc_le) hmv_hi' rfl)
    refine head_wp_add rfl rfl ?_
    refine wp_while_state (ts := [.bool, i32]) (α := Bool × BitVec 32 × List (BitVec 32))
      (fun st => (st.1, st.2.1, ())) (fun st => st.2.1.toNat)
      (fun st mc => st.2.1.toNat ≤ nc.toNat ∧ FidCoreInv scr0 mv.toNat nc.toNat st.2.2 ∧
        (DefK6Inv scr0 → DefK6FlagsClean st.2.2) ∧
        (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
          CorePhase3Sem scr0 st.2.2 st.2.1.toNat) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2.2 ⋆ R) mc)
      (fun _ hLc => head_wp_jump rfl rfl (hLc (false, nc, scrp) mp ⟨Nat.le_refl _, hikp, hclp,
        fun hi hinc =>
          ⟨fun β hβ => (hsemp hi hinc).1 β (fun c hc => hβ c (hnc_n.symm ▸ hc)),
          fun c h1 h2 => absurd (hnc_n ▸ h2) (Nat.not_lt.mpr h1)⟩, hmp⟩)) ?_
    rintro _ ⟨chg_c, cid, scrc⟩ mc ⟨hcid_le, hikc, hclc, hsemc, hmc⟩ hLc
    dsimp only at hcid_le hikc hclc hsemc hmc hLc
    rw [Blocks.get_here]; dsimp only
    have hlc : scrc.length = scr0.length := hikc.2.1
    refine scr_jnz_ugt_imm (fun hcid_pos => ?_) fun hcid_le0 => ?_
    · have hcid1 : (cid - 1#32).toNat = cid.toNat - 1 := fa1_bv32_sub1 hcid_pos
      refine head_wp_sub rfl rfl ?_
      let cid' := cid - 1#32
      have hcid'_lt : cid'.toNat < nc.toNat :=
        hcid1 ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hcid_pos (by decide)) hcid_le
      have hcid_eq : cid.toNat = cid'.toNat + 1 := (hcid1 ▸ Nat.sub_add_cancel hcid_pos).symm
      have hcid'_4mv : cid'.toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hcid'_lt hnc_le
      have hcm_lt0 : 4224 + 33 * mv.toNat + cid'.toNat < scr0.length :=
        k_reg_lt_len 33 4 hcid'_4mv hfit' rfl
      have hcm_lt : 4224 + 33 * mv.toNat + cid'.toNat < scrc.length := hlc.symm ▸ hcm_lt0
      refine scr_off_load_wp (scr_off_k_add_lt 33 hcm_lt0 hlt_cap) hcm_lt hmc ?_
      refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
        (fun st mj => FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧
          (DefK6Inv scr0 → DefK6FlagsClean st.2) ∧
          (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
            CorePhase3Sem scr0 st.2 cid'.toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mj)
        (fun _ ⟨chg_k, scrk⟩ mk ⟨hikk, hclk, hsemk, hmk⟩ => by
          dsimp only at hikk hclk hsemk hmk; rw [Blocks.get_here]
          exact head_wp_jump rfl rfl (hLc (chg_k, cid', scrk) mk
            (hcid1 ▸ Nat.sub_lt hcid_pos (by decide))
            ⟨Nat.le_of_lt hcid'_lt, hikk, hclk, hsemk, hmk⟩))
        (fun _ hJc => ?_)
      refine scr_jnz_and_ne0 (fun _ => ?_) fun hnot_core => ?_
      · have hco_lt0 : 4224 + 29 * mv.toNat + cid'.toNat < scr0.length :=
          k_reg_lt_len 29 4 hcid'_4mv hfit' rfl
        have hco_lt : 4224 + 29 * mv.toNat + cid'.toNat < scrc.length := hlc.symm ▸ hco_lt0
        refine scr_off_load_wp (scr_off_k_add_lt 29 hco_lt0 hlt_cap) hco_lt hmc <|
          head_wp_and rfl rfl ?_
        let cmeta := scrc[4224 + 33 * mv.toNat + cid'.toNat]'hcm_lt
        let off := scrc[4224 + 29 * mv.toNat + cid'.toNat]'hco_lt
        let sz := cmeta &&& 0xFFFF#32
        have hsz_le : sz.toNat ≤ 65535 := fa2_bv32_and_ffff_le _
        have hcl := fidCoreInv_clause_ok hmv_n hnc_n hikc hcid'_lt
        rw [hac_n] at hcl
        have hco_eq : scrc[4224 + 29 * mv.toNat + cid'.toNat]?.getD 0#32 = off :=
          fa2_list_getElem?_getD_eq hco_lt
        have hcm_eq : scrc[4224 + 33 * mv.toNat + cid'.toNat]?.getD 0#32 = cmeta :=
          fa2_list_getElem?_getD_eq hcm_lt
        rw [hco_eq, hcm_eq] at hcl
        have hoff_0 : off.toNat = dk6Off scr0 cid'.toNat := by
          dsimp only [dk6Off]
          rw [hmv_n, ← hikc.2.2.1 _ hco_lt0
            (Or.inr (Or.inl ⟨k_reg_ge_base 7 29 rfl, k_reg_lt_base 29 4 33 hcid'_4mv rfl⟩)),
            hco_eq]
        have hsz_0 : sz.toNat = dk6Sz scr0 cid'.toNat := by
          dsimp only [sz, dk6Sz, dk6Meta]
          rw [hmv_n, ← (hikc.2.2.2 cid'.toNat hcid'_lt).1, hcm_eq]
        have hlrn_0 : (cmeta &&& 0x40000000#32) ≠ 0#32 ↔ dk6IsLrn scr0 cid'.toNat := by
          dsimp only [dk6IsLrn, dk6Meta]
          rw [hmv_n, ← (hikc.2.2.2 cid'.toNat hcid'_lt).2, hcm_eq]
        exact core_phase3_clause_wp hmv_n hnc_n hmv_lo' hmv_hi' hnc_le hnv_le0 hfit' hlt_cap
          hcid'_lt hsz_le hcl.1 hoff_0 hsz_0 hlrn_0 hcl.2 hikc hclc
          (fun hi hinc => hcid_eq ▸ hsemc hi hinc) hmc
          (fun ch scr' m' h1 h2 h3 h4 => hJc (ch, scr') m' ⟨h1, h2, h3, h4⟩)
      · refine head_wp_jump rfl rfl (hJc (chg_c, scrc) mc ⟨hikc, hclc, fun hi hinc => ?_, hmc⟩)
        have ⟨hunsat, hcls⟩ := hcid_eq ▸ hsemc hi hinc
        refine ⟨hunsat, fun c hc1 hc2 hcore => ?_⟩
        by_cases hceq : c = cid'.toNat
        · subst hceq; exfalso
          have hmv_c := kc_mv_eq hmv_n hfit' hikc
          dsimp only [dk6IsCore, dk6Meta] at hcore
          rw [hmv_c, List.getElem?_eq_getElem hcm_lt, Option.getD_some] at hcore
          exact hcore hnot_core
        · exact hcls c (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hc1 (Ne.symm hceq))) hc2 hcore
    · have hcid0 : cid.toNat = 0 := Nat.le_zero.mp hcid_le0
      refine head_wp_jump rfl rfl (hLp (pass + 1#32, chg_c, scrc) mc ?_
        ⟨by dsimp only; rw [hp1]; exact Nat.succ_le_of_lt hpass_lt, hikc, hclc, fun hi hinc =>
          ⟨fun β hβ => (hsemc hi hinc).1 β (fun c hc => hβ c (hnc_n ▸ hc)),
            fun _ => hcid0 ▸ hsemc hi hinc⟩,
          fun h0 => by dsimp only at h0; rw [hp1] at h0; exact absurd h0 (Nat.succ_ne_zero _), hmc⟩)
      dsimp only; change chg = true at hchg_t; subst hchg_t
      cases chg_c
      · exact Nat.sub_pos_of_lt hpass_lt
      · rw [hp1]; exact kc_sub_step hpass_lt
  -- Phase 2 body (`inc < nc` check)
  · intro _ hJ2
    refine scr_jnz_ult (fun hinc_lt => ?_) fun hinc_ge => ?_
    · have hinc_0 : scr0[fkhIncons]?.getD 0xFFFFFFFF#32 = inc := by
        have h1 := kc_hdr_eq hfit' hikl (i := fkhIncons) rfl
        dsimp only [fkhIncons] at h1 ⊢
        rw [← h1, ← hinc_def, List.getElem?_eq_getElem h4199l, Option.getD_some]
      -- Clear flags bit 1 on `0..nv`
      refine wp_while_state1 (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
        (fun st => nv.toNat - st.1.toNat)
        (fun st ma => st.1.toNat ≤ nv.toNat ∧ FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) ma)
        (fun _ hLa => head_wp_jump rfl rfl (hLa (0#32, scrl) ml ⟨Nat.zero_le _, hikl, hml⟩)) ?_
      rintro _ ⟨j, scra⟩ ma ⟨hj_le, hika, hma⟩ hLa
      dsimp only at hj_le hika hma hLa
      rw [Blocks.get_here]; dsimp only
      have hla : scra.length = scr0.length := hika.2.1
      refine scr_jnz_ult (fun hj_lt => ?_) fun _ => ?_
      · have hj_mv : j.toNat < mv.toNat := Nat.lt_of_lt_of_le hj_lt hnv_le
        have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
          scr_bv32_add1 (n_succ_lt_u32 1 (k_mul1 hj_mv) hmv_hi' rfl)
        have hfl_lt0 : 4224 + 6 * mv.toNat + j.toNat < scr0.length :=
          k_reg_lt_len 6 1 (k_mul1 hj_mv) hfit' rfl
        have hfl_lt : 4224 + 6 * mv.toNat + j.toNat < scra.length := hla.symm ▸ hfl_lt0
        refine scr_off_andnot_store_wp (scr_off_k_add_lt 6 hfl_lt0 hlt_cap) hfl_lt hma
          fun m' hm' => head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
        have hstep := core_step_flags (v := j.toNat) hmv_n hika hj_mv rfl rfl
          (sep_assoc (Eq (h.At hp)) _ R ▸ hm')
        exact hLa (j + 1#32, _) m' (by dsimp only; rw [hj1]; exact kc_sub_step hj_lt)
          ⟨by dsimp only; rw [hj1]; exact Nat.succ_le_of_lt hj_lt, hstep⟩
      -- Mark `inc` clause core & its literals in flags
      have hinc_4mv : inc.toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hinc_lt hnc_le
      have hmi_lt0 : 4224 + 33 * mv.toNat + inc.toNat < scr0.length :=
        k_reg_lt_len 33 4 hinc_4mv hfit' rfl
      have hmi_lt : 4224 + 33 * mv.toNat + inc.toNat < scra.length := hla.symm ▸ hmi_lt0
      refine scr_off_or_store_wp (scr_off_k_add_lt 33 hmi_lt0 hlt_cap) hmi_lt hma
        fun mb hmb => ?_
      let scrb := scra.set (4224 + 33 * mv.toNat + inc.toNat)
        (scra[4224 + 33 * mv.toNat + inc.toNat]'hmi_lt ||| 2147483648#32)
      have hstep_b0 := core_step_meta_or hmv_n hnc_le hika hinc_lt rfl hmi_lt rfl
        (sep_assoc (Eq (h.At hp)) _ R ▸ hmb)
      have hikb : FidCoreInv scr0 mv.toNat nc.toNat scrb := hstep_b0.1
      have hlb : scrb.length = scr0.length := hikb.2.1
      have hinc_core_b' : dk6IsCore scrb inc.toNat :=
        kc_meta_or_core hmv_n hfit' hika hmi_lt
      have hoi_lt0 : 4224 + 29 * mv.toNat + inc.toNat < scr0.length :=
        k_reg_lt_len 29 4 hinc_4mv hfit' rfl
      have hoi_lt : 4224 + 29 * mv.toNat + inc.toNat < scrb.length := hlb.symm ▸ hoi_lt0
      have hmi_ltb : 4224 + 33 * mv.toNat + inc.toNat < scrb.length := hlb.symm ▸ hmi_lt0
      refine scr_off_load_wp (scr_off_k_add_lt 29 hoi_lt0 hlt_cap) hoi_lt hmb <|
        scr_off_load_wp (scr_off_k_add_lt 33 hmi_lt0 hlt_cap) hmi_ltb hmb <|
        head_wp_and rfl rfl ?_
      let off_i := scrb[4224 + 29 * mv.toNat + inc.toNat]'hoi_lt
      let meta_i := scrb[4224 + 33 * mv.toNat + inc.toNat]'hmi_ltb
      let sz_i := meta_i &&& 0xFFFF#32
      refine wp_join0 (fun mm =>
          ∃ scrm, FidCoreInv scr0 mv.toNat nc.toNat scrm ∧
          (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
            CoreTraceSem scr0 scrm (scr0[fkhTrlEnd]?.getD 0#32).toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrm ⋆ R) mm) ?_ ?_
      · rintro _ mm ⟨scrm, hikm, hsemm, hmm⟩
        rw [Blocks.get_here]
        have hlm : scrm.length = scr0.length := hikm.2.1
        have h4197m : 4197 < scrm.length := hlm.symm ▸ k_hdr_lt hfit' rfl
        have hte_eq : scrm[4197]'h4197m = scr0[fkhTrlEnd]?.getD 0#32 := by
          have h1 := kc_hdr_eq hfit' hikm (i := fkhTrlEnd) rfl
          dsimp only [fkhTrlEnd] at h1 ⊢
          rw [← h1, List.getElem?_eq_getElem h4197m, Option.getD_some]
        refine scr_imm_load_wp (n := 4197) rfl h4197m hmm ?_
        refine wp_join_state_pure (α := BitVec 32) (fun ti => (ti, ()))
          (fun ti => ti.toNat ≤ mv.toNat ∧
            (DefK6Inv scr0 → ti.toNat = (scr0[fkhTrlEnd]?.getD 0#32).toNat))
          (fun _ ti0 ⟨hti0, hti0_eq⟩ => by
            rw [Blocks.get_here]
            exact core_phase2_trace_wp hmv_n hnc_n hnv_n hac_n hmv_lo' hmv_hi' hnc_le hnv_le
              hfit' hlt_cap hti0 hikm (fun hi hinc => ⟨hti0_eq hi, hti0_eq hi ▸ hsemm hi hinc⟩)
              hmm (fun x scrf mf h1 h2 h3 h4 => hJ2 (x, scrf) mf ⟨h1, fun _ => h2, h3, h4⟩))
          (fun _ hJti => scr_jnz_ugt
            (fun hgt => head_wp_jump rfl rfl (hJti mv ⟨Nat.le_refl _, fun hinv0 => by
              exfalso
              have hte_le := Nat.le_trans (hnv_n ▸ hinv0.2.2.2.2.1.1) hnv_le
              exact absurd (hte_eq ▸ hgt) (Nat.not_lt.mpr hte_le)⟩))
            (fun hle => head_wp_jump rfl rfl (hJti (scrm[4197]'h4197m)
              ⟨hle, fun _ => congrArg BitVec.toNat hte_eq⟩)))
      · intro _ hJm
        have hcl := fidCoreInv_clause_ok hmv_n hnc_n hikb hinc_lt
        rw [hac_n] at hcl
        have hszi_le : sz_i.toNat ≤ 65535 := fa2_bv32_and_ffff_le _
        have hszi_bnd : off_i.toNat + sz_i.toNat ≤ acap.toNat := by
          have h1 := hcl.1
          rwa [fa2_list_getElem?_getD_eq hoi_lt, fa2_list_getElem?_getD_eq hmi_ltb] at h1
        refine head_wp_add rfl rfl <| scr_jnz_ule (fun _ => ?_) fun hgt => ?_
        · have hoff_i_0 : off_i.toNat = dk6Off scr0 inc.toNat := by
            dsimp only [off_i, dk6Off]
            rw [hmv_n, ← hikb.2.2.1 _ hoi_lt0
              (Or.inr (Or.inl ⟨k_reg_ge_base 7 29 rfl, k_reg_lt_base 29 4 33 hinc_4mv rfl⟩)),
              List.getElem?_eq_getElem hoi_lt, Option.getD_some]
          have hsz_i_0 : sz_i.toNat = dk6Sz scr0 inc.toNat := by
            dsimp only [sz_i, meta_i, dk6Sz, dk6Meta]
            rw [hmv_n, ← (hikb.2.2.2 inc.toNat hinc_lt).1,
              List.getElem?_eq_getElem hmi_ltb, Option.getD_some]
          exact core_inc_mark_wp hmv_n hnv_le hfit' hlt_cap hszi_le hszi_bnd hikb hmb
            (fun scr' m' h1 hcore' hmk' h2 => hJm m' ⟨scr', h1, fun hi hinc =>
              core_base_trace_sem hmv_n hnv_n hinc_0 hi hinc
                ((hcore' inc.toNat hinc_lt).mpr hinc_core_b')
                (fun k hk => by
                  have h1' := hmk' k (by change k < sz_i.toNat; rw [hsz_i_0]; exact hk)
                  dsimp only [dk6Lit] at h1' ⊢
                  rwa [hmv_n, ← hoff_i_0]), h2⟩)
        · exfalso
          change acap.toNat < (off_i + sz_i).toNat at hgt
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (kc_off_sz_lt_u32 hszi_bnd hfit' hlt_cap)] at hgt
          exact Nat.not_lt.mpr hszi_bnd hgt
    · refine head_wp_jump rfl rfl (hJ2 (i, scrl) ml ⟨hikl, hclean_l, fun hinv0 hinc => by
        exfalso
        have hinc_lt := (hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hinc).1
        rw [hnc_n] at hinc_lt
        have h1 := kc_hdr_eq hfit' hikl (i := fkhIncons) rfl
        dsimp only [fkhIncons] at h1 hinc_lt
        rw [← h1, List.getElem?_eq_getElem h4199l, Option.getD_some, hinc_def] at hinc_lt
        exact Nat.not_lt.mpr hinc_ge hinc_lt, hml⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition

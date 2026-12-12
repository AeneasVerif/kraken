/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_randomize_phases
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_randomize_phases`
(`Proofs.Sweep.kissat_sweep_randomize_phases`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

private c0_subexpr_slice! randPhHeadSlice from kissat_sweep_randomize_phases_body at [] cut
  [kSetup at [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_jnz, jnzF]]

private c0_subexpr! randPhAfterGuardsSub from kissat_sweep_randomize_phases_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr_slice! randPhSetup1Slice from randPhAfterGuardsSub at [] cut
  [kClamp at [to_group]]

private c0_subexpr! randPhClampSub from randPhAfterGuardsSub at [to_group]

private c0_subexpr_slice! randPhClampSlice from randPhClampSub at [] cut
  [kMain at [to_group, body 0, to_group]]

private c0_subexpr! randPhMainSub from randPhAfterGuardsSub at
  [to_group, body 0, to_group]

private c0_subexpr_slice! randPhOuter64Slice from randPhMainSub at [] cut
  [kALoop at [to_group, body 0, to_jnz, jnzT, to_group],
   kTail at [to_group, body 0, to_jnz, jnzF, to_group]]

private c0_subexpr! randPhALoopSub from randPhMainSub at
  [to_group, body 0, to_jnz, jnzT, to_group]

private c0_subexpr_slice! randPhALoopSlice from randPhALoopSub at [] cut
  [kBLoop at [to_group, body 0, to_jnz, jnzT, to_group]]

private c0_subexpr! randPhBLoopSub from randPhALoopSub at
  [to_group, body 0, to_jnz, jnzT, to_group]

private c0_subexpr! randPhTailSub from randPhMainSub at
  [to_group, body 0, to_jnz, jnzF, to_group]

private c0_subexpr_slice! randPhTailSlice from randPhTailSub at [] cut
  [kEpil at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! randPhEpilSub from randPhTailSub at
  [to_group, body 0, to_jnz, jnzF]

private theorem randPh_with_flags_eq (ks : KittenState) :
    { ks with flags := ks.flags } = ks := by
  cases ks; rfl

private theorem randPh_tailEq_refl (L : KittenLayout) (ks : KittenState) :
    kittenTailEq L ks ks :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem randPh_tailEq_trans {L : KittenLayout} {ks0 ks1 ks2 : KittenState}
    (h01 : kittenTailEq L ks0 ks1) (h12 : kittenTailEq L ks1 ks2) :
    kittenTailEq L ks0 ks2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, fun v hv1 hv2 => by
    have a := h01.2.2 v hv1 hv2
    have b := h12.2.2 v (h01.1 ▸ hv1) (h01.2.1 ▸ hv2)
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
      b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
      b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1,
      b.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2⟩⟩

private theorem randPh_rest_props (vars : BitVec 32) (_hv : vars.toNat < 2 ^ 31) :
    (vars &&& ~~~63#32).toNat ≤ vars.toNat ∧ (vars &&& ~~~63#32).toNat % 64 = 0 := by
  have heq : vars &&& ~~~63#32 = (vars >>> (6 : Nat)) <<< (6 : Nat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    by_cases h6 : i < 6
    · have ht : (63#32 : BitVec 32).getLsbD i = true := by
        have hall : (List.range 6).all (fun j => (63#32 : BitVec 32).getLsbD j) = true := by decide
        exact (List.all_eq_true.mp hall) i (List.mem_range.mpr h6)
      simp [h6, ht]
    · have hf : (63#32 : BitVec 32)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        have h2p : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt
            (Nat.lt_of_lt_of_le (by decide : (63#32 : BitVec 32).toNat < 2 ^ 6) h2p)]
        rfl
      have hsub : 6 + (i - 6) = i := by omega
      simp [h6, hf, hi, hsub]
  rw [heq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hlt : vars.toNat / 2 ^ 6 * 2 ^ 6 < 2 ^ 32 := by have := vars.isLt; omega
  rw [Nat.mod_eq_of_lt hlt]; omega

private theorem randPh_bit_and1_64 (x : BitVec 64) :
    (BitVec.setWidth 32 (x &&& 1#64)) &&& 1#32 = BitVec.setWidth 32 (x &&& 1#64) := by
  have h1 : (x &&& 1#64).toNat = x.toNat % 2 :=
    LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 1) x
  have h2 : (BitVec.setWidth 32 (x &&& 1#64)).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 1) (BitVec.setWidth 32 (x &&& 1#64)), h2]
  change (x.toNat % 2) % 2 = x.toNat % 2; omega

private theorem randPh_set_congr (fls : List (BitVec 32)) (bit : BitVec 32) {n m : Nat}
    (hn : n < fls.length) (hm : m < fls.length) (heq : n = m) :
    fls.set n ((fls[n]'hn &&& ~~~1#32) ||| bit) =
      fls.set m ((fls[m]'hm &&& ~~~1#32) ||| bit) := by
  subst heq; rfl

private theorem randPh_step_flag {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {fls : List (BitVec 32)} {idx bit : BitVec 32}
    (hflL : fls.length = ks.max_v.toNat)
    (hknv_mv : ks.nv.toNat ≤ ks.max_v.toNat)
    (hinv1 : KittenInv L P { ks with flags := fls })
    (htl1 : kittenTailEq L ks { ks with flags := fls })
    (hidx_lt : idx.toNat < ks.nv.toNat)
    (hbit : bit &&& 1#32 = bit) :
    let v := (fls[idx.toNat]'(by omega) &&& ~~~1#32) ||| bit
    let fls' := fls.set idx.toNat v
    fls'.length = ks.max_v.toNat ∧
    KittenInv L P { ks with flags := fls' } ∧
    kittenTailEq L ks { ks with flags := fls' } := by
  intro v fls'
  have hinv2 := kittenInv_set_flags_bit0 (i := idx.toNat) (by dsimp only; omega) bit hinv1
  have htl2 := kittenTailEq_set_flags (L := L) (ks := { ks with flags := fls })
    (i := idx.toNat) hidx_lt v
  refine ⟨by simp [fls', hflL], ?_, randPh_tailEq_trans htl1 htl2⟩
  dsimp only [fls', v]
  simpa [List.getElem?_eq_getElem (by omega : idx.toNat < fls.length), hbit] using hinv2

private def RandPhFlGood (L : KittenLayout) (P : (Nat → Bool) → Prop) (ks : KittenState)
    (fls : List (BitVec 32)) : Prop :=
  fls.length = ks.max_v.toNat ∧
  KittenInv L P { ks with flags := fls } ∧
  kittenTailEq L ks { ks with flags := fls }

private def ksWithFlagsPhase0 (ks : KittenState) (fls : List (BitVec 32)) : KittenState :=
  { ks with flags := fls, phase := 0#32 }

private theorem randPh_flGood_init {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hfl_len : ks.flags.length = ks.max_v.toNat) (hinv : KittenInv L P ks) :
    RandPhFlGood L P ks ks.flags := by
  unfold RandPhFlGood
  rw [randPh_with_flags_eq ks]
  exact ⟨hfl_len, hinv, randPh_tailEq_refl L ks⟩

private theorem randPh_flGood_step {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hknv_mv : ks.nv.toNat ≤ ks.max_v.toNat) :
    ∀ fls (idx bit : BitVec 32), RandPhFlGood L P ks fls → idx.toNat < ks.nv.toNat →
      bit &&& 1#32 = bit → ∀ hlt : idx.toNat < fls.length,
        RandPhFlGood L P ks (fls.set idx.toNat ((fls[idx.toNat]'hlt &&& ~~~1#32) ||| bit)) :=
  fun _ _ _ hg hidx hbit _ => randPh_step_flag hg.1 hknv_mv hg.2.1 hg.2.2 hidx hbit

private theorem bv32_ushr1_lt31 (x : BitVec 32) : (x >>> (1 : BitVec 32)).toNat < 2 ^ 31 := by
  change (x >>> (1 : Nat)).toNat < 2 ^ 31
  rw [Common.bv32_shr1_toNat]; have := x.isLt; omega

private theorem randPh_perm_setup (H G ST KH KF KV KR R : Mem 64 → Prop) :
    (H ⋆ G ⋆ (ST ⋆ (KH ⋆ KF ⋆ KV ⋆ KR)) ⋆ R) =
      (H ⋆ G ⋆ KH ⋆ (ST ⋆ KF ⋆ KV ⋆ KR ⋆ R)) := by
  ac_rfl

private theorem randPh_perm_loop (H G ST KH KF KV KR R : Mem 64 → Prop) :
    (H ⋆ G ⋆ (ST ⋆ (KH ⋆ KF ⋆ KV ⋆ KR)) ⋆ R) =
      (KF ⋆ (G ⋆ KH ⋆ (H ⋆ ST ⋆ KV ⋆ KR ⋆ R))) := by
  ac_rfl

private theorem randPh_perm_clamp (KF G KH R1 : Mem 64 → Prop) :
    (KF ⋆ (G ⋆ KH ⋆ R1)) = (G ⋆ (KF ⋆ KH ⋆ R1)) := by
  ac_rfl

private theorem randPh_perm_epil (KF G KH R1 : Mem 64 → Prop) :
    (KF ⋆ (G ⋆ KH ⋆ R1)) = (G ⋆ KH ⋆ (KF ⋆ R1)) := by
  ac_rfl

private theorem randPh_perm_out (G KH KF H ST KV KR R : Mem 64 → Prop) :
    (G ⋆ KH ⋆ (KF ⋆ (H ⋆ ST ⋆ KV ⋆ KR ⋆ R))) =
      (H ⋆ G ⋆ ST ⋆ (KH ⋆ KF ⋆ KV ⋆ KR) ⋆ R) := by
  ac_rfl

private theorem randPh_perm_join (H G ST KM R : Mem 64 → Prop) :
    (H ⋆ G ⋆ ST ⋆ KM ⋆ R) = (ST ⋆ KM ⋆ (H ⋆ G ⋆ R)) := by
  ac_rfl

private theorem randPh_perm_arr (S H G R : Mem 64 → Prop) :
    (S ⋆ (H ⋆ G ⋆ R)) = (H ⋆ G ⋆ S ⋆ R) := by
  ac_rfl

private theorem randPh_head_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {nv : BitVec 32} {h : FullHdr}
    {R0 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    {kSetup : Val i32 → Expr Val Cont []}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hm : (Eq (h.At hp) ⋆ R0 ⋆ R1 ⋆ R2) m)
    (hRet : Q () m)
    (hk : ∀ mv : BitVec 32,
      mv = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 →
      wp Γ Q X (kSetup mv) m) :
    wp Γ Q X (randPhHeadSlice hp nv kSetup) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        ftactic => exact hk _ rfl

private theorem randPh_setup1_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp kPtr pFlags : BitVec 64} {mv kmv knv : BitVec 32}
    {h : FullHdr} {gu khdr : List (BitVec 32)} (R1 : Mem 64 → Prop) {m : Mem 64}
    {kClamp : Val i64 → Val i32 → Val i64 → Val i64 → Val i32 → Expr Val Cont []}
    (hkPtr : h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) + (mv <<< OfNat.ofNat 1)) * 4 = kPtr)
    (hgu_len : gu.length = 64)
    (hkh_len : khdr.length = 32)
    (h21 : ∀ hlt : 21 < khdr.length, khdr[21]'hlt = kmv)
    (h0 : ∀ hlt : 0 < khdr.length, khdr[0]'hlt = knv)
    (hpFlags : kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (6 : BitVec 32) * kmv) * 4 = pFlags)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ array (t := i32) kPtr khdr ⋆ R1) m)
    (hk : wp Γ Q X (kClamp kPtr knv pFlags h.glue_used (gu[4]'(by omega) >>> (1 : BitVec 32))) m) :
    wp Γ Q X (randPhSetup1Slice hp mv kClamp) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      simp only [Nat.add_sub_cancel_left, Nat.sub_self]
      rw [h21 (by omega), h0 (by omega), hkPtr, hpFlags]
      exact hk

private theorem randPh_clamp_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pGu : BitVec 64} {knv vars0 : BitVec 32}
    {gu : List (BitVec 32)} (R1 : Mem 64 → Prop) {m : Mem 64}
    {kMain : Val i32 → Val i64 → Val i32 → Expr Val Cont []}
    (hgu_len : gu.length = 64)
    (hknv_31 : knv.toNat < 2 ^ 31)
    (hvars0_31 : vars0.toNat < 2 ^ 31)
    (hm : (array (t := i32) pGu gu ⋆ R1) m)
    (hk : ∀ (vars : BitVec 32) (rng0 : BitVec 64),
      vars.toNat < 2 ^ 31 →
      wp Γ Q X (kMain vars rng0 (vars &&& ~~~63#32)) m) :
    wp Γ Q X (randPhClampSlice knv pGu vars0 kMain) m := by
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun vars => vars.toNat < 2 ^ 31) ?_ ?_
  · rintro _ vars hvars_lt31
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      ftactic => exact hk vars _ hvars_lt31
  · intro _ hJv
    sym =>
      fsteps_nogrp
      · ftactic => exact hknv_31
      · ftactic => exact hvars0_31

private theorem randPh_b_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pFlags : BitVec 64} {knv i a : BitVec 32} {rng : BitVec 64}
    {FlGood : List (BitVec 32) → Prop} (Rloop : Mem 64 → Prop)
    {fls0 : List (BitVec 32)} {mA : Mem 64} {Ja : Cont [i32]}
    (hfl_good0 : FlGood fls0)
    (hi64_31 : i.toNat + 64 < 2 ^ 32)
    (ha_lt : a.toNat < 8)
    (hknv_fl : ∀ fls, FlGood fls → knv.toNat ≤ fls.length)
    (hstep : ∀ fls (idx bit : BitVec 32), FlGood fls → idx.toNat < knv.toNat →
      bit &&& 1#32 = bit → ∀ hlt : idx.toNat < fls.length,
        FlGood (fls.set idx.toNat ((fls[idx.toNat]'hlt &&& ~~~1#32) ||| bit)))
    (hmA : (array (t := i32) pFlags fls0 ⋆ Rloop) mA)
    (hNextA : ∀ fls' m', FlGood fls' → (array (t := i32) pFlags fls' ⋆ Rloop) m' →
      Ja (a + 1, ()) m') :
    wp Γ Q X (randPhBLoopSub knv pFlags rng i (Ja, ()) a) mA := by
  let FlInv : List (BitVec 32) → Mem 64 → Prop := fun fls m =>
    FlGood fls ∧ (array (t := i32) pFlags fls ⋆ Rloop) m
  refine wp_loop_inv (ts := [i32])
    (fun (b, ()) mB => b.toNat ≤ 8 ∧ ∃ flsB, FlInv flsB mB)
    (fun (b, ()) _ => 8 - b.toNat) ?_ ?_
  · intro _ hJB
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨fls0, hfl_good0, hmA⟩
  · rintro _ ⟨b, ⟨⟩⟩ mB ⟨hb_le, flsB, hgoodB, hmB⟩ hJB
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hb_lt : b.toNat < 8 := by assumption
          have hb1 : (b + 1).toNat = b.toNat + 1 := Common.bv32_add1_bv_toNat (by omega)
          refine wp_join_state (fun _ : List (BitVec 32) => ()) FlInv
            (fun _ flsB' mB' hflB' => by
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic => rw [hb1]; omega
                · ftactic => exact ⟨by rw [hb1]; omega, flsB', hflB'⟩)
            (fun Jif hJif => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    let vi := i + (a <<< (3 : Nat)) + b
                    have ha8 : (a <<< (3 : Nat)).toNat = 8 * a.toNat := by
                      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                        Nat.mod_eq_of_lt (by omega)]; omega
                    have hia_eq : (i + (a <<< (3 : Nat))).toNat = i.toNat + 8 * a.toNat := by
                      rw [BitVec.toNat_add, ha8, Nat.mod_eq_of_lt (by omega)]
                    have hvi_eq : vi.toNat = i.toNat + 8 * a.toNat + b.toNat := by
                      dsimp only [vi]
                      rw [BitVec.toNat_add, hia_eq, Nat.mod_eq_of_lt (by omega)]
                    have hvi_lt : vi.toNat < knv.toNat := by
                      have hc : (i.toNat + (a <<< (3 : BitVec 32)).toNat + b.toNat) % 2 ^ 32 <
                          knv.toNat := by assumption
                      have ha8' : (a <<< (3 : BitVec 32)).toNat = 8 * a.toNat := ha8
                      rw [ha8'] at hc; rw [hvi_eq]; omega
                    have hknv_le := hknv_fl flsB hgoodB
                    have hvi_flB : vi.toNat < flsB.length := by omega
                    have hvi_fl : (vi.setWidth 64).toNat < flsB.length := by
                      rw [Common.bv32_setWidth64_toNat]; exact hvi_flB
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i _ fls' hfls_eq _ hm_next
                        let bit32 :=
                          BitVec.setWidth 32
                            ((rng >>> ((BitVec.setWidth 64 (b <<< (3 : Nat) + a)).toNat % 64)) &&&
                              1#64)
                        have hgood' :=
                          hstep flsB vi bit32 hgoodB hvi_lt (randPh_bit_and1_64 _) hvi_flB
                        have hfls_eq' : fls' = flsB.set vi.toNat
                            ((flsB[vi.toNat]'hvi_flB &&& ~~~1#32) ||| bit32) := by
                          rw [hfls_eq]
                          exact randPh_set_congr flsB bit32 (by omega) hvi_flB (by omega)
                        exact hJif fls' _ ⟨hfls_eq' ▸ hgood', hm_next⟩
                · ftactic => exact hJif flsB mB ⟨hgoodB, hmB⟩)
      · ftactic => exact hNextA flsB mB hgoodB hmB

private theorem randPh_a_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pFlags : BitVec 64} {knv i : BitVec 32} {rng : BitVec 64}
    {FlGood : List (BitVec 32) → Prop} (Rloop : Mem 64 → Prop)
    {fls0 : List (BitVec 32)} {ml : Mem 64} {Js : Cont [i64, i32]}
    (hfl_good0 : FlGood fls0)
    (hi64_31 : i.toNat + 64 < 2 ^ 32)
    (hknv_fl : ∀ fls, FlGood fls → knv.toNat ≤ fls.length)
    (hstep : ∀ fls (idx bit : BitVec 32), FlGood fls → idx.toNat < knv.toNat →
      bit &&& 1#32 = bit → ∀ hlt : idx.toNat < fls.length,
        FlGood (fls.set idx.toNat ((fls[idx.toNat]'hlt &&& ~~~1#32) ||| bit)))
    (hml : (array (t := i32) pFlags fls0 ⋆ Rloop) ml)
    (hNextI : ∀ rng' fls' m', FlGood fls' → (array (t := i32) pFlags fls' ⋆ Rloop) m' →
      Js (rng', i + 64, ()) m') :
    wp Γ Q X (randPhALoopSub knv pFlags (Js, ()) rng i) ml := by
  rw [randPhALoopSlice_eq knv pFlags (Js, ()) rng i]
  refine wp_loop_inv (ts := [i32])
    (fun (a, ()) mA =>
      a.toNat ≤ 8 ∧ ∃ flsA, FlGood flsA ∧ (array (t := i32) pFlags flsA ⋆ Rloop) mA)
    (fun (a, ()) _ => 8 - a.toNat) ?_ ?_
  · intro _ hJA
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨fls0, hfl_good0, hml⟩
  · rintro Ja ⟨a, ⟨⟩⟩ mA ⟨ha_le, flsA, hgoodA, hmA⟩ hJA
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have ha_lt : a.toNat < 8 := by assumption
          have ha1 : (a + 1).toNat = a.toNat + 1 := Common.bv32_add1_bv_toNat (by omega)
          exact randPh_b_loop_wp Rloop hgoodA hi64_31 ha_lt hknv_fl hstep hmA
            fun fls' m' hgood' hm' =>
              hJA (a + 1, ()) m' (by dsimp only; rw [ha1]; omega)
                ⟨by rw [ha1]; omega, fls', hgood', hm'⟩
      · ftactic =>
          sym =>
            fsteps_nogrp
            ftactic => exact hNextI _ flsA mA hgoodA hmA

private theorem randPh_outer64_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pFlags : BitVec 64} {knv rest : BitVec 32} {rng0 : BitVec 64}
    {FlGood : List (BitVec 32) → Prop} (Rloop : Mem 64 → Prop)
    {fls0 : List (BitVec 32)} {m0 : Mem 64}
    {kTail : Val i64 → Val i32 → Expr Val Cont []}
    (hfl_good0 : FlGood fls0)
    (hrest_31 : rest.toNat < 2 ^ 31)
    (hrest_mod : rest.toNat % 64 = 0)
    (hknv_fl : ∀ fls, FlGood fls → knv.toNat ≤ fls.length)
    (hstep : ∀ fls (idx bit : BitVec 32), FlGood fls → idx.toNat < knv.toNat →
      bit &&& 1#32 = bit → ∀ hlt : idx.toNat < fls.length,
        FlGood (fls.set idx.toNat ((fls[idx.toNat]'hlt &&& ~~~1#32) ||| bit)))
    (hm0 : (array (t := i32) pFlags fls0 ⋆ Rloop) m0)
    (hkTail : ∀ rng fls m', FlGood fls → (array (t := i32) pFlags fls ⋆ Rloop) m' →
      wp Γ Q X (kTail rng rest) m') :
    wp Γ Q X
      (randPhOuter64Slice rng0 rest (fun Js rng i => randPhALoopSub knv pFlags Js rng i) kTail)
      m0 := by
  refine wp_loop_inv (ts := [i64, i32])
    (fun (_rng, i, ()) ml =>
      i.toNat ≤ rest.toNat ∧ i.toNat % 64 = 0 ∧
      ∃ fls, FlGood fls ∧ (array (t := i32) pFlags fls ⋆ Rloop) ml)
    (fun (_, i, ()) _ => rest.toNat - i.toNat) ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨Nat.zero_le _, rfl, fls0, hfl_good0, hm0⟩
  · rintro Js ⟨rng, i, ⟨⟩⟩ ml ⟨hi_le, hi_mod, fls, hgood, hml⟩ hJ
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne : i ≠ rest := by assumption
          have hi_ne : i.toNat ≠ rest.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
          have hi64_le : i.toNat + 64 ≤ rest.toNat := by omega
          have hi64_eq : (i + 64).toNat = i.toNat + 64 :=
            Common.bv32_add_toNat (by change i.toNat + 64 < 2 ^ 32; omega)
          exact randPh_a_loop_wp Rloop hgood (by omega) hknv_fl hstep hml
            fun rng' fls' m' hgood' hm' =>
              hJ (rng', i + 64, ()) m' (by dsimp only; rw [hi64_eq]; omega)
                ⟨by rw [hi64_eq]; omega, by rw [hi64_eq]; omega, fls', hgood', hm'⟩
      · ftactic =>
          have hi_eq : i = rest := by assumption
          subst hi_eq
          exact hkTail rng fls ml hgood hml

private theorem randPh_tail_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pFlags : BitVec 64} {knv vars i0 : BitVec 32} {rng : BitVec 64}
    {FlGood : List (BitVec 32) → Prop} (Rloop : Mem 64 → Prop)
    {fls0 : List (BitVec 32)} {m0 : Mem 64} {kEpil : Expr Val Cont []}
    (hfl_good0 : FlGood fls0)
    (hi0_le : i0.toNat ≤ vars.toNat)
    (hvars_31 : vars.toNat < 2 ^ 31)
    (hknv_fl : ∀ fls, FlGood fls → knv.toNat ≤ fls.length)
    (hstep : ∀ fls (idx bit : BitVec 32), FlGood fls → idx.toNat < knv.toNat →
      bit &&& 1#32 = bit → ∀ hlt : idx.toNat < fls.length,
        FlGood (fls.set idx.toNat ((fls[idx.toNat]'hlt &&& ~~~1#32) ||| bit)))
    (hm0 : (array (t := i32) pFlags fls0 ⋆ Rloop) m0)
    (hkEpil : ∀ fls m', FlGood fls → (array (t := i32) pFlags fls ⋆ Rloop) m' →
      wp Γ Q X kEpil m') :
    wp Γ Q X (randPhTailSlice knv pFlags vars rng i0 kEpil) m0 := by
  let FlInv : List (BitVec 32) → Mem 64 → Prop := fun fls m =>
    FlGood fls ∧ (array (t := i32) pFlags fls ⋆ Rloop) m
  refine wp_loop_inv (ts := [i32, i32])
    (fun (iT, _sh, ()) mT => iT.toNat ≤ vars.toNat ∧ ∃ flsT, FlInv flsT mT)
    (fun (iT, _, ()) _ => vars.toNat - iT.toNat) ?_ ?_
  · intro _ hJT
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨hi0_le, fls0, hfl_good0, hm0⟩
  · rintro _ ⟨iT, sh, ⟨⟩⟩ mT ⟨hiT_le, flsT, hgoodT, hmT⟩ hJT
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne : iT ≠ vars := by assumption
          have hiT_lt : iT.toNat < vars.toNat := by
            have : iT.toNat ≠ vars.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
            omega
          have hiT1 : (iT + 1).toNat = iT.toNat + 1 := Common.bv32_add1_bv_toNat (by omega)
          refine wp_join_state (fun _ : List (BitVec 32) => ()) FlInv
            (fun _ flsT' mT' hflT' => by
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic => rw [hiT1]; omega
                · ftactic => exact ⟨by rw [hiT1]; omega, flsT', hflT'⟩)
            (fun Jif hJif => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hiT_knv : iT.toNat < knv.toNat := by assumption
                    have hknv_le := hknv_fl flsT hgoodT
                    have hiT_flT : iT.toNat < flsT.length := by omega
                    have hiT_fl : (iT.setWidth 64).toNat < flsT.length := by
                      rw [Common.bv32_setWidth64_toNat]; exact hiT_flT
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i _ fls' hfls_eq _ hm_next
                        let bit32 :=
                          BitVec.setWidth 32
                            ((rng >>> ((BitVec.setWidth 64 sh).toNat % 64)) &&& 1#64)
                        have hgood' :=
                          hstep flsT iT bit32 hgoodT hiT_knv (randPh_bit_and1_64 _) hiT_flT
                        exact hJif fls' _ ⟨hfls_eq ▸ hgood', hm_next⟩
                · ftactic => exact hJif flsT mT ⟨hgoodT, hmT⟩)
      · ftactic => exact hkEpil flsT mT hgoodT hmT

private theorem randPh_epil_wp {Γ : Env} {Q : Post []} {X : XPost}
    {kPtr pGu : BitVec 64} {rng : BitVec 64}
    {gu khdr : List (BitVec 32)} (Repil : Mem 64 → Prop) {m : Mem 64}
    (hgu_len : gu.length = 64)
    (hkh_len : khdr.length = 32)
    (hm : (array (t := i32) pGu gu ⋆ array (t := i32) kPtr khdr ⋆ Repil) m)
    (hDone : ∀ gu1 hdr1 m_end,
      gu1 = (gu.set 2 (rng.setWidth 32)).set 3 ((rng >>> (32 : Nat)).setWidth 32) →
      hdr1 = khdr.set 19 0#32 →
      (array (t := i32) pGu gu1 ⋆ array (t := i32) kPtr hdr1 ⋆ Repil) m_end →
      Q () m_end) :
    wp Γ Q X (randPhEpilSub kPtr pGu rng) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ gu1_a hgu1_a _ _ _ gu1_b hgu1_b _ _ m_end hdr1 hhdr1 _ hm_end
      exact hDone gu1_b hdr1 m_end (by rw [hgu1_b, hgu1_a]) hhdr1 (sep_cast hm_end (by ac_rfl))

/-- FrameCalc WP soundness proof for `kissat_sweep_randomize_phases`. -/
public theorem kissat_sweep_randomize_phases_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, sweepRandPhasesSpec args m Q X →
      Func.wp Γ kissat_sweep_randomize_phases_body args m Q X := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X
    ⟨h, gu, scr, P, R, hcap_lt, hgu_len, hscr_len, hinv, _hnv_L, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  obtain ⟨ks, hks⟩ : ∃ ks, ks = kittenStateOfScratch L scr := ⟨_, rfl⟩
  rw [← hks] at hinv
  have hmin_scr : kittenMinScr ≤ h.scratch_cap.toNat := sim_minScr_of_kInv (hks ▸ hinv)
  have hL : L.Valid := kittenLayoutOfCap_valid hmin_scr hcap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin_scr
  have hmv_eq :
      (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    sim_mv32_eq hmin_scr
  have hRet0 : Q () m :=
    hQ gu scr m hgu_len hscr_len (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      (hks ▸ hinv) rfl (hks ▸ randPh_tailEq_refl L ks) rfl rfl rfl hm
  refine func_wp_eq (randPhHeadSlice_eq hp nv) ?_
  refine randPh_head_wp hMaxV hm hRet0 ?_
  intro mv hmv_def
  have hmv_L : mv = L.mv32 := hmv_def.trans hmv_eq
  let E := kittenSubOf L ks.max_v.toNat
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hE_eff : E.effV = ks.max_v.toNat := kittenSubOf_effV hinv.heff
  have hE_mv : ks.max_v = E.mv32 := by dsimp only [E, KittenSub.mv32]; rw [hE_eff]; simp
  have hE_eq : kittenSubOfSlab L (scr.drop L.k6Base) = E := by dsimp only [E]; rw [hks]; rfl
  have hscr_L : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hks_slab : KittenState.ofSlab L (scr.drop L.k6Base) = ks := hks.symm
  have hfl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oFlags) =
      BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by
    rw [Nat.mul_comm 4 E.oFlags, BitVec.add_comm]
  have hvl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
      BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by
    rw [Nat.mul_comm 4 E.oVals, BitVec.add_comm]
  rw [array_scratch_eq_kitten hL hscr_L, hE_eq, hks_slab, kittenMem_eq_sim, hfl_addr, hvl_addr]
    at hm
  have hkPtr : h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) + (mv <<< OfNat.ofNat 1)) * 4 =
      L.kPtr h.scratch_buf := by
    rw [hmv_L]; exact sim_kPtr_eq L hL h.scratch_buf
  have hpFlags : L.kPtr h.scratch_buf +
      BitVec.setWidth 64 ((32 : BitVec 32) + (6 : BitVec 32) * E.mv32) * 4 =
      BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf :=
    (swp_ptr_flags (L.kPtr h.scratch_buf) hE).trans hfl_addr
  have hsh_ks : ks.ShapesOk E := hinv.shapes
  have hkh_len : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh_ks.hdrTail_len
  have hknv_mv : ks.nv.toNat ≤ ks.max_v.toNat := by rw [← hE_eff]; exact hinv.clauses.nv_le
  have hmv_lt31 : ks.max_v.toNat < 2 ^ 31 := by
    have h1 : ks.max_v.toNat ≤ L.maxV := hinv.heff.2.1; have h2 := hL.2.1; omega
  have hfl_len : ks.flags.length = ks.max_v.toNat := by rw [hsh_ks.flags_len, hE_eff]
  change wp Γ Q X (randPhAfterGuardsSub hp mv) m
  rw [randPhSetup1Slice_eq hp mv]
  refine randPh_setup1_wp _ hkPtr hgu_len hkh_len (fun _ => hE_mv) (fun _ => rfl) hpFlags
    (sep_cast hm (randPh_perm_setup _ _ _ _ _ _ _ _)) ?_
  let pFlags := BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf
  let Rtail := Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
    array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals ⋆
    kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R
  let Rloop := array (t := i32) h.glue_used gu ⋆
    array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆ Rtail
  have hm_loop : (array (t := i32) pFlags ks.flags ⋆ Rloop) m :=
    sep_cast hm (randPh_perm_loop _ _ _ _ _ _ _ _)
  let vars0 := gu[4]'(by omega) >>> (1 : BitVec 32)
  change wp Γ Q X
    (randPhClampSub (L.kPtr h.scratch_buf) ks.nv pFlags h.glue_used vars0) m
  rw [randPhClampSlice_eq (L.kPtr h.scratch_buf) ks.nv pFlags h.glue_used vars0]
  refine randPh_clamp_wp (array (t := i32) pFlags ks.flags ⋆
      array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆ Rtail)
    hgu_len (by change ks.nv.toNat < 2 ^ 31; omega)
    (bv32_ushr1_lt31 _)
    (sep_cast hm_loop (randPh_perm_clamp _ _ _ _)) ?_
  intro vars rng0 hvars_lt31
  have hrest_p := randPh_rest_props vars hvars_lt31
  have hgood0 := randPh_flGood_init hfl_len hinv
  have hknv_fl : ∀ fls, RandPhFlGood L P ks fls → ks.nv.toNat ≤ fls.length := fun _ hg => by
    rw [hg.1]; exact hknv_mv
  have hstep := randPh_flGood_step (L := L) (P := P) hknv_mv
  change wp Γ Q X
    (randPhMainSub (L.kPtr h.scratch_buf) ks.nv pFlags h.glue_used vars rng0 (vars &&& ~~~63#32)) m
  rw [randPhOuter64Slice_eq (L.kPtr h.scratch_buf) ks.nv pFlags h.glue_used vars rng0
    (vars &&& ~~~63#32)]
  refine randPh_outer64_wp (FlGood := RandPhFlGood L P ks) Rloop hgood0 (by omega) hrest_p.2
    hknv_fl hstep hm_loop ?_
  intro rng1 fls1 m1 hgood1 hm1
  change wp Γ Q X
    (randPhTailSub (L.kPtr h.scratch_buf) ks.nv pFlags h.glue_used vars rng1 (vars &&& ~~~63#32)) m1
  rw [randPhTailSlice_eq (L.kPtr h.scratch_buf) ks.nv pFlags h.glue_used vars rng1
    (vars &&& ~~~63#32)]
  refine randPh_tail_loop_wp (FlGood := RandPhFlGood L P ks) Rloop hgood1 hrest_p.1 hvars_lt31
    hknv_fl hstep hm1 ?_
  intro flsT mT hgoodT hmT
  refine randPh_epil_wp (array (t := i32) pFlags flsT ⋆ Rtail) hgu_len hkh_len
    (sep_cast hmT (randPh_perm_epil _ _ _ _)) ?_
  intro gu1 hdr1 m_end hgu1 hhdr1 hm_end
  let ks1 := ksWithFlagsPhase0 ks flsT
  have hhdr_eq : hdr1 = kittenHdrWords ks1 := hhdr1.trans (sim_hdr_set_phase ks 0#32)
  rw [hhdr_eq] at hm_end
  have hm1' : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu1 ⋆
      array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
      kittenMem E (L.kPtr h.scratch_buf) ks1 ⋆ R) m_end := by
    rw [kittenMem_eq_sim]
    have hfl1 : ks1.flags = flsT := rfl
    have hvs1 : ks1.vals = ks.vals := rfl
    have hsr1 : kittenSimRest E (L.kPtr h.scratch_buf) ks1 =
        kittenSimRest E (L.kPtr h.scratch_buf) ks := rfl
    rw [hfl1, hvs1, hsr1, hfl_addr, hvl_addr]
    exact sep_cast hm_end (randPh_perm_out _ _ _ _ _ _ _ _)
  have hsh1 : ks1.ShapesOk E :=
    { hsh_ks with flags_len := by change flsT.length = E.effV; rw [hgoodT.1, ← hE_eff] }
  have hinv1 : KittenInv L P ks1 := kittenInv_set_phase 0#32 hgoodT.2.1
  have htl1 : kittenTailEq L ks ks1 :=
    randPh_tailEq_trans hgoodT.2.2 (kittenTailEq_set_phase _ 0#32)
  obtain ⟨hscr1_len, hpre1, hof1, hm_arr⟩ := sim_join_scratch
    (R0 := Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu1 ⋆ R)
    hL_scr hscr_len hE (kittenSubOf_cap L ks.max_v.toNat) hsh1 hE_mv
    (sep_cast hm1' (randPh_perm_join _ _ _ _ _))
  have hgu1_other : ∀ i < 64, i ≠ 2 → i ≠ 3 → gu1[i]? = gu[i]? := fun i _ h2 h3 => by
    rw [hgu1, List.getElem?_set_ne (Ne.symm h3), List.getElem?_set_ne (Ne.symm h2)]
  refine hQ gu1 (scr.take L.k6Base ++ kittenToSlab ks1) m_end
    (by rw [hgu1]; simp [hgu_len]) hscr1_len hgu1_other hpre1 ?_ ?_ ?_ ?_ ?_ ?_
    (sep_cast hm_arr (randPh_perm_arr _ _ _ _))
  · rw [hof1]; exact hinv1
  · rw [hof1, ← hks]; rfl
  · rw [hof1, ← hks]; exact htl1
  · rw [hof1, ← hks]; rfl
  · rw [hof1, ← hks]; rfl
  · rw [hof1, ← hks]; rfl

end LeanQbe.T.Examples.Kissat.Proofs.Sweep

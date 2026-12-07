/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_gcd
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.GcdLoops
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# FrameCalc WP Proof for `bn_nat_gcd` (`Runtime.Proofs.BigNum.bn_nat_gcd`)

Iterative 63-bit Lehmer GCD + binary Stein `gcd_11` + pointer swaps in `4 * maxn` scratch,
proved against `bnNatGcdSpec` by assembling `GcdLoops.gcdWhileLoop_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bn_nat_gcd_single_wp {Γ : Env}
    (hReq : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hLoad : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    {rt x : BitVec 64} {aVal bVal xVal : Nat}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)} {objs : List LcnfObj}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : BigNumRtWf rt st scr scrLimbs) (hx : natRep x xVal objs)
    (hx_scr : limbLenNat xVal ≤ scrLimbs.length)
    (hx_alloc : 2 ^ 63 ≤ xVal → canAllocBytes st (16 + 8 * limbLenNat xVal))
    (hx_gcd : Nat.gcd aVal bVal = xVal)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hpost : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natRep res (Nat.gcd aVal bVal) objs' → (∀ o ∈ objs, o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_require_scratch"
        (Arg.var rt, Arg.var (BitVec.ofNat 64 (limbLenNat xVal)), ()) fun p =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "bn_load_nat"
          (Arg.var x, Arg.var p.fst, ()) fun p_8 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
            (Arg.var rt, Arg.var p.fst, Arg.var p_8.fst, ()) fun p => Expr.ret (Arg.var p.fst, ()))
      m := by
  let nx := limbLenNat xVal
  have hnx_max : nx ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep hx
  have hnx_lt : nx < 2 ^ 64 := by unfold mpzMaxLimbs at hnx_max; omega
  have hnx_mod : (BitVec.ofNat 64 nx).toNat = nx := Nat.mod_eq_of_lt hnx_lt
  rcases hwf with ⟨h48, hrtb, hscr0, hscrm, hlen64, hscr64⟩
  unfold bigNumRtInv at hm
  have hnx_req : (BitVec.ofNat 64 (limbLenNat xVal)).toNat ≤
      (BitVec.ofNat 64 scrLimbs.length).toNat := by
    rw [show limbLenNat xVal = nx from rfl, hnx_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
    exact hx_scr
  apply bn_require_scratch_call_wp Γ hReq hscr0 hnx_req (by framecalc using hm)
  dsimp only
  apply bn_load_nat_call_wp Γ hLoad (dstXs := scrLimbs) hx hx_scr (by framecalc using hm)
  intro scrLimbs' m' hlen' hval' _ hm'; dsimp only
  apply bn_nat_from_limbs_call_wp Γ hFrom (bufXs := scrLimbs') (objs := objs)
    (by rw [hnx_mod]; omega) (by rw [hnx_mod]; exact hnx_max) h48
    (fun hge => by
      have htl := limbLenNat_trimLenLoop (xs := scrLimbs') (n := nx) (by omega)
      rw [hnx_mod, hval'] at hge; rw [hval'] at htl; rw [hnx_mod]
      change _ ∨ _; rw [← htl]; exact hx_alloc hge)
    (by framecalc using hm')
  intro res st' objs'' m'' hmeta hrem hb' hrep' hsmall hbig hm''
  rw [wp_ret]; rw [hnx_mod, hval'] at hrep' hsmall hbig
  have hwf' := BigNumRtWf.with_state_len ⟨h48, hrtb, hscr0, hscrm, hlen64, hscr64⟩ hb' hlen'
  have hm''_fin : (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs'' ⋆ R) m'' := by
    unfold bigNumRtInv; rw [hlen']; framecalc using hm''
  exact hpost res st' scrLimbs' objs'' m'' hmeta hrem hwf'
    (by simpa [hx_gcd] using hrep') (objs_mem_of_from_limbs hsmall hbig) hm''_fin

public theorem bn_nat_gcd_wp (Γ : Env)
    (hLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hReq : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hLoad : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (xs : Tup Val [i64, i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (hspec : bnNatGcdSpec xs m Q X) :
    Func.wp Γ bn_nat_gcd.body xs m Q X := by
  rcases xs with ⟨rt, a, b, ⟨⟩⟩
  rcases hspec with ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, hna, hnb, hgcd, hm, hpost⟩
  have h48 : st.Bounded48 := hwf.1
  have hscr0 : scr ≠ 0#64 := hwf.2.2.1
  have hlen64 : scrLimbs.length < 2 ^ 64 := hwf.2.2.2.2.1
  unfold Func.wp bn_nat_gcd bn_nat_gcd_body; dsimp only
  let na := limbLenNat aVal; let nb := limbLenNat bVal
  have hna_max : na ≤ 33554429 := show na ≤ mpzMaxLimbs from limbLenNat_le_max_of_natRep hna
  have hnb_max : nb ≤ 33554429 := show nb ≤ mpzMaxLimbs from limbLenNat_le_max_of_natRep hnb
  apply bn_nat_len_call_wp Γ hLen hna (by framecalc using hm)
  apply bn_nat_len_call_wp Γ hLen hnb (by framecalc using hm)
  apply wp_join_group (fun _ _ => False)
  · rintro _ _ _ hF; exact hF.elim
  · intro _ _; c0_hstraight
    refine l2c_wp_jnz_false Γ (bv64_ult_ofNat_false (by decide) (by omega) hna_max) ?_; c0_hstraight
    refine l2c_wp_jnz_false Γ (bv64_ult_ofNat_false (by decide) (by omega) hnb_max) ?_
    let NonBothZero : Tup Val [] → Mem 64 → Prop := fun _ mG =>
      ¬ (aVal = 0 ∧ bVal = 0) ∧ (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) mG
    apply wp_join_group NonBothZero
    · rintro _ ⟨⟩ mG ⟨hnot00, hmG⟩; c0_hstraight
      by_cases ha0 : aVal = 0
      · have hna0 : na = 0 := by dsimp [na]; rw [ha0, limbLenNat_zero]
        have hb0 : bVal ≠ 0 := fun hb => hnot00 ⟨ha0, hb⟩
        have hgcd_b : nb ≤ scrLimbs.length ∧ (2 ^ 63 ≤ bVal →
            canAllocBytes st (16 + 8 * nb)) := by
          rcases hgcd with ⟨_, hb_eq⟩ | ⟨_, _, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd hb_eq hb0
          · exact ⟨h1, h2⟩
          · exact absurd ha0 h1
          · exact absurd ha0 h1
        refine l2c_wp_jnz_true Γ (by simp [na, hna0]) ?_
        exact bn_nat_gcd_single_wp hReq hLoad hFrom hwf hnb hgcd_b.1 hgcd_b.2
          (by rw [ha0, Nat.gcd_zero_left]) hmG hpost
      · have hna_pos : 0 < na := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero ha0)
        refine l2c_wp_jnz_false Γ (bv64_beq0_ofNat_false (by omega) hna_pos) ?_; c0_hstraight
        by_cases hb0 : bVal = 0
        · have hnb0 : nb = 0 := by dsimp [nb]; rw [hb0, limbLenNat_zero]
          have hgcd_a : na ≤ scrLimbs.length ∧ (2 ^ 63 ≤ aVal →
              canAllocBytes st (16 + 8 * na)) := by
            rcases hgcd with ⟨ha_eq, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h2, _⟩
            · exact absurd ha_eq ha0
            · exact absurd h1 ha0
            · exact ⟨h1, h2⟩
            · exact absurd hb0 h2
          refine l2c_wp_jnz_true Γ (by simp [nb, hnb0]) ?_
          exact bn_nat_gcd_single_wp hReq hLoad hFrom hwf hna hgcd_a.1 hgcd_a.2
            (by rw [hb0, Nat.gcd_zero_right]) hmG hpost
        · have hnb_pos : 0 < nb := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hb0)
          have hgcd_ab : 4 * max na nb ≤ scrLimbs.length ∧
              (2 ^ 63 ≤ aVal.gcd bVal →
                canAllocBytes st (16 + 8 * limbLenNat (aVal.gcd bVal))) := by
            rcases hgcd with ⟨ha_eq, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h1, h2⟩
            · exact absurd ha_eq ha0
            · exact absurd h1 ha0
            · exact absurd h2 hb0
            · exact ⟨h1, h2⟩
          have h4max := hgcd_ab.1; have hg_alloc := hgcd_ab.2
          refine l2c_wp_jnz_false Γ (bv64_beq0_ofNat_false (by omega) hnb_pos) ?_
          let maxn := max na nb
          have hmaxn_max : maxn ≤ mpzMaxLimbs := Nat.max_le.mpr ⟨hna_max, hnb_max⟩
          have hmaxn_lt : maxn < 2 ^ 64 := by unfold mpzMaxLimbs at hmaxn_max; omega
          let MaxJoin : Tup Val [i64] → Mem 64 → Prop := fun y mJ =>
            y.1 = BitVec.ofNat 64 maxn ∧ mJ = mG
          apply wp_join_group MaxJoin
          · rintro _ ⟨maxnBV, ⟨⟩⟩ mJ ⟨hmaxBV, rfl⟩
            dsimp only at hmaxBV ⊢; rw [hmaxBV]; c0_hstraight
            unfold bigNumRtInv at hmG
            apply bn_require_scratch_call_wp Γ hReq
              (cap := BitVec.ofNat 64 scrLimbs.length) hscr0
              (by rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 by decide,
                BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64,
                Nat.mod_eq_of_lt hmaxn_lt,
                Nat.mod_eq_of_lt (show 4 * maxn < 2 ^ 64 by unfold mpzMaxLimbs at hmaxn_max; omega)]
                  exact h4max)
              (by framecalc using hmG)
            c0_hstraight
            let bufA := scr
            let bufB := scr + 8#64 * BitVec.ofNat 64 maxn
            let bufQ := scr + 16#64 * BitVec.ofNat 64 maxn
            let bufR := scr + 24#64 * BitVec.ofNat 64 maxn
            have hbufB : bufB = scr + BitVec.ofNat 64 (8 * maxn) := by
              simpa [bufB, Nat.one_mul] using bv64_mul_off_eq scr 8 maxn 1 hmaxn_lt rfl
            have hbufQ : bufQ = scr + BitVec.ofNat 64 (8 * (maxn + maxn)) := by
              simpa [bufQ, show 2 * maxn = maxn + maxn by omega] using
                bv64_mul_off_eq scr 16 maxn 2 hmaxn_lt rfl
            have hbufR : bufR = scr + BitVec.ofNat 64 (8 * (maxn + maxn + maxn)) := by
              simpa [bufR, show 3 * maxn = maxn + maxn + maxn by omega] using
                bv64_mul_off_eq scr 24 maxn 3 hmaxn_lt rfl
            -- Split `scrLimbs` into `4` equal `maxn`-limb buffers + `sTail`
            -- (`scrLimbs.drop (4 * maxn)`)
            have hsplitTail := array64_split2 scr scrLimbs (4 * maxn) h4max
            let scr4 := scrLimbs.take (4 * maxn)
            let sTail := scrLimbs.drop (4 * maxn)
            have hscr4Len : scr4.length = 4 * maxn := by dsimp [scr4]; rw [List.length_take]; omega
            have hsTailLen : sTail.length = scrLimbs.length - 4 * maxn := by
              dsimp [sTail]; rw [List.length_drop]
            have hsplit4 := array64_split4 scr scr4 maxn maxn maxn (by omega)
            let sA0 := scr4.take maxn
            let sB0 := (scr4.drop maxn).take maxn
            let sQ0 := (scr4.drop (maxn + maxn)).take maxn
            let sR0 := scr4.drop (maxn + maxn + maxn)
            have hsA0 : sA0.length = maxn := by dsimp [sA0]; rw [List.length_take]; omega
            have hsB0 : sB0.length = maxn := by
              dsimp [sB0]; rw [List.length_take, List.length_drop]; omega
            have hsQ0 : sQ0.length = maxn := by
              dsimp [sQ0]; rw [List.length_take, List.length_drop]; omega
            have hsR0 : sR0.length = maxn := by
              dsimp [sR0]; rw [List.length_drop]; omega
            let R_no_heap : Mem 64 → Prop :=
              array64 (scr + BitVec.ofNat 64 (8 * (4 * maxn))) sTail ⋆
                rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R
            let R_loop : Mem 64 → Prop := lcnfHeap objs ⋆ R_no_heap
            have hm_lda : (lcnfHeap objs ⋆ array64 bufA sA0 ⋆
                (array64 bufB sB0 ⋆ array64 bufQ sQ0 ⋆ array64 bufR sR0 ⋆ R_no_heap)) mJ := by
              rw [hsplitTail] at hmG
              change (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                (array64 scr scr4 ⋆ array64 (scr + BitVec.ofNat 64 (8 * (4 * maxn))) sTail) ⋆
                lcnfHeap objs ⋆ R) mJ at hmG
              rw [hsplit4, ← hbufB, ← hbufQ, ← hbufR] at hmG
              dsimp only [bufA, sA0, sB0, sQ0, sR0, R_no_heap]; framecalc using hmG
            apply bn_load_nat_call_wp Γ hLoad (dstXs := sA0) hna (by omega) hm_lda
            intro sA1 mG1 hsA1_len hsA1_val _ hmG1
            have hm_ldb : (lcnfHeap objs ⋆ array64 bufB sB0 ⋆
                (array64 bufA sA1 ⋆ array64 bufQ sQ0 ⋆ array64 bufR sR0 ⋆ R_no_heap)) mG1 := by
              framecalc using hmG1
            apply bn_load_nat_call_wp Γ hLoad (dstXs := sB0) hnb (by omega) hm_ldb
            intro sB1 mG2 hsB1_len hsB1_val _ hmG2
            have hPermBase : GcdBufPerm scr maxn bufA bufB bufQ bufR := by
              rw [hbufB, hbufQ, hbufR]; exact GcdBufPerm.base scr maxn
            -- Pre-loop `if (bn_cmp(u, na, v, nb) < 0) swap(u, v, na, nb)` join group
            let SwapPost : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop := fun stS mS =>
              match stS with
              | (na0, nb0, u0, v0, ()) =>
                ∃ a0 b0 sU0 sV0,
                  0 < a0 ∧ b0 ≤ a0 ∧ Nat.gcd a0 b0 = Nat.gcd aVal bVal ∧
                  na0 = BitVec.ofNat 64 (limbLenNat a0) ∧
                  nb0 = BitVec.ofNat 64 (limbLenNat b0) ∧
                  limbLenNat a0 ≤ maxn ∧ limbLenNat b0 ≤ maxn ∧
                  sU0.length = maxn ∧ sV0.length = maxn ∧
                  limbsVal (sU0.take (limbLenNat a0)) = a0 ∧
                  limbsVal (sV0.take (limbLenNat b0)) = b0 ∧
                  GcdBufPerm scr maxn u0 v0 bufQ bufR ∧
                  (array64 u0 sU0 ⋆ array64 v0 sV0 ⋆
                    array64 bufQ sQ0 ⋆ array64 bufR sR0 ⋆ R_loop) mS
            refine wp_join_group SwapPost ?_ ?_
            · rintro _ ⟨na0, nb0, u0, v0, ⟨⟩⟩ mS
                ⟨a0, b0, sU0, sV0, ha0Pos, hb0Le, hgcd0, hna0, hnb0, hna0Le, hnb0Le,
                 hsU0, hsV0, ha0Val, hb0Val, hPerm0, hmS⟩
              simp only [Blocks.get]
              -- Break-exit group of `while (nb > 0)` leading into `bn_nat_from_limbs(rt, u', na')`
              let BreakPost :
                  Tup Val [i64, i64, i64, i64, i64, i64] → Mem 64 → Prop := fun stB mB =>
                match stB with
                | (na', _, u', v', t0', t1', ()) =>
                  ∃ sU' sV' sT0' sT1',
                    sU'.length = maxn ∧ sV'.length = maxn ∧
                    sT0'.length = maxn ∧ sT1'.length = maxn ∧
                    na'.toNat ≤ maxn ∧
                    limbsVal (sU'.take na'.toNat) = Nat.gcd aVal bVal ∧
                    GcdBufPerm scr maxn u' v' t0' t1' ∧
                    (array64 u' sU' ⋆ array64 v' sV' ⋆
                      array64 t0' sT0' ⋆ array64 t1' sT1' ⋆ R_loop) mB
              refine wp_join_group BreakPost ?_ ?_
              · rintro _ ⟨na', nb', u', v', t0', t1', ⟨⟩⟩ mB
                  ⟨sU', sV', sT0', sT1', hsU', hsV', hsT0', hsT1', hna'Le, hTakeGcd, hPerm', hmB⟩
                simp only [Blocks.get]
                have hm_from : (rtC0Inv rt st ⋆ array64 u' sU' ⋆ lcnfHeap objs ⋆
                    (array64 v' sV' ⋆ array64 t0' sT0' ⋆ array64 t1' sT1' ⋆
                     array64 (scr + BitVec.ofNat 64 (8 * (4 * maxn))) sTail ⋆
                     cell64 (rt + 33672#64) scr ⋆
                     cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)) mB := by
                  dsimp [R_loop, R_no_heap] at hmB; framecalc using hmB
                apply bn_nat_from_limbs_call_wp Γ hFrom (bufXs := sU') (objs := objs)
                  (by omega) (Nat.le_trans hna'Le hmaxn_max) h48
                  (fun hge => by
                    have htl := limbLenNat_trimLenLoop (xs := sU') (n := na'.toNat) (by omega)
                    rw [hTakeGcd] at hge htl; change _ ∨ _; rw [← htl]; exact hg_alloc hge)
                  hm_from
                intro res st' objs' m' hmeta hrem hb' hrep_g hsmall hbig hm'
                rw [wp_ret]; rw [hTakeGcd] at hrep_g hsmall hbig
                have hm'_re :
                    (array64 u' sU' ⋆ array64 v' sV' ⋆ array64 t0' sT0' ⋆ array64 t1' sT1' ⋆
                    (array64 (scr + BitVec.ofNat 64 (8 * (4 * maxn))) sTail ⋆
                     rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
                     cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                     lcnfHeap objs' ⋆ R)) m' :=
                  sep_cast hm' (by ac_rfl)
                obtain ⟨scr4', hscr4'Len, hm4'⟩ :=
                  hPerm' sU' sV' sT0' sT1' _ m' hsU' hsV' hsT0' hsT1' hm'_re
                let scrLimbs' := scr4' ++ sTail
                have hlen_scr' : scrLimbs'.length = scrLimbs.length := by
                  dsimp [scrLimbs']; rw [List.length_append, hscr4'Len, hsTailLen]
                  exact Nat.add_sub_of_le h4max
                have hwf' := BigNumRtWf.with_state_len hwf hb' hlen_scr'
                have hjoin2 := array64_join2 scr scr4' sTail (4 * maxn) hscr4'Len
                have hm'_fin : (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' := by
                  unfold bigNumRtInv; rw [hlen_scr']
                  change (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
                    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                    array64 scr (scr4' ++ sTail) ⋆ lcnfHeap objs' ⋆ R) m'
                  rw [← hjoin2]
                  exact sep_cast hm4' (by ac_rfl)
                exact hpost res st' scrLimbs' objs' m' hmeta hrem hwf' hrep_g
                  (objs_mem_of_from_limbs hsmall hbig) hm'_fin
              · intro Jbreak hJbreak
                refine gcdWhileLoop_wp hDivMod hTrim (scr := scr)
                  (u0 := u0) (v0 := v0) (t00 := bufQ) (t10 := bufR) (na0 := na0) (nb0 := nb0)
                  (Js := (Jbreak, ())) (R := R_loop)
                  hmaxn_lt ha0Pos hb0Le hna0 hnb0 hna0Le hnb0Le hsU0 hsV0 hsQ0 hsR0
                  ha0Val hb0Val hPerm0 hmS ?_
                intro na' nb' u' v' t0' t1' sU' sV' sT0' sT1' m' hsU' hsV' hsT0' hsT1'
                  hna'Le hTakeGcd hPerm' hm'
                apply hJbreak
                exact ⟨sU', sV', sT0', sT1', hsU', hsV', hsT0', hsT1', hna'Le,
                  hTakeGcd.trans hgcd0, hPerm', hm'⟩
            · intro Jsw hJsw
              have hna_to : (BitVec.ofNat 64 na).toNat = na := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hnb_to : (BitVec.ofNat 64 nb).toNat = nb := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              apply bn_cmp_call_wp Γ hCmp (aXs := sA1) (bXs := sB1)
                (by rw [hna_to]; omega) (by rw [hnb_to]; omega) (by framecalc using hmG2)
              rw [hna_to, hnb_to, hsA1_val, hsB1_val]; c0_hstraight; c0_hstep
              · -- `aVal < bVal`: pointer swap `(na, nb, u, v) ← (nb, na, bufB, bufA)`
                have hlt_ab : aVal < bVal := Nat.lt_of_not_ge fun hge => by
                  have hcmp_f : (cmpResult64 aVal bVal).slt 0#64 = false := by
                    unfold cmpResult64; simp [show ¬ aVal < bVal by omega]; split <;> decide
                  rw [hcmp_f] at hc; exact absurd hc (by decide)
                apply hJsw
                refine ⟨bVal, aVal, sB1, sA1, Nat.pos_of_ne_zero hb0, Nat.le_of_lt hlt_ab,
                  Nat.gcd_comm bVal aVal, rfl, rfl, Nat.le_max_right na nb, Nat.le_max_left na nb,
                  by omega, by omega, hsB1_val, hsA1_val, hPermBase.swap_uv, ?_⟩
                dsimp only [Arg.val, R_loop]; framecalc using hmG2
              · -- `bVal ≤ aVal`: keep `(na, nb, bufA, bufB)`
                have hge_ab : bVal ≤ aVal := Nat.le_of_not_lt fun hlt => by
                  have hcmp_t : (cmpResult64 aVal bVal).slt 0#64 = true := by
                    unfold cmpResult64; simp [hlt]
                  rw [hcmp_t] at hc; exact absurd hc (by decide)
                apply hJsw
                refine ⟨aVal, bVal, sA1, sB1, Nat.pos_of_ne_zero ha0, hge_ab,
                  rfl, rfl, rfl, Nat.le_max_left na nb, Nat.le_max_right na nb,
                  by omega, by omega, hsA1_val, hsB1_val, hPermBase, ?_⟩
                dsimp only [Arg.val, R_loop]; framecalc using hmG2
          · intro Jmax hJmax; c0_hstraight
            by_cases hgt : na > nb
            · refine l2c_wp_jnz_true Γ (bv64_ult_ofNat_true (by omega) (by omega) hgt) ?_
              rw [wp_jump]; apply hJmax
              exact ⟨by dsimp only [vals, Arg.val, maxn, na, nb]
                        rw [Nat.max_eq_left (Nat.le_of_lt hgt)], rfl⟩
            · refine l2c_wp_jnz_false Γ (bv64_ult_ofNat_false (by omega) (by omega)
                (Nat.le_of_not_lt hgt)) ?_; rw [wp_jump]; apply hJmax
              exact ⟨by dsimp only [vals, Arg.val, maxn, na, nb]
                        rw [Nat.max_eq_right (Nat.le_of_not_lt hgt)], rfl⟩
    · intro J hJ; dsimp only; c0_hstraight
      by_cases ha0 : aVal = 0
      · have hna0 : na = 0 := by dsimp [na]; rw [ha0, limbLenNat_zero]
        refine l2c_wp_jnz_true Γ (by simp [na, hna0]) ?_; c0_hstraight
        by_cases hb0 : bVal = 0
        · have hnb0 : nb = 0 := by dsimp [nb]; rw [hb0, limbLenNat_zero]
          refine l2c_wp_jnz_true Γ (by simp [nb, hnb0]) ?_; rw [wp_ret]
          exact hpost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hwf
            (by simp [ha0, hb0, natRep]) (fun o ho => ho) hm
        · have hnb_pos : 0 < nb := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hb0)
          refine l2c_wp_jnz_false Γ (bv64_beq0_ofNat_false (by omega) hnb_pos) ?_; rw [wp_jump]
          exact hJ () m ⟨fun ⟨_, hb⟩ => hb0 hb, hm⟩
      · have hna_pos : 0 < na := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero ha0)
        refine l2c_wp_jnz_false Γ (bv64_beq0_ofNat_false (by omega) hna_pos) ?_; rw [wp_jump]
        exact hJ () m ⟨fun ⟨ha, _⟩ => ha0 ha, hm⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_expected_mask
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_base_recs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_clause_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_bin_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_deriv_steps
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivLoops
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivSrcs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas

/-!
# Verification Orchestration & Loop Helpers (`Vibesat.Proofs.XorGaussWasm.VerifyLoops`)

Pure congruence helpers (`BaseRowOk`, `baseRecsChecked_congr`, `commitStepTableOk_append`)
and WP lemmas for the two initialization/checking loops (`vg_verify_zero_gm_loop_wp`,
`vg_verify_base_ok_loop_wp`), post-check step verification (`vg_verify_steps_wp`), and
main body (`vg_verify_main_body_wp`) of `vibesat_verify_vxg1`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open Kraken.Bedrock2.Test

local macro "mkOp" code:term "," args:term : term =>
  `({ sig := _, code := $code, args := $args })

private theorem ver_vg_rd8 {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    {memBase addr : BitVec 64} {wmem : List UInt8}
    {P R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont bs}
    (hoff : addr.toNat + 1 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 wmem addr.toNat).toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
      (.var memBase, .var addr, ()) k) m :=
  wp_call_of_spec _ _ (hRd8 (memBase, addr, ()) m _ X
    ⟨wmem, P ⋆ R, hoff, hw64, by framecalc, hk⟩)

/-! ## 1. Pure Congruence & Commit-Table Helpers -/

private theorem baseRecVars_length (wmem : List UInt8) (baseOff b : Nat) :
    (baseRecVars wmem baseOff b).length = baseRecK wmem baseOff b := by
  simp [baseRecVars, baseRecK]

private theorem gotMaskSound_of_zeros {wmem : List UInt8} {baseOff gmOff nb : Nat}
    {F_cur : List (List Nat)} (hz : ∀ b < nb, rdU32At wmem (gmOff + 4 * b) = 0#32) :
    GotMaskSound wmem baseOff gmOff nb F_cur := by
  unfold GotMaskSound
  dsimp only
  intro b hb _ midx _ hlsb
  rw [hz b hb] at hlsb
  simp at hlsb

private theorem baseRecsChecked_congr {w1 w2 : List UInt8}
    {baseOff roOff nb : Nat} {F_cur : List (List Nat)}
    {curVars : Nat} {vals : List (BitVec 8)}
    (h : BaseRecsChecked w1 baseOff roOff nb F_cur curVars vals)
    (hRec : ∀ i < baseOff + 32 * nb, w2[i]? = w1[i]?)
    (hRo : ∀ b < nb, w2[roOff + b]? = w1[roOff + b]?) :
    BaseRecsChecked w2 baseOff roOff nb F_cur curVars vals := by
  intro b hb
  rcases h b hb with ⟨hwf, hk1, hkne⟩
  have heqKind : baseRecKind w2 baseOff b = baseRecKind w1 baseOff b := by
    dsimp only [baseRecKind]; rw [rdU8_congr (hRec _ (by omega))]
  have heqK : baseRecK w2 baseOff b = baseRecK w1 baseOff b := by
    dsimp only [baseRecK]; rw [rdU8_congr (hRec _ (by omega))]
  have heqRhs : baseRecRhs w2 baseOff b = baseRecRhs w1 baseOff b := by
    dsimp only [baseRecRhs]; rw [rdU8_congr (hRec _ (by omega))]
  have heqRo : rdU8 w2 (roOff + b) = rdU8 w1 (roOff + b) := rdU8_congr (hRo b hb)
  have heqV0 : rdU32At w2 (baseOff + 32 * b + 12) = rdU32At w1 (baseOff + 32 * b + 12) :=
    rdU32At_congr fun k hk => hRec _ (by omega)
  have heqVars : baseRecVars w2 baseOff b = baseRecVars w1 baseOff b := by
    dsimp only [baseRecVars]
    have hk1' : (rdU8 w2 (baseOff + 32 * b + 1)).toNat =
        (rdU8 w1 (baseOff + 32 * b + 1)).toNat := heqK
    rw [hk1']
    refine List.map_congr_left fun t ht => ?_
    simp only [List.mem_range] at ht
    rcases hwf with ⟨_, hrest⟩
    by_cases hknd1 : baseRecKind w1 baseOff b = 1
    · simp only [hknd1, ↓reduceIte] at hrest
      have hk_one : (rdU8 w1 (baseOff + 32 * b + 1)).toNat = 1 := hrest.1
      rw [hk_one] at ht
      exact congrArg BitVec.toNat (rdU32At_congr fun j hj => hRec _ (by omega))
    · simp only [hknd1, ↓reduceIte] at hrest
      have hk_le5 : (rdU8 w1 (baseOff + 32 * b + 1)).toNat ≤ 5 := by
        rcases hrest.1 with ⟨hk2, hk5⟩ | ⟨_, hk2, hk5⟩ <;>
          dsimp only [baseRecK] at hk2 hk5 <;> omega
      exact congrArg BitVec.toNat (rdU32At_congr fun j hj => hRec _ (by omega))
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [BaseRecWf] at hwf ⊢
    rw [heqKind, heqK, heqRhs, heqVars]
    rcases hwf with ⟨hrhs, hrest⟩
    refine ⟨hrhs, ?_⟩
    by_cases hknd1 : baseRecKind w1 baseOff b = 1
    · simp only [hknd1, ↓reduceIte] at hrest ⊢; rw [heqV0]; exact hrest
    · simp only [hknd1, ↓reduceIte] at hrest ⊢; exact hrest
  · intro hknd1; rw [heqKind] at hknd1; rw [heqRo, heqVars, heqRhs]; exact hk1 hknd1
  · intro hkne1; rw [heqKind] at hkne1; rw [heqRo]; exact hkne hkne1

private def BaseRowOk (wmem : List UInt8) (baseOff roOff curVars : Nat)
    (F_cur : List (List Nat)) (b : Nat) : Prop :=
  (rdU8 wmem (roOff + b)).toNat = 1 →
    1 ≤ baseRecK wmem baseOff b ∧
      baseRecK wmem baseOff b ≤ 5 ∧
        (baseRecRhs wmem baseOff b).toNat ≤ 1 ∧
          (∀ v ∈ baseRecVars wmem baseOff b, v < curVars) ∧
            XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem baseOff b)
              (baseRecRhs wmem baseOff b == 1#8)

private theorem baseRowOk_congr {w1 w2 : List UInt8}
    {baseOff roOff curVars : Nat} {F_cur : List (List Nat)} {b : Nat}
    (h : BaseRowOk w1 baseOff roOff curVars F_cur b)
    (hRec : ∀ i < baseOff + 32 * b + 32, w2[i]? = w1[i]?)
    (hRo : w2[roOff + b]? = w1[roOff + b]?) :
    BaseRowOk w2 baseOff roOff curVars F_cur b := by
  intro h1
  rw [rdU8_congr hRo] at h1
  rcases h h1 with ⟨hk1, hk5, hrhs, hvs, hsnd⟩
  have heqK : baseRecK w2 baseOff b = baseRecK w1 baseOff b := by
    dsimp only [baseRecK]; rw [rdU8_congr (hRec _ (by omega))]
  have heqRhs : baseRecRhs w2 baseOff b = baseRecRhs w1 baseOff b := by
    dsimp only [baseRecRhs]; rw [rdU8_congr (hRec _ (by omega))]
  have heqVars : baseRecVars w2 baseOff b = baseRecVars w1 baseOff b := by
    dsimp only [baseRecVars]
    have hk_eq : (rdU8 w2 (baseOff + 32 * b + 1)).toNat =
        (rdU8 w1 (baseOff + 32 * b + 1)).toNat := heqK
    rw [hk_eq]
    have hk_le5 : (rdU8 w1 (baseOff + 32 * b + 1)).toNat ≤ 5 := hk5
    refine List.map_congr_left fun t ht => ?_
    simp only [List.mem_range] at ht
    exact congrArg BitVec.toNat (rdU32At_congr fun j hj => hRec _ (by omega))
  rw [heqK, heqRhs, heqVars]
  exact ⟨hk1, hk5, hrhs, hvs, hsnd⟩

public theorem bytes_append_elim {a : BitVec 64} {bs1 bs2 : List UInt8} {m : Mem 64}
    (hle : bs1.length + bs2.length ≤ 2 ^ 64)
    (hm : (bytes a bs1 ⋆ bytes (a + BitVec.ofNat 64 bs1.length) bs2) m) :
    bytes a (bs1 ++ bs2) m := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, hmeq, _, hm1, hm2⟩
  dsimp only [bytes] at hm1 hm2 ⊢
  rw [← hmeq, ← hm1, ← hm2]
  exact List.At_append bs1 bs2 a hle

private theorem rdU8_append_left {w1 w2 : List UInt8} {off : Nat} (h : off < w1.length) :
    rdU8 (w1 ++ w2) off = rdU8 w1 off :=
  rdU8_congr (List.getElem?_append_left h)

private theorem rdU16At_append_left {w1 w2 : List UInt8} {off : Nat}
    (h : off + 2 ≤ w1.length) :
    rdU16At (w1 ++ w2) off = rdU16At w1 off :=
  rdU16At_congr fun k hk => List.getElem?_append_left (by omega)

private theorem rdU32At_append_left {w1 w2 : List UInt8} {off : Nat}
    (h : off + 4 ≤ w1.length) :
    rdU32At (w1 ++ w2) off = rdU32At w1 off :=
  rdU32At_congr fun k hk => List.getElem?_append_left (by omega)

public theorem commitStepTableOk_append {w1 w2 : List UInt8}
    {memCap off nSteps : Nat} {F_cur : List (List Nat)} {curVars : Nat}
    (hlen : (w1 ++ w2).length = memCap) (hmem : w1.length ≤ memCap)
    (h : CommitStepTableOk w1 w1.length off nSteps F_cur curVars) :
    CommitStepTableOk (w1 ++ w2) memCap off nSteps F_cur curVars := by
  rcases h with ⟨_, hso, hsteps⟩
  refine ⟨hlen, Nat.le_trans hso hmem, fun s hs => ?_⟩
  rcases hsteps s hs with ⟨houtK, hrhs, hscEnd, hpair, hlt, hsnd⟩
  have hsc_lt : (rdU32At (w1 ++ w2) (off + 4 * s)).toNat =
      (rdU32At w1 (off + 4 * s)).toNat :=
    congrArg BitVec.toNat (rdU32At_append_left (by omega))
  dsimp only
  rw [hsc_lt]
  have hnSrcs_eq : (rdU16At (w1 ++ w2) ((rdU32At w1 (off + 4 * s)).toNat + 4)).toNat =
      (rdU16At w1 ((rdU32At w1 (off + 4 * s)).toNat + 4)).toNat :=
    congrArg BitVec.toNat (rdU16At_append_left (by omega))
  have houtK_eq : derivStepOutK (w1 ++ w2) (rdU32At w1 (off + 4 * s)).toNat =
      derivStepOutK w1 (rdU32At w1 (off + 4 * s)).toNat := by
    dsimp only [derivStepOutK]; rw [rdU8_append_left (by omega)]
  have hrhs_eq : derivStepRhs (w1 ++ w2) (rdU32At w1 (off + 4 * s)).toNat =
      derivStepRhs w1 (rdU32At w1 (off + 4 * s)).toNat := by
    dsimp only [derivStepRhs]; rw [rdU8_append_left (by omega)]
  have hovs_eq : derivStepOutVars (w1 ++ w2) (rdU32At w1 (off + 4 * s)).toNat =
      derivStepOutVars w1 (rdU32At w1 (off + 4 * s)).toNat := by
    dsimp only [derivStepOutVars]
    rw [hnSrcs_eq, rdU8_append_left (by omega)]
    refine List.map_congr_left fun j hj => ?_
    simp only [List.mem_range] at hj
    dsimp only [derivStepOutK] at hscEnd
    exact congrArg BitVec.toNat (rdU32At_append_left (by omega))
  rw [hnSrcs_eq, houtK_eq, hrhs_eq, hovs_eq]
  exact ⟨houtK, hrhs, Nat.le_trans hscEnd hmem, hpair, hlt, hsnd⟩

private theorem xorRowPool_to_commitStepTableOk {wmem : List UInt8}
    {memBytes memCap outOff outLen nb ns baseOff roOff soOff outEnd curVars : Nat}
    {F_cur : List (List Nat)}
    (hwLen : wmem.length = memCap) (hbytesCap : memBytes ≤ memCap)
    (hLay : Vxg1Layout wmem memBytes memCap outOff outLen)
    (hnb_eq : nb = vxgNBase wmem outOff) (hns_eq : ns = vxgNSteps wmem outOff)
    (houtEnd_eq : outEnd = outOff + outLen)
    (hsoOff_eq : soOff = vxgStepOffOff outOff outLen nb ns)
    (hPool : XorRowPoolInv wmem baseOff roOff soOff outEnd curVars nb ns F_cur) :
    CommitStepTableOk wmem memCap soOff ns F_cur curVars := by
  have hsc_in := hLay.sc_in_bytes
  have htq : soOff + 4 * ns ≤ memBytes := by
    rw [hsoOff_eq]
    dsimp only [vxgTqOff] at hsc_in
    rw [← hnb_eq, ← hns_eq] at hsc_in
    omega
  refine ⟨hwLen, Nat.le_trans htq hbytesCap, fun s hs => ?_⟩
  have hDs := (hPool.2 s hs).2
  dsimp only [DerivStepSound, derivStepOutVars] at hDs ⊢
  rcases hDs with ⟨_, _, hok, hrhs, hscEnd, hpair, hlt, hsnd⟩
  have houtCap : outEnd ≤ memCap := Nat.le_trans (by rw [houtEnd_eq]; exact hLay.out_in_bytes)
    hbytesCap
  exact ⟨hok, hrhs, Nat.le_trans hscEnd houtCap, hpair, hlt, hsnd⟩

/-! ## 2. Zero-Mask Loop & Base-Row Check Loop -/

@[expose] public def vgVerifyZeroGmLoopExpr (gmPtr : BitVec 64) (nb : Nat)
    (after : Expr Val Cont [i32, i64, i32]) : Expr Val Cont [i32, i64, i32] :=
  .group (fun Js =>
    .cons (fun (p_63 : Tup Val [i64]) =>
      .let_ (mkOp (.cmp .ult i64 .bool rfl),
          (.var p_63.fst, .var (BitVec.ofNat 64 nb), ())) fun p_64 =>
      .jnz (.var p_64.fst)
        (.let_ (mkOp (.mul i64), (.var p_63.fst, .imm 4#64, ())) fun p =>
         .let_ (mkOp (.add i64), (.var gmPtr, .var p.fst, ())) fun p =>
         .store (t := i32) (.imm 0#32) (.var p.fst)
           (.let_ (mkOp (.add i64), (.var p_63.fst, .imm 1#64, ())) fun p =>
            .jump Js.fst (.var p.fst, ())))
        after) .nil) fun Js => .jump Js.fst (.imm 0#64, ())

private theorem vg_verify_zero_gm_loop_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 : List UInt8}
    {memBase gmPtr : BitVec 64} {memCap gmOff roOff nb : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {after : Expr Val Cont [i32, i64, i32]} {Q : Post [i32, i64, i32]} {X : XPost}
    (_hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwLen : wmem0.length = memCap) (hw64 : memCap < 2 ^ 64)
    (hgmPtr : gmPtr = memBase + BitVec.ofNat 64 gmOff)
    (hgmRo : gmOff + 4 * nb = roOff) (hroCap : roOff ≤ memCap)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ R) m)
    (hAfter : ∀ wmem1 m1,
      wmem1.length = memCap →
      (∀ i < gmOff, wmem1[i]? = wmem0[i]?) →
      (∀ i, roOff ≤ i → wmem1[i]? = wmem0[i]?) →
      (∀ b < nb, rdU32At wmem1 (gmOff + 4 * b) = 0#32) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1 →
      wp Γ Q X after m1) :
    wp Γ Q X (vgVerifyZeroGmLoopExpr gmPtr nb after) m := by
  subst hgmPtr
  let St : Type := Nat × List UInt8
  unfold vgVerifyZeroGmLoopExpr
  fwhile (proj := fun st : St => (BitVec.ofNat 64 st.1, ()))
    (μ := fun st : St => nb - st.1)
    (inv := fun st : St =>
      st.1 ≤ nb ∧ st.2.length = memCap ∧
      (∀ i < gmOff, st.2[i]? = wmem0[i]?) ∧
      (∀ i, roOff ≤ i → st.2[i]? = wmem0[i]?) ∧
      (∀ b < st.1, rdU32At st.2 (gmOff + 4 * b) = 0#32))
    (mem := fun st : St => SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase st.2)
    (R := R)
  · rename_i Js hJs
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJs (0, wmem0) m
          ⟨Nat.zero_le _, hwLen, fun _ _ => rfl, fun _ _ => rfl,
            fun _ hb => absurd hb (Nat.not_lt_zero _)⟩ hm
  · rename_i Js st m' hInv hm' ih
    rcases st with ⟨j, wmemCur⟩
    rcases hInv with ⟨hjLe, hwCurLen, hwPre, hwPost, hz⟩
    dsimp only at hjLe hwCurLen hwPre hwPost hz hm' ⊢
    have hm'_fold : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemCur ⋆ R) m' := by
      framecalc
    have hj64 : j < 2 ^ 64 := by omega
    have hnb64 : nb < 2 ^ 64 := by omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hnb64] at hc
          have hfit : gmOff + 4 * j + 4 ≤ wmemCur.length := by rw [hwCurLen]; omega
          have haddr : memBase + BitVec.ofNat 64 gmOff + BitVec.ofNat 64 j * 4#64 =
              memBase + BitVec.ofNat 64 (gmOff + 4 * j) := by
            apply BitVec.eq_of_toNat_eq; bv_omega
          have hmCurF : (wasmMemBytes memBase wmemCur ⋆
              (SearchPrepMem hp h ext vs ⋆ R)) m' := by framecalc using hm'_fold
          obtain ⟨hsok, hmSt, hwNextLen, hwNextPre, hwNextPost, hrd0⟩ :=
            store_bytes_u32_deriv (off := gmOff + 4 * j) (m := m') 0#32 hfit (by omega) hmCurF
          let wmemNext := wmemCur.take (gmOff + 4 * j) ++
            [UInt8.ofNat ((0#32 : BitVec 32).toNat % 256),
             UInt8.ofNat ((0#32 : BitVec 32).toNat >>> 8 % 256),
             UInt8.ofNat ((0#32 : BitVec 32).toNat >>> 16 % 256),
             UInt8.ofNat ((0#32 : BitVec 32).toNat >>> 24 % 256)] ++
            wmemCur.drop (gmOff + 4 * j + 4)
          rw [haddr, wp_store]
          refine ⟨hsok, ?_⟩
          have hwNextLen' : wmemNext.length = memCap := hwNextLen.trans hwCurLen
          have hwNextPre' : ∀ i < gmOff, wmemNext[i]? = wmem0[i]? := fun i hi =>
            (hwNextPre i (by omega)).trans (hwPre i hi)
          have hwNextPost' : ∀ i, roOff ≤ i → wmemNext[i]? = wmem0[i]? := fun i hi => by
            by_cases hicap : i < wmemCur.length
            · exact (hwNextPost i (by omega) hicap).trans (hwPost i hi)
            · have hn1 : wmemNext[i]? = none := List.getElem?_eq_none (by omega)
              have hn0 : wmem0[i]? = none := List.getElem?_eq_none (by omega)
              rw [hn1, hn0]
          have hzNext : ∀ b < j + 1, rdU32At wmemNext (gmOff + 4 * b) = 0#32 := by
            intro b hb
            by_cases hlt : b < j
            · rw [rdU32At_congr fun k hk => hwNextPre _ (by omega)]
              exact hz b hlt
            · have hbeq : b = j := by omega
              subst hbeq; exact hrd0
          let mNext := storeMem m' i32 (memBase + BitVec.ofNat 64 (gmOff + 4 * j)) 0#32
          have hmNext : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemNext ⋆ R) mNext := by
            dsimp only [wmemNext, mNext]; framecalc using hmSt
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [bv64_add_nat_eq, show (1#64 : BitVec 64).toNat = 1 from rfl]
              exact ih (j + 1, wmemNext) mNext (by dsimp only; omega)
                ⟨by omega, hwNextLen', hwNextPre', hwNextPost', hzNext⟩ hmNext
      · ftactic =>
          rw [Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hnb64] at hc
          have hjEq : j = nb := by omega
          subst hjEq
          exact hAfter wmemCur m' hwCurLen hwPre hwPost hz hm'_fold

@[expose] public def vgVerifyBaseOkLoopExpr (memBase basePtr gmPtr roPtr : BitVec 64) (nb : Nat)
    (after : Expr Val Cont [i32, i64, i32]) : Expr Val Cont [i32, i64, i32] :=
  .group (fun Js =>
    .cons (fun (p_68 : Tup Val [i64]) =>
      .let_ (mkOp (.cmp .ult i64 .bool rfl),
          (.var p_68.fst, .var (BitVec.ofNat 64 nb), ())) fun p_69 =>
      .jnz (.var p_69.fst)
        (.let_ (mkOp (.mul i64), (.var p_68.fst, .imm 32#64, ())) fun p_70 =>
         .let_ (mkOp (.add i64), (.var basePtr, .var p_70.fst, ())) fun p_71 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
           (.var memBase, .var p_71.fst, ()) fun p_72 =>
         .group (fun _Js_1 =>
           .cons (fun (_ : Tup Val []) =>
             .let_ (mkOp (.add i64), (.var p_68.fst, .imm 1#64, ())) fun p =>
             .jump Js.fst (.var p.fst, ())) .nil) fun Js =>
         .group (fun _Js_1 =>
           .cons (fun (_ : Tup Val []) =>
             .let_ (mkOp (.add i64), (.var p_71.fst, .imm 1#64, ())) fun p_74 =>
             .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
               (.var memBase, .var p_74.fst, ()) fun p_75 =>
             .let_ (mkOp (.add i64), (.var p_71.fst, .imm 2#64, ())) fun p_76 =>
             .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
               (.var memBase, .var p_76.fst, ()) fun p =>
             .let_ (mkOp (.mul i64), (.var p_68.fst, .imm 4#64, ())) fun p_77 =>
             .let_ (mkOp (.add i64), (.var gmPtr, .var p_77.fst, ())) fun p_78 =>
             .load i32 (.var p_78.fst) fun ld =>
             .call (as := [i32, i32]) (bs := [i32]) "vg_expected_mask"
               (.var p_75.fst, .var p.fst, ()) fun p =>
             .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var ld, .var p.fst, ())) fun p =>
             .jnz (.var p.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
               (.let_ (mkOp (.add i64), (.var roPtr, .var p_68.fst, ())) fun p =>
                .let_ (mkOp (.trunc 32 8), (.imm 1#32, ())) fun p_79 =>
                .store (t := i8) (.var p_79.fst) (.var p.fst) (.jump Js.fst ())))
           .nil) fun Js_1 =>
         .let_ (mkOp (.cmp .eq i32 .bool rfl), (.var p_72.fst, .imm 2#32, ())) fun p =>
         .jnz (.var p.fst) (.jump Js_1.fst ())
           (.let_ (mkOp (.cmp .eq i32 .bool rfl), (.var p_72.fst, .imm 3#32, ())) fun p =>
            .jnz (.var p.fst) (.jump Js_1.fst ()) (.jump Js.fst ())))
        after) .nil) fun Js => .jump Js.fst (.imm 0#64, ())

private theorem vg_verify_base_ok_loop_wp {Γ : Env}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hExp : Γ.Has "vg_expected_mask" vgExpectedMaskSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmemInit : List UInt8}
    {memBase basePtr gmPtr roPtr : BitVec 64} {memCap baseOff gmOff roOff nb : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {after : Expr Val Cont [i32, i64, i32]} {Q : Post [i32, i64, i32]} {X : XPost}
    (_hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwLen : wmemInit.length = memCap) (hw64 : memCap < 2 ^ 64)
    (hbasePtr : basePtr = BitVec.ofNat 64 baseOff)
    (hgmPtr : gmPtr = memBase + BitVec.ofNat 64 gmOff)
    (hroPtr : roPtr = memBase + BitVec.ofNat 64 roOff)
    (hbaseGm : baseOff + 32 * nb ≤ gmOff) (hgmRo : gmOff + 4 * nb = roOff)
    (hroCap : roOff + nb ≤ memCap)
    (hRecs : BaseRecsChecked wmemInit baseOff roOff nb F_cur h.cur_vars.toNat vs.values)
    (hGot : GotMaskSound wmemInit baseOff gmOff nb F_cur)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = memCap →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, 0#64, 0#32, ()) m')
    (hAfter : ∀ wmem1 m1,
      wmem1.length = memCap →
      (∀ i < roOff, wmem1[i]? = wmemInit[i]?) →
      (∀ i, roOff + nb ≤ i → i < memCap → wmem1[i]? = wmemInit[i]?) →
      (∀ b < nb, BaseRowOk wmem1 baseOff roOff h.cur_vars.toNat F_cur b) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1 →
      wp Γ Q X after m1) :
    wp Γ Q X (vgVerifyBaseOkLoopExpr memBase basePtr gmPtr roPtr nb after) m := by
  subst hbasePtr; subst hgmPtr; subst hroPtr
  let St : Type := Nat × List UInt8
  unfold vgVerifyBaseOkLoopExpr
  fwhile (proj := fun st : St => (BitVec.ofNat 64 st.1, ()))
    (μ := fun st : St => nb - st.1)
    (inv := fun st : St =>
      st.1 ≤ nb ∧ st.2.length = memCap ∧
      (∀ i < roOff, st.2[i]? = wmemInit[i]?) ∧
      (∀ i, roOff + st.1 ≤ i → i < memCap → st.2[i]? = wmemInit[i]?) ∧
      (∀ b0 < st.1, BaseRowOk st.2 baseOff roOff h.cur_vars.toNat F_cur b0))
    (mem := fun st : St => SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase st.2)
    (R := R)
  · rename_i Js hJs
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJs (0, wmemInit) m
          ⟨Nat.zero_le _, hwLen, fun _ _ => rfl, fun _ _ _ => rfl,
            fun _ hb => absurd hb (Nat.not_lt_zero _)⟩ hm
  · rename_i Js st m' hInv hm' ih
    rcases st with ⟨b, wmemCur⟩
    rcases hInv with ⟨hbLe, hwCurLen, hwPre, hwPost, hRows⟩
    dsimp only at hbLe hwCurLen hwPre hwPost hRows hm' ⊢
    have hm'_fold : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemCur ⋆ R) m' := by
      framecalc
    have hb64 : b < 2 ^ 64 := by omega
    have hnb64 : nb < 2 ^ 64 := by omega
    have hwCur64 : wmemCur.length < 2 ^ 64 := hwCurLen ▸ hw64
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hnb64] at hc
          have hbLt : b < nb := hc
          have haddr0 : BitVec.ofNat 64 baseOff + BitVec.ofNat 64 b * 32#64 =
              BitVec.ofNat 64 (baseOff + 32 * b) := by
            apply BitVec.eq_of_toNat_eq; bv_omega
          have hrecLt : baseOff + 32 * b + 32 ≤ wmemCur.length := by rw [hwCurLen]; omega
          rw [haddr0]
          refine ver_vg_rd8 hRd8
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            hwCur64 hm'_fold ?_
          refine FC.Ext.wp_join0 (fun m_ => ∃ wmemNext, wmemNext.length = memCap ∧
              (∀ i < roOff, wmemNext[i]? = wmemInit[i]?) ∧
              (∀ i, roOff + (b + 1) ≤ i → i < memCap → wmemNext[i]? = wmemInit[i]?) ∧
              (∀ b0 < b + 1, BaseRowOk wmemNext baseOff roOff h.cur_vars.toNat F_cur b0) ∧
              (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemNext ⋆ R) m_)
              ?_ fun JsNext hJsNext => ?_
          · rintro _ m_ ⟨wmemNext, hwNLen, hwNPre, hwNPost, hRowsN, hmNext⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [bv64_add_nat_eq, show (1#64 : BitVec 64).toNat = 1 from rfl]
                exact ih (b + 1, wmemNext) m_ (by dsimp only; omega)
                  ⟨by omega, hwNLen, hwNPre, hwNPost, hRowsN⟩ hmNext
          · refine FC.Ext.wp_join0 (fun m_ => m' = m_ ∧
                (baseRecKind wmemInit baseOff b = 2 ∨ baseRecKind wmemInit baseOff b = 3))
                ?_ fun JsChk hJsChk => ?_
            · rintro _ m_ ⟨rfl, hkind⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [bv64_add_nat_eq, show (1#64 : BitVec 64).toNat = 1 from rfl]
                  refine ver_vg_rd8 hRd8
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                    hwCur64 hm'_fold ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [bv64_add_nat_eq, show (2#64 : BitVec 64).toNat = 2 from rfl]
                      refine ver_vg_rd8 hRd8
                        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                        hwCur64 hm'_fold ?_
                      have hgmAddr : memBase + BitVec.ofNat 64 gmOff +
                          BitVec.ofNat 64 b * 4#64 =
                          memBase + BitVec.ofNat 64 (gmOff + 4 * b) := by
                        apply BitVec.eq_of_toNat_eq; bv_omega
                      have hgmFit : gmOff + 4 * b + 4 ≤ wmemCur.length := by rw [hwCurLen]; omega
                      have hld := load_wmem_u32_at hgmFit hwCur64 rfl (m := m')
                        (by framecalc using hm'_fold :
                          (wasmMemBytes memBase wmemCur ⋆
                            (SearchPrepMem hp h ext vs ⋆ R)) m')
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rw [hgmAddr]
                          refine ⟨rdU32At wmemCur (gmOff + 4 * b), hld, ?_⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_call_of_spec _ _ (hExp _ m' _ X ?_)
                              dsimp only [vgExpectedMaskSpec]
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hFail wmemCur m' hwCurLen hm'_fold
                                · ftactic =>
                                    have hmaskEq := hc
                                    have hroAddr : memBase + BitVec.ofNat 64 roOff +
                                        BitVec.ofNat 64 b =
                                        memBase + BitVec.ofNat 64 (roOff + b) := by
                                      rw [bv64_add_base_eq, BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
                                    have hro64 : roOff + b < 2 ^ 64 := by omega
                                    have hoff_toNat :
                                        (BitVec.ofNat 64 (roOff + b)).toNat = roOff + b := by
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hro64]
                                    have hroFit :
                                        (BitVec.ofNat 64 (roOff + b)).toNat + 1 ≤
                                          wmemCur.length := by
                                      rw [hoff_toNat, hwCurLen]; omega
                                    obtain ⟨hsok, hmSt⟩ := store_bytes_u8_bv (base := memBase)
                                      (off := BitVec.ofNat 64 (roOff + b)) (bs := wmemCur)
                                      (m := m') 1#8 hroFit (by omega)
                                      (by dsimp only [wasmMemBytes] at hm'_fold
                                          framecalc using hm'_fold :
                                        (bytes memBase wmemCur ⋆
                                          (SearchPrepMem hp h ext vs ⋆ R)) m')
                                    rw [hroAddr, wp_store]
                                    refine ⟨hsok, ?_⟩
                                    let wmemNext :=
                                      wmemCur.take (roOff + b) ++ [UInt8.ofBitVec 1#8] ++
                                        wmemCur.drop (roOff + b + 1)
                                    have hspFit : (roOff + b) + [UInt8.ofBitVec 1#8].length ≤
                                        wmemCur.length := by
                                      rw [hwCurLen]; dsimp; omega
                                    have hwNextLen : wmemNext.length = memCap :=
                                      (list_splice_length hspFit).trans hwCurLen
                                    have hwNextPre :
                                        ∀ i < roOff, wmemNext[i]? = wmemInit[i]? := fun i hi => by
                                      dsimp only [wmemNext]
                                      rw [show roOff + b + 1 =
                                          (roOff + b) + [UInt8.ofBitVec 1#8].length from rfl,
                                        list_splice_getElem?_outside hspFit
                                          (by rw [hwCurLen]; omega) (Or.inl (by omega))]
                                      exact hwPre i hi
                                    have hwNextPost : ∀ i, roOff + (b + 1) ≤ i → i < memCap →
                                        wmemNext[i]? = wmemInit[i]? := fun i hi hcap => by
                                      dsimp only [wmemNext]
                                      rw [show roOff + b + 1 =
                                          (roOff + b) + [UInt8.ofBitVec 1#8].length from rfl,
                                        list_splice_getElem?_outside hspFit
                                          (by rw [hwCurLen]; omega) (Or.inr (by dsimp; omega))]
                                      exact hwPost i (by omega) hcap
                                    have hmNext :
                                        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemNext ⋆
                                          R)
                                          (storeMem m' i8 (memBase + BitVec.ofNat 64 (roOff + b))
                                            1#8) := by
                                      dsimp only [wasmMemBytes, wmemNext]
                                      rw [hoff_toNat] at hmSt
                                      framecalc using hmSt
                                    have hRowB : BaseRowOk wmemNext baseOff roOff
                                        h.cur_vars.toNat F_cur b := by
                                      intro _
                                      rcases (hRecs b hbLt).1 with ⟨hrhs, hwfRest⟩
                                      have hk1 : baseRecKind wmemInit baseOff b ≠ 1 := by omega
                                      simp only [hk1, ↓reduceIte] at hwfRest
                                      rcases hwfRest with ⟨hkKind, _, hvsLt⟩
                                      have hk2 : 2 ≤ baseRecK wmemInit baseOff b := by
                                        rcases hkKind with ⟨_, h0⟩ | ⟨_, h0, _⟩ <;> omega
                                      have hk5 : baseRecK wmemInit baseOff b ≤ 5 := by
                                        rcases hkKind with ⟨_, h0⟩ | ⟨_, _, h0⟩ <;> omega
                                      have heqK : (rdU8 wmemCur (baseOff + 32 * b + 1)).toNat =
                                          baseRecK wmemInit baseOff b := by
                                        dsimp only [baseRecK]
                                        rw [rdU8_congr (hwPre _ (by omega))]
                                      have heqRhs : (rdU8 wmemCur (baseOff + 32 * b + 2)).toNat =
                                          (baseRecRhs wmemInit baseOff b).toNat := by
                                        dsimp only [baseRecRhs]
                                        rw [rdU8_congr (hwPre _ (by omega)), BitVec.toNat_ofNat]
                                        exact (Nat.mod_eq_of_lt (rdU8 _ _).toBitVec.isLt).symm
                                      have heqGm : rdU32At wmemCur (gmOff + 4 * b) =
                                          rdU32At wmemInit (gmOff + 4 * b) :=
                                        rdU32At_congr fun k hk => hwPre _ (by omega)
                                      rw [Nat.mod_eq_of_lt
                                        (by omega : baseOff + 32 * b + 1 < 2 ^ 64),
                                        Nat.mod_eq_of_lt (by omega : baseOff + 32 * b + 2 < 2 ^ 64)]
                                        at hmaskEq
                                      rw [heqK, heqRhs, heqGm] at hmaskEq
                                      have hgmAnd : rdU32At wmemInit (gmOff + 4 * b) &&&
                                          vgExpectedMask
                                            (BitVec.ofNat 32 (baseRecK wmemInit baseOff b))
                                            (BitVec.ofNat 32
                                              (baseRecRhs wmemInit baseOff b).toNat) =
                                          vgExpectedMask
                                            (BitVec.ofNat 32 (baseRecK wmemInit baseOff b))
                                            (BitVec.ofNat 32
                                              (baseRecRhs wmemInit baseOff b).toNat) := by
                                        rw [← hmaskEq, BitVec.and_self]
                                      have hsndInit : XorVarsSound (cnfOfClauses F_cur)
                                          (baseRecVars wmemInit baseOff b)
                                          (baseRecRhs wmemInit baseOff b == 1#8) :=
                                        xorVarsSound_of_gotMask hk2 hk5
                                          (baseRecVars_length wmemInit baseOff b) hrhs hgmAnd
                                          (fun midx hmidx hlsb =>
                                            (hGot b hbLt hkind midx hmidx hlsb).2)
                                      have heqK2 : baseRecK wmemNext baseOff b =
                                          baseRecK wmemInit baseOff b := by
                                        dsimp only [baseRecK]
                                        rw [rdU8_congr (hwNextPre _ (by omega))]
                                      have heqRhs2 : baseRecRhs wmemNext baseOff b =
                                          baseRecRhs wmemInit baseOff b := by
                                        dsimp only [baseRecRhs]
                                        rw [rdU8_congr (hwNextPre _ (by omega))]
                                      have heqVars2 : baseRecVars wmemNext baseOff b =
                                          baseRecVars wmemInit baseOff b := by
                                        dsimp only [baseRecVars]
                                        have hk_eq : (rdU8 wmemNext (baseOff + 32 * b + 1)).toNat =
                                            (rdU8 wmemInit (baseOff + 32 * b + 1)).toNat := heqK2
                                        rw [hk_eq]
                                        have hk_le5' :
                                            (rdU8 wmemInit (baseOff + 32 * b + 1)).toNat ≤ 5 := hk5
                                        refine List.map_congr_left fun t ht => ?_
                                        simp only [List.mem_range] at ht
                                        exact congrArg BitVec.toNat
                                          (rdU32At_congr fun j hj => hwNextPre _ (by omega))
                                      rw [heqK2, heqRhs2, heqVars2]
                                      exact ⟨Nat.le_trans (by decide : 1 ≤ 2) hk2, hk5, hrhs,
                                        fun v hv => (hvsLt v hv).1, hsndInit⟩
                                    have hRowsNext : ∀ b0 < b + 1, BaseRowOk wmemNext baseOff roOff
                                        h.cur_vars.toNat F_cur b0 := by
                                      intro b0 hb0
                                      by_cases hlt : b0 < b
                                      · exact baseRowOk_congr (hRows b0 hlt)
                                          (fun i hi => by
                                            dsimp only [wmemNext]
                                            exact list_splice_getElem?_outside hspFit
                                              (by rw [hwCurLen]; omega) (Or.inl (by omega)))
                                          (by
                                            dsimp only [wmemNext]
                                            exact list_splice_getElem?_outside hspFit
                                              (by rw [hwCurLen]; omega) (Or.inl (by omega)))
                                      · have heq : b0 = b := by omega
                                        subst heq; exact hRowB
                                    exact hJsNext _ ⟨wmemNext, hwNextLen, hwNextPre, hwNextPost,
                                        hRowsNext, hmNext⟩
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have hk2 : baseRecKind wmemInit baseOff b = 2 := by
                      have heq := congrArg BitVec.toNat hc
                      have hk8 : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 256 :=
                        (rdU8 _ _).toBitVec.isLt
                      dsimp only [baseRecKind]
                      rw [← rdU8_congr (hwPre _ (by omega))]
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega :
                        baseOff + 32 * b < 2 ^ 64)] at heq
                      have hklt : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 2 ^ 32 :=
                        Nat.lt_trans hk8 (by decide : 256 < 2 ^ 32)
                      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] using heq
                    exact ⟨rfl, Or.inl hk2⟩
                · ftactic =>
                    rename_i hk2_ne
                    have hk3 : baseRecKind wmemInit baseOff b = 3 := by
                      have heq := congrArg BitVec.toNat hc
                      have hk8 : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 256 :=
                        (rdU8 _ _).toBitVec.isLt
                      dsimp only [baseRecKind]
                      rw [← rdU8_congr (hwPre _ (by omega))]
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega :
                        baseOff + 32 * b < 2 ^ 64)] at heq
                      have hklt : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 2 ^ 32 :=
                        Nat.lt_trans hk8 (by decide : 256 < 2 ^ 32)
                      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] using heq
                    exact ⟨rfl, Or.inr hk3⟩
                · ftactic =>
                    rename_i hk2_ne
                    have hk3_ne := hc
                    have hk2ne : baseRecKind wmemInit baseOff b ≠ 2 := by
                      intro hk2
                      apply hk2_ne; apply BitVec.eq_of_toNat_eq
                      have hk8 : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 256 :=
                        (rdU8 _ _).toBitVec.isLt
                      dsimp only [baseRecKind] at hk2
                      rw [rdU8_congr (hwPre _ (by omega)), BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : baseOff + 32 * b < 2 ^ 64)]
                      have hklt : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 2 ^ 32 :=
                        Nat.lt_trans hk8 (by decide : 256 < 2 ^ 32)
                      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] using hk2
                    have hk3ne : baseRecKind wmemInit baseOff b ≠ 3 := by
                      intro hk3
                      apply hk3_ne; apply BitVec.eq_of_toNat_eq
                      have hk8 : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 256 :=
                        (rdU8 _ _).toBitVec.isLt
                      dsimp only [baseRecKind] at hk3
                      rw [rdU8_congr (hwPre _ (by omega)), BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : baseOff + 32 * b < 2 ^ 64)]
                      have hklt : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 2 ^ 32 :=
                        Nat.lt_trans hk8 (by decide : 256 < 2 ^ 32)
                      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] using hk3
                    have hRowB : BaseRowOk wmemCur baseOff roOff h.cur_vars.toNat F_cur b := by
                      intro h1
                      rcases hRecs b hbLt with ⟨hwf, hRec1, hRecNe⟩
                      by_cases hk1 : baseRecKind wmemInit baseOff b = 1
                      · rcases hwf with ⟨hrhs, hwf1⟩
                        simp only [hk1, ↓reduceIte] at hwf1
                        rcases hwf1 with ⟨hk_eq1, hv0, _⟩
                        have hsnd1 := (hRec1 hk1).2
                        have hvs_eq : baseRecVars wmemInit baseOff b =
                            [(rdU32At wmemInit (baseOff + 32 * b + 12)).toNat] := by
                          dsimp only [baseRecVars]; dsimp only [baseRecK] at hk_eq1
                          rw [hk_eq1, List.range_succ, List.range_zero]; simp
                        have hokInit :
                            BaseRowOk wmemInit baseOff roOff h.cur_vars.toNat F_cur b :=
                          fun _ => by
                            refine ⟨by omega, by omega, hrhs, ?_, hsnd1⟩
                            rw [hvs_eq]; intro v hv
                            simp only [List.mem_singleton] at hv; subst hv; exact hv0
                        have hro_eq := hwPost (roOff + b) (by omega) (by omega)
                        exact baseRowOk_congr hokInit (fun i hi => hwPre i (by omega)) hro_eq h1
                      · have hz0 := hRecNe hk1
                        have hro_eq := hwPost (roOff + b) (by omega) (by omega)
                        rw [rdU8_congr hro_eq] at h1
                        omega
                    have hRowsNext :
                        ∀ b0 < b + 1, BaseRowOk wmemCur baseOff roOff h.cur_vars.toNat F_cur b0 :=
                      fun b0 hb0 => if hlt : b0 < b then hRows b0 hlt else by
                        have heq : b0 = b := by omega
                        subst heq; exact hRowB
                    exact ⟨wmemCur, hwCurLen, hwPre, fun i hi hcap => hwPost i (by omega) hcap,
                        hRowsNext, hm'_fold⟩
      · ftactic =>
          rw [Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hnb64] at hc
          have hbEq : b = nb := by omega
          subst hbEq
          exact hAfter wmemCur m' hwCurLen hwPre hwPost hRows hm'_fold

/-! ## 3. Verification Tail & Main Body -/

private theorem vg_verify_steps_wp {Γ : Env}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hExp : Γ.Has "vg_expected_mask" vgExpectedMaskSpec)
    (hDeriv : Γ.Has "vg_check_deriv_steps" vgCheckDerivStepsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem4 : List UInt8}
    {memBase memBytes outOff memCap : BitVec 64} {outLen flags : BitVec 32}
    {nb nc nbev ns outEnd baseOff gmOff roOff soOff : Nat}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hm4Len : wmem4.length = memCap.toNat) (hBytesCap : memBytes.toNat ≤ memCap.toNat)
    (hBytes32 : memBytes.toNat < 2 ^ 32) (hCap32 : memCap.toNat < 2 ^ 32)
    (houtLen32 : 32 ≤ outLen.toNat) (houtIn : outOff.toNat + outLen.toNat ≤ memBytes.toNat)
    (hMagic : rdU32At wmem0 outOff.toNat = vxgMagic)
    (hVer : rdU16At wmem0 (outOff.toNat + 4) = 1#32)
    (hNb : (rdU32At wmem0 (outOff.toNat + 8)).toNat = nb)
    (hNc : (rdU32At wmem0 (outOff.toNat + 12)).toNat = nc)
    (hNbev : (rdU32At wmem0 (outOff.toNat + 16)).toNat = nbev)
    (hNs : (rdU32At wmem0 (outOff.toNat + 20)).toNat = ns)
    (hTotB : (rdU32At wmem0 (outOff.toNat + 24)).toNat = outLen.toNat)
    (hns32 : ns < 2 ^ 32) (hhdr_le : vxgStepsOff outOff.toNat nb nc nbev ≤ outEnd)
    (houtEnd_eq : outEnd = outOff.toNat + outLen.toNat)
    (hbaseOff_eq : baseOff = vxgBaseOff outOff.toNat)
    (hgmOff_eq : gmOff = vxgScBase outOff.toNat outLen.toNat)
    (hroOff_eq : roOff = vxgRowOkOff outOff.toNat outLen.toNat nb)
    (hsoOff_eq : soOff = vxgStepOffOff outOff.toNat outLen.toNat nb ns)
    (hsc_in : vxgTqOff outOff.toNat outLen.toNat nb ns + 64 ≤ memBytes.toNat)
    (houtGm : outEnd ≤ gmOff)
    (hbaseGm : baseOff + 32 * nb ≤ gmOff) (hgmRo : gmOff + 4 * nb = roOff)
    (hroCap : roOff + nb ≤ memCap.toNat)
    (hw4_hdr : ∀ i < gmOff, wmem4[i]? = wmem0[i]?)
    (hRecs4 : BaseRecsChecked wmem4 baseOff roOff nb F_cur h.cur_vars.toNat vs.values)
    (hGot4' : GotMaskSound wmem4 baseOff gmOff nb F_cur)
    (hm4 : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem4 ⋆ R) m4)
    (hFail : ∀ wmem' m', wmem'.length = memCap.toNat →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, 0#64, 0#32, ()) m')
    (hPost : ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
      res = 0#32 ∨ res = 1#32 ∨ res = 2#32 →
      (res = 0#32 → (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m') →
      (res ≠ 0#32 → ∃ wmem, wmem.length = memCap.toNat ∧
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
        (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
        (nSteps.toNat = 0 ∨ ∃ off, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
          CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur h.cur_vars.toNat)) →
      Q (res, stepOffAddr, nSteps, ()) m') :
    wp Γ Q X
      (vgVerifyBaseOkLoopExpr memBase (BitVec.ofNat 64 baseOff)
        (memBase + BitVec.ofNat 64 gmOff) (memBase + BitVec.ofNat 64 roOff) nb
        (.call (as := [i64, i64, i64, i64]) (bs := [i32])
           "vg_check_deriv_steps"
           (.var hp, .var memBase, .var memBytes, .var outOff, ()) fun p =>
         .let_ (mkOp (.cmp .eq i32 .bool rfl), (.var p.fst, .imm 0#32, ())) fun p_70 =>
         .jnz (.var p_70.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
           (.group (fun _Js =>
              .cons (fun (_ : Tup Val []) =>
                .let_ (mkOp (.trunc 64 32), (.var (BitVec.ofNat 64 ns), ())) fun p_72 =>
                .ret (.var p.fst, .var (memBase + BitVec.ofNat 64 soOff),
                  .var p_72.fst, ())) .nil)
              fun Js =>
            .let_ (mkOp (.and i32), (.var flags, .imm 1#32, ())) fun p_71 =>
            .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p_71.fst, .imm 0#32, ())) fun p_72 =>
            .jnz (.var p_72.fst)
              (.let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p.fst, .imm 2#32, ())) fun p =>
               .jnz (.var p.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
                 (.jump Js.fst ()))
              (.jump Js.fst ())))) m4 := by
  subst houtEnd_eq; subst hbaseOff_eq; subst hgmOff_eq; subst hroOff_eq; subst hsoOff_eq
  refine vg_verify_base_ok_loop_wp hRd8 hExp hx hm4Len memCap.isLt rfl rfl rfl
    hbaseGm hgmRo hroCap hRecs4 hGot4' hm4 hFail ?_
  intro wmem5 m5 hm5Len hw5Pre _hw5Post hRows5 hm5
  have hw5_hdr : ∀ i < vxgScBase outOff.toNat outLen.toNat, wmem5[i]? = wmem0[i]? := fun i hi =>
    (hw5Pre i (by omega)).trans (hw4_hdr i hi)
  have hnb5 : vxgNBase wmem5 outOff.toNat = nb := by
    dsimp only [vxgNBase]
    rw [rdU32At_congr fun k hk => hw5_hdr _ (by omega)]; exact hNb
  have hnc5 : vxgNCev wmem5 outOff.toNat = nc := by
    dsimp only [vxgNCev]
    rw [rdU32At_congr fun k hk => hw5_hdr _ (by omega)]; exact hNc
  have hnbev5 : vxgNBev wmem5 outOff.toNat = nbev := by
    dsimp only [vxgNBev]
    rw [rdU32At_congr fun k hk => hw5_hdr _ (by omega)]; exact hNbev
  have hns5 : vxgNSteps wmem5 outOff.toNat = ns := by
    dsimp only [vxgNSteps]
    rw [rdU32At_congr fun k hk => hw5_hdr _ (by omega)]; exact hNs
  have htot5 : vxgOutLen wmem5 outOff.toNat = outLen.toNat := by
    dsimp only [vxgOutLen]
    rw [rdU32At_congr fun k hk => hw5_hdr _ (by omega)]; exact hTotB
  have hLay5 :
      Vxg1Layout wmem5 memBytes.toNat memCap.toNat outOff.toNat outLen.toNat :=
    { wmem_len := hm5Len
      bytes_le_cap := hBytesCap
      bytes_lt32 := hBytes32
      outLen_ge32 := houtLen32
      out_in_bytes := houtIn
      magic_eq := by
        rw [rdU32At_congr fun k hk => hw5_hdr _ (by omega)]; exact hMagic
      ver_eq := by
        rw [rdU16At_congr fun k hk => hw5_hdr _ (by omega)]; exact hVer
      totB_eq := htot5
      hdr_le_out := by rw [hnb5, hnc5, hnbev5]; exact hhdr_le
      sc_in_bytes := by rw [hnb5, hns5]; exact hsc_in }
  have hBaseRows5 : ∀ b < vxgNBase wmem5 outOff.toNat,
      (rdU8 wmem5 (vxgRowOkOff outOff.toNat (vxgOutLen wmem5 outOff.toNat)
          (vxgNBase wmem5 outOff.toNat) + b)).toNat = 1 →
        1 ≤ baseRecK wmem5 (vxgBaseOff outOff.toNat) b ∧
          baseRecK wmem5 (vxgBaseOff outOff.toNat) b ≤ 5 ∧
            (baseRecRhs wmem5 (vxgBaseOff outOff.toNat) b).toNat ≤ 1 ∧
              (∀ v ∈ baseRecVars wmem5 (vxgBaseOff outOff.toNat) b,
                v < h.cur_vars.toNat) ∧
                XorVarsSound (cnfOfClauses F_cur)
                  (baseRecVars wmem5 (vxgBaseOff outOff.toNat) b)
                  (baseRecRhs wmem5 (vxgBaseOff outOff.toNat) b == 1#8) := by
    rw [htot5, hnb5]
    exact fun b hb h1 => hRows5 b hb h1
  refine wp_call_of_spec _ _ (hDeriv (hp, memBase, memBytes, outOff, ()) m5 _ X
    ⟨F0, F_cur, h, ext, vs, wmem5, R, hx, by rw [hm5Len]; exact hCap32,
      by rw [htot5, hm5Len]; exact hLay5, hBaseRows5, hm5, ?_⟩)
  intro res wmem6 m6 hw6Len hw6Pre hres hOk6 hm6
  have hm6Len : wmem6.length = memCap.toNat := hw6Len.trans hm5Len
  have hw6_hdr : ∀ i < vxgScBase outOff.toNat outLen.toNat, wmem6[i]? = wmem0[i]? := fun i hi =>
    (hw6Pre i (by rw [htot5, hnb5]; dsimp only [vxgRowOkOff]; omega)).trans (hw5_hdr i hi)
  have hnb6 : vxgNBase wmem6 outOff.toNat = nb := by
    dsimp only [vxgNBase]
    rw [rdU32At_congr fun k hk => hw6_hdr _ (by omega)]; exact hNb
  have hnc6 : vxgNCev wmem6 outOff.toNat = nc := by
    dsimp only [vxgNCev]
    rw [rdU32At_congr fun k hk => hw6_hdr _ (by omega)]; exact hNc
  have hnbev6 : vxgNBev wmem6 outOff.toNat = nbev := by
    dsimp only [vxgNBev]
    rw [rdU32At_congr fun k hk => hw6_hdr _ (by omega)]; exact hNbev
  have hns6 : vxgNSteps wmem6 outOff.toNat = ns := by
    dsimp only [vxgNSteps]
    rw [rdU32At_congr fun k hk => hw6_hdr _ (by omega)]; exact hNs
  have htot6 : vxgOutLen wmem6 outOff.toNat = outLen.toNat := by
    dsimp only [vxgOutLen]
    rw [rdU32At_congr fun k hk => hw6_hdr _ (by omega)]; exact hTotB
  have hLay6 :
      Vxg1Layout wmem6 memBytes.toNat memCap.toNat outOff.toNat outLen.toNat :=
    { wmem_len := hm6Len
      bytes_le_cap := hBytesCap
      bytes_lt32 := hBytes32
      outLen_ge32 := houtLen32
      out_in_bytes := houtIn
      magic_eq := by
        rw [rdU32At_congr fun k hk => hw6_hdr _ (by omega)]; exact hMagic
      ver_eq := by
        rw [rdU16At_congr fun k hk => hw6_hdr _ (by omega)]; exact hVer
      totB_eq := htot6
      hdr_le_out := by rw [hnb6, hnc6, hnbev6]; exact hhdr_le
      sc_in_bytes := by rw [hnb6, hns6]; exact hsc_in }
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail wmem6 m6 hm6Len hm6
    · ftactic =>
        have hne0 : res ≠ 0#32 := hc
        rcases hOk6 hne0 with ⟨hPool6, hUnsat6⟩
        rw [htot5, hnb5, hns5] at hPool6
        have hCmt6 := xorRowPool_to_commitStepTableOk hm6Len hBytesCap hLay6
          hnb6.symm hns6.symm rfl rfl hPool6
        refine FC.Ext.wp_join0 (fun m_ => m_ = m6) ?_ fun Js hJs => ?_
        · rintro _ m_ hmEq; subst m_
          sym =>
            fsteps_nogrp
            ftactic =>
              have hnsTrunc : BitVec.setWidth 32 (BitVec.ofNat 64 ns) = BitVec.ofNat 32 ns :=
                BitVec.eq_of_toNat_eq (by simp)
              rw [hnsTrunc]
              refine hPost res (memBase + BitVec.ofNat 64
                  (vxgStepOffOff outOff.toNat outLen.toNat nb ns))
                (BitVec.ofNat 32 ns) m6 hres (fun h0 => absurd h0 hne0) fun _ =>
                  ⟨wmem6, hm6Len, hm6, fun hr2 => ?_,
                    Or.inr ⟨vxgStepOffOff outOff.toNat outLen.toNat nb ns, rfl, ?_⟩⟩
              · rcases hUnsat6 hr2 with ⟨st, _hst, _hok, _hrhs, hu⟩; exact hu
              · simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hns32] using hCmt6
        · sym =>
            fsteps_nogrp
            · ftactic => exact hFail wmem6 m6 hm6Len hm6
            · ftactic => rfl
            · ftactic => rfl

private def vgVerifyMainContExpr (hp memBase memBytes outOff p32 p54 p55 p56 : BitVec 64)
    (nb ns : Nat) (flags : BitVec 32) : Expr Val Cont [i32, i64, i32] :=
  vgVerifyZeroGmLoopExpr p54 nb
    (.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool])
       "vg_check_base_recs"
       (.var hp, .var memBase, .var p32, .var (BitVec.ofNat 64 nb), .var p55, ()) fun p_65 =>
     .jnz (.var p_65.fst)
       (.call (as := [i64, i64, i64, i64]) (bs := [Ty.bool])
          "vg_check_clause_evs"
          (.var hp, .var memBase, .var outOff, .var p54, ()) fun p_66 =>
        .jnz (.var p_66.fst)
          (.call (as := [i64, i64, i64, i64]) (bs := [Ty.bool])
             "vg_check_bin_evs"
             (.var hp, .var memBase, .var outOff, .var p54, ()) fun p_67 =>
           .jnz (.var p_67.fst)
             (vgVerifyBaseOkLoopExpr memBase p32 p54 p55 nb
               (.call (as := [i64, i64, i64, i64]) (bs := [i32])
                  "vg_check_deriv_steps"
                  (.var hp, .var memBase, .var memBytes, .var outOff, ()) fun p =>
                .let_ (mkOp (.cmp .eq i32 .bool rfl), (.var p.fst, .imm 0#32, ())) fun p_70 =>
                .jnz (.var p_70.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
                  (.group (fun _Js =>
                     .cons (fun (_ : Tup Val []) =>
                       .let_ (mkOp (.trunc 64 32), (.var (BitVec.ofNat 64 ns), ())) fun p_72 =>
                       .ret (.var p.fst, .var p56, .var p_72.fst, ())) .nil)
                     fun Js =>
                   .let_ (mkOp (.and i32), (.var flags, .imm 1#32, ())) fun p_71 =>
                   .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p_71.fst, .imm 0#32, ())) fun p_72 =>
                   .jnz (.var p_72.fst)
                     (.let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p.fst, .imm 2#32, ())) fun p =>
                      .jnz (.var p.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
                        (.jump Js.fst ()))
                     (.jump Js.fst ()))))
             (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ())))
          (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ())))
       (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ())))

private theorem vg_verify_main_cont_wp {Γ : Env}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hExp : Γ.Has "vg_expected_mask" vgExpectedMaskSpec)
    (hBase : Γ.Has "vg_check_base_recs" vgCheckBaseRecsSpec)
    (hCev : Γ.Has "vg_check_clause_evs" vgCheckClauseEvsSpec)
    (hBev : Γ.Has "vg_check_bin_evs" vgCheckBinEvsSpec)
    (hDeriv : Γ.Has "vg_check_deriv_steps" vgCheckDerivStepsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 : List UInt8}
    {memBase memBytes outOff memCap : BitVec 64} {outLen flags : BitVec 32}
    {nb nc nbev ns : Nat}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwLen : wmem0.length = memCap.toNat) (hBytesCap : memBytes.toNat ≤ memCap.toNat)
    (hBytes32 : memBytes.toNat < 2 ^ 32) (hCap32 : memCap.toNat < 2 ^ 32)
    (houtLen32 : 32 ≤ outLen.toNat) (houtIn : outOff.toNat + outLen.toNat ≤ memBytes.toNat)
    (hMagic : rdU32At wmem0 outOff.toNat = vxgMagic)
    (hVer : rdU16At wmem0 (outOff.toNat + 4) = 1#32)
    (hNb : (rdU32At wmem0 (outOff.toNat + 8)).toNat = nb)
    (hNc : (rdU32At wmem0 (outOff.toNat + 12)).toNat = nc)
    (hNbev : (rdU32At wmem0 (outOff.toNat + 16)).toNat = nbev)
    (hNs : (rdU32At wmem0 (outOff.toNat + 20)).toNat = ns)
    (hTotB : (rdU32At wmem0 (outOff.toNat + 24)).toNat = outLen.toNat)
    (hns32 : ns < 2 ^ 32)
    (hhdr_le : vxgStepsOff outOff.toNat nb nc nbev ≤ outOff.toNat + outLen.toNat)
    (hsc_in : vxgTqOff outOff.toNat outLen.toNat nb ns + 64 ≤ memBytes.toNat)
    (hm0 : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ R) m0)
    (hFail : ∀ wmem' m', wmem'.length = memCap.toNat →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, 0#64, 0#32, ()) m')
    (hPost : ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
      res = 0#32 ∨ res = 1#32 ∨ res = 2#32 →
      (res = 0#32 → (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m') →
      (res ≠ 0#32 → ∃ wmem, wmem.length = memCap.toNat ∧
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
        (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
        (nSteps.toNat = 0 ∨ ∃ off, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
          CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur h.cur_vars.toNat)) →
      Q (res, stepOffAddr, nSteps, ()) m') :
    wp Γ Q X
      (vgVerifyMainContExpr hp memBase memBytes outOff
        (BitVec.ofNat 64 (vxgBaseOff outOff.toNat))
        (memBase + BitVec.ofNat 64 (vxgScBase outOff.toNat outLen.toNat))
        (memBase + BitVec.ofNat 64 (vxgRowOkOff outOff.toNat outLen.toNat nb))
        (memBase + BitVec.ofNat 64 (vxgStepOffOff outOff.toNat outLen.toNat nb ns))
        nb ns flags) m0 := by
  unfold vgVerifyMainContExpr
  let outEnd := outOff.toNat + outLen.toNat
  let baseOff := vxgBaseOff outOff.toNat
  let stepsOff := vxgStepsOff outOff.toNat nb nc nbev
  let gmOff := vxgScBase outOff.toNat outLen.toNat
  let roSz := vxgRowOkSz nb ns
  let roOff := vxgRowOkOff outOff.toNat outLen.toNat nb
  let tqOff := vxgTqOff outOff.toNat outLen.toNat nb ns
  have houtGm : outEnd ≤ gmOff := by dsimp only [gmOff, vxgScBase]; omega
  have hbaseGm : baseOff + 32 * nb ≤ gmOff := by
    have h1 : baseOff + 32 * nb ≤ stepsOff := by
      dsimp only [stepsOff, vxgStepsOff, baseOff, vxgBaseOff]; omega
    exact Nat.le_trans h1 (Nat.le_trans hhdr_le houtGm)
  have hgmRo : gmOff + 4 * nb = roOff := rfl
  have hroCap : roOff + nb ≤ memCap.toNat := by
    have h1 : roOff + nb ≤ tqOff := by
      dsimp only [tqOff, vxgTqOff, vxgStepOffOff, roOff, roSz, vxgRowOkSz]; omega
    exact Nat.le_trans h1 (Nat.le_trans (by omega) hBytesCap)
  refine vg_verify_zero_gm_loop_wp hx hwLen memCap.isLt rfl hgmRo
    (Nat.le_trans (Nat.le_add_right roOff nb) hroCap) hm0 ?_
  intro wmem1 m1 hw1Len hw1Pre hw1Post hz1 hm1
  have hbaseOff_toNat : (BitVec.ofNat 64 baseOff).toNat = baseOff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [baseOff, vxgBaseOff]; omega)]
  have hnb_toNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wp_call_of_spec _ _ (hBase
    (hp, memBase, BitVec.ofNat 64 baseOff, BitVec.ofNat 64 nb,
      memBase + BitVec.ofNat 64 roOff, ()) m1 _ X
    ⟨F0, F_cur, h, ext, vs, wmem1, memCap.toNat, roOff, R, hx, hw1Len, hCap32, rfl,
      by rw [hbaseOff_toNat, hnb_toNat, ← hgmRo]
         exact Nat.le_trans hbaseGm (Nat.le_add_right _ _),
      by rw [hnb_toNat]; exact hroCap, hm1, ?_⟩)
  intro ok1 wmem2 m2 hw2Len hw2Pre hw2Post hRecs2 hm2
  have hm2Len : wmem2.length = memCap.toNat := hw2Len.trans hw1Len
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hok1_eq : ok1 = true := by assumption
        have hRecsOk : BaseRecsChecked wmem2 baseOff roOff nb F_cur
            h.cur_vars.toNat vs.values := by
          have hr := hRecs2 hok1_eq
          rwa [hbaseOff_toNat, hnb_toNat] at hr
        have hGot2 : GotMaskSound wmem2 baseOff gmOff nb F_cur :=
          gotMaskSound_of_zeros fun b hb => by
            rw [rdU32At_congr fun k hk => hw2Pre _ (by omega)]
            exact hz1 b hb
        have hw2_hdr : ∀ i < gmOff, wmem2[i]? = wmem0[i]? := fun i hi =>
          (hw2Pre i (by omega)).trans (hw1Pre i hi)
        have hnb2 : vxgNBase wmem2 outOff.toNat = nb := by
          dsimp only [vxgNBase]
          rw [rdU32At_congr fun k hk => hw2_hdr _ (by omega)]; exact hNb
        have hnc2 : vxgNCev wmem2 outOff.toNat = nc := by
          dsimp only [vxgNCev]
          rw [rdU32At_congr fun k hk => hw2_hdr _ (by omega)]; exact hNc
        have hcevOff_le : vxgCevOff outOff.toNat (vxgNBase wmem2 outOff.toNat) +
            12 * vxgNCev wmem2 outOff.toNat ≤ gmOff := by
          rw [hnb2, hnc2]
          have : vxgCevOff outOff.toNat nb + 12 * nc ≤ stepsOff := by
            dsimp only [vxgCevOff, stepsOff, vxgStepsOff]; omega
          exact Nat.le_trans this (Nat.le_trans hhdr_le houtGm)
        have hgmCap : gmOff + 4 * vxgNBase wmem2 outOff.toNat ≤ memCap.toNat := by
          rw [hnb2, hgmRo]; omega
        have hwf2 : ∀ b < vxgNBase wmem2 outOff.toNat,
            BaseRecWf wmem2 (vxgBaseOff outOff.toNat) h.cur_vars.toNat vs.values b := by
          rw [hnb2]; exact fun b hb => (hRecsOk b hb).1
        have hGot2' : GotMaskSound wmem2 (vxgBaseOff outOff.toNat) gmOff
            (vxgNBase wmem2 outOff.toNat) F_cur := by
          rw [hnb2]; exact hGot2
        refine wp_call_of_spec _ _ (hCev
          (hp, memBase, outOff, memBase + BitVec.ofNat 64 gmOff, ()) m2 _ X
          ⟨F0, F_cur, h, ext, vs, wmem2, memCap.toNat, gmOff, R, hx, hm2Len, hCap32,
            rfl, hcevOff_le, hgmCap, hwf2, hGot2', hm2, ?_⟩)
        intro ok2 wmem3 m3 hw3Len hw3Pre hw3Post hGot3 hm3
        have hm3Len : wmem3.length = memCap.toNat := hw3Len.trans hm2Len
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hok2_eq : ok2 = true := by assumption
              have hw3_hdr : ∀ i < gmOff, wmem3[i]? = wmem0[i]? := fun i hi =>
                (hw3Pre i hi).trans (hw2_hdr i hi)
              have hw3_ro : ∀ b < nb, wmem3[roOff + b]? = wmem2[roOff + b]? := fun b hb =>
                hw3Post (roOff + b) (by rw [hnb2]; omega) (by omega)
              have hRecs3 : BaseRecsChecked wmem3 baseOff roOff nb F_cur
                  h.cur_vars.toNat vs.values :=
                baseRecsChecked_congr hRecsOk (fun i hi => hw3Pre i (by omega)) hw3_ro
              have hGot3' : GotMaskSound wmem3 baseOff gmOff nb F_cur := by
                have := hGot3 hok2_eq; rw [hnb2] at this; exact this
              have hnb3 : vxgNBase wmem3 outOff.toNat = nb := by
                dsimp only [vxgNBase]
                rw [rdU32At_congr fun k hk => hw3_hdr _ (by omega)]; exact hNb
              have hnc3 : vxgNCev wmem3 outOff.toNat = nc := by
                dsimp only [vxgNCev]
                rw [rdU32At_congr fun k hk => hw3_hdr _ (by omega)]; exact hNc
              have hnbev3 : vxgNBev wmem3 outOff.toNat = nbev := by
                dsimp only [vxgNBev]
                rw [rdU32At_congr fun k hk => hw3_hdr _ (by omega)]; exact hNbev
              have hbevOff_le : vxgBevOff outOff.toNat nb nc + 16 * nbev ≤ gmOff := by
                have : vxgBevOff outOff.toNat nb nc + 16 * nbev ≤ stepsOff := by
                  dsimp only [vxgBevOff, vxgCevOff, stepsOff, vxgStepsOff]; omega
                exact Nat.le_trans this (Nat.le_trans hhdr_le houtGm)
              refine wp_call_of_spec _ _ (hBev
                (hp, memBase, outOff, memBase + BitVec.ofNat 64 gmOff, ()) m3 _ X
                ⟨F0, F_cur, h, ext, vs, wmem3, memCap.toNat, gmOff, R, hx, hm3Len,
                  hCap32, rfl, by rw [hnb3, hnc3, hnbev3]; exact hbevOff_le,
                  by rw [hnb3, hgmRo]; exact Nat.le_trans (Nat.le_add_right _ _) hroCap,
                  by rw [hnb3]; exact fun b hb => (hRecs3 b hb).1,
                  by rw [hnb3]; exact hGot3', hm3, ?_⟩)
              intro ok3 wmem4 m4 hw4Len hw4Pre hw4Post hGot4 hm4
              have hm4Len : wmem4.length = memCap.toNat := hw4Len.trans hm3Len
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hok3_eq : ok3 = true := by assumption
                    have hw4_hdr : ∀ i < gmOff, wmem4[i]? = wmem0[i]? := fun i hi =>
                      (hw4Pre i hi).trans (hw3_hdr i hi)
                    have hw4_ro :
                        ∀ b < nb, wmem4[roOff + b]? = wmem3[roOff + b]? := fun b hb =>
                      hw4Post (roOff + b) (by rw [hnb3]; omega) (by omega)
                    have hRecs4 : BaseRecsChecked wmem4 baseOff roOff nb F_cur
                        h.cur_vars.toNat vs.values :=
                      baseRecsChecked_congr hRecs3 (fun i hi => hw4Pre i (by omega)) hw4_ro
                    have hGot4' : GotMaskSound wmem4 baseOff gmOff nb F_cur := by
                      have := hGot4 hok3_eq; rw [hnb3] at this; exact this
                    exact vg_verify_steps_wp hRd8 hExp hDeriv hx hm4Len hBytesCap
                      hBytes32 hCap32 houtLen32 houtIn hMagic hVer hNb hNc hNbev hNs hTotB
                      hns32 hhdr_le rfl rfl rfl rfl rfl hsc_in houtGm hbaseGm hgmRo hroCap
                      hw4_hdr hRecs4 hGot4' hm4 hFail hPost
                · ftactic => exact hFail wmem4 m4 hm4Len hm4
          · ftactic => exact hFail wmem3 m3 hm3Len hm3
    · ftactic => exact hFail wmem2 m2 hm2Len hm2

private theorem vg_verify_main_hdr_checks_wp {Γ : Env}
    {memBase memBytes outOff : BitVec 64} {outLen : BitVec 32}
    {nb nc nbev ns : Nat} {m0 : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i32, i64, i32]}
    (hBytes32 : memBytes.toNat < 2 ^ 32)
    (houtIn : outOff.toNat + outLen.toNat ≤ memBytes.toNat)
    (hnb32 : nb < 2 ^ 32) (hnc32 : nc < 2 ^ 32)
    (hnbev32 : nbev < 2 ^ 32) (hns32 : ns < 2 ^ 32)
    (hFail0 : Q (0#32, 0#64, 0#32, ()) m0)
    (hCont : vxgStepsOff outOff.toNat nb nc nbev ≤ outOff.toNat + outLen.toNat →
      vxgTqOff outOff.toNat outLen.toNat nb ns + 64 ≤ memBytes.toNat →
      wp Γ Q X
        (k (BitVec.ofNat 64 (vxgBaseOff outOff.toNat))
          (memBase + BitVec.ofNat 64 (vxgScBase outOff.toNat outLen.toNat))
          (memBase + BitVec.ofNat 64 (vxgRowOkOff outOff.toNat outLen.toNat nb))
          (memBase + BitVec.ofNat 64 (vxgStepOffOff outOff.toNat outLen.toNat nb ns))) m0) :
    wp Γ Q X
      (.let_ (mkOp (.zext 32 64), (.var outLen, ())) fun p_30 =>
       .let_ (mkOp (.add i64), (.var outOff, .var p_30.fst, ())) fun p_31 =>
       .let_ (mkOp (.add i64), (.var outOff, .imm 32#64, ())) fun p_32 =>
       .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 nb), .imm 32#64, ())) fun p_33 =>
       .let_ (mkOp (.add i64), (.var p_32.fst, .var p_33.fst, ())) fun p_34 =>
       .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 nc), .imm 12#64, ())) fun p_35 =>
       .let_ (mkOp (.add i64), (.var p_34.fst, .var p_35.fst, ())) fun p_36 =>
       .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 nbev), .imm 16#64, ())) fun p_37 =>
       .let_ (mkOp (.add i64), (.var p_36.fst, .var p_37.fst, ())) fun p_38 =>
       .let_ (mkOp (.cmp .ugt i64 .bool rfl), (.var p_38.fst, .var p_31.fst, ())) fun p_39 =>
       .jnz (.var p_39.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
         (.let_ (mkOp (.add i64), (.var p_31.fst, .imm 15#64, ())) fun p_40 =>
          .let_ (mkOp (.not i64), (.imm 15#64, ())) fun p_41 =>
          .let_ (mkOp (.and i64), (.var p_40.fst, .var p_41.fst, ())) fun p_42 =>
          .let_ (mkOp (.add i64),
              (.var (BitVec.ofNat 64 nb), .var (BitVec.ofNat 64 ns), ())) fun p_43 =>
          .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 nb), .imm 4#64, ())) fun p_44 =>
          .let_ (mkOp (.add i64), (.var p_43.fst, .imm 3#64, ())) fun p_45 =>
          .let_ (mkOp (.not i64), (.imm 3#64, ())) fun p_46 =>
          .let_ (mkOp (.and i64), (.var p_45.fst, .var p_46.fst, ())) fun p_47 =>
          .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 ns), .imm 4#64, ())) fun p_48 =>
          .let_ (mkOp (.add i64), (.var p_42.fst, .var p_44.fst, ())) fun p_49 =>
          .let_ (mkOp (.add i64), (.var p_49.fst, .var p_47.fst, ())) fun p_50 =>
          .let_ (mkOp (.add i64), (.var p_50.fst, .var p_48.fst, ())) fun p_51 =>
          .let_ (mkOp (.add i64), (.var p_51.fst, .imm 64#64, ())) fun p_52 =>
          .let_ (mkOp (.cmp .ugt i64 .bool rfl), (.var p_52.fst, .var memBytes, ())) fun p_53 =>
          .jnz (.var p_53.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
            (.let_ (mkOp (.add i64), (.var memBase, .var p_42.fst, ())) fun p_54 =>
             .let_ (mkOp (.add i64), (.var p_54.fst, .var p_44.fst, ())) fun p_55 =>
             .let_ (mkOp (.add i64), (.var p_55.fst, .var p_47.fst, ())) fun p_56 =>
             .let_ (mkOp (.add i64), (.var p_56.fst, .var p_48.fst, ())) fun p_57 =>
             .let_ (mkOp (.add i64), (.var memBase, .var memBytes, ())) fun p_58 =>
             .let_ (mkOp (.sub i64), (.var p_58.fst, .var p_57.fst, ())) fun p_59 =>
             .let_ (mkOp (.sext 32 64), (.imm 2#32, ())) fun p_60 =>
             .let_ (mkOp (.lshr i64), (.var p_59.fst, .var p_60.fst, ())) fun p_61 =>
             .let_ (mkOp (.cmp .ult i64 .bool rfl), (.var p_61.fst, .imm 16#64, ())) fun p_62 =>
             .jnz (.var p_62.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
               (k p_32.fst p_54.fst p_55.fst p_56.fst)))) m0 := by
  let outEnd := outOff.toNat + outLen.toNat
  let baseOff := vxgBaseOff outOff.toNat
  let stepsOff := vxgStepsOff outOff.toNat nb nc nbev
  let gmOff := vxgScBase outOff.toNat outLen.toNat
  let roSz := vxgRowOkSz nb ns
  let roOff := vxgRowOkOff outOff.toNat outLen.toNat nb
  let soOff := vxgStepOffOff outOff.toNat outLen.toNat nb ns
  let tqOff := vxgTqOff outOff.toNat outLen.toNat nb ns
  have houtEnd_eq : outOff + outLen.setWidth 64 = BitVec.ofNat 64 outEnd := by
    apply BitVec.eq_of_toNat_eq
    simp [outEnd, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hbaseOff_eq : outOff + 32#64 = BitVec.ofNat 64 baseOff := by
    apply BitVec.eq_of_toNat_eq
    simp [baseOff, vxgBaseOff, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hgm_bv : BitVec.ofNat 64 outEnd + 15#64 &&& ~~~15#64 = BitVec.ofNat 64 gmOff := by
    simpa [gmOff, vxgScBase, outEnd] using bv64_align_up_pow2 (n := outEnd) (k := 4)
      (by decide) (by omega)
  have hroSz_bv : BitVec.ofNat 64 nb + BitVec.ofNat 64 ns + 3#64 &&& ~~~3#64 =
      BitVec.ofNat 64 roSz := by
    rw [bv64_add_nat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ns < 2 ^ 64)]
    simpa [roSz, vxgRowOkSz] using bv64_align_up_pow2 (n := nb + ns) (k := 2)
      (by decide) (by omega)
  have hroAddr_bv : memBase + BitVec.ofNat 64 gmOff + BitVec.ofNat 64 nb * 4#64 =
      memBase + BitVec.ofNat 64 roOff := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 nb * 4#64 = BitVec.ofNat 64 (4 * nb) from by
      apply BitVec.eq_of_toNat_eq; bv_omega,
      bv64_add_nat_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * nb < 2 ^ 64)]
    rfl
  have hsoAddr_bv : memBase + BitVec.ofNat 64 roOff + BitVec.ofNat 64 roSz =
      memBase + BitVec.ofNat 64 soOff := by
    rw [bv64_add_base_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by dsimp only [roSz, vxgRowOkSz]; omega)]
    rfl
  t_wp_unfold
  refine ⟨fun _ => hFail0, fun hhdrC =>
    ⟨fun _ => hFail0, fun hscC => ⟨fun _ => hFail0, fun _ => ?_⟩⟩⟩
  rw [houtEnd_eq, hbaseOff_eq, hgm_bv, hroSz_bv, hroAddr_bv, hsoAddr_bv]
  have hhdr_le : stepsOff ≤ outEnd := by
    rw [houtEnd_eq, hbaseOff_eq] at hhdrC
    dsimp only [stepsOff, vxgStepsOff, baseOff, vxgBaseOff, outEnd] at hhdrC ⊢
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat] at hhdrC
    omega
  have hsc_in : tqOff + 64 ≤ memBytes.toNat := by
    rw [houtEnd_eq, hgm_bv, hroSz_bv] at hscC
    have : vxgScBase outOff.toNat outLen.toNat < 2 ^ 33 := by dsimp only [vxgScBase]; omega
    have : vxgRowOkSz nb ns < 2 ^ 34 := by dsimp only [vxgRowOkSz]; omega
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat] at hscC
    dsimp only [tqOff, vxgTqOff, soOff, vxgStepOffOff, roOff, vxgRowOkOff, gmOff, roSz] at hscC ⊢
    omega
  exact hCont hhdr_le hsc_in

public theorem vg_verify_main_body_wp {Γ : Env}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hExp : Γ.Has "vg_expected_mask" vgExpectedMaskSpec)
    (hBase : Γ.Has "vg_check_base_recs" vgCheckBaseRecsSpec)
    (hCev : Γ.Has "vg_check_clause_evs" vgCheckClauseEvsSpec)
    (hBev : Γ.Has "vg_check_bin_evs" vgCheckBinEvsSpec)
    (hDeriv : Γ.Has "vg_check_deriv_steps" vgCheckDerivStepsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 : List UInt8}
    {memBase memBytes outOff memCap : BitVec 64} {outLen flags : BitVec 32}
    {nb nc nbev ns : Nat}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwLen : wmem0.length = memCap.toNat) (hBytesCap : memBytes.toNat ≤ memCap.toNat)
    (hBytes32 : memBytes.toNat < 2 ^ 32) (hCap32 : memCap.toNat < 2 ^ 32)
    (_hOutOff32 : outOff.toNat < 2 ^ 32)
    (houtLen32 : 32 ≤ outLen.toNat) (houtIn : outOff.toNat + outLen.toNat ≤ memBytes.toNat)
    (hMagic : rdU32At wmem0 outOff.toNat = vxgMagic)
    (hVer : rdU16At wmem0 (outOff.toNat + 4) = 1#32)
    (hNb : (rdU32At wmem0 (outOff.toNat + 8)).toNat = nb)
    (hNc : (rdU32At wmem0 (outOff.toNat + 12)).toNat = nc)
    (hNbev : (rdU32At wmem0 (outOff.toNat + 16)).toNat = nbev)
    (hNs : (rdU32At wmem0 (outOff.toNat + 20)).toNat = ns)
    (hTotB : (rdU32At wmem0 (outOff.toNat + 24)).toNat = outLen.toNat)
    (hm0 : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ R) m0)
    (hFail : ∀ wmem' m', wmem'.length = memCap.toNat →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, 0#64, 0#32, ()) m')
    (hPost : ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
      res = 0#32 ∨ res = 1#32 ∨ res = 2#32 →
      (res = 0#32 → (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m') →
      (res ≠ 0#32 → ∃ wmem, wmem.length = memCap.toNat ∧
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
        (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
        (nSteps.toNat = 0 ∨ ∃ off, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
          CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur h.cur_vars.toNat)) →
      Q (res, stepOffAddr, nSteps, ()) m') :
    wp Γ Q X
      (.let_ (mkOp (.zext 32 64), (.var outLen, ())) fun p_30 =>
       .let_ (mkOp (.add i64), (.var outOff, .var p_30.fst, ())) fun p_31 =>
       .let_ (mkOp (.add i64), (.var outOff, .imm 32#64, ())) fun p_32 =>
       .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 nb), .imm 32#64, ())) fun p_33 =>
       .let_ (mkOp (.add i64), (.var p_32.fst, .var p_33.fst, ())) fun p_34 =>
       .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 nc), .imm 12#64, ())) fun p_35 =>
       .let_ (mkOp (.add i64), (.var p_34.fst, .var p_35.fst, ())) fun p_36 =>
       .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 nbev), .imm 16#64, ())) fun p_37 =>
       .let_ (mkOp (.add i64), (.var p_36.fst, .var p_37.fst, ())) fun p_38 =>
       .let_ (mkOp (.cmp .ugt i64 .bool rfl), (.var p_38.fst, .var p_31.fst, ())) fun p_39 =>
       .jnz (.var p_39.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
         (.let_ (mkOp (.add i64), (.var p_31.fst, .imm 15#64, ())) fun p_40 =>
          .let_ (mkOp (.not i64), (.imm 15#64, ())) fun p_41 =>
          .let_ (mkOp (.and i64), (.var p_40.fst, .var p_41.fst, ())) fun p_42 =>
          .let_ (mkOp (.add i64),
              (.var (BitVec.ofNat 64 nb), .var (BitVec.ofNat 64 ns), ())) fun p_43 =>
          .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 nb), .imm 4#64, ())) fun p_44 =>
          .let_ (mkOp (.add i64), (.var p_43.fst, .imm 3#64, ())) fun p_45 =>
          .let_ (mkOp (.not i64), (.imm 3#64, ())) fun p_46 =>
          .let_ (mkOp (.and i64), (.var p_45.fst, .var p_46.fst, ())) fun p_47 =>
          .let_ (mkOp (.mul i64), (.var (BitVec.ofNat 64 ns), .imm 4#64, ())) fun p_48 =>
          .let_ (mkOp (.add i64), (.var p_42.fst, .var p_44.fst, ())) fun p_49 =>
          .let_ (mkOp (.add i64), (.var p_49.fst, .var p_47.fst, ())) fun p_50 =>
          .let_ (mkOp (.add i64), (.var p_50.fst, .var p_48.fst, ())) fun p_51 =>
          .let_ (mkOp (.add i64), (.var p_51.fst, .imm 64#64, ())) fun p_52 =>
          .let_ (mkOp (.cmp .ugt i64 .bool rfl), (.var p_52.fst, .var memBytes, ())) fun p_53 =>
          .jnz (.var p_53.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
            (.let_ (mkOp (.add i64), (.var memBase, .var p_42.fst, ())) fun p_54 =>
             .let_ (mkOp (.add i64), (.var p_54.fst, .var p_44.fst, ())) fun p_55 =>
             .let_ (mkOp (.add i64), (.var p_55.fst, .var p_47.fst, ())) fun p_56 =>
             .let_ (mkOp (.add i64), (.var p_56.fst, .var p_48.fst, ())) fun p_57 =>
             .let_ (mkOp (.add i64), (.var memBase, .var memBytes, ())) fun p_58 =>
             .let_ (mkOp (.sub i64), (.var p_58.fst, .var p_57.fst, ())) fun p_59 =>
             .let_ (mkOp (.sext 32 64), (.imm 2#32, ())) fun p_60 =>
             .let_ (mkOp (.lshr i64), (.var p_59.fst, .var p_60.fst, ())) fun p_61 =>
             .let_ (mkOp (.cmp .ult i64 .bool rfl), (.var p_61.fst, .imm 16#64, ())) fun p_62 =>
             .jnz (.var p_62.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
               (vgVerifyZeroGmLoopExpr p_54.fst nb
                 (.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool])
                    "vg_check_base_recs"
                    (.var hp, .var memBase, .var p_32.fst, .var (BitVec.ofNat 64 nb),
                      .var p_55.fst, ()) fun p_65 =>
                  .jnz (.var p_65.fst)
                    (.call (as := [i64, i64, i64, i64]) (bs := [Ty.bool])
                       "vg_check_clause_evs"
                       (.var hp, .var memBase, .var outOff, .var p_54.fst, ()) fun p_66 =>
                     .jnz (.var p_66.fst)
                       (.call (as := [i64, i64, i64, i64]) (bs := [Ty.bool])
                          "vg_check_bin_evs"
                          (.var hp, .var memBase, .var outOff, .var p_54.fst, ()) fun p_67 =>
                        .jnz (.var p_67.fst)
                          (vgVerifyBaseOkLoopExpr memBase p_32.fst p_54.fst p_55.fst nb
                            (.call (as := [i64, i64, i64, i64]) (bs := [i32])
                               "vg_check_deriv_steps"
                               (.var hp, .var memBase, .var memBytes, .var outOff, ()) fun p =>
                             .let_ (mkOp (.cmp .eq i32 .bool rfl),
                                 (.var p.fst, .imm 0#32, ())) fun p_70 =>
                             .jnz (.var p_70.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
                               (.group (fun _Js =>
                                  .cons (fun (_ : Tup Val []) =>
                                    .let_ (mkOp (.trunc 64 32),
                                        (.var (BitVec.ofNat 64 ns), ())) fun p_72 =>
                                    .ret (.var p.fst, .var p_56.fst, .var p_72.fst, ())) .nil)
                                  fun Js =>
                                .let_ (mkOp (.and i32), (.var flags, .imm 1#32, ())) fun p_71 =>
                                .let_ (mkOp (.cmp .ne i32 .bool rfl),
                                    (.var p_71.fst, .imm 0#32, ())) fun p_72 =>
                                .jnz (.var p_72.fst)
                                  (.let_ (mkOp (.cmp .ne i32 .bool rfl),
                                      (.var p.fst, .imm 2#32, ())) fun p =>
                                   .jnz (.var p.fst) (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))
                                     (.jump Js.fst ()))
                                  (.jump Js.fst ()))))
                          (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ())))
                       (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ())))
                    (.ret (.imm 0#32, .imm 0#64, .imm 0#32, ()))))))) m0 := by
  have hnb32 : nb < 2 ^ 32 := by rw [← hNb]; exact (rdU32At _ _).isLt
  have hnc32 : nc < 2 ^ 32 := by rw [← hNc]; exact (rdU32At _ _).isLt
  have hnbev32 : nbev < 2 ^ 32 := by rw [← hNbev]; exact (rdU32At _ _).isLt
  have hns32 : ns < 2 ^ 32 := by rw [← hNs]; exact (rdU32At _ _).isLt
  exact vg_verify_main_hdr_checks_wp
    (k := fun p32 p54 p55 p56 =>
      vgVerifyMainContExpr hp memBase memBytes outOff p32 p54 p55 p56 nb ns flags)
    hBytes32 houtIn hnb32 hnc32 hnbev32 hns32 (hFail wmem0 m0 hwLen hm0)
    fun hhdr_le hsc_in =>
      vg_verify_main_cont_wp hRd8 hExp hBase hCev hBev hDeriv hx hwLen hBytesCap
        hBytes32 hCap32 houtLen32 houtIn hMagic hVer hNb hNc hNbev hNs hTotB hns32
        hhdr_le hsc_in hm0 hFail hPost

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

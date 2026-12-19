/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivLoops
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivSrcs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Verification Orchestration & Loop Helpers (`Vibesat.Proofs.XorGaussWasm.VerifyLoops`)

Pure congruence helpers (`BaseRowOk`, `baseRecsChecked_congr`, `commitStepTableOk_append`)
and WP lemmas for the two initialization/checking loops (`vg_verify_zero_gm_loop_wp`,
`vg_verify_base_ok_loop_wp`), post-check step verification (`vg_verify_steps_wp`), and
main body (`vg_verify_main_body_wp`) of `vibesat_verify_vxg1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

local macro "mkOp" code:term "," args:term : term =>
  `({ sig := _, code := $code, args := $args })

/-! ## 1. Pure Arithmetic, BitVec & Byte-Memory Helpers -/

private theorem add_mul_add_lt {base k i n j : Nat} (hi : i < n) (hj : j < k) :
    base + k * i + j < base + k * n := by
  have h1 : k * i + j < k * i + k := Nat.add_lt_add_left hj (k * i)
  have h2 : k * i + k ≤ k * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hi
  rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le h1 h2) base

private theorem add_mul_add_le {base k i n : Nat} (hi : i < n) :
    base + k * i + k ≤ base + k * n := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left k hi) base

private theorem le_align_up (n m : Nat) (hm : 0 < m) : n ≤ ((n + (m - 1)) / m) * m := by
  have hdiv := Nat.div_add_mod (n + (m - 1)) m
  rw [Nat.mul_comm] at hdiv
  have h1 : n + (m - 1) < ((n + (m - 1)) / m) * m + m := by
    have := Nat.add_lt_add_left (Nat.mod_lt (n + (m - 1)) hm) (((n + (m - 1)) / m) * m)
    rwa [hdiv] at this
  have h2 : n + m ≤ ((n + (m - 1)) / m) * m + m := by
    have heq : n + (m - 1) + 1 = n + m := by rw [Nat.add_assoc, Nat.sub_add_cancel hm]
    exact heq ▸ h1
  exact Nat.le_of_add_le_add_right h2

private theorem align_up_le (n m : Nat) : ((n + (m - 1)) / m) * m ≤ n + (m - 1) := by
  rw [Nat.mul_comm]; exact Nat.mul_div_le (n + (m - 1)) m

private theorem bv64_off_stride (a k n : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 n * BitVec.ofNat 64 k =
      BitVec.ofNat 64 (a + k * n) := by
  rw [BitVec.mul_comm, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]

private theorem bv64_addr_stride (base : BitVec 64) (a k n : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 n * BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 (a + k * n) := by
  rw [BitVec.add_assoc, bv64_off_stride]

private theorem bv64_ult_ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_loop_measure_lt {j nb : Nat} (hjLt : j < nb) (hnb64 : nb < 2 ^ 64) :
    nb - (BitVec.ofNat 64 j + 1#64).toNat < nb - (BitVec.ofNat 64 j).toNat := by
  rw [← BitVec.ofNat_add, bv64_ofNat_toNat (Nat.lt_of_le_of_lt hjLt hnb64),
    bv64_ofNat_toNat (Nat.lt_trans hjLt hnb64)]
  exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self j)

private theorem sep_mid_eq (P B R : Mem 64 → Prop) : (P ⋆ B ⋆ R) = (B ⋆ (P ⋆ R)) := by
  rw [sep_comm P B, sep_assoc]

private theorem wp_store_wasm_u32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase : BitVec 64} {wmem : List UInt8} {off : Nat} {m : Mem 64}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (ha : a.val = memBase + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ wmem.length) (hfit : wmem.length ≤ 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : ∀ m', (P ⋆ wasmMemBytes memBase (wrU32Bytes wmem off v.val) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i32) v a cont) m := by
  have hm1 : (bytes (memBase + BitVec.ofNat 64 off) ((wmem.drop off).take 4) ⋆
      ((bytes memBase (wmem.take off) ⋆
        bytes (memBase + BitVec.ofNat 64 (off + 4)) (wmem.drop (off + 4))) ⋆ (P ⋆ R))) m := by
    rw [sep_mid_eq, show wasmMemBytes memBase wmem = bytes memBase wmem from rfl,
      bytes_slice memBase wmem off 4 hoff hfit, sep_assoc] at hm
    exact hm
  have hlen : ((wmem.drop off).take 4).length = 4 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)
  refine FC.C0Stepper.wp_store_i32_sep Γ Q X v a cont m _ _ (ha.symm ▸ hm1) hlen fun hm' => ?_
  refine hk _ ?_
  rw [sep_mid_eq, show wasmMemBytes memBase _ = bytes memBase _ from rfl,
    ← take_toBytes4_drop_eq_wrU32Bytes,
    bytes_slice_replace memBase wmem _ off 4 hoff (Int.toBytes_length _ _) hfit, sep_assoc]
  exact ha ▸ hm'

private theorem wp_store_wasm_u8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase : BitVec 64} {wmem : List UInt8} {off : Nat} {m : Mem 64}
    {v : Arg Val i8} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (ha : a.val = memBase + BitVec.ofNat 64 off)
    (hoff : off < wmem.length) (hfit : wmem.length ≤ 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : ∀ m', (P ⋆ wasmMemBytes memBase (wmem.set off (UInt8.ofBitVec v.val)) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m := by
  have hm1 : (bytes (memBase + BitVec.ofNat 64 off) ((wmem.drop off).take 1) ⋆
      ((bytes memBase (wmem.take off) ⋆
        bytes (memBase + BitVec.ofNat 64 (off + 1)) (wmem.drop (off + 1))) ⋆ (P ⋆ R))) m := by
    rw [sep_mid_eq, show wasmMemBytes memBase wmem = bytes memBase wmem from rfl,
      bytes_slice memBase wmem off 1 hoff hfit, sep_assoc] at hm
    exact hm
  have hlen : ((wmem.drop off).take 1).length = 1 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)
  refine FC.C0Stepper.wp_store_i8_sep Γ Q X v a cont m _ _ (ha.symm ▸ hm1) hlen fun hm' => ?_
  refine hk _ ?_
  rw [sep_mid_eq, show wasmMemBytes memBase _ = bytes memBase _ from rfl,
    ← take_toBytes1_drop_eq_set hoff,
    bytes_slice_replace memBase wmem _ off 1 hoff (Int.toBytes_length _ _) hfit, sep_assoc]
  exact ha ▸ hm'

private theorem wp_load_wasm_u32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase : BitVec 64} {wmem : List UInt8} {off : Nat} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (ha : a.val = memBase + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ wmem.length) (hfit : wmem.length ≤ 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At wmem off)) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hm1 : (bytes (memBase + BitVec.ofNat 64 off) ((wmem.drop off).take 4) ⋆
      ((bytes memBase (wmem.take off) ⋆
        bytes (memBase + BitVec.ofNat 64 (off + 4)) (wmem.drop (off + 4))) ⋆ (P ⋆ R))) m := by
    rw [sep_mid_eq, show wasmMemBytes memBase wmem = bytes memBase wmem from rfl,
      bytes_slice memBase wmem off 4 hoff hfit, sep_assoc] at hm
    exact hm
  have hlen : ((wmem.drop off).take 4).length = 4 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)
  have hload := FC.C0Stepper.loadVal_bits_of_bytes (n := 32) hm1 hlen FC.C0Stepper.ty_bytes_le_u64_4
  rw [int_ofBytes_take4_drop_eq_rdU32At hoff, ← ha] at hload
  exact ⟨rdU32At wmem off, hload, hk⟩

/-! ## 2. Pure Congruence & Commit-Table Helpers -/

private theorem baseRecVars_length (wmem : List UInt8) (baseOff b : Nat) :
    (baseRecVars wmem baseOff b).length = baseRecK wmem baseOff b :=
  (List.length_map _).trans List.length_range

private theorem gotMaskSound_of_zeros {wmem : List UInt8} {baseOff gmOff nb : Nat}
    {F_cur : List (List Nat)} (hz : ∀ b < nb, rdU32At wmem (gmOff + 4 * b) = 0#32) :
    GotMaskSound wmem baseOff gmOff nb F_cur := fun b hb _ _ _ hlsb => by
  rw [hz b hb, BitVec.getLsbD_zero] at hlsb
  exact False.elim (Bool.false_ne_true hlsb)

private theorem baseRecsChecked_congr {w1 w2 : List UInt8}
    {baseOff roOff nb : Nat} {F_cur : List (List Nat)}
    {curVars : Nat} {vals : List (BitVec 8)}
    (h : BaseRecsChecked w1 baseOff roOff nb F_cur curVars vals)
    (hRec : ∀ i < baseOff + 32 * nb, w2[i]? = w1[i]?)
    (hRo : ∀ b < nb, w2[roOff + b]? = w1[roOff + b]?) :
    BaseRecsChecked w2 baseOff roOff nb F_cur curVars vals := fun b hb => by
  rcases h b hb with ⟨hwf, hk1, hkne⟩
  have hRecB : ∀ j < 32, w2[baseOff + 32 * b + j]? = w1[baseOff + 32 * b + j]? :=
    fun _ hj => hRec _ (add_mul_add_lt hb hj)
  obtain ⟨heqKind, _, heqRhs, heqVars⟩ := baseRec_congr hRecB (baseRecWf_k_le5 hwf)
  have heqRo : rdU8 w2 (roOff + b) = rdU8 w1 (roOff + b) := rdU8_congr (hRo b hb)
  refine ⟨baseRecWf_congr hRecB hwf, fun h1 => ?_, fun hne => ?_⟩
  · rw [heqKind] at h1; rw [heqRo, heqVars, heqRhs]; exact hk1 h1
  · rw [heqKind] at hne; rw [heqRo]; exact hkne hne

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
    BaseRowOk w2 baseOff roOff curVars F_cur b := fun h1 => by
  rw [rdU8_congr hRo] at h1
  rcases h h1 with ⟨hk1, hk5, hrhs, hvs, hsnd⟩
  obtain ⟨_, heqK, heqRhs, heqVars⟩ :=
    baseRec_congr (fun _ hj => hRec _ (Nat.add_lt_add_left hj _)) hk5
  rw [heqK, heqRhs, heqVars]; exact ⟨hk1, hk5, hrhs, hvs, hsnd⟩

public theorem bytes_append_elim {a : BitVec 64} {bs1 bs2 : List UInt8} {m : Mem 64}
    (hle : bs1.length + bs2.length ≤ 2 ^ 64)
    (hm : (bytes a bs1 ⋆ bytes (a + BitVec.ofNat 64 bs1.length) bs2) m) :
    bytes a (bs1 ++ bs2) m :=
  bytes_append_imp a bs1 bs2 hle m hm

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
    congrArg BitVec.toNat (rdU32At_append_left (Nat.le_trans (add_mul_add_le hs) hso))
  dsimp only; rw [hsc_lt]
  obtain ⟨hnSrcs_eq, houtK_eq, hrhs_eq, hovs_eq⟩ :=
    derivStep_congr (fun _ hi => List.getElem?_append_left hi) hscEnd
  rw [hnSrcs_eq, houtK_eq, hrhs_eq, hovs_eq]
  exact ⟨houtK, hrhs, Nat.le_trans hscEnd hmem, hpair, hlt, hsnd⟩

private theorem vxg_hdr_rd32_eq {w1 w0 : List UInt8} {outOff outLen gmOff d : Nat}
    (hout32 : 32 ≤ outLen) (houtGm : outOff + outLen ≤ gmOff)
    (hw : ∀ i < gmOff, w1[i]? = w0[i]?) (hd : d + 4 ≤ 32) :
    rdU32At w1 (outOff + d) = rdU32At w0 (outOff + d) :=
  rdU32At_congr fun k hk => hw _ <| Nat.lt_of_lt_of_le
    (Nat.add_assoc outOff d k ▸
      Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk d) hd) outOff)
    (Nat.le_trans (Nat.add_le_add_left hout32 outOff) houtGm)

private theorem vxg_hdr_rd16_eq {w1 w0 : List UInt8} {outOff outLen gmOff d : Nat}
    (hout32 : 32 ≤ outLen) (houtGm : outOff + outLen ≤ gmOff)
    (hw : ∀ i < gmOff, w1[i]? = w0[i]?) (hd : d + 2 ≤ 32) :
    rdU16At w1 (outOff + d) = rdU16At w0 (outOff + d) :=
  rdU16At_congr fun k hk => hw _ <| Nat.lt_of_lt_of_le
    (Nat.add_assoc outOff d k ▸
      Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk d) hd) outOff)
    (Nat.le_trans (Nat.add_le_add_left hout32 outOff) houtGm)

private theorem vxg1Layout_of_hdr_eq {w w0 : List UInt8}
    {memBytes memCap outOff outLen gmOff nb nc nbev ns : Nat}
    (hwLen : w.length = memCap) (hBytesCap : memBytes ≤ memCap) (hBytes32 : memBytes < 2 ^ 32)
    (hout32 : 32 ≤ outLen) (houtIn : outOff + outLen ≤ memBytes)
    (houtGm : outOff + outLen ≤ gmOff)
    (hMagic : rdU32At w0 outOff = vxgMagic) (hVer : rdU16At w0 (outOff + 4) = 1#32)
    (hNb : (rdU32At w0 (outOff + 8)).toNat = nb) (hNc : (rdU32At w0 (outOff + 12)).toNat = nc)
    (hNbev : (rdU32At w0 (outOff + 16)).toNat = nbev) (hNs : (rdU32At w0 (outOff + 20)).toNat = ns)
    (hTotB : (rdU32At w0 (outOff + 24)).toNat = outLen)
    (hhdr_le : vxgStepsOff outOff nb nc nbev ≤ outOff + outLen)
    (hsc_in : vxgTqOff outOff outLen nb ns + 64 ≤ memBytes)
    (hw : ∀ i < gmOff, w[i]? = w0[i]?) :
    vxgNBase w outOff = nb ∧ vxgNCev w outOff = nc ∧ vxgNBev w outOff = nbev ∧
      vxgNSteps w outOff = ns ∧ vxgOutLen w outOff = outLen ∧
        Vxg1Layout w memBytes memCap outOff outLen := by
  have hnb : vxgNBase w outOff = nb := by
    unfold vxgNBase; rw [vxg_hdr_rd32_eq hout32 houtGm hw (by decide)]; exact hNb
  have hnc : vxgNCev w outOff = nc := by
    unfold vxgNCev; rw [vxg_hdr_rd32_eq hout32 houtGm hw (by decide)]; exact hNc
  have hnbev : vxgNBev w outOff = nbev := by
    unfold vxgNBev; rw [vxg_hdr_rd32_eq hout32 houtGm hw (by decide)]; exact hNbev
  have hns : vxgNSteps w outOff = ns := by
    unfold vxgNSteps; rw [vxg_hdr_rd32_eq hout32 houtGm hw (by decide)]; exact hNs
  have htot : vxgOutLen w outOff = outLen := by
    unfold vxgOutLen; rw [vxg_hdr_rd32_eq hout32 houtGm hw (by decide)]; exact hTotB
  refine ⟨hnb, hnc, hnbev, hns, htot,
    { wmem_len := hwLen
      bytes_le_cap := hBytesCap
      bytes_lt32 := hBytes32
      outLen_ge32 := hout32
      out_in_bytes := houtIn
      magic_eq := by
        have h0 := vxg_hdr_rd32_eq (d := 0) hout32 houtGm hw (by decide)
        rw [Nat.add_zero] at h0; exact h0.trans hMagic
      ver_eq := (vxg_hdr_rd16_eq hout32 houtGm hw (by decide)).trans hVer
      totB_eq := htot
      hdr_le_out := by rw [hnb, hnc, hnbev]; exact hhdr_le
      sc_in_bytes := by rw [hnb, hns]; exact hsc_in }⟩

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
  have htq : soOff + 4 * ns ≤ memBytes := by
    have hsc_in := hLay.sc_in_bytes
    rw [← hnb_eq, ← hns_eq] at hsc_in
    rw [hsoOff_eq]
    exact Nat.le_trans (Nat.le_add_right _ 64) hsc_in
  refine ⟨hwLen, Nat.le_trans htq hbytesCap, fun s hs => ?_⟩
  rcases (hPool.2 s hs).2 with ⟨_, _, hok, hrhs, hscEnd, hpair, hlt, hsnd⟩
  have houtCap : outEnd ≤ memCap := Nat.le_trans (houtEnd_eq ▸ hLay.out_in_bytes) hbytesCap
  exact ⟨hok, hrhs, Nat.le_trans hscEnd houtCap, hpair, hlt, hsnd⟩

/-! ## 3. Zero-Mask Loop & Base-Row Check Loop -/

@[expose] public noncomputable def vgVerifyZeroGmLoopExpr (gmPtr : BitVec 64) (nb : Nat)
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
    {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 : List UInt8}
    {memBase gmPtr : BitVec 64} {memCap gmOff roOff nb : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {after : Expr Val Cont [i32, i64, i32]} {Q : Post [i32, i64, i32]} {X : XPost}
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
  have hnb64 : nb < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left nb (by decide))
        (hgmRo ▸ Nat.le_add_left (4 * nb) gmOff)) hroCap) hw64
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (j64, ()) m' =>
    ∃ j wmemCur, j64 = BitVec.ofNat 64 j ∧ j ≤ nb ∧ wmemCur.length = memCap ∧
      (∀ i < gmOff, wmemCur[i]? = wmem0[i]?) ∧
      (∀ i, roOff ≤ i → wmemCur[i]? = wmem0[i]?) ∧
      (∀ b < j, rdU32At wmemCur (gmOff + 4 * b) = 0#32) ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemCur ⋆ R) m'
  unfold vgVerifyZeroGmLoopExpr
  refine wp_loop_inv Inv (fun (j64, ()) _ => nb - j64.toNat) ?_ ?_
  · intro J hJ
    exact hJ (0#64, ()) m ⟨0, wmem0, rfl, Nat.zero_le _, hwLen, fun _ _ => rfl,
      fun _ _ => rfl, fun _ hb => absurd hb (Nat.not_lt_zero _), hm⟩
  · rintro J ⟨j64, ⟨⟩⟩ m' ⟨j, wmemCur, rfl, hjLe, hwCurLen, hwPre, hwPost, hz, hm'⟩ ih
    have hj64 : j < 2 ^ 64 := Nat.lt_of_le_of_lt hjLe hnb64
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hjLt : j < nb := of_decide_eq_true (bv64_ult_ofNat_eq hj64 hnb64 ▸ hc)
      have hfitRo : gmOff + 4 * j + 4 ≤ roOff := hgmRo ▸ add_mul_add_le hjLt
      have hfit : gmOff + 4 * j + 4 ≤ wmemCur.length :=
        hwCurLen.symm ▸ Nat.le_trans hfitRo hroCap
      refine wp_store_wasm_u32 (bv64_addr_stride memBase gmOff 4 j) hfit
        (Nat.le_of_lt (hwCurLen.symm ▸ hw64)) hm' fun mNext hmNext => ?_
      refine ih (BitVec.ofNat 64 j + 1#64, ()) mNext (bv64_loop_measure_lt hjLt hnb64)
        ⟨j + 1, wrU32Bytes wmemCur (gmOff + 4 * j) 0#32, (BitVec.ofNat_add j 1).symm, hjLt,
          (wrU32Bytes_length hfit).trans hwCurLen,
          fun i hi => (wrU32Bytes_getElem?_ne hfit
            (Or.inl (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))).trans (hwPre i hi),
          fun i hi => (wrU32Bytes_getElem?_ne hfit
            (Or.inr (Nat.le_trans hfitRo hi))).trans (hwPost i hi),
          fun b hb => ?_, hmNext⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt | rfl
      · rw [rdU32At_congr fun k hk => wrU32Bytes_getElem?_ne hfit (Or.inl (add_mul_add_lt hlt hk))]
        exact hz b hlt
      · exact rdU32At_wrU32Bytes_self hfit
    · have hjEq : j = nb :=
        Nat.le_antisymm hjLe
          (Nat.le_of_not_lt (of_decide_eq_false (bv64_ult_ofNat_eq hj64 hnb64 ▸ hc)))
      subst hjEq
      exact hAfter wmemCur m' hwCurLen hwPre hwPost hz hm'

@[expose] public noncomputable def vgVerifyBaseOkLoopExpr
    (memBase basePtr gmPtr roPtr : BitVec 64) (nb : Nat)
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
  have hroLeCap : roOff ≤ memCap := Nat.le_trans (Nat.le_add_right roOff nb) hroCap
  have hnb64 : nb < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left nb roOff) hroCap) hw64
  have hgmLeRo : gmOff ≤ roOff := hgmRo ▸ Nat.le_add_right gmOff (4 * nb)
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (b64, ()) m' =>
    ∃ b wmemCur, b64 = BitVec.ofNat 64 b ∧ b ≤ nb ∧ wmemCur.length = memCap ∧
      (∀ i < roOff, wmemCur[i]? = wmemInit[i]?) ∧
      (∀ i, roOff + b ≤ i → i < memCap → wmemCur[i]? = wmemInit[i]?) ∧
      (∀ b0 < b, BaseRowOk wmemCur baseOff roOff h.cur_vars.toNat F_cur b0) ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemCur ⋆ R) m'
  unfold vgVerifyBaseOkLoopExpr
  refine wp_loop_inv Inv (fun (b64, ()) _ => nb - b64.toNat) ?_ ?_
  · intro J hJ
    exact hJ (0#64, ()) m ⟨0, wmemInit, rfl, Nat.zero_le _, hwLen, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ hb => absurd hb (Nat.not_lt_zero _), hm⟩
  · rintro J ⟨b64, ⟨⟩⟩ m' ⟨b, wmemCur, rfl, hbLe, hwCurLen, hwPre, hwPost, hRows, hm'⟩ ih
    have hb64 : b < 2 ^ 64 := Nat.lt_of_le_of_lt hbLe hnb64
    have hwCur64 : wmemCur.length < 2 ^ 64 := hwCurLen ▸ hw64
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hbLt : b < nb := of_decide_eq_true (bv64_ult_ofNat_eq hb64 hnb64 ▸ hc)
      have hrecRo : baseOff + 32 * b + 32 ≤ roOff :=
        Nat.le_trans (Nat.le_trans (add_mul_add_le hbLt) hbaseGm) hgmLeRo
      have hrecLen : baseOff + 32 * b + 32 ≤ wmemCur.length :=
        hwCurLen.symm ▸ Nat.le_trans hrecRo hroLeCap
      have hrec_lt (d : Nat) (hd : d < 32) : baseOff + 32 * b + d < roOff :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) hrecRo
      have hrec_lt64 (d : Nat) (hd : d < 32) : baseOff + 32 * b + d < 2 ^ 64 :=
        Nat.lt_trans (hrec_lt d hd) (Nat.lt_of_le_of_lt hroLeCap hw64)
      have hrec_fit (d : Nat) (hd : d < 32) :
          (BitVec.ofNat 64 (baseOff + 32 * b + d)).toNat + 1 ≤ wmemCur.length := by
        rw [bv64_ofNat_toNat (hrec_lt64 d hd)]
        exact Nat.le_trans (Nat.add_le_add_left hd _) hrecLen
      have haddr0 : BitVec.ofNat 64 baseOff + BitVec.ofNat 64 b * 32#64 =
          BitVec.ofNat 64 (baseOff + 32 * b) := bv64_off_stride baseOff 32 b
      rw [wp_let_mul_eq, wp_let_add_eq]
      dsimp only [Arg.val, lift2]
      rw [haddr0]
      refine prep_vg_rd8 hRd8 (hrec_fit 0 (by decide)) hwCur64 hm' ?_
      refine wp_join0 (fun m_ => ∃ wmemNext, wmemNext.length = memCap ∧
          (∀ i < roOff, wmemNext[i]? = wmemInit[i]?) ∧
          (∀ i, roOff + (b + 1) ≤ i → i < memCap → wmemNext[i]? = wmemInit[i]?) ∧
          (∀ b0 < b + 1, BaseRowOk wmemNext baseOff roOff h.cur_vars.toNat F_cur b0) ∧
          (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemNext ⋆ R) m_)
          ?_ fun JsNext hJsNext => ?_
      · rintro _ m_ ⟨wmemNext, hwNLen, hwNPre, hwNPost, hRowsN, hmNext⟩
        exact ih (BitVec.ofNat 64 b + 1#64, ()) m_ (bv64_loop_measure_lt hbLt hnb64)
          ⟨b + 1, wmemNext, (BitVec.ofNat_add b 1).symm, hbLt,
            hwNLen, hwNPre, hwNPost, hRowsN, hmNext⟩
      · refine wp_join0_same
          (baseRecKind wmemInit baseOff b = 2 ∨ baseRecKind wmemInit baseOff b = 3)
          ?_ fun JsChk hJsChk => ?_
        · intro _ hkind
          have hFailCur : Q (0#32, 0#64, 0#32, ()) m' := hFail wmemCur m' hwCurLen hm'
          have hgmFit : gmOff + 4 * b + 4 ≤ wmemCur.length :=
            hwCurLen.symm ▸ Nat.le_trans (hgmRo ▸ add_mul_add_le hbLt) hroLeCap
          have hro_in : roOff + b < wmemCur.length :=
            hwCurLen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbLt roOff) hroCap
          dsimp only [Blocks.get_here]
          rw [wp_let_add_eq]
          dsimp only [Arg.val, lift2]
          rw [← BitVec.ofNat_add]
          refine prep_vg_rd8 hRd8 (hrec_fit 1 (by decide)) hwCur64 hm' ?_
          rw [wp_let_add_eq]
          dsimp only [Arg.val, lift2]
          rw [← BitVec.ofNat_add]
          refine prep_vg_rd8 hRd8 (hrec_fit 2 (by decide)) hwCur64 hm' ?_
          rw [wp_let_mul_eq, wp_let_add_eq]
          dsimp only [Arg.val, lift2]
          refine wp_load_wasm_u32 (bv64_addr_stride memBase gmOff 4 b) hgmFit
            (Nat.le_of_lt hwCur64) hm' ?_
          refine wp_call_of_spec _ _ (hExp _ m' _ X ?_)
          dsimp only [vgExpectedMaskSpec]
          refine ⟨fun _ => hFailCur, fun hne_f => ?_⟩
          rw [wp_let_add_eq, wp_let_trunc_eq]
          dsimp only [Arg.val, lift2]
          refine wp_store_wasm_u8 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl) hro_in
            (Nat.le_of_lt hwCur64) hm' fun mSt hmSt => ?_
          let wmemNext := wmemCur.set (roOff + b) (UInt8.ofBitVec 1#8)
          have hmask_raw : rdU32At wmemCur (gmOff + 4 * b) =
              vgExpectedMask
                (BitVec.ofNat 32
                  (rdU8 wmemCur (BitVec.ofNat 64 (baseOff + 32 * b + 1)).toNat).toNat)
                (BitVec.ofNat 32
                  (rdU8 wmemCur (BitVec.ofNat 64 (baseOff + 32 * b + 2)).toNat).toNat) :=
            Decidable.of_not_not (of_decide_eq_false hne_f)
          rw [bv64_ofNat_toNat (hrec_lt64 1 (by decide)),
            bv64_ofNat_toNat (hrec_lt64 2 (by decide))] at hmask_raw
          have hmaskEq :
              (rdU32At wmemCur (gmOff + 4 * b) &&& vgExpectedMask
                (BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b + 1)).toNat)
                (BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b + 2)).toNat)) =
              vgExpectedMask
                (BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b + 1)).toNat)
                (BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b + 2)).toNat) := by
            rw [hmask_raw, BitVec.and_self]
          have hwNextLen : wmemNext.length = memCap := List.length_set.trans hwCurLen
          have hwNextPre : ∀ i < roOff, wmemNext[i]? = wmemInit[i]? := fun i hi => by
            rw [List.getElem?_set_ne
              (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right roOff b)))]
            exact hwPre i hi
          have hwNextPost : ∀ i, roOff + (b + 1) ≤ i → i < memCap →
              wmemNext[i]? = wmemInit[i]? := fun i hi hcap => by
            have hle : roOff + b + 1 ≤ i := Nat.add_assoc roOff b 1 ▸ hi
            rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_succ_le hle))]
            exact hwPost i (Nat.le_trans (Nat.le_succ _) hle) hcap
          have hRowB : BaseRowOk wmemNext baseOff roOff h.cur_vars.toNat F_cur b := fun _ => by
            rcases (hRecs b hbLt).1 with ⟨hrhs, hwfRest⟩
            have hk1 : baseRecKind wmemInit baseOff b ≠ 1 := by
              rcases hkind with h0 | h0 <;> rw [h0] <;> decide
            rw [ite_eq_right hk1] at hwfRest
            rcases hwfRest with ⟨hkKind, _, hvsLt⟩
            have hk2 : 2 ≤ baseRecK wmemInit baseOff b := by
              rcases hkKind with ⟨_, h0⟩ | ⟨_, h0, _⟩
              · rw [h0]; decide
              · exact h0
            have hk5 : baseRecK wmemInit baseOff b ≤ 5 := by
              rcases hkKind with ⟨_, h0⟩ | ⟨_, _, h0⟩
              · rw [h0]; decide
              · exact h0
            have heqK : (rdU8 wmemCur (baseOff + 32 * b + 1)).toNat =
                baseRecK wmemInit baseOff b :=
              congrArg UInt8.toNat (rdU8_congr (hwPre _ (hrec_lt 1 (by decide))))
            have heqRhs : (rdU8 wmemCur (baseOff + 32 * b + 2)).toNat =
                (baseRecRhs wmemInit baseOff b).toNat := by
              dsimp only [baseRecRhs]
              rw [rdU8_congr (hwPre _ (hrec_lt 2 (by decide))), BitVec.toNat_ofNat]
              exact (Nat.mod_eq_of_lt (rdU8 _ _).toBitVec.isLt).symm
            have heqGm : rdU32At wmemCur (gmOff + 4 * b) =
                rdU32At wmemInit (gmOff + 4 * b) :=
              rdU32At_congr fun k hk => hwPre _ (hgmRo ▸ add_mul_add_lt hbLt hk)
            rw [heqK, heqRhs, heqGm] at hmaskEq
            have hsndInit : XorVarsSound (cnfOfClauses F_cur)
                (baseRecVars wmemInit baseOff b)
                (baseRecRhs wmemInit baseOff b == 1#8) :=
              xorVarsSound_of_gotMask hk2 hk5 (baseRecVars_length wmemInit baseOff b) hrhs hmaskEq
                (fun midx hmidx hlsb => (hGot b hbLt hkind midx hmidx hlsb).2)
            obtain ⟨_, heqK2, heqRhs2, heqVars2⟩ :=
              baseRec_congr (fun j hj => hwNextPre _ (hrec_lt j hj)) hk5
            rw [heqK2, heqRhs2, heqVars2]
            exact ⟨Nat.le_trans (by decide : 1 ≤ 2) hk2, hk5, hrhs,
              fun v hv => (hvsLt v hv).1, hsndInit⟩
          have hRowsNext : ∀ b0 < b + 1, BaseRowOk wmemNext baseOff roOff
              h.cur_vars.toNat F_cur b0 := fun b0 hb0 => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb0) with hlt | rfl
            · exact baseRowOk_congr (hRows b0 hlt)
                (fun i hi => List.getElem?_set_ne (Nat.ne_of_gt
                  (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_trans
                    (add_mul_add_le (Nat.lt_trans hlt hbLt)) hbaseGm)
                    (Nat.le_trans hgmLeRo (Nat.le_add_right roOff b))))))
                (List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hlt roOff)))
            · exact hRowB
          exact hJsNext mSt ⟨wmemNext, hwNextLen, hwNextPre, hwNextPost, hRowsNext, hmSt⟩
        · have hkind_iff (k : Nat) (hk32 : k < 2 ^ 32) :
              BitVec.ofNat 32 (rdU8 wmemCur (BitVec.ofNat 64 (baseOff + 32 * b)).toNat).toNat =
                BitVec.ofNat 32 k ↔ baseRecKind wmemInit baseOff b = k := by
            have h0lt : baseOff + 32 * b < roOff := by
              simpa [Nat.add_zero] using hrec_lt 0 (by decide)
            have h0lt64 : baseOff + 32 * b < 2 ^ 64 :=
              Nat.lt_trans h0lt (Nat.lt_of_le_of_lt hroLeCap hw64)
            have hk32' : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 2 ^ 32 :=
              Nat.lt_trans (rdU8 _ _).toBitVec.isLt (by decide : 256 < 2 ^ 32)
            dsimp only [baseRecKind]
            rw [bv64_ofNat_toNat h0lt64, ← rdU8_congr (hwPre _ h0lt)]
            exact ⟨fun heq => by
              have h1 := congrArg BitVec.toNat heq
              rwa [Kissat.Proofs.Common.bv32_ofNat_toNat hk32',
                Kissat.Proofs.Common.bv32_ofNat_toNat hk32] at h1,
              fun heq => BitVec.eq_of_toNat_eq (by
                rw [Kissat.Proofs.Common.bv32_ofNat_toNat hk32',
                  Kissat.Proofs.Common.bv32_ofNat_toNat hk32, heq])⟩
          refine ⟨fun h2 => hJsChk (Or.inl ((hkind_iff 2 (by decide)).mp (of_decide_eq_true h2))),
            fun _ => ⟨fun h3 =>
              hJsChk (Or.inr ((hkind_iff 3 (by decide)).mp (of_decide_eq_true h3))),
            fun _ => ?_⟩⟩
          have hroCapB : roOff + b < memCap :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbLt roOff) hroCap
          have hRowB : BaseRowOk wmemCur baseOff roOff h.cur_vars.toNat F_cur b := fun h1 => by
            rcases hRecs b hbLt with ⟨hwf, hRec1, hRecNe⟩
            by_cases hk1 : baseRecKind wmemInit baseOff b = 1
            · rcases hwf with ⟨hrhs, hwf1⟩
              rw [ite_eq_left hk1] at hwf1
              rcases hwf1 with ⟨hk_eq1, hv0, _⟩
              have hvs_eq : baseRecVars wmemInit baseOff b =
                  [(rdU32At wmemInit (baseOff + 32 * b + 12)).toNat] := by
                dsimp only [baseRecVars]
                change (List.range (baseRecK wmemInit baseOff b)).map _ = _
                rw [hk_eq1]; rfl
              have hokInit : BaseRowOk wmemInit baseOff roOff h.cur_vars.toNat F_cur b :=
                fun _ => ⟨Nat.le_of_eq hk_eq1.symm, hk_eq1 ▸ (by decide : 1 ≤ 5), hrhs,
                  fun v hv => by
                    rw [hvs_eq, List.mem_singleton] at hv; exact hv ▸ hv0, (hRec1 hk1).2⟩
              exact baseRowOk_congr hokInit (fun i hi => hwPre i (Nat.lt_of_lt_of_le hi hrecRo))
                (hwPost (roOff + b) (Nat.le_refl _) hroCapB) h1
            · rw [rdU8_congr (hwPost (roOff + b) (Nat.le_refl _) hroCapB), hRecNe hk1] at h1
              exact absurd h1 (by decide)
          have hRowsNext :
              ∀ b0 < b + 1, BaseRowOk wmemCur baseOff roOff h.cur_vars.toNat F_cur b0 :=
            fun b0 hb0 => by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb0) with hlt | rfl
              · exact hRows b0 hlt
              · exact hRowB
          exact hJsNext m' ⟨wmemCur, hwCurLen, hwPre,
            fun i hi hcap => hwPost i (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ b) roOff) hi)
              hcap, hRowsNext, hm'⟩
    · have hbEq : b = nb :=
        Nat.le_antisymm hbLe
          (Nat.le_of_not_lt (of_decide_eq_false (bv64_ult_ofNat_eq hb64 hnb64 ▸ hc)))
      subst hbEq
      exact hAfter wmemCur m' hwCurLen hwPre hwPost hRows hm'

/-! ## 4. Verification Tail & Main Body -/

private noncomputable def vgVerifyStepsExpr
    (hp memBase memBytes outOff p32 p54 p55 p56 : BitVec 64)
    (nb ns : Nat) (flags : BitVec 32) : Expr Val Cont [i32, i64, i32] :=
  vgVerifyBaseOkLoopExpr memBase p32 p54 p55 nb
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
          (.jump Js.fst ())))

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
      (vgVerifyStepsExpr hp memBase memBytes outOff
        (BitVec.ofNat 64 baseOff) (memBase + BitVec.ofNat 64 gmOff)
        (memBase + BitVec.ofNat 64 roOff) (memBase + BitVec.ofNat 64 soOff) nb ns flags) m4 := by
  subst houtEnd_eq; subst hbaseOff_eq; subst hgmOff_eq; subst hroOff_eq; subst hsoOff_eq
  unfold vgVerifyStepsExpr
  refine vg_verify_base_ok_loop_wp hRd8 hExp hx hm4Len memCap.isLt rfl rfl rfl
    hbaseGm hgmRo hroCap hRecs4 hGot4' hm4 hFail ?_
  intro wmem5 m5 hm5Len hw5Pre _hw5Post hRows5 hm5
  have hgmLeRo : vxgScBase outOff.toNat outLen.toNat ≤ vxgRowOkOff outOff.toNat outLen.toNat nb :=
    hgmRo ▸ Nat.le_add_right _ _
  have hw5_hdr : ∀ i < vxgScBase outOff.toNat outLen.toNat, wmem5[i]? = wmem0[i]? := fun i hi =>
    (hw5Pre i (Nat.lt_of_lt_of_le hi hgmLeRo)).trans (hw4_hdr i hi)
  obtain ⟨hnb5, _, _, hns5, htot5, hLay5⟩ := vxg1Layout_of_hdr_eq hm5Len hBytesCap hBytes32
    houtLen32 houtIn houtGm hMagic hVer hNb hNc hNbev hNs hTotB hhdr_le hsc_in hw5_hdr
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
    rw [htot5, hnb5]; exact fun b hb h1 => hRows5 b hb h1
  refine wp_call_of_spec _ _ (hDeriv (hp, memBase, memBytes, outOff, ()) m5 _ X
    ⟨F0, F_cur, h, ext, vs, wmem5, R, hx, hm5Len.symm ▸ hCap32,
      by rw [htot5, hm5Len]; exact hLay5, hBaseRows5, hm5, ?_⟩)
  intro res wmem6 m6 hw6Len hw6Pre hres hOk6 hm6
  have hm6Len : wmem6.length = memCap.toNat := hw6Len.trans hm5Len
  have hw6_hdr : ∀ i < vxgScBase outOff.toNat outLen.toNat, wmem6[i]? = wmem0[i]? := fun i hi =>
    (hw6Pre i (by
      rw [htot5, hnb5]
      exact Nat.lt_of_lt_of_le hi (Nat.le_trans hgmLeRo (Nat.le_add_right _ _)))).trans
      (hw5_hdr i hi)
  obtain ⟨hnb6, _, _, hns6, _, hLay6⟩ := vxg1Layout_of_hdr_eq hm6Len hBytesCap hBytes32
    houtLen32 houtIn houtGm hMagic hVer hNb hNc hNbev hNs hTotB hhdr_le hsc_in hw6_hdr
  have hFail6 : Q (0#32, 0#64, 0#32, ()) m6 := hFail wmem6 m6 hm6Len hm6
  refine ⟨fun _ => hFail6, fun hne0_f => ?_⟩
  have hne0 : res ≠ 0#32 := of_decide_eq_false hne0_f
  rcases hOk6 hne0 with ⟨hPool6, hUnsat6⟩
  rw [htot5, hnb5, hns5] at hPool6
  have hCmt6 := xorRowPool_to_commitStepTableOk hm6Len hBytesCap hLay6
    hnb6.symm hns6.symm rfl rfl hPool6
  refine wp_join0_same_unit (fun _ => ?_)
    (fun _ hJs => ⟨fun _ => ⟨fun _ => hFail6, fun _ => hJs⟩, fun _ => hJs⟩)
  have hnsTrunc : (BitVec.ofNat 64 ns).setWidth 32 = BitVec.ofNat 32 ns :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, bv64_ofNat_toNat (Nat.lt_trans hns32 (by decide)),
        BitVec.toNat_ofNat])
  dsimp only [Blocks.get_here, wp, Op.wp, OpCode.wp, vals, Arg.val]
  rw [hnsTrunc]
  refine hPost res (memBase + BitVec.ofNat 64 (vxgStepOffOff outOff.toNat outLen.toNat nb ns))
    (BitVec.ofNat 32 ns) m6 hres (fun h0 => absurd h0 hne0) fun _ =>
    ⟨wmem6, hm6Len, hm6, fun hr2 => let ⟨_, _, _, _, hu⟩ := hUnsat6 hr2; hu,
      Or.inr ⟨vxgStepOffOff outOff.toNat outLen.toNat nb ns, rfl,
        by rw [Kissat.Proofs.Common.bv32_ofNat_toNat hns32]; exact hCmt6⟩⟩

private noncomputable def vgVerifyMainContExpr
    (hp memBase memBytes outOff p32 p54 p55 p56 : BitVec 64)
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
             (vgVerifyStepsExpr hp memBase memBytes outOff p32 p54 p55 p56 nb ns flags)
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
  have houtGm : outEnd ≤ gmOff := le_align_up outEnd 16 (by decide)
  have hbaseGm : baseOff + 32 * nb ≤ gmOff :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (12 * nc)) (Nat.le_add_right _ (16 * nbev)))
      (Nat.le_trans hhdr_le houtGm)
  have hgmRo : gmOff + 4 * nb = roOff := rfl
  have hroCap : roOff + nb ≤ memCap.toNat := by
    have h1 : roOff + nb ≤ tqOff :=
      Nat.le_trans
        (Nat.add_le_add_left
          (Nat.le_trans (Nat.le_add_right nb ns) (le_align_up (nb + ns) 4 (by decide))) roOff)
        (Nat.le_add_right _ (4 * ns))
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 64) hsc_in) hBytesCap)
  have hroLeCap : roOff ≤ memCap.toNat := Nat.le_trans (Nat.le_add_right roOff nb) hroCap
  have hgmLeRo : gmOff ≤ roOff := hgmRo ▸ Nat.le_add_right gmOff (4 * nb)
  refine vg_verify_zero_gm_loop_wp hwLen memCap.isLt rfl hgmRo hroLeCap hm0 ?_
  intro wmem1 m1 hw1Len hw1Pre _hw1Post hz1 hm1
  have hbaseOff_toNat : (BitVec.ofNat 64 baseOff).toNat = baseOff :=
    bv64_ofNat_toNat (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right baseOff (32 * nb))
        (Nat.le_trans hbaseGm (Nat.le_trans hgmLeRo hroLeCap))) memCap.isLt)
  have hnb_toNat : (BitVec.ofNat 64 nb).toNat = nb :=
    bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left nb roOff) hroCap)
      memCap.isLt)
  refine wp_call_of_spec _ _ (hBase
    (hp, memBase, BitVec.ofNat 64 baseOff, BitVec.ofNat 64 nb,
      memBase + BitVec.ofNat 64 roOff, ()) m1 _ X
    ⟨F0, F_cur, h, ext, vs, wmem1, memCap.toNat, roOff, R, hx, hw1Len, hCap32, rfl,
      by rw [hbaseOff_toNat, hnb_toNat]; exact Nat.le_trans hbaseGm hgmLeRo,
      by rw [hnb_toNat]; exact hroCap, hm1, ?_⟩)
  intro ok1 wmem2 m2 hw2Len hw2Pre _hw2Post hRecs2 hm2
  have hm2Len : wmem2.length = memCap.toNat := hw2Len.trans hw1Len
  refine ⟨fun hok1 => ?_, fun _ => hFail wmem2 m2 hm2Len hm2⟩
  have hRecsOk : BaseRecsChecked wmem2 baseOff roOff nb F_cur h.cur_vars.toNat vs.values := by
    have hr := hRecs2 hok1; rwa [hbaseOff_toNat, hnb_toNat] at hr
  have hGot2 : GotMaskSound wmem2 baseOff gmOff nb F_cur :=
    gotMaskSound_of_zeros fun b hb => by
      rw [rdU32At_congr fun k hk => hw2Pre _ (hgmRo ▸ add_mul_add_lt hb hk)]; exact hz1 b hb
  have hw2_hdr : ∀ i < gmOff, wmem2[i]? = wmem0[i]? := fun i hi =>
    (hw2Pre i (Nat.lt_of_lt_of_le hi hgmLeRo)).trans (hw1Pre i hi)
  have hnb2 : vxgNBase wmem2 outOff.toNat = nb := by
    unfold vxgNBase; rw [vxg_hdr_rd32_eq houtLen32 houtGm hw2_hdr (by decide)]; exact hNb
  have hnc2 : vxgNCev wmem2 outOff.toNat = nc := by
    unfold vxgNCev; rw [vxg_hdr_rd32_eq houtLen32 houtGm hw2_hdr (by decide)]; exact hNc
  have hcevOff_le : vxgCevOff outOff.toNat (vxgNBase wmem2 outOff.toNat) +
      12 * vxgNCev wmem2 outOff.toNat ≤ gmOff := by
    rw [hnb2, hnc2]
    exact Nat.le_trans (Nat.le_add_right _ (16 * nbev)) (Nat.le_trans hhdr_le houtGm)
  have hgmCap : gmOff + 4 * vxgNBase wmem2 outOff.toNat ≤ memCap.toNat := by
    rw [hnb2, hgmRo]; exact hroLeCap
  refine wp_call_of_spec _ _ (hCev (hp, memBase, outOff, memBase + BitVec.ofNat 64 gmOff, ())
    m2 _ X ⟨F0, F_cur, h, ext, vs, wmem2, memCap.toNat, gmOff, R, hx, hm2Len, hCap32,
      rfl, hcevOff_le, hgmCap, by rw [hnb2]; exact fun b hb => (hRecsOk b hb).1,
      by rw [hnb2]; exact hGot2, hm2, ?_⟩)
  intro ok2 wmem3 m3 hw3Len hw3Pre hw3Post hGot3 hm3
  have hm3Len : wmem3.length = memCap.toNat := hw3Len.trans hm2Len
  refine ⟨fun hok2 => ?_, fun _ => hFail wmem3 m3 hm3Len hm3⟩
  have hw3_hdr : ∀ i < gmOff, wmem3[i]? = wmem0[i]? := fun i hi =>
    (hw3Pre i hi).trans (hw2_hdr i hi)
  have hw3_ro : ∀ b < nb, wmem3[roOff + b]? = wmem2[roOff + b]? := fun b hb =>
    hw3Post (roOff + b) (by rw [hnb2, hgmRo]; exact Nat.le_add_right roOff b)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb roOff) hroCap)
  have hRecs3 : BaseRecsChecked wmem3 baseOff roOff nb F_cur h.cur_vars.toNat vs.values :=
    baseRecsChecked_congr hRecsOk (fun i hi => hw3Pre i (Nat.lt_of_lt_of_le hi hbaseGm)) hw3_ro
  have hGot3' : GotMaskSound wmem3 baseOff gmOff nb F_cur := by
    have := hGot3 hok2; rwa [hnb2] at this
  have hnb3 : vxgNBase wmem3 outOff.toNat = nb := by
    unfold vxgNBase; rw [vxg_hdr_rd32_eq houtLen32 houtGm hw3_hdr (by decide)]; exact hNb
  have hnc3 : vxgNCev wmem3 outOff.toNat = nc := by
    unfold vxgNCev; rw [vxg_hdr_rd32_eq houtLen32 houtGm hw3_hdr (by decide)]; exact hNc
  have hnbev3 : vxgNBev wmem3 outOff.toNat = nbev := by
    unfold vxgNBev; rw [vxg_hdr_rd32_eq houtLen32 houtGm hw3_hdr (by decide)]; exact hNbev
  refine wp_call_of_spec _ _
    (hBev (hp, memBase, outOff, memBase + BitVec.ofNat 64 gmOff, ())
      m3 _ X ⟨F0, F_cur, h, ext, vs, wmem3, memCap.toNat, gmOff, R, hx, hm3Len, hCap32, rfl,
        by rw [hnb3, hnc3, hnbev3]; exact Nat.le_trans hhdr_le houtGm,
        by rw [hnb3, hgmRo]; exact hroLeCap,
        by rw [hnb3]; exact fun b hb => (hRecs3 b hb).1,
        by rw [hnb3]; exact hGot3', hm3, ?_⟩)
  intro ok3 wmem4 m4 hw4Len hw4Pre hw4Post hGot4 hm4
  have hm4Len : wmem4.length = memCap.toNat := hw4Len.trans hm3Len
  refine ⟨fun hok3 => ?_, fun _ => hFail wmem4 m4 hm4Len hm4⟩
  have hw4_hdr : ∀ i < gmOff, wmem4[i]? = wmem0[i]? := fun i hi =>
    (hw4Pre i hi).trans (hw3_hdr i hi)
  have hw4_ro : ∀ b < nb, wmem4[roOff + b]? = wmem3[roOff + b]? := fun b hb =>
    hw4Post (roOff + b) (by rw [hnb3, hgmRo]; exact Nat.le_add_right roOff b)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb roOff) hroCap)
  have hRecs4 : BaseRecsChecked wmem4 baseOff roOff nb F_cur h.cur_vars.toNat vs.values :=
    baseRecsChecked_congr hRecs3 (fun i hi => hw4Pre i (Nat.lt_of_lt_of_le hi hbaseGm)) hw4_ro
  have hGot4' : GotMaskSound wmem4 baseOff gmOff nb F_cur := by
    have := hGot4 hok3; rwa [hnb3] at this
  exact vg_verify_steps_wp hRd8 hExp hDeriv hx hm4Len hBytesCap hBytes32 hCap32 houtLen32 houtIn
    hMagic hVer hNb hNc hNbev hNs hTotB hns32 hhdr_le rfl rfl rfl rfl rfl hsc_in houtGm hbaseGm
    hgmRo hroCap hw4_hdr hRecs4 hGot4' hm4 hFail hPost

private theorem stepsOff_lt64 {outOff nb nc nbev : Nat}
    (ho : outOff < 2 ^ 32) (hnb : nb < 2 ^ 32) (hnc : nc < 2 ^ 32) (hnbev : nbev < 2 ^ 32) :
    vxgStepsOff outOff nb nc nbev < 2 ^ 64 := by
  unfold vxgStepsOff
  have h1 : outOff + 32 < 2 ^ 32 + 32 := Nat.add_lt_add_right ho 32
  have h2 : 32 * nb < 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hnb (by decide)
  have h3 : 12 * nc < 12 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hnc (by decide)
  have h4 : 16 * nbev < 16 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hnbev (by decide)
  exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add h1 h2) h3) h4) (by decide)

private theorem tqOff_add64_lt64 {outOff outLen nb ns : Nat}
    (hout : outOff + outLen < 2 ^ 32) (hnb : nb < 2 ^ 32) (hns : ns < 2 ^ 32) :
    vxgTqOff outOff outLen nb ns + 64 < 2 ^ 64 := by
  unfold vxgTqOff vxgStepOffOff vxgRowOkOff vxgScBase vxgRowOkSz
  have hgm : ((outOff + outLen + 15) / 16) * 16 < 2 ^ 32 + 15 :=
    Nat.lt_of_le_of_lt (align_up_le (outOff + outLen) 16) (Nat.add_lt_add_right hout 15)
  have hro : ((nb + ns + 3) / 4) * 4 < 2 ^ 32 + 2 ^ 32 + 3 :=
    Nat.lt_of_le_of_lt (align_up_le (nb + ns) 4)
      (Nat.add_lt_add_right (Nat.add_lt_add hnb hns) 3)
  have h4b : 4 * nb < 4 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hnb (by decide)
  have h4s : 4 * ns < 4 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hns (by decide)
  exact Nat.lt_trans
    (Nat.add_lt_add_right (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add hgm h4b) hro) h4s) 64)
    (by decide)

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
  have hout32 : outEnd < 2 ^ 32 := Nat.lt_of_le_of_lt houtIn hBytes32
  have houtOff32 : outOff.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right outOff.toNat outLen.toNat) hout32
  have houtEnd_eq : outOff + outLen.setWidth 64 = BitVec.ofNat 64 outEnd :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, bv32_setWidth64_toNat, BitVec.toNat_ofNat])
  have hbaseOff_eq : outOff + 32#64 = BitVec.ofNat 64 baseOff :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat]; rfl)
  have hgm_bv : BitVec.ofNat 64 outEnd + 15#64 &&& ~~~15#64 = BitVec.ofNat 64 gmOff :=
    bv64_align_up_pow2 (n := outEnd) (k := 4) (by decide)
      (Nat.lt_trans (Nat.add_lt_add_right hout32 15) (by decide))
  have hroSz_bv : BitVec.ofNat 64 nb + BitVec.ofNat 64 ns + 3#64 &&& ~~~3#64 =
      BitVec.ofNat 64 roSz := by
    rw [← BitVec.ofNat_add]
    exact bv64_align_up_pow2 (n := nb + ns) (k := 2) (by decide)
      (Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add hnb32 hns32) 3) (by decide))
  have hroAddr_bv : memBase + BitVec.ofNat 64 gmOff + BitVec.ofNat 64 nb * 4#64 =
      memBase + BitVec.ofNat 64 roOff := bv64_addr_stride memBase gmOff 4 nb
  have hsoAddr_bv : memBase + BitVec.ofNat 64 roOff + BitVec.ofNat 64 roSz =
      memBase + BitVec.ofNat 64 soOff := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits]
  refine ⟨fun _ => hFail0, fun hhdrC =>
    ⟨fun _ => hFail0, fun hscC => ⟨fun _ => hFail0, fun _ => ?_⟩⟩⟩
  rw [houtEnd_eq, hbaseOff_eq, hgm_bv, hroSz_bv, hroAddr_bv, hsoAddr_bv]
  have hhdr_le : stepsOff ≤ outEnd := by
    rw [houtEnd_eq, hbaseOff_eq, bv64_off_stride, bv64_off_stride, bv64_off_stride] at hhdrC
    exact Nat.le_of_not_lt (of_decide_eq_false
      (bv64_ult_ofNat_eq (Nat.lt_trans hout32 (by decide))
        (stepsOff_lt64 houtOff32 hnb32 hnc32 hnbev32) ▸ hhdrC))
  have hsc_in : tqOff + 64 ≤ memBytes.toNat := by
    rw [houtEnd_eq, hgm_bv, hroSz_bv, bv64_off_stride, ← BitVec.ofNat_add, bv64_off_stride,
      ← BitVec.ofNat_add, ← bv64_ofNat_toNat_id memBytes] at hscC
    exact Nat.le_of_not_lt (of_decide_eq_false
      (bv64_ult_ofNat_eq memBytes.isLt (tqOff_add64_lt64 hout32 hnb32 hns32) ▸ hscC))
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

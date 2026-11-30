/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0StepTactics
import LeanQbe.T.Logic.C0HeadStepTactics
import LeanQbe.T.Logic.ProofKitTactics
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp5

/-!
# Canonical WP Proof for `vibesat_verify_vxg1` (`XorGaussWp6`)

Verifies Phase-3 read-only host `VXG1` witness validation (`vibesat_verify_vxg1_wp` matching
`vibesatVerifyVxg1Spec`): validates `VXG1` header layout, zeros `got_mask`, runs
`vg_check_{base_recs,clause_evs,bin_evs}`, promotes verified `k ∈ {2,3}` base rows via
`vg_expected_mask` + `xorVarsSound_of_gotMask`, runs `vg_check_deriv_steps`, and converts
`XorRowPoolInv` into `CommitStepTableOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp6

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp2
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp5

local macro "mkOp" code:term "," args:term : term =>
  `({ sig := _, code := $code, args := $args })

private theorem has_vg_check_base_recs {Γ : Env} (h : Γ.Sat xorGaussSpecs) :
    Γ.Has "vg_check_base_recs" vgCheckBaseRecsSpec :=
  h ⟨"vg_check_base_recs", [i64, i64, i64, i64, i64], [Ty.bool], vgCheckBaseRecsSpec, true⟩
    (by simp [xorGaussSpecs])

private theorem has_vg_check_clause_evs {Γ : Env} (h : Γ.Sat xorGaussSpecs) :
    Γ.Has "vg_check_clause_evs" vgCheckClauseEvsSpec :=
  h ⟨"vg_check_clause_evs", [i64, i64, i64, i64], [Ty.bool], vgCheckClauseEvsSpec, true⟩
    (by simp [xorGaussSpecs])

private theorem has_vg_check_bin_evs {Γ : Env} (h : Γ.Sat xorGaussSpecs) :
    Γ.Has "vg_check_bin_evs" vgCheckBinEvsSpec :=
  h ⟨"vg_check_bin_evs", [i64, i64, i64, i64], [Ty.bool], vgCheckBinEvsSpec, true⟩
    (by simp [xorGaussSpecs])

private theorem has_vg_check_deriv_steps {Γ : Env} (h : Γ.Sat xorGaussSpecs) :
    Γ.Has "vg_check_deriv_steps" vgCheckDerivStepsSpec :=
  h ⟨"vg_check_deriv_steps", [i64, i64, i64, i64], [i32], vgCheckDerivStepsSpec, true⟩
    (by simp [xorGaussSpecs])

private theorem bv64_add_nat_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv64_add_lit (a b : Nat) :
    BitVec.ofNat 64 a + OfNat.ofNat b = BitVec.ofNat 64 (a + b) :=
  bv64_add_nat_eq a b

private theorem bv64_add_base_eq (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, bv64_add_nat_eq]

private theorem bv64_add_base_lit (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + OfNat.ofNat b = base + BitVec.ofNat 64 (a + b) :=
  bv64_add_base_eq base a b

private theorem bv64_mul_lit (n k : Nat) :
    BitVec.ofNat 64 n * BitVec.ofNat 64 k = BitVec.ofNat 64 (k * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem rdU8_congr {w1 w2 : List UInt8} {off : Nat} (h : w1[off]? = w2[off]?) :
    rdU8 w1 off = rdU8 w2 off := by
  simp [rdU8, h]

private theorem rdU16At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 2, w1[off + k]? = w2[off + k]?) :
    rdU16At w1 off = rdU16At w2 off := by
  dsimp only [rdU16At]
  have h0 : w1[off]? = w2[off]? := h 0 (by decide)
  rw [rdU8_congr h0, rdU8_congr (h 1 (by decide))]

private theorem rdU32At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 4, w1[off + k]? = w2[off + k]?) :
    rdU32At w1 off = rdU32At w2 off := by
  dsimp only [rdU32At]
  have h0 : w1[off]? = w2[off]? := h 0 (by decide)
  rw [rdU8_congr h0, rdU8_congr (h 1 (by decide)),
    rdU8_congr (h 2 (by decide)), rdU8_congr (h 3 (by decide))]

private theorem rdU16At_lt16 (wmem : List UInt8) (off : Nat) :
    (rdU16At wmem off).toNat < 2 ^ 16 := by
  dsimp only [rdU16At]
  have h0 : (rdU8 wmem off).toNat < 256 := (rdU8 _ _).toBitVec.isLt
  have h1 : (rdU8 wmem (off + 1)).toNat < 256 := (rdU8 _ _).toBitVec.isLt
  simp only [BitVec.toNat_ofNat]
  omega

private theorem rdU16At_trunc_zext (wmem : List UInt8) (off : Nat) :
    BitVec.setWidth 32 (BitVec.truncate 16 (rdU16At wmem off)) = rdU16At wmem off := by
  apply BitVec.eq_of_toNat_eq
  have hlt : (rdU16At wmem off).toNat < 2 ^ 16 := rdU16At_lt16 wmem off
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide : 2 ^ 16 < 2 ^ 32))]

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
    {baseOff roOff nb : Nat} {F_cur : List (List Nat)} {curVars : Nat} {vals : List (BitVec 8)}
    (h : BaseRecsChecked w1 baseOff roOff nb F_cur curVars vals)
    (hRec : ∀ i < baseOff + 32 * nb, w2[i]? = w1[i]?)
    (hRo : ∀ b < nb, w2[roOff + b]? = w1[roOff + b]?) :
    BaseRecsChecked w2 baseOff roOff nb F_cur curVars vals := by
  intro b hb
  rcases h b hb with ⟨hwf, hk1, hkne⟩
  have hrec : baseOff + 32 * b + 32 ≤ baseOff + 32 * nb := by omega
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
    rcases hwf with ⟨hrhs, hrest⟩
    by_cases hknd1 : baseRecKind w1 baseOff b = 1
    · simp only [hknd1, ↓reduceIte] at hrest
      have hk_one : (rdU8 w1 (baseOff + 32 * b + 1)).toNat = 1 := hrest.1
      rw [hk_one]
      refine List.map_congr_left fun t ht => ?_
      simp only [List.mem_range] at ht
      exact congrArg BitVec.toNat (rdU32At_congr fun j hj => hRec _ (by omega))
    · simp only [hknd1, ↓reduceIte] at hrest
      have hk_le5 : (rdU8 w1 (baseOff + 32 * b + 1)).toNat ≤ 5 := by
        rcases hrest.1 with ⟨hk2, hk5⟩ | ⟨_, hk2, hk5⟩ <;>
          dsimp only [baseRecK] at hk2 hk5 <;> omega
      refine List.map_congr_left fun t ht => ?_
      simp only [List.mem_range] at ht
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

private def BaseRowOk (wmem : List UInt8) (baseOff roOff curVars : Nat) (F_cur : List (List Nat))
    (b : Nat) : Prop :=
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

private theorem wp_call_vg_rd32 {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {memBase : BitVec 64} {wmem : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {k : Tup Val [i32] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hoff : off + 4 ≤ wmem.length) (hwlt : wmem.length < 2 ^ 64)
    (hm : (wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At wmem off, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
      (.var memBase, .var (BitVec.ofNat 64 off), ()) k) m := by
  have hRd := has_vg_rd32 hSpecs
  simp only [wp, vals, Arg.val]
  let Q' : Post [i32] := fun r m' => r = (rdU32At wmem off, ()) ∧ m' = m
  have hoff64 : off < 2 ^ 64 := by omega
  refine ⟨Q', X, hRd _ m Q' X ⟨wmem, R, ?_, hwlt, hm, ?_⟩, ?_, fun _ _ _ _ hx => hx⟩
  · simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64] using hoff
  · refine ⟨?_, rfl⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64]
  · rintro r m' ⟨rfl, rfl⟩; exact hk

private theorem wp_call_vg_rd8 {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {memBase : BitVec 64} {wmem : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {k : Tup Val [i32] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hoff : off + 1 ≤ wmem.length) (hwlt : wmem.length < 2 ^ 64)
    (hm : (wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 wmem off).toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
      (.var memBase, .var (BitVec.ofNat 64 off), ()) k) m := by
  have hRd := has_vg_rd8 hSpecs
  simp only [wp, vals, Arg.val]
  let Q' : Post [i32] := fun r m' => r = (BitVec.ofNat 32 (rdU8 wmem off).toNat, ()) ∧ m' = m
  have hoff64 : off < 2 ^ 64 := by omega
  refine ⟨Q', X, hRd _ m Q' X ⟨wmem, R, ?_, hwlt, hm, ?_⟩, ?_, fun _ _ _ _ hx => hx⟩
  · simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64] using hoff
  · refine ⟨?_, rfl⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64]
  · rintro r m' ⟨rfl, rfl⟩; exact hk

private theorem wp_call_vg_expected_mask {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    (a b : BitVec 32) {m : Mem 64} {rs : List Ty} {k : Tup Val [i32] → Expr Val Cont rs}
    {Q : Post rs} {X : XPost}
    (hk : wp Γ Q X (k (vgExpectedMask a b, ())) m) :
    wp Γ Q X (.call (as := [i32, i32]) (bs := [i32]) "vg_expected_mask"
      (.var a, .var b, ()) k) m := by
  have hExp := has_vg_expected_mask hSpecs
  simp only [wp, vals, Arg.val]
  let Q' : Post [i32] := fun r m' => r = (vgExpectedMask a b, ()) ∧ m' = m
  refine ⟨Q', X, hExp _ m Q' X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
  rintro r m' ⟨rfl, rfl⟩; exact hk

private theorem bytes_append_elim {a : BitVec 64} {bs1 bs2 : List UInt8} {m : Mem 64}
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

private theorem commitStepTableOk_append {w1 w2 : List UInt8}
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

private def vgVerifyZeroGmLoopExpr (gmPtr : BitVec 64) (nb : Nat)
    (after : Expr Val Cont [i32, i64, i32]) : Expr Val Cont [i32, i64, i32] :=
  .group (fun Js =>
    .cons (fun (p_63 : Tup Val [i64]) =>
      .let_ (mkOp (.cmp .ult i64 .bool rfl),
          (.var p_63.fst, .var (BitVec.ofNat 64 nb), ())) fun p_64 =>
      .jnz (.var p_64.fst)
        (.let_ (mkOp (.mul i64), (.var p_63.fst, .imm 4#64, ())) fun p =>
         .let_ (mkOp (.add i64),
             (.var gmPtr, .var p.fst, ())) fun p =>
         .store (t := i32) (.imm 0#32) (.var p.fst)
           (.let_ (mkOp (.add i64), (.var p_63.fst, .imm 1#64, ())) fun p =>
            .jump Js.fst (.var p.fst, ())))
        after) .nil) fun Js => .jump Js.fst (.imm 0#64, ())

private theorem vg_verify_zero_gm_loop_wp {Γ : Env}
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 : List UInt8}
    {memBase gmPtr : BitVec 64} {memCap gmOff roOff nb : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {after : Expr Val Cont [i32, i64, i32]} {Q : Post [i32, i64, i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwLen : wmem0.length = memCap) (hw64 : memCap < 2 ^ 64)
    (hgmPtr : gmPtr = memBase + BitVec.ofNat 64 gmOff)
    (hgmRo : gmOff + 4 * nb = roOff) (hroCap : roOff ≤ memCap)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem0 ⋆ R) m)
    (hAfter : ∀ wmem1 m1,
      wmem1.length = memCap →
      (∀ i < gmOff, wmem1[i]? = wmem0[i]?) →
      (∀ i, roOff ≤ i → wmem1[i]? = wmem0[i]?) →
      (∀ b < nb, rdU32At wmem1 (gmOff + 4 * b) = 0#32) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1 →
      wp Γ Q X after m1) :
    wp Γ Q X (vgVerifyZeroGmLoopExpr gmPtr nb after) m := by
  subst hgmPtr
  let St : Type := { p : Nat × List UInt8 //
    p.1 ≤ nb ∧ p.2.length = memCap ∧
    (∀ i < gmOff, p.2[i]? = wmem0[i]?) ∧
    (∀ i, roOff ≤ i → p.2[i]? = wmem0[i]?) ∧
    (∀ b < p.1, rdU32At p.2 (gmOff + 4 * b) = 0#32) }
  dsimp only [vgVerifyZeroGmLoopExpr]
  refine wp_while_state (α := St) (fun st => (BitVec.ofNat 64 st.1.1, ()))
    (fun st => nb - st.1.1)
    (fun st m' => (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase st.1.2 ⋆ R) m') ?_ ?_
  · intro Js hJs
    t_wp_unfold
    exact hJs ⟨(0, wmem0), Nat.zero_le _, hwLen, fun _ _ => rfl, fun _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩ m hm
  · rintro Js ⟨⟨j, wmemCur⟩, hjLe, hwCurLen, hwPre, hwPost, hz⟩ m' hm' ih
    dsimp only at hjLe hwCurLen hwPre hwPost hz hm'
    have hj64 : j < 2 ^ 64 := by omega
    have hnb64 : nb < 2 ^ 64 := by omega
    t_wp_unfold
    refine ⟨fun hj_bv => ?_, fun hj_bv => ?_⟩
    · have hjLt : j < nb := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hnb64] at hj_bv
        exact hj_bv
      have hfit : gmOff + 4 * j + 4 ≤ wmemCur.length := by rw [hwCurLen]; omega
      have haddr : memBase + BitVec.ofNat 64 gmOff + BitVec.ofNat 64 j * 4#64 =
          memBase + BitVec.ofNat 64 (gmOff + 4 * j) := by
        rw [bv64_mul_lit, bv64_add_base_eq]
      obtain ⟨hsok, hmNext⟩ := store_wasmBytes_u32 (v := 0#32) hInv hfit (by omega) hm'
      c0_hfast_nogrp
      rw [haddr]
      refine ⟨hsok, ?_⟩
      let wmemNext := wrU32Bytes wmemCur (gmOff + 4 * j) 0#32
      have hwNextLen : wmemNext.length = memCap := by
        dsimp only [wmemNext]; rw [wrU32Bytes_length hfit, hwCurLen]
      have hwNextPre : ∀ i < gmOff, wmemNext[i]? = wmem0[i]? := fun i hi => by
        have hdisj : i < gmOff + 4 * j ∨ gmOff + 4 * j + 4 ≤ i := Or.inl (by omega)
        dsimp only [wmemNext]
        rw [wrU32Bytes_getElem?_ne (by omega) hdisj]
        exact hwPre i hi
      have hwNextPost : ∀ i, roOff ≤ i → wmemNext[i]? = wmem0[i]? := fun i hi => by
        have hdisj : i < gmOff + 4 * j ∨ gmOff + 4 * j + 4 ≤ i := Or.inr (by omega)
        dsimp only [wmemNext]
        rw [wrU32Bytes_getElem?_ne (by omega) hdisj]
        exact hwPost i hi
      have hzNext : ∀ b < j + 1, rdU32At wmemNext (gmOff + 4 * b) = 0#32 := by
        intro b hb
        by_cases hlt : b < j
        · rw [rdU32At_wrU32Bytes_of_disjoint (by omega) (Or.inl (by omega))]
          exact hz b hlt
        · have hb_eq : b = j := by omega
          subst hb_eq
          exact rdU32At_wrU32Bytes_self (by omega)
      c0_hfast_nogrp
      rw [bv64_add_nat_eq]
      exact ih ⟨(j + 1, wmemNext), by omega, hwNextLen, hwNextPre, hwNextPost, hzNext⟩
        _ (by dsimp only; omega) hmNext
    · have hjGe : nb ≤ j := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hnb64] at hj_bv
        omega
      have hjEq : j = nb := Nat.le_antisymm hjLe hjGe
      subst hjEq
      exact hAfter wmemCur m' hwCurLen hwPre hwPost hz hm'

private def vgVerifyBaseOkLoopExpr (memBase basePtr gmPtr roPtr : BitVec 64) (nb : Nat)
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

private theorem vg_verify_base_ok_loop_wp {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmemInit : List UInt8}
    {memBase basePtr gmPtr roPtr : BitVec 64} {memCap baseOff gmOff roOff nb : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {after : Expr Val Cont [i32, i64, i32]} {Q : Post [i32, i64, i32]} {X : XPost}
    (hwLen : wmemInit.length = memCap) (hw64 : memCap < 2 ^ 64)
    (hbasePtr : basePtr = BitVec.ofNat 64 baseOff)
    (hgmPtr : gmPtr = memBase + BitVec.ofNat 64 gmOff)
    (hroPtr : roPtr = memBase + BitVec.ofNat 64 roOff)
    (hbaseGm : baseOff + 32 * nb ≤ gmOff) (hgmRo : gmOff + 4 * nb = roOff)
    (hroCap : roOff + nb ≤ memCap)
    (hRecs : BaseRecsChecked wmemInit baseOff roOff nb F_cur s.core.cur_vars s.core.vals)
    (hGot : GotMaskSound wmemInit baseOff gmOff nb F_cur)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = memCap →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, 0#64, 0#32, ()) m')
    (hAfter : ∀ wmem1 m1,
      wmem1.length = memCap →
      (∀ i < roOff, wmem1[i]? = wmemInit[i]?) →
      (∀ i, roOff + nb ≤ i → i < memCap → wmem1[i]? = wmemInit[i]?) →
      (∀ b < nb, BaseRowOk wmem1 baseOff roOff s.core.cur_vars F_cur b) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1 →
      wp Γ Q X after m1) :
    wp Γ Q X (vgVerifyBaseOkLoopExpr memBase basePtr gmPtr roPtr nb after) m := by
  subst hbasePtr; subst hgmPtr; subst hroPtr
  let St : Type := { p : Nat × List UInt8 //
    p.1 ≤ nb ∧ p.2.length = memCap ∧
    (∀ i < roOff, p.2[i]? = wmemInit[i]?) ∧
    (∀ i, roOff + p.1 ≤ i → i < memCap → p.2[i]? = wmemInit[i]?) ∧
    (∀ b0 < p.1, BaseRowOk p.2 baseOff roOff s.core.cur_vars F_cur b0) }
  dsimp only [vgVerifyBaseOkLoopExpr]
  refine wp_while_state (α := St) (fun st => (BitVec.ofNat 64 st.1.1, ()))
    (fun st => nb - st.1.1)
    (fun st m' => (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase st.1.2 ⋆ R) m') ?_ ?_
  · intro Js hJs
    t_wp_unfold
    exact hJs ⟨(0, wmemInit), Nat.zero_le _, hwLen, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩ m hm
  · rintro Js ⟨⟨b, wmemCur⟩, hbLe, hwCurLen, hwPre, hwPost, hRows⟩ m' hm' ih
    dsimp only at hbLe hwCurLen hwPre hwPost hRows hm'
    have hb64 : b < 2 ^ 64 := by omega
    have hnb64 : nb < 2 ^ 64 := by omega
    have hwCur64 : wmemCur.length < 2 ^ 64 := by omega
    t_wp_unfold
    refine ⟨fun hb_bv => ?_, fun hb_bv => ?_⟩
    · have hbLt : b < nb := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hnb64] at hb_bv
        exact hb_bv
      c0_hfast_nogrp
      rw [bv64_mul_lit, bv64_add_nat_eq]
      have hrecLt : baseOff + 32 * b + 32 ≤ wmemCur.length := by rw [hwCurLen]; omega
      refine wp_call_vg_rd8 hSpecs (off := baseOff + 32 * b) (R := FullM6HdrMem c ext s ⋆ R)
        (by omega) hwCur64 (sep_cast hm' (by ac_rfl)) ?_
      refine wp_join_group (fun _ m_ => ∃ wmemNext, wmemNext.length = memCap ∧
          (∀ i < roOff, wmemNext[i]? = wmemInit[i]?) ∧
          (∀ i, roOff + (b + 1) ≤ i → i < memCap → wmemNext[i]? = wmemInit[i]?) ∧
          (∀ b0 < b + 1, BaseRowOk wmemNext baseOff roOff s.core.cur_vars F_cur b0) ∧
          (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmemNext ⋆ R) m_) ?_ fun JsNext hJsNext => ?_
      · rintro _ _ m_ ⟨wmemNext, hwNLen, hwNPre, hwNPost, hRowsN, hmNext⟩
        c0_hfast_nogrp
        rw [bv64_add_nat_eq]
        exact ih ⟨(b + 1, wmemNext), by omega, hwNLen, hwNPre, hwNPost, hRowsN⟩
          m_ (by dsimp only; omega) hmNext
      · refine wp_join_group (fun _ m_ => m' = m_ ∧
            (baseRecKind wmemInit baseOff b = 2 ∨ baseRecKind wmemInit baseOff b = 3))
            ?_ fun JsChk hJsChk => ?_
        · rintro _ _ _ ⟨rfl, hkind⟩
          c0_hfast_nogrp
          rw [bv64_add_nat_eq]
          refine wp_call_vg_rd8 hSpecs (off := baseOff + 32 * b + 1)
            (R := FullM6HdrMem c ext s ⋆ R) (by omega) hwCur64 (sep_cast hm' (by ac_rfl)) ?_
          c0_hfast_nogrp
          rw [bv64_add_nat_eq]
          refine wp_call_vg_rd8 hSpecs (off := baseOff + 32 * b + 2)
            (R := FullM6HdrMem c ext s ⋆ R) (by omega) hwCur64 (sep_cast hm' (by ac_rfl)) ?_
          c0_hfast_nogrp
          rw [bv64_mul_lit, bv64_add_base_eq]
          have hgmFit : gmOff + 4 * b + 4 ≤ wmemCur.length := by rw [hwCurLen]; omega
          have hld := load_bytes_u32_deriv (base := memBase) (wmem := wmemCur)
            (off := gmOff + 4 * b) (R := FullM6HdrMem c ext s ⋆ R) hgmFit (by omega)
            (sep_cast hm' (by ac_rfl))
          refine ⟨rdU32At wmemCur (gmOff + 4 * b), hld, ?_⟩
          refine wp_call_vg_expected_mask hSpecs _ _ ?_
          c0_hfast_nogrp
          · exact hFail wmemCur m' hwCurLen hm'
          · have hmaskEq : rdU32At wmemCur (gmOff + 4 * b) = vgExpectedMask
                (BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b + 1)).toNat)
                (BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b + 2)).toNat) := by assumption
            rw [bv64_add_base_eq]
            have hro64 : roOff + b < 2 ^ 64 := by omega
            have hoff_toNat : (BitVec.ofNat 64 (roOff + b)).toNat = roOff + b := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hro64]
            have hroFit : (BitVec.ofNat 64 (roOff + b)).toNat < wmemCur.length := by
              rw [hoff_toNat, hwCurLen]; omega
            obtain ⟨hsok, hmSt⟩ := store_bytes_u8_bv (base := memBase)
              (off := BitVec.ofNat 64 (roOff + b)) (bs := wmemCur) 1#8
              hroFit (by rw [hwCurLen]; omega)
              (sep_cast hm' (by ac_rfl) : (bytes memBase wmemCur ⋆ (FullM6HdrMem c ext s ⋆ R)) m')
            refine ⟨hsok, ?_⟩
            let wmemNext := wmemCur.set (roOff + b) { toBitVec := 1#8 }
            have hwNextLen : wmemNext.length = memCap := by
              dsimp only [wmemNext]; rw [List.length_set, hwCurLen]
            have hwNextPre : ∀ i < roOff, wmemNext[i]? = wmemInit[i]? := fun i hi => by
              dsimp only [wmemNext]
              rw [List.getElem?_set_ne (by omega)]
              exact hwPre i hi
            have hwNextPost : ∀ i, roOff + (b + 1) ≤ i → i < memCap → wmemNext[i]? = wmemInit[i]? :=
              fun i hi hcap => by
                dsimp only [wmemNext]
                rw [List.getElem?_set_ne (by omega)]
                exact hwPost i (by omega) hcap
            have hmNext : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmemNext ⋆ R)
                (storeMem m' i8 (memBase + BitVec.ofNat 64 (roOff + b)) 1#8) := by
              dsimp only [wmemNext]
              rw [hoff_toNat] at hmSt
              exact sep_cast hmSt (by ac_rfl)
            have hRowB : BaseRowOk wmemNext baseOff roOff s.core.cur_vars F_cur b := by
              intro _
              rcases (hRecs b hbLt).1 with ⟨hrhs, hwfRest⟩
              have hk1 : baseRecKind wmemInit baseOff b ≠ 1 := by omega
              simp only [hk1, ↓reduceIte] at hwfRest
              rcases hwfRest with ⟨hkKind, _, hvsLt⟩
              have hk2 : 2 ≤ baseRecK wmemInit baseOff b := by
                rcases hkKind with ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
              have hk5 : baseRecK wmemInit baseOff b ≤ 5 := by
                rcases hkKind with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
              have heqK : (rdU8 wmemCur (baseOff + 32 * b + 1)).toNat =
                  baseRecK wmemInit baseOff b := by
                dsimp only [baseRecK]; rw [rdU8_congr (hwPre _ (by omega))]
              have heqRhs : (rdU8 wmemCur (baseOff + 32 * b + 2)).toNat =
                  (baseRecRhs wmemInit baseOff b).toNat := by
                have h8 : (rdU8 wmemCur (baseOff + 32 * b + 2)).toNat < 256 :=
                  (rdU8 _ _).toBitVec.isLt
                dsimp only [baseRecRhs]
                rw [rdU8_congr (hwPre _ (by omega))]
                simp
              have heqGm : rdU32At wmemCur (gmOff + 4 * b) = rdU32At wmemInit (gmOff + 4 * b) :=
                rdU32At_congr fun k hk => hwPre _ (by omega)
              rw [heqK, heqRhs, heqGm] at hmaskEq
              have hgmAnd : rdU32At wmemInit (gmOff + 4 * b) &&&
                  vgExpectedMask (BitVec.ofNat 32 (baseRecK wmemInit baseOff b))
                    (BitVec.ofNat 32 (baseRecRhs wmemInit baseOff b).toNat) =
                  vgExpectedMask (BitVec.ofNat 32 (baseRecK wmemInit baseOff b))
                    (BitVec.ofNat 32 (baseRecRhs wmemInit baseOff b).toNat) := by
                rw [← hmaskEq, BitVec.and_self]
              have hsndInit : XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmemInit baseOff b)
                  (baseRecRhs wmemInit baseOff b == 1#8) :=
                xorVarsSound_of_gotMask hk2 hk5 (baseRecVars_length wmemInit baseOff b) hrhs hgmAnd
                  (fun midx hmidx hlsb => (hGot b hbLt hkind midx hmidx hlsb).2)
              have heqK2 : baseRecK wmemNext baseOff b = baseRecK wmemInit baseOff b := by
                dsimp only [baseRecK]; rw [rdU8_congr (hwNextPre _ (by omega))]
              have heqRhs2 : baseRecRhs wmemNext baseOff b = baseRecRhs wmemInit baseOff b := by
                dsimp only [baseRecRhs]; rw [rdU8_congr (hwNextPre _ (by omega))]
              have heqVars2 : baseRecVars wmemNext baseOff b = baseRecVars wmemInit baseOff b := by
                dsimp only [baseRecVars]
                have hk_eq : (rdU8 wmemNext (baseOff + 32 * b + 1)).toNat =
                    (rdU8 wmemInit (baseOff + 32 * b + 1)).toNat := heqK2
                rw [hk_eq]
                have hk_le5' : (rdU8 wmemInit (baseOff + 32 * b + 1)).toNat ≤ 5 := hk5
                refine List.map_congr_left fun t ht => ?_
                simp only [List.mem_range] at ht
                exact congrArg BitVec.toNat (rdU32At_congr fun j hj => hwNextPre _ (by omega))
              rw [heqK2, heqRhs2, heqVars2]
              exact ⟨Nat.le_trans (by decide : 1 ≤ 2) hk2, hk5, hrhs,
                fun v hv => (hvsLt v hv).1, hsndInit⟩
            have hRowsNext :
                ∀ b0 < b + 1, BaseRowOk wmemNext baseOff roOff s.core.cur_vars F_cur b0 := by
              intro b0 hb0
              by_cases hlt : b0 < b
              · exact baseRowOk_congr (hRows b0 hlt)
                  (fun i hi => by dsimp only [wmemNext]; rw [List.getElem?_set_ne (by omega)])
                  (by dsimp only [wmemNext]; rw [List.getElem?_set_ne (by omega)])
              · have heq : b0 = b := by omega
                subst heq; exact hRowB
            exact hJsNext () _ ⟨wmemNext, hwNextLen, hwNextPre, hwNextPost, hRowsNext, hmNext⟩
        · c0_hfast_nogrp
          · have hk2 : baseRecKind wmemInit baseOff b = 2 := by
              have heq := congrArg BitVec.toNat
                (by assumption : BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b)).toNat = 2#32)
              have hk8 : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 256 :=
                (rdU8 _ _).toBitVec.isLt
              dsimp only [baseRecKind]
              rw [← rdU8_congr (hwPre _ (by omega))]
              have hklt : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 2 ^ 32 :=
                Nat.lt_trans hk8 (by decide : 256 < 2 ^ 32)
              simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] using heq
            exact hJsChk () m' ⟨rfl, Or.inl hk2⟩
          · have hk3 : baseRecKind wmemInit baseOff b = 3 := by
              have heq := congrArg BitVec.toNat
                (by assumption : BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b)).toNat = 3#32)
              have hk8 : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 256 :=
                (rdU8 _ _).toBitVec.isLt
              dsimp only [baseRecKind]
              rw [← rdU8_congr (hwPre _ (by omega))]
              have hklt : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 2 ^ 32 :=
                Nat.lt_trans hk8 (by decide : 256 < 2 ^ 32)
              simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] using heq
            exact hJsChk () m' ⟨rfl, Or.inr hk3⟩
          · have hk2ne : baseRecKind wmemInit baseOff b ≠ 2 := by
              intro hk2
              have hne : BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b)).toNat ≠ 2#32 := by
                assumption
              apply hne; apply BitVec.eq_of_toNat_eq
              have hk8 : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 256 :=
                (rdU8 _ _).toBitVec.isLt
              dsimp only [baseRecKind] at hk2
              rw [rdU8_congr (hwPre _ (by omega))]
              have hklt : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 2 ^ 32 :=
                Nat.lt_trans hk8 (by decide : 256 < 2 ^ 32)
              simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] using hk2
            have hk3ne : baseRecKind wmemInit baseOff b ≠ 3 := by
              intro hk3
              have hne : BitVec.ofNat 32 (rdU8 wmemCur (baseOff + 32 * b)).toNat ≠ 3#32 := by
                assumption
              apply hne; apply BitVec.eq_of_toNat_eq
              have hk8 : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 256 :=
                (rdU8 _ _).toBitVec.isLt
              dsimp only [baseRecKind] at hk3
              rw [rdU8_congr (hwPre _ (by omega))]
              have hklt : (rdU8 wmemCur (baseOff + 32 * b)).toNat < 2 ^ 32 :=
                Nat.lt_trans hk8 (by decide : 256 < 2 ^ 32)
              simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] using hk3
            have hRowB : BaseRowOk wmemCur baseOff roOff s.core.cur_vars F_cur b := by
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
                    BaseRowOk wmemInit baseOff roOff s.core.cur_vars F_cur b := fun _ => by
                  refine ⟨by omega, by omega, hrhs, ?_, hsnd1⟩
                  rw [hvs_eq]; intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hv0
                have hro_eq := hwPost (roOff + b) (by omega) (by omega)
                exact baseRowOk_congr hokInit (fun i hi => hwPre i (by omega)) hro_eq h1
              · have hz0 := hRecNe hk1
                have hro_eq := hwPost (roOff + b) (by omega) (by omega)
                rw [rdU8_congr hro_eq] at h1
                omega
            have hRowsNext :
                ∀ b0 < b + 1, BaseRowOk wmemCur baseOff roOff s.core.cur_vars F_cur b0 :=
              fun b0 hb0 => if hlt : b0 < b then hRows b0 hlt else by
                have heq : b0 = b := by omega
                subst heq; exact hRowB
            exact hJsNext () m'
              ⟨wmemCur, hwCurLen, hwPre, fun i hi hcap => hwPost i (by omega) hcap,
                hRowsNext, hm'⟩
    · have hbGe : nb ≤ b := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hnb64] at hb_bv
        omega
      have hbEq : b = nb := Nat.le_antisymm hbLe hbGe
      subst hbEq
      exact hAfter wmemCur m' hwCurLen hwPre hwPost hRows hm'

private theorem xorRowPool_to_commitStepTableOk {wmem : List UInt8}
    {memBytes memCap outOff outLen nb ns baseOff roOff soOff outEnd curVars : Nat}
    {F_cur : List (List Nat)}
    (hwLen : wmem.length = memCap) (hbytesCap : memBytes ≤ memCap)
    (hLay : Vxg1Layout wmem memBytes memCap outOff outLen)
    (_houtSc : outEnd ≤ vxgScBase outOff outLen) (hnb_eq : nb = vxgNBase wmem outOff)
    (hns_eq : ns = vxgNSteps wmem outOff) (houtEnd_eq : outEnd = outOff + outLen)
    (_hroOff_eq : roOff = vxgRowOkOff outOff outLen nb)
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

private theorem vg_verify_steps_wp {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmem4 : List UInt8}
    {memBase memBytes outOff memCap : BitVec 64} {outLen flags : BitVec 32}
    {nb nc nbev ns outEnd baseOff gmOff roOff soOff : Nat}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hLvl0 : s.core.cur_level = 0)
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
    (hRecs4 : BaseRecsChecked wmem4 baseOff roOff nb F_cur s.core.cur_vars s.core.vals)
    (hGot4' : GotMaskSound wmem4 baseOff gmOff nb F_cur)
    (hm4 : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem4 ⋆ R) m4)
    (hFail : ∀ wmem' m', wmem'.length = memCap.toNat →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, 0#64, 0#32, ()) m')
    (hPost : ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
      res = 0#32 ∨ res = 1#32 ∨ res = 2#32 →
      (res = 0#32 → (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m') →
      (res ≠ 0#32 → ∃ wmem, wmem.length = memCap.toNat ∧
        (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
        (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
        (nSteps.toNat = 0 ∨ ∃ off, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
          CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur s.core.cur_vars)) →
      Q (res, stepOffAddr, nSteps, ()) m') :
    wp Γ Q X
      (vgVerifyBaseOkLoopExpr memBase (BitVec.ofNat 64 baseOff)
        (memBase + BitVec.ofNat 64 gmOff) (memBase + BitVec.ofNat 64 roOff) nb
        (.call (as := [i64, i64, i64, i64]) (bs := [i32])
           "vg_check_deriv_steps"
           (.var c.hdr, .var memBase, .var memBytes, .var outOff, ()) fun p =>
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
  refine vg_verify_base_ok_loop_wp hSpecs hm4Len memCap.isLt rfl rfl rfl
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
                v < s.core.cur_vars) ∧
                XorVarsSound (cnfOfClauses F_cur)
                  (baseRecVars wmem5 (vxgBaseOff outOff.toNat) b)
                  (baseRecRhs wmem5 (vxgBaseOff outOff.toNat) b == 1#8) := by
    rw [htot5, hnb5]
    exact fun b hb h1 => hRows5 b hb h1
  have hDerivSteps := has_vg_check_deriv_steps hSpecs
  let Q4 : Post [i32] := fun r m' => ∃ wmem6,
    wmem6.length = wmem5.length ∧
      (∀ i < vxgRowOkOff outOff.toNat (vxgOutLen wmem5 outOff.toNat)
          (vxgNBase wmem5 outOff.toNat) + vxgNBase wmem5 outOff.toNat,
        wmem6[i]? = wmem5[i]?) ∧
      (r.fst = 0#32 ∨ r.fst = 1#32 ∨ r.fst = 2#32) ∧
      (r.fst ≠ 0#32 →
        XorRowPoolInv wmem6 (vxgBaseOff outOff.toNat)
            (vxgRowOkOff outOff.toNat (vxgOutLen wmem5 outOff.toNat)
              (vxgNBase wmem5 outOff.toNat))
            (vxgStepOffOff outOff.toNat (vxgOutLen wmem5 outOff.toNat)
              (vxgNBase wmem5 outOff.toNat) (vxgNSteps wmem5 outOff.toNat))
            (outOff.toNat + vxgOutLen wmem5 outOff.toNat)
            s.core.cur_vars (vxgNBase wmem5 outOff.toNat)
            (vxgNSteps wmem5 outOff.toNat) F_cur ∧
          (r.fst = 2#32 → ∃ st, st < vxgNSteps wmem5 outOff.toNat ∧
            have sc := (rdU32At wmem6
              (vxgStepOffOff outOff.toNat (vxgOutLen wmem5 outOff.toNat)
                (vxgNBase wmem5 outOff.toNat) (vxgNSteps wmem5 outOff.toNat) +
                4 * st)).toNat
            derivStepOutK wmem6 sc = 0 ∧ derivStepRhs wmem6 sc = 1#8 ∧
              (cnfOfClauses F_cur).Unsat)) ∧
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem6 ⋆ R) m'
  simp only [wp, vals, Arg.val]
  refine ⟨Q4, X, hDerivSteps _ m5 Q4 X ⟨c, F0, F_cur, ext, s, wmem5, R,
    rfl, hInv, hLvl0, by rw [hm5Len]; exact hCap32,
    by rw [htot5, hm5Len]; exact hLay5, hBaseRows5, hm5,
    fun res wmem6 m6 hw6Len hw6Pre hres hOk6 hm6 =>
      ⟨wmem6, hw6Len, hw6Pre, hres, hOk6, hm6⟩⟩,
    ?_, fun _ _ _ _ hx => hx⟩
  rintro ⟨res, ⟨⟩⟩ m6 ⟨wmem6, hw6Len, hw6Pre, hres, hOk6, hm6⟩
  have hm6Len : wmem6.length = memCap.toNat := hw6Len.trans hm5Len
  dsimp only [wp, vals, Arg.val]
  simp only [Op.wp, OpCode.wp, vals, Arg.val, Ty.hasFloat, liftCmp, CmpOp.evalBits]
  refine ⟨fun _ => hFail wmem6 m6 hm6Len hm6, fun hne0 => ?_⟩
  have hne0 : res ≠ 0#32 := fun h => by simp [h] at hne0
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
  rcases hOk6 hne0 with ⟨hPool6, hUnsat6⟩
  rw [htot5, hnb5, hns5] at hPool6
  have hCmt6 := xorRowPool_to_commitStepTableOk hm6Len hBytesCap hLay6 houtGm
    hnb6.symm hns6.symm rfl rfl rfl hPool6
  intro Js hJs
  rw [closed_iff] at hJs
  have hRetJs : Js.fst () m6 := by
    refine hJs Member.here () m6 ?_
    c0_hfast_nogrp
    have hnsTrunc : BitVec.setWidth 32 (BitVec.ofNat 64 ns) = BitVec.ofNat 32 ns :=
      BitVec.eq_of_toNat_eq (by simp)
    rw [hnsTrunc]
    refine hPost res (memBase + BitVec.ofNat 64 (vxgStepOffOff outOff.toNat outLen.toNat nb ns))
      (BitVec.ofNat 32 ns) m6 hres (fun h0 => absurd h0 hne0) fun _ =>
        ⟨wmem6, hm6Len, hm6, fun hr2 => ?_,
          Or.inr ⟨vxgStepOffOff outOff.toNat outLen.toNat nb ns, rfl, ?_⟩⟩
    · rcases hUnsat6 hr2 with ⟨st, _hst, _hok, _hrhs, hu⟩; exact hu
    · simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hns32] using hCmt6
  exact ⟨fun _ => ⟨fun _ => hFail wmem6 m6 hm6Len hm6, fun _ => hRetJs⟩, fun _ => hRetJs⟩

private theorem vg_verify_main_body_wp {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 : List UInt8}
    {memBase memBytes outOff memCap : BitVec 64} {outLen : BitVec 32}
    {flags : BitVec 32} {nb nc nbev ns : Nat}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hLvl0 : s.core.cur_level = 0)
    (hwLen : wmem0.length = memCap.toNat) (hBytesCap : memBytes.toNat ≤ memCap.toNat)
    (hBytes32 : memBytes.toNat < 2 ^ 32) (hCap32 : memCap.toNat < 2 ^ 32)
    (hOutOff32 : outOff.toNat < 2 ^ 32)
    (houtLen32 : 32 ≤ outLen.toNat) (houtIn : outOff.toNat + outLen.toNat ≤ memBytes.toNat)
    (hMagic : rdU32At wmem0 outOff.toNat = vxgMagic)
    (hVer : rdU16At wmem0 (outOff.toNat + 4) = 1#32)
    (hNb : (rdU32At wmem0 (outOff.toNat + 8)).toNat = nb)
    (hNc : (rdU32At wmem0 (outOff.toNat + 12)).toNat = nc)
    (hNbev : (rdU32At wmem0 (outOff.toNat + 16)).toNat = nbev)
    (hNs : (rdU32At wmem0 (outOff.toNat + 20)).toNat = ns)
    (hTotB : (rdU32At wmem0 (outOff.toNat + 24)).toNat = outLen.toNat)
    (hm0 : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem0 ⋆ R) m0)
    (hFail : ∀ wmem' m', wmem'.length = memCap.toNat →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, 0#64, 0#32, ()) m')
    (hPost : ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
      res = 0#32 ∨ res = 1#32 ∨ res = 2#32 →
      (res = 0#32 → (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m') →
      (res ≠ 0#32 → ∃ wmem, wmem.length = memCap.toNat ∧
        (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
        (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
        (nSteps.toNat = 0 ∨ ∃ off, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
          CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur s.core.cur_vars)) →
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
                    (.var c.hdr, .var memBase, .var p_32.fst, .var (BitVec.ofNat 64 nb),
                      .var p_55.fst, ()) fun p_65 =>
                  .jnz (.var p_65.fst)
                    (.call (as := [i64, i64, i64, i64]) (bs := [Ty.bool])
                       "vg_check_clause_evs"
                       (.var c.hdr, .var memBase, .var outOff, .var p_54.fst, ()) fun p_66 =>
                     .jnz (.var p_66.fst)
                       (.call (as := [i64, i64, i64, i64]) (bs := [Ty.bool])
                          "vg_check_bin_evs"
                          (.var c.hdr, .var memBase, .var outOff, .var p_54.fst, ()) fun p_67 =>
                        .jnz (.var p_67.fst)
                          (vgVerifyBaseOkLoopExpr memBase p_32.fst p_54.fst p_55.fst nb
                            (.call (as := [i64, i64, i64, i64]) (bs := [i32])
                               "vg_check_deriv_steps"
                               (.var c.hdr, .var memBase, .var memBytes, .var outOff, ()) fun p =>
                             .let_ (mkOp (.cmp .eq i32 .bool rfl), (.var p.fst, .imm 0#32, ()))
                               fun p_70 =>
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
  let outEnd := outOff.toNat + outLen.toNat
  let baseOff := vxgBaseOff outOff.toNat
  let stepsOff := vxgStepsOff outOff.toNat nb nc nbev
  let gmOff := vxgScBase outOff.toNat outLen.toNat
  let roSz := vxgRowOkSz nb ns
  let roOff := vxgRowOkOff outOff.toNat outLen.toNat nb
  let soOff := vxgStepOffOff outOff.toNat outLen.toNat nb ns
  let tqOff := vxgTqOff outOff.toNat outLen.toNat nb ns
  let tqCap := (memBytes.toNat - tqOff) / 4
  have houtEnd_eq : outOff + outLen.setWidth 64 = BitVec.ofNat 64 outEnd := by
    apply BitVec.eq_of_toNat_eq
    simp [outEnd, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hbaseOff_eq : outOff + 32#64 = BitVec.ofNat 64 baseOff := by
    apply BitVec.eq_of_toNat_eq
    simp [baseOff, vxgBaseOff, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hstepsOff_eq : BitVec.ofNat 64 baseOff + BitVec.ofNat 64 nb * 32#64 +
      BitVec.ofNat 64 nc * 12#64 + BitVec.ofNat 64 nbev * 16#64 = BitVec.ofNat 64 stepsOff := by
    apply BitVec.eq_of_toNat_eq
    simp [stepsOff, vxgStepsOff, baseOff, vxgBaseOff, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.mul_comm]
  c0_hfast_nogrp
  · exact hFail wmem0 m0 hwLen hm0
  · exact hFail wmem0 m0 hwLen hm0
  · exact hFail wmem0 m0 hwLen hm0
  · have hnb32 : nb < 2 ^ 32 := by rw [← hNb]; exact (rdU32At _ _).isLt
    have hnc32 : nc < 2 ^ 32 := by rw [← hNc]; exact (rdU32At _ _).isLt
    have hnbev32 : nbev < 2 ^ 32 := by rw [← hNbev]; exact (rdU32At _ _).isLt
    have hns32 : ns < 2 ^ 32 := by rw [← hNs]; exact (rdU32At _ _).isLt
    have hhdr_le : stepsOff ≤ outEnd := by
      have h32_64 : (32 % 2 ^ 64 : Nat) = 32 := by decide
      have h12_64 : (12 % 2 ^ 64 : Nat) = 12 := by decide
      have h16_64 : (16 % 2 ^ 64 : Nat) = 16 := by decide
      have hsum_hdr : outOff.toNat + 32 + nb * 32 + nc * 12 + nbev * 16 < 2 ^ 64 := by
        omega
      have hbv := (by assumption :
        ¬ (outOff.toNat + outLen.toNat) % 2 ^ 64 <
          (outOff.toNat + 32 + nb % 2 ^ 64 * (32 % 2 ^ 64) +
            nc % 2 ^ 64 * (12 % 2 ^ 64) + nbev % 2 ^ 64 * (16 % 2 ^ 64)) % 2 ^ 64)
      rw [h32_64, h12_64, h16_64, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : nc < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : nbev < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : outOff.toNat + outLen.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt hsum_hdr] at hbv
      dsimp only [stepsOff, vxgStepsOff, vxgBaseOff, outEnd]
      omega
    have hnb_bnd : 32 * nb ≤ outEnd := by dsimp only [stepsOff, vxgStepsOff] at hhdr_le; omega
    have hgm_bv : BitVec.ofNat 64 outEnd + 15#64 &&& ~~~15#64 = BitVec.ofNat 64 gmOff := by
      simpa [gmOff, vxgScBase, outEnd] using bv64_align_up_pow2 (n := outEnd) (k := 4)
        (by decide) (by omega)
    have hroSz_bv : BitVec.ofNat 64 nb + BitVec.ofNat 64 ns + 3#64 &&& ~~~3#64 =
        BitVec.ofNat 64 roSz := by
      rw [bv64_add_nat_eq]
      simpa [roSz, vxgRowOkSz] using bv64_align_up_pow2 (n := nb + ns) (k := 2)
        (by decide) (by omega)
    have hsc_in : tqOff + 64 ≤ memBytes.toNat := by
      have hsc_le_bv := (by assumption :
        ¬ memBytes.toNat <
          ((outOff + BitVec.setWidth 64 outLen + 15#64 &&& ~~~15#64).toNat +
            nb % 2 ^ 64 * (4 % 2 ^ 64) +
            (BitVec.ofNat 64 nb + BitVec.ofNat 64 ns + 3#64 &&& ~~~3#64).toNat +
            ns % 2 ^ 64 * (4 % 2 ^ 64) + 64) % 2 ^ 64)
      have h4_64 : (4 % 2 ^ 64 : Nat) = 4 := by decide
      rw [houtEnd_eq, hgm_bv, hroSz_bv, h4_64,
        Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : ns < 2 ^ 64)] at hsc_le_bv
      have hgm_lt : (BitVec.ofNat 64 gmOff).toNat = gmOff :=
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [gmOff, vxgScBase]; omega)]
      have hroSz_lt : (BitVec.ofNat 64 roSz).toNat = roSz :=
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [roSz, vxgRowOkSz]; omega)]
      rw [hgm_lt, hroSz_lt] at hsc_le_bv
      have htq64 : gmOff + nb * 4 + roSz + ns * 4 + 64 < 2 ^ 64 := by
        dsimp only [gmOff, vxgScBase, roSz, vxgRowOkSz, outEnd]; omega
      rw [Nat.mod_eq_of_lt htq64] at hsc_le_bv
      dsimp only [tqOff, vxgTqOff, soOff, vxgStepOffOff, roOff, vxgRowOkOff]
      omega
    have hroAddr_bv : memBase + BitVec.ofNat 64 gmOff + BitVec.ofNat 64 nb * 4#64 =
        memBase + BitVec.ofNat 64 roOff := by
      rw [BitVec.add_assoc, bv64_mul_lit, bv64_add_nat_eq]; rfl
    have hsoAddr_bv : memBase + BitVec.ofNat 64 roOff + BitVec.ofNat 64 roSz =
        memBase + BitVec.ofNat 64 soOff := by
      rw [bv64_add_base_eq]; rfl
    have htqAddr_bv : memBase + BitVec.ofNat 64 soOff + BitVec.ofNat 64 ns * 4#64 =
        memBase + BitVec.ofNat 64 tqOff := by
      rw [BitVec.add_assoc, bv64_mul_lit, bv64_add_nat_eq]; rfl
    rw [houtEnd_eq, hbaseOff_eq, hgm_bv, hroSz_bv, hroAddr_bv, hsoAddr_bv]
    have houtGm : outEnd ≤ gmOff := by dsimp only [gmOff, vxgScBase]; omega
    have hbaseGm : baseOff + 32 * nb ≤ gmOff := by
      have h1 : baseOff + 32 * nb ≤ stepsOff := by
        dsimp only [stepsOff, vxgStepsOff, baseOff, vxgBaseOff]; omega
      exact Nat.le_trans h1 (Nat.le_trans hhdr_le houtGm)
    have hgmRo : gmOff + 4 * nb = roOff := rfl
    have hroSo : roOff + nb + ns ≤ soOff := by
      dsimp only [soOff, vxgStepOffOff, roSz, vxgRowOkSz]; omega
    have hroCap : roOff + nb ≤ memCap.toNat := by
      have h1 : roOff + nb ≤ tqOff := by
        dsimp only [tqOff, vxgTqOff, soOff, vxgStepOffOff, roOff, roSz, vxgRowOkSz]; omega
      exact Nat.le_trans h1 (Nat.le_trans (by omega) hBytesCap)
    refine vg_verify_zero_gm_loop_wp hInv hwLen memCap.isLt rfl hgmRo
      (Nat.le_trans (Nat.le_add_right roOff nb) hroCap) hm0 ?_
    intro wmem1 m1 hw1Len hw1Pre hw1Post hz1 hm1
    have hBaseRecs := has_vg_check_base_recs hSpecs
    have hbaseOff_toNat : (BitVec.ofNat 64 baseOff).toNat = baseOff := by
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [baseOff, vxgBaseOff]; omega)]
    have hnb_toNat : (BitVec.ofNat 64 nb).toNat = nb := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let Q1 : Post [Ty.bool] := fun r m' => ∃ wmem2,
      wmem2.length = wmem1.length ∧
        (∀ i < roOff, wmem2[i]? = wmem1[i]?) ∧
        (∀ i, roOff + nb ≤ i → i < memCap.toNat → wmem2[i]? = wmem1[i]?) ∧
        (r.fst = true → BaseRecsChecked wmem2 baseOff roOff nb F_cur s.core.cur_vars s.core.vals) ∧
        (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem2 ⋆ R) m'
    simp only [wp, vals, Arg.val]
    refine ⟨Q1, X, hBaseRecs _ m1 Q1 X ⟨c, F0, F_cur, ext, s, wmem1, memCap.toNat, roOff, R,
      rfl, hInv, hLvl0, hw1Len, hCap32, rfl,
      by rw [hbaseOff_toNat, hnb_toNat, ← hgmRo]; exact Nat.le_trans hbaseGm (Nat.le_add_right _ _),
      by rw [hnb_toNat]; exact hroCap, hm1,
      fun ok1 wmem2 m2 hw2Len hw2Pre hw2Post hRecs2 hm2 =>
        ⟨wmem2, hw2Len,
          by simpa using hw2Pre,
          fun i hi => hw2Post i (by rw [hnb_toNat]; exact hi),
          fun hok => by
            have hr := hRecs2 hok
            rwa [hbaseOff_toNat, hnb_toNat] at hr,
          hm2⟩⟩, ?_, fun _ _ _ _ hx => hx⟩
    · rintro ⟨ok1, ⟨⟩⟩ m2 ⟨wmem2, hw2Len, hw2Pre, hw2Post, hRecs2, hm2⟩
      have hm2Len : wmem2.length = memCap.toNat := hw2Len.trans hw1Len
      c0_hfast_nogrp
      refine ⟨fun hok1 => ?_, fun _ => hFail wmem2 m2 hm2Len hm2⟩
      have hRecsOk : BaseRecsChecked wmem2 baseOff roOff nb F_cur s.core.cur_vars s.core.vals :=
        hRecs2 hok1
      have hGot2 : GotMaskSound wmem2 baseOff gmOff nb F_cur :=
        gotMaskSound_of_zeros fun b hb => by
          rw [rdU32At_congr fun k hk => hw2Pre _ (by omega)]
          exact hz1 b hb
      have hw2_hdr : ∀ i < gmOff, wmem2[i]? = wmem0[i]? := fun i hi =>
        (hw2Pre i (by omega)).trans (hw1Pre i hi)
      have hcevOff_le : vxgCevOff outOff.toNat (vxgNBase wmem2 outOff.toNat) +
          12 * vxgNCev wmem2 outOff.toNat ≤ gmOff := by
        have hnb2 : vxgNBase wmem2 outOff.toNat = nb := by
          dsimp only [vxgNBase]
          rw [rdU32At_congr fun k hk => hw2_hdr _ (by omega)]; exact hNb
        have hnc2 : vxgNCev wmem2 outOff.toNat = nc := by
          dsimp only [vxgNCev]
          rw [rdU32At_congr fun k hk => hw2_hdr _ (by omega)]; exact hNc
        rw [hnb2, hnc2]
        have : vxgCevOff outOff.toNat nb + 12 * nc ≤ stepsOff := by
          dsimp only [vxgCevOff, stepsOff, vxgStepsOff]; omega
        exact Nat.le_trans this (Nat.le_trans hhdr_le houtGm)
      have hgmCap : gmOff + 4 * vxgNBase wmem2 outOff.toNat ≤ memCap.toNat := by
        have hnb2 : vxgNBase wmem2 outOff.toNat = nb := by
          dsimp only [vxgNBase]
          rw [rdU32At_congr fun k hk => hw2_hdr _ (by omega)]; exact hNb
        rw [hnb2, hgmRo]; omega
      have hwf2 : ∀ b < vxgNBase wmem2 outOff.toNat,
          BaseRecWf wmem2 (vxgBaseOff outOff.toNat) s.core.cur_vars s.core.vals b := by
        have hnb2 : vxgNBase wmem2 outOff.toNat = nb := by
          dsimp only [vxgNBase]
          rw [rdU32At_congr fun k hk => hw2_hdr _ (by omega)]; exact hNb
        rw [hnb2]; exact fun b hb => (hRecsOk b hb).1
      have hGot2' : GotMaskSound wmem2 (vxgBaseOff outOff.toNat) gmOff
          (vxgNBase wmem2 outOff.toNat) F_cur := by
        have hnb2 : vxgNBase wmem2 outOff.toNat = nb := by
          dsimp only [vxgNBase]
          rw [rdU32At_congr fun k hk => hw2_hdr _ (by omega)]; exact hNb
        rw [hnb2]; exact hGot2
      have hClauseEvs := has_vg_check_clause_evs hSpecs
      let Q2 : Post [Ty.bool] := fun r m' => ∃ wmem3,
        wmem3.length = wmem2.length ∧
          (∀ i < gmOff, wmem3[i]? = wmem2[i]?) ∧
          (∀ i, gmOff + 4 * vxgNBase wmem2 outOff.toNat ≤ i → i < memCap.toNat →
            wmem3[i]? = wmem2[i]?) ∧
          (r.fst = true →
            GotMaskSound wmem3 (vxgBaseOff outOff.toNat) gmOff (vxgNBase wmem2 outOff.toNat)
              F_cur) ∧
          (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem3 ⋆ R) m'
      refine ⟨Q2, X, hClauseEvs _ m2 Q2 X ⟨c, F0, F_cur, ext, s, wmem2, memCap.toNat, gmOff, R,
        rfl, hInv, hLvl0, hm2Len, hCap32, rfl, hcevOff_le, hgmCap, hwf2, hGot2', hm2,
        fun ok2 wmem3 m3 hw3Len hw3Pre hw3Post hGot3 hm3 =>
          ⟨wmem3, hw3Len, hw3Pre, hw3Post, hGot3, hm3⟩⟩, ?_, fun _ _ _ _ hx => hx⟩
      rintro ⟨ok2, ⟨⟩⟩ m3 ⟨wmem3, hw3Len, hw3Pre, hw3Post, hGot3, hm3⟩
      have hm3Len : wmem3.length = memCap.toNat := hw3Len.trans hm2Len
      refine ⟨fun hok2 => ?_, fun _ => hFail wmem3 m3 hm3Len hm3⟩
      have hw3_hdr : ∀ i < gmOff, wmem3[i]? = wmem0[i]? := fun i hi =>
        (hw3Pre i hi).trans (hw2_hdr i hi)
      have hnb2 : vxgNBase wmem2 outOff.toNat = nb := by
        dsimp only [vxgNBase]
        rw [rdU32At_congr fun k hk => hw2_hdr _ (by omega)]; exact hNb
      have hw3_ro : ∀ b < nb, wmem3[roOff + b]? = wmem2[roOff + b]? := fun b hb =>
        hw3Post (roOff + b) (by omega) (by omega)
      have hRecs3 :
          BaseRecsChecked wmem3 baseOff roOff nb F_cur s.core.cur_vars s.core.vals :=
        baseRecsChecked_congr hRecsOk (fun i hi => hw3Pre i (by omega)) hw3_ro
      have hGot3' : GotMaskSound wmem3 baseOff gmOff nb F_cur := by
        have := hGot3 hok2
        rw [hnb2] at this; exact this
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
      have hBinEvs := has_vg_check_bin_evs hSpecs
      let Q3 : Post [Ty.bool] := fun r m' => ∃ wmem4,
        wmem4.length = wmem3.length ∧
          (∀ i < gmOff, wmem4[i]? = wmem3[i]?) ∧
          (∀ i, gmOff + 4 * vxgNBase wmem3 outOff.toNat ≤ i → i < memCap.toNat →
            wmem4[i]? = wmem3[i]?) ∧
          (r.fst = true →
            GotMaskSound wmem4 (vxgBaseOff outOff.toNat) gmOff (vxgNBase wmem3 outOff.toNat)
              F_cur) ∧
          (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem4 ⋆ R) m'
      refine ⟨Q3, X, hBinEvs _ m3 Q3 X ⟨c, F0, F_cur, ext, s, wmem3, memCap.toNat, gmOff, R,
        rfl, hInv, hLvl0, hm3Len, hCap32, rfl,
        by rw [hnb3, hnc3, hnbev3]; exact hbevOff_le,
        by rw [hnb3, hgmRo]; exact Nat.le_trans (Nat.le_add_right _ _) hroCap,
        by rw [hnb3]; exact fun b hb => (hRecs3 b hb).1,
        by rw [hnb3]; exact hGot3', hm3,
        fun ok3 wmem4 m4 hw4Len hw4Pre hw4Post hGot4 hm4 =>
          ⟨wmem4, hw4Len, hw4Pre, hw4Post, hGot4, hm4⟩⟩,
        ?_, fun _ _ _ _ hx => hx⟩
      rintro ⟨ok3, ⟨⟩⟩ m4 ⟨wmem4, hw4Len, hw4Pre, hw4Post, hGot4, hm4⟩
      have hm4Len : wmem4.length = memCap.toNat := hw4Len.trans hm3Len
      refine ⟨fun hok3 => ?_, fun _ => hFail wmem4 m4 hm4Len hm4⟩
      have hw4_hdr : ∀ i < gmOff, wmem4[i]? = wmem0[i]? := fun i hi =>
        (hw4Pre i hi).trans (hw3_hdr i hi)
      have hw4_ro : ∀ b < nb, wmem4[roOff + b]? = wmem3[roOff + b]? := fun b hb =>
        hw4Post (roOff + b) (by rw [hnb3]; omega) (by omega)
      have hRecs4 :
          BaseRecsChecked wmem4 baseOff roOff nb F_cur s.core.cur_vars s.core.vals :=
        baseRecsChecked_congr hRecs3 (fun i hi => hw4Pre i (by omega)) hw4_ro
      have hGot4' : GotMaskSound wmem4 baseOff gmOff nb F_cur := by
        have := hGot4 hok3; rw [hnb3] at this; exact this
      refine vg_verify_steps_wp hSpecs hInv hLvl0 hm4Len hBytesCap hBytes32 hCap32
        houtLen32 houtIn hMagic hVer hNb hNc hNbev hNs hTotB hns32 hhdr_le rfl rfl rfl rfl rfl
        hsc_in houtGm hbaseGm hgmRo hroCap hw4_hdr hRecs4 hGot4' hm4 hFail hPost

public theorem vibesat_verify_vxg1_wp (Γ : Env) (_hDeps : Γ.Sat xorGaussDeps)
    (hSpecs : Γ.Sat xorGaussSpecs) (a : Tup Val [i64, i64, i64, i64, i32]) (m : Mem 64)
    (Q : Post [i32, i64, i32]) (X : XPost) (hPre : vibesatVerifyVxg1Spec a m Q X) :
    Func.wp Γ XorGaussWasm.Part2.vibesat_verify_vxg1_body a m Q X := by
  rcases a with ⟨h, memBase, memBytes, outOff, outLen, ⟨⟩⟩
  rcases hPre with ⟨c, F0, F_cur, ext, s, memCap, R, rfl, hInv, hLvl0, hBytesCap, hBytes32,
    hOutOff32, hm, hPost⟩
  dsimp only [Func.wp, XorGaussWasm.Part2.vibesat_verify_vxg1_body]
  c0_hfast_nogrp
  · exact hPost 0#32 0#64 0#32 m (Or.inl rfl) (fun _ => hm) (fun hne => absurd rfl hne)
  · exact hPost 0#32 0#64 0#32 m (Or.inl rfl) (fun _ => hm) (fun hne => absurd rfl hne)
  · have houtLen32 : 32 ≤ outLen.toNat := by
      have hbv : ¬outLen < 32#32 := by assumption
      have h32 : 32 < 2 ^ 32 := by decide
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, Nat.not_lt] at hbv
      exact hbv
    have houtIn : outOff.toNat + outLen.toNat ≤ memBytes.toNat := by
      have hbv : ¬memBytes < outOff + outLen.setWidth 64 := by assumption
      have hout32 : outLen.toNat < 2 ^ 64 := Nat.lt_trans outLen.isLt (by decide)
      have hsum64 : outOff.toNat + outLen.toNat < 2 ^ 64 := by omega
      simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt hout32, Nat.mod_eq_of_lt hsum64, Nat.not_lt] at hbv
      exact hbv
    have hsplit : region memBase memCap.toNat =
        region memBase memBytes.toNat ⋆
          region (memBase + BitVec.ofNat 64 memBytes.toNat) (memCap.toNat - memBytes.toNat) := by
      have hs := region_split (a := memBase) (n1 := memBytes.toNat)
        (n2 := memCap.toNat - memBytes.toNat) (by have := memCap.isLt; omega)
      rwa [Nat.add_sub_of_le hBytesCap] at hs
    let Rtail :=
      region (memBase + BitVec.ofNat 64 memBytes.toNat) (memCap.toNat - memBytes.toNat) ⋆ R
    have hmSplit : (region memBase memBytes.toNat ⋆ (FullM6HdrMem c ext s ⋆ Rtail)) m := by
      rw [hsplit] at hm
      dsimp only [Rtail]
      exact sep_cast hm (by ac_rfl)
    obtain ⟨wmem0, hw0Len, hm0⟩ := region_sep_elim hmSplit
    have hm0' : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem0 ⋆ Rtail) m :=
      sep_cast hm0 (by ac_rfl)
    have hm0_rev : (wasmMemBytes memBase wmem0 ⋆ (FullM6HdrMem c ext s ⋆ Rtail)) m :=
      sep_cast hm0' (by ac_rfl)
    have hw0_lt64 : wmem0.length < 2 ^ 64 := by omega
    have hFail : ∀ wmem' m', wmem'.length = memBytes.toNat →
        (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ Rtail) m' →
        Q (0#32, 0#64, 0#32, ()) m' := by
      intro wmem' m' hw' hm'
      refine hPost 0#32 0#64 0#32 m' (Or.inl rfl) (fun _ => ?_) (fun hne => absurd rfl hne)
      have hm1 : (bytes memBase wmem' ⋆ (FullM6HdrMem c ext s ⋆ Rtail)) m' :=
        sep_cast hm' (by ac_rfl)
      have hm2 := sep_mono (fun _ hb => hw' ▸ bytes_to_region hb) hm1
      rw [hsplit]
      dsimp only [Rtail] at hm2
      exact sep_cast hm2 (by ac_rfl)
    have hPostBytes : ∀ res stepOffAddr nSteps m',
        res = 0#32 ∨ res = 1#32 ∨ res = 2#32 →
        (res = 0#32 → (FullM6HdrMem c ext s ⋆ region memBase memBytes.toNat ⋆ Rtail) m') →
        (res ≠ 0#32 → ∃ wmem, wmem.length = memBytes.toNat ∧
          (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ Rtail) m' ∧
          (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
          (nSteps.toNat = 0 ∨ ∃ off, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
            CommitStepTableOk wmem memBytes.toNat off nSteps.toNat F_cur s.core.cur_vars)) →
        Q (res, stepOffAddr, nSteps, ()) m' := by
      intro res stepOffAddr nSteps m' hres h0 hnz
      refine hPost res stepOffAddr nSteps m' hres ?_ ?_
      · intro hr0
        have hm0' := h0 hr0
        rw [hsplit]
        dsimp only [Rtail] at hm0'
        exact sep_cast hm0' (by ac_rfl)
      · intro hrne
        rcases hnz hrne with ⟨wmemB, hwBLen, hmB, hUnsat, hCmt⟩
        dsimp only [Rtail, wasmMemBytes] at hmB
        have hmTail :
            (region (memBase + BitVec.ofNat 64 memBytes.toNat) (memCap.toNat - memBytes.toNat) ⋆
              (bytes memBase wmemB ⋆ FullM6HdrMem c ext s ⋆ R)) m' :=
          sep_cast hmB (by ac_rfl)
        obtain ⟨wmemT, hwTLen, hmT⟩ := region_sep_elim hmTail
        have hmBT : ((bytes memBase wmemB ⋆ bytes (memBase + BitVec.ofNat 64 wmemB.length) wmemT) ⋆
            (FullM6HdrMem c ext s ⋆ R)) m' := by
          rw [hwBLen]
          dsimp only [bytes] at hmT ⊢
          exact sep_cast hmT (by ac_rfl)
        have hlenFull : (wmemB ++ wmemT).length = memCap.toNat := by
          rw [List.length_append, hwBLen, hwTLen]; omega
        have hmFull : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase (wmemB ++ wmemT) ⋆ R) m' := by
          have hmApp := sep_mono (P' := bytes memBase (wmemB ++ wmemT))
            (fun _ hb => bytes_append_elim (by have := memCap.isLt; omega) hb) hmBT
          dsimp only [wasmMemBytes]
          exact sep_cast hmApp (by ac_rfl)
        refine ⟨wmemB ++ wmemT, hlenFull, hmFull, hUnsat, ?_⟩
        rcases hCmt with hz | ⟨off, rfl, hTab⟩
        · exact Or.inl hz
        · exact Or.inr ⟨off, rfl, commitStepTableOk_append hlenFull (by omega)
            (hwBLen ▸ hTab)⟩
    have hout_fit : ∀ k, k + 4 ≤ 32 → outOff.toNat + k + 4 ≤ wmem0.length := fun k hk => by
      omega
    have houtOff_eq : outOff = BitVec.ofNat 64 outOff.toNat := BitVec.eq_of_toNat_eq (by simp)
    rw [houtOff_eq]
    refine wp_call_vg_rd32 hSpecs (off := outOff.toNat) (hout_fit 0 (by decide)) hw0_lt64
      hm0_rev ?_
    c0_hfast_nogrp
    · exact hFail wmem0 m hw0Len hm0'
    · have hMagic : rdU32At wmem0 outOff.toNat = vxgMagic := by assumption
      rw [bv64_add_base_lit]
      have hld_ver := load_bytes_u16_deriv (base := memBase) (wmem := wmem0)
        (off := outOff.toNat + 4) (R := FullM6HdrMem c ext s ⋆ Rtail)
        (by omega) (by omega) hm0_rev
      refine ⟨BitVec.truncate 16 (rdU16At wmem0 (outOff.toNat + 4)), hld_ver, ?_⟩
      c0_hfast_nogrp
      rw [bv64_add_base_lit]
      have hld_flg := load_bytes_u16_deriv (base := memBase) (wmem := wmem0)
        (off := outOff.toNat + 6) (R := FullM6HdrMem c ext s ⋆ Rtail)
        (by omega) (by omega) hm0_rev
      refine ⟨BitVec.truncate 16 (rdU16At wmem0 (outOff.toNat + 6)), hld_flg, ?_⟩
      c0_hfast_nogrp
      · exact hFail wmem0 m hw0Len hm0'
      · have hVer : rdU16At wmem0 (outOff.toNat + 4) = 1#32 := by
          rw [← rdU16At_trunc_zext]; exact (by assumption)
        rw [bv64_add_lit]
        refine wp_call_vg_rd32 hSpecs (off := outOff.toNat + 8) (hout_fit 8 (by decide))
          hw0_lt64 hm0_rev ?_
        c0_hfast_nogrp; rw [bv64_add_lit]
        refine wp_call_vg_rd32 hSpecs (off := outOff.toNat + 12) (hout_fit 12 (by decide))
          hw0_lt64 hm0_rev ?_
        c0_hfast_nogrp; rw [bv64_add_lit]
        refine wp_call_vg_rd32 hSpecs (off := outOff.toNat + 16) (hout_fit 16 (by decide))
          hw0_lt64 hm0_rev ?_
        c0_hfast_nogrp; rw [bv64_add_lit]
        refine wp_call_vg_rd32 hSpecs (off := outOff.toNat + 20) (hout_fit 20 (by decide))
          hw0_lt64 hm0_rev ?_
        c0_hfast_nogrp; rw [bv64_add_lit]
        refine wp_call_vg_rd32 hSpecs (off := outOff.toNat + 24) (hout_fit 24 (by decide))
          hw0_lt64 hm0_rev ?_
        c0_hfast_nogrp
        · exact hFail wmem0 m hw0Len hm0'
        · have hTotB : (rdU32At wmem0 (outOff.toNat + 24)).toNat = outLen.toNat := by
            have heq : rdU32At wmem0 (outOff.toNat + 24) = outLen := by assumption
            exact congrArg BitVec.toNat heq
          let nb := (rdU32At wmem0 (outOff.toNat + 8)).toNat
          let nc := (rdU32At wmem0 (outOff.toNat + 12)).toNat
          let nbev := (rdU32At wmem0 (outOff.toNat + 16)).toNat
          let ns := (rdU32At wmem0 (outOff.toNat + 20)).toNat
          have hz32 {off val : Nat} (hv : (rdU32At wmem0 (outOff.toNat + off)).toNat = val) :
              (rdU32At wmem0 (outOff.toNat + off)).setWidth 64 = BitVec.ofNat 64 val := by
            apply BitVec.eq_of_toNat_eq; simp [hv]
          rw [hz32 (rfl : _ = nb), hz32 (rfl : _ = nc), hz32 (rfl : _ = nbev),
            hz32 (rfl : _ = ns), ← houtOff_eq]
          refine wp_join_group (fun _ m_ => m = m_) ?_ fun Js hJs => ?_
          · rintro _ _ _ rfl
            dsimp only [Blocks.get]
            exact vg_verify_main_body_wp hSpecs hInv hLvl0 hw0Len (Nat.le_refl _) hBytes32 hBytes32
              hOutOff32 houtLen32 houtIn hMagic hVer rfl rfl rfl rfl hTotB hm0' hFail hPostBytes
          · c0_hfast_nogrp
            · exact hFail wmem0 m hw0Len hm0'
            · refine hPostBytes 1#32 0#64 0#32 m (Or.inr (Or.inl rfl))
                (fun h0 => absurd h0 (by decide)) fun _ =>
                ⟨wmem0, hw0Len, hm0', fun h2 => absurd h2 (by decide), Or.inl (by decide)⟩
            · exact hJs () m rfl
            · exact hJs () m rfl
            · exact hJs () m rfl
            · exact hJs () m rfl

end LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp6

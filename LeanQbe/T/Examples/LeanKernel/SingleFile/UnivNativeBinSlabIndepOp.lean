/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Operation Soundness (`UnivNativeBinSlabIndepOp`)

Proves soundness of `zsCheckOpAnd`, `zsCheckOpAdd`, `zsCheckOpSub`, `zsCheckOpShl`,
`zsCheckOpLshr`, `zsCheckOpMul`, `zsCheckOpCode`, and `zsCheckOp` with respect to `evalOp`
across any `ZSValidPair` (zero slack, 8-byte alignment, no `ZSGoodPair` needed).
-/

-- Compile-time guard: strictly arch-free (0 ISA imports).
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepOp leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp

public section

/-! ## 1. BitVec & Scalar Arithmetic Helpers -/

private theorem zs_op_add_neg (x : BitVec 64) : x + -x = 0#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega

private theorem zs_op_ofNat_toNat (b : BitVec 64) : BitVec.ofNat 64 b.toNat = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt]

private theorem zs_op_sub_ofNat_offset {off : Nat} {b : BitVec 64} (hle : b.toNat ≤ off)
    (base : BitVec 64) :
    base + BitVec.ofNat 64 off - b = base + BitVec.ofNat 64 (off - b.toNat) := by
  have hsub : BitVec.ofNat 64 off - b = BitVec.ofNat 64 (off - b.toNat) := by
    have hadd : BitVec.ofNat 64 (off - b.toNat) + b = BitVec.ofNat 64 off := by
      rw [show BitVec.ofNat 64 (off - b.toNat) + b =
          BitVec.ofNat 64 (off - b.toNat) + BitVec.ofNat 64 b.toNat from
          congrArg _ (zs_op_ofNat_toNat b).symm,
        ← BitVec.ofNat_add, Nat.sub_add_cancel hle]
    have hc := congrArg (· - b) hadd
    simpa [BitVec.add_sub_cancel] using hc.symm
  rw [← hsub]; simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem zs_op_sub_cancel_delta (a₁ b₁ d : BitVec 64) :
    (a₁ + d) - (b₁ + d) = a₁ - b₁ := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc a₁ + d + (-b₁ + -d) = (d + -d) + (a₁ + -b₁) := by ac_rfl
    _ = 0#64 + (a₁ + -b₁) := by rw [zs_op_add_neg]
    _ = a₁ + -b₁ := BitVec.zero_add _

private theorem zs_op_sub_shiftedBase_eq (a₁ b₁ b₂ h : BitVec 64) :
    (a₁ + (b₂ - b₁)) - (b₂ - h) = a₁ - (b₁ - h) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc a₁ + (b₂ + -b₁) + (-b₂ + h) = (b₂ + -b₂) + (a₁ + (-b₁ + h)) := by ac_rfl
    _ = 0#64 + (a₁ + (-b₁ + h)) := by rw [zs_op_add_neg]
    _ = a₁ + (-b₁ + h) := BitVec.zero_add _

private theorem zs_op_base_sub_delta (b₁ b₂ off y : BitVec 64) :
    b₂ + off - y = (b₁ + off - y) + (b₂ - b₁) := by
  simp only [BitVec.sub_eq_add_neg]
  calc b₂ + off + -y = 0#64 + (b₂ + off + -y) := (BitVec.zero_add _).symm
    _ = (b₁ + -b₁) + (b₂ + off + -y) := by rw [zs_op_add_neg]
    _ = (b₁ + off + -y) + (b₂ + -b₁) := by ac_rfl

private theorem zs_op_ptrRegion_decomp {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {k : ZSRKind} {r : RegionId}
    (hp : zsPtrRegion? k = some r) {a₁ a₂ : BitVec 64}
    (ha : ZSValRel cfg ρ₁ ρ₂ k i64 a₁ a₂) :
    r < cfg.numRegions ∧ a₂ = a₁ + ρ₁.delta ρ₂ r := by
  cases k with
  | ptr r' bnd =>
    simp only [zsPtrRegion?, Option.some.injEq] at hp; subst hp
    exact ZSPtrBnd.le_sound hV₁ (b₂ := .unbnd) rfl ha
  | hdr r' _ _ _ =>
    simp only [zsPtrRegion?, Option.some.injEq] at hp; subst hp
    rcases ha with ⟨hr, off, _, _, _, _, rfl, rfl⟩
    refine ⟨hr, ?_⟩
    simp only [Placement.delta, BitVec.sub_eq_add_neg]
    calc ρ₂.base r' + BitVec.ofNat 64 off
        = 0#64 + (ρ₂.base r' + BitVec.ofNat 64 off) := (BitVec.zero_add _).symm
      _ = (ρ₁.base r' + -(ρ₁.base r')) + (ρ₂.base r' + BitVec.ofNat 64 off) := by
          rw [zs_op_add_neg]
      _ = ρ₁.base r' + BitVec.ofNat 64 off + (ρ₂.base r' + -(ρ₁.base r')) := by ac_rfl
  | _ => cases hp

private theorem zs_op_bounded_ptr_decomp {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {k : ZSRKind} {r : RegionId} (hb : zsBoundedPtrRegion? k = some r)
    {a₁ a₂ : BitVec 64} (ha : ZSValRel cfg ρ₁ ρ₂ k i64 a₁ a₂) :
    r < cfg.numRegions ∧ ∃ off ≤ ρ₁.size r,
      a₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ a₂ = ρ₂.base r + BitVec.ofNat 64 off := by
  cases k with
  | ptr r' bnd =>
    cases bnd with
    | bnd _ =>
      simp only [zsBoundedPtrRegion?, Option.some.injEq] at hb; subst hb
      rcases ha with ⟨hr, off, _, hhi, rfl, rfl⟩; exact ⟨hr, off, hhi, rfl, rfl⟩
    | strictInReg =>
      simp only [zsBoundedPtrRegion?, Option.some.injEq] at hb; subst hb
      rcases ha with ⟨hr, off, hlt, rfl, rfl⟩; exact ⟨hr, off, Nat.le_of_lt hlt, rfl, rfl⟩
    | room _ =>
      simp only [zsBoundedPtrRegion?, Option.some.injEq] at hb; subst hb
      rcases ha with ⟨hr, off, hle, rfl, rfl⟩; exact ⟨hr, off, by omega, rfl, rfl⟩
    | _ => cases hb
  | hdr r' _ _ _ =>
    simp only [zsBoundedPtrRegion?, Option.some.injEq] at hb; subst hb
    rcases ha with ⟨hr, off, _, _, _, hhi, rfl, rfl⟩; exact ⟨hr, off, hhi, rfl, rfl⟩
  | _ => cases hb

private theorem zs_scalRel_zero_lo_of_le {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {n : Nat}
    {v v' : BitVec n} (hle : v'.toNat ≤ v.toNat) :
    (∀ {r lo}, ZSScalRel cfg ρ₁ ρ₂ (.regCap r lo) (.bits n) v →
      ZSScalRel cfg ρ₁ ρ₂ (if n == 64 then .regCap r 0 else .any) (.bits n) v') ∧
    (∀ {r lo}, ZSScalRel cfg ρ₁ ρ₂ (.baseCap r lo) (.bits n) v →
      ZSScalRel cfg ρ₁ ρ₂ (if n == 64 then .baseCap r 0 else .any) (.bits n) v') ∧
    (∀ {lo hi st}, ZSScalRel cfg ρ₁ ρ₂ (.range lo hi st) (.bits n) v →
      ZSScalRel cfg ρ₁ ρ₂ (.range 0 hi 1) (.bits n) v') := by
  refine ⟨fun {r lo} h => ?_, fun {r lo} h => ?_, fun h => ?_⟩
  · by_cases hn : n = 64
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨h.1, Nat.zero_le _, Nat.le_trans hle h.2.2⟩
    · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]; trivial
  · by_cases hn : n = 64
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte]
      rcases h with ⟨hr, _, hf1, hf2⟩
      exact ⟨hr, Nat.zero_le _, by omega, by omega⟩
    · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]; trivial
  · exact ⟨Nat.zero_le _, Nat.le_trans hle h.2.1, Nat.one_dvd _⟩

private theorem zs_valRel_eq_of_isScal {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {k : ZSRKind} {t : Ty}
    {v₁ v₂ : Val t} (hsc : k.isScal = true) (hrel : ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    v₁ = v₂ := by
  cases k with
  | scal _ => exact hrel.1
  | _ => cases hsc

/-! ## 2. Per-OpCode Arithmetic / Bitwise Soundness -/

private theorem zsCheckOpShl_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {n : Nat} {a b : Arg K (.bits n)}
    {vis : List ZSVarInfo}
    (hchk : zsCheckOpCode cfg nv env (.shl (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.shl (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.shl (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
  dsimp only [zsCheckOpCode] at hchk
  peel1 hchk => va hai; peel1 hchk => vb hbi
  have hva := (zsArgInfo_sound henv hai ha1 ha2).1
  have hvb := (zsArgInfo_sound henv hbi hb1 hb2).1
  unfold zsCheckOpShl at hchk
  cases hka : va.kind with
  | scal sa =>
    cases hkb : vb.kind with
    | scal sb =>
      rw [hka, hkb] at hchk; cases hchk
      rw [hka] at hva; rw [hkb] at hvb
      rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
      refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
      cases sa with
      | range lo hi st =>
        cases sb with
        | range k k' _ =>
          dsimp only; split
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨⟨rfl, hkn⟩, _⟩, hhi_lt⟩
            rcases hsa with ⟨hlo, hhi, hdvd⟩; rcases hsb with ⟨hbl, hbh, _⟩
            have hbk : b₁.toNat = k := by omega
            have hmod : b₁.toNat % n = k := by rw [hbk, Nat.mod_eq_of_lt hkn]
            have hsh : (a₁ <<< (b₁.toNat % n)).toNat = a₁.toNat * 2 ^ k := by
              rw [hmod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
              have : a₁.toNat * 2 ^ k ≤ hi * 2 ^ k := Nat.mul_le_mul_right _ hhi
              exact Nat.mod_eq_of_lt (by omega)
            dsimp only [ZSScalRel]; rw [hsh]
            refine ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_le_mul_right _ hhi, ?_⟩
            rw [← Nat.sub_mul]; exact Nat.mul_dvd_mul_right hdvd (2 ^ k)
          · trivial
        | _ => trivial
      | _ => trivial
    | _ => rw [hka, hkb] at hchk; cases hchk
  | _ => rw [hka] at hchk; cases hchk

private theorem zsCheckOpLshr_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {n : Nat} {a b : Arg K (.bits n)}
    {vis : List ZSVarInfo}
    (hchk : zsCheckOpCode cfg nv env (.lshr (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.lshr (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.lshr (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
  dsimp only [zsCheckOpCode] at hchk
  peel1 hchk => va hai; peel1 hchk => vb hbi
  have hva := (zsArgInfo_sound henv hai ha1 ha2).1
  have hvb := (zsArgInfo_sound henv hbi hb1 hb2).1
  unfold zsCheckOpLshr at hchk
  cases hka : va.kind with
  | scal sa =>
    cases hkb : vb.kind with
    | scal sb =>
      rw [hka, hkb] at hchk; cases hchk
      rw [hka] at hva; rw [hkb] at hvb
      rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
      have hle_s : (a₁ >>> (b₁.toNat % n)).toNat ≤ a₁.toNat := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      have hl := zs_scalRel_zero_lo_of_le (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
        (v := a₁) (v' := a₁ >>> (b₁.toNat % n)) hle_s
      refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
      cases sb with
      | range k k' _ =>
        cases sa with
        | range lo hi _ =>
          dsimp only; split <;> try trivial
          next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨rfl, hkn⟩, _⟩; rcases hsb with ⟨hbl, hbh, _⟩
            have hsh : (a₁ >>> (b₁.toNat % n)).toNat = a₁.toNat / 2 ^ k := by
              rw [show b₁.toNat = k by omega, Nat.mod_eq_of_lt hkn,
                BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            dsimp only [ZSScalRel]; rw [hsh]
            exact ⟨Nat.div_le_div_right hsa.1, Nat.div_le_div_right hsa.2.1, Nat.one_dvd _⟩
        | regCap r _ =>
          dsimp only; split <;> try trivial
          next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨_, rfl⟩
            have h := hl.1 hsa; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h
        | baseCap r _ =>
          dsimp only; split <;> try trivial
          next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨_, rfl⟩
            have h := hl.2.1 hsa; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h
        | _ => trivial
      | _ => cases sa <;> trivial
    | _ => rw [hka, hkb] at hchk; cases hchk
  | _ => rw [hka] at hchk; cases hchk

private theorem zsCheckOpMul_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {n : Nat} {a b : Arg K (.bits n)}
    {vis : List ZSVarInfo}
    (hchk : zsCheckOpCode cfg nv env (.mul (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.mul (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.mul (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
  dsimp only [zsCheckOpCode] at hchk
  peel1 hchk => va hai; peel1 hchk => vb hbi
  have hva := (zsArgInfo_sound henv hai ha1 ha2).1
  have hvb := (zsArgInfo_sound henv hbi hb1 hb2).1
  unfold zsCheckOpMul at hchk
  cases hka : va.kind with
  | scal sa =>
    cases hkb : vb.kind with
    | scal sb =>
      rw [hka, hkb] at hchk; cases hchk
      rw [hka] at hva; rw [hkb] at hvb
      rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
      refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
      cases sa with
      | range lo₁ hi₁ s₁ =>
        cases sb with
        | range lo₂ hi₂ s₂ =>
          dsimp only; split
          · next hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hsa with ⟨hlo1, hhi1, hd1⟩; rcases hsb with ⟨hlo2, hhi2, hd2⟩
            have hle_m : a₁.toNat * b₁.toNat ≤ hi₁ * hi₂ := Nat.mul_le_mul hhi1 hhi2
            have hge_m : lo₁ * lo₂ ≤ a₁.toNat * b₁.toNat := Nat.mul_le_mul hlo1 hlo2
            have hmul : (a₁ * b₁).toNat = a₁.toNat * b₁.toNat := by
              rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
            split
            · next heq2 =>
              have := beq_iff_eq.mp heq2
              have hb_eq : b₁.toNat = lo₂ := by omega
              refine ⟨by omega, by omega, ?_⟩
              rw [hmul, hb_eq, ← Nat.sub_mul]; exact Nat.mul_dvd_mul_right hd1 lo₂
            · split
              · next heq1 =>
                have := beq_iff_eq.mp heq1
                have ha_eq : a₁.toNat = lo₁ := by omega
                refine ⟨by omega, by omega, ?_⟩
                rw [hmul, ha_eq, ← Nat.mul_sub]; exact Nat.mul_dvd_mul_left lo₁ hd2
              · exact ⟨by omega, by omega, Nat.one_dvd _⟩
          · trivial
        | _ => trivial
      | _ => trivial
    | _ => rw [hka, hkb] at hchk; cases hchk
  | _ => rw [hka] at hchk; cases hchk

private theorem zsCheckOpAnd_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie ZSVarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {n : Nat} {a b : Arg K (.bits n)} {vis : List ZSVarInfo}
    (hchk : zsCheckOpCode cfg nv env (.and (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.and (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.and (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
  dsimp only [zsCheckOpCode] at hchk
  peel1 hchk => va hai; peel1 hchk => vb hbi
  have hva := (zsArgInfo_sound henv hai ha1 ha2).1
  have hvb := (zsArgInfo_sound henv hbi hb1 hb2).1
  unfold zsCheckOpAnd at hchk
  cases hka : va.kind with
  | scal sa =>
    cases hkb : vb.kind with
    | scal sb =>
      rw [hka, hkb] at hchk; cases hchk
      rw [hka] at hva; rw [hkb] at hvb
      rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
      have hl := zs_scalRel_zero_lo_of_le (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
        (v := a₁) (v' := a₁ &&& b₁) (by rw [BitVec.toNat_and]; exact Nat.and_le_left)
      have hr := zs_scalRel_zero_lo_of_le (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
        (v := b₁) (v' := a₁ &&& b₁) (by rw [BitVec.toNat_and]; exact Nat.and_le_right)
      refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
      unfold zsCheckOpAndScal
      cases sa <;> cases sb <;> try first
        | exact hl.1 hsa | exact hr.1 hsb
        | exact hl.2.1 hsa | exact hr.2.1 hsb
        | exact hl.2.2 hsa | exact hr.2.2 hsb | trivial
      case range.range lo₁ hi₁ _ lo₂ hi₂ _ =>
        rcases hsa with ⟨hlo1, hhi1, _⟩; rcases hsb with ⟨hlo2, hhi2, _⟩
        dsimp only; split
        · next heq =>
          simp only [Bool.and_eq_true, beq_iff_eq] at heq
          have htn : (a₁ &&& b₁).toNat = Nat.land lo₁ lo₂ := by
            rw [BitVec.toNat_and, show a₁.toNat = lo₁ by omega, show b₁.toNat = lo₂ by omega]; rfl
          dsimp only [ZSScalRel]; rw [htn]; exact ⟨Nat.le_refl _, Nat.le_refl _, by simp⟩
        · exact ⟨Nat.zero_le _, Nat.le_min.mpr
            ⟨by rw [BitVec.toNat_and]
                have := Nat.and_le_left (n := a₁.toNat) (m := b₁.toNat); omega,
             by rw [BitVec.toNat_and]
                have := Nat.and_le_right (n := a₁.toNat) (m := b₁.toNat); omega⟩,
            Nat.one_dvd _⟩
    | ptr _ _ | hdr _ _ _ _ =>
      rw [hka, hkb] at hchk; rw [hka] at hva; rw [hkb] at hvb
      cases sa with
      | range m m' _ =>
        dsimp only at hchk
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          cases hpm : zsCheckAndPtrMask cfg _ m with
          | none => rw [hpm] at hchk; cases hchk
          | some kr =>
            rw [hpm] at hchk; cases hchk
            rcases hva with ⟨rfl, hlo, hhi, _⟩
            rw [BitVec.and_comm a₁ b₁, BitVec.and_comm a₁ b₂]
            exact ⟨rfl, henv.push_ofKind (zsCheckAndPtrMask_sound hvp hpm hvb (by omega))⟩
        · cases hchk
      | _ => dsimp only at hchk; cases hchk
    | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
      rw [hka, hkb] at hchk
      cases sa with
      | range _ _ _ =>
        dsimp only [zsCheckAndPtrMask, Option.map] at hchk; split at hchk <;> cases hchk
      | _ => dsimp only at hchk; cases hchk
  | ptr _ _ | hdr _ _ _ _ =>
    rw [hka] at hchk; rw [hka] at hva
    cases hkb : vb.kind with
    | scal sb =>
      rw [hkb] at hchk; rw [hkb] at hvb
      cases sb with
      | range m m' _ =>
        dsimp only at hchk
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          cases hpm : zsCheckAndPtrMask cfg _ m with
          | none => rw [hpm] at hchk; cases hchk
          | some kr =>
            rw [hpm] at hchk; cases hchk
            rcases hvb with ⟨rfl, hlo, hhi, _⟩
            exact ⟨rfl, henv.push_ofKind (zsCheckAndPtrMask_sound hvp hpm hva (by omega))⟩
        · cases hchk
      | _ => dsimp only at hchk; cases hchk
    | _ => rw [hkb] at hchk; dsimp only at hchk; cases hchk
  | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
    rw [hka] at hchk
    cases hkb : vb.kind with
    | scal sb =>
      rw [hkb] at hchk
      cases sb with
      | range _ _ _ =>
        dsimp only [zsCheckAndPtrMask, Option.map] at hchk; split at hchk <;> cases hchk
      | _ => dsimp only at hchk; cases hchk
    | _ => rw [hkb] at hchk; dsimp only at hchk; cases hchk

private theorem zsCheckOpAdd_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie ZSVarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {n : Nat} {a b : Arg K (.bits n)} {vis : List ZSVarInfo}
    (hchk : zsCheckOpCode cfg nv env (.add (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.add (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.add (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
  dsimp only [zsCheckOpCode] at hchk
  peel1 hchk => va hai; peel1 hchk => vb hbi
  have hva := (zsArgInfo_sound henv hai ha1 ha2).1
  have hvb := (zsArgInfo_sound henv hbi hb1 hb2).1
  have hptr : ∀ (ka' kb' : ZSRKind),
      ZSValRel cfg ρ₁ ρ₂ ka' (.bits n) a₁ a₂ →
      ZSValRel cfg ρ₁ ρ₂ kb' (.bits n) b₁ b₂ →
      (if (n != 64) = true then none
       else match zsCheckAddPtrScal cfg ka' kb' with
       | some k => some [.ofKind k]
       | none => (zsCheckAddPtrScal cfg kb' ka').map fun k => [.ofKind k]) = some vis →
      vis.length = 1 ∧
        ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
          (pushTup (as := [.bits n]) (a₁ + b₁, ()) vs₁)
          (pushTup (as := [.bits n]) (a₂ + b₂, ()) vs₂) := by
    intro ka' kb' ha' hb' hc
    split at hc
    · cases hc
    · next hn64 =>
      have hn64' : n = 64 := by
        cases hbeq : (n == 64)
        · simp [bne, hbeq] at hn64
        · exact beq_iff_eq.mp hbeq
      subst hn64'
      cases h1 : zsCheckAddPtrScal cfg ka' kb' with
      | some kr =>
        rw [h1] at hc; cases hc
        exact ⟨rfl, henv.push_ofKind (zsCheckAddPtrScal_sound hvp h1 ha' hb')⟩
      | none =>
        rw [h1] at hc
        cases h2 : zsCheckAddPtrScal cfg kb' ka' with
        | none => rw [h2] at hc; cases hc
        | some kr =>
          rw [h2] at hc; cases hc
          rw [BitVec.add_comm a₁ b₁, BitVec.add_comm a₂ b₂]
          exact ⟨rfl, henv.push_ofKind (zsCheckAddPtrScal_sound hvp h2 hb' ha')⟩
  unfold zsCheckOpAdd at hchk
  cases hka : va.kind with
  | scal sa =>
    cases hkb : vb.kind with
    | scal sb =>
      rw [hka, hkb] at hchk; cases hchk
      rw [hka] at hva; rw [hkb] at hvb
      rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
      refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
      cases sa with
      | range lo₁ hi₁ s₁ =>
        cases sb with
        | range lo₂ hi₂ s₂ =>
          dsimp only; split
          · next hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hsa with ⟨hlo1, hhi1, hd1⟩; rcases hsb with ⟨hlo2, hhi2, hd2⟩
            have hadd : (a₁ + b₁).toNat = a₁.toNat + b₁.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            refine ⟨by omega, by omega, ?_⟩
            rw [show (a₁ + b₁).toNat - (lo₁ + lo₂) = (a₁.toNat - lo₁) + (b₁.toNat - lo₂) by omega]
            exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd1)
              (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hd2)
          · trivial
        | _ => trivial
      | _ => trivial
    | ptr _ _ | hdr _ _ _ _ | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
      rw [hka, hkb] at hchk; rw [hka] at hva; rw [hkb] at hvb
      exact hptr (.scal sa) _ hva hvb hchk
  | ptr _ _ | hdr _ _ _ _ | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
    rw [hka] at hchk; rw [hka] at hva
    exact hptr _ vb.kind hva hvb hchk

private theorem zsCheckOpSub_ptrDiff_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie ZSVarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {n : Nat} {a b : Arg K (.bits n)} {va vb : ZSVarInfo} {vis : List ZSVarInfo}
    {a₁ a₂ b₁ b₂ : BitVec n}
    (ha1 : evalArg vs₁ a = some a₁) (ha2 : evalArg vs₂ a = some a₂)
    (hb1 : evalArg vs₁ b = some b₁) (hb2 : evalArg vs₂ b = some b₂)
    (hva : ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ va (t := .bits n) a₁ a₂)
    (hvb : ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vb (t := .bits n) b₁ b₂)
    (hchk : (if (n != 64) = true then none
      else match zsPtrRegion? va.kind, zsPtrRegion? vb.kind with
      | some r₁, some r₂ =>
          if (decide (r₁ < cfg.numRegions) && r₁ == r₂) = true then
            let diffTag :=
              match zsBoundedPtrRegion? va.kind, zsBoundedPtrRegion? vb.kind,
                  zsArgLevel? nv a, zsArgLevel? nv b with
              | some ra, some rb, some l1, some l2 =>
                  if ra == rb && vb.lePeers.contains l1 then some (ra, l2) else none
              | _, _, _, _ => none
            some [⟨.scal .any, [], [], none, [], diffTag⟩]
          else none
      | some r₁, none =>
          match vb.kind with
          | .shiftedBase r₂ _ =>
              if (decide (r₁ < cfg.numRegions) && r₁ == r₂) = true then
                some [.ofKind (.scal .any)]
              else none
          | _ => none
      | _, _ => none) = some vis) :
    vis.length = 1 ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
        (pushTup (as := [.bits n]) (a₁ - b₁, ()) vs₁)
        (pushTup (as := [.bits n]) (a₂ - b₂, ()) vs₂) := by
  split at hchk
  · cases hchk
  · next hn64 =>
    have hn64' : n = 64 := by
      cases hbeq : (n == 64)
      · simp [bne, hbeq] at hn64
      · exact beq_iff_eq.mp hbeq
    subst hn64'
    cases hpa : zsPtrRegion? va.kind with
    | none => rw [hpa] at hchk; cases hchk
    | some r₁ =>
      cases hpb : zsPtrRegion? vb.kind with
      | some r₂ =>
        rw [hpa, hpb] at hchk; dsimp only at hchk
        split at hchk
        · next hc =>
          cases hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨hr, rfl⟩
          have ha' := (zs_op_ptrRegion_decomp hvp.valid₁ hpa hva.1).2
          have hb' := (zs_op_ptrRegion_decomp hvp.valid₁ hpb hvb.1).2
          have heq : a₁ - b₁ = a₂ - b₂ := by
            rw [ha', hb']; exact (zs_op_sub_cancel_delta a₁ b₁ _).symm
          refine ⟨rfl, henv.push_varInfo ⟨⟨heq, trivial⟩, (fun h => by cases h),
            fun _ => ⟨fun _ h => False.elim (List.not_mem_nil h), ?_⟩⟩⟩
          intro r lp hdt
          cases hba : zsBoundedPtrRegion? va.kind with
          | none => rw [hba] at hdt; cases hdt
          | some ra =>
            cases hbb : zsBoundedPtrRegion? vb.kind with
            | none => rw [hba, hbb] at hdt; cases hdt
            | some rb =>
              cases hla : zsArgLevel? nv a with
              | none => rw [hba, hbb, hla] at hdt; cases hdt
              | some l1 =>
                cases hlb : zsArgLevel? nv b with
                | none => rw [hba, hbb, hla, hlb] at hdt; cases hdt
                | some l2 =>
                  rw [hba, hbb, hla, hlb] at hdt; dsimp only at hdt
                  split at hdt
                  · next hpeer =>
                    cases hdt
                    simp only [Bool.and_eq_true, beq_iff_eq] at hpeer
                    rcases hpeer with ⟨rfl, hmem_c⟩
                    have hmem : l1 ∈ vb.lePeers := List.mem_of_elem_eq_true hmem_c
                    obtain ⟨hra, oa, hoa, ha1_eq, _⟩ := zs_op_bounded_ptr_decomp hba hva.1
                    obtain ⟨_, ob, hob, hb1_eq, hb2_eq⟩ := zs_op_bounded_ptr_decomp hbb hvb.1
                    obtain ⟨_, hga1⟩ := zs_argLevel_get? hla ha1
                    obtain ⟨_, hga2⟩ := zs_argLevel_get? hla ha2
                    obtain ⟨hl2_lt, hgb1⟩ := zs_argLevel_get? hlb hb1
                    obtain ⟨_, hgb2⟩ := zs_argLevel_get? hlb hb2
                    have hle_ab : b₁.toNat ≤ a₁.toNat := by
                      have hp := (hvb.2.2 rfl).1 l1 hmem
                      have := hp.2 a₁ a₂ hga1 hga2
                      simpa only [cast_eq] using this
                    have hna : a₁.toNat = (ρ₁.base r).toNat + oa := by
                      rw [ha1_eq]; exact hvp.valid₁.add_ofNat_toNat hra hoa
                    have hnb : b₁.toNat = (ρ₁.base r).toNat + ob := by
                      rw [hb1_eq]; exact hvp.valid₁.add_ofNat_toNat hra hob
                    have hsub_nat : (a₁ - b₁).toNat = oa - ob := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle_ab)]; omega
                    refine ⟨hl2_lt, fun p₁ p₂ hp1 hp2 => ?_⟩
                    rw [hgb1] at hp1; rw [hgb2] at hp2; cases hp1; cases hp2
                    simp only [cast_eq]
                    exact ⟨ob, by omega, hb1_eq, hb2_eq⟩
                  · cases hdt
        · cases hchk
      | none =>
        rw [hpa, hpb] at hchk; dsimp only at hchk
        cases hkb : vb.kind with
        | shiftedBase r₂ hh =>
          rw [hkb] at hchk; dsimp only at hchk
          split at hchk
          · next hc =>
            cases hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
            rcases hc with ⟨_, rfl⟩
            have ha' := (zs_op_ptrRegion_decomp hvp.valid₁ hpa hva.1).2
            have hvb1 := hvb.1; rw [hkb] at hvb1
            rcases hvb1 with ⟨_, _, _, rfl, rfl⟩
            refine ⟨rfl, henv.push_ofKind ⟨?_, trivial⟩⟩
            rw [ha']; exact (zs_op_sub_shiftedBase_eq a₁ (ρ₁.base r₁) (ρ₂.base r₁) _).symm
          · cases hchk
        | _ => rw [hkb] at hchk; cases hchk

private theorem zsCheckOpSub_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie ZSVarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {n : Nat} {a b : Arg K (.bits n)} {vis : List ZSVarInfo}
    (hchk : zsCheckOpCode cfg nv env (.sub (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.sub (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.sub (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
  dsimp only [zsCheckOpCode] at hchk
  peel1 hchk => va hai; peel1 hchk => vb hbi
  have hva_all := zsArgInfo_sound henv hai ha1 ha2
  have hvb_all := zsArgInfo_sound henv hbi hb1 hb2
  have hfin : ∀ k, vis = [.ofKind k] →
      ZSValRel cfg ρ₁ ρ₂ k (.bits n) (a₁ - b₁) (a₂ - b₂) →
      vis.length = 1 ∧
        ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
          (pushTup (as := [.bits n]) (a₁ - b₁, ()) vs₁)
          (pushTup (as := [.bits n]) (a₂ - b₂, ()) vs₂) := by
    intro k rfl hv; exact ⟨rfl, henv.push_ofKind hv⟩
  have hshift_sub : ∀ {r : RegionId} {x₁ x₂ y₁ y₂ : BitVec 64}
      (hr : r < cfg.numRegions) (off : Nat),
      x₁ = ρ₁.base r + BitVec.ofNat 64 off → x₂ = ρ₂.base r + BitVec.ofNat 64 off → y₁ = y₂ →
      ZSValRel cfg ρ₁ ρ₂ (.ptr r .unbnd) i64 (x₁ - y₁) (x₂ - y₂) := by
    rintro r _ _ _ _ hr off rfl rfl rfl
    exact ⟨hr, zs_op_base_sub_delta (ρ₁.base r) (ρ₂.base r) _ _⟩
  unfold zsCheckOpSub at hchk
  cases hka : va.kind with
  | scal sa =>
    have hva := hva_all.1; rw [hka] at hva
    cases hkb : vb.kind with
    | scal sb =>
      have hvb := hvb_all.1; rw [hkb] at hvb
      rw [hka, hkb] at hchk; cases hchk
      rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
      apply hfin _ rfl; refine ⟨rfl, ?_⟩
      cases sa with
      | range lo₁ hi₁ s₁ =>
        cases sb with
        | range lo₂ hi₂ _ =>
          dsimp only; split <;> try trivial
          split <;> try trivial
          next hle =>
            rcases hsa with ⟨hlo1, hhi1, hd1⟩; rcases hsb with ⟨hlo2, hhi2, _⟩
            have hsub : (a₁ - b₁).toNat = a₁.toNat - b₁.toNat :=
              BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
            refine ⟨by omega, by omega, ?_⟩
            split
            · next heq =>
              have := beq_iff_eq.mp heq
              rw [show (a₁ - b₁).toNat - (lo₁ - hi₂) = a₁.toNat - lo₁ by omega]; exact hd1
            · exact Nat.one_dvd _
        | regCap r _ =>
          dsimp only; split <;> try trivial
          next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨hlo_u, hhi_u⟩, rfl⟩
            rcases hsa with ⟨hlo1, hhi1, _⟩; rcases hsb with ⟨hr, _, hhi_r⟩
            have hb_le : b₁.toNat ≤ a₁.toNat := by
              have := b₁.isLt; unfold zsU64MaxNat at hlo_u hhi_u; omega
            have hsub := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hb_le)
            have hfit1 := hvp.valid₁.fits r hr
            have hfit2 := hvp.valid₂.fits r hr
            have hsz := hvp.sameSize r hr
            unfold zsU64MaxNat at hlo_u hhi_u
            exact ⟨hr, b₁.toNat, by omega, by omega, by omega⟩
        | baseCap r _ =>
          dsimp only; split <;> try trivial
          next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨hlo_u, hhi_u⟩, rfl⟩
            rcases hsa with ⟨hlo1, hhi1, _⟩; rcases hsb with ⟨hr, _, hf1, hf2⟩
            have hb_le : b₁.toNat ≤ a₁.toNat := by
              have := b₁.isLt; unfold zsU64MaxNat at hlo_u hhi_u; omega
            have hsub := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hb_le)
            unfold zsU64MaxNat at hlo_u hhi_u
            exact ⟨hr, b₁.toNat, by omega, by omega, by omega⟩
        | _ => trivial
      | regCap r _ =>
        cases sb with
        | range lo₂ hi₂ _ =>
          cases lo₂ <;> try trivial
          cases hi₂ <;> try trivial
          by_cases hn : n = 64
          · subst hn; simp only [beq_self_eq_true, ↓reduceIte]
            rcases hsa with ⟨hr, _, hhi⟩; rcases hsb with ⟨_, hhi2, _⟩
            have hb0 : b₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            rw [hb0, BitVec.sub_zero]; exact ⟨hr, Nat.zero_le _, hhi⟩
          · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]; trivial
        | _ => trivial
      | baseCap r _ =>
        cases sb with
        | range lo₂ hi₂ _ =>
          cases lo₂ <;> try trivial
          cases hi₂ <;> try trivial
          by_cases hn : n = 64
          · subst hn; simp only [beq_self_eq_true, ↓reduceIte]
            rcases hsa with ⟨hr, _, hf1, hf2⟩; rcases hsb with ⟨_, hhi2, _⟩
            have hb0 : b₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            rw [hb0, BitVec.sub_zero]; exact ⟨hr, Nat.zero_le _, hf1, hf2⟩
          · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]; trivial
        | _ => trivial
      | _ => trivial
    | hdr r lo hi st =>
      have hvb := hvb_all.1; rw [hkb] at hvb
      rw [hka, hkb] at hchk
      cases sa with
      | range lo₁ hi₁ _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            cases st with
            | zero =>
              change (if (n == 64 && decide (r < cfg.numRegions) &&
                  lo₁ == zsU64MaxNat && hi₁ == zsU64MaxNat) = true then
                some [.ofKind (.wrapLimit r)] else none) = some vis at hchk
              split at hchk
              · next hcond =>
                cases hchk
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨⟨rfl, hr⟩, hlo_u⟩, hhi_u⟩
                rcases hva with ⟨rfl, hla, hha, _⟩
                rcases hvb with ⟨_, off, _, hoff0, _, _, rfl, rfl⟩
                obtain rfl : a₁ = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by
                  have : (BitVec.allOnes 64).toNat = zsU64MaxNat := rfl; omega)
                obtain rfl : off = 0 := by omega
                have hz0 : BitVec.ofNat 64 0 = 0#64 := rfl
                apply hfin _ rfl; rw [hz0, BitVec.add_zero, BitVec.add_zero]
                exact ⟨hr, rfl, rfl⟩
              · cases hchk
            | succ _ => simp [zsPtrRegion?] at hchk
          | succ _ => simp [zsPtrRegion?] at hchk
        | succ _ => simp [zsPtrRegion?] at hchk
      | _ => simp [zsPtrRegion?] at hchk
    | _ =>
      rw [hka, hkb] at hchk; simp [zsPtrRegion?] at hchk
  | hdr r lo hi s =>
    have hva := hva_all.1; rw [hka] at hva
    cases hkb : vb.kind with
    | scal sb =>
      have hvb := hvb_all.1; rw [hkb] at hvb
      rw [hka, hkb] at hchk
      cases sb with
      | range a_lo b_hi _ =>
        dsimp only at hchk
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨rfl, hr⟩
          rcases hva with ⟨_, off, hlo, hhi, hdvd, hoff_sz, ha1_eq, ha2_eq⟩
          rcases hvb with ⟨hb_eq, ha_lo, ha_hi, _⟩
          split at hchk <;> cases hchk
          · subst ha1_eq; subst ha2_eq; subst hb_eq; apply hfin _ rfl
            refine ⟨hr, off - b₁.toNat, by omega, by omega, ?_, by omega,
              zs_op_sub_ofNat_offset (by omega) _, zs_op_sub_ofNat_offset (by omega) _⟩
            split
            · next heq =>
              have := beq_iff_eq.mp heq
              rw [show off - b₁.toNat - (lo - b_hi) = off - lo by omega]; exact hdvd
            · exact Nat.one_dvd _
          · exact hfin _ rfl (hshift_sub hr off ha1_eq ha2_eq hb_eq)
        · cases hchk
      | _ =>
        dsimp only at hchk
        split at hchk
        · next hcond =>
          cases hchk
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨rfl, hr⟩
          rcases hva with ⟨_, off, _, _, _, _, ha1_eq, ha2_eq⟩
          exact hfin _ rfl (hshift_sub hr off ha1_eq ha2_eq hvb.1)
        · cases hchk
    | _ =>
      rw [hka, hkb] at hchk
      exact zsCheckOpSub_ptrDiff_sound hvp henv ha1 ha2 hb1 hb2 hva_all hvb_all
        (by rw [hka, hkb]; exact hchk)
  | ptr r bnd =>
    have hva := hva_all.1; rw [hka] at hva
    cases hkb : vb.kind with
    | scal sb =>
      have hvb := hvb_all.1; rw [hkb] at hvb
      rw [hka, hkb] at hchk
      have hptr_scal :
          (if (n == 64 && decide (r < cfg.numRegions)) = true then some [.ofKind (.ptr r .unbnd)]
           else none) = some vis →
          vis.length = 1 ∧
            ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
              (pushTup (as := [.bits n]) (a₁ - b₁, ()) vs₁)
              (pushTup (as := [.bits n]) (a₂ - b₂, ()) vs₂) := by
        intro hc
        split at hc
        · next hcond =>
          cases hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨rfl, hr⟩
          have hau := ZSPtrBnd.le_sound hvp.valid₁ (b₂ := .unbnd) rfl hva
          rcases hvb with ⟨rfl, _⟩
          exact hfin _ rfl ⟨hr, by rw [hau.2]; simp only [BitVec.sub_eq_add_neg]; ac_rfl⟩
        · cases hc
      cases bnd with
      | bnd lo =>
        cases sb with
        | range _ b_hi _ =>
          dsimp only at hchk
          split at hchk
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rcases hcond with ⟨rfl, hr⟩
            rcases hva with ⟨_, off, hlo, hhi, ha1_eq, ha2_eq⟩
            rcases hvb with ⟨hb_eq, _, hbh, _⟩
            split at hchk <;> cases hchk
            · subst ha1_eq; subst ha2_eq; subst hb_eq
              exact hfin _ rfl ⟨hr, off - b₁.toNat, by omega, by omega,
                zs_op_sub_ofNat_offset (by omega) _, zs_op_sub_ofNat_offset (by omega) _⟩
            · exact hfin _ rfl (hshift_sub hr off ha1_eq ha2_eq hb_eq)
          · cases hchk
        | _ => exact hptr_scal hchk
      | _ => exact hptr_scal hchk
    | _ =>
      rw [hka, hkb] at hchk
      exact zsCheckOpSub_ptrDiff_sound hvp henv ha1 ha2 hb1 hb2 hva_all hvb_all
        (by rw [hka, hkb]; cases bnd <;> exact hchk)
  | optPtr r =>
    have hva := hva_all.1; rw [hka] at hva
    cases hkb : vb.kind with
    | scal _ =>
      have hvb := hvb_all.1; rw [hkb] at hvb
      rw [hka, hkb] at hchk; dsimp only at hchk
      split at hchk
      · next hcond =>
        cases hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨rfl, hr⟩; rcases hvb with ⟨rfl, _⟩
        apply hfin _ rfl
        rcases hva with ⟨_, ⟨rfl, rfl⟩ | ⟨off, _, ha1_eq, ha2_eq⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (hshift_sub hr off ha1_eq ha2_eq rfl).2⟩
      · cases hchk
    | _ =>
      rw [hka, hkb] at hchk
      exact zsCheckOpSub_ptrDiff_sound hvp henv ha1 ha2 hb1 hb2 hva_all hvb_all
        (by rw [hka, hkb]; exact hchk)
  | optHdr r off =>
    have hva := hva_all.1; rw [hka] at hva
    cases hkb : vb.kind with
    | scal _ =>
      have hvb := hvb_all.1; rw [hkb] at hvb
      rw [hka, hkb] at hchk; dsimp only at hchk
      split at hchk
      · next hcond =>
        cases hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨rfl, hr⟩; rcases hvb with ⟨rfl, _⟩
        apply hfin _ rfl
        rcases hva with ⟨_, ⟨rfl, rfl⟩ | ⟨_, ha1_eq, ha2_eq⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (hshift_sub hr off ha1_eq ha2_eq rfl).2⟩
      · cases hchk
    | _ =>
      rw [hka, hkb] at hchk
      exact zsCheckOpSub_ptrDiff_sound hvp henv ha1 ha2 hb1 hb2 hva_all hvb_all
        (by rw [hka, hkb]; exact hchk)
  | optPtrOff r =>
    have hva := hva_all.1; rw [hka] at hva
    cases hkb : vb.kind with
    | scal _ =>
      have hvb := hvb_all.1; rw [hkb] at hvb
      rw [hka, hkb] at hchk; dsimp only at hchk
      split at hchk
      · next hcond =>
        cases hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨rfl, hr⟩; rcases hvb with ⟨rfl, _⟩
        apply hfin _ rfl
        rcases hva with ⟨_, rfl | rfl⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (by simp only [BitVec.sub_eq_add_neg]; ac_rfl)⟩
      · cases hchk
    | _ =>
      rw [hka, hkb] at hchk
      exact zsCheckOpSub_ptrDiff_sound hvp henv ha1 ha2 hb1 hb2 hva_all hvb_all
        (by rw [hka, hkb]; exact hchk)
  | shiftedBase _ _ | wrapLimit _ =>
    rw [hka] at hchk
    exact zsCheckOpSub_ptrDiff_sound hvp henv ha1 ha2 hb1 hb2 hva_all hvb_all
      (by rw [hka]; exact hchk)

/-! ## 3. Full `zsCheckOpCode` & `zsCheckOp` Soundness -/

private theorem zsCheckNot_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) (t : Ty) (args : Tup (Arg K) [t])
    {vis : List ZSVarInfo}
    (hchk : zsCheckOpCode cfg nv env (.not t) args = some vis)
    {r₁ r₂ : Tup Val [t]}
    (he₁ : evalOp vs₁ ⟨.not t, args⟩ = some r₁) (he₂ : evalOp vs₂ ⟨.not t, args⟩ = some r₂) :
    vis.length = 1 ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  cases t with
  | bool =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    peel1 he₁ => a₁ ha1; peel1 he₂ => a₂ ha2
    dsimp only [OpCode.eval?, lift1] at he₁ he₂
    simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
    dsimp only [zsCheckOpCode] at hchk
    peel1 hchk => vi hai; peel1 hchk => _ hsc; cases hchk
    obtain ⟨hval, hrefs, _⟩ := zsArgInfo_sound henv hai ha1 ha2
    have heq : a₁ = a₂ := zs_valRel_eq_of_isScal hsc hval
    subst heq
    refine ⟨rfl, henv.push_varInfo ⟨⟨rfl, trivial⟩, fun _ => ?_, fun h => by cases h⟩⟩
    obtain ⟨ht, hf, hkb⟩ := hrefs rfl
    simp only [cast_eq] at ht hf hkb ⊢
    refine ⟨fun hnt => hf (by cases a₁; rfl; cases hnt),
      fun hnf => ht (by cases a₁; cases hnf; rfl), fun kb hmap => ?_⟩
    cases hkb0 : vi.knownBool with
    | none => rw [hkb0] at hmap; cases hmap
    | some kb0 =>
      rw [hkb0] at hmap; simp only [Option.some.injEq] at hmap; subst hmap
      rw [hkb kb0 hkb0]
  | bits n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    peel1 he₁ => a₁ ha1; peel1 he₂ => a₂ ha2
    dsimp only [OpCode.eval?, lift1] at he₁ he₂
    simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
    dsimp only [zsCheckOpCode] at hchk
    cases hai : zsArgInfo nv env (.bits n) a with
    | none => rw [hai] at hchk; cases hchk
    | some va =>
      rw [hai] at hchk
      have hva := (zsArgInfo_sound henv hai ha1 ha2).1
      rcases va with ⟨ka, _, _, _, _, _⟩
      cases ka with
      | scal sa =>
        rcases hva with ⟨rfl, hsa⟩
        cases sa with
        | range lo hi _ =>
          dsimp only at hchk; split at hchk
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            cases hchk
            have ha_eq : a₁.toNat = lo := by dsimp only [ZSScalRel] at hsa; omega
            refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
            dsimp only [ZSScalRel]; rw [BitVec.toNat_not, ha_eq]
            exact ⟨Nat.le_refl _, Nat.le_refl _, by simp⟩
          · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
        | _ => cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
      | _ => cases hchk
  | float _ | pair _ _ =>
    dsimp only [zsCheckOpCode] at hchk
    cases hsc : zsCheckAllScalArgs nv env args <;> rw [hsc] at hchk
    · cases hchk
    · simp only [↓reduceIte, Option.some.injEq] at hchk; subst hchk
      dsimp only [evalOp] at he₁ he₂
      peel1 he₁ => va1 ha1; peel1 he₂ => va2 ha2
      have heq := zsCheckAllScalArgs_sound henv hsc ha1 ha2; subst heq
      rw [he₁, Option.some.injEq] at he₂; subst he₂
      exact ⟨rfl, ZSEnvRel.pushVarInfos_ofKind (ts := [_]) henv⟩

private theorem zsCheckOpXor_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {n : Nat} {a b : Arg K (.bits n)}
    {vis : List ZSVarInfo}
    (hchk : zsCheckOpCode cfg nv env (.xor (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.xor (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.xor (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
  dsimp only [zsCheckOpCode] at hchk
  peel1 hchk => va hai; peel1 hchk => vb hbi
  have hva := (zsArgInfo_sound henv hai ha1 ha2).1
  have hvb := (zsArgInfo_sound henv hbi hb1 hb2).1
  unfold zsCheckOpXor at hchk
  cases hka : va.kind with
  | scal sa =>
    cases hkb : vb.kind with
    | scal sb =>
      rw [hka, hkb] at hchk; cases hchk
      rw [hka] at hva; rw [hkb] at hvb
      rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
      refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
      cases sa <;> cases sb <;> try trivial
      next _ hi₁ _ _ hi₂ _ =>
        dsimp only
        split
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hsa with ⟨_, ha_hi, _⟩; rcases hsb with ⟨_, hb_hi, _⟩
          have h1 : a₁.toNat = 0 ∨ a₁.toNat = 1 := by omega
          have h2 : b₁.toNat = 0 ∨ b₁.toNat = 1 := by omega
          dsimp only [ZSScalRel]
          refine ⟨Nat.zero_le _, ?_, Nat.one_dvd _⟩
          rw [BitVec.toNat_xor]
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
        · trivial
    | _ => rw [hka, hkb] at hchk; cases hchk
  | _ => rw [hka] at hchk; cases hchk

  -- Main dispatcher continues below
theorem zsCheckOpCode_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie ZSVarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {sig rs : List Ty} (code : OpCode sig rs) (args : Tup (Arg K) sig) {vis : List ZSVarInfo}
    (hchk : zsCheckOpCode cfg nv env code args = some vis)
    {r₁ r₂ : Tup Val rs}
    (he₁ : evalOp vs₁ ⟨code, args⟩ = some r₁) (he₂ : evalOp vs₂ ⟨code, args⟩ = some r₂) :
    vis.length = rs.length ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  have hfallback : ∀ (hscal : zsCheckAllScalArgs nv env args = true),
      vis = rs.map (fun _ => .ofKind (.scal .any)) →
      vis.length = rs.length ∧
        ZSEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (zsInsertVarInfos env nv vis)
          (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
    intro hscal rfl
    dsimp only [evalOp] at he₁ he₂
    peel1 he₁ => va1 ha1; peel1 he₂ => va2 ha2
    have heq := zsCheckAllScalArgs_sound henv hscal ha1 ha2; subst heq
    rw [he₁, Option.some.injEq] at he₂; subst he₂
    exact ⟨List.length_map _, ZSEnvRel.pushVarInfos_ofKind henv⟩
  cases code with
  | copy t | declassify t =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    peel1 he₁ => a₁ ha1; peel1 he₂ => a₂ ha2
    dsimp only [OpCode.eval?] at he₁ he₂
    simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
    dsimp only [zsCheckOpCode] at hchk
    peel1 hchk => vi hai; cases hchk
    exact ⟨rfl, henv.push_varInfo (zsArgInfo_sound henv hai ha1 ha2)⟩
  | prefetch _ =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [zsCheckOpCode] at hchk
    cases hai : zsArgInfo nv env i64 a with
    | none => rw [hai] at hchk; cases hchk
    | some _ => rw [hai] at hchk; cases hchk; cases r₁; cases r₂; exact ⟨rfl, henv⟩
  | not t => exact zsCheckNot_sound henv t args hchk he₁ he₂
  | select t =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    peel1 he₁ => c₁ hc1; peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
    peel1 he₂ => c₂ hc2; peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
    dsimp only [OpCode.eval?] at he₁ he₂
    simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
    dsimp only [zsCheckOpCode] at hchk
    peel1 hchk => vc hci; peel1 hchk => va hai; peel1 hchk => vb hbi
    peel1 hchk => _ hsc; peel1 hchk => kj hj; cases hchk
    have hc_eq : c₁ = c₂ := zs_valRel_eq_of_isScal hsc (zsArgInfo_sound henv hci hc1 hc2).1
    subst hc_eq
    have hva := (zsArgInfo_sound henv hai ha1 ha2).1
    have hvb := (zsArgInfo_sound henv hbi hb1 hb2).1
    have hsel : ZSValRel cfg ρ₁ ρ₂ kj t (if c₁ then a₁ else b₁) (if c₁ then a₂ else b₂) := by
      cases c₁
      · exact (ZSRKind.join_sound hj hva hvb).2
      · exact (ZSRKind.join_sound hj hva hvb).1
    exact ⟨rfl, henv.push_ofKind hsel⟩
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    peel1 he₁ => a₁ ha1; peel1 he₂ => a₂ ha2
    dsimp only [OpCode.eval?] at he₁ he₂
    dsimp only [zsCheckOpCode] at hchk
    peel1 hchk => _ hle
    simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
    have htoNat : (a₁.setWidth n).toNat = a₁.toNat := by
      rw [BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt (Nat.pow_le_pow_right (by decide) hle))]
    cases hai : zsArgInfo nv env (.bits m) a with
    | none => rw [hai] at hchk; cases hchk
    | some va =>
      rw [hai] at hchk
      have hva := (zsArgInfo_sound henv hai ha1 ha2).1
      rcases va with ⟨ka, _, _, _, _, _⟩
      cases ka with
      | scal sa =>
        rcases hva with ⟨rfl, hsa⟩
        cases sa with
        | range lo hi st =>
          cases hchk
          exact ⟨rfl, henv.push_ofKind ⟨rfl, by dsimp only [ZSScalRel]; rw [htoNat]; exact hsa⟩⟩
        | _ =>
          dsimp only at hchk; split at hchk
          · cases hchk
            have hlt := a₁.isLt
            have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
            exact ⟨rfl, henv.push_ofKind ⟨rfl, by
              dsimp only [ZSScalRel]; rw [htoNat]; exact ⟨Nat.zero_le _, by omega, Nat.one_dvd _⟩⟩⟩
          · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
      | _ => cases hchk
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    peel1 he₁ => a₁ ha1; peel1 he₂ => a₂ ha2
    dsimp only [OpCode.eval?] at he₁ he₂
    dsimp only [zsCheckOpCode] at hchk
    peel1 hchk => _ hle
    simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
    cases hai : zsArgInfo nv env (.bits m) a with
    | none => rw [hai] at hchk; cases hchk
    | some va =>
      rw [hai] at hchk
      have hva := (zsArgInfo_sound henv hai ha1 ha2).1
      rcases va with ⟨ka, _, _, _, _, _⟩
      cases ka with
      | scal sa =>
        rcases hva with ⟨rfl, hsa⟩
        cases sa with
        | range lo hi st =>
          dsimp only at hchk; split at hchk
          · next hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            cases hchk
            have hmsb : a₁.msb = false := by
              dsimp only [ZSScalRel] at hsa; rw [BitVec.msb_eq_decide]
              exact decide_eq_false (by omega)
            have htoNat : (a₁.signExtend n).toNat = a₁.toNat := by
              rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt
                  (Nat.pow_le_pow_right (by decide) hle))]
            exact ⟨rfl, henv.push_ofKind ⟨rfl, by dsimp only [ZSScalRel]; rw [htoNat]; exact hsa⟩⟩
          · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
        | _ => cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
      | _ => cases hchk
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    peel1 he₁ => a₁ ha1; peel1 he₂ => a₂ ha2
    dsimp only [OpCode.eval?] at he₁ he₂
    dsimp only [zsCheckOpCode] at hchk
    peel1 hchk => _ hle
    simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
    cases hai : zsArgInfo nv env (.bits m) a with
    | none => rw [hai] at hchk; cases hchk
    | some va =>
      rw [hai] at hchk
      have hva := (zsArgInfo_sound henv hai ha1 ha2).1
      rcases va with ⟨ka, _, _, _, _, _⟩
      cases ka with
      | scal sa =>
        rcases hva with ⟨rfl, hsa⟩
        have hbd_n : (a₁.setWidth n).toNat ≤ 2 ^ n - 1 := by
          have hlt := (a₁.setWidth n).isLt
          have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide); omega
        cases sa with
        | range lo hi st =>
          dsimp only at hchk; split at hchk
          · next hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            cases hchk
            have htn : (a₁.setWidth n).toNat = a₁.toNat := by
              dsimp only [ZSScalRel] at hsa
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            exact ⟨rfl, henv.push_ofKind ⟨rfl, by dsimp only [ZSScalRel]; rw [htn]; exact hsa⟩⟩
          · split at hchk
            · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, Nat.zero_le _, hbd_n, Nat.one_dvd _⟩⟩
            · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
        | _ =>
          dsimp only at hchk; split at hchk
          · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, Nat.zero_le _, hbd_n, Nat.one_dvd _⟩⟩
          · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
      | _ => cases hchk
  | ofBool n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    peel1 he₁ => a₁ ha1; peel1 he₂ => a₂ ha2
    dsimp only [OpCode.eval?] at he₁ he₂
    simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
    dsimp only [zsCheckOpCode] at hchk
    peel1 hchk => va hai; peel1 hchk => _ hsc; cases hchk
    have heq : a₁ = a₂ := zs_valRel_eq_of_isScal hsc (zsArgInfo_sound henv hai ha1 ha2).1
    subst heq
    refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
    by_cases hn1 : n ≥ 1
    · simp only [hn1, ↓reduceIte]
      have hpow : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hn1; simpa using this
      have hlt : a₁.toNat < 2 ^ n := by cases a₁ <;> simp <;> omega
      dsimp only [ZSScalRel]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact ⟨Nat.zero_le _, by cases a₁ <;> simp, Nat.one_dvd _⟩
    · simp only [hn1, ↓reduceIte]; trivial
  | shl t | lshr t | mul t | and t | xor t | add t | sub t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      first
      | exact zsCheckOpShl_sound henv hchk he₁ he₂
      | exact zsCheckOpLshr_sound henv hchk he₁ he₂
      | exact zsCheckOpMul_sound henv hchk he₁ he₂
      | exact zsCheckOpAnd_sound hvp henv hchk he₁ he₂
      | exact zsCheckOpXor_sound henv hchk he₁ he₂
      | exact zsCheckOpAdd_sound hvp henv hchk he₁ he₂
      | exact zsCheckOpSub_sound hvp henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hsc; rcases hchk with ⟨rfl⟩
      exact hfallback hsc rfl
  | cmp o t m hm =>
    subst hm
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [evalOp, evalArgs] at he₁ he₂
      peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
      peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
      dsimp only [OpCode.eval?, liftCmp] at he₁ he₂
      simp only [cast_eq, Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
      dsimp only [zsCheckOpCode] at hchk
      peel1 hchk => va hai; peel1 hchk => vb hbi; peel1 hchk => vi hcb; cases hchk
      have hva := zsArgInfo_sound henv hai ha1 ha2
      have hvb := zsArgInfo_sound henv hbi hb1 hb2
      exact ⟨rfl, henv.push_varInfo (zsCheckCmpBits_sound hvp hcb ha1 ha2 hb1 hb2 hva hvb)⟩
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [evalOp, evalArgs] at he₁ he₂
      peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
      peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
      dsimp only [OpCode.eval?, liftCmp] at he₁ he₂
      simp only [cast_eq, Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
      dsimp only [zsCheckOpCode] at hchk
      peel1 hchk => va hai; peel1 hchk => vb hbi; peel1 hchk => _ hc; cases hchk
      simp only [Bool.and_eq_true] at hc
      have ha_eq := zs_valRel_eq_of_isScal hc.1 (zsArgInfo_sound henv hai ha1 ha2).1
      have hb_eq := zs_valRel_eq_of_isScal hc.2 (zsArgInfo_sound henv hbi hb1 hb2).1
      subst ha_eq; subst hb_eq
      exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
    | float _ | pair _ _ =>
      dsimp only [zsCheckOpCode] at hchk
      cases hsc : zsCheckAllScalArgs nv env args <;> rw [hsc] at hchk
      · cases hchk
      · simp only [↓reduceIte, Option.some.injEq] at hchk; subst hchk; exact hfallback hsc rfl
  | neg _ | or _ | ternlog _ _ | ashr _ | rotl _ | rotr _ | fshl _ | fshr _
  | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _ | blend _ _ _
  | addc _ | subb _ | umulw _ | smulw _ | udiv _ | sdiv _ | urem _ | srem _
  | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | mkpair _ _ | unpair _ _ | bitcast _ _ _
  | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
  | pcmpMask _ _ | vmovemask _ | splat _ _ | insertLane _ _ _
  | extractLane _ _ _ | perm128 _ _ | permd _ _
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | vfcvt _ _ =>
    dsimp only [zsCheckOpCode] at hchk
    cases hsc : zsCheckAllScalArgs nv env args <;> rw [hsc] at hchk
    · cases hchk
    · simp only [↓reduceIte, Option.some.injEq] at hchk; subst hchk; exact hfallback hsc rfl

/-- Soundness of `zsCheckOp` under any `ZSValidPair` (zero `ZSGoodPair` needed). -/
theorem zsCheckOp_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie ZSVarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {rs : List Ty} (op : Op K rs) {vis : List ZSVarInfo}
    (hchk : zsCheckOp cfg nv env op = some vis)
    {r₁ r₂ : Tup Val rs}
    (he₁ : evalOp vs₁ op = some r₁) (he₂ : evalOp vs₂ op = some r₂) :
    vis.length = rs.length ∧
      ZSEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (zsInsertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  unfold zsCheckOp at hchk
  split at hchk
  · cases hchk
  · exact zsCheckOpCode_sound hvp henv op.code op.args hchk he₁ he₂

end

private theorem univNativeBinSlabIndepOp_std3_bundle : True := by
  let _ := @zsCheckOpCode_sound
  let _ := @zsCheckOp_sound
  trivial

#assert_std3 univNativeBinSlabIndepOp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
